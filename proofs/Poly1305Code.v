(** Jalon 1 : code bedrock2 de Poly1305 (au-dessus des fonctions [fe1305_*] de fiat-crypto) et ses preuves. *)
From Stdlib Require Import ZArith List String Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import bedrock2.Syntax bedrock2.NotationsCustomEntry bedrock2.ProgramLogic.
Require Import bedrock2.Semantics bedrock2.WeakestPrecondition bedrock2.Map.SeparationLogic bedrock2.Array.
Require Import bedrock2.Scalars bedrock2.Loops bedrock2.ZnWords.
Require Import Rupicola.Lib.Api bedrock2.WeakestPreconditionProperties.
Require Import Crypto.Bedrock.Specs.Field.
From AizelinSBProofs Require Import Field1305Gen Poly1305Field.
From AizelinSB Require Import ChaCha20 Poly1305.
From AizelinSBProofs Require Import ArrByte PolyLoop Poly1305Lists.
Import ListNotations.
Import Syntax Syntax.Coercions NotationsCustomEntry ProgramLogic.Coercions.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Existing Instance field_parameters.
Local Existing Instance frep1305.
Local Existing Instance frep1305_ok.

Definition zero17 : string * func :=
  ("p1305_zero17", (["tmp"], [], bedrock_func_body:(
    store1(tmp + $0, $0); store1(tmp + $1, $0); store1(tmp + $2, $0); store1(tmp + $3, $0);
    store1(tmp + $4, $0); store1(tmp + $5, $0); store1(tmp + $6, $0); store1(tmp + $7, $0);
    store1(tmp + $8, $0); store1(tmp + $9, $0); store1(tmp + $10, $0); store1(tmp + $11, $0);
    store1(tmp + $12, $0); store1(tmp + $13, $0); store1(tmp + $14, $0); store1(tmp + $15, $0);
    store1(tmp + $16, $0)))).

(** Copie de [n] octets (n <= 16) de [msg] dans [tmp], puis octet 1, le reste à 0 : le bloc de 17 octets de Poly1305. *)
Definition load_block : string * func :=
  ("p1305_load_block", (["tmp"; "msg"; "n"], [], bedrock_func_body:(
    coq:(cmd.call [] "p1305_zero17" [expr.var "tmp"]);
    t = $0;
    while (t < n) { store1(tmp + t, load1(msg + t)); t = t + $1 };
    store1(tmp + n, $1)))).

Definition pad_block (blk : list Init.Byte.byte) : list Init.Byte.byte :=
  blk ++ Byte.x01 :: repeat Byte.x00 (16 - length blk).

(** Un pas de Poly1305 : acc := (acc + bloc) * r. [t] : zone de 20 octets, [tmp] : zone de 17 octets. *)
Definition step : string * func :=
  ("p1305_step", (["acc"; "r"; "t"; "tmp"; "msg"; "n"], [], bedrock_func_body:(
    coq:(cmd.call [] "p1305_load_block" [expr.var "tmp"; expr.var "msg"; expr.var "n"]);
    coq:(cmd.call [] "fe1305_from_bytes" [expr.var "t"; expr.var "tmp"]);
    coq:(cmd.call [] "fe1305_carry_add" [expr.var "acc"; expr.var "acc"; expr.var "t"]);
    coq:(cmd.call [] "fe1305_mul" [expr.var "acc"; expr.var "acc"; expr.var "r"])))).

(** Boucle sur les blocs : [len/16] blocs entiers, puis le bloc partiel éventuel. [ts] : zone de 20 octets, [tmp] : zone de 17 octets. *)
Definition blocks : string * func :=
  ("p1305_blocks", (["acc"; "r"; "ts"; "tmp"; "msg"; "len"], [], bedrock_func_body:(
    nb = len >> $4;
    t = $0;
    while (t < nb) {
      coq:(cmd.call [] "p1305_step" [expr.var "acc"; expr.var "r"; expr.var "ts"; expr.var "tmp";
              expr.op bopname.add (expr.var "msg") (expr.op bopname.slu (expr.var "t") (expr.literal 4)); expr.literal 16]);
      t = t + $1
    };
    rem = len & $15;
    if rem {
      coq:(cmd.call [] "p1305_step" [expr.var "acc"; expr.var "r"; expr.var "ts"; expr.var "tmp";
              expr.op bopname.add (expr.var "msg") (expr.op bopname.slu (expr.var "nb") (expr.literal 4)); expr.var "rem"])
    }))).

(** Clampage de [r] (RFC 8439 §2.5.1) : les 16 premiers octets de la clé, masqués, puis un octet nul (17 octets). *)
Definition clamp : string * func :=
  ("p1305_clamp", (["tmp"; "key"], [], bedrock_func_body:(
    store1(tmp + $0, load1(key + $0) & $255); store1(tmp + $1, load1(key + $1) & $255);
    store1(tmp + $2, load1(key + $2) & $255); store1(tmp + $3, load1(key + $3) & $15);
    store1(tmp + $4, load1(key + $4) & $252); store1(tmp + $5, load1(key + $5) & $255);
    store1(tmp + $6, load1(key + $6) & $255); store1(tmp + $7, load1(key + $7) & $15);
    store1(tmp + $8, load1(key + $8) & $252); store1(tmp + $9, load1(key + $9) & $255);
    store1(tmp + $10, load1(key + $10) & $255); store1(tmp + $11, load1(key + $11) & $15);
    store1(tmp + $12, load1(key + $12) & $252); store1(tmp + $13, load1(key + $13) & $255);
    store1(tmp + $14, load1(key + $14) & $255); store1(tmp + $15, load1(key + $15) & $15);
    store1(tmp + $16, $0)))).

Definition mask_list : list Z := [255;255;255;15;252;255;255;15;252;255;255;15;252;255;255;15].
Definition clampb (kb : list Init.Byte.byte) : list Init.Byte.byte :=
  List.map (fun p : Init.Byte.byte * Z => byte.of_Z (Z.land (byte.unsigned (fst p)) (snd p))) (combine kb mask_list) ++ [Byte.x00].

Lemma elem_and (b : Init.Byte.byte) m : 0 <= m < 256 ->
  byte_of_word (Zmod.and (word_of_byte b : bits 32) (bits.of_Z 32 m)) = byte.of_Z (Z.land (byte.unsigned b) m).
Proof.
  intro Hm. pose proof (byte.unsigned_range b).
  apply byte.unsigned_inj.
  rewrite !byte.unsigned_of_Z. unfold byte.wrap.
  rewrite Zmod.unsigned_and_small by (vm_compute; discriminate).
  rewrite !Zmod.unsigned_of_Z_small by (change (2^32) with 4294967296; change (2^8) with 256 in *; try split; try lia).
  reflexivity.
Qed.

Section Proofs.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Local Notation arr := (array ptsto (bits.of_Z 32 1)).

  Lemma length_setnth_of {A} (L : list A) n k x : length L = n -> (k < n)%nat -> length (setnth k x L) = n.
  Proof. intros H1 H2. rewrite length_setnth by lia. exact H1. Qed.

  (** Longueur d'un tableau mis à jour : [lenS] démontre [length L = n] pour une chaîne de [setnth] à indices littéraux. *)
  Ltac getl := first [ apply map.get_put_same | (rewrite map.get_put_diff by discriminate; getl) ].
  Ltac lenS := first [ assumption | apply length_setnth_of; [ lenS | vm_compute; lia ] ].

  (** Un rangement d'octet à indice littéral : consomme [arr p L * R] et rend [arr p (setnth k x L) * R]. *)
  Ltac store_step n :=
    eapply arr_store; [ eassumption
    | match goal with |- context [ Z.of_nat (length ?L) ] =>
        let H := fresh in assert (H : length L = n) by lenS; rewrite H; clear H end;
      vm_compute; reflexivity
    | ];
    let m' := fresh "m" in let Hm := fresh "Hm" in intros m' Hm.

  Theorem zero17_ok (functions : Interface.map.rep) :
    Interface.map.get functions "p1305_zero17" = Some (snd zero17) ->
    forall (tmp : bits 32) (old : list Init.Byte.byte) R tr mem,
      (arr tmp old * R)%sep mem -> length old = 17%nat ->
      WeakestPrecondition.call functions "p1305_zero17" tr mem [tmp]
        (fun tr' mem' rets => rets = [] /\ tr' = tr /\
          (arr tmp (repeat Byte.x00 17) * R)%sep mem').
  Proof.
    intros Hf tmp old R tr mem Hm Hl.
    unfold Semantics.call. do 3 eexists. split; [exact Hf|]. cbn [snd].
    eexists. split; [reflexivity|].
    eapply WeakestPreconditionProperties.sound_cmd.
    pose proof (Hl) as Hl0.
    do 17 (repeat straightline; store_step 17%nat; clear Hm; rename Hm0 into Hm).
    repeat match goal with H := _ |- _ => subst H end.
    do 17 (destruct old as [|?b old]; [cbn in Hl; discriminate|]). destruct old; [|cbn in Hl; discriminate].
    eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    match goal with H : (arr tmp ?L * R)%sep ?m |- (arr tmp _ * R)%sep ?m =>
      replace (repeat Byte.x00 17) with L by (vm_compute; reflexivity); exact H end.
Qed.
  Theorem load_block_ok (functions : Interface.map.rep) :
    Interface.map.get functions "p1305_zero17" = Some (snd zero17) ->
    Interface.map.get functions "p1305_load_block" = Some (snd load_block) ->
    forall (tmp msg n : bits 32) (told blk : list Init.Byte.byte) R tr mem,
      (arr tmp told * (arr msg blk * R))%sep mem -> length told = 17%nat ->
      Zmod.unsigned n = Z.of_nat (length blk) -> (length blk <= 16)%nat ->
      WeakestPrecondition.call functions "p1305_load_block" tr mem [tmp; msg; n]
        (fun tr' mem' rets => rets = [] /\ tr' = tr /\
          (arr tmp (pad_block blk) * (arr msg blk * R))%sep mem').
  Proof.
    intros Hz Hf tmp msg n told blk R tr mem Hm Hl Hn Hb.
    unfold Semantics.call. do 3 eexists. split; [exact Hf|]. cbn [snd].
    eexists. split; [reflexivity|].
    eapply WeakestPreconditionProperties.sound_cmd.
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call; [ | eapply (zero17_ok functions Hz tmp told (arr msg blk * R)%sep tr mem Hm Hl) ].
    intros tr1 mem1 rets (-> & -> & Hm1).
    eexists. split; [reflexivity|].
    repeat straightline.
    set (N := length blk) in *.
    set (Inv := fun (j : nat) (m : map.rep) => (arr tmp (firstn j blk ++ repeat Byte.x00 (17 - j)) * (arr msg blk * R))%sep m).
    set (l0 := #{ "tmp" => tmp; "msg" => msg; "n" => n }#).
    match goal with |- WeakestPrecondition.cmd _ (cmd.while _ ?c) _ _ _ _ => set (body := c) end.
    assert (HN : Z.of_nat N < 2 ^ 32) by (subst N; pose proof (Zmod.unsigned_range n); lia).
    assert (Hbl : map.get l0 "n" = Some (bits.of_Z 32 (Z.of_nat N))).
    { subst l0. rewrite <- Hn. rewrite Zmod.of_Z_unsigned. reflexivity. }
    assert (Hstep : forall j m tr, (j < N)%nat -> Inv j m ->
      WeakestPrecondition.cmd functions body tr m (map.put l0 "t" (bits.of_Z 32 (Z.of_nat j)))
        (fun tr' m' l' => tr' = tr /\ l' = map.put l0 "t" (bits.of_Z 32 (Z.of_nat (S j))) /\ Inv (S j) m')).
    {
      intros j m0 tr0 Hj Hi.
      subst body.
      repeat straightline.
      unfold Inv in Hi.
      assert (Hjl : (j < length blk)%nat) by (subst N; lia).
      exists (bits.of_Z 32 (byte.unsigned (nth j blk Byte.x00))).
      split.
      { cbv [WeakestPrecondition.dexpr WeakestPrecondition.expr WeakestPrecondition.expr_body WeakestPrecondition.load WeakestPrecondition.get dlet.dlet].
        unfold l0.
        eexists. split; [getl|].
        eexists. split; [getl|].
        eexists. split; [|reflexivity].
        cbn [interp_binop].
        pose proof (Zmod.unsigned_range (bits.of_Z 32 (Z.of_nat j))) as _.
        replace (nth j blk Byte.x00) with (nth (Z.to_nat (Zmod.unsigned (bits.of_Z 32 (Z.of_nat j)))) blk Byte.x00).
        2:{ rewrite bits.unsigned_of_Z, Z.mod_small by lia. rewrite Nat2Z.id. reflexivity. }
        eapply arr_load; [ecancel_assumption|].
        rewrite bits.unsigned_of_Z, Z.mod_small by lia. lia. }
      assert (HlenL : length (firstn j blk ++ repeat Byte.x00 (17 - j)) = 17%nat).
      { rewrite length_app, length_firstn, repeat_length. lia. }
      eapply arr_store; [ ecancel_assumption | | ].
      { rewrite HlenL. subst a. rewrite bits.unsigned_of_Z, Z.mod_small by lia. lia. }
      intros m1 Hm1'.
      rewrite bits.unsigned_of_Z in Hm1'. 
      repeat straightline.
      assert (Hbw : byte_of_word (word_of_byte (nth j blk Byte.x00) : bits 32) = nth j blk Byte.x00).
      { exact (to_byte_of_byte_nowrap _). }
      rewrite Hbw in Hm1'. rewrite Z.mod_small in Hm1' by lia. rewrite Nat2Z.id in Hm1'.
      assert (Hb' : (length blk <= 16)%nat) by exact Hb.
      rewrite setnth_copy in Hm1' by lia.
      split.
      { subst l t. rewrite map.put_put_same. f_equal. rewrite <- (Zmod.of_Z_add (Z.of_nat j) 1). f_equal. lia. }
      { unfold Inv. exact Hm1'. }
    }
    assert (Hinv0 : Inv 0%nat mem1) by (unfold Inv; cbn [firstn app]; rewrite Nat.sub_0_r; exact Hm1).
    pose proof (while_counter_var functions body l0 "n" N Inv HN Hbl ltac:(discriminate) Hstep tr mem1 0%nat ltac:(lia) Hinv0) as W.
    eapply WeakestPreconditionProperties.Proper_cmd; [ | exact W ].
    intros tr2 mem2 l2 (-> & -> & Hinv).
    unfold Inv in Hinv.
    repeat straightline.
    assert (HlenL : length (firstn N blk ++ repeat Byte.x00 (17 - N)) = 17%nat).
    { rewrite length_app, length_firstn, repeat_length. lia. }
    eapply arr_store; [ ecancel_assumption | | ].
    { rewrite HlenL. lia. }
    intros m3 Hm3.
    eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    assert (Hnn : Z.to_nat (Zmod.unsigned n) = N) by (rewrite Hn; lia).
    rewrite Hnn in Hm3. subst v. rewrite Zmod.unsigned_of_Z_small in Hm3 by (change (2^32) with 4294967296; lia).
    replace (pad_block blk) with (setnth N (byte.of_Z 1) (firstn N blk ++ repeat Byte.x00 (17 - N))); [exact Hm3|].
    unfold pad_block, setnth. rewrite firstn_app.
    assert (HlF : length (firstn N blk) = N) by (rewrite length_firstn; lia).
    rewrite HlF, Nat.sub_diag, firstn_O, app_nil_r, firstn_firstn, Nat.min_id.
    rewrite skipn_app, HlF. rewrite skipn_all2 by (rewrite length_firstn; lia).
    replace (S N - N)%nat with 1%nat by lia.
    assert (HN2 : length blk = N) by reflexivity.
    rewrite firstn_all2 by lia.
    replace (17 - N)%nat with (S (16 - N)) by lia. cbn [repeat skipn app].
    replace (byte.of_Z 1) with Byte.x01 by reflexivity. reflexivity.
Qed.
  Local Notation felem := Specs.Field.felem.

  Theorem step_ok (functions : Interface.map.rep) :
    Interface.map.get functions "p1305_zero17" = Some (snd zero17) ->
    Interface.map.get functions "p1305_load_block" = Some (snd load_block) ->
    Interface.map.get functions "p1305_step" = Some (snd step) ->
    Interface.map.get functions "fe1305_from_bytes" = Some fe1305_from_bytes ->
    Interface.map.get functions "fe1305_carry_add" = Some fe1305_carry_add ->
    Interface.map.get functions "fe1305_mul" = Some fe1305_mul ->
    forall (pacc pr pt ptmp pmsg n : bits 32) (a r : felem) (tv told blk : list Init.Byte.byte) R tr mem,
      (FElem pacc a * (FElem pr r * (arr pt tv * (arr ptmp told * (arr pmsg blk * R)))))%sep mem ->
      bounded_by tight_bounds a -> bounded_by tight_bounds r ->
      length tv = 20%nat -> length told = 17%nat ->
      Zmod.unsigned n = Z.of_nat (length blk) -> (length blk <= 16)%nat ->
      WeakestPrecondition.call functions "p1305_step" tr mem [pacc; pr; pt; ptmp; pmsg; n]
        (fun tr' mem' rets => rets = [] /\ tr' = tr /\
          exists a' : felem, bounded_by tight_bounds a' /\
            Zmod.unsigned (feval a') = ((Zmod.unsigned (feval a) + block_value (List.map byte.unsigned blk)) * Zmod.unsigned (feval r)) mod p1305 /\
            exists tv', length tv' = 20%nat /\
              (FElem pacc a' * (FElem pr r * (arr pt tv' * (arr ptmp (pad_block blk) * (arr pmsg blk * R)))))%sep mem').
  Proof.
    intros Hz Hlb Hf Hfb Hca Hmu pacc pr pt ptmp pmsg n a r tv told blk R tr mem Hm Ha Hr Htv Htold Hn Hb.
    unfold Semantics.call. do 3 eexists. split; [exact Hf|]. cbn [snd].
    eexists. split; [reflexivity|].
    eapply WeakestPreconditionProperties.sound_cmd.
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (load_block_ok functions Hz Hlb ptmp pmsg n told blk _ tr mem); [ecancel_assumption|assumption|assumption|assumption]. }
    intros tr1 mem1 rets (-> & -> & Hm1).
    eexists. split; [reflexivity|].
    repeat straightline.
    assert (Hpl : length (pad_block blk) = 17%nat).
    { unfold pad_block. rewrite length_app. cbn [length]. rewrite repeat_length. lia. }
    assert (Hpb : Field.bytes_in_bounds (pad_block blk)).
    { apply bytes_in_bounds_17; [exact Hpl|].
      unfold pad_block. destruct (Nat.eq_dec (length blk) 16) as [E|E].
      - rewrite <- E at 1. rewrite nth_middle. cbn. lia.
      - rewrite app_nth2 by lia. replace (16 - length blk)%nat with (S (15 - length blk)) by lia.
        cbn [nth].
        assert (Hin : In (nth (15 - length blk) (repeat Byte.x00 (S (15 - length blk))) Byte.x00) (repeat Byte.x00 (S (15 - length blk)))).
        { apply nth_In. rewrite repeat_length. lia. }
        apply repeat_spec in Hin.
        replace (S (15 - length blk))%nat with (16 - length blk)%nat in * by lia.
        rewrite Hin. cbn. lia. }
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (fe1305_from_bytes_Z functions Hfb pt ptmp tv (pad_block blk) _ tr mem1); try assumption. { eexists; ecancel_assumption. } eapply arr_to_wordmap; [ecancel_assumption | rewrite Htv; vm_compute; discriminate]. }
    intros tr2 mem2 rets2 (-> & -> & X & HX & HXb & Hm2).
    eexists. split; [reflexivity|].
    repeat straightline.
    pose proof Hm2 as Hm2b. seprewrite_in (felem_to_bytearray pacc a) Hm2b.
    pose proof (ws2bs_felem_length a) as Hla.
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (fe1305_carry_add_Z functions Hca pacc pacc pt a X _ _ tr2 mem2); try assumption.
        { rewrite Hla. apply size_20. }
        { eexists. ecancel_assumption. }
        { eexists. ecancel_assumption. }
        { eapply arr_to_wordmap; [ecancel_assumption|]. rewrite Hla. vm_compute. discriminate. } }
    intros tr3 mem3 rets3 (-> & -> & A2 & HA2 & HA2b & Hm3).
    eexists. split; [reflexivity|].
    repeat straightline.
    pose proof Hm3 as Hm3b. seprewrite_in (felem_to_bytearray pacc A2) Hm3b.
    pose proof (ws2bs_felem_length A2) as HlA2.
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (fe1305_mul_Z functions Hmu pacc pacc pr A2 r _ _ tr3 mem3).
        { apply relax_bounds. exact HA2b. }
        { apply relax_bounds. exact Hr. }
        { rewrite HlA2. apply size_20. }
        { eexists. ecancel_assumption. }
        { eexists. ecancel_assumption. }
        { eapply arr_to_wordmap; [ecancel_assumption|]. rewrite HlA2. vm_compute. discriminate. } }
    intros tr4 mem4 rets4 (-> & -> & A3 & HA3 & HA3b & Hm4).
    eexists. split; [reflexivity|].
    repeat straightline.
    pose proof Hm4 as Hm4b. seprewrite_in (felem_to_bytearray pt X) Hm4b.
    pose proof (ws2bs_felem_length X) as HlX.
    eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    exists A3. split; [exact HA3b|]. split.
    { rewrite HA3, HA2, HX. unfold pad_block. rewrite pad_value.
      rewrite Z.add_mod_idemp_r by (vm_compute; discriminate).
      rewrite Z.mul_mod_idemp_l by (vm_compute; discriminate). reflexivity. }
    eexists. split; [rewrite HlX; apply size_20|]. ecancel_assumption.
Qed.
  Lemma slu4 j : Z.of_nat j < 2^28 -> Zmod.slu (bits.of_Z 32 (Z.of_nat j)) (Zmod.unsigned (Zmod.of_Z (2^32) 4) mod 2 ^ Z.log2 32) = bits.of_Z 32 (Z.of_nat (16 * j)).
  Proof.
    intro H. assert (E4 : (Zmod.unsigned (Zmod.of_Z (2^32) 4) mod 2 ^ Z.log2 32) = 4) by (vm_compute; reflexivity).
    rewrite E4. apply Zmod.unsigned_inj. rewrite Zmod.unsigned_slu. rewrite !Zmod.unsigned_of_Z.
    change (2^28) with 268435456 in H.
    rewrite (Z.mod_small (Z.of_nat j)) by (change (2^32) with 4294967296; lia).
    rewrite Z.shiftl_mul_pow2 by lia. rewrite Nat2Z.inj_mul. change (2^4) with 16. change (Z.of_nat 16) with 16.
    f_equal. lia.
  Qed.

  Theorem blocks_ok (functions : Interface.map.rep) :
    Interface.map.get functions "p1305_step" = Some (snd step) ->
    Interface.map.get functions "p1305_blocks" = Some (snd blocks) ->
    (forall (pacc pr pt ptmp pmsg n : bits 32) (a r : felem) (tv told blk : list Init.Byte.byte) R tr mem,
      (FElem pacc a * (FElem pr r * (arr pt tv * (arr ptmp told * (arr pmsg blk * R)))))%sep mem ->
      bounded_by tight_bounds a -> bounded_by tight_bounds r ->
      length tv = 20%nat -> length told = 17%nat ->
      Zmod.unsigned n = Z.of_nat (length blk) -> (length blk <= 16)%nat ->
      WeakestPrecondition.call functions "p1305_step" tr mem [pacc; pr; pt; ptmp; pmsg; n]
        (fun tr' mem' rets => rets = [] /\ tr' = tr /\
          exists a' : felem, bounded_by tight_bounds a' /\
            Zmod.unsigned (feval a') = ((Zmod.unsigned (feval a) + block_value (List.map byte.unsigned blk)) * Zmod.unsigned (feval r)) mod p1305 /\
            exists tv', length tv' = 20%nat /\
              (FElem pacc a' * (FElem pr r * (arr pt tv' * (arr ptmp (pad_block blk) * (arr pmsg blk * R)))))%sep mem')) ->
    forall (pacc pr pt ptmp pmsg plen : bits 32) (a r : felem) (tv told msgb : list Init.Byte.byte) R tr mem,
      (FElem pacc a * (FElem pr r * (arr pt tv * (arr ptmp told * (arr pmsg msgb * R)))))%sep mem ->
      bounded_by tight_bounds a -> bounded_by tight_bounds r ->
      length tv = 20%nat -> length told = 17%nat ->
      Zmod.unsigned plen = Z.of_nat (length msgb) -> Z.of_nat (length msgb) < 1000000 ->
      WeakestPrecondition.call functions "p1305_blocks" tr mem [pacc; pr; pt; ptmp; pmsg; plen]
        (fun tr' mem' rets => rets = [] /\ tr' = tr /\
          exists a' : felem, bounded_by tight_bounds a' /\
            Zmod.unsigned (feval a') = fold_left (acc_step (Zmod.unsigned (feval r))) (A.chunk 16 (List.map byte.unsigned msgb)) (Zmod.unsigned (feval a)) /\
            exists tv' told', length tv' = 20%nat /\ length told' = 17%nat /\
              (FElem pacc a' * (FElem pr r * (arr pt tv' * (arr ptmp told' * (arr pmsg msgb * R)))))%sep mem').
  Proof.
    intros Hs Hf Hstep pacc pr pt ptmp pmsg plen a r tv told msgb R tr mem Hm Ha Hr Htv Htold Hn Hb.
    unfold Semantics.call. do 3 eexists. split; [exact Hf|]. cbn [snd].
    eexists. split; [reflexivity|].
    eapply WeakestPreconditionProperties.sound_cmd.
    repeat straightline.
    set (N := length msgb) in *.
    assert (HN : Z.of_nat N < 2 ^ 28) by (change (2^28) with 268435456; subst N; lia).
    set (NB := (N / 16)%nat).
    assert (HNB : Z.of_nat NB <= Z.of_nat N) by (subst NB; apply Nat2Z.inj_le; apply Nat.Div0.div_le_upper_bound; lia).
    assert (Hnb : nb = bits.of_Z 32 (Z.of_nat NB)).
    { subst nb. apply Zmod.unsigned_inj.
      assert (E4 : (Zmod.unsigned (Zmod.of_Z (2^32) 4) mod 2 ^ Z.log2 32) = 4) by (vm_compute; reflexivity).
      rewrite E4. rewrite Zmod.unsigned_sru by lia.
      rewrite Zmod.unsigned_of_Z, Z.mod_small by (split; [lia | change (2^32) with 4294967296; change (2^28) with 268435456 in HN; lia]).
      rewrite Hn, Z.shiftr_div_pow2 by lia. subst NB. rewrite Nat2Z.inj_div. reflexivity. }
    set (L := List.map byte.unsigned msgb).
    set (ur := Zmod.unsigned (feval (felem_to_list r))).
    set (Inv := fun (j : nat) (m : map.rep) =>
      exists (aj : felem) (tvj toldj : list Init.Byte.byte),
        bounded_by tight_bounds (felem_to_list aj) /\ length tvj = 20%nat /\ length toldj = 17%nat /\
        fold_left (acc_step ur) (A.chunk 16 L) (Zmod.unsigned (feval (felem_to_list a)))
        = fold_left (acc_step ur) (A.chunk 16 (skipn (16 * j) L)) (Zmod.unsigned (feval (felem_to_list aj))) /\
        (FElem pacc aj * (FElem pr r * (arr pt tvj * (arr ptmp toldj * (arr pmsg msgb * R)))))%sep m).
    match goal with |- WeakestPrecondition.cmd _ (cmd.while _ ?c) _ _ _ _ => set (body := c) end.
    assert (Hbl : map.get l "nb" = Some (bits.of_Z 32 (Z.of_nat NB))).
    { rewrite <- Hnb. subst l. getl. }
    assert (Hstep' : forall j m tr, (j < NB)%nat -> Inv j m ->
      WeakestPrecondition.cmd functions body tr m (map.put l "t" (bits.of_Z 32 (Z.of_nat j)))
        (fun tr' m' l' => tr' = tr /\ l' = map.put l "t" (bits.of_Z 32 (Z.of_nat (S j))) /\ Inv (S j) m')).
    {
      intros j m0 tr0 Hj Hi.
      destruct Hi as (aj & tvj & toldj & Haj & Hlt & Hlo & Hval & Hmj).
      subst body. repeat straightline.
      assert (HjN : (16 * j + 16 <= N)%nat).
      { pose proof (Nat.Div0.mul_div_le N 16) as Hd. cbv beta in Hj. lia. }
      assert (Hj28 : Z.of_nat j < 2^28) by (change (2^28) with 268435456; change (2^28) with 268435456 in HN; lia).
      unfold args. rewrite slu4 by exact Hj28.
      seprewrite_in (arr_split3 pmsg msgb (16 * j) 16 HjN) Hmj.
      eapply WeakestPreconditionProperties.Proper_call.
      2:{ eapply (Hstep pacc pr pt ptmp _ (bits.of_Z 32 16) aj r tvj toldj (firstn 16 (skipn (16 * j) msgb)) _ tr0 m0); try assumption.
          { ecancel_assumption. }
          { rewrite length_firstn, length_skipn. subst N. rewrite Zmod.unsigned_of_Z_small by (split; lia). lia. }
          { rewrite length_firstn, length_skipn. lia. } }
      intros tr1 m1 rets1 (-> & -> & a' & Ha' & Hv' & tv' & Htv' & Hm1').
      eexists. split; [reflexivity|].
      repeat straightline.
      split.
      { subst l0 t. rewrite map.put_put_same. f_equal. rewrite <- (Zmod.of_Z_add (Z.of_nat j) 1). f_equal. lia. }
      unfold Inv.
      exists a', tv', (pad_block (firstn 16 (skipn (16 * j) msgb))).
      split; [exact Ha'|]. split; [exact Htv'|]. split.
      { unfold pad_block. rewrite length_app. cbn [length]. rewrite repeat_length, length_firstn, length_skipn. lia. }
      split.
      { rewrite Hval.
        assert (Hlen : (0 < length (skipn (16 * j) L))%nat) by (subst L; rewrite length_skipn, length_map; lia).
        rewrite (acc_fold_cons ur _ _ Hlen).
        replace (16 * S j)%nat with (16 + 16 * j)%nat by lia. rewrite <- skipn_skipn.
        f_equal. rewrite Hv'. unfold acc_step. subst L. rewrite <- firstn_map, <- skipn_map. reflexivity. }
      { seprewrite (arr_split3 pmsg msgb (16 * j) 16 HjN). ecancel_assumption. }
    }
    assert (Hinv0 : Inv 0%nat mem).
    { unfold Inv. exists a, tv, told. repeat split; try assumption; try reflexivity. }
    assert (HNBlt : Z.of_nat NB < 2 ^ 32) by (change (2^28) with 268435456 in HN; change (2^32) with 4294967296; lia).
    pose proof (while_counter_var functions body l "nb" NB Inv HNBlt Hbl ltac:(discriminate) Hstep' tr mem 0%nat ltac:(lia) Hinv0) as W.
    eapply WeakestPreconditionProperties.Proper_cmd; [ | exact W ].
    intros tr1 m1 l1 (-> & -> & Hinvn).
    destruct Hinvn as (aj & tvj & toldj & Haj & Hlt & Hlo & Hval & Hmj).
    repeat straightline.
    assert (Hrem : Zmod.unsigned rem = Z.of_nat (N mod 16)).
    { subst rem. rewrite Zmod.unsigned_and_small by (vm_compute; discriminate).
      rewrite Hn. replace (Zmod.unsigned (15 : bits 32)) with (Z.ones 4) by (vm_compute; reflexivity).
      rewrite Z.land_ones by lia. change (2 ^ 4) with 16. symmetry; exact (Nat2Z.inj_mod N 16). }
    assert (HNmod : (N mod 16 < 16)%nat) by (apply Nat.mod_upper_bound; lia).
    assert (Hdm : N = (16 * NB + N mod 16)%nat) by (subst NB; pose proof (Nat.div_mod_eq N 16); lia).
    eexists. split.
    { cbv [WeakestPrecondition.dexpr WeakestPrecondition.expr WeakestPrecondition.expr_body WeakestPrecondition.get dlet.dlet].
      eexists. split; [getl|]. reflexivity. }
    split; intros Hz.
    - (* bloc partiel *)
      assert (Hrpos : (0 < N mod 16)%nat).
      { rewrite Hrem in Hz. lia. }
      repeat straightline.
      assert (Hk : (16 * NB + N mod 16 <= N)%nat) by lia.
      unfold args. rewrite Hnb, slu4 by (change (2^28) with 268435456 in HN; change (2^28) with 268435456; lia).
      seprewrite_in (arr_split3 pmsg msgb (16 * NB) (N mod 16) Hk) Hmj.
      eapply WeakestPreconditionProperties.Proper_call.
      2:{ eapply (Hstep pacc pr pt ptmp _ rem aj r tvj toldj (firstn (N mod 16) (skipn (16 * NB) msgb)) _ tr m1); try assumption.
          { ecancel_assumption. }
          { rewrite length_firstn, length_skipn. rewrite Hrem. lia. }
          { rewrite length_firstn, length_skipn. lia. } }
      intros tr2 m2 rets2 (-> & -> & a' & Ha' & Hv' & tv' & Htv' & Hm2).
      eexists. split; [reflexivity|].
      repeat straightline.
      assert (Hlenr : length (skipn (16 * NB) msgb) = (N mod 16)%nat) by (rewrite length_skipn; lia).
      assert (Hblk : firstn (N mod 16) (skipn (16 * NB) msgb) = skipn (16 * NB) msgb) by (apply firstn_all2; lia).
      exists []. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      exists a'. split; [exact Ha'|]. split.
      { rewrite Hv', Hval.
        assert (HsL : skipn (16 * NB) L = List.map byte.unsigned (skipn (16 * NB) msgb)) by (subst L; rewrite skipn_map; reflexivity).
        rewrite HsL. rewrite Hblk.
        assert (Hlt16 : (length (List.map byte.unsigned (skipn (16 * NB) msgb)) <= 16)%nat) by (rewrite length_map; lia).
        assert (Hne : List.map byte.unsigned (skipn (16 * NB) msgb) <> []) by (intro E; apply (f_equal (@length Z)) in E; rewrite length_map, Hlenr in E; change (length (@nil Z)) with 0%nat in E; lia).
        set (T := List.map byte.unsigned (skipn (16 * NB) msgb)) in *. clearbody T.
        rewrite (chunk_cons 16 T ltac:(lia) Hne). rewrite (firstn_all2 T Hlt16). rewrite (skipn_all2 T Hlt16).
        cbn [fold_left A.chunk A.chunks]. unfold acc_step. reflexivity. }
      exists tv', (pad_block (firstn (N mod 16) (skipn (16 * NB) msgb))). split; [exact Htv'|]. split.
      { unfold pad_block. rewrite length_app. cbn [length]. rewrite repeat_length, length_firstn. lia. }
      { seprewrite (arr_split3 pmsg msgb (16 * NB) (N mod 16) Hk). ecancel_assumption. }
    - (* pas de bloc partiel *)
      assert (Hr0 : N mod 16 = 0%nat).
      { rewrite Hrem in Hz. lia. }
      repeat straightline.
      exists []. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      exists aj. split; [exact Haj|]. split.
      { rewrite Hval.
        assert (HsL : skipn (16 * NB) L = []) by (apply skipn_all2; subst L; rewrite length_map; lia).
        rewrite HsL. reflexivity. }
      exists tvj, toldj. repeat split; try assumption.
Qed.
  Ltac ldstep kbl :=
    eexists; split;
    [ cbv [WeakestPrecondition.dexpr WeakestPrecondition.expr WeakestPrecondition.expr_body WeakestPrecondition.load WeakestPrecondition.get WeakestPrecondition.literal dlet.dlet];
      eexists; split; [getl|];
      eexists; split;
      [ cbn [interp_binop]; erewrite arr_load; [reflexivity | ecancel_assumption | rewrite kbl; vm_compute; reflexivity]
      | reflexivity ]
    | ].

  Ltac cstep k kbl H :=
    ldstep kbl;
    eapply (arr_store_k _ _ _ _ _ _ _ k); [ eassumption | vm_compute; reflexivity
      | match goal with |- (k < length ?L)%nat => let H := fresh in assert (H : length L = 17%nat) by lenS; rewrite H; vm_compute; lia end
      | let m' := fresh "m" in let Hm' := fresh "Hm" in intros m' Hm' ];
    clear H; rename Hm0 into H.

  Theorem clamp_ok (functions : Interface.map.rep) :
    Interface.map.get functions "p1305_clamp" = Some (snd clamp) ->
    forall (tmp key : bits 32) (told kb : list Init.Byte.byte) R tr mem,
      (arr tmp told * (arr key kb * R))%sep mem -> length told = 17%nat -> length kb = 16%nat ->
      WeakestPrecondition.call functions "p1305_clamp" tr mem [tmp; key]
        (fun tr' mem' rets => rets = [] /\ tr' = tr /\
          (arr tmp (clampb kb) * (arr key kb * R))%sep mem').
  Proof.
    intros Hf tmp key told kb R tr mem Hm Hl Hk.
    unfold Semantics.call. do 3 eexists. split; [exact Hf|]. cbn [snd].
    eexists. split; [reflexivity|].
    eapply WeakestPreconditionProperties.sound_cmd.
    pose proof Hk as Hk0.
    do 17 (destruct told as [|?t told]; [cbn in Hl; discriminate|]). destruct told; [|cbn in Hl; discriminate].
    do 16 (destruct kb as [|?k kb]; [cbn in Hk; discriminate|]). destruct kb; [|cbn in Hk; discriminate].
    repeat straightline.
    cstep 0%nat Hk0 Hm. repeat straightline. cstep 1%nat Hk0 Hm. repeat straightline. cstep 2%nat Hk0 Hm. repeat straightline.
    cstep 3%nat Hk0 Hm. repeat straightline. cstep 4%nat Hk0 Hm. repeat straightline. cstep 5%nat Hk0 Hm. repeat straightline.
    cstep 6%nat Hk0 Hm. repeat straightline. cstep 7%nat Hk0 Hm. repeat straightline. cstep 8%nat Hk0 Hm. repeat straightline.
    cstep 9%nat Hk0 Hm. repeat straightline. cstep 10%nat Hk0 Hm. repeat straightline. cstep 11%nat Hk0 Hm. repeat straightline.
    cstep 12%nat Hk0 Hm. repeat straightline. cstep 13%nat Hk0 Hm. repeat straightline. cstep 14%nat Hk0 Hm. repeat straightline.
    cstep 15%nat Hk0 Hm. repeat straightline.
    eapply (arr_store_k _ _ _ _ _ _ _ 16%nat); [ eassumption | vm_compute; reflexivity | cbn; lia | intros m16 Hm16 ].
    eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    match goal with H : (arr tmp ?L * _)%sep m16 |- (arr tmp (clampb ?kb) * _)%sep m16 =>
      replace (clampb kb) with L; [ exact H | ] end.
    unfold clampb. cbn [combine List.map mask_list fst snd app setnth firstn skipn nth].
    rewrite !elem_and by lia.
    reflexivity.
Qed.
End Proofs.
