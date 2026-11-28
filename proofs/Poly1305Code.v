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

Lemma mask_bytes_range m : In m mask_list -> 0 <= m < 256.
Proof. unfold mask_list. intros H. repeat (destruct H as [<-|H]; [lia|]). contradiction. Qed.

Lemma map_unsigned_clamp (kb : list Init.Byte.byte) (ms : list Z) : (forall m, In m ms -> 0 <= m < 256) ->
  List.map byte.unsigned (List.map (fun p : Init.Byte.byte * Z => byte.of_Z (Z.land (byte.unsigned (fst p)) (snd p))) (combine kb ms))
  = List.map (fun p : Z * Z => Z.land (fst p) (snd p)) (combine (List.map byte.unsigned kb) ms).
Proof.
  revert ms. induction kb as [|k kb IH]; intros [|m ms] Hm; cbn [combine List.map]; try reflexivity.
  rewrite IH by (intros y Hy; apply Hm; right; exact Hy). f_equal.
  pose proof (byte.unsigned_range k). pose proof (Hm m (or_introl eq_refl)).
  change (2^8) with 256 in *.
  pose proof (land_byte (byte.unsigned k) m ltac:(lia) ltac:(lia)).
  cbn [fst snd]. rewrite byte.unsigned_of_Z. unfold byte.wrap. rewrite Z.mod_small by (change (2^8) with 256; lia). reflexivity.
Qed.

Lemma clamp_val (kb : list Init.Byte.byte) : length kb = 16%nat ->
  A.le_to_Z (List.map byte.unsigned (clampb kb)) = Z.land (A.le_to_Z (List.map byte.unsigned kb)) P.clamp_mask.
Proof.
  intro Hk. unfold clampb. rewrite List.map_app, map_unsigned_clamp by exact mask_bytes_range.
  rewrite le_to_Z_app. cbn [List.map A.le_to_Z]. change (byte.unsigned Byte.x00) with 0.
  rewrite le_land.
  - replace P.clamp_mask with (A.le_to_Z mask_list) by (vm_compute; reflexivity). lia.
  - rewrite length_map, Hk. reflexivity.
  - intros x Hx. apply in_map_iff in Hx. destruct Hx as (b & <- & _). pose proof (byte.unsigned_range b). change (2^8) with 256 in *. lia.
  - exact mask_bytes_range.
Qed.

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

(** Fin : tmp := octets de [acc] (17), puis out := (acc + s) mod 2^128 sur 16 octets, octet par octet avec retenue. *)
Definition finish : string * func :=
  ("p1305_finish", (["out"; "acc"; "tmp"; "s"], [], bedrock_func_body:(
    coq:(cmd.call [] "fe1305_to_bytes" [expr.var "tmp"; expr.var "acc"]);
    n = $16;
    c = $0;
    t = $0;
    while (t < n) {
      store1(out + t, (load1(tmp + t) + load1(s + t) + c) & $255);
      c = (load1(tmp + t) + load1(s + t) + c) >> $8;
      t = t + $1
    }))).


Lemma wob_unsigned (b : Init.Byte.byte) : Zmod.unsigned (word_of_byte b : bits 32) = byte.unsigned b.
Proof.
  pose proof (byte.unsigned_range b). change (2^8) with 256 in *.
  rewrite bits.unsigned_of_Z, Z.mod_small by (change (2^32) with 4294967296; lia). reflexivity.
Qed.

Lemma wsum_low (b1 b2 : Init.Byte.byte) cc :
  0 <= cc <= 1 ->
  Zmod.unsigned (Zmod.and (word_of_byte b1 + word_of_byte b2 + bits.of_Z 32 cc : bits 32)%Zmod (bits.of_Z 32 255))
  = (byte.unsigned b1 + byte.unsigned b2 + cc) mod 256.
Proof.
  intro Hc. pose proof (byte.unsigned_range b1). pose proof (byte.unsigned_range b2).
  change (2^8) with 256 in *.
  rewrite Zmod.unsigned_and_small by (vm_compute; discriminate).
  rewrite !Zmod.unsigned_add, !wob_unsigned, !bits.unsigned_of_Z.
  set (u1 := byte.unsigned b1) in *. set (u2 := byte.unsigned b2) in *.
  rewrite (Z.mod_small cc (2^32)) by (change (2^32) with 4294967296; lia).
  rewrite (Z.mod_small (u1 + u2) (2^32)) by (change (2^32) with 4294967296; lia).
  rewrite (Z.mod_small (u1 + u2 + cc) (2^32)) by (change (2^32) with 4294967296; lia).
  rewrite (Z.mod_small 255 (2^32)) by (change (2^32) with 4294967296; lia).
  replace 255 with (Z.ones 8) by reflexivity. rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma wsum_carry (b1 b2 : Init.Byte.byte) cc :
  0 <= cc <= 1 ->
  Zmod.unsigned (Zmod.sru (word_of_byte b1 + word_of_byte b2 + bits.of_Z 32 cc : bits 32)%Zmod (Zmod.unsigned (Zmod.of_Z (2^32) 8) mod 2 ^ Z.log2 32))
  = (byte.unsigned b1 + byte.unsigned b2 + cc) / 256.
Proof.
  intro Hc. pose proof (byte.unsigned_range b1). pose proof (byte.unsigned_range b2).
  change (2^8) with 256 in *.
  assert (E8 : (Zmod.unsigned (Zmod.of_Z (2^32) 8) mod 2 ^ Z.log2 32) = 8) by (vm_compute; reflexivity).
  rewrite E8. rewrite Zmod.unsigned_sru by lia.
  rewrite !Zmod.unsigned_add, !wob_unsigned, !bits.unsigned_of_Z.
  set (u1 := byte.unsigned b1) in *. set (u2 := byte.unsigned b2) in *.
  rewrite (Z.mod_small cc (2^32)) by (change (2^32) with 4294967296; lia).
  rewrite (Z.mod_small (u1 + u2) (2^32)) by (change (2^32) with 4294967296; lia).
  rewrite (Z.mod_small (u1 + u2 + cc) (2^32)) by (change (2^32) with 4294967296; lia).
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma carryc_01 a s c : 0 <= c <= 1 -> (forall x, In x a -> 0 <= x < 256) -> (forall x, In x s -> 0 <= x < 256) ->
  0 <= carryc a s c <= 1.
Proof.
  revert s c. induction a as [|u a IH]; intros [|v s] c Hc Ha Hs; cbn [carryc]; try lia.
  apply IH.
  - pose proof (Ha u (or_introl eq_refl)). pose proof (Hs v (or_introl eq_refl)).
    split; [apply Z.div_pos; lia | ]. apply Z.lt_succ_r. apply Z.div_lt_upper_bound; lia.
  - intros x Hx; apply Ha; right; exact Hx.
  - intros x Hx; apply Hs; right; exact Hx.
Qed.

Lemma setnth_out (Pa : list Z) y (ob : list Init.Byte.byte) j :
  length Pa = j -> (j < length ob)%nat ->
  setnth j (byte.of_Z y) (List.app (List.map byte.of_Z Pa) (skipn j ob)) = List.app (List.map byte.of_Z (List.app Pa [y])) (skipn (S j) ob).
Proof.
  intros Hl Hj. unfold setnth.
  assert (Hm : length (List.map byte.of_Z Pa) = j) by (rewrite length_map; exact Hl).
  rewrite firstn_app, Hm, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2 by lia.
  rewrite skipn_app, Hm. rewrite skipn_all2 by lia.
  replace (S j - j)%nat with 1%nat by lia. cbn [app]. rewrite skipn_skipn. rewrite List.map_app. cbn [List.map].
  rewrite <- app_assoc. cbn [app]. replace (1 + j)%nat with (S j) by lia. reflexivity.
Qed.


Lemma length_Z_to_le' n x : length (A.Z_to_le x n) = n.
Proof. revert x; induction n; intro x; [reflexivity|]. cbn. f_equal. apply IHn. Qed.

Lemma finish_value (bs sb ob : list Init.Byte.byte) ua :
  length bs = 17%nat -> length sb = 16%nat -> length ob = 16%nat ->
  List.map byte.unsigned bs = A.Z_to_le ua 17 ->
  List.app (List.map byte.of_Z (addc (firstn 16 (List.map byte.unsigned (firstn 16 bs))) (firstn 16 (List.map byte.unsigned sb)) 0)) (skipn 16 ob)
  = List.map byte.of_Z (A.Z_to_le (ua + A.le_to_Z (List.map byte.unsigned sb)) 16).
Proof.
  intros Hb Hs Ho Hm.
  assert (E1 : List.map byte.unsigned (firstn 16 bs) = A.Z_to_le ua 16).
  { rewrite <- firstn_map, Hm. apply firstn_Z_to_le. lia. }
  rewrite E1.
  assert (Hl16 : length (A.Z_to_le ua 16) = 16%nat) by apply length_Z_to_le'.
  rewrite firstn_all2 by lia.
  assert (E2 : firstn 16 (List.map byte.unsigned sb) = List.map byte.unsigned sb) by (apply firstn_all2; rewrite length_map; lia).
  rewrite E2. rewrite (skipn_all2 ob) by lia. rewrite app_nil_r.
  assert (Hls : length (List.map byte.unsigned sb) = 16%nat) by (rewrite length_map; exact Hs).
  rewrite (addc_Z_to_le (A.Z_to_le ua 16) (List.map byte.unsigned sb) 0) by first [ (rewrite Hl16, Hls; reflexivity) | lia | (intros x Hx; eapply in_Z_to_le; exact Hx) | (intros x Hx; apply in_map_iff in Hx; destruct Hx as (b & <- & _); pose proof (byte.unsigned_range b); change (2^8) with 256 in *; lia) ].
  rewrite Hl16, le_Z_to_le, tag_bytes. reflexivity.
Qed.

(** Poly1305 complet : [acc], [r], [ts] : zones de 20 octets, [tmp] : zone de 17 octets, fournies par l'appelant. *)
Definition poly1305_fn : string * func :=
  ("p1305", (["out"; "key"; "msg"; "len"; "acc"; "r"; "ts"; "tmp"], [], bedrock_func_body:(
    coq:(cmd.call [] "p1305_clamp" [expr.var "tmp"; expr.var "key"]);
    coq:(cmd.call [] "fe1305_from_bytes" [expr.var "r"; expr.var "tmp"]);
    coq:(cmd.call [] "p1305_zero17" [expr.var "tmp"]);
    coq:(cmd.call [] "fe1305_from_bytes" [expr.var "acc"; expr.var "tmp"]);
    coq:(cmd.call [] "p1305_blocks" [expr.var "acc"; expr.var "r"; expr.var "ts"; expr.var "tmp"; expr.var "msg"; expr.var "len"]);
    coq:(cmd.call [] "p1305_finish" [expr.var "out"; expr.var "acc"; expr.var "tmp"; expr.op bopname.add (expr.var "key") (expr.literal 16)])))).

Lemma map_unsigned_of_Z (l : list Z) : (forall x, In x l -> 0 <= x < 256) ->
  List.map byte.unsigned (List.map byte.of_Z l) = l.
Proof.
  induction l as [|x l IH]; intro H; [reflexivity|]. cbn [List.map].
  rewrite IH by (intros y Hy; apply H; right; exact Hy). f_equal.
  pose proof (H x (or_introl eq_refl)). rewrite byte.unsigned_of_Z. unfold byte.wrap.
  rewrite Z.mod_small by (change (2^8) with 256; lia). reflexivity.
Qed.

Lemma land_mask_lt' a : 0 <= a -> 0 <= Z.land a P.clamp_mask < P.p1305.
Proof.
  intro Ha. split; [apply Z.land_nonneg; right; vm_compute; discriminate|].
  assert (Hm : Z.log2 P.clamp_mask = 123) by (vm_compute; reflexivity).
  assert (Hp : 2^124 < P.p1305) by (vm_compute; reflexivity).
  destruct (Z.eq_dec (Z.land a P.clamp_mask) 0) as [H0 | Hn0].
  - rewrite H0. vm_compute. reflexivity.
  - assert (Hpos : 0 < Z.land a P.clamp_mask) by (pose proof (Z.land_nonneg a P.clamp_mask); lia).
    pose proof (Z.log2_land a P.clamp_mask Ha ltac:(vm_compute; discriminate)) as Hl.
    assert (Hlt : Z.log2 (Z.land a P.clamp_mask) < 124) by (pose proof (Z.le_min_r (Z.log2 a) (Z.log2 P.clamp_mask)); lia).
    apply Z.log2_lt_pow2 in Hlt; [lia | exact Hpos].
Qed.

Lemma length_clamp_part kb : length kb = 16%nat ->
  length (List.map (fun p : Init.Byte.byte * Z => byte.of_Z (Z.land (byte.unsigned (fst p)) (snd p))) (combine kb mask_list)) = 16%nat.
Proof. intro H. rewrite length_map, length_combine, H. change (length mask_list) with 16%nat. reflexivity. Qed.

Lemma length_clampb kb : length kb = 16%nat -> length (clampb kb) = 17%nat.
Proof. intro H. unfold clampb. rewrite length_app, length_clamp_part by exact H. reflexivity. Qed.

Lemma bib_clampb kb : length kb = 16%nat -> Field.bytes_in_bounds (clampb kb).
Proof.
  intro H. apply bytes_in_bounds_17; [apply length_clampb; exact H|].
  unfold clampb.
  pose proof (nth_middle (List.map (fun p : Init.Byte.byte * Z => byte.of_Z (Z.land (byte.unsigned (fst p)) (snd p))) (combine kb mask_list)) [] Byte.x00 Byte.x00) as E.
  rewrite (length_clamp_part kb H) in E. cbn [app] in E. rewrite E. change (byte.unsigned Byte.x00) with 0. lia.
Qed.

Lemma bib_zeros : Field.bytes_in_bounds (repeat Byte.x00 17).
Proof. apply bytes_in_bounds_17; [apply repeat_length | change (nth 16 (repeat Byte.x00 17) Byte.x00) with Byte.x00; change (byte.unsigned Byte.x00) with 0; lia]. Qed.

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
  Lemma put_cc_t {L : map.map string (bits 32)} {Lok : map.ok L} (l0 : L) cv jv v j' :
    map.put (map.put (map.put (map.put l0 "c" cv) "t" jv) "c" v) "t" j' = map.put (map.put l0 "c" v) "t" j'.
  Proof.
    rewrite (map.put_put_diff (map.put l0 "c" cv) "t" "c" jv v) by discriminate.
    rewrite map.put_put_same. rewrite map.put_put_same. reflexivity.
  Qed.
  Theorem finish_ok (functions : Interface.map.rep) :
    Interface.map.get functions "fe1305_to_bytes" = Some fe1305_to_bytes ->
    Interface.map.get functions "p1305_finish" = Some (snd finish) ->
    forall (pout pacc ptmp ps : bits 32) (a : felem) (ob tb sb : list Init.Byte.byte) R tr mem,
      (FElem pacc a * (arr ptmp tb * (arr pout ob * (arr ps sb * R))))%sep mem ->
      bounded_by tight_bounds a -> length tb = 17%nat -> length ob = 16%nat -> length sb = 16%nat ->
      WeakestPrecondition.call functions "p1305_finish" tr mem [pout; pacc; ptmp; ps]
        (fun tr' mem' rets => rets = [] /\ tr' = tr /\
          exists tb', length tb' = 17%nat /\
            (FElem pacc a * (arr ptmp tb' * (arr pout (List.map byte.of_Z (A.Z_to_le (Zmod.unsigned (feval a) + A.le_to_Z (List.map byte.unsigned sb)) 16))
              * (arr ps sb * R))))%sep mem').
  Proof.
    intros Htb Hf pout pacc ptmp ps a ob tb sb R tr mem Hm Ha Hltb Hlob Hlsb.
    unfold Semantics.call. do 3 eexists. split; [exact Hf|]. cbn [snd].
    eexists. split; [reflexivity|].
    eapply WeakestPreconditionProperties.sound_cmd.
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (fe1305_to_bytes_Z functions Htb ptmp pacc tb a _ tr mem); try assumption.
        { ecancel_assumption. }
        { eexists. ecancel_assumption. } }
    intros tr1 mem1 rets1 (-> & -> & bs & Hbs & Hm1 & Hbb).
    eexists. split; [reflexivity|].
    repeat straightline.
    pose proof (f_equal (@length Z) Hbs) as Hlbs.
    rewrite length_map in Hlbs. 
    assert (Hlbs' : length bs = 17%nat) by (rewrite Hlbs; apply length_Z_to_le').
    set (l0' := #{ "out" => pout; "acc" => pacc; "tmp" => ptmp; "s" => ps; "n" => n }#).
    match goal with |- WeakestPrecondition.cmd _ (cmd.while _ ?c) _ _ _ _ => set (body := c) end.
    assert (Hstep : forall (j : nat) (cv : bits 32) (m : map.rep) (tr0 : trace), (j < 16)%nat ->
      (cv = bits.of_Z 32 (carryc (firstn j (List.map byte.unsigned (firstn 16 bs))) (firstn j (List.map byte.unsigned sb)) 0) /\
       (FElem pacc a * (arr ptmp bs * (arr pout (List.map byte.of_Z (addc (firstn j (List.map byte.unsigned (firstn 16 bs))) (firstn j (List.map byte.unsigned sb)) 0) ++ skipn j ob) * (arr ps sb * R))))%sep m) ->
      WeakestPrecondition.cmd functions body tr0 m (lc l0' j cv)
        (fun tr' m' l' => tr' = tr0 /\ exists cv', l' = lc l0' (S j) cv' /\
          (cv' = bits.of_Z 32 (carryc (firstn (S j) (List.map byte.unsigned (firstn 16 bs))) (firstn (S j) (List.map byte.unsigned sb)) 0) /\
           (FElem pacc a * (arr ptmp bs * (arr pout (List.map byte.of_Z (addc (firstn (S j) (List.map byte.unsigned (firstn 16 bs))) (firstn (S j) (List.map byte.unsigned sb)) 0) ++ skipn (S j) ob) * (arr ps sb * R))))%sep m')) ).
    {
      intros j cv m0 tr0 Hj [Hcv Hmj]. subst body. unfold lc. repeat straightline.
      assert (HjA : (j < length (List.map byte.unsigned (firstn 16 bs)))%nat) by (rewrite length_map, length_firstn; lia).
      assert (HjS : (j < length sb)%nat) by lia.
      Local Ltac bnd := rewrite Zmod.unsigned_of_Z_small by (split; [lia | change (2^32) with 4294967296; lia]); lia.
      Local Ltac evx := repeat first
        [ (eexists; split; [getl|])
        | (eexists; split; [ cbn [interp_binop]; erewrite arr_load; [reflexivity | ecancel_assumption | bnd] | ]) ].
      eexists. split.
      { cbv [WeakestPrecondition.dexpr WeakestPrecondition.expr WeakestPrecondition.expr_body WeakestPrecondition.load WeakestPrecondition.get WeakestPrecondition.literal dlet.dlet].
        cbv [l0']. evx. reflexivity. }
      assert (HlA : length (firstn j (List.map byte.unsigned (firstn 16 bs))) = j) by (rewrite length_firstn, length_map, length_firstn; lia).
      assert (HlS : length (firstn j (List.map byte.unsigned sb)) = j) by (rewrite length_firstn, length_map; lia).
      assert (HlO : length (List.map byte.of_Z (addc (firstn j (List.map byte.unsigned (firstn 16 bs))) (firstn j (List.map byte.unsigned sb)) 0) ++ skipn j ob) = 16%nat).
      { rewrite length_app, length_map, length_addc by lia. rewrite length_skipn. lia. }
      eapply arr_store; [ ecancel_assumption | | ].
      { rewrite HlO. subst a0. rewrite Zmod.unsigned_of_Z_small by (split; [lia | change (2^32) with 4294967296; lia]). lia. }
      intros m1 Hmo.
      repeat straightline.
      eexists. split.
      { cbv [WeakestPrecondition.dexpr WeakestPrecondition.expr WeakestPrecondition.expr_body WeakestPrecondition.load WeakestPrecondition.get WeakestPrecondition.literal dlet.dlet].
        cbv [l0']. evx. reflexivity. }
      repeat straightline.
      assert (Hidx : Z.to_nat (Zmod.unsigned (Zmod.of_Z (2^32) (Z.of_nat j))) = j).
      { rewrite Zmod.unsigned_of_Z_small by (split; [lia | change (2^32) with 4294967296; lia]). apply Nat2Z.id. }
      set (A := List.map byte.unsigned (firstn 16 bs)) in *.
      set (S0 := List.map byte.unsigned sb) in *.
      set (cc := carryc (firstn j A) (firstn j S0) 0) in *.
      assert (HrA : forall x, In x (firstn j A) -> 0 <= x < 256).
      { intros x Hx. assert (Hx' : In x A) by (rewrite <- (firstn_skipn j A); apply in_or_app; left; exact Hx).
        subst A. apply in_map_iff in Hx'. destruct Hx' as (b & <- & _). pose proof (byte.unsigned_range b). change (2^8) with 256 in *. lia. }
      assert (HrS : forall x, In x (firstn j S0) -> 0 <= x < 256).
      { intros x Hx. assert (Hx' : In x S0) by (rewrite <- (firstn_skipn j S0); apply in_or_app; left; exact Hx).
        subst S0. apply in_map_iff in Hx'. destruct Hx' as (b & <- & _). pose proof (byte.unsigned_range b). change (2^8) with 256 in *. lia. }
      assert (Hcc : 0 <= cc <= 1) by (apply carryc_01; [lia | exact HrA | exact HrS]).
      subst cv.
      assert (HAj : (j < length A)%nat) by (subst A; rewrite length_map, length_firstn; lia).
      assert (HSj : (j < length S0)%nat) by (subst S0; rewrite length_map; lia).
      assert (HxA : nth j A 0 = byte.unsigned (nth j bs Byte.x00)).
      { subst A. rewrite (nth_indep _ 0 (byte.unsigned Byte.x00)) by (rewrite length_map, length_firstn; lia).
        rewrite map_nth. f_equal. apply nth_firstn_lt. lia. }
      assert (HyS : nth j S0 0 = byte.unsigned (nth j sb Byte.x00)).
      { subst S0. rewrite (nth_indep _ 0 (byte.unsigned Byte.x00)) by (rewrite length_map; lia). rewrite map_nth. reflexivity. }
      assert (HlPA : length (firstn j A) = j) by (rewrite length_firstn; lia).
      assert (HlPS : length (firstn j S0) = j) by (rewrite length_firstn; lia).
      rewrite (firstn_S_nth 0 j A HAj), (firstn_S_nth 0 j S0 HSj), HxA, HyS.
      rewrite carryc_snoc by lia. rewrite addc_snoc by lia.
      rewrite Hidx in Hmo.
      rewrite (wsum_low (nth j bs Byte.x00) (nth j sb Byte.x00) cc Hcc) in Hmo.
      rewrite (setnth_out (addc (firstn j A) (firstn j S0) 0) _ ob j) in Hmo by (try rewrite length_addc; lia).
      assert (Hsru : Zmod.sru (word_of_byte (nth j bs Byte.x00) + word_of_byte (nth j sb Byte.x00) + bits.of_Z 32 cc : bits 32)%Zmod (Zmod.unsigned (Zmod.of_Z (2^32) 8) mod 2 ^ Z.log2 32)
                    = bits.of_Z 32 ((byte.unsigned (nth j bs Byte.x00) + byte.unsigned (nth j sb Byte.x00) + cc) / 256)).
      { apply Zmod.unsigned_inj. rewrite (wsum_carry (nth j bs Byte.x00) (nth j sb Byte.x00) cc Hcc).
        rewrite bits.unsigned_of_Z. pose proof (byte.unsigned_range (nth j bs Byte.x00)). pose proof (byte.unsigned_range (nth j sb Byte.x00)).
        change (2^8) with 256 in *. rewrite Z.mod_small by (change (2^32) with 4294967296; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]). reflexivity. }
      exists (bits.of_Z 32 ((byte.unsigned (nth j bs Byte.x00) + byte.unsigned (nth j sb Byte.x00) + cc) / 256)).
      split; [|split; [reflexivity|]].
      { subst l0 t l. rewrite Hidx. cbn [Zmod.unsigned] in Hsru.
        match goal with |- context [Zmod.sru _ ?sh] => change sh with (Zmod.unsigned (Zmod.of_Z (2^32) 8) mod 2 ^ Z.log2 32) end.
        rewrite Hsru. rewrite put_cc_t. f_equal. rewrite <- (Zmod.of_Z_add (Z.of_nat j) 1). f_equal. lia. }
      { ecancel_assumption. }
    }
    set (Inv := fun (j : nat) (cv : bits 32) (m : map.rep) =>
      (cv = bits.of_Z 32 (carryc (firstn j (List.map byte.unsigned (firstn 16 bs))) (firstn j (List.map byte.unsigned sb)) 0) /\
       (FElem pacc a * (arr ptmp bs * (arr pout (List.map byte.of_Z (addc (firstn j (List.map byte.unsigned (firstn 16 bs))) (firstn j (List.map byte.unsigned sb)) 0) ++ skipn j ob) * (arr ps sb * R))))%sep m)).
    assert (Hinv0 : Inv 0%nat (bits.of_Z 32 0) mem1).
    { unfold Inv. split; [reflexivity|]. cbn [firstn addc List.map app skipn]. ecancel_assumption. }
    assert (HN16 : Z.of_nat 16 < 2 ^ 32) by (vm_compute; reflexivity).
    assert (Hb16 : map.get l0' "n" = Some (bits.of_Z 32 (Z.of_nat 16))) by (cbv [l0']; getl).
    pose proof (while_counter_c functions body l0' "n" 16%nat Inv HN16 Hb16 ltac:(discriminate) ltac:(discriminate) Hstep tr1 mem1 0%nat (bits.of_Z 32 0) ltac:(lia) Hinv0) as W.
    eapply WeakestPreconditionProperties.Proper_cmd; [ | exact W ].
    intros tr2 m2 l2 (-> & cv16 & -> & Hcv & Hm2).
    eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    exists bs. split; [exact Hlbs'|].
    rewrite (finish_value bs sb ob (Zmod.unsigned (feval (felem_to_list a))) Hlbs' Hlsb Hlob Hbs) in Hm2.
    ecancel_assumption.
Qed.
  Theorem poly1305_ok (functions : Interface.map.rep) :
    Interface.map.get functions "p1305_zero17" = Some (snd zero17) ->
    Interface.map.get functions "p1305_clamp" = Some (snd clamp) ->
    Interface.map.get functions "p1305_finish" = Some (snd finish) ->
    Interface.map.get functions "p1305_blocks" = Some (snd blocks) ->
    Interface.map.get functions "p1305" = Some (snd poly1305_fn) ->
    Interface.map.get functions "fe1305_from_bytes" = Some fe1305_from_bytes ->
    Interface.map.get functions "fe1305_to_bytes" = Some fe1305_to_bytes ->
    (forall (pacc pr pt ptmp pmsg plen : bits 32) (a r : felem) (tv told msgb : list Init.Byte.byte) R tr mem,
      (FElem pacc a * (FElem pr r * (arr pt tv * (arr ptmp told * (arr pmsg msgb * R)))))%sep mem ->
      bounded_by tight_bounds a -> bounded_by tight_bounds r ->
      length tv = 20%nat -> length told = 17%nat ->
      Zmod.unsigned plen = Z.of_nat (length msgb) -> Z.of_nat (length msgb) < 1000000 ->
      WeakestPrecondition.call functions "p1305_blocks" tr mem [pacc; pr; pt; ptmp; pmsg; plen]
        (fun tr' mem' rets => rets = [] /\ tr' = tr /\
          exists a' : felem, bounded_by tight_bounds a' /\
            Zmod.unsigned (feval a') = fold_left (acc_step (Zmod.unsigned (feval r))) (A.chunk 16 (List.map byte.unsigned msgb)) (Zmod.unsigned (feval a)) /\
            exists tv' told', length tv' = 20%nat /\ length told' = 17%nat /\
              (FElem pacc a' * (FElem pr r * (arr pt tv' * (arr ptmp told' * (arr pmsg msgb * R)))))%sep mem')) ->
    forall (pout pkey pmsg plen pacc pr pts ptmp : bits 32) (ob kb msgb accb rb tsb tb : list Init.Byte.byte) R tr mem,
      (arr pout ob * (arr pkey kb * (arr pmsg msgb * (arr pacc accb * (arr pr rb * (arr pts tsb * (arr ptmp tb * R)))))))%sep mem ->
      length ob = 16%nat -> length kb = 32%nat -> length accb = 20%nat -> length rb = 20%nat -> length tsb = 20%nat -> length tb = 17%nat ->
      Zmod.unsigned plen = Z.of_nat (length msgb) -> Z.of_nat (length msgb) < 1000000 ->
      WeakestPrecondition.call functions "p1305" tr mem [pout; pkey; pmsg; plen; pacc; pr; pts; ptmp]
        (fun tr' mem' rets => rets = [] /\ tr' = tr /\
          exists tag, List.map byte.unsigned tag = P.poly1305 (List.map byte.unsigned kb) (List.map byte.unsigned msgb) /\
          exists accb' rb' tsb' tb', length accb' = 20%nat /\ length rb' = 20%nat /\ length tsb' = 20%nat /\ length tb' = 17%nat /\
            (arr pout tag * (arr pkey kb * (arr pmsg msgb * (arr pacc accb' * (arr pr rb' * (arr pts tsb' * (arr ptmp tb' * R)))))))%sep mem').
  Proof.
    intros Hz Hcl Hfin Hbl Hf Hfb Htb Hblocks pout pkey pmsg plen pacc pr pts ptmp ob kb msgb accb rb tsb tb R tr mem Hm Hob Hkb Hacc Hrb Hts Htb17 Hn Hb.
    unfold Semantics.call. do 3 eexists. split; [exact Hf|]. cbn [snd].
    eexists. split; [reflexivity|].
    eapply WeakestPreconditionProperties.sound_cmd.
    repeat straightline.
    assert (Hk16 : length (firstn 16 kb) = 16%nat) by (rewrite length_firstn; lia).
    assert (Hk16' : length (skipn 16 kb) = 16%nat) by (rewrite length_skipn; lia).
    pose proof Hm as Hm0. seprewrite_in (arr_split2 pkey kb 16 ltac:(lia)) Hm0.
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (clamp_ok functions Hcl ptmp pkey tb (firstn 16 kb) _ tr mem); try assumption. ecancel_assumption. }
    intros tr1 mem1 rets1 (-> & -> & Hm1).
    eexists. split; [reflexivity|].
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (fe1305_from_bytes_Z functions Hfb pr ptmp rb (clampb (firstn 16 kb)) _ _ _); try assumption.
        { eexists. ecancel_assumption. }
        { eapply arr_to_wordmap; [ecancel_assumption | rewrite Hrb; vm_compute; discriminate]. }
        { apply length_clampb; exact Hk16. }
        { apply bib_clampb; exact Hk16. } }
    intros tr2 mem2 rets2 (-> & -> & Rv & HRv & HRvb & Hm2).
    eexists. split; [reflexivity|].
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (zero17_ok functions Hz ptmp (clampb (firstn 16 kb)) _ _ _); [ecancel_assumption | apply length_clampb; exact Hk16]. }
    intros tr3 mem3 rets3 (-> & -> & Hm3).
    eexists. split; [reflexivity|].
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (fe1305_from_bytes_Z functions Hfb pacc ptmp accb (repeat Byte.x00 17) _ _ _); try assumption.
        { eexists. ecancel_assumption. }
        { eapply arr_to_wordmap; [ecancel_assumption | rewrite Hacc; vm_compute; discriminate]. }
        { apply repeat_length. }
        { apply bib_zeros. } }
    intros tr4 mem4 rets4 (-> & -> & A0 & HA0 & HA0b & Hm4).
    eexists. split; [reflexivity|].
    repeat straightline.
    pose proof (le_to_Z_zeros 17) as Hz0.
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (Hblocks pacc pr pts ptmp pmsg plen A0 Rv tsb (repeat Byte.x00 17) msgb _ _ _); try assumption.
        { ecancel_assumption. }
        { apply repeat_length. } }
    intros tr5 mem5 rets5 (-> & -> & a' & Ha' & Hv' & tvx & told' & Htvx & Htold' & Hm5).
    eexists. split; [reflexivity|].
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (finish_ok functions Htb Hfin pout pacc ptmp (Zmod.add pkey (bits.of_Z 32 (Z.of_nat 16))) a' ob told' (skipn 16 kb) _ _ _).
        all: try assumption. all: try (rewrite length_skipn; lia). ecancel_assumption. }
    intros tr6 mem6 rets6 (-> & -> & tb6 & Htb6 & Hm6).
    eexists. split; [reflexivity|].
    pose proof (ws2bs_felem_length a') as Hla'. pose proof (ws2bs_felem_length Rv) as HlRv.
    pose proof Hm6 as Hm6b. seprewrite_in (felem_to_bytearray pacc a') Hm6b. seprewrite_in (felem_to_bytearray pr Rv) Hm6b.
    set (ua := Zmod.unsigned (feval (felem_to_list a'))) in *.
    assert (Hur : Zmod.unsigned (feval (felem_to_list Rv)) = P.poly1305_r (List.map byte.unsigned kb)).
    { rewrite HRv, clamp_val by exact Hk16. unfold P.poly1305_r. rewrite firstn_map.
      pose proof (land_mask_lt' (A.le_to_Z (List.map byte.unsigned (firstn 16 kb)))) as Hl.
      apply Z.mod_small. apply Hl. apply le_to_Z_nonneg. intros x Hx. apply in_map_iff in Hx. destruct Hx as (b & <- & _). pose proof (byte.unsigned_range b). change (2^8) with 256 in *. lia. }
    assert (Hu0 : Zmod.unsigned (feval (felem_to_list A0)) = 0).
    { rewrite HA0. assert (E : List.map byte.unsigned (repeat Byte.x00 17) = repeat 0 17) by (vm_compute; reflexivity).
      rewrite E, le_to_Z_zeros. reflexivity. }
    assert (Hua : ua = P.poly1305_acc (P.poly1305_r (List.map byte.unsigned kb)) (List.map byte.unsigned msgb)).
    { subst ua. rewrite Hv', Hur, Hu0. unfold P.poly1305_acc. reflexivity. }
    assert (Hrng : forall x, In x (A.Z_to_le (ua + A.le_to_Z (List.map byte.unsigned (skipn 16 kb))) 16) -> 0 <= x < 256) by (intros x Hx; eapply in_Z_to_le; exact Hx).
    eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    exists (List.map byte.of_Z (A.Z_to_le (ua + A.le_to_Z (List.map byte.unsigned (skipn 16 kb))) 16)). split.
    { rewrite map_unsigned_of_Z by exact Hrng. unfold P.poly1305, P.poly1305_s. rewrite <- Hua. rewrite skipn_map. reflexivity. }
    exists (ws2bs (Z.to_nat (bytes_per_word 32)) (felem_to_list a')), (ws2bs (Z.to_nat (bytes_per_word 32)) (felem_to_list Rv)), tvx, tb6.
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    { rewrite Hla'. apply size_20. }
    { rewrite HlRv. apply size_20. }
    { exact Htvx. }
    { exact Htb6. }
    seprewrite (arr_split2 pkey kb 16 ltac:(lia)). ecancel_assumption.
Qed.
  (** Théorème final : si la table des fonctions contient le code (Poly1305 de ce fichier, fonctions [fe1305_*] de fiat), alors [p1305]
      calcule [P.poly1305] de [spec/Poly1305.v]. *)
  Theorem poly1305_full (functions : Interface.map.rep) :
    Interface.map.get functions "p1305_zero17" = Some (snd zero17) ->
    Interface.map.get functions "p1305_load_block" = Some (snd load_block) ->
    Interface.map.get functions "p1305_step" = Some (snd step) ->
    Interface.map.get functions "p1305_clamp" = Some (snd clamp) ->
    Interface.map.get functions "p1305_blocks" = Some (snd blocks) ->
    Interface.map.get functions "p1305_finish" = Some (snd finish) ->
    Interface.map.get functions "p1305" = Some (snd poly1305_fn) ->
    Interface.map.get functions "fe1305_from_bytes" = Some fe1305_from_bytes ->
    Interface.map.get functions "fe1305_to_bytes" = Some fe1305_to_bytes ->
    Interface.map.get functions "fe1305_carry_add" = Some fe1305_carry_add ->
    Interface.map.get functions "fe1305_mul" = Some fe1305_mul ->
    forall (pout pkey pmsg plen pacc pr pts ptmp : bits 32) (ob kb msgb accb rb tsb tb : list Init.Byte.byte) R tr mem,
      (arr pout ob * (arr pkey kb * (arr pmsg msgb * (arr pacc accb * (arr pr rb * (arr pts tsb * (arr ptmp tb * R)))))))%sep mem ->
      length ob = 16%nat -> length kb = 32%nat -> length accb = 20%nat -> length rb = 20%nat -> length tsb = 20%nat -> length tb = 17%nat ->
      Zmod.unsigned plen = Z.of_nat (length msgb) -> Z.of_nat (length msgb) < 1000000 ->
      WeakestPrecondition.call functions "p1305" tr mem [pout; pkey; pmsg; plen; pacc; pr; pts; ptmp]
        (fun tr' mem' rets => rets = [] /\ tr' = tr /\
          exists tag, List.map byte.unsigned tag = P.poly1305 (List.map byte.unsigned kb) (List.map byte.unsigned msgb) /\
          exists accb' rb' tsb' tb', length accb' = 20%nat /\ length rb' = 20%nat /\ length tsb' = 20%nat /\ length tb' = 17%nat /\
            (arr pout tag * (arr pkey kb * (arr pmsg msgb * (arr pacc accb' * (arr pr rb' * (arr pts tsb' * (arr ptmp tb' * R)))))))%sep mem').
  Proof.
    intros Hz Hlb Hs Hcl Hbl Hfin Hp Hfb Htb Hca Hmu.
    apply (poly1305_ok functions Hz Hcl Hfin Hbl Hp Hfb Htb).
    apply (blocks_ok functions Hs Hbl).
    apply (step_ok functions Hz Hlb Hs Hfb Hca Hmu).
  Qed.
End Proofs.

Print Assumptions poly1305_full.
