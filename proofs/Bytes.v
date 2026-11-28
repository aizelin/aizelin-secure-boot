(** Jalon 4 : comparaison de [n] octets ([bytes_eq] de [src/verify/Sc25519Code.v]). *)
From Stdlib Require Import ZArith Lia List String Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require coqutil.Datatypes.List.
Require Import bedrock2.Syntax bedrock2.Semantics bedrock2.WeakestPrecondition bedrock2.WeakestPreconditionProperties.
Require Import bedrock2.FE310CSemantics.
From coqutil.Tactics Require Import Tactics letexists.
Require Import bedrock2.ProgramLogic bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Scalars bedrock2.Array bedrock2.Loops.
From AizelinSB Require Import Sc25519Code.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Local Notation u := Zmod.unsigned.
Local Notation word := (bits 32).

Lemma firstn_S_nth {A} (l : list A) i d : (i < List.length l)%nat -> firstn (S i) l = firstn i l ++ [nth i l d].
Proof.
  revert i; induction l as [|x l IH]; intros i Hi; cbn in Hi; [lia|].
  destruct i as [|i]; [reflexivity|].
  change (firstn (S (S i)) (x :: l)) with (x :: firstn (S i) l). change (firstn (S i) (x :: l)) with (x :: firstn i l).
  change (nth (S i) (x :: l) d) with (nth i l d). rewrite (IH i) by lia. reflexivity.
Qed.

Lemma firstn_S_eq {A} (xa xb : list A) i d :
  (i < List.length xa)%nat -> (i < List.length xb)%nat ->
  (firstn (S i) xa = firstn (S i) xb <-> firstn i xa = firstn i xb /\ nth i xa d = nth i xb d).
Proof.
  intros Ha Hb. rewrite (firstn_S_nth xa i d Ha), (firstn_S_nth xb i d Hb). split.
  - intros E. apply app_inj_tail in E. destruct E as [E1 E2]. split; [exact E1|]. congruence.
  - intros [-> ->]. reflexivity.
Qed.

Lemma hd_skipn_nth {A} (d : A) l n : hd d (skipn n l) = nth n l d.
Proof. revert l; induction n as [|n IH]; intros [|x l]; cbn; auto. Qed.

Section Proofs.
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {ext_spec: Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Ltac unlet := repeat match goal with x := _ |- _ => subst x end.

  Instance spec_of_bytes_eq : spec_of "bytes_eq" :=
    fnspec! "bytes_eq" (pa pb n : word) / (xa xb : list byte) (Ra Rb : mem -> Prop) ~> e,
    { requires tr mem :=
        (array ptsto (bits.of_Z 32 1) pa xa * Ra)%sep mem /\ (array ptsto (bits.of_Z 32 1) pb xb * Rb)%sep mem /\
        List.length xa = Z.to_nat (u n) /\ List.length xb = Z.to_nat (u n);
      ensures tr' mem' := tr' = tr /\ mem' = mem /\ (u e = 0 \/ u e = 1) /\ (u e = 1 <-> xa = xb) }.

  Lemma load_byte (m : mem) (p i : word) xs R :
    (array ptsto (bits.of_Z 32 1) p xs * R)%sep m -> u i < Z.of_nat (List.length xs) ->
    Memory.load access_size.one m (Zmod.add p i) = Some (bits.of_Z 32 (byte.unsigned (nth (Z.to_nat (u i)) xs (byte.of_Z 0)))).
  Proof.
    intros H Hi.
    replace (nth (Z.to_nat (u i)) xs (byte.of_Z 0)) with (hd (byte.of_Z 0) (skipn (Z.to_nat (u i)) xs))
      by apply hd_skipn_nth.
    eapply load_one_of_sep.
    unshelve (
    let Hrw := open_constr:(@bytearray_index_inbounds _ _ _ _ _ _ _ _ : Lift1Prop.iff1 _ _) in
    seprewrite0_in Hrw H; ecancel_assumption).
    exact Hi.
  Qed.

  Lemma acc_step (accw : word) (ba bb : byte) :
    u (Zmod.or accw (Zmod.xor (Zmod.of_Z (2 ^ 32) (byte.unsigned ba)) (Zmod.of_Z (2 ^ 32) (byte.unsigned bb)))) = 0 <->
    u accw = 0 /\ ba = bb.
  Proof.
    pose proof (byte.unsigned_range ba). pose proof (byte.unsigned_range bb).
    rewrite bits.unsigned_or, bits.unsigned_xor, !Zmod.unsigned_of_Z, !Z.mod_small by lia.
    rewrite Z.lor_eq_0_iff, Z.lxor_eq_0_iff. split.
    - intros [A B]. split; [exact A|]. apply byte.unsigned_inj. exact B.
    - intros [A ->]. auto.
  Qed.

  Lemma bytes_eq_ok : program_logic_goal_for_function! bytes_eq.
  Proof.
    repeat straightline.
    pose proof (bits.unsigned_range n ltac:(lia)) as Hn.
    eapply Loops.wp_while.
    eexists nat, lt, (fun v t m l' => exists iw accw : word,
       v = (Z.to_nat (u n) - Z.to_nat (u iw))%nat /\ t = tr /\ m = mem0 /\
       l' = map.put (map.put l "acc" accw) "i" iw /\ u iw <= u n /\
       (u accw = 0 <-> firstn (Z.to_nat (u iw)) xa = firstn (Z.to_nat (u iw)) xb)).
    split; [exact Wf_nat.lt_wf|]. split.
    { exists (Z.to_nat (u n) - Z.to_nat (u i))%nat, i, acc.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      assert (E : u i = 0) by reflexivity. rewrite E. split; [lia|]. cbn [firstn].
      assert (E' : u acc = 0) by reflexivity. rewrite E'. tauto. }
    intros vv t m l' (iw & accw & -> & -> & -> & -> & Hin & Hacc).
    pose proof (bits.unsigned_range iw ltac:(lia)) as Hiw.
    eexists; split; [repeat straightline|].
    split.
    - intros Hlt. assert (Hlt' : u iw < u n) by (destruct (u iw <? u n) eqn:E; [apply Z.ltb_lt in E; exact E | exfalso; apply Hlt; reflexivity]).
      set (lx := map.put (map.put l "acc" accw) "i" iw).
      repeat straightline.
      eexists; split.
      { repeat first [ progress straightline | (eexists; split; [eapply load_byte; [eassumption | rewrite ?H1, ?H2; lia] |]) ]. }
      repeat straightline.
      assert (Hi1 : u i = u iw + 1).
      { subst i. cbn [interp_binop]. rewrite Zmod.unsigned_add. change (u (Zmod.of_Z (2 ^ 32) 1)) with 1. apply Z.mod_small. lia. }
      exists (Z.to_nat (u n) - Z.to_nat (u i))%nat. split; [|lia].
      match goal with l0 := map.put _ "acc" ?a |- _ => exists i, a end.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [solve [repeat straightline]|].
      split; [lia|].
      replace (Z.to_nat (u i)) with (S (Z.to_nat (u iw))) by lia.
      rewrite (firstn_S_eq xa xb (Z.to_nat (u iw)) (byte.of_Z 0)) by lia.
      rewrite acc_step. rewrite Hacc. reflexivity.
    - intros Hge. assert (Hge' : u iw = u n).
      { destruct (u iw <? u n) eqn:E; [exfalso; vm_compute in Hge; discriminate | apply Z.ltb_ge in E; lia]. }
      repeat straightline.
      try (split; [reflexivity|]); try (split; [reflexivity|]).
      assert (Lab : List.length xa = List.length xb) by congruence.
      rewrite Hge', <- H1, firstn_all, Lab, firstn_all in Hacc.
      subst e. destruct (Zmod.eqb accw (Zmod.of_Z (2 ^ 32) 0)) eqn:E.
      + apply Zmod.eqb_eq in E. assert (Ez : u accw = 0) by (rewrite E; reflexivity).
        split; [right; reflexivity|]. split; [intros _; apply Hacc; exact Ez | intros _; reflexivity].
      + assert (Ez : u accw <> 0).
        { intros C. assert (accw = Zmod.of_Z (2 ^ 32) 0) as C' by (apply Zmod.unsigned_inj; rewrite C; reflexivity).
          rewrite (proj2 (Zmod.eqb_eq _ _) C') in E. discriminate. }
        split; [left; reflexivity|].
        split; [intros C; discriminate C | intros C; exfalso; apply Ez; apply Hacc; exact C].
  Qed.
End Proofs.

#[global] Existing Instances spec_of_bytes_eq.
