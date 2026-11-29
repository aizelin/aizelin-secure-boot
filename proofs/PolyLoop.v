(** Règle de boucle (sans fuites) pour [while t < b { corps; t = t + 1 }] : le corps ne change que le compteur [t] et un invariant mémoire. *)
Require Import bedrock2.Semantics bedrock2.WeakestPrecondition bedrock2.Loops bedrock2.Syntax.
Require Import coqutil.Map.Interface coqutil.Map.Properties bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require Import bedrock2.WeakestPreconditionProperties.
Require Import coqutil.Word.Bitwidth coqutil.Word.Bitwidth32 coqutil.Word.Properties.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia String Classes.Morphisms.
Import ListNotations.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Section WhileCounter.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {locals: map.map String.string word} {locals_ok: map.ok locals}.
  Context {ext_spec : ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Context (fs : env).

  Lemma while_counter_var (c : Syntax.cmd) (l0 : locals) (b : String.string) (N : nat) (Inv : nat -> mem -> Prop)
    (HN : Z.of_nat N < 2 ^ 32) (Hb : map.get l0 b = Some (bits.of_Z 32 (Z.of_nat N))) (Hbt : b <> "t")
    (Hstep : forall j m tr, (j < N)%nat -> Inv j m ->
      WeakestPrecondition.cmd fs c tr m
        (map.put l0 "t" (bits.of_Z 32 (Z.of_nat j)))
        (fun tr' m' l' => tr' = tr /\ l' = map.put l0 "t" (bits.of_Z 32 (Z.of_nat (S j))) /\ Inv (S j) m'))
    (tr : trace) (m : mem) (j0 : nat) :
    (j0 <= N)%nat -> Inv j0 m ->
    WeakestPrecondition.cmd fs
      (cmd.while (expr.op bopname.ltu (expr.var "t") (expr.var b)) c) tr m
      (map.put l0 "t" (bits.of_Z 32 (Z.of_nat j0)))
      (fun tr' m' l' => tr' = tr /\ l' = map.put l0 "t" (bits.of_Z 32 (Z.of_nat N)) /\ Inv N m').
  Proof.
    intros Hj0 Hinv.
    eapply wp_while.
    eexists nat, lt,
      (fun v t' m' l' => exists j, v = (N - j)%nat /\ (j <= N)%nat /\ t' = tr /\
         l' = map.put l0 "t" (bits.of_Z 32 (Z.of_nat j)) /\ Inv j m').
    split; [apply Wf_nat.lt_wf|].
    split. { exists (N - j0)%nat, j0. repeat split; auto. }
    intros v t1 m1 l1 (j & -> & Hj & -> & -> & Hi).
    eexists (if (j <? N)%nat then bits.of_Z 32 1 else bits.of_Z 32 0).
    split.
    { cbv [WeakestPrecondition.dexpr WeakestPrecondition.expr WeakestPrecondition.expr_body WeakestPrecondition.get WeakestPrecondition.literal dlet.dlet].
      eexists. split; [apply map.get_put_same|].
      eexists. split; [rewrite map.get_put_diff by (intro; apply Hbt; congruence); exact Hb|].
      cbn [interp_binop]. cbv [Semantics.ltu]. rewrite !Zmod.unsigned_of_Z, !Z.mod_small by (try split; lia).
      destruct (Nat.ltb_spec j N) as [H|H]; [rewrite (proj2 (Z.ltb_lt _ _)) by lia|rewrite (proj2 (Z.ltb_ge _ _)) by lia]; reflexivity. }
    split.
    - intros Hnz.
      destruct (Nat.ltb_spec j N) as [E|E]; [|exfalso; apply Hnz; rewrite Zmod.unsigned_of_Z_small by lia; reflexivity].
      eapply WeakestPreconditionProperties.Proper_cmd; [|eapply Hstep; [exact E|exact Hi]].
      intros t'' m'' l'' (-> & -> & Hi').
      eexists. split.
      + exists (S j). repeat split; auto; lia.
      + lia.
    - intros Hz.
      destruct (Nat.ltb_spec j N) as [E|E]; [exfalso; rewrite Zmod.unsigned_of_Z_small in Hz by lia; lia|].
      assert (j = N) by lia. subst j.
      repeat split; auto.
  Qed.

  (** Variante avec une seconde locale [c] (retenue) qui évolue d'un tour à l'autre. *)
  Definition lc (l0 : locals) (j : nat) (cv : word) : locals :=
    map.put (map.put l0 "c" cv) "t" (bits.of_Z 32 (Z.of_nat j)).

  Lemma lc_put_c l0 j cv nc : map.put (lc l0 j cv) "c" nc = lc l0 j nc.
  Proof.
    unfold lc. apply map.map_ext. intro k.
    destruct (String.eqb_spec k "c") as [->|Hc].
    { rewrite map.get_put_same. rewrite map.get_put_diff by discriminate. rewrite map.get_put_same. reflexivity. }
    destruct (String.eqb_spec k "t") as [->|Ht].
    { rewrite map.get_put_diff by discriminate. rewrite !map.get_put_same. reflexivity. }
    rewrite !map.get_put_diff by congruence. reflexivity.
  Qed.

  Lemma lc_put_t l0 j cv j' : map.put (lc l0 j cv) "t" (bits.of_Z 32 (Z.of_nat j')) = lc l0 j' cv.
  Proof.
    unfold lc. rewrite map.put_put_same. reflexivity.
  Qed.

  Lemma while_counter_c (c : Syntax.cmd) (l0 : locals) (b : String.string) (N : nat) (Inv : nat -> word -> mem -> Prop)
    (HN : Z.of_nat N < 2 ^ 32) (Hb : map.get l0 b = Some (bits.of_Z 32 (Z.of_nat N))) (Hbt : b <> "t") (Hbc : b <> "c")
    (Hstep : forall j cv m tr, (j < N)%nat -> Inv j cv m ->
      WeakestPrecondition.cmd fs c tr m (lc l0 j cv)
        (fun tr' m' l' => tr' = tr /\ exists cv', l' = lc l0 (S j) cv' /\ Inv (S j) cv' m'))
    (tr : trace) (m : mem) (j0 : nat) (cv0 : word) :
    (j0 <= N)%nat -> Inv j0 cv0 m ->
    WeakestPrecondition.cmd fs
      (cmd.while (expr.op bopname.ltu (expr.var "t") (expr.var b)) c) tr m (lc l0 j0 cv0)
      (fun tr' m' l' => tr' = tr /\ exists cv', l' = lc l0 N cv' /\ Inv N cv' m').
  Proof.
    intros Hj0 Hinv.
    eapply wp_while.
    eexists nat, lt,
      (fun v t' m' l' => exists j cv, v = (N - j)%nat /\ (j <= N)%nat /\ t' = tr /\ l' = lc l0 j cv /\ Inv j cv m').
    split; [apply Wf_nat.lt_wf|].
    split. { exists (N - j0)%nat, j0, cv0. repeat split; auto. }
    intros v t1 m1 l1 (j & cv & -> & Hj & -> & -> & Hi).
    eexists (if (j <? N)%nat then bits.of_Z 32 1 else bits.of_Z 32 0).
    split.
    { cbv [WeakestPrecondition.dexpr WeakestPrecondition.expr WeakestPrecondition.expr_body WeakestPrecondition.get WeakestPrecondition.literal dlet.dlet].
      unfold lc.
      eexists. split; [apply map.get_put_same|].
      eexists. split; [rewrite !map.get_put_diff by (intro; first [apply Hbt | apply Hbc]; congruence); exact Hb|].
      cbn [interp_binop]. cbv [Semantics.ltu]. rewrite !Zmod.unsigned_of_Z, !Z.mod_small by (try split; lia).
      destruct (Nat.ltb_spec j N) as [H|H]; [rewrite (proj2 (Z.ltb_lt _ _)) by lia|rewrite (proj2 (Z.ltb_ge _ _)) by lia]; reflexivity. }
    split.
    - intros Hnz.
      destruct (Nat.ltb_spec j N) as [E|E]; [|exfalso; apply Hnz; rewrite Zmod.unsigned_of_Z_small by lia; reflexivity].
      eapply WeakestPreconditionProperties.Proper_cmd; [|eapply Hstep; [exact E|exact Hi]].
      intros t'' m'' l'' (-> & cv' & -> & Hi').
      eexists. split.
      + exists (S j), cv'. repeat split; auto; lia.
      + lia.
    - intros Hz.
      destruct (Nat.ltb_spec j N) as [E|E]; [exfalso; rewrite Zmod.unsigned_of_Z_small in Hz by lia; lia|].
      assert (j = N) by lia. subst j.
      repeat split; auto. exists cv. split; auto.
  Qed.
End WhileCounter.
