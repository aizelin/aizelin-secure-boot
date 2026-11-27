(** Règle de boucle pour les boucles à compteur [while t < N { corps; t = t + 1 }] du code de SHA-512 : le corps doit,
    pour toute trace de départ, ne changer que le compteur et un invariant mémoire. *)
Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require bedrock2.LeakageWeakestPreconditionProperties.
Require Import bedrock2.LeakageLoops bedrock2.Syntax.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia String Classes.Morphisms.
Import ListNotations.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Section WhileCounter.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {locals: map.map String.string word} {locals_ok: map.ok locals}.
  Context {pick_sp: PickSp}.
  Context (fs : env).

  Lemma while_counter (c : Syntax.cmd) (l0 : locals) (N : nat) (Inv : nat -> mem -> Prop)
    (HN : Z.of_nat N < 2 ^ 32)
    (Hstep : forall j m k0 tr, (j < N)%nat -> Inv j m ->
      LeakageWeakestPrecondition.cmd fs c k0 tr m
        (map.put l0 "t" (bits.of_Z 32 (Z.of_nat j)))
        (fun k'' tr' m' l' => (exists kx, k'' = kx ++ k0) /\ tr' = tr /\
           l' = map.put l0 "t" (bits.of_Z 32 (Z.of_nat (S j))) /\ Inv (S j) m'))
    (k : leakage) (tr : trace) (m : mem) (j0 : nat) :
    (j0 <= N)%nat -> Inv j0 m ->
    LeakageWeakestPrecondition.cmd fs
      (cmd.while (expr.op bopname.ltu (expr.var "t") (expr.literal (Z.of_nat N))) c) k tr m
      (map.put l0 "t" (bits.of_Z 32 (Z.of_nat j0)))
      (fun k'' tr' m' l' => (exists kx, k'' = kx ++ k) /\ tr' = tr /\
         l' = map.put l0 "t" (bits.of_Z 32 (Z.of_nat N)) /\ Inv N m').
  Proof.
    intros Hj0 Hinv.
    eapply LeakageLoops.wp_while.
    eexists nat, lt,
      (fun v k' t' m' l' => exists j kx, v = (N - j)%nat /\ (j <= N)%nat /\ k' = kx ++ k /\ t' = tr /\
         l' = map.put l0 "t" (bits.of_Z 32 (Z.of_nat j)) /\ Inv j m').
    split; [apply Wf_nat.lt_wf|].
    split. { exists (N - j0)%nat, j0, []. repeat split; auto. }
    intros v k1 t1 m1 l1 (j & kx & -> & Hj & -> & -> & -> & Hi).
    eexists (if (j <? N)%nat then bits.of_Z 32 1 else bits.of_Z 32 0), _.
    split.
    { cbv [LeakageWeakestPrecondition.dexpr LeakageWeakestPrecondition.expr LeakageWeakestPrecondition.expr_body LeakageWeakestPrecondition.get LeakageWeakestPrecondition.literal dlet.dlet].
      eexists. split; [apply map.get_put_same|].
      split; [reflexivity|].
      cbn [interp_binop]. cbv [Semantics.ltu]. rewrite !Zmod.unsigned_of_Z, !Z.mod_small by (try split; lia).
      destruct (Nat.ltb_spec j N) as [H|H]; [rewrite (proj2 (Z.ltb_lt _ _)) by lia|rewrite (proj2 (Z.ltb_ge _ _)) by lia]; reflexivity. }
    split.
    - intros Hnz.
      destruct (Nat.ltb_spec j N) as [E|E]; [|exfalso; apply Hnz; rewrite Zmod.unsigned_of_Z_small by lia; reflexivity].
      eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|eapply Hstep; [exact E|exact Hi]].
      intros k'' t'' m'' l'' ((kx0 & Hk) & -> & -> & Hi').
      exists (N - S j)%nat. split.
      + exists (S j), (kx0 ++ leak_bool true :: (leak_binop bopname.ltu (bits.of_Z 32 (Z.of_nat j)) (bits.of_Z 32 (Z.of_nat N)) ++ kx)).
        repeat split; auto; try lia.
        rewrite Hk. rewrite <-List.app_assoc. cbn [app]. reflexivity.
      + lia.
    - intros Hz.
      destruct (Nat.ltb_spec j N) as [E|E]; [exfalso; rewrite Zmod.unsigned_of_Z_small in Hz by lia; lia|].
      assert (j = N) by lia. subst j.
      repeat split; auto.
      exists (leak_bool false :: (leak_binop bopname.ltu (bits.of_Z 32 (Z.of_nat N)) (bits.of_Z 32 (Z.of_nat N)) ++ kx)).
      reflexivity.
  Qed.


  (** Même règle, avec une borne variable [b] (une locale constante pendant la boucle). *)
  Lemma while_counter_var (c : Syntax.cmd) (l0 : locals) (b : String.string) (N : nat) (Inv : nat -> mem -> Prop)
    (HN : Z.of_nat N < 2 ^ 32) (Hb : map.get l0 b = Some (bits.of_Z 32 (Z.of_nat N))) (Hbt : b <> "t")
    (Hstep : forall j m k0 tr, (j < N)%nat -> Inv j m ->
      LeakageWeakestPrecondition.cmd fs c k0 tr m
        (map.put l0 "t" (bits.of_Z 32 (Z.of_nat j)))
        (fun k'' tr' m' l' => (exists kx, k'' = kx ++ k0) /\ tr' = tr /\
           l' = map.put l0 "t" (bits.of_Z 32 (Z.of_nat (S j))) /\ Inv (S j) m'))
    (k : leakage) (tr : trace) (m : mem) (j0 : nat) :
    (j0 <= N)%nat -> Inv j0 m ->
    LeakageWeakestPrecondition.cmd fs
      (cmd.while (expr.op bopname.ltu (expr.var "t") (expr.var b)) c) k tr m
      (map.put l0 "t" (bits.of_Z 32 (Z.of_nat j0)))
      (fun k'' tr' m' l' => (exists kx, k'' = kx ++ k) /\ tr' = tr /\
         l' = map.put l0 "t" (bits.of_Z 32 (Z.of_nat N)) /\ Inv N m').
  Proof.
    intros Hj0 Hinv.
    eapply LeakageLoops.wp_while.
    eexists nat, lt,
      (fun v k' t' m' l' => exists j kx, v = (N - j)%nat /\ (j <= N)%nat /\ k' = kx ++ k /\ t' = tr /\
         l' = map.put l0 "t" (bits.of_Z 32 (Z.of_nat j)) /\ Inv j m').
    split; [apply Wf_nat.lt_wf|].
    split. { exists (N - j0)%nat, j0, []. repeat split; auto. }
    intros v k1 t1 m1 l1 (j & kx & -> & Hj & -> & -> & -> & Hi).
    eexists (if (j <? N)%nat then bits.of_Z 32 1 else bits.of_Z 32 0), _.
    split.
    { cbv [LeakageWeakestPrecondition.dexpr LeakageWeakestPrecondition.expr LeakageWeakestPrecondition.expr_body LeakageWeakestPrecondition.get LeakageWeakestPrecondition.literal dlet.dlet].
      eexists. split; [apply map.get_put_same|].
      eexists. split; [rewrite map.get_put_diff by (intro; apply Hbt; congruence); exact Hb|].
      split; [reflexivity|].
      cbn [interp_binop]. cbv [Semantics.ltu]. rewrite !Zmod.unsigned_of_Z, !Z.mod_small by (try split; lia).
      destruct (Nat.ltb_spec j N) as [H|H]; [rewrite (proj2 (Z.ltb_lt _ _)) by lia|rewrite (proj2 (Z.ltb_ge _ _)) by lia]; reflexivity. }
    split.
    - intros Hnz.
      destruct (Nat.ltb_spec j N) as [E|E]; [|exfalso; apply Hnz; rewrite Zmod.unsigned_of_Z_small by lia; reflexivity].
      eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|eapply Hstep; [exact E|exact Hi]].
      intros k'' t'' m'' l'' ((kx0 & Hk) & -> & -> & Hi').
      exists (N - S j)%nat. split.
      + exists (S j), (kx0 ++ leak_bool true :: (leak_binop bopname.ltu (bits.of_Z 32 (Z.of_nat j)) (bits.of_Z 32 (Z.of_nat N)) ++ kx)).
        repeat split; auto; try lia.
        rewrite Hk. rewrite <-List.app_assoc. cbn [app]. reflexivity.
      + lia.
    - intros Hz.
      destruct (Nat.ltb_spec j N) as [E|E]; [exfalso; rewrite Zmod.unsigned_of_Z_small in Hz by lia; lia|].
      assert (j = N) by lia. subst j.
      repeat split; auto.
      exists (leak_bool false :: (leak_binop bopname.ltu (bits.of_Z 32 (Z.of_nat N)) (bits.of_Z 32 (Z.of_nat N)) ++ kx)).
      reflexivity.
  Qed.
End WhileCounter.
