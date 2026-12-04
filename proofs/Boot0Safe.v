(** Jalon 6a (suite) : sûreté du saut de l'étage 0, partie logique (aucun axiome, aucun [Admitted]).
    Système de transition déterministe abstrait [stepf : S -> option S] (au niveau ISA : [Run.run1] de riscv-coq, voir [Boot0Isa.v]).
    Adresses de [Boot0.v] : appel de [verify] (indice 60), retour (61), garde [bne a0,t0] (62), [mret] (63), [spin] (64).
    Énoncé [jump_safe] : depuis l'état [s_call] qui exécute [jal ra, verify], si (contrat de retour de [verify], [RetContract])
    la suite d'états de [verify] ne touche pas la queue de [boot0] avant son retour à [ra] et rend [a0 = 1] seulement si la
    vérification réussit, alors le premier état dont le [pc] est celui du [mret] a [a0 = 1] et la vérification a réussi.
    Faits ISA de la garde ([H_ok], [H_bad], [H_spin]) : hypothèses de la section. *)
From Stdlib Require Import ZArith List Lia.
Open Scope Z_scope.

Section Abstract.
  Variable S : Type.
  Variable stepf : S -> option S.
  Variable pc : S -> Z.
  Variable a0 : S -> Z.
  Variable Inv : S -> Prop.        (* instructions de la queue de boot0 lisibles et exécutables *)
  Variable P_ret P_mret P_spin : Z.
  Variable Verified : Prop.        (* Ed25519.verify pub M sig = true *)

  Fixpoint steps (n : nat) (s : S) : option S :=
    match n with O => Some s | Datatypes.S n' => match stepf s with Some s' => steps n' s' | None => None end end.

  Lemma steps_plus n m s : steps (n + m) s = match steps n s with Some s' => steps m s' | None => None end.
  Proof. revert s; induction n as [|n IH]; intros s; simpl; [reflexivity|]. destruct (stepf s); [apply IH | reflexivity]. Qed.

  (** Faits ISA de la garde : au retour (pc = P_ret), a0 = 1 donne [mret] en deux pas, sinon [spin] ; [spin] boucle. *)
  Hypothesis H_ok : forall s, pc s = P_ret -> Inv s -> a0 s = 1 ->
    exists s1 s2, stepf s = Some s1 /\ pc s1 <> P_mret /\ stepf s1 = Some s2 /\ pc s2 = P_mret /\ a0 s2 = 1.
  Hypothesis H_bad : forall s, pc s = P_ret -> Inv s -> a0 s <> 1 ->
    exists s1 s2, stepf s = Some s1 /\ pc s1 <> P_mret /\ stepf s1 = Some s2 /\ pc s2 = P_spin /\ Inv s2.
  Hypothesis H_spin : forall s, pc s = P_spin -> Inv s -> exists s', stepf s = Some s' /\ pc s' = P_spin /\ Inv s'.
  Hypothesis Hdist : P_ret <> P_mret /\ P_spin <> P_mret.

  (** Contrat de retour de [verify] depuis l'état [s_ent] qui suit l'appel : [n] pas, retour à P_ret ; [a0 = 1] seulement si la
      vérification réussit ; pendant les [n] premiers pas le pc ne touche ni P_ret ni P_mret ni P_spin. *)
  Definition RetContract (s_ent : S) : Prop :=
    exists n s_ret, steps n s_ent = Some s_ret /\ pc s_ret = P_ret /\ Inv s_ret /\
      (forall k sk, (k < n)%nat -> steps k s_ent = Some sk -> pc sk <> P_ret /\ pc sk <> P_mret /\ pc sk <> P_spin) /\
      (a0 s_ret = 1 -> Verified).

  (** Contrat faible : avant le retour, seul compte que le pc ne soit jamais celui du [mret]. [RetContract] l'implique. *)
  Definition RetMret (s_ent : S) : Prop :=
    exists n s_ret, steps n s_ent = Some s_ret /\ pc s_ret = P_ret /\ Inv s_ret /\
      (forall k sk, (k < n)%nat -> steps k s_ent = Some sk -> pc sk <> P_mret) /\
      (a0 s_ret = 1 -> Verified).

  Lemma spin_forever s : pc s = P_spin -> Inv s -> forall j s', steps j s = Some s' -> pc s' = P_spin.
  Proof.
    intros Hp Hi j. revert s Hp Hi. induction j as [|j IH]; intros s Hp Hi s' Hs; simpl in Hs.
    - injection Hs as <-. auto.
    - destruct (H_spin s Hp Hi) as (s1 & H1 & Hp1 & Hi1). rewrite H1 in Hs. eapply IH; eauto.
  Qed.

  Theorem jump_safe_core (s_call s_ent : S) :
    stepf s_call = Some s_ent -> pc s_call <> P_mret -> RetMret s_ent ->
    forall m s, steps m s_call = Some s -> pc s = P_mret ->
      (forall k sk, (k < m)%nat -> steps k s_call = Some sk -> pc sk <> P_mret) ->
      a0 s = 1 /\ Verified.
  Proof.
    intros Hj Hcall (n & s_ret & Hn & Hpr & Hinv & Hbefore & Hver) m s Hm Hpm Hfirst.
    destruct Hdist as (D2 & D3).
    assert (Hafter : forall j, steps (Datatypes.S (n + j)) s_call = steps j s_ret).
    { intros j. simpl. rewrite Hj, steps_plus, Hn. reflexivity. }
    destruct m as [|m'].
    - (* m = 0 : s = s_call ; le pas initial est [jal], le pc de l'état d'appel n'est pas le mret par Hfirst en 0 pas *)
      simpl in Hm. injection Hm as <-. exfalso. exact (Hcall Hpm).
    - destruct (Nat.lt_ge_cases m' n) as [Hlt | Hge].
      + exfalso. simpl in Hm. rewrite Hj in Hm. exact (Hbefore m' s Hlt Hm Hpm).
      + replace m' with (n + (m' - n))%nat in Hm, Hfirst by lia.
        set (t := (m' - n)%nat) in *. rewrite Hafter in Hm.
        destruct (Z.eq_dec (a0 s_ret) 1) as [Ha | Ha].
        * destruct (H_ok s_ret Hpr Hinv Ha) as (s1 & s2 & E1 & N1 & E2 & Hp2 & Ha2).
          destruct t as [|[|[|t']]]; simpl in Hm.
          -- injection Hm as <-. exfalso. apply D2. congruence.
          -- rewrite E1 in Hm. injection Hm as <-. contradiction.
          -- rewrite E1, E2 in Hm. cbn in Hm. injection Hm as <-. split; [exact Ha2 | exact (Hver Ha)].
          -- exfalso. specialize (Hfirst (Datatypes.S (n + 2)) s2). simpl in Hfirst.
             assert (Hs2 : steps (Datatypes.S (n + 2)) s_call = Some s2) by (rewrite Hafter; simpl; rewrite E1, E2; reflexivity).
             apply (Hfirst ltac:(lia) Hs2 Hp2).
        * destruct (H_bad s_ret Hpr Hinv Ha) as (s1 & s2 & E1 & N1 & E2 & Hp2 & Hi2).
          destruct t as [|[|t']]; simpl in Hm.
          -- injection Hm as <-. exfalso. apply D2. congruence.
          -- rewrite E1 in Hm. injection Hm as <-. contradiction.
          -- exfalso. rewrite E1, E2 in Hm. pose proof (spin_forever s2 Hp2 Hi2 _ _ Hm) as Hs. apply D3. congruence.
  Qed.

  Theorem jump_safe (s_call s_ent : S) :
    stepf s_call = Some s_ent -> pc s_call <> P_mret -> RetContract s_ent ->
    forall m s, steps m s_call = Some s -> pc s = P_mret ->
      (forall k sk, (k < m)%nat -> steps k s_call = Some sk -> pc sk <> P_mret) ->
      a0 s = 1 /\ Verified.
  Proof.
    intros Hj Hcall (n & s_ret & Hn & Hpr & Hinv & Hbefore & Hver).
    apply (jump_safe_core s_call s_ent); [exact Hj | exact Hcall |].
    exists n, s_ret. repeat split; try assumption.
    intros k sk Hk Hs. exact (proj1 (proj2 (Hbefore k sk Hk Hs))).
  Qed.

  (** * Variante « queue de [boot0] intacte » : le contrat de retour de [verify] ne dit plus rien du pc.
      [mret] est bloqué dans le modèle (échec dur : [getPrivMode := fail_hard] de [Minimal]), donc si l'invariant [Inv]
      (qui contient le mot du [mret] lisible et exécutable) tient à chaque état intermédiaire, aucun d'eux n'est au [mret]
      avant la fin. Plus de lemme de flot de contrôle sur le code compilé : seule compte l'intégrité de la queue. *)
  Hypothesis H_mret_stuck : forall s, pc s = P_mret -> Inv s -> stepf s = None.

  Definition TailContract (s_ent : S) : Prop :=
    exists n s_ret, steps n s_ent = Some s_ret /\ pc s_ret = P_ret /\
      (forall k sk, (k <= n)%nat -> steps k s_ent = Some sk -> Inv sk) /\
      (a0 s_ret = 1 -> Verified).

  Lemma tail_no_mret (s_ent : S) n s_ret :
    steps n s_ent = Some s_ret ->
    (forall k sk, (k <= n)%nat -> steps k s_ent = Some sk -> Inv sk) ->
    forall k sk, (k < n)%nat -> steps k s_ent = Some sk -> pc sk <> P_mret.
  Proof.
    intros Hn HInv k sk Hk Hsk Hpm.
    pose proof (HInv k sk ltac:(lia) Hsk) as Hi.
    assert (Hst : stepf sk = None) by (apply H_mret_stuck; assumption).
    replace n with (k + (n - k))%nat in Hn by lia.
    rewrite steps_plus, Hsk in Hn.
    destruct (n - k)%nat as [|j] eqn:Ej; [lia|]. simpl in Hn. rewrite Hst in Hn. discriminate.
  Qed.

  Theorem jump_safe_tail (s_call s_ent : S) :
    stepf s_call = Some s_ent -> pc s_call <> P_mret -> TailContract s_ent ->
    forall m s, steps m s_call = Some s -> pc s = P_mret ->
      (forall k sk, (k < m)%nat -> steps k s_call = Some sk -> pc sk <> P_mret) ->
      a0 s = 1 /\ Verified.
  Proof.
    intros Hj Hcall (n & s_ret & Hn & Hpr & HInv & Hver).
    apply (jump_safe_core s_call s_ent); [exact Hj | exact Hcall |].
    exists n, s_ret. refine (conj Hn (conj Hpr (conj _ (conj _ Hver)))).
    - apply (HInv n s_ret (Nat.le_refl n) Hn).
    - exact (tail_no_mret s_ent n s_ret Hn HInv).
  Qed.
End Abstract.

Print Assumptions jump_safe.
Print Assumptions jump_safe_tail.
