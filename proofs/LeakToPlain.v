(** Jalon 5.4 : pont de la sémantique à fuites vers la sémantique simple de bedrock2, pour un programme sans [stackalloc] ni
    [interact] (le sens inverse, simple -> fuites, est dans [bedrock2.SemanticsRelations]).
    Si l'exécution à fuites d'une commande réussit (pour un [pick_sp] quelconque, une trace de fuite quelconque), alors l'exécution
    simple réussit, avec la même postcondition une fois la trace de fuite oubliée.
    Sans [stackalloc] la fonction [pick_sp] n'intervient pas ; sans [interact] la spécification externe à fuites n'intervient pas.
    La condition « sans stackalloc ni interact » est portée par [nsfree SF] : [SF] est l'ensemble des noms de fonctions atteignables
    par les appels, et chaque fonction de [SF] doit avoir un corps [nsfree SF] ([nsfree_env]). *)
From Stdlib Require Import ZArith List String.
Require Import coqutil.sanity coqutil.Byte coqutil.Tactics.fwd coqutil.Map.Interface coqutil.Word.Bitwidth.
Require Import bedrock2.Syntax bedrock2.Memory bedrock2.Semantics bedrock2.LeakageSemantics.
Import ListNotations.
Local Open Scope string_scope.

Fixpoint nsfree (SF : String.string -> Prop) (c : cmd) : Prop :=
  match c with
  | cmd.skip | cmd.set _ _ | cmd.unset _ | cmd.store _ _ _ => True
  | cmd.stackalloc _ _ _ | cmd.interact _ _ _ => False
  | cmd.cond _ a b | cmd.seq a b => nsfree SF a /\ nsfree SF b
  | cmd.while _ a => nsfree SF a
  | cmd.call _ g _ => SF g
  end.

Definition nsfree_env (SF : String.string -> Prop) (e : env) : Prop :=
  forall g params rets body, SF g -> map.get e g = Some (params, rets, body) -> nsfree SF body.

Section Bridge.
  Context {width : Z} {BW : Bitwidth width}.
  Local Notation word := (bits width).
  Context {mem : map.map word byte} {locals : map.map String.string word}.
  Context {xl : LeakageSemantics.ExtSpec} {pick_sp : PickSp} {xp : Semantics.ExtSpec}.
  Context {mem_ok : map.ok mem} {xp_ok : Semantics.ext_spec.ok xp}.

  Lemma leak_eval_expr (m : mem) (l : locals) : forall e k v k',
      LeakageSemantics.eval_expr m l e k = Some (v, k') -> Semantics.eval_expr m l e = Some v.
  Proof.
    induction e as [v0 | x | sz e IHe | sz tb e IHe | o e IHe | o e1 IHe1 e2 IHe2 | c IHc e1 IHe1 e2 IHe2];
      cbn; intros k r k' H.
    - injection H as <- _. reflexivity.
    - destruct (map.get l x) as [v1|] eqn:E; [|discriminate]. injection H as <- _. reflexivity.
    - destruct (LeakageSemantics.eval_expr m l e k) as [[i k1]|] eqn:E1; [|discriminate].
      rewrite (IHe _ _ _ E1).
      destruct (load sz m i) as [v1|] eqn:E2; [|discriminate].
      injection H as <- _. reflexivity.
    - destruct (LeakageSemantics.eval_expr m l e k) as [[a k1]|] eqn:E1; [|discriminate].
      rewrite (IHe _ _ _ E1).
      destruct (load sz (map.of_list_word tb) a) as [v1|] eqn:E2; [|discriminate].
      injection H as <- _. reflexivity.
    - destruct (LeakageSemantics.eval_expr m l e k) as [[a k1]|] eqn:E1; [|discriminate].
      rewrite (IHe _ _ _ E1). injection H as <- _. reflexivity.
    - destruct (LeakageSemantics.eval_expr m l e1 k) as [[a k1]|] eqn:E1; [|discriminate].
      destruct (LeakageSemantics.eval_expr m l e2 k1) as [[b k2]|] eqn:E2; [|discriminate].
      rewrite (IHe1 _ _ _ E1), (IHe2 _ _ _ E2). injection H as <- _. reflexivity.
    - destruct (LeakageSemantics.eval_expr m l c k) as [[cv k1]|] eqn:E1; [|discriminate].
      rewrite (IHc _ _ _ E1).
      destruct (Zmod.eqb cv (bits.of_Z width 0)).
      + eapply IHe2. exact H.
      + eapply IHe1. exact H.
  Qed.

  Lemma leak_eval_call_args (m : mem) (l : locals) : forall arges k args k',
      LeakageSemantics.eval_call_args m l arges k = Some (args, k') -> Semantics.eval_call_args m l arges = Some args.
  Proof.
    induction arges; cbn; intros k args k' H.
    - injection H as <- _. reflexivity.
    - destruct (LeakageSemantics.eval_expr m l a k) as [[v k1]|] eqn:E1; [|discriminate].
      destruct (LeakageSemantics.eval_call_args m l arges k1) as [[vs k2]|] eqn:E2; [|discriminate].
      injection H as <- _.
      rewrite (leak_eval_expr _ _ _ _ _ _ E1), (IHarges _ _ _ E2). reflexivity.
  Qed.

  Section WithEnv.
    Context (e : env) (SF : String.string -> Prop) (HSF : nsfree_env SF e).

    Lemma leak_exec_to_plain : forall c k t (m : mem) (l : locals) post,
        LeakageSemantics.exec e c k t m l post -> nsfree SF c ->
        Semantics.exec e c t m l (fun t' m' l' => exists k', post k' t' m' l').
    Proof.
      induction 1; intros Hs; cbn [nsfree] in Hs.
      - econstructor; eauto.
      - econstructor; [eapply leak_eval_expr; eassumption | eauto].
      - econstructor; eauto.
      - econstructor; [eapply leak_eval_expr; eassumption | eapply leak_eval_expr; eassumption | eassumption | eauto].
      - contradiction.
      - eapply Semantics.exec.if_true; [eapply leak_eval_expr; eassumption | assumption | eapply IHexec; tauto].
      - eapply Semantics.exec.if_false; [eapply leak_eval_expr; eassumption | assumption | eapply IHexec; tauto].
      - econstructor.
        + eapply IHexec; tauto.
        + intros t' m' l' (k' & Hk'). eapply H1; [exact Hk' | tauto].
      - eapply Semantics.exec.while_false; [eapply leak_eval_expr; eassumption | assumption | eauto].
      - eapply Semantics.exec.while_true; [eapply leak_eval_expr; eassumption | assumption | eapply IHexec; exact Hs | ].
        intros t' m' l' (k'' & Hk''). eapply H3; [exact Hk'' | exact Hs].
      - eapply Semantics.exec.call; [eassumption | eapply leak_eval_call_args; eassumption | eassumption | eapply IHexec; eapply HSF; eassumption | ].
        intros t' m' st1 (k'' & Hk''). destruct (H3 _ _ _ _ Hk'') as (retvs & Hr & l' & Hl' & Hp).
        exists retvs. split; [exact Hr|]. exists l'. split; [exact Hl'|]. eauto.
      - contradiction.
    Qed.

    Lemma leak_call_to_plain : forall f k t (m : mem) args post,
        SF f -> LeakageSemantics.call e f k t m args post ->
        Semantics.call e f t m args (fun t' m' rets => exists k', post k' t' m' rets).
    Proof.
      intros f k t m args post Hf (params & rets & body & Hg & l & Hl & Hex).
      exists params, rets, body. split; [exact Hg|]. exists l. split; [exact Hl|].
      eapply Semantics.exec.weaken.
      - eapply leak_exec_to_plain; [exact Hex | eapply HSF; eassumption].
      - cbv beta. intros t' m' l' (k' & rets' & Hr & Hp). exists rets'. split; [exact Hr|]. eauto.
    Qed.
  End WithEnv.
End Bridge.

Print Assumptions leak_call_to_plain.

(** Vérification calculatoire : [nsfreeb names c] décide [nsfree (fun g => In g names) c]. *)
Fixpoint nsfreeb (names : list String.string) (c : cmd) : bool :=
  match c with
  | cmd.skip | cmd.set _ _ | cmd.unset _ | cmd.store _ _ _ => true
  | cmd.stackalloc _ _ _ | cmd.interact _ _ _ => false
  | cmd.cond _ a b | cmd.seq a b => andb (nsfreeb names a) (nsfreeb names b)
  | cmd.while _ a => nsfreeb names a
  | cmd.call _ g _ => List.existsb (String.eqb g) names
  end.

Lemma nsfreeb_sound names c : nsfreeb names c = true -> nsfree (fun g => In g names) c.
Proof.
  induction c; cbn; try discriminate; auto.
  - intros H. apply Bool.andb_true_iff in H as [H1 H2]. auto.
  - intros H. apply Bool.andb_true_iff in H as [H1 H2]. auto.
  - intros H. apply List.existsb_exists in H as (x & Hx & He). apply String.eqb_eq in He. subst. exact Hx.
Qed.

(** Un environnement qui contient la liste [fs] (couples nom, fonction) dont les corps passent [nsfreeb] sur les noms de [fs]. *)
Lemma nsfree_env_of_list (fs : list (String.string * func)) (e : env)
  (Hsub : forall f x, In (f, x) fs -> map.get e f = Some x)
  (Hchk : forallb (fun p => nsfreeb (List.map fst fs) (snd (snd p))) fs = true) :
  nsfree_env (fun g => In g (List.map fst fs)) e.
Proof.
  intros g params rets body Hg Hget.
  apply in_map_iff in Hg as ([g' x] & Hg' & Hin). cbn in Hg'. subst g'.
  pose proof (Hsub _ _ Hin) as Hx. rewrite Hget in Hx. injection Hx as <-.
  rewrite forallb_forall in Hchk. specialize (Hchk _ Hin). cbn in Hchk.
  eapply nsfreeb_sound. exact Hchk.
Qed.

Print Assumptions nsfree_env_of_list.
