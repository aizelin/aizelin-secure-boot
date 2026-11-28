(** Jalon 4 : réduction modulo ℓ ([src/verify/Sc25519Code.v]) et comparaison d'octets, prouvées en bedrock2. *)
From Stdlib Require Import ZArith Lia List String Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require Import bedrock2.Syntax bedrock2.Semantics bedrock2.WeakestPrecondition bedrock2.WeakestPreconditionProperties.
Require Import bedrock2.FE310CSemantics.
From coqutil.Tactics Require Import Tactics letexists.
Require Import bedrock2.ProgramLogic bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Scalars bedrock2.Array bedrock2.Loops.
From AizelinSB Require Import Ed25519 Sc25519Code.
From AizelinSBProofs Require Import Bits.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Notation u := Zmod.unsigned.
Local Notation word := (bits 32).

Section Proofs.
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {ext_spec: Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.

  Instance spec_of_sc_sub_limb : spec_of "sc_sub_limb" :=
    fnspec! "sc_sub_limb" (r l c : word) ~> d c',
    { requires tr mem := u c = 0 \/ u c = 1;
      ensures tr' mem' := tr' = tr /\ mem' = mem /\ u d - 2 ^ 32 * u c' = u r - u l - u c /\ (u c' = 0 \/ u c' = 1) }.

  Ltac split_if t :=
    lazymatch goal with
    | |- WeakestPrecondition.cmd _ ?c _ _ _ ?post =>
      let c := eval hnf in c in
      lazymatch c with cmd.cond _ _ _ => letexists; split; [t|split] end
    end.
  Ltac unlet := repeat match goal with x := _ |- _ => subst x end.
  Ltac zconst := repeat match goal with |- context [Zmod.unsigned (Zmod.or ?a ?b)] =>
      let x := eval vm_compute in (Zmod.unsigned (Zmod.or a b)) in change (Zmod.unsigned (Zmod.or a b)) with x end.

  Lemma sc_sub_limb_ok : program_logic_goal_for_function! sc_sub_limb.
  Proof.
    repeat straightline. unlet.
    pose proof (bits.unsigned_range r ltac:(lia)). pose proof (bits.unsigned_range l ltac:(lia)).
    rewrite !Zmod.unsigned_sub.
    destruct (u r <? u l) eqn:E1; [apply Z.ltb_lt in E1 | apply Z.ltb_ge in E1].
    all: destruct ((u r - u l) mod 2 ^ 32 <? u c3) eqn:E2; [apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2].
    all: zconst; Z.div_mod_to_equations; lia.
  Qed.

  Local Notation "a .+ n" := (Zmod.add a (bits.of_Z 32 n)) (at level 50, left associativity).
  Definition valw (ws : list word) : Z := fold_right (fun w acc => u w + 2 ^ 32 * acc) 0 ws.

  Instance spec_of_sc_step : spec_of "sc_step" :=
    fnspec! "sc_step" (pr ph j : word) / (r0 r1 r2 r3 r4 r5 r6 r7 : word) (hb : list byte) R,
    { requires tr mem :=
        (scalar32 pr r0 * scalar32 (pr .+ 4) r1 * scalar32 (pr .+ 8) r2 * scalar32 (pr .+ 12) r3
         * scalar32 (pr .+ 16) r4 * scalar32 (pr .+ 20) r5 * scalar32 (pr .+ 24) r6 * scalar32 (pr .+ 28) r7
         * array ptsto (bits.of_Z 32 1) ph hb * R)%sep mem /\
        valw [r0; r1; r2; r3; r4; r5; r6; r7] < L /\ u j < 8 * Z.of_nat (List.length hb);
      ensures tr' mem' := tr' = tr /\ exists s0 s1 s2 s3 s4 s5 s6 s7 : word,
        valw [s0; s1; s2; s3; s4; s5; s6; s7] =
          (2 * valw [r0; r1; r2; r3; r4; r5; r6; r7] + Z.b2z (Z.testbit (le_combine hb) (u j))) mod L /\
        (scalar32 pr s0 * scalar32 (pr .+ 4) s1 * scalar32 (pr .+ 8) s2 * scalar32 (pr .+ 12) s3
         * scalar32 (pr .+ 16) s4 * scalar32 (pr .+ 20) s5 * scalar32 (pr .+ 24) s6 * scalar32 (pr .+ 28) s7
         * array ptsto (bits.of_Z 32 1) ph hb * R)%sep mem' }.

  Lemma lor_even_bit q r : 0 <= q -> (r = 0 \/ r = 1) -> Z.lor (2 * q) r = 2 * q + r.
  Proof.
    intros Hq [-> | ->].
    - rewrite Z.lor_0_r. lia.
    - assert (H0 : Z.land (2 * q) 1 = 0).
      { change 1 with (Z.ones 1). rewrite Z.land_ones by lia. change (2 ^ 1) with 2. rewrite Z.mul_comm. apply Z.mod_mul. lia. }
      rewrite <- (Z.lxor_lor _ _ H0), <- (Z.add_nocarry_lxor _ _ H0). reflexivity.
  Qed.

  Lemma u_shl1 (a : word) : Z.shiftl (u a) 1 mod 2 ^ 32 = 2 * (u a mod 2 ^ 31).
  Proof.
    rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 32) with (2 * 2 ^ 31). rewrite <- Z.mul_mod_distr_l by lia. f_equal. lia.
  Qed.

  Lemma u_or_shl1 (a c : word) s1 s31 : s1 = 1 -> s31 = 31 ->
    u (Zmod.or (Zmod.slu a s1) (Zmod.sru c s31)) = 2 * (u a mod 2 ^ 31) + u c / 2 ^ 31.
  Proof.
    intros -> ->. rewrite bits.unsigned_or, Zmod.unsigned_slu, Zmod.unsigned_sru by lia.
    rewrite u_shl1, Z.shiftr_div_pow2 by lia.
    pose proof (bits.unsigned_range c ltac:(lia)). apply lor_even_bit.
    - pose proof (Z.mod_pos_bound (u a) (2 ^ 31) ltac:(lia)). lia.
    - assert (0 <= u c / 2 ^ 31 < 2) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia). lia.
  Qed.

  Lemma u_or_shl1_bit (a : word) s1 b : s1 = 1 ->
    u (Zmod.or (Zmod.slu a s1) (Zmod.of_Z (2 ^ 32) (Z.b2z b))) = 2 * (u a mod 2 ^ 31) + Z.b2z b.
  Proof.
    intros ->. rewrite bits.unsigned_or, Zmod.unsigned_slu, Zmod.unsigned_of_Z.
    rewrite u_shl1. rewrite (Z.mod_small (Z.b2z b)) by (destruct b; cbn; lia). apply lor_even_bit.
    - pose proof (Z.mod_pos_bound (u a) (2 ^ 31) ltac:(lia)). lia.
    - destruct b; cbn; lia.
  Qed.

  Lemma L_value : L = 7237005577332262213973186563042994240857116359379907606001950938285454250989.
  Proof. vm_compute. reflexivity. Qed.

  Ltac bounds := repeat match goal with w : bits 32 |- _ =>
    lazymatch goal with _ : 0 <= Zmod.unsigned w < 2 ^ 32 |- _ => fail | _ => pose proof (bits.unsigned_range w ltac:(lia)) end end.

  Lemma sc_step_ok : program_logic_goal_for_function! sc_step.
  Proof.
    repeat straightline.
    exists (bits.of_Z 32 (Z.b2z (Z.testbit (le_combine hb) (u j)))). split.
    { eapply testbit_dexpr_Z; [reflexivity|reflexivity|ecancel_assumption|assumption]. }
    repeat straightline.
    repeat (straightline || (straightline_call; [solve [first [left; reflexivity | assumption]] | ])).
    split_if ltac:(repeat straightline).
    all: intros Hc; repeat straightline.
    all: unlet; eexists _, _, _, _, _, _, _, _; split; cycle 1; [ecancel_assumption|].
    all: cbn [valw fold_right].
    all: rewrite ?u_or_shl1 in * by reflexivity.
    all: rewrite ?u_or_shl1_bit in * by reflexivity.
    all: rewrite ?Zmod.unsigned_of_Z in *.
    all: assert (Hbb : Z.b2z (Z.testbit (le_combine hb) (u j)) = 0 \/ Z.b2z (Z.testbit (le_combine hb) (u j)) = 1)
           by (destruct (Z.testbit (le_combine hb) (u j)); cbn; lia).
    all: generalize dependent (Z.b2z (Z.testbit (le_combine hb) (u j))); intros bb; intros.
    all: repeat match goal with H : context [?c mod 2 ^ 32] |- _ =>
           let v := eval vm_compute in (c mod 2 ^ 32) in change (c mod 2 ^ 32) with v in H end.
    all: bounds; rewrite L_value in *; cbn [valw fold_right] in H8.
    all: repeat match goal with H : ?a = 0 \/ ?a = 1 |- _ => assert (0 <= a <= 1) by lia; clear H end.
    all: Z.div_mod_to_equations; lia.
  Qed.

  Lemma div_step' k i : 0 < i -> k / 2 ^ (i - 1) = 2 * (k / 2 ^ i) + Z.b2z (Z.testbit k (i - 1)).
  Proof.
    intros Hi. rewrite Z.testbit_spec' by lia.
    assert (E : 2 ^ i = 2 ^ (i - 1) * 2) by (replace i with (Z.succ (i - 1)) at 1 by lia; rewrite Z.pow_succ_r by lia; lia).
    rewrite E, <- Z.div_div by lia.
    pose proof (Z.div_mod (k / 2 ^ (i - 1)) 2 ltac:(lia)). lia.
  Qed.

  Lemma L_pos : 0 < L. Proof. rewrite L_value. lia. Qed.

  Lemma red_step k j : 0 < j ->
    (2 * ((k / 2 ^ j) mod L) + Z.b2z (Z.testbit k (j - 1))) mod L = (k / 2 ^ (j - 1)) mod L.
  Proof.
    intros Hj. pose proof L_pos. rewrite (div_step' k j Hj).
    rewrite <- Z.add_mod_idemp_l by lia. rewrite Z.mul_mod_idemp_r by lia. rewrite Z.add_mod_idemp_l by lia. reflexivity.
  Qed.

  Instance spec_of_sc_reduce : spec_of "sc_reduce" :=
    fnspec! "sc_reduce" (pr ph n : word) / (r0 r1 r2 r3 r4 r5 r6 r7 : word) (hb : list byte) R,
    { requires tr mem :=
        (scalar32 pr r0 * scalar32 (pr .+ 4) r1 * scalar32 (pr .+ 8) r2 * scalar32 (pr .+ 12) r3
         * scalar32 (pr .+ 16) r4 * scalar32 (pr .+ 20) r5 * scalar32 (pr .+ 24) r6 * scalar32 (pr .+ 28) r7
         * array ptsto (bits.of_Z 32 1) ph hb * R)%sep mem /\
        u n = Z.of_nat (List.length hb) /\ 8 * u n < 2 ^ 32;
      ensures tr' mem' := tr' = tr /\ exists s0 s1 s2 s3 s4 s5 s6 s7 : word,
        valw [s0; s1; s2; s3; s4; s5; s6; s7] = le_combine hb mod L /\
        (scalar32 pr s0 * scalar32 (pr .+ 4) s1 * scalar32 (pr .+ 8) s2 * scalar32 (pr .+ 12) s3
         * scalar32 (pr .+ 16) s4 * scalar32 (pr .+ 20) s5 * scalar32 (pr .+ 24) s6 * scalar32 (pr .+ 28) s7
         * array ptsto (bits.of_Z 32 1) ph hb * R)%sep mem' }.

  Lemma u_dec (w o : word) : u o = 1 -> u w <> 0 -> u (Zmod.sub w o) = u w - 1.
  Proof.
    intros Ho Hw. rewrite Zmod.unsigned_sub, Ho. pose proof (bits.unsigned_range w ltac:(lia)).
    apply Z.mod_small. lia.
  Qed.

  Lemma sc_reduce_ok : program_logic_goal_for_function! sc_reduce.
  Proof.
    repeat straightline.
    assert (Hj : u j = 8 * u n).
    { subst j. rewrite Zmod.unsigned_slu. change (u 3 mod 2 ^ Z.log2 32) with 3.
      rewrite Z.shiftl_mul_pow2 by lia. pose proof (bits.unsigned_range n ltac:(lia)). rewrite Z.mod_small by lia. lia. }
    pose proof (le_combine_bound hb) as Hkb.
    eapply Loops.wp_while.
    eexists nat, lt, (fun v t m l' => exists (jw s0 s1 s2 s3 s4 s5 s6 s7 : word),
      v = Z.to_nat (u jw) /\ t = tr /\ l' = map.put l "j" jw /\ u jw <= 8 * u n /\
      valw [s0; s1; s2; s3; s4; s5; s6; s7] = (le_combine hb / 2 ^ u jw) mod L /\
      (scalar32 pr s0 * scalar32 (pr .+ 4) s1 * scalar32 (pr .+ 8) s2 * scalar32 (pr .+ 12) s3
       * scalar32 (pr .+ 16) s4 * scalar32 (pr .+ 20) s5 * scalar32 (pr .+ 24) s6 * scalar32 (pr .+ 28) s7
       * array ptsto (bits.of_Z 32 1) ph hb * R)%sep m).
    split; [exact Wf_nat.lt_wf|].
    split.
    { exists (Z.to_nat (u j)), j. do 8 eexists.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
      split; cycle 1; [ecancel_assumption|].
      rewrite Hj, Z.div_small; [| match goal with H : u n = Z.of_nat _ |- _ => rewrite H; lia end].
      unlet. cbn [valw fold_right]. rewrite !Zmod.unsigned_of_Z. reflexivity. }
    intros vv t m' l' (jw & s0 & s1 & s2 & s3 & s4 & s5 & s6 & s7 & -> & -> & -> & Hjb & Hval & Hm).
    eexists; split; [repeat straightline|].
    split.
    - intros Hnz. repeat straightline.
      straightline_call.
      { split; [ecancel_assumption|]. split.
        - rewrite Hval. apply Z.mod_pos_bound. exact L_pos.
        - subst j. rewrite (u_dec jw) by (try reflexivity; exact Hnz). lia. }
      repeat straightline.
      exists (Z.to_nat (u j)). split.
      2: { subst j. rewrite (u_dec jw) by (try reflexivity; exact Hnz). pose proof (bits.unsigned_range jw ltac:(lia)). lia. }
      exists j. do 8 eexists.
      split; [reflexivity|]. split; [reflexivity|].
      split; [unlet; rewrite map.put_put_same; reflexivity|].
      assert (Hj0 : u j = u jw - 1) by (subst j; rewrite (u_dec jw) by (try reflexivity; exact Hnz); reflexivity).
      split; [lia|].
      split; cycle 1; [ecancel_assumption|].
      match goal with H : valw _ = _ |- _ => rewrite H end.
      rewrite Hval, Hj0. apply red_step. pose proof (bits.unsigned_range jw ltac:(lia)). lia.
    - intros Hz. repeat straightline.
      do 8 eexists. split; cycle 1; [ecancel_assumption|].
      rewrite Hval, Hz. rewrite Z.pow_0_r, Z.div_1_r. reflexivity.
  Qed.
End Proofs.

#[global] Existing Instances spec_of_sc_sub_limb spec_of_sc_step spec_of_sc_reduce.
