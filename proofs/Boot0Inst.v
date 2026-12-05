(** Jalon 6a (iii), instanciation de [loop_run] sur les boucles de [boot0] et segments de réglages (suite de [Boot0Copy.v]).
    [CodeF m x] : tous les mots de [boot0_prog] sont lisibles, exécutables et décodent leur instruction. [sexec] exécute
    symboliquement une suite d'instructions sans mémoire ([lui], [addi], [slli], [add], [sub]) ; [sexec_run] la relie à [steps]. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import coqutil.Word.LittleEndianList coqutil.Map.OfListWord coqutil.Map.Properties coqutil.Word.Properties.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Spec.Machine riscv.Spec.LeakageOfInstr.
Require compiler.FlatToRiscvCommon.
From AizelinSBProofs Require Import Boot0Isa Boot0Steps Boot0Loop Boot0Copy.
From AizelinSBProofs Require Boot0.
Import Boot0 (hi20, lo12, LUI, ADDLO, sp, t0, t1, t2, KC).
Open Scope Z_scope.

Local Existing Instance Boot0Copy.mem32.
Local Existing Instance Boot0Copy.mem32_ok.
Local Existing Instance Boot0Copy.regs32.
Local Existing Instance Boot0Copy.regs32_ok.
Local Instance RV32I_bitwidth: FlatToRiscvCommon.bitwidth_iset 32 RV32IM := eq_refl.
Import riscv.Platform.RiscvMachine.

Local Arguments Memory.load_Z : simpl never.
Local Arguments Memory.store_bytes : simpl never.

(** * Pas avec trace [Some] pour [lui], [slli], [add], [sub] *)
Lemma step_lui_s regs pc npc (mem : mem32) xa log k rd imm :
  FetchAt mem xa pc (I_ (Lui rd imm)) -> 0 < rd < 32 ->
  exists k', stepf (mkRiscvMachine regs pc npc mem xa log (Some k)) =
     Some (mkRiscvMachine (map.put regs rd (Zmod.of_Z 4294967296 imm)) npc (Zmod.add npc 4) mem xa log (Some k')).
Proof.
  intros (Hx & z & Hl & Hd) Hrd.
  assert (Hrd0 : rd <> 0) by lia.
  run1_prep Hd. regsimp. eexists. reflexivity.
Qed.

Lemma step_slli_s regs pc npc (mem : mem32) xa log k rd rs sh (v : bits 32) :
  FetchAt mem xa pc (I_ (Slli rd rs sh)) -> 0 < rs < 32 -> 0 < rd < 32 -> map.get regs rs = Some v ->
  exists k', stepf (mkRiscvMachine regs pc npc mem xa log (Some k)) =
     Some (mkRiscvMachine (map.put regs rd (Zmod.slu v sh)) npc (Zmod.add npc 4) mem xa log (Some k')).
Proof.
  intros (Hx & z & Hl & Hd) Hrs Hrd Hg.
  assert (Hrs0 : rs <> 0) by lia. assert (Hrd0 : rd <> 0) by lia.
  run1_prep Hd. regsimp. eexists. reflexivity.
Qed.

Lemma step_add_s regs pc npc (mem : mem32) xa log k rd rs1 rs2 (v1 v2 : bits 32) :
  FetchAt mem xa pc (I_ (Add rd rs1 rs2)) -> 0 < rs1 < 32 -> 0 < rs2 < 32 -> 0 < rd < 32 ->
  map.get regs rs1 = Some v1 -> map.get regs rs2 = Some v2 ->
  exists k', stepf (mkRiscvMachine regs pc npc mem xa log (Some k)) =
     Some (mkRiscvMachine (map.put regs rd (Zmod.add v1 v2)) npc (Zmod.add npc 4) mem xa log (Some k')).
Proof.
  intros (Hx & z & Hl & Hd) H1 H2 Hrd G1 G2.
  assert (H10 : rs1 <> 0) by lia. assert (H20 : rs2 <> 0) by lia. assert (Hrd0 : rd <> 0) by lia.
  run1_prep Hd. regsimp. eexists. reflexivity.
Qed.

Lemma step_sub_s regs pc npc (mem : mem32) xa log k rd rs1 rs2 (v1 v2 : bits 32) :
  FetchAt mem xa pc (I_ (Sub rd rs1 rs2)) -> 0 < rs1 < 32 -> 0 < rs2 < 32 -> 0 < rd < 32 ->
  map.get regs rs1 = Some v1 -> map.get regs rs2 = Some v2 ->
  exists k', stepf (mkRiscvMachine regs pc npc mem xa log (Some k)) =
     Some (mkRiscvMachine (map.put regs rd (Zmod.sub v1 v2)) npc (Zmod.add npc 4) mem xa log (Some k')).
Proof.
  intros (Hx & z & Hl & Hd) H1 H2 Hrd G1 G2.
  assert (H10 : rs1 <> 0) by lia. assert (H20 : rs2 <> 0) by lia. assert (Hrd0 : rd <> 0) by lia.
  run1_prep Hd. regsimp. eexists. reflexivity.
Qed.

(** * Niveau [SM] *)
Lemma sm_lui regs z (m : mem32) x log k rd imm :
  FetchAt m x (W z) (I_ (Lui rd imm)) -> 0 < rd < 32 ->
  exists k', stepf (SM regs z m x log k) = Some (SM (map.put regs rd (W imm)) (z + 4) m x log k').
Proof.
  intros F H1. destruct (step_lui_s regs (W z) (Zmod.add (W z) 4) m x log k rd imm F H1) as [k' E].
  exists k'. unfold SM. rewrite W_p4. exact E.
Qed.

Lemma sm_slli regs z (m : mem32) x log k rd rs sh (v : bits 32) :
  FetchAt m x (W z) (I_ (Slli rd rs sh)) -> 0 < rs < 32 -> 0 < rd < 32 -> map.get regs rs = Some v ->
  exists k', stepf (SM regs z m x log k) = Some (SM (map.put regs rd (Zmod.slu v sh)) (z + 4) m x log k').
Proof.
  intros F H1 H2 H3. destruct (step_slli_s regs (W z) (Zmod.add (W z) 4) m x log k rd rs sh v F H1 H2 H3) as [k' E].
  exists k'. unfold SM. rewrite W_p4. exact E.
Qed.

Lemma sm_add regs z (m : mem32) x log k rd rs1 rs2 (v1 v2 : bits 32) :
  FetchAt m x (W z) (I_ (Add rd rs1 rs2)) -> 0 < rs1 < 32 -> 0 < rs2 < 32 -> 0 < rd < 32 ->
  map.get regs rs1 = Some v1 -> map.get regs rs2 = Some v2 ->
  exists k', stepf (SM regs z m x log k) = Some (SM (map.put regs rd (Zmod.add v1 v2)) (z + 4) m x log k').
Proof.
  intros F H1 H2 H3 H4 H5. destruct (step_add_s regs (W z) (Zmod.add (W z) 4) m x log k rd rs1 rs2 v1 v2 F H1 H2 H3 H4 H5) as [k' E].
  exists k'. unfold SM. rewrite W_p4. exact E.
Qed.

Lemma sm_sub regs z (m : mem32) x log k rd rs1 rs2 (v1 v2 : bits 32) :
  FetchAt m x (W z) (I_ (Sub rd rs1 rs2)) -> 0 < rs1 < 32 -> 0 < rs2 < 32 -> 0 < rd < 32 ->
  map.get regs rs1 = Some v1 -> map.get regs rs2 = Some v2 ->
  exists k', stepf (SM regs z m x log k) = Some (SM (map.put regs rd (Zmod.sub v1 v2)) (z + 4) m x log k').
Proof.
  intros F H1 H2 H3 H4 H5. destruct (step_sub_s regs (W z) (Zmod.add (W z) 4) m x log k rd rs1 rs2 v1 v2 F H1 H2 H3 H4 H5) as [k' E].
  exists k'. unfold SM. rewrite W_p4. exact E.
Qed.

(** * Exécution symbolique des suites sans mémoire *)
Definition rok (r : Z) : bool := ((0 <? r) && (r <? 32))%bool.
Lemma rok_spec r : rok r = true -> 0 < r < 32.
Proof. unfold rok. rewrite Bool.andb_true_iff, !Z.ltb_lt. tauto. Qed.

Definition sx1 (i : Instruction) (regs : regs32) : option regs32 :=
  match i with
  | IInstruction (Lui rd imm) => if rok rd then Some (map.put regs rd (W imm)) else None
  | IInstruction (Addi rd rs imm) =>
      if (rok rd && rok rs)%bool then match map.get regs rs with Some v => Some (map.put regs rd (Zmod.add v (W imm))) | None => None end else None
  | IInstruction (Slli rd rs sh) =>
      if (rok rd && rok rs)%bool then match map.get regs rs with Some v => Some (map.put regs rd (Zmod.slu v sh)) | None => None end else None
  | IInstruction (Add rd rs1 rs2) =>
      if (rok rd && rok rs1 && rok rs2)%bool then
        match map.get regs rs1, map.get regs rs2 with Some v1, Some v2 => Some (map.put regs rd (Zmod.add v1 v2)) | _, _ => None end
      else None
  | IInstruction (Sub rd rs1 rs2) =>
      if (rok rd && rok rs1 && rok rs2)%bool then
        match map.get regs rs1, map.get regs rs2 with Some v1, Some v2 => Some (map.put regs rd (Zmod.sub v1 v2)) | _, _ => None end
      else None
  | _ => None
  end.

Fixpoint sexec (l : list Instruction) (regs : regs32) : option regs32 :=
  match l with [] => Some regs | i :: r => match sx1 i regs with Some g => sexec r g | None => None end end.

Section Run1.
  Context (regs regs' : regs32) (z : Z) (m : mem32) (x : @XAddrs 32) (log : list LogItem) (k : list LeakageEvent).
  Lemma run_lui rd imm : sx1 (I_ (Lui rd imm)) regs = Some regs' -> FetchAt m x (W z) (I_ (Lui rd imm)) ->
    exists k', stepf (SM regs z m x log k) = Some (SM regs' (z + 4) m x log k').
  Proof.
    intros H F. unfold sx1, I_ in H; cbv iota in H. destruct (rok rd) eqn:Hr; [|discriminate]. inversion H; subst. exact (sm_lui regs z m x log k _ _ F (rok_spec _ Hr)).
  Qed.
  Lemma run_addi rd rs imm : sx1 (I_ (Addi rd rs imm)) regs = Some regs' -> FetchAt m x (W z) (I_ (Addi rd rs imm)) ->
    exists k', stepf (SM regs z m x log k) = Some (SM regs' (z + 4) m x log k').
  Proof.
    intros H F. unfold sx1, I_ in H; cbv iota in H. destruct (rok rd && rok rs)%bool eqn:Hr; [|discriminate]. apply Bool.andb_true_iff in Hr as [Hr1 Hr2].
    destruct (map.get regs rs) as [v|] eqn:Hv; [|discriminate]. inversion H; subst.
    exact (sm_addi regs z m x log k _ _ _ v F (rok_spec _ Hr2) (rok_spec _ Hr1) Hv).
  Qed.
  Lemma run_slli rd rs sh : sx1 (I_ (Slli rd rs sh)) regs = Some regs' -> FetchAt m x (W z) (I_ (Slli rd rs sh)) ->
    exists k', stepf (SM regs z m x log k) = Some (SM regs' (z + 4) m x log k').
  Proof.
    intros H F. unfold sx1, I_ in H; cbv iota in H. destruct (rok rd && rok rs)%bool eqn:Hr; [|discriminate]. apply Bool.andb_true_iff in Hr as [Hr1 Hr2].
    destruct (map.get regs rs) as [v|] eqn:Hv; [|discriminate]. inversion H; subst.
    exact (sm_slli regs z m x log k _ _ _ v F (rok_spec _ Hr2) (rok_spec _ Hr1) Hv).
  Qed.
  Lemma run_add rd rs1 rs2 : sx1 (I_ (Add rd rs1 rs2)) regs = Some regs' -> FetchAt m x (W z) (I_ (Add rd rs1 rs2)) ->
    exists k', stepf (SM regs z m x log k) = Some (SM regs' (z + 4) m x log k').
  Proof.
    intros H F. unfold sx1, I_ in H; cbv iota in H. destruct (rok rd && rok rs1 && rok rs2)%bool eqn:Hr; [|discriminate]. apply Bool.andb_true_iff in Hr as [Hr Hr3].
    apply Bool.andb_true_iff in Hr as [Hr1 Hr2].
    destruct (map.get regs rs1) as [v1|] eqn:Hv1; [|discriminate]. destruct (map.get regs rs2) as [v2|] eqn:Hv2; [|discriminate].
    inversion H; subst. exact (sm_add regs z m x log k _ _ _ v1 v2 F (rok_spec _ Hr2) (rok_spec _ Hr3) (rok_spec _ Hr1) Hv1 Hv2).
  Qed.
  Lemma run_sub rd rs1 rs2 : sx1 (I_ (Sub rd rs1 rs2)) regs = Some regs' -> FetchAt m x (W z) (I_ (Sub rd rs1 rs2)) ->
    exists k', stepf (SM regs z m x log k) = Some (SM regs' (z + 4) m x log k').
  Proof.
    intros H F. unfold sx1, I_ in H; cbv iota in H. destruct (rok rd && rok rs1 && rok rs2)%bool eqn:Hr; [|discriminate]. apply Bool.andb_true_iff in Hr as [Hr Hr3].
    apply Bool.andb_true_iff in Hr as [Hr1 Hr2].
    destruct (map.get regs rs1) as [v1|] eqn:Hv1; [|discriminate]. destruct (map.get regs rs2) as [v2|] eqn:Hv2; [|discriminate].
    inversion H; subst. exact (sm_sub regs z m x log k _ _ _ v1 v2 F (rok_spec _ Hr2) (rok_spec _ Hr3) (rok_spec _ Hr1) Hv1 Hv2).
  Qed.
End Run1.

Lemma sx1_run i regs regs' z (m : mem32) x log k :
  sx1 i regs = Some regs' -> FetchAt m x (W z) i ->
  exists k', stepf (SM regs z m x log k) = Some (SM regs' (z + 4) m x log k').
Proof.
  intros H F. destruct i; cbn in H; try discriminate. match goal with i0 : InstructionI |- _ => destruct i0; cbn in H; try discriminate end;
  first [ exact (run_lui _ _ _ _ _ _ _ _ _ H F) | exact (run_addi _ _ _ _ _ _ _ _ _ _ H F) | exact (run_slli _ _ _ _ _ _ _ _ _ _ H F)
        | exact (run_add _ _ _ _ _ _ _ _ _ _ H F) | exact (run_sub _ _ _ _ _ _ _ _ _ _ H F) ].
Qed.

Lemma sexec_run l : forall regs regs' z (m : mem32) x log k,
  sexec l regs = Some regs' ->
  (forall j ins, nth_error l j = Some ins -> FetchAt m x (W (z + 4 * Z.of_nat j)) ins) ->
  exists k', Boot0Safe.steps RM stepf (length l) (SM regs z m x log k) = Some (SM regs' (z + 4 * Z.of_nat (length l)) m x log k').
Proof.
  induction l as [|i r IH]; intros regs regs' z m x log k H F.
  - cbn in H. inversion H; subst. exists k. cbn [length Boot0Safe.steps]. replace (z + 4 * Z.of_nat 0) with z by (cbn; lia). reflexivity.
  - cbn [sexec] in H. destruct (sx1 i regs) as [g|] eqn:Hg; [|discriminate].
    destruct (sx1_run i regs g z m x log k Hg ltac:(specialize (F 0%nat i eq_refl); replace (z + 4 * Z.of_nat 0) with z in F by (cbn; lia); exact F)) as [k1 E1].
    destruct (IH g regs' (z + 4) m x log k1 H ltac:(intros j ins Hj; specialize (F (S j) ins Hj);
              replace (z + 4 + 4 * Z.of_nat j) with (z + 4 * Z.of_nat (S j)) by lia; exact F)) as [k2 E2].
    exists k2. cbn [length Boot0Safe.steps]. rewrite E1. replace (z + 4 * Z.of_nat (S (length r))) with (z + 4 + 4 * Z.of_nat (length r)) by lia. exact E2.
Qed.

(** * Le code de [boot0] dans l'état *)
Definition CodeF (m : mem32) (x : @XAddrs 32) : Prop :=
  forall j ins, nth_error Boot0.boot0_prog j = Some ins -> FetchAt m x (W (Boot0.addr_of (Z.of_nat j))) ins.

Definition slice (a n : nat) : list Instruction := firstn n (skipn a Boot0.boot0_prog).

Lemma addr_off i k : Boot0.addr_of i + 4 * k = Boot0.addr_of (i + k).
Proof. unfold Boot0.addr_of. lia. Qed.

Lemma slice_fetch m x a n : CodeF m x -> forall j ins, nth_error (slice a n) j = Some ins ->
  FetchAt m x (W (Boot0.addr_of (Z.of_nat a) + 4 * Z.of_nat j)) ins.
Proof.
  intros HC j ins H. unfold slice in H. rewrite nth_error_firstn in H.
  destruct (j <? n)%nat; [|discriminate]. rewrite nth_error_skipn in H.
  rewrite addr_off. replace (Z.of_nat a + Z.of_nat j) with (Z.of_nat (a + j)) by lia. exact (HC _ _ H).
Qed.

Lemma stage_run m x a n regs regs' log k : CodeF m x -> sexec (slice a n) regs = Some regs' -> length (slice a n) = n ->
  exists k', Boot0Safe.steps RM stepf n (SM regs (Boot0.addr_of (Z.of_nat a)) m x log k) =
    Some (SM regs' (Boot0.addr_of (Z.of_nat (a + n))) m x log k').
Proof.
  intros HC H Hl. destruct (sexec_run (slice a n) regs regs' (Boot0.addr_of (Z.of_nat a)) m x log k H (slice_fetch m x a n HC)) as [k' E].
  rewrite Hl in E. exists k'. rewrite E. f_equal. f_equal. rewrite addr_off. f_equal. lia.
Qed.

Lemma CF m x : CodeF m x -> forall i ins, 0 <= i -> nth_error Boot0.boot0_prog (Z.to_nat i) = Some ins ->
  FetchAt m x (W (Boot0.addr_of i)) ins.
Proof.
  intros HC i ins Hi H. pose proof (HC _ _ H) as F. rewrite Z2Nat.id in F by lia. exact F.
Qed.

Lemma boot0_base_val : Boot0.boot0_base = 63208.
Proof. vm_compute. reflexivity. Qed.

Lemma addr_lo i : 0 <= i -> i <= 65 -> 32768 <= Boot0.addr_of i /\ Boot0.addr_of i + 4 <= 2 ^ 32.
Proof. intros. unfold Boot0.addr_of. rewrite boot0_base_val. assert (E : 2 ^ 32 = 4294967296) by reflexivity. rewrite E. lia. Qed.

Lemma CodeF_stable m0 m x0 x : Stable m0 m x0 x 16384 32768 -> CodeF m0 x0 -> CodeF m x.
Proof.
  intros HS HC j ins H. pose proof (HC _ _ H) as F.
  assert (Hj : (j < 65)%nat).
  { rewrite <- Boot0.boot0_length. apply nth_error_Some. rewrite H. discriminate. }
  destruct (addr_lo (Z.of_nat j) ltac:(lia) ltac:(lia)) as [A B].
  exact (FetchAt_stable m0 m x0 x 16384 32768 (Boot0.addr_of (Z.of_nat j)) _ HS ltac:(lia) B (or_intror A) F).
Qed.

Lemma const_ok a : Zmod.add (W (hi20 a * 4096)) (W (lo12 a)) = W a.
Proof. rewrite W_add. f_equal. unfold lo12. lia. Qed.

Local Arguments W : simpl never.
Local Arguments map.put : simpl never. Local Arguments map.get : simpl never.
Local Arguments Boot0.KC : simpl never. Local Arguments Boot0.CRED : simpl never. Local Arguments Boot0.TAB : simpl never.
Local Arguments Boot0.CST : simpl never. Local Arguments Boot0.PBUF : simpl never. Local Arguments Boot0.PS : simpl never.
Local Arguments Boot0.PW : simpl never. Local Arguments Boot0.VERIFY : simpl never.

Ltac neq := unfold Boot0.x0, Boot0.ra, Boot0.sp, Boot0.t0, Boot0.t1, Boot0.t2, Boot0.a0, Boot0.a1, Boot0.a2, Boot0.a3, Boot0.a4, Boot0.t3, Boot0.t4, Boot0.t5, Boot0.t6; lia.
Tactic Notation "gp" := repeat (rewrite map.get_put_same || (rewrite map.get_put_diff by neq)).

(** * Réglages 0–5 *)
Lemma stage0_regs (regs : regs32) : exists regs', sexec (slice 0 6) regs = Some regs' /\
    map.get regs' 2 = Some (W 32768) /\ map.get regs' 5 = Some (W Boot0.KC) /\ map.get regs' 6 = Some (W (16384 + 1968)) /\
    map.get regs' 7 = Some (W (16384 + 1968 + 640)) /\
    forall r, r <> 2 -> r <> 5 -> r <> 6 -> r <> 7 -> map.get regs' r = map.get regs r.
Proof.
  assert (Hs : slice 0 6 = [I_ (Lui sp 0x8000); LUI t0 KC; ADDLO t0 KC; I_ (Lui t1 0x4000); I_ (Addi t1 t1 1968); I_ (Addi t2 t1 640)])
    by (vm_compute; reflexivity).
  rewrite Hs. unfold LUI, ADDLO.
  eexists; split.
  { cbn [sexec sx1]; cbn. gp. reflexivity. }
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - gp. reflexivity.
  - gp. rewrite const_ok. reflexivity.
  - gp. rewrite W_add. reflexivity.
  - gp. rewrite !W_add. reflexivity.
  - intros r H2 H5 H6 H7. gp. reflexivity.
Qed.

Lemma stage_go (P : regs32 -> Prop) (m : mem32) x a n regs log k : CodeF m x -> length (slice a n) = n ->
  (exists regs', sexec (slice a n) regs = Some regs' /\ P regs') ->
  exists regs' k', Boot0Safe.steps RM stepf n (SM regs (Boot0.addr_of (Z.of_nat a)) m x log k) =
    Some (SM regs' (Boot0.addr_of (Z.of_nat (a + n))) m x log k') /\ P regs'.
Proof.
  intros HC Hl (regs' & H & HP). destruct (stage_run m x a n regs regs' log k HC H Hl) as [k' E].
  exists regs', k'. split; assumption.
Qed.

Lemma stage0 (m : mem32) x regs log k : CodeF m x ->
  exists regs' k', Boot0Safe.steps RM stepf 6 (SM regs (Boot0.addr_of 0) m x log k) = Some (SM regs' (Boot0.addr_of 6) m x log k') /\
    map.get regs' 2 = Some (W 32768) /\ map.get regs' 5 = Some (W Boot0.KC) /\ map.get regs' 6 = Some (W (16384 + 1968)) /\
    map.get regs' 7 = Some (W (16384 + 1968 + 640)) /\
    forall r, r <> 2 -> r <> 5 -> r <> 6 -> r <> 7 -> map.get regs' r = map.get regs r.
Proof.
  intros HC. exact (stage_go _ m x 0 6 regs log k HC ltac:(vm_compute; reflexivity) (stage0_regs regs)).
Qed.

(** * Boucles de copie de [boot0] : [loop_run] à l'indice [i] *)
Lemma copy_loop (m0 : mem32) (x0 : @XAddrs 32) (HC : CodeF m0 x0) (i rs rd rt rc re : Z) (log : list LogItem) (n : nat)
  (Hi : 0 <= i) (Hi2 : i + 5 <= 65)
  (Hrs : 0 < rs < 32) (Hrd : 0 < rd < 32) (Hrt : 0 < rt < 32) (Hre : 0 < re < 32)
  (Hsd : rs <> rd) (Hts : rt <> rs) (Htd : rt <> rd) (Hes : re <> rs) (Hed : re <> rd) (Het : re <> rt)
  (N0 : nth_error Boot0.boot0_prog (Z.to_nat i) = Some (I_ (Lw rt rs 0)))
  (N1 : nth_error Boot0.boot0_prog (Z.to_nat (i + 1)) = Some (I_ (Sw rd rt 0)))
  (N2 : nth_error Boot0.boot0_prog (Z.to_nat (i + 2)) = Some (I_ (Addi rs rs 4)))
  (N3 : nth_error Boot0.boot0_prog (Z.to_nat (i + 3)) = Some (I_ (Addi rd rd 4)))
  (N4 : nth_error Boot0.boot0_prog (Z.to_nat (i + 4)) = Some (I_ (Bne rc re (-16))))
  (Hal : Zmod.eqb (Zmod.umod (W (Boot0.addr_of i)) 4) (W 0) = true) :
  forall (regs : regs32) (m : mem32) (x : @XAddrs 32) (k : list LeakageEvent) s d c e,
    (rc = rs /\ c = s) \/ (rc = rd /\ c = d) ->
    0 <= s -> s + 4 * (Z.of_nat n + 1) <= 2 ^ 32 -> (s + 4 * (Z.of_nat n + 1) <= 16384 \/ 32768 <= s) ->
    16384 <= d -> d + 4 * (Z.of_nat n + 1) <= 32768 ->
    map.get regs rs = Some (W s) -> map.get regs rd = Some (W d) -> map.get regs re = Some (W e) ->
    0 <= e < 2 ^ 32 -> 0 <= c -> c + 4 * (Z.of_nat n + 1) = e ->
    Stable m0 m x0 x 16384 32768 -> Present m 16384 32768 ->
    (forall a, s <= a < s + 4 * (Z.of_nat n + 1) -> exists b, map.get m0 (W a) = Some b) ->
    exists regs' m' x' k',
      Boot0Safe.steps RM stepf (5 * S n) (SM regs (Boot0.addr_of i) m x log k) = Some (SM regs' (Boot0.addr_of (i + 5)) m' x' log k') /\
      RU regs regs' rs rd rt (W (s + 4 * (Z.of_nat n + 1))) (W (d + 4 * (Z.of_nat n + 1))) /\
      CopyProp m m' s d (Z.of_nat n + 1) /\ Stable m0 m' x0 x' 16384 32768 /\ Present m' 16384 32768.
Proof.
  intros regs m x k s d c e H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15.
  assert (P32 : 2 ^ 32 = 4294967296) by reflexivity.
  destruct (addr_lo i ltac:(lia) ltac:(lia)) as [A1 A2].
  assert (E1 : Boot0.addr_of i + 4 = Boot0.addr_of (i + 1)) by (unfold Boot0.addr_of; lia).
  assert (E2 : Boot0.addr_of i + 8 = Boot0.addr_of (i + 2)) by (unfold Boot0.addr_of; lia).
  assert (E3 : Boot0.addr_of i + 12 = Boot0.addr_of (i + 3)) by (unfold Boot0.addr_of; lia).
  assert (E4 : Boot0.addr_of i + 16 = Boot0.addr_of (i + 4)) by (unfold Boot0.addr_of; lia).
  assert (E5 : Boot0.addr_of i + 20 = Boot0.addr_of (i + 5)) by (unfold Boot0.addr_of; lia).
  destruct (addr_lo (i + 5) ltac:(lia) ltac:(lia)) as [A3 A4].
  assert (Q20 : Boot0.addr_of i + 20 <= 2 ^ 32) by (rewrite E5; lia).
  destruct (loop_run m0 x0 16384 32768 (Boot0.addr_of i) rs rd rt rc re log ltac:(lia) Q20 (or_intror A1) ltac:(lia) ltac:(lia)
      Hrs Hrd Hrt Hre Hsd Hts Htd Hes Hed Het
      (CF m0 x0 HC i _ Hi N0)
      ltac:(rewrite E1; exact (CF m0 x0 HC (i + 1) _ ltac:(lia) N1))
      ltac:(rewrite E2; exact (CF m0 x0 HC (i + 2) _ ltac:(lia) N2))
      ltac:(rewrite E3; exact (CF m0 x0 HC (i + 3) _ ltac:(lia) N3))
      ltac:(rewrite E4; exact (CF m0 x0 HC (i + 4) _ ltac:(lia) N4))
      Hal n regs m x k s d c e H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15) as (regs' & m' & x' & k' & E & R & C & S & P).
  exists regs', m', x', k'. rewrite <- E5. exact (conj E (conj R (conj C (conj S P)))).
Qed.

Lemma KC_val : Boot0.KC = 62340. Proof. vm_compute. reflexivity. Qed.
Lemma CRED_val : Boot0.CRED = 62980. Proof. vm_compute. reflexivity. Qed.
Lemma TAB_val : Boot0.TAB = 63076. Proof. vm_compute. reflexivity. Qed.
Lemma CST_val : Boot0.CST = 62060. Proof. vm_compute. reflexivity. Qed.
Lemma PBUF_val : Boot0.PBUF = 19744. Proof. vm_compute. reflexivity. Qed.
Lemma PS_val : Boot0.PS = 19712. Proof. vm_compute. reflexivity. Qed.

(** * Segment K : réglages 0–5 et boucle 6–10 (160 mots de [KC] vers [pW + 1968]) *)
Lemma segK (m0 : mem32) (x0 : @XAddrs 32) (HC : CodeF m0 x0) (m : mem32) (x : @XAddrs 32) (regs : regs32) log k :
  Stable m0 m x0 x 16384 32768 -> Present m 16384 32768 ->
  (forall a, Boot0.KC <= a < Boot0.KC + 640 -> exists b, map.get m0 (W a) = Some b) ->
  exists regs' m' x' k',
    Boot0Safe.steps RM stepf (6 + 5 * 160) (SM regs (Boot0.addr_of 0) m x log k) = Some (SM regs' (Boot0.addr_of 11) m' x' log k') /\
    map.get regs' 2 = Some (W 32768) /\ map.get regs' 5 = Some (W (Boot0.KC + 640)) /\
    map.get regs' 6 = Some (W (16384 + 1968 + 640)) /\ map.get regs' 7 = Some (W (16384 + 1968 + 640)) /\
    (forall r, r <> 2 -> r <> 5 -> r <> 6 -> r <> 7 -> r <> 28 -> map.get regs' r = map.get regs r) /\
    CopyProp m m' Boot0.KC (16384 + 1968) 160 /\ Stable m0 m' x0 x' 16384 32768 /\ Present m' 16384 32768.
Proof.
  intros HS HP Hsrc.
  assert (P32 : 2 ^ 32 = 4294967296) by reflexivity. pose proof KC_val as KV. assert (Hz : 32768 <= Boot0.KC) by lia.
  destruct (stage0 m x regs log k (CodeF_stable m0 m x0 x HS HC)) as (regs1 & k1 & E0 & G2 & G5 & G6 & G7 & Fr).
  destruct (copy_loop m0 x0 HC 6 5 6 28 6 7 log 159 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
      regs1 m x k1 Boot0.KC (16384 + 1968) (16384 + 1968) (16384 + 1968 + 640) (or_intror (conj eq_refl eq_refl))
      ltac:(change (Z.of_nat 159) with 159; lia) ltac:(change (Z.of_nat 159) with 159; lia)
      (or_intror Hz) ltac:(lia) ltac:(change (Z.of_nat 159) with 159; lia)
      G5 G6 G7 ltac:(lia) ltac:(lia) ltac:(change (Z.of_nat 159) with 159; lia) HS HP
      ltac:(intros a Ha; apply Hsrc; change (Z.of_nat 159) with 159 in Ha; lia))
    as (regs' & m' & x' & k' & E1 & R & C & S & P).
  destruct R as (w & A5 & A6 & Aw & Fr2).
  exists regs', m', x', k'.
  replace (Boot0.KC + 4 * (Z.of_nat 159 + 1)) with (Boot0.KC + 640) in A5 by (change (Z.of_nat 159) with 159; lia).
  replace (16384 + 1968 + 4 * (Z.of_nat 159 + 1)) with (16384 + 1968 + 640) in A6 by (change (Z.of_nat 159) with 159; lia).
  refine (conj _ (conj _ (conj A5 (conj A6 (conj _ (conj _ (conj _ (conj S P)))))))).
  - rewrite (Boot0Safe.steps_plus RM stepf 6 (5 * 160)), E0. exact E1.
  - rewrite (Fr2 2) by lia. exact G2.
  - rewrite (Fr2 7) by lia. exact G7.
  - intros r H2 H5 H6 H7 H28. rewrite (Fr2 r) by assumption. apply Fr; assumption.
  - replace (Z.of_nat 159 + 1) with 160 in C by (change (Z.of_nat 159) with 159; lia). exact C.
Qed.

(** * Segment R‖A : réglages 11–15 et boucle 16–20 (16 mots de [CRED] vers [PBUF]) *)
Lemma stage1_regs (regs : regs32) : exists regs', sexec (slice 11 5) regs = Some regs' /\
    map.get regs' 5 = Some (W Boot0.CRED) /\ map.get regs' 6 = Some (W Boot0.PBUF) /\
    map.get regs' 7 = Some (W (Boot0.PBUF + 64)) /\
    forall r, r <> 5 -> r <> 6 -> r <> 7 -> map.get regs' r = map.get regs r.
Proof.
  assert (Hs : slice 11 5 = [LUI t0 Boot0.CRED; ADDLO t0 Boot0.CRED; LUI t1 Boot0.PBUF; ADDLO t1 Boot0.PBUF; I_ (Addi t2 t1 64)])
    by (vm_compute; reflexivity).
  rewrite Hs. unfold LUI, ADDLO.
  eexists; split.
  { cbn [sexec sx1]; cbn. gp. reflexivity. }
  refine (conj _ (conj _ (conj _ _))).
  - gp. rewrite const_ok. reflexivity.
  - gp. rewrite const_ok. reflexivity.
  - gp. rewrite const_ok, W_add. reflexivity.
  - intros r H5 H6 H7. gp. reflexivity.
Qed.

Lemma stage1 (m : mem32) x regs log k : CodeF m x ->
  exists regs' k', Boot0Safe.steps RM stepf 5 (SM regs (Boot0.addr_of 11) m x log k) = Some (SM regs' (Boot0.addr_of 16) m x log k') /\
    map.get regs' 5 = Some (W Boot0.CRED) /\ map.get regs' 6 = Some (W Boot0.PBUF) /\
    map.get regs' 7 = Some (W (Boot0.PBUF + 64)) /\
    forall r, r <> 5 -> r <> 6 -> r <> 7 -> map.get regs' r = map.get regs r.
Proof.
  intros HC. exact (stage_go _ m x 11 5 regs log k HC ltac:(vm_compute; reflexivity) (stage1_regs regs)).
Qed.

Lemma segRA (m0 : mem32) (x0 : @XAddrs 32) (HC : CodeF m0 x0) (m : mem32) (x : @XAddrs 32) (regs : regs32) log k :
  Stable m0 m x0 x 16384 32768 -> Present m 16384 32768 ->
  (forall a, Boot0.CRED <= a < Boot0.CRED + 64 -> exists b, map.get m0 (W a) = Some b) ->
  exists regs' m' x' k',
    Boot0Safe.steps RM stepf (5 + 5 * 16) (SM regs (Boot0.addr_of 11) m x log k) = Some (SM regs' (Boot0.addr_of 21) m' x' log k') /\
    map.get regs' 5 = Some (W (Boot0.CRED + 64)) /\ map.get regs' 6 = Some (W (Boot0.PBUF + 64)) /\
    map.get regs' 7 = Some (W (Boot0.PBUF + 64)) /\
    (forall r, r <> 5 -> r <> 6 -> r <> 7 -> r <> 28 -> map.get regs' r = map.get regs r) /\
    CopyProp m m' Boot0.CRED Boot0.PBUF 16 /\ Stable m0 m' x0 x' 16384 32768 /\ Present m' 16384 32768.
Proof.
  intros HS HP Hsrc.
  assert (P32 : 2 ^ 32 = 4294967296) by reflexivity. pose proof CRED_val as KV. pose proof PBUF_val as PV.
  assert (Hz : 32768 <= Boot0.CRED) by lia.
  destruct (stage1 m x regs log k (CodeF_stable m0 m x0 x HS HC)) as (regs1 & k1 & E0 & G5 & G6 & G7 & Fr).
  destruct (copy_loop m0 x0 HC 16 5 6 28 6 7 log 15 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
      regs1 m x k1 Boot0.CRED Boot0.PBUF Boot0.PBUF (Boot0.PBUF + 64) (or_intror (conj eq_refl eq_refl))
      ltac:(change (Z.of_nat 15) with 15; lia) ltac:(change (Z.of_nat 15) with 15; lia)
      (or_intror Hz) ltac:(lia) ltac:(change (Z.of_nat 15) with 15; lia)
      G5 G6 G7 ltac:(lia) ltac:(lia) ltac:(change (Z.of_nat 15) with 15; lia) HS HP
      ltac:(intros a Ha; apply Hsrc; change (Z.of_nat 15) with 15 in Ha; lia))
    as (regs' & m' & x' & k' & E1 & R & C & S & P).
  destruct R as (w & A5 & A6 & Aw & Fr2).
  exists regs', m', x', k'.
  replace (Boot0.CRED + 4 * (Z.of_nat 15 + 1)) with (Boot0.CRED + 64) in A5 by (change (Z.of_nat 15) with 15; lia).
  replace (Boot0.PBUF + 4 * (Z.of_nat 15 + 1)) with (Boot0.PBUF + 64) in A6 by (change (Z.of_nat 15) with 15; lia).
  refine (conj _ (conj A5 (conj A6 (conj _ (conj _ (conj _ (conj S P))))))).
  - rewrite (Boot0Safe.steps_plus RM stepf 5 (5 * 16)), E0. exact E1.
  - rewrite (Fr2 7) by lia. exact G7.
  - intros r H5 H6 H7 H28. rewrite (Fr2 r) by assumption. apply Fr; assumption.
  - replace (Z.of_nat 15 + 1) with 16 in C by (change (Z.of_nat 15) with 15; lia). exact C.
Qed.

(** * Segment S : réglages 21–23 et boucle 24–28 (8 mots de [CRED + 64] vers [PS]) *)
Lemma stage2_regs (regs : regs32) : exists regs', sexec (slice 21 3) regs = Some regs' /\
    map.get regs' 30 = Some (W Boot0.PS) /\ map.get regs' 31 = Some (W (Boot0.PS + 32)) /\
    forall r, r <> 30 -> r <> 31 -> map.get regs' r = map.get regs r.
Proof.
  assert (Hs : slice 21 3 = [LUI Boot0.t5 Boot0.PS; ADDLO Boot0.t5 Boot0.PS; I_ (Addi Boot0.t6 Boot0.t5 32)])
    by (vm_compute; reflexivity).
  rewrite Hs. unfold LUI, ADDLO.
  eexists; split.
  { cbn [sexec sx1]; cbn. gp. reflexivity. }
  refine (conj _ (conj _ _)).
  - gp. rewrite const_ok. reflexivity.
  - gp. rewrite const_ok, W_add. reflexivity.
  - intros r H5 H6. gp. reflexivity.
Qed.

Lemma stage2 (m : mem32) x regs log k : CodeF m x ->
  exists regs' k', Boot0Safe.steps RM stepf 3 (SM regs (Boot0.addr_of 21) m x log k) = Some (SM regs' (Boot0.addr_of 24) m x log k') /\
    map.get regs' 30 = Some (W Boot0.PS) /\ map.get regs' 31 = Some (W (Boot0.PS + 32)) /\
    forall r, r <> 30 -> r <> 31 -> map.get regs' r = map.get regs r.
Proof.
  intros HC. exact (stage_go _ m x 21 3 regs log k HC ltac:(vm_compute; reflexivity) (stage2_regs regs)).
Qed.

Lemma segS (m0 : mem32) (x0 : @XAddrs 32) (HC : CodeF m0 x0) (m : mem32) (x : @XAddrs 32) (regs : regs32) log k :
  map.get regs 5 = Some (W (Boot0.CRED + 64)) ->
  Stable m0 m x0 x 16384 32768 -> Present m 16384 32768 ->
  (forall a, Boot0.CRED + 64 <= a < Boot0.CRED + 96 -> exists b, map.get m0 (W a) = Some b) ->
  exists regs' m' x' k',
    Boot0Safe.steps RM stepf (3 + 5 * 8) (SM regs (Boot0.addr_of 21) m x log k) = Some (SM regs' (Boot0.addr_of 29) m' x' log k') /\
    map.get regs' 5 = Some (W (Boot0.CRED + 96)) /\
    map.get regs' 30 = Some (W (Boot0.PS + 32)) /\ map.get regs' 31 = Some (W (Boot0.PS + 32)) /\
    (forall r, r <> 5 -> r <> 30 -> r <> 31 -> r <> 28 -> map.get regs' r = map.get regs r) /\
    CopyProp m m' (Boot0.CRED + 64) Boot0.PS 8 /\ Stable m0 m' x0 x' 16384 32768 /\ Present m' 16384 32768.
Proof.
  intros G5 HS HP Hsrc.
  assert (P32 : 2 ^ 32 = 4294967296) by reflexivity. pose proof CRED_val as KV. pose proof PS_val as PV.
  assert (Hz : 32768 <= Boot0.CRED + 64) by lia.
  destruct (stage2 m x regs log k (CodeF_stable m0 m x0 x HS HC)) as (regs1 & k1 & E0 & G30 & G31 & Fr).
  assert (G5' : map.get regs1 5 = Some (W (Boot0.CRED + 64))) by (rewrite Fr by lia; exact G5).
  destruct (copy_loop m0 x0 HC 24 5 30 28 30 31 log 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
      regs1 m x k1 (Boot0.CRED + 64) Boot0.PS Boot0.PS (Boot0.PS + 32) (or_intror (conj eq_refl eq_refl))
      ltac:(change (Z.of_nat 7) with 7; lia) ltac:(change (Z.of_nat 7) with 7; lia)
      (or_intror Hz) ltac:(lia) ltac:(change (Z.of_nat 7) with 7; lia)
      G5' G30 G31 ltac:(lia) ltac:(lia) ltac:(change (Z.of_nat 7) with 7; lia) HS HP
      ltac:(intros a Ha; apply Hsrc; change (Z.of_nat 7) with 7 in Ha; lia))
    as (regs' & m' & x' & k' & E1 & R & C & S & P).
  destruct R as (w & A5 & A30 & Aw & Fr2).
  exists regs', m', x', k'.
  replace (Boot0.CRED + 64 + 4 * (Z.of_nat 7 + 1)) with (Boot0.CRED + 96) in A5 by (change (Z.of_nat 7) with 7; lia).
  replace (Boot0.PS + 4 * (Z.of_nat 7 + 1)) with (Boot0.PS + 32) in A30 by (change (Z.of_nat 7) with 7; lia).
  refine (conj _ (conj A5 (conj A30 (conj _ (conj _ (conj _ (conj S P))))))).
  - rewrite (Boot0Safe.steps_plus RM stepf 3 (5 * 8)), E0. exact E1.
  - rewrite (Fr2 31) by lia. exact G31.
  - intros r H5 H30 H31 H28. rewrite (Fr2 r) by assumption. apply Fr; assumption.
  - replace (Z.of_nat 7 + 1) with 8 in C by (change (Z.of_nat 7) with 7; lia). exact C.
Qed.

Print Assumptions segK.
Print Assumptions segRA.
Print Assumptions segS.
