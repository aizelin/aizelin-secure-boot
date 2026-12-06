(** Jalon 6a (iv) : théorème composé de [boot0] : de l'état initial de [boot0] (indice 0) au premier [mret] (indice 63) :
    [a0 = 1] et [VerOK Rb' Ab' Mb' Sb'], où [Rb' ++ Ab' ++ Mb'] (CRED[64] ++ TAB[132] ++ segments) et [Sb'] (CRED+64) sont
    des octets de l'image initiale [m0].  Assemble [boot0_run] (via [s_call_ok], [L = blobL]), le saut [jal ra, verify]
    et [verify_run] ([verify_jump_safe_boot0]). *)
From Stdlib Require Import ZArith Lia List Zmod.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ coqutil.Byte.
Require Import coqutil.Word.LittleEndianList coqutil.Map.OfListWord coqutil.Map.Properties.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimal.
Require Import coqutil.Map.Properties compiler.regs_initialized compiler.Registers compiler.SeparationLogic.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
From AizelinSBProofs Require Import Boot0Isa Boot0Loop Boot0Copy Boot0Inst Boot0Inst3 Boot0Bytes Boot0Final Boot0Final2 Boot0Regs Boot0MokChain Boot0Metric Boot0Call Boot0Jump Boot0Mok Boot0Tail Boot0Blob Boot0SCallOk.
From AizelinSBProofs Require Boot0 Boot0Safe Ed25519J5Size BootPlan.
From AizelinSB Require Sha512 Sha512Sched.
Import riscv.Platform.RiscvMachine.
Local Open Scope Z_scope.
#[local] Existing Instances Boot0Isa.mem32 Boot0Isa.mem32_ok Boot0Isa.regs32 Boot0Isa.regs32_ok Boot0Isa.RV32I_bitwidth.
#[local] Existing Instance riscv.Platform.MetricMinimal.IsMetricRiscvMachineWithLeakage.
#[local] Existing Instance riscv.Platform.MetricMinimal.MetricMinimalMetricPrimitivesParams.
Local Existing Instance Boot0Copy.mem32.
Local Existing Instance Boot0Copy.mem32_ok.
Local Arguments W : simpl never.
Local Arguments map.get : simpl never.

Theorem boot0_verified (m0 : mem32) (x0 : @XAddrs 32) (HC : CodeF m0 x0) (regs : regs32) log k
  (s0 : MRM) (sl sh : bits 32) (mH0 : mem32) (Rd Rexec0 : mem32 -> Prop) (Rb Ab Mb Sb : list byte) :
  Present m0 0 16384 -> Present m0 16384 32768 ->
  (forall a, Boot0.KC <= a < Boot0.KC + 640 -> exists b, map.get m0 (W a) = Some b) ->
  (forall a, Boot0.CRED <= a < Boot0.CRED + 96 -> exists b, map.get m0 (W a) = Some b) ->
  BlobTable m0 ->
  (forall a, Boot0.TAB <= a < Boot0.TAB + 132 -> exists b, map.get m0 (W a) = Some b) ->
  getMachine s0 = SM regs (Boot0.addr_of 0) m0 x0 log k ->
  MOK P_FUNCS sl sh mH0 Rd (REXEC Rexec0) s0 ->
  sh = W 32768 ->
  (forall a, footpr (program RV32IM P_FUNCS Ed25519J5Size.instrs_of * REXEC Rexec0)%sep a -> ~ (16384 <= Zmod.unsigned a < 32768)) ->
  VerifyPre mH0 (W Boot0.PBUF) (W 2888) (W Boot0.PS) (W Boot0.CST) (W Boot0.PW) Rb Ab Mb Sb ->
  (exists ks', List.length ks' = 80%nat /\ Sha512Sched.vals ks' = Sha512.K /\ bytesZ m0 Boot0.KC 640 = List.map Some (kbytes ks')) ->
  Ed25519J5Size.stack_words <= Zmod.unsigned (Zmod.sub sh sl) / SeparationLogic.bytes_per_word ->
  Zmod.unsigned (Zmod.sub sh sl) mod SeparationLogic.bytes_per_word = 0 ->
  exists regs' m' x' k' cnt mH' Rb' Ab' Mb' Sb',
    Boot0Safe.steps RM stepf cnt (SM regs (Boot0.addr_of 0) m0 x0 log k) = Some (SM regs' (Boot0.addr_of 60) m' x' log k') /\
    List.map Some (Rb' ++ Ab' ++ Mb') =
      bytesZ m0 Boot0.CRED 64 ++ (bytesZ m0 Boot0.TAB 132 ++ concat (List.map (fun p : Z * Z => bytesZ m0 (fst p) (snd p)) blobL)) /\
    List.map Some Sb' = bytesZ m0 (Boot0.CRED + 64) 32 /\
    let sc := mkMetricRiscvMachine (SM regs' (Boot0.addr_of 60) m' x' log k') (getMetrics s0) in
    MOK P_FUNCS sl sh mH' Rd (REXEC Rexec0) sc /\
    VerifyPre mH' (W Boot0.PBUF) (W 2888) (W Boot0.PS) (W Boot0.CST) (W Boot0.PW) Rb' Ab' Mb' Sb' /\
    forall m s, stepsM m sc = Some s -> pcZ (getMachine s) = addr_of 63 ->
      (forall k0 sk, (k0 < m)%nat -> stepsM k0 sc = Some sk -> pcZ (getMachine sk) <> addr_of 63) ->
      a0Z (getMachine s) = 1 /\ VerOK Rb' Ab' Mb' Sb'.
Proof.
  intros HP0 HP HK HR (HT0 & HW) HTb Hs0 Hmok Hsh Hfoot Hpre Hks Hst1 Hst2.
  pose proof PBUF_val as PV.
  pose proof (TabAt_of m0 blobL _ HW) as HTab.
  pose proof (blob_SegsOK m0 HP0) as HSeg.
  assert (Hn : Z.of_nat (length (blob_s0 :: blob_tl)) = 16) by (rewrite <- blobL_cons; exact blobL_len).
  assert (Hs : sumlen (blob_s0 :: blob_tl) = 2692) by (rewrite <- blobL_cons; exact blobL_sumlen).
  rewrite blobL_cons in HTab, HSeg.
  pose proof (s_call_ok m0 x0 HC regs log k blob_s0 blob_tl s0 sl sh mH0 Rd Rexec0 Rb Ab Mb Sb) as R. cbv zeta in R.
  rewrite Hn, Hs in R. rewrite <- blobL_cons in R.
  assert (E1 : 64 + (4 + 8 * 16) + 2692 = 2888) by reflexivity.
  rewrite E1 in R.
  destruct (R HP HK HR HT0 ltac:(intros a Ha; apply HTb; lia) HTab HSeg ltac:(lia) Hs0 Hmok Hsh Hfoot Hpre Hks)
    as (regs' & m' & x' & k' & cnt & mH' & Rb' & Ab' & Mb' & Sb' & Hst & Hok & HF & Hpc & Htr & Harg & Hpre' & Hb1 & Hb2 & Hi1 & Hi2).
  exists regs', m', x', k', cnt, mH', Rb', Ab', Mb', Sb'.
  refine (conj Hst (conj _ (conj _ _))).
  - exact (eq_trans (eq_sym Hb1) Hi1).
  - exact (eq_trans (eq_sym Hb2) Hi2).
  - cbv zeta. refine (conj Hok (conj Hpre' _)).
    exact (verify_jump_safe_boot0 sl sh mH' Rd Rexec0 _ _ _ _ _ Rb' Ab' Mb' Sb' _ k' Hpre' Hst1 Hst2 Hok HF Hpc Htr Harg).
Qed.
Print Assumptions boot0_verified.
