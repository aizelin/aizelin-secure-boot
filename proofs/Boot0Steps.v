(** Jalon 6a (iii), outillage : lemmes de pas génériques de [Run.run1 RV32IM] (modèle [riscv.Platform.Minimal]) pour les boucles de
    copie de [boot0] : [lw], [sw], [addi] avec registres et valeurs quelconques (le [bne] générique reste à faire : voir
    [docs/jalon6-plan-memoire.md] §10).
    Même méthode que [Boot0Isa.v] ([cbn] après destruction de la machine, réécritures prises dans le but). Aucun axiome. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Spec.Machine riscv.Spec.LeakageOfInstr.
Require compiler.FlatToRiscvCommon.
From AizelinSBProofs Require Import Boot0Isa.
Open Scope Z_scope.

Local Instance mem32 : map.map (bits 32) Init.Byte.byte := SortedListWord.map 32 byte.
Local Instance mem32_ok : map.ok mem32 := SortedListWord.ok 32 byte.
Local Instance regs32 : map.map Z (bits 32) := SortedListZ.map (bits 32).
Local Instance regs32_ok : map.ok regs32 := SortedListZ.ok _.
Local Instance RV32I_bitwidth: FlatToRiscvCommon.bitwidth_iset 32 RV32IM := eq_refl.
Import riscv.Platform.RiscvMachine.

Local Arguments Memory.load_Z : simpl never.
Local Arguments Memory.store_bytes : simpl never.

Ltac rw_ld :=
  match goal with |- context [Memory.load_Z ?m ?a 4] =>
    match goal with H : Memory.load_Z _ _ 4 = Some ?w |- _ =>
      let E := fresh "El" in assert (E : Memory.load_Z m a 4 = Some w) by exact H; rewrite E end end.

(** Registres d'indice 1..31 : [getRegister] / [setRegister] ne tombent pas dans les cas [x0] ni hors bornes. *)
Ltac regstep :=
  first
   [ rw_lk
   | match goal with
     | H : ?r <> 0 |- context [Z.eq_dec ?r 0] => destruct (Z.eq_dec r 0) as [|_]; [exfalso; apply H; assumption|]
     end
   | match goal with
     | H : 0 < ?r < 32 |- context [((0 <? ?r) && (?r <? 32))%bool] =>
         let E := fresh "Eb" in
         assert (E : ((0 <? r) && (r <? 32))%bool = true) by (apply Bool.andb_true_iff; split; apply Z.ltb_lt; lia); rewrite E
     end
   | progress cbn ].
Ltac regsimp := repeat regstep.

(** Valeur lue par [lw] : conversion signée puis retour dans [bits 32] (identité). *)
Lemma lw_val w : Zmod.of_Z 4294967296 (Zmod.signed (Zmod.of_Z 4294967296 w)) = Zmod.of_Z 4294967296 w.
Proof. apply Zmod.of_Z_signed. Qed.

(** [lw rd, 0(rs)] : lit le mot en [v]. *)
Lemma step_lw regs pc npc (mem : mem32) xa log tr rd rs (v : bits 32) w :
  FetchAt mem xa pc (I_ (Lw rd rs 0)) -> 0 < rs < 32 -> 0 < rd < 32 ->
  map.get regs rs = Some v -> Memory.load_Z mem (Zmod.add v (Zmod.of_Z 4294967296 0)) 4 = Some w ->
  exists tr', stepf (mkRiscvMachine regs pc npc mem xa log tr) =
     Some (mkRiscvMachine (map.put regs rd (Zmod.of_Z 4294967296 (Zmod.signed (Zmod.of_Z 4294967296 w)))) npc (Zmod.add npc 4) mem xa log tr').
Proof.
  intros (Hx & z & Hl & Hd) Hrs Hrd Hg Hw.
  assert (Hrs0 : rs <> 0) by lia. assert (Hrd0 : rd <> 0) by lia.
  run1_prep Hd.
  regsimp. eexists. first [rewrite Hw | setoid_rewrite Hw | (cbn in Hw; rewrite Hw)]. regsimp. reflexivity.
Qed.

Ltac rw_st :=
  match goal with |- context [Memory.store_bytes 4 ?m ?a ?x] =>
    match goal with H : Memory.store_bytes 4 _ _ _ = Some ?m' |- _ =>
      let E := fresh "Es" in assert (E : Memory.store_bytes 4 m a x = Some m') by exact H; rewrite E end end.

(** [sw rs2, 0(rs1)] : range [x] en [v] ; la mémoire d'arrivée [mem'] est donnée par l'hypothèse de succès du rangement. *)
Lemma step_sw regs pc npc (mem mem' : mem32) xa log tr rs1 rs2 (v x : bits 32) :
  FetchAt mem xa pc (I_ (Sw rs1 rs2 0)) -> 0 < rs1 < 32 -> 0 < rs2 < 32 ->
  map.get regs rs1 = Some v -> map.get regs rs2 = Some x ->
  Memory.store_bytes 4 mem (Zmod.add v (Zmod.of_Z 4294967296 0)) x = Some mem' ->
  exists tr', stepf (mkRiscvMachine regs pc npc mem xa log tr) =
     Some (mkRiscvMachine regs npc (Zmod.add npc 4) mem' (riscv.Spec.Primitives.invalidateWrittenXAddrs 4 (Zmod.add v (Zmod.of_Z 4294967296 0)) xa) log tr').
Proof.
  intros (Hx & z & Hl & Hd) H1 H2 Hg1 Hg2 Hst.
  assert (H10 : rs1 <> 0) by lia. assert (H20 : rs2 <> 0) by lia.
  run1_prep Hd.
  regsimp. eexists. match goal with |- context [Memory.store_bytes 4 _ _ ?y] => replace y with x by (symmetry; exact (Zmod.of_Z_unsigned x)) end. first [rewrite Hst | setoid_rewrite Hst | (cbn in Hst; rewrite Hst)]. regsimp. reflexivity.
Qed.


(** [addi rd, rs, imm] (registres 1..31). *)
Lemma step_addi_gen regs pc npc (mem : mem32) xa log tr rd rs imm (v : bits 32) :
  FetchAt mem xa pc (I_ (Addi rd rs imm)) -> 0 < rs < 32 -> 0 < rd < 32 -> map.get regs rs = Some v ->
  exists tr', stepf (mkRiscvMachine regs pc npc mem xa log tr) =
     Some (mkRiscvMachine (map.put regs rd (Zmod.add v (Zmod.of_Z 4294967296 imm))) npc (Zmod.add npc 4) mem xa log tr').
Proof.
  intros (Hx & z & Hl & Hd) Hrs Hrd Hg.
  assert (Hrs0 : rs <> 0) by lia. assert (Hrd0 : rd <> 0) by lia.
  run1_prep Hd. regsimp. eexists. reflexivity.
Qed.
Lemma step_bne_eq_gen regs pc npc (mem : mem32) xa log tr r1 r2 imm (v1 v2 : bits 32) :
  FetchAt mem xa pc (I_ (Bne r1 r2 imm)) -> 0 < r1 < 32 -> 0 < r2 < 32 ->
  map.get regs r1 = Some v1 -> map.get regs r2 = Some v2 -> Zmod.eqb v1 v2 = true ->
  exists tr', stepf (mkRiscvMachine regs pc npc mem xa log tr) = Some (mkRiscvMachine regs npc (Zmod.add npc 4) mem xa log tr').
Proof.
  intros (Hx & z & Hl & Hd) H1 H2 G1 G2 Heq.
  assert (H10 : r1 <> 0) by lia. assert (H20 : r2 <> 0) by lia.
  run1_prep Hd.
  regsimp.
  change (@Zmod.eqb 4294967296 v1 v2 = true) in Heq.
  rewrite Heq.
  eexists. reflexivity.
Qed.

Lemma step_bne_ne_gen regs pc npc (mem : mem32) xa log tr r1 r2 imm (v1 v2 : bits 32) :
  FetchAt mem xa pc (I_ (Bne r1 r2 imm)) -> 0 < r1 < 32 -> 0 < r2 < 32 ->
  map.get regs r1 = Some v1 -> map.get regs r2 = Some v2 -> Zmod.eqb v1 v2 = false ->
  Zmod.eqb (Zmod.umod (Zmod.add pc (Zmod.of_Z 4294967296 imm)) 4) (Zmod.of_Z 4294967296 0) = true ->
  exists tr', stepf (mkRiscvMachine regs pc npc mem xa log tr) =
     Some (mkRiscvMachine regs (Zmod.add pc (Zmod.of_Z 4294967296 imm)) (Zmod.add (Zmod.add pc (Zmod.of_Z 4294967296 imm)) 4) mem xa log tr').
Proof.
  intros (Hx & z & Hl & Hd) H1 H2 G1 G2 Hne Hal.
  assert (H10 : r1 <> 0) by lia. assert (H20 : r2 <> 0) by lia.
  run1_prep Hd.
  regsimp.
  change (@Zmod.eqb 4294967296 v1 v2 = false) in Hne.
  rewrite Hne. cbn. rw_eqb Hal. cbn.
  eexists. reflexivity.
Qed.


(** [lui rd, imm] (la valeur [imm] est d�j� d�cal�e de 12 bits). *)
Lemma step_lui_gen regs pc npc (mem : mem32) xa log tr rd imm :
  FetchAt mem xa pc (I_ (Lui rd imm)) -> 0 < rd < 32 ->
  exists tr', stepf (mkRiscvMachine regs pc npc mem xa log tr) =
     Some (mkRiscvMachine (map.put regs rd (Zmod.of_Z 4294967296 imm)) npc (Zmod.add npc 4) mem xa log tr').
Proof.
  intros (Hx & z & Hl & Hd) Hrd.
  assert (Hrd0 : rd <> 0) by lia.
  run1_prep Hd. regsimp. eexists. reflexivity.
Qed.

Lemma step_slli_gen regs pc npc (mem : mem32) xa log tr rd rs sh (v : bits 32) :
  FetchAt mem xa pc (I_ (Slli rd rs sh)) -> 0 < rs < 32 -> 0 < rd < 32 -> map.get regs rs = Some v ->
  exists tr', stepf (mkRiscvMachine regs pc npc mem xa log tr) =
     Some (mkRiscvMachine (map.put regs rd (Zmod.slu v sh)) npc (Zmod.add npc 4) mem xa log tr').
Proof.
  intros (Hx & z & Hl & Hd) Hrs Hrd Hg.
  assert (Hrs0 : rs <> 0) by lia. assert (Hrd0 : rd <> 0) by lia.
  run1_prep Hd. regsimp. eexists. reflexivity.
Qed.

Lemma step_add_gen regs pc npc (mem : mem32) xa log tr rd rs1 rs2 (v1 v2 : bits 32) :
  FetchAt mem xa pc (I_ (Add rd rs1 rs2)) -> 0 < rs1 < 32 -> 0 < rs2 < 32 -> 0 < rd < 32 ->
  map.get regs rs1 = Some v1 -> map.get regs rs2 = Some v2 ->
  exists tr', stepf (mkRiscvMachine regs pc npc mem xa log tr) =
     Some (mkRiscvMachine (map.put regs rd (Zmod.add v1 v2)) npc (Zmod.add npc 4) mem xa log tr').
Proof.
  intros (Hx & z & Hl & Hd) H1 H2 Hrd G1 G2.
  assert (H10 : rs1 <> 0) by lia. assert (H20 : rs2 <> 0) by lia. assert (Hrd0 : rd <> 0) by lia.
  run1_prep Hd. regsimp. eexists. reflexivity.
Qed.

Lemma step_sub_gen regs pc npc (mem : mem32) xa log tr rd rs1 rs2 (v1 v2 : bits 32) :
  FetchAt mem xa pc (I_ (Sub rd rs1 rs2)) -> 0 < rs1 < 32 -> 0 < rs2 < 32 -> 0 < rd < 32 ->
  map.get regs rs1 = Some v1 -> map.get regs rs2 = Some v2 ->
  exists tr', stepf (mkRiscvMachine regs pc npc mem xa log tr) =
     Some (mkRiscvMachine (map.put regs rd (Zmod.sub v1 v2)) npc (Zmod.add npc 4) mem xa log tr').
Proof.
  intros (Hx & z & Hl & Hd) H1 H2 Hrd G1 G2.
  assert (H10 : rs1 <> 0) by lia. assert (H20 : rs2 <> 0) by lia. assert (Hrd0 : rd <> 0) by lia.
  run1_prep Hd. regsimp. eexists. reflexivity.
Qed.

Print Assumptions step_lw.
Print Assumptions step_sw.
Print Assumptions step_addi_gen.
Print Assumptions step_bne_eq_gen.
Print Assumptions step_bne_ne_gen.
Print Assumptions step_lui_gen.
Print Assumptions step_slli_gen.
Print Assumptions step_add_gen.
Print Assumptions step_sub_gen.
