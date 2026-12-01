(** Jalon 6a : [boot0], l'étage 0 du démarrage sécurisé, comme liste d'instructions riscv-coq (RV32IM), adresses de [BootPlan.v].
    [boot0] fixe [sp], recopie [K] dans [pW + 1968], assemble R ‖ A ‖ M (M = table des segments ‖ octets des segments) dans le
    tampon, appelle [ed25519_verify(pbuf, len, pS, pC, pW)], puis [mret] si le résultat vaut 1 et sinon boucle indéfiniment.
    Ce fichier démontre par calcul : le programme se réencode et se décode sans perte, il tient dans sa zone, les cibles de ses
    sauts sont dans la zone ou l'entrée de [verify], il n'a aucun [jalr], et la seule instruction qui mène à [mret] est le
    [bne] de garde qui suit le retour de [verify] ([Boot0Safe.v] en tire la sûreté du saut). Aucun [Admitted]. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require compiler.FlatToRiscvCommon.
From AizelinSBProofs Require Import BootPlan.

Open Scope Z_scope.

Local Instance RV32I_bitwidth : FlatToRiscvCommon.bitwidth_iset 32 RV32IM := eq_refl.

(** Registres *)
Definition x0 := 0. Definition ra := 1. Definition sp := 2.
Definition t0 := 5. Definition t1 := 6. Definition t2 := 7.
Definition a0 := 10. Definition a1 := 11. Definition a2 := 12. Definition a3 := 13. Definition a4 := 14.
Definition t3 := 28. Definition t4 := 29. Definition t5 := 30. Definition t6 := 31.

Definition I_ (i : InstructionI) : Instruction := IInstruction i.
Definition C_ (i : InstructionCSR) : Instruction := CSRInstruction i.

(** Constantes d'adresse : [hi20] arrondi pour que [addi] (signé) complète. [Lui] porte la valeur déjà décalée de 12 bits. *)
Definition hi20 (a : Z) : Z := (a + 2048) / 4096.
Definition lo12 (a : Z) : Z := a - hi20 a * 4096.
Definition LUI (rd a : Z) : Instruction := Lui rd (hi20 a * 4096).
Definition ADDLO (rd a : Z) : Instruction := Addi rd rd (lo12 a).

Definition boot0_base : Z := BootPlan.boot0_base.
Definition KC := BootPlan.kc_base. Definition CRED := BootPlan.cred_base. Definition TAB := BootPlan.tab_base.
Definition CST := BootPlan.cst_base. Definition PBUF := BootPlan.pbuf. Definition PS := BootPlan.pS. Definition PW := BootPlan.pW.
Definition VERIFY := BootPlan.verify_entry.

(** Indices (une instruction = 4 octets) des points clés *)
Definition i_call : Z := 60.   (* jal ra, verify *)
Definition i_ret : Z := 61.    (* instruction qui suit l'appel : point de retour de verify *)
Definition i_guard : Z := 62.  (* bne a0, t0, spin *)
Definition i_mret : Z := 63.
Definition i_spin : Z := 64.
Definition addr_of (i : Z) : Z := boot0_base + 4 * i.

Definition boot0_prog : list Instruction :=
  [ I_ (Lui sp 0x8000)
  ; LUI t0 KC; ADDLO t0 KC; I_ (Lui t1 0x4000); I_ (Addi t1 t1 1968); I_ (Addi t2 t1 640)
  ; I_ (Lw t3 t0 0); I_ (Sw t1 t3 0); I_ (Addi t0 t0 4); I_ (Addi t1 t1 4); I_ (Bne t1 t2 (-16))
  ; LUI t0 CRED; ADDLO t0 CRED; LUI t1 PBUF; ADDLO t1 PBUF; I_ (Addi t2 t1 64)
  ; I_ (Lw t3 t0 0); I_ (Sw t1 t3 0); I_ (Addi t0 t0 4); I_ (Addi t1 t1 4); I_ (Bne t1 t2 (-16))
  ; LUI t5 PS; ADDLO t5 PS; I_ (Addi t6 t5 32)
  ; I_ (Lw t3 t0 0); I_ (Sw t5 t3 0); I_ (Addi t0 t0 4); I_ (Addi t5 t5 4); I_ (Bne t5 t6 (-16))
  ; LUI t0 TAB; ADDLO t0 TAB; I_ (Lw t4 t0 0); I_ (Slli t2 t4 3); I_ (Addi t2 t2 4); I_ (Add t2 t2 t0)
  ; I_ (Lw t3 t0 0); I_ (Sw t1 t3 0); I_ (Addi t0 t0 4); I_ (Addi t1 t1 4); I_ (Bne t0 t2 (-16))
  ; LUI t0 (TAB + 4); ADDLO t0 (TAB + 4)
  ; I_ (Lw t3 t0 0); I_ (Lw t5 t0 4); I_ (Add t5 t3 t5)
  ; I_ (Lw t6 t3 0); I_ (Sw t1 t6 0); I_ (Addi t3 t3 4); I_ (Addi t1 t1 4); I_ (Bne t3 t5 (-16))
  ; I_ (Addi t0 t0 8); I_ (Bne t0 t2 (-36))
  ; LUI a0 PBUF; ADDLO a0 PBUF; I_ (Sub a1 t1 a0); LUI a2 PS; ADDLO a2 PS; LUI a3 CST; ADDLO a3 CST; I_ (Lui a4 0x4000)
  ; I_ (Jal ra (VERIFY - addr_of i_call))
  ; I_ (Addi t0 x0 1); I_ (Bne a0 t0 8); C_ Mret; I_ (Jal x0 0) ].

Definition boot0_words : list Z := List.map (fun i => Encode.encode i) boot0_prog.

(** Sorties pour [scripts/boot0-check.sh] et [tools/boot/mkimage.c] *)
Redirect "boot0-words" Eval vm_compute in boot0_words.
Redirect "boot0-addrs" Eval vm_compute in (boot0_base, VERIFY, KC, CRED, TAB, CST, PBUF, PS, PW).

Theorem boot0_length : List.length boot0_prog = 65%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem boot0_indices :
  nth_error boot0_prog (Z.to_nat i_call) = Some (I_ (Jal ra (VERIFY - addr_of i_call))) /\
  nth_error boot0_prog (Z.to_nat i_guard) = Some (I_ (Bne a0 t0 8)) /\
  nth_error boot0_prog (Z.to_nat i_mret) = Some (C_ Mret) /\
  nth_error boot0_prog (Z.to_nat i_spin) = Some (I_ (Jal x0 0)) /\
  nth_error boot0_prog (Z.to_nat i_ret) = Some (I_ (Addi t0 x0 1)).
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Le programme se réencode sans perte : chaque mot décode en l'instruction source (valide dans RV32IM). *)
Theorem boot0_decode_encode :
  List.map (fun w => Decode.decode RV32IM w) boot0_words = boot0_prog.
Proof. vm_compute. reflexivity. Qed.

(** Il tient dans la zone [boot0] de [BootPlan] (2 328 octets disponibles). *)
Theorem boot0_fits : 4 * Z.of_nat (List.length boot0_prog) <= zsize z_boot0 /\ 4 * Z.of_nat (List.length boot0_prog) = 260.
Proof.
  rewrite boot0_length. pose proof boot0_room as (H & _). rewrite H. cbn. split; lia.
Qed.

(** * Flot de contrôle statique *)
(** Cibles possibles du pas suivant [pc] pour l'instruction [i] ; [None] = instruction que l'analyse ne sait pas suivre (jalr,
    mret : sortie du programme). *)
Definition succs (i : Instruction) (pc : Z) : option (list Z) :=
  match i with
  | IInstruction (Jal _ off) => Some [pc + off]
  | IInstruction (Bne _ _ off) => Some [pc + 4; pc + off]
  | IInstruction (Beq _ _ off) => Some [pc + 4; pc + off]
  | IInstruction (Jalr _ _ _) => None
  | CSRInstruction Mret => None
  | _ => Some [pc + 4]
  end.

Definition is_jalr (i : Instruction) : bool := match i with IInstruction (Jalr _ _ _) => true | _ => false end.

(** Aucun [jalr] : le seul flux de contrôle indirect est le retour de [verify], qui revient à [ra]. *)
Theorem boot0_no_jalr : List.forallb (fun i => negb (is_jalr i)) boot0_prog = true.
Proof. vm_compute. reflexivity. Qed.

Definition in_boot0 (a : Z) : bool := (boot0_base <=? a) && (a <? boot0_base + 4 * Z.of_nat (List.length boot0_prog)) && (a mod 4 =? 0).

(** Toute cible de saut ou de branche est dans [boot0], sauf l'appel [jal ra, verify]. *)
Definition targets_ok : bool :=
  let fix go (l : list Instruction) (k : Z) : bool :=
    match l with
    | [] => true
    | i :: r =>
      let pc := addr_of k in
      andb (match succs i pc with
       | Some ts => List.forallb (fun t => orb (in_boot0 t) (andb (Z.eqb k i_call) (Z.eqb t VERIFY))) ts
       | None => true
       end) (go r (k + 1))
    end in
  go boot0_prog 0.
Theorem boot0_targets : targets_ok = true.
Proof. vm_compute. reflexivity. Qed.

(** Prédécesseurs statiques de l'adresse du [mret] : seul le [bne] de garde (indice 62) peut y mener. *)
Definition preds_of (target : Z) : list Z :=
  let fix go (l : list Instruction) (k : Z) : list Z :=
    match l with
    | [] => []
    | i :: r =>
      (match succs i (addr_of k) with
       | Some ts => if List.existsb (Z.eqb target) ts then [k] else []
       | None => []
       end) ++ go r (k + 1)
    end in
  go boot0_prog 0.

Theorem mret_preds : preds_of (addr_of i_mret) = [i_guard].
Proof. vm_compute. reflexivity. Qed.

(** Le [bne] de garde ne mène qu'à [mret] (a0 = t0) ou à [spin] ; [spin] ne mène qu'à lui-même. *)
Theorem guard_succs : succs (I_ (Bne a0 t0 8)) (addr_of i_guard) = Some [addr_of i_mret; addr_of i_spin].
Proof. vm_compute. reflexivity. Qed.
Theorem spin_succs : succs (I_ (Jal x0 0)) (addr_of i_spin) = Some [addr_of i_spin].
Proof. vm_compute. reflexivity. Qed.

(** Prédécesseurs statiques du point de retour de [verify] ([i_ret]) : aucun dans [boot0] (le retour de verify est un saut depuis
    le code de verify, hors de ce fichier) ; l unique prédécesseur de [i_guard] est [i_ret]. *)
Theorem ret_preds : preds_of (addr_of i_ret) = [].
Proof. vm_compute. reflexivity. Qed.
Theorem guard_preds : preds_of (addr_of i_guard) = [i_ret].
Proof. vm_compute. reflexivity. Qed.
