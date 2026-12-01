(** Jalon 6a : plan mémoire de l'étage 0 (RAM de 64 Kio, décision D1 de [docs/jalon6-plan-memoire.md] §9).
    Adresses d'octets, zones semi-ouvertes [lo, hi), disjonctions et inclusions démontrées par calcul ; les tailles du code de
    [ed25519_verify] et de sa pile viennent de [Ed25519J5Size] (mesure du compilateur prouvé), jamais recopiées.

    Carte (voir §2 du document) :
      [0x0000, 0x005C)  boot.s (racine de confiance, D2) ;  [0x0060, 0x4000)  noyau, signé par segments (blob, D3) ;
      [0x4000, 0x8000)  travail de l'étage 0 : [pW | pS | tampon R‖A‖M | ... | pile] (sp = 0x8000) ;
      [0x8000, ...)     code de [ed25519_verify], puis constantes, identifiants (R ‖ A ‖ S), table des segments, [boot0].

    Ce fichier ne porte que la géométrie. Le contenu (octets du blob, de [Cst], de [K]) est celui de [tools/boot/mkimage.c] ;
    la sûreté du saut est dans [Boot0.v]. Aucun [Admitted]. *)
From Stdlib Require Import ZArith List Lia String.
From AizelinSBProofs Require Ed25519J5Size.
Import ListNotations.
Local Open Scope Z_scope.

(** * Zones *)
Record zone := mkZone { zlo : Z; zhi : Z }.
Definition zsize (z : zone) : Z := zhi z - zlo z.
Definition zdisj (a b : zone) : Prop := zhi a <= zlo b \/ zhi b <= zlo a.
Definition zin (a b : zone) : Prop := zlo b <= zlo a /\ zhi a <= zhi b.
Definition zaligned (a : zone) : Prop := zlo a mod 4 = 0 /\ zhi a mod 4 = 0.
Definition zvalid (a : zone) : Prop := zlo a <= zhi a.

Fixpoint PairDisj (l : list zone) : Prop :=
  match l with [] => True | x :: r => Forall (zdisj x) r /\ PairDisj r end.

(** Contrôles booléens (calculés par [vm_compute]) et leurs lemmes de correction : les disjonctions et inclusions du plan sont
    vérifiées par calcul sur les valeurs mesurées, sans réécriture à la main. *)
Definition disjb (a b : zone) : bool := (zhi a <=? zlo b) || (zhi b <=? zlo a).
Fixpoint pairdisjb (l : list zone) : bool :=
  match l with [] => true | x :: r => forallb (disjb x) r && pairdisjb r end.
Definition inb (a b : zone) : bool := (zlo b <=? zlo a) && (zhi a <=? zhi b).
Definition alignedb (a : zone) : bool := (zlo a mod 4 =? 0) && (zhi a mod 4 =? 0).

Lemma disjb_spec a b : disjb a b = true -> zdisj a b.
Proof. unfold disjb, zdisj. rewrite Bool.orb_true_iff, !Z.leb_le. tauto. Qed.
Lemma inb_spec a b : inb a b = true -> zin a b.
Proof. unfold inb, zin. rewrite Bool.andb_true_iff, !Z.leb_le. tauto. Qed.
Lemma alignedb_spec a : alignedb a = true -> zaligned a.
Proof. unfold alignedb, zaligned. rewrite Bool.andb_true_iff, !Z.eqb_eq. tauto. Qed.
Lemma pairdisjb_spec l : pairdisjb l = true -> PairDisj l.
Proof.
  induction l as [|x r IH]; simpl; [auto|]. rewrite Bool.andb_true_iff. intros [H1 H2]. split; [|auto].
  apply Forall_forall. intros y Hy. rewrite forallb_forall in H1. apply disjb_spec, H1, Hy.
Qed.
Lemma forallb_Forall {A} (P : A -> Prop) (f : A -> bool) (H : forall x, f x = true -> P x) l : forallb f l = true -> Forall P l.
Proof. intros H0. apply Forall_forall. intros x Hx. apply H. rewrite forallb_forall in H0. auto. Qed.

(** * Mesures issues du jalon 5 *)
Definition verify_size : Z := Ed25519J5Size.total_bytes.
Definition verify_stack_bytes : Z := 4 * Ed25519J5Size.stack_words.
Definition verify_entry_off : Z :=
  match List.find (fun p => String.eqb (fst p) "ed25519_verify"%string) Ed25519J5Size.finfo with Some (_, o) => o | None => -1 end.

Theorem verify_size_val : verify_size = 29292.
Proof. vm_compute. reflexivity. Qed.
Theorem verify_stack_val : verify_stack_bytes = 1528.
Proof. vm_compute. reflexivity. Qed.
Theorem verify_entry_val : verify_entry_off = 27360.
Proof. vm_compute. reflexivity. Qed.
Theorem verify_entry_in_code : 0 <= verify_entry_off < verify_size /\ verify_entry_off mod 4 = 0.
Proof. rewrite verify_entry_val, verify_size_val. split; [lia | vm_compute; reflexivity]. Qed.

(** Tailles fixées par la spécification de [ed25519_verify] ([Ed25519Verify.v]) *)
Definition pW_size : Z := 3328.        (* zone de travail *)
Definition cst_size : Z := 280.        (* 7 éléments de corps de 40 octets : d, sqrt(-1), BX, BY, BZ, BT, BK *)
Definition k_size : Z := 640.          (* 80 constantes de 64 bits de SHA-512, recopiées à pW + 1968 *)
Definition k_off : Z := 1968.
Definition cred_size : Z := 96.        (* R (32) ‖ A (32) ‖ S (32) *)
Definition ram_size : Z := 65536.

(** * Le blob signé : segments du noyau *)
(** Segments [lo, hi) de l'image du noyau couverts par la signature : l'empreinte de [Fk] (noyau, stubs, routines PMP, données,
    trois binaires, arguments et message, [KChain4.Fk]) et les mots non nuls des programmes ([0x20B8..], [0x307C..]) ; la pile du
    noyau [0x1000, 0x1800) et les trous ne sont pas signés (octets quelconques pour les preuves du noyau, D3). *)
Definition blob_segs : list zone :=
  [ mkZone 0x0060 0x00D8; mkZone 0x0100 0x0244; mkZone 0x0250 0x0274; mkZone 0x0280 0x071C;
    mkZone 0x07C0 0x07FC; mkZone 0x0800 0x0808; mkZone 0x0840 0x09F0; mkZone 0x0A00 0x0A28;
    mkZone 0x0A40 0x0A4C; mkZone 0x0A50 0x0A58; mkZone 0x0A60 0x0A68; mkZone 0x1800 0x1820;
    mkZone 0x1C00 0x1C28; mkZone 0x2000 0x209C; mkZone 0x20A0 0x20E4; mkZone 0x3000 0x30A8 ].

Redirect "boot-segs" Eval vm_compute in (List.map (fun z => (zlo z, zhi z)) blob_segs).

Definition nsegs : Z := Z.of_nat (List.length blob_segs).
Definition blob_len : Z := List.fold_left (fun a z => a + zsize z) blob_segs 0.
(** Message M = table (n, puis (lo, longueur) par segment, mots de 32 bits petit-boutistes) ‖ octets des segments dans l'ordre. *)
Definition table_size : Z := 4 + 8 * nsegs.
Definition msg_len : Z := table_size + blob_len.
Definition buf_len : Z := 64 + msg_len.   (* R ‖ A ‖ M, argument [len] de ed25519_verify *)

Theorem blob_numbers : nsegs = 16 /\ blob_len = 2692 /\ table_size = 132 /\ msg_len = 2824 /\ buf_len = 2888.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Segments triés, disjoints, alignés sur 4 octets, non vides (calcul booléen). *)
Fixpoint sortedb (l : list zone) : bool :=
  match l with
  | [] => true
  | x :: r => andb (zlo x <? zhi x) (andb (zlo x mod 4 =? 0) (andb (zhi x mod 4 =? 0)
                (andb (match r with [] => true | y :: _ => zhi x <=? zlo y end) (sortedb r))))
  end.

Theorem blob_sorted_aligned : sortedb blob_segs = true.
Proof. vm_compute. reflexivity. Qed.

Theorem blob_in_kernel_half : Forall (fun z => zin z (mkZone 0x60 0x4000)) blob_segs.
Proof. repeat constructor; cbn; lia. Qed.

(** * Travail de l'étage 0 : [0x4000, 0x8000) *)
Definition work : zone := mkZone 0x4000 0x8000.
Definition sp0 : Z := 0x8000.   (* sommet de pile : la pile occupe [sp0 - 4*382, sp0) *)
Definition pW : Z := 0x4000.
Definition z_pW : zone := mkZone pW (pW + pW_size).
Definition pS : Z := pW + pW_size.
Definition z_pS : zone := mkZone pS (pS + 32).
Definition pbuf : Z := pS + 32.
Definition z_pbuf : zone := mkZone pbuf (pbuf + buf_len).
Definition z_stack : zone := mkZone (sp0 - verify_stack_bytes) sp0.
Definition z_kwork : zone := mkZone (pW + k_off) (pW + k_off + k_size).   (* K recopié dans pW *)

Theorem work_plan_values : pW = 0x4000 /\ pS = 0x4D00 /\ pbuf = 0x4D20 /\ zhi z_pbuf = 0x5868 /\ zlo z_stack = 0x7A08.
Proof. unfold pW, pS, pbuf, z_pbuf, z_stack, sp0, pW_size, zhi, zlo.
       pose proof verify_stack_val as Hs. pose proof blob_numbers as (_ & _ & _ & _ & Hb).
       rewrite Hb, Hs. repeat split; reflexivity. Qed.

Definition work_zones : list zone := [z_pW; z_pS; z_pbuf; z_stack; z_kwork].

Theorem work_disjoint : PairDisj [z_pW; z_pS; z_pbuf; z_stack].
Proof. apply pairdisjb_spec. vm_compute. reflexivity. Qed.

Theorem work_in_user_ram : Forall (fun z => zin z work) work_zones /\ Forall zaligned work_zones.
Proof.
  split.
  - apply (forallb_Forall _ (fun z => inb z work)); [exact (fun x => inb_spec x work) | vm_compute; reflexivity].
  - apply (forallb_Forall _ alignedb); [exact alignedb_spec | vm_compute; reflexivity].
Qed.

(** [K] recopié dans [pW + 1968] reste dans la zone de travail [pW] *)
Theorem k_in_pW : zin z_kwork z_pW.
Proof. apply inb_spec. vm_compute. reflexivity. Qed.

(** * Moitié haute : code de [verify] puis données de l'étage 0 *)
Definition verify_base : Z := 0x8000.
Definition z_verify : zone := mkZone verify_base (verify_base + verify_size).
Definition cst_base : Z := zhi z_verify.
Definition z_cst : zone := mkZone cst_base (cst_base + cst_size).
Definition kc_base : Z := zhi z_cst.
Definition z_kc : zone := mkZone kc_base (kc_base + k_size).
Definition cred_base : Z := zhi z_kc.
Definition z_cred : zone := mkZone cred_base (cred_base + cred_size).
Definition tab_base : Z := zhi z_cred.
Definition z_tab : zone := mkZone tab_base (tab_base + table_size).
Definition boot0_base : Z := zhi z_tab.
Definition z_boot0 : zone := mkZone boot0_base ram_size.   (* tout le reste : [boot0] doit y tenir ([Boot0.v]) *)
Definition verify_entry : Z := verify_base + verify_entry_off.
Definition high_zones : list zone := [z_verify; z_cst; z_kc; z_cred; z_tab; z_boot0].

Theorem high_half_values :
  cst_base = 0xF26C /\ kc_base = 0xF384 /\ cred_base = 0xF604 /\ tab_base = 0xF664 /\ boot0_base = 0xF6E8 /\ verify_entry = 0xEAE0.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem high_half_disjoint : PairDisj high_zones.
Proof. apply pairdisjb_spec. vm_compute. reflexivity. Qed.

Theorem high_half_aligned_in_ram : Forall zaligned high_zones /\ 0x8000 <= zlo z_verify /\ zhi z_boot0 = 65536.
Proof.
  split; [apply (forallb_Forall _ alignedb); [exact alignedb_spec | vm_compute; reflexivity] | split].
  - unfold z_verify, verify_base. cbn [zlo]. lia.
  - vm_compute. reflexivity.
Qed.

Theorem boot0_room : zsize z_boot0 = 0x918 /\ zsize z_boot0 >= 256.
Proof.
  assert (H : zsize z_boot0 = 0x918) by (vm_compute; reflexivity).
  rewrite H. split; [reflexivity | lia].
Qed.

(** Marge de la moitié haute : octets libres après [boot0] si celui-ci occupe au plus 256 octets *)
Definition high_spare (boot0_bytes : Z) : Z := zsize z_boot0 - boot0_bytes.

(** * Écritures de l'étage 0 *)
(** Toute écriture de l'étage 0 (copies de [K], de R‖A‖M, de S, pile de [verify], zone de travail de [verify]) tombe dans
    [work] = [0x4000, 0x8000) : disjoint de l'empreinte du noyau (blob, sous [0x4000]) et du code de [verify]. *)
Theorem stage0_writes_disjoint_from_blob :
  Forall (fun w => Forall (zdisj w) blob_segs) work_zones.
Proof.
  apply (forallb_Forall _ (fun w => forallb (disjb w) blob_segs)); [|vm_compute; reflexivity].
  intros w Hw. apply (forallb_Forall _ (disjb w)); [exact (disjb_spec w) | exact Hw].
Qed.

Theorem work_disjoint_from_high_half : Forall (fun w => zdisj w (mkZone 0x8000 65536)) work_zones.
Proof.
  apply (forallb_Forall _ (fun w => disjb w (mkZone 0x8000 65536))); [|vm_compute; reflexivity].
  intros w Hw. exact (disjb_spec w _ Hw).
Qed.
