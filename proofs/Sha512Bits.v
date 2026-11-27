(** Pont entre les mots de 64 bits de [spec/Sha512.v] (des [Z] dans [0, 2^64)) et les paires de mots de
    32 bits (haut, bas) de bedrock2 : [pr h l = h * 2^32 + l].  Chaque opération de FIPS 180-4 sur 64 bits
    se lit sur les deux moitiés ; les lemmes ci-dessous sont ceux dont se servent les preuves des fonctions. *)
From Stdlib Require Import ZArith Lia Zmod.Bits.
From AizelinSB Require Import Sha512.
Open Scope Z_scope.

Notation word := (bits 32).

Definition pr (h l : word) : Z := Zmod.unsigned h * 2^32 + Zmod.unsigned l.

Lemma uns_range (x : word) : 0 <= Zmod.unsigned x < 2^32.
Proof. exact (bits.unsigned_range x ltac:(lia)). Qed.

Lemma pr_range h l : 0 <= pr h l < 2^64.
Proof. unfold pr; pose proof (uns_range h); pose proof (uns_range l); nia. Qed.

Lemma tb_big (x : Z) (n : Z) (j : Z) : 0 <= x < 2^n -> n <= j -> Z.testbit x j = false.
Proof.
  intros Hx Hj. destruct (Z.eq_dec x 0) as [->|Hz]; [apply Z.bits_0|].
  apply Z.bits_above_log2; [lia|].
  assert (Z.log2 x < n); [|lia].
  apply Z.log2_lt_pow2; [lia|]. lia.
Qed.

Lemma tb_pr (h l : word) (i : Z) : 0 <= i ->
  Z.testbit (pr h l) i = if i <? 32 then Z.testbit (Zmod.unsigned l) i else Z.testbit (Zmod.unsigned h) (i - 32).
Proof.
  intros Hi. pose proof (uns_range h). pose proof (uns_range l). unfold pr.
  destruct (Z.ltb_spec i 32) as [Hlt|Hge].
  - rewrite <-(Z.mod_pow2_bits_low _ 32 i) by lia.
    f_equal. rewrite Z.add_comm, Z.mod_add by lia. apply Z.mod_small. lia.
  - replace i with ((i - 32) + 32) at 1 by lia.
    rewrite <-Z.shiftr_spec by lia. rewrite Z.shiftr_div_pow2 by lia.
    f_equal. rewrite Z.div_add_l by lia. rewrite (Z.div_small (Zmod.unsigned l)) by lia. lia.
Qed.

Lemma tb_word_big (x : word) (j : Z) : 32 <= j -> Z.testbit (Zmod.unsigned x) j = false.
Proof. intros. apply (tb_big _ 32); [apply uns_range|lia]. Qed.

(** Deux paires égales en tant que valeurs de 64 bits sont égales bit à bit. *)
Lemma pr_ext (a b c d : word) :
  (forall i, 0 <= i < 64 -> Z.testbit (pr a b) i = Z.testbit (pr c d) i) -> pr a b = pr c d.
Proof.
  intros H. apply Z.bits_inj'. intros i Hi.
  destruct (Z.ltb_spec i 64) as [Hlt|Hge]; [apply H; lia|].
  rewrite !(tb_big _ 64 i) by (try apply pr_range; lia). reflexivity.
Qed.

(** Opérations bit à bit, moitié par moitié. *)
Lemma pr_xor (a b c d : word) : Z.lxor (pr a c) (pr b d) = pr (Zmod.xor a b) (Zmod.xor c d).
Proof.
  apply Z.bits_inj'. intros i Hi.
  rewrite Z.lxor_spec, !tb_pr by lia.
  destruct (Z.ltb_spec i 32); rewrite ?bits.unsigned_xor, ?Z.lxor_spec; reflexivity.
Qed.

Lemma pr_and (a b c d : word) : Z.land (pr a c) (pr b d) = pr (Zmod.and a b) (Zmod.and c d).
Proof.
  apply Z.bits_inj'. intros i Hi.
  rewrite Z.land_spec, !tb_pr by lia.
  destruct (Z.ltb_spec i 32); rewrite ?bits.unsigned_and, ?Z.land_spec; reflexivity.
Qed.

Lemma pr_or (a b c d : word) : Z.lor (pr a c) (pr b d) = pr (Zmod.or a b) (Zmod.or c d).
Proof.
  apply Z.bits_inj'. intros i Hi.
  rewrite Z.lor_spec, !tb_pr by lia.
  destruct (Z.ltb_spec i 32); rewrite ?bits.unsigned_or, ?Z.lor_spec; reflexivity.
Qed.

Require Import Stdlib.btauto.Btauto.

Lemma tb_pr_all (h l : word) (i : Z) :
  Z.testbit (pr h l) i = if i <? 0 then false else if i <? 32 then Z.testbit (Zmod.unsigned l) i else Z.testbit (Zmod.unsigned h) (i - 32).
Proof.
  destruct (Z.ltb_spec i 0).
  - apply Z.testbit_neg_r; lia.
  - rewrite tb_pr by lia. destruct (Z.ltb_spec i 32); reflexivity.
Qed.

Lemma tb_pr_hi (h l : word) (i : Z) : 64 <= i -> Z.testbit (pr h l) i = false.
Proof. intros. apply (tb_big _ 64); [apply pr_range|lia]. Qed.


Lemma tb_sru (x : word) (n : Z) (i : Z) : 0 <= n ->
  Z.testbit (Zmod.unsigned (Zmod.sru x n)) i = if i <? 0 then false else if i <? 32 then Z.testbit (Zmod.unsigned x) (i + n) else false.
Proof.
  intros Hn. rewrite Zmod.unsigned_sru by lia.
  destruct (Z.ltb_spec i 0).
  - apply Z.testbit_neg_r; lia.
  - destruct (Z.ltb_spec i 32).
    + rewrite Z.shiftr_spec by lia. reflexivity.
    + rewrite Z.shiftr_spec by lia. apply tb_word_big. lia.
Qed.

Lemma tb_slu (x : word) (n : Z) (i : Z) : 0 <= n ->
  Z.testbit (Zmod.unsigned (Zmod.slu x n)) i = if i <? 0 then false else if i <? 32 then Z.testbit (Zmod.unsigned x) (i - n) else false.
Proof.
  intros Hn. rewrite Zmod.unsigned_slu.
  destruct (Z.ltb_spec i 0).
  - apply Z.testbit_neg_r; lia.
  - destruct (Z.ltb_spec i 32).
    + rewrite Z.mod_pow2_bits_low by lia. rewrite Z.shiftl_spec by lia. reflexivity.
    + rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma tb_or (x y : word) (i : Z) :
  Z.testbit (Zmod.unsigned (Zmod.or x y)) i = orb (Z.testbit (Zmod.unsigned x) i) (Z.testbit (Zmod.unsigned y) i).
Proof. rewrite bits.unsigned_or. apply Z.lor_spec. Qed.

(** Tactiques de fermeture des égalités de bits. *)
Ltac idx_norm :=
  repeat match goal with
  | |- context [Z.testbit ?x ?e] =>
      let e' := eval ring_simplify in e in
      tryif constr_eq e e' then fail else
      (replace e with e' by ring)
  end.

Ltac tb_cases :=
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  try (exfalso; lia);
  repeat match goal with
  | |- context [Z.testbit ?x ?e] =>
      first [ (let H := fresh in assert (H : e < 0) by lia; rewrite (Z.testbit_neg_r x e H); clear H)
            | (let H := fresh in assert (H : 32 <= e) by lia; rewrite (tb_word_big _ e H); clear H) ]
  end.

(** Rotation à droite d'un mot de 64 bits, par un [n] de ]0, 32[. *)
Lemma rotr_lt (h l : word) (n : Z) : 0 < n < 32 ->
  rotr n (pr h l) =
  pr (Zmod.or (Zmod.sru h n) (Zmod.slu l (32 - n))) (Zmod.or (Zmod.sru l n) (Zmod.slu h (32 - n))).
Proof.
  intros Hn. unfold rotr, w64, M64.
  apply Z.bits_inj'. intros i Hi.
  rewrite Z.lor_spec, Z.shiftr_spec by lia.
  destruct (Z.ltb_spec i 64) as [Hi64|Hi64].
  - rewrite Z.mod_pow2_bits_low by lia. rewrite Z.shiftl_spec by lia.
    rewrite (tb_pr_all (Zmod.or _ _) (Zmod.or _ _) i).
    rewrite (tb_pr_all h l (i + n)). rewrite (tb_pr_all h l (i - (64 - n))).
    rewrite !tb_or, !tb_sru, !tb_slu by lia.
    tb_cases. all: rewrite ?Bool.orb_false_l, ?Bool.orb_false_r; try reflexivity; f_equal; lia.
  - rewrite Z.mod_pow2_bits_high by lia.
    rewrite (tb_pr_hi _ _ i) by lia. rewrite (tb_pr_hi h l (i + n)) by lia. reflexivity.
Qed.

(** Rotation à droite par [32 + m], [m] dans ]0, 32[ : les moitiés échangent leurs rôles. *)
Lemma rotr_ge (h l : word) (m : Z) : 0 < m < 32 ->
  rotr (32 + m) (pr h l) =
  pr (Zmod.or (Zmod.sru l m) (Zmod.slu h (32 - m))) (Zmod.or (Zmod.sru h m) (Zmod.slu l (32 - m))).
Proof.
  intros Hn. unfold rotr, w64, M64.
  apply Z.bits_inj'. intros i Hi.
  rewrite Z.lor_spec, Z.shiftr_spec by lia.
  destruct (Z.ltb_spec i 64) as [Hi64|Hi64].
  - rewrite Z.mod_pow2_bits_low by lia. rewrite Z.shiftl_spec by lia.
    rewrite (tb_pr_all (Zmod.or _ _) (Zmod.or _ _) i).
    rewrite (tb_pr_all h l (i + (32 + m))). rewrite (tb_pr_all h l (i - (64 - (32 + m)))).
    rewrite !tb_or, !tb_sru, !tb_slu by lia.
    tb_cases. all: rewrite ?Bool.orb_false_l, ?Bool.orb_false_r; try reflexivity; f_equal; lia.
  - rewrite Z.mod_pow2_bits_high by lia.
    rewrite (tb_pr_hi _ _ i) by lia. rewrite (tb_pr_hi h l (i + (32 + m))) by lia. reflexivity.
Qed.

Lemma shr_lt (h l : word) (n : Z) : 0 < n < 32 ->
  shr n (pr h l) = pr (Zmod.sru h n) (Zmod.or (Zmod.sru l n) (Zmod.slu h (32 - n))).
Proof.
  intros Hn. unfold shr.
  apply Z.bits_inj'. intros i Hi.
  rewrite Z.shiftr_spec by lia.
  rewrite (tb_pr_all (Zmod.sru _ _) (Zmod.or _ _) i).
  rewrite (tb_pr_all h l (i + n)).
  rewrite !tb_or, !tb_sru, !tb_slu by lia.
  tb_cases. all: rewrite ?Bool.orb_false_l, ?Bool.orb_false_r; try reflexivity; f_equal; lia.
Qed.

Ltac unf_bits := repeat (first [rewrite bits.unsigned_xor | rewrite bits.unsigned_and | rewrite Z.lxor_spec | rewrite Z.land_spec]).

(** Ch et Maj, moitié par moitié (formes à 3 opérations : [z ^ (x & (y ^ z))], [(x & y) ^ (z & (x ^ y))]). *)
Lemma Ch_pr (a b c d e f : word) :
  Ch (pr a b) (pr c d) (pr e f) = pr (Zmod.xor e (Zmod.and a (Zmod.xor c e))) (Zmod.xor f (Zmod.and b (Zmod.xor d f))).
Proof.
  unfold Ch, M64. apply Z.bits_inj'. intros i Hi.
  rewrite Z.lxor_spec, !Z.land_spec.
  destruct (Z.ltb_spec i 64) as [Hi64|Hi64].
  - rewrite Z.mod_pow2_bits_low by lia. rewrite Z.lnot_spec by lia.
    rewrite (tb_pr_all (Zmod.xor _ _) (Zmod.xor _ _) i).
    rewrite !(tb_pr_all _ _ i).
    unf_bits.
    destruct (Z.ltb_spec i 32); destruct (Z.ltb_spec i 0); try lia; btauto.
  - rewrite Z.mod_pow2_bits_high by lia.
    rewrite !(tb_pr_hi _ _ i) by lia. reflexivity.
Qed.

Lemma Maj_pr (a b c d e f : word) :
  Maj (pr a b) (pr c d) (pr e f) = pr (Zmod.xor (Zmod.and a c) (Zmod.and e (Zmod.xor a c))) (Zmod.xor (Zmod.and b d) (Zmod.and f (Zmod.xor b d))).
Proof.
  unfold Maj. apply Z.bits_inj'. intros i Hi.
  rewrite !Z.lxor_spec, !Z.land_spec.
  rewrite (tb_pr_all (Zmod.xor _ _) (Zmod.xor _ _) i).
  rewrite !(tb_pr_all _ _ i).
  unf_bits.
  destruct (Z.ltb_spec i 32); destruct (Z.ltb_spec i 0); try lia; btauto.
Qed.

Lemma mod64_pair (k r : Z) : 0 <= r < 2^32 -> (k * 2^32 + r) mod 2^64 = (k mod 2^32) * 2^32 + r.
Proof.
  intros Hr.
  pose proof (Z.mod_pos_bound k (2^32) ltac:(lia)) as Hk.
  pose proof (Z.div_mod k (2^32) ltac:(lia)) as Hd.
  assert (E: k * 2^32 + r = ((k mod 2^32) * 2^32 + r) + (k / 2^32) * 2^64).
  { replace (2^64) with (2^32 * 2^32) by reflexivity. nia. }
  rewrite E, Z.mod_add by lia. apply Z.mod_small. nia.
Qed.

(** Addition modulo 2^64 sur deux paires, avec retenue. *)
Lemma add_pr (ah al bh bl : word) :
  let rl := (al + bl)%Zmod in
  let c := if Zmod.unsigned rl <? Zmod.unsigned al then 1%Zmod else 0%Zmod in
  let rh := (ah + bh + c)%Zmod in
  pr rh rl = addw (pr ah al) (pr bh bl).
Proof.
  intros rl c rh. unfold pr, addw, M64. subst rh c rl.
  pose proof (uns_range ah); pose proof (uns_range al); pose proof (uns_range bh); pose proof (uns_range bl).
  rewrite !Zmod.unsigned_add.
  assert (Hc: forall (b : bool), Zmod.unsigned (if b then 1%Zmod else 0%Zmod : word) = if b then 1 else 0).
  { intros [|]; [rewrite bits.unsigned_1 by lia|rewrite Zmod.unsigned_0]; reflexivity. }
  rewrite Hc.
  set (X := Zmod.unsigned al + Zmod.unsigned bl).
  assert (HX: 0 <= X < 2^33) by (subst X; lia).
  assert (Hq: (if X mod 2^32 <? Zmod.unsigned al then 1 else 0) = X / 2^32).
  { destruct (Z.ltb_spec X (2^32)).
    - rewrite Z.mod_small by lia. rewrite (Z.div_small X) by lia.
      destruct (Z.ltb_spec X (Zmod.unsigned al)); [subst X; lia|reflexivity].
    - assert (X mod 2^32 = X - 2^32) by (replace X with ((X - 2^32) + 1 * 2^32) at 1 by lia; rewrite Z.mod_add by lia; apply Z.mod_small; lia).
      assert (X / 2^32 = 1) by (symmetry; apply Z.div_unique_pos with (r := X - 2^32); lia).
      rewrite H4, H5. destruct (Z.ltb_spec (X - 2^32) (Zmod.unsigned al)); [reflexivity|subst X; lia]. }
  rewrite Hq.
  assert (Hd: X = (X / 2^32) * 2^32 + X mod 2^32) by (rewrite Z.mul_comm; apply Z.div_mod; lia).
  assert (Hr: 0 <= X mod 2^32 < 2^32) by (apply Z.mod_pos_bound; lia).
  replace (Zmod.unsigned ah * 2 ^ 32 + Zmod.unsigned al + (Zmod.unsigned bh * 2 ^ 32 + Zmod.unsigned bl))
    with ((Zmod.unsigned ah + Zmod.unsigned bh + X / 2^32) * 2^32 + X mod 2^32) by (subst X; lia).
  rewrite mod64_pair by lia.
  rewrite Z.add_mod_idemp_l by lia. reflexivity.
Qed.

(** Empilement : [a * 2^n + b] avec [b < 2^n] est [a] décalé de [n] plus [b], et le « ou » vaut la somme. *)
Lemma tb_pack (a b n i : Z) : 0 <= n -> 0 <= b < 2^n -> 0 <= a -> 0 <= i ->
  Z.testbit (a * 2^n + b) i = if i <? n then Z.testbit b i else Z.testbit a (i - n).
Proof.
  intros Hn Hb Ha Hi.
  destruct (Z.ltb_spec i n) as [Hlt|Hge].
  - rewrite <-(Z.mod_pow2_bits_low _ n i) by lia.
    f_equal. rewrite Z.add_comm, Z.mod_add by (apply Z.pow_nonzero; lia). apply Z.mod_small. lia.
  - replace i with ((i - n) + n) at 1 by lia.
    rewrite <-Z.shiftr_spec by lia. rewrite Z.shiftr_div_pow2 by lia.
    f_equal. rewrite Z.div_add_l by (apply Z.pow_nonzero; lia).
    rewrite (Z.div_small b) by lia. lia.
Qed.

Lemma lor_pack (a b n : Z) : 0 <= n -> 0 <= b < 2^n -> 0 <= a -> Z.lor (a * 2^n) b = a * 2^n + b.
Proof.
  intros Hn Hb Ha. apply Z.bits_inj'. intros i Hi.
  rewrite Z.lor_spec, tb_pack by lia.
  rewrite <-Z.shiftl_mul_pow2 by lia. rewrite Z.shiftl_spec by lia.
  destruct (Z.ltb_spec i n).
  - rewrite (Z.testbit_neg_r a (i - n)) by lia. reflexivity.
  - rewrite (tb_big b n i) by lia. apply Bool.orb_false_r.
Qed.

(** Mot de 32 bits assemblé de 4 octets, grand-boutiste. *)
Lemma be32_word (x0 x1 x2 x3 : Z) :
  0 <= x0 < 256 -> 0 <= x1 < 256 -> 0 <= x2 < 256 -> 0 <= x3 < 256 ->
  Zmod.unsigned (Zmod.or (Zmod.or (Zmod.or (Zmod.slu (Zmod.of_Z (2^32) x0) 24) (Zmod.slu (Zmod.of_Z (2^32) x1) 16))
                          (Zmod.slu (Zmod.of_Z (2^32) x2) 8)) (Zmod.of_Z (2^32) x3))
  = x0 * 2^24 + x1 * 2^16 + x2 * 2^8 + x3.
Proof.
  intros H0 H1 H2 H3.
  assert (Hs: forall x n, 0 <= x < 256 -> 0 <= n -> n <= 24 -> Zmod.unsigned (Zmod.slu (Zmod.of_Z (2^32) x) n) = x * 2^n).
  { intros x n Hx Hn Hn'. rewrite Zmod.unsigned_slu, Zmod.unsigned_of_Z, (Z.mod_small x) by lia.
    rewrite Z.shiftl_mul_pow2 by lia. apply Z.mod_small. split; [apply Z.mul_nonneg_nonneg; [lia|apply Z.pow_nonneg; lia]|].
    assert (2^n <= 2^24) by (apply Z.pow_le_mono_r; lia). nia. }
  rewrite !bits.unsigned_or, !Hs by lia.
  rewrite (Zmod.unsigned_of_Z x3), (Z.mod_small x3) by lia.
  assert (A: Z.lor (x0 * 2^24) (x1 * 2^16) = x0 * 2^24 + x1 * 2^16) by (apply lor_pack; nia).
  rewrite A.
  assert (B: Z.lor (x0 * 2^24 + x1 * 2^16) (x2 * 2^8) = x0 * 2^24 + x1 * 2^16 + x2 * 2^8).
  { replace (x0 * 2^24 + x1 * 2^16) with ((x0 * 2^8 + x1) * 2^16) by ring.
    rewrite lor_pack by nia. ring. }
  rewrite B.
  replace (x0 * 2^24 + x1 * 2^16 + x2 * 2^8) with ((x0 * 2^16 + x1 * 2^8 + x2) * 2^8) by ring.
  rewrite lor_pack by nia. ring.
Qed.
