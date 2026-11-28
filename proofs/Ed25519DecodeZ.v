(** Jalon 4 : faits entiers du décodage des points ([ge_decode_y], [ge_recover_x]) : octet de poids fort, forme canonique,
    racine carrée, signe. *)
From Stdlib Require Import ZArith Lia List.
Require Import coqutil.Byte.
From AizelinSB Require Import Ed25519.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma le_to_Z_app xs ys : le_to_Z (xs ++ ys) = le_to_Z xs + 2 ^ (8 * Z.of_nat (length xs)) * le_to_Z ys.
Proof.
  induction xs as [|x xs IH]; cbn [app le_to_Z length]; [lia|].
  rewrite IH, Nat2Z.inj_succ. replace (8 * Z.succ (Z.of_nat (length xs))) with (8 + 8 * Z.of_nat (length xs)) by lia.
  rewrite Z.pow_add_r by lia. lia.
Qed.

Lemma le_to_Z_bound (xs : list Z) : Forall (fun b => 0 <= b < 256) xs -> 0 <= le_to_Z xs < 2 ^ (8 * Z.of_nat (length xs)).
Proof.
  induction 1 as [|x xs Hx Hxs IH]; cbn [le_to_Z length]; [cbn; lia|].
  rewrite Nat2Z.inj_succ. replace (8 * Z.succ (Z.of_nat (length xs))) with (8 + 8 * Z.of_nat (length xs)) by lia.
  rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. nia.
Qed.

Lemma bytes_range (bs : list byte) : Forall (fun b => 0 <= b < 256) (map byte.unsigned bs).
Proof. induction bs as [|b bs IH]; constructor; [pose proof (byte.unsigned_range b); lia | exact IH]. Qed.

Lemma Z_to_le_le_to_Z (xs : list Z) : Forall (fun b => 0 <= b < 256) xs -> Z_to_le (le_to_Z xs) (length xs) = xs.
Proof.
  induction 1 as [|x xs Hx Hxs IH]; [reflexivity|]. cbn [le_to_Z length Z_to_le].
  pose proof (le_to_Z_bound xs Hxs).
  replace ((x + 256 * le_to_Z xs) mod 256) with x by (apply (Z.mod_unique _ _ (le_to_Z xs)); lia).
  replace ((x + 256 * le_to_Z xs) / 256) with (le_to_Z xs) by (apply (Z.div_unique _ _ _ x); lia).
  rewrite IH. reflexivity.
Qed.

Lemma le_to_Z_Z_to_le n z : 0 <= z -> le_to_Z (Z_to_le z n) = z mod 2 ^ (8 * Z.of_nat n).
Proof.
  revert z; induction n as [|n IH]; intros z Hz; cbn [Z_to_le le_to_Z].
  - cbn. rewrite Z.mod_1_r. reflexivity.
  - rewrite IH by (apply Z.div_pos; lia).
    rewrite Nat2Z.inj_succ. replace (8 * Z.succ (Z.of_nat n)) with (8 + 8 * Z.of_nat n) by lia.
    rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
    pose proof (Z.pow_pos_nonneg 2 (8 * Z.of_nat n) ltac:(lia) ltac:(lia)).
    rewrite Z.rem_mul_r by lia. lia.
Qed.

(** Forme canonique : les 32 octets [t] (valeur < 2^256) sont ceux de [v mod p] ssi [v < p]. *)
Lemma canonical_iff (t : list Z) :
  Forall (fun b => 0 <= b < 256) t -> length t = 32%nat ->
  (t = Z_to_le (le_to_Z t mod p) 32 <-> le_to_Z t < p).
Proof.
  intros Hr Hl. pose proof (le_to_Z_bound t Hr) as Hb. rewrite Hl in Hb.
  assert (Hp : 0 < p) by (cbv; reflexivity). split.
  - intros E. apply (f_equal le_to_Z) in E. rewrite le_to_Z_Z_to_le in E by (apply Z.mod_pos_bound; lia).
    rewrite (Z.mod_small (le_to_Z t mod p)) in E.
    + pose proof (Z.mod_pos_bound (le_to_Z t) p Hp). destruct (Z.ltb_spec (le_to_Z t) p); [lia|].
      exfalso. rewrite (Z.mod_eq (le_to_Z t) p) in E by lia. assert (0 < le_to_Z t / p) by (apply Z.div_str_pos; lia). nia.
    + pose proof (Z.mod_pos_bound (le_to_Z t) p Hp). split; [lia|]. change (2 ^ (8 * Z.of_nat 32)) with (2 ^ 256).
      apply (Z.lt_trans _ p); [lia | cbv; reflexivity].
  - intros Hlt. rewrite Z.mod_small by lia. rewrite <- Hl. symmetry. apply Z_to_le_le_to_Z. exact Hr.
Qed.

(** Octet de poids fort : effacer le bit 7 du dernier octet = réduire modulo 2^255 ; le bit lui-même = quotient. *)
Lemma top_byte_split (xs : list Z) (b : Z) :
  Forall (fun b => 0 <= b < 256) xs -> length xs = 31%nat -> 0 <= b < 256 ->
  le_to_Z (xs ++ [Z.land b 127]) = le_to_Z (xs ++ [b]) mod 2 ^ 255 /\
  Z.shiftr b 7 = le_to_Z (xs ++ [b]) / 2 ^ 255.
Proof.
  intros Hr Hl Hb. pose proof (le_to_Z_bound xs Hr) as Hx. rewrite Hl in Hx. change (2 ^ (8 * Z.of_nat 31)) with (2 ^ 248) in Hx.
  rewrite !le_to_Z_app, Hl. cbn [le_to_Z]. change (2 ^ (8 * Z.of_nat 31)) with (2 ^ 248).
  change 127 with (Z.ones 7). rewrite Z.land_ones by lia. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.div_mod b (2 ^ 7) ltac:(lia)). pose proof (Z.mod_pos_bound b (2 ^ 7) ltac:(lia)).
  assert (0 <= b / 2 ^ 7 < 2) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  change (2 ^ 255) with (2 ^ 248 * 2 ^ 7). change (2 ^ 7) with 128 in *. change (2 ^ 248 * 128) with (2 ^ 255).
  split.
  - apply (Z.mod_unique _ _ (b / 128)); [lia|]. lia.
  - apply (Z.div_unique _ _ _ (le_to_Z xs + 2 ^ 248 * (b mod 128))); [lia|]. lia.
Qed.

(** --- Racine carrée (abscisse) --- *)
Lemma p_pos : 0 < p. Proof. vm_compute. reflexivity. Qed.

Lemma powmod_range b e : 0 <= powmod b e < p.
Proof.
  pose proof p_pos. assert (H1 : 1 < p) by (vm_compute; reflexivity).
  destruct e as [|e|e]; cbn [powmod]; [lia| |lia].
  destruct e; cbn [powmod_pos]; apply Z.mod_pos_bound; lia.
Qed.

Lemma fmul_range a b : 0 <= fmul a b < p.
Proof. unfold fmul. apply Z.mod_pos_bound. exact p_pos. Qed.

Lemma powmod_0 e : 0 < e -> powmod 0 e = 0.
Proof.
  intros He. destruct e as [|e|e]; try lia. cbn [powmod].
  induction e as [e IH|e IH|]; cbn [powmod_pos]; [rewrite IH; reflexivity | rewrite IH; reflexivity | reflexivity].
Qed.

Lemma fsub0 a : 0 < a < p -> fsub 0 a = p - a.
Proof. intros H. unfold fsub. symmetry. apply (Z.mod_unique _ _ (-1)); lia. Qed.

Lemma fsub00 : fsub 0 0 = 0.
Proof. reflexivity. Qed.

Lemma e_val : (p + 3) / 8 = 2 ^ 252 - 2.
Proof. vm_compute. reflexivity. Qed.

Lemma fmul00 : fmul 0 0 = 0. Proof. reflexivity. Qed.

(** [recover_x] avec [d] et [sqrt(-1)] abstraits : les énoncés ci-dessous ne demandent ainsi jamais d'évaluer ces constantes. *)
Definition recover_gen (dd sq : Z) (y : Z) (sign : Z) : option Z :=
  if y >=? p then None else
  let x2 := fdiv (fsub (fmul y y) 1) (fadd (fmul (fmul dd y) y) 1) in
  if x2 =? 0 then (if sign =? 1 then None else Some 0) else
  let x := powmod x2 ((p + 3) / 8) in
  let x := if fmul x x =? x2 then x else fmul x sq in
  if negb (fmul x x =? x2) then None
  else Some (if x mod 2 =? sign then x else p - x).

Lemma recover_gen_eq y sign : recover_x y sign = recover_gen d sqrt_m1 y sign.
Proof. reflexivity. Qed.

Lemma fmul_dyy' dd y : fmul (fmul dd y) y = fmul dd (fmul y y).
Proof.
  unfold fmul. pose proof p_pos.
  rewrite Z.mul_mod_idemp_l by lia. rewrite Z.mul_mod_idemp_r by lia. f_equal. lia.
Qed.

Theorem recover_code (dd sq y sg x2 X1 X1' xc xf : Z) (e1 e2 : bool) :
  0 <= y < p -> (sg = 0 \/ sg = 1) ->
  x2 = fmul (fsub (fmul y y) 1) (finv (fadd (fmul dd (fmul y y)) 1)) ->
  X1 = powmod x2 (2 ^ 252 - 2) ->
  X1' = fmul X1 sq ->
  e1 = (fmul X1 X1 =? x2) -> e2 = (fmul X1' X1' =? x2) ->
  xc = (if e1 then X1 else X1') ->
  xf = (if (xc mod 2 =? sg) then xc else fsub 0 xc) ->
  recover_gen dd sq y sg = if ((e1 || e2) && negb ((x2 =? 0) && (sg =? 1)))%bool then Some xf else None.
Proof.
  intros Hy Hsg Hx2 HX1 HX1' He1 He2 Hxc Hxf.
  unfold recover_gen. replace (y >=? p) with false by (symmetry; rewrite Z.geb_leb; apply Z.leb_gt; lia).
  rewrite fmul_dyy'. unfold fdiv. rewrite <- Hx2, e_val, <- HX1.
  destruct (Z.eqb_spec x2 0) as [Ez|Ez].
  - assert (E1 : X1 = 0) by (rewrite HX1, Ez; apply powmod_0; lia).
    assert (E2 : e1 = true) by (rewrite He1, E1, Ez; reflexivity).
    rewrite E2. change (true || e2)%bool with true. change (true && true)%bool with true.
    destruct Hsg as [-> | ->].
    + change (0 =? 1) with false. change (negb (true && false))%bool with true. change (true && true)%bool with true.
      rewrite Hxf, Hxc, E2, E1. reflexivity.
    + reflexivity.
  - change (false && (sg =? 1))%bool with false. rewrite Bool.andb_true_r. cbv zeta.
    rewrite <- HX1'. rewrite He1 in Hxc |- *. rewrite He2.
    destruct (fmul X1 X1 =? x2) eqn:Ee1; cbv beta iota; rewrite ?Ee1; cbn [negb orb].
    +
      assert (HX : 0 < X1 < p).
      { pose proof (powmod_range x2 (2 ^ 252 - 2)) as Hr. rewrite <- HX1 in Hr. split; [|lia].
        destruct (Z.eqb_spec X1 0) as [E|E]; [|lia]. exfalso. rewrite E, fmul00 in Ee1. apply Z.eqb_eq in Ee1. lia. }
      rewrite Hxf, Hxc. destruct (X1 mod 2 =? sg); [reflexivity|]. rewrite fsub0 by exact HX. reflexivity.
    + destruct (fmul X1' X1' =? x2) eqn:Ee2; cbn [negb]; [|reflexivity].
      assert (HX : 0 < X1' < p).
      { pose proof (fmul_range X1 sq) as Hr. rewrite <- HX1' in Hr. split; [|lia].
        destruct (Z.eqb_spec X1' 0) as [E|E]; [|lia]. exfalso. rewrite E, fmul00 in Ee2. apply Z.eqb_eq in Ee2. lia. }
      rewrite Hxf, Hxc. destruct (X1' mod 2 =? sg); [reflexivity|]. rewrite fsub0 by exact HX. reflexivity.
Qed.

Lemma bit01_cases (a : Z) : a = 0 \/ a = 1 -> (a =? 1) = negb (a =? 0).
Proof. intros [-> | ->]; reflexivity. Qed.

(** Le résultat de [ge_recover_x], en entiers : bits 0/1 combinés par [land], [lor], [lxor]. *)
Theorem recover_final (dd sq y sg x2 X1 X1' Xc Xf e1 e2 z ok par : Z) :
  0 <= y < p -> (sg = 0 \/ sg = 1) -> (z = 0 \/ z = 1) -> (e1 = 0 \/ e1 = 1) -> (e2 = 0 \/ e2 = 1) ->
  x2 = fmul (fsub (fmul y y) 1) (finv (fadd (fmul dd (fmul y y)) 1)) ->
  (z = 1 <-> x2 = 0) ->
  X1 = powmod x2 (2 ^ 252 - 2) -> (e1 = 1 <-> fmul X1 X1 = x2) ->
  X1' = fmul X1 sq -> (e2 = 1 <-> fmul X1' X1' = x2) ->
  Xc = (if e1 =? 1 then X1 else X1') ->
  par = Xc mod 2 ->
  Xf = (if par =? sg then Xc else fsub 0 Xc) ->
  ok = Z.land (Z.lor e1 e2) (Z.lxor (Z.land z sg) 1) ->
  (ok = 0 \/ ok = 1) /\ (if ok =? 1 then recover_gen dd sq y sg = Some Xf else recover_gen dd sq y sg = None).
Proof.
  intros Hy Hsg Hz He1 He2 Hx2 Hziff HX1 He1iff HX1' He2iff Hxc Hpar Hxf Hok.
  rewrite (recover_code dd sq y sg x2 X1 X1' Xc Xf (e1 =? 1) (e2 =? 1) Hy Hsg Hx2 HX1 HX1').
  2: { destruct He1 as [-> | ->]; symmetry; [apply Z.eqb_neq | apply Z.eqb_eq]; [|apply He1iff; reflexivity].
       intros E. apply He1iff in E. discriminate. }
  2: { destruct He2 as [-> | ->]; symmetry; [apply Z.eqb_neq | apply Z.eqb_eq]; [|apply He2iff; reflexivity].
       intros E. apply He2iff in E. discriminate. }
  2: exact Hxc.
  2: { rewrite Hxf, Hpar. reflexivity. }
  assert (Ez : (x2 =? 0) = (z =? 1)).
  { destruct Hz as [-> | ->]; [apply Z.eqb_neq; intros E; apply Hziff in E; discriminate | apply Z.eqb_eq, Hziff; reflexivity]. }
  rewrite Ez. subst ok.
  destruct Hz as [-> | ->]; destruct Hsg as [-> | ->]; destruct He1 as [-> | ->]; destruct He2 as [-> | ->];
    vm_compute; split; auto.
Qed.

(** [ge_decode] : composition de l'ordonnée et de l'abscisse (RFC 8032 §5.1.3, [decode_point]). *)
Theorem decode_final (s : list Z) (yv sg ok1 ok2 xv : Z) :
  Forall (fun b => 0 <= b < 256) s -> length s = 32%nat ->
  yv = (le_to_Z s mod 2 ^ 255) mod p -> sg = le_to_Z s / 2 ^ 255 ->
  (ok1 = 0 \/ ok1 = 1) -> (ok1 = 1 <-> le_to_Z s mod 2 ^ 255 < p) -> (ok2 = 0 \/ ok2 = 1) ->
  (if ok2 =? 1 then recover_x yv sg = Some xv else recover_x yv sg = None) ->
  (Z.land ok1 ok2 = 0 \/ Z.land ok1 ok2 = 1) /\
  (if Z.land ok1 ok2 =? 1 then decode_point s = Some (xv, yv, 1, fmul xv yv) else decode_point s = None).
Proof.
  intros Hr Hl Hy Hsg Hok1 Hiff Hok2 Hrec.
  pose proof (le_to_Z_bound s Hr) as Hb. rewrite Hl in Hb. change (2 ^ (8 * Z.of_nat 32)) with (2 ^ 256) in Hb.
  assert (Hm : 0 <= le_to_Z s mod 2 ^ 255 < 2 ^ 255) by (apply Z.mod_pos_bound; lia).
  unfold decode_point. rewrite <- Hsg.
  destruct Hok1 as [-> | ->].
  - split; [destruct Hok2 as [-> | ->]; cbn; lia|].
    destruct Hok2 as [-> | ->]; cbn [Z.land Z.eqb].
    all: rewrite recover_gen_eq; unfold recover_gen.
    all: replace (le_to_Z s mod 2 ^ 255 >=? p) with true; [reflexivity|].
    all: symmetry; rewrite Z.geb_leb; apply Z.leb_le; destruct (Z.ltb_spec (le_to_Z s mod 2 ^ 255) p) as [E|E]; [|lia].
    all: exfalso; apply Hiff in E; discriminate.
  - assert (Hlt : le_to_Z s mod 2 ^ 255 < p) by (apply Hiff; reflexivity).
    rewrite Z.mod_small in Hy by (pose proof p_pos; lia). rewrite <- Hy.
    destruct Hok2 as [-> | ->]; [change (Z.land 1 0) with 0 | change (Z.land 1 1) with 1]; cbn [Z.eqb Pos.eqb]; (split; [lia|]); rewrite Hrec; reflexivity.
Qed.
