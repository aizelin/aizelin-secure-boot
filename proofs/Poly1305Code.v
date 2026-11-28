(** Jalon 1 : code bedrock2 de Poly1305 (au-dessus des fonctions [fe1305_*] de fiat-crypto) et ses preuves. *)
From Stdlib Require Import ZArith List String Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import bedrock2.Syntax bedrock2.NotationsCustomEntry bedrock2.ProgramLogic.
Require Import bedrock2.Semantics bedrock2.WeakestPrecondition bedrock2.Map.SeparationLogic bedrock2.Array.
Require Import bedrock2.Scalars bedrock2.Loops bedrock2.ZnWords.
Require Import Rupicola.Lib.Api bedrock2.WeakestPreconditionProperties.
Require Import Crypto.Bedrock.Specs.Field.
From AizelinSBProofs Require Import Field1305Gen Poly1305Field.
From AizelinSB Require Import ChaCha20 Poly1305.
From AizelinSBProofs Require Import ArrByte.
Import ListNotations.
Import Syntax Syntax.Coercions NotationsCustomEntry ProgramLogic.Coercions.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Existing Instance field_parameters.
Local Existing Instance frep1305.
Local Existing Instance frep1305_ok.

Definition zero17 : string * func :=
  ("p1305_zero17", (["tmp"], [], bedrock_func_body:(
    store1(tmp + $0, $0); store1(tmp + $1, $0); store1(tmp + $2, $0); store1(tmp + $3, $0);
    store1(tmp + $4, $0); store1(tmp + $5, $0); store1(tmp + $6, $0); store1(tmp + $7, $0);
    store1(tmp + $8, $0); store1(tmp + $9, $0); store1(tmp + $10, $0); store1(tmp + $11, $0);
    store1(tmp + $12, $0); store1(tmp + $13, $0); store1(tmp + $14, $0); store1(tmp + $15, $0);
    store1(tmp + $16, $0)))).

Section Proofs.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Local Notation arr := (array ptsto (bits.of_Z 32 1)).

  Lemma length_setnth_of {A} (L : list A) n k x : length L = n -> (k < n)%nat -> length (setnth k x L) = n.
  Proof. intros H1 H2. rewrite length_setnth by lia. exact H1. Qed.

  (** Longueur d'un tableau mis à jour : [lenS] démontre [length L = n] pour une chaîne de [setnth] à indices littéraux. *)
  Ltac lenS := first [ assumption | apply length_setnth_of; [ lenS | vm_compute; lia ] ].

  (** Un rangement d'octet à indice littéral : consomme [arr p L * R] et rend [arr p (setnth k x L) * R]. *)
  Ltac store_step n :=
    eapply arr_store; [ eassumption
    | match goal with |- context [ Z.of_nat (length ?L) ] =>
        let H := fresh in assert (H : length L = n) by lenS; rewrite H; clear H end;
      vm_compute; reflexivity
    | ];
    let m' := fresh "m" in let Hm := fresh "Hm" in intros m' Hm.

  Theorem zero17_ok (functions : Interface.map.rep) :
    Interface.map.get functions "p1305_zero17" = Some (snd zero17) ->
    forall (tmp : bits 32) (old : list Init.Byte.byte) R tr mem,
      (arr tmp old * R)%sep mem -> length old = 17%nat ->
      WeakestPrecondition.call functions "p1305_zero17" tr mem [tmp]
        (fun tr' mem' rets => rets = [] /\ tr' = tr /\
          (arr tmp (repeat Byte.x00 17) * R)%sep mem').
  Proof.
    intros Hf tmp old R tr mem Hm Hl.
    unfold Semantics.call. do 3 eexists. split; [exact Hf|]. cbn [snd].
    eexists. split; [reflexivity|].
    eapply WeakestPreconditionProperties.sound_cmd.
    pose proof (Hl) as Hl0.
    do 17 (repeat straightline; store_step 17%nat; clear Hm; rename Hm0 into Hm).
    repeat match goal with H := _ |- _ => subst H end.
    do 17 (destruct old as [|?b old]; [cbn in Hl; discriminate|]). destruct old; [|cbn in Hl; discriminate].
    eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    match goal with H : (arr tmp ?L * R)%sep ?m |- (arr tmp _ * R)%sep ?m =>
      replace (repeat Byte.x00 17) with L by (vm_compute; reflexivity); exact H end.
Qed.
End Proofs.
