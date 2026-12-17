# Jalon 4 — état (2026-11-29) : clos

Branche `jalon4`. Build unique : `scripts/build-j4.sh` (arbre bedrock2 de fiat-crypto, `~/sb4/fiat` sur la machine de build ; SHA-512, corps et Ed25519 compilés ensemble, SHA-512 passe). Aucun `Admitted`, aucun `Axiom` dans `proofs/Ed25519*.v`, `proofs/Sc25519.v`, `spec/`.

## Démontré (compilé dans l'arbre unique)
`Bits`, `Bytes`, `Sc25519` (réduction mod ℓ), `Ed25519Calls`, `Ed25519DecodeZ`, `Ed25519Fe`, `Ed25519Pow`, `Ed25519Point`, `Ed25519PointZ`, `Ed25519Smul`, `Ed25519SmulLoop` (`ge_smul_ok`), `Ed25519DecodeY`, `Ed25519Recover` (`ge_recover_x_ok`), `Ed25519Decode` (`ge_decode_ok`), `Ed25519J4Size`, `Ed25519Vectors4`.

## Dernier passage (2026-11-29)
Compilation de la fin de la chaîne (`KEEP=1 ONLY="proofs/Ed25519Recover proofs/Ed25519Decode proofs/Ed25519J4Size proofs/Ed25519Vectors4" bash scripts/build-j4.sh`, journal `~/sb4/j4b.log`), après les correctifs ci-dessous : `Ed25519Recover` 1 814 s (2,1 Go), `Ed25519Decode` 152 s, `Ed25519J4Size` 248 s, `Ed25519Vectors4` 1 873 s ; fin du journal : `== Admitted : aucun`, `PASS`. Le fichier de vecteurs produit est identique octet pour octet à celui du matin (même `md5`), et `tools/ed25519/run-tests.sh` rejoue 153 contrôles sur l'image compilée, 0 échec. `Ed25519Decode` est donc compilé contre le vrai `Ed25519Recover.vo`, et non plus contre l'énoncé factice (même énoncé `spec_of_ge_recover_x`, preuve `Admitted`) utilisé le 2026-11-29 matin.

`Print Assumptions` (sur l'arbre compilé ci-dessus) : `ge_decode_ok`, `ge_recover_x_ok`, `ge_smul_ok`, `ge_decode_y_ok`, `sc_reduce_ok` — *Closed under the global context* (aucun axiome).

## Vérification en clone neuf (2026-12-01) : PASS
Clone neuf de `main` d4b351b (`~/sbv/clone`, sans aucun `.vo` préexistant sauf l'arbre fiat), `scripts/build-j4.sh` sous `rocq-guard.py` (journal `~/sbv/j4.log`, fin 14:40 CET, environ 85 min) : `== Admitted : aucun`, `PASS`, `ECHEC : 0`, 21 occurrences de *Closed under the global context*, taille `(7282%nat, 348)` (instructions, mots de pile), `tools/ed25519/run-tests.sh` : 18 décodages, 13 multiplications scalaires, 13 réductions, 153 contrôles, 0 échec ; instructions RV32IM maximales par appel : `ge_decode` 1 446 172, `ge_smul` 8 105 536, `sc_reduce(64)` 201 539, `sc_reduce(32)` 100 176 ; `md5` du fichier de vecteurs `2ce8587c11f419e42be50048d4688390`. Même résultat que le passage du 2026-11-29 : le jalon 4 est vérifié en clone neuf.

## Correctifs de `Ed25519Recover.v`
- Cas « sans retournement » : `Hnoflip : u v = 0` avec `v := Zmod.xor par sign` (variable locale définie). `try subst v` ne dépliait pas `v`. Correctif : `unfold v in Hnoflip. rewrite bit_word_xor in Hnoflip. exact (Z.lxor_eq _ _ Hnoflip).`, dans les deux branches (e1 ≠ 0, e1 = 0). Dans `Ed25519Decode.v`, `ok` est une variable locale : `subst ok` avant `rewrite bit_word_and`.
- Branche e1 = 0 : `assert (HXc : u Xc = (if u e1 =? 1 then u X1 else u X1')) by (subst Xc; rewrite fe_copy1_val, He1z; reflexivity)` ne terminait pas (plus de 3 h de CPU, interrompu à la main). Après `rewrite He1z` le terme `0 =? 1` n'est pas réduit, et `reflexivity` déplie alors `u X1'` (toute la chaîne de `fe_mul2_gallina`) au lieu de réduire le `if`. Correctif : `cbn [Z.eqb Pos.eqb]` avant `reflexivity` (même motif que la branche e1 ≠ 0). Les deux témoins finaux de la branche e1 = 0 sont donnés explicitement (comme pour e1 ≠ 0), au lieu de `do 6 eexists`.
- Reste cosmétique : trois `idtac "d2"`/`"d3"`/`"d4"` de mise au point dans l'assertion `HXc` de la branche e1 ≠ 0 avec retournement (affichent `d2 d3 d4` dans le journal, sans effet).

## Pièges (Rocq 9.2)
- `Set Printing Depth 2` rend le REPL très rapide mais masque aussi les messages (`idtac`, erreurs) : remettre `Set Printing Depth 100` pour lire.
- `lia` dans un contexte de preuve bedrock2 chargé peut ne jamais finir : isoler (`revert`, `generalize`, `clear - H`) avant `lia`.
- `reflexivity` après un `rewrite` qui laisse un `if (c =? d) then … else …` non réduit peut déplier des termes énormes : réduire d'abord (`cbn [Z.eqb Pos.eqb]`).
- Le REPL (`rocq repl`) semble « bloqué » sur la phrase qui suit le dernier but affiché. `kill -INT <pid du rocqworker>` interrompt la commande en cours (`Error: User interrupt.`) et le REPL reste vivant : c'est ainsi qu'a été trouvé le `reflexivity` ci-dessus. Les phrases déjà en file continuent à s'exécuter dans l'état restant.
- `pkill -f` avec un motif présent dans la propre ligne de commande du shell tue ce shell : passer par un PID.
- Les calculs sont partagés avec d'autres sessions : réservation `~/coord/claim.sh sb4 …`.

## Suite
Équation de vérification en double base (jalon 5). Le `main` local (5194c0f, section ChaCha20-Poly1305 des README) a été fusionné avec `jalon4`.
