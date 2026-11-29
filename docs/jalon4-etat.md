# Jalon 4 — état (2026-11-29)

Branche `jalon4`. Build unique : `scripts/build-j4.sh` (arbre bedrock2 de fiat-crypto, `~/sb4/fiat` sur pc2 ; SHA-512, corps et Ed25519 compilés ensemble, SHA-512 passe).

## Démontré (compilé dans l'arbre unique, sans `Admitted`)
`Bits`, `Bytes`, `Sc25519` (réduction mod ℓ), `Ed25519Calls`, `Ed25519DecodeZ`, `Ed25519Fe`, `Ed25519Pow`, `Ed25519Point`, `Ed25519PointZ`, `Ed25519Smul`, `Ed25519SmulLoop` (`ge_smul_ok`), `Ed25519DecodeY`.

## Démontré depuis le 2026-11-29
- `Ed25519Decode.v` : `ge_decode_ok` en `Qed` (commit 15ca9c7). Compilé en 3 min sur pc2 (`~/sb4/dec`) contre un `Ed25519Recover.v` factice (même énoncé `spec_of_ge_recover_x`, preuve `Admitted`) : la preuve n'utilise que l'énoncé, pas la preuve de Recover. À recompiler contre le vrai `Recover.vo` dans le build complet.
- `Ed25519Vectors4.v` : compile (38 min, `Eval vm_compute` de la spécification), produit `ed25519-j4-vecteurs.out`.

## Diagnostic de `Ed25519Recover.v` (ligne 246 de l'ancienne version)
Dans le cas « sans retournement », `Hnoflip : u v = 0` avec `v := Zmod.xor par sign` (variable locale définie, `par := Zmod.and (word_of_byte …) (Zmod.of_Z (2^32) 1)`). `try subst v` ne dépliait pas `v`, d'où l'échec des trois variantes. Correctif (vérifié au REPL sur pc2, `HXf` accepté) : `unfold v in Hnoflip. rewrite bit_word_xor in Hnoflip. exact (Z.lxor_eq _ _ Hnoflip).` (appliqué aux deux branches `Hnoflip`, e1 ≠ 0 et e1 = 0 ; les `first [… (Show; fail 1)]` restants sont retirés). Dans `Ed25519Decode.v`, après les appels, `ok` est une variable locale : `subst ok` avant `rewrite bit_word_and`.

## Reste à faire
1. Finir la vérification de `Ed25519Recover.v` : le correctif est dans le fichier ; seule la fin de la branche e1 ≠ 0 (sans retournement) et la branche e1 = 0 n'ont pas encore été exécutées jusqu'au `Qed`. Un REPL Rocq persistant tourne sur pc2 (`~/sb4/dbg/repl.sh`, entrée `cmds.txt` lue par `tail -f`, sortie `repl.out`) ; à défaut, `cd ~/sb4/dbg; ./rc.sh proofs/Ed25519Recover.v > rec.out` (≈ 1 h).
2. `bash scripts/build-j4.sh` complet sur pc2 (timeout par fichier 3 000 s ; `Ed25519Vectors4` : 2 300 s ; `Ed25519J4Size` jamais compilé : il produit `ed25519-j4-code.out` et `ed25519-j4-finfo.out` pour `tools/ed25519/run-tests.sh`).
3. Docs FR/EN (README, section jalon 4), taille mesurée, puis l'équation de vérification en double base (jalon 5).

## Pièges (pc2, Rocq 9.2)
- `Set Printing Depth 2` rend le REPL très rapide mais masque aussi les messages (`idtac`, erreurs) : remettre `Set Printing Depth 100` pour lire.
- `lia` dans un contexte de preuve bedrock2 chargé peut ne jamais finir : isoler (`revert`, `generalize`, `clear - H`) avant `lia`.
- `pkill -f` avec un motif présent dans la propre ligne de commande du shell tue ce shell : passer par un PID.
- Les calculs sont partagés avec d'autres sessions : réservation `~/coord/claim.sh sb4 …` (prise).
