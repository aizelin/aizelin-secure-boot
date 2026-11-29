# Jalon 4 — état (2026-11-29)

Branche `jalon4`. Build unique : `scripts/build-j4.sh` (arbre bedrock2 de fiat-crypto, `~/sb4/fiat` sur pc2 ; SHA-512, corps et Ed25519 compilés ensemble, SHA-512 passe).

## Démontré (compilé dans l'arbre unique, sans `Admitted`)
`Bits`, `Bytes`, `Sc25519` (réduction mod ℓ), `Ed25519Calls`, `Ed25519DecodeZ`, `Ed25519Fe`, `Ed25519Pow`, `Ed25519Point`, `Ed25519PointZ`, `Ed25519Smul`, `Ed25519SmulLoop` (`ge_smul_ok`), `Ed25519DecodeY`.

## Démontré depuis le 2026-11-29
- `Ed25519Decode.v` : `ge_decode_ok` en `Qed` (commit 15ca9c7). Compilé en 3 min sur pc2 (`~/sb4/dec`) contre un `Ed25519Recover.v` factice (même énoncé `spec_of_ge_recover_x`, preuve `Admitted`) : la preuve n'utilise que l'énoncé, pas la preuve de Recover. À recompiler contre le vrai `Recover.vo` dans le build complet.
- `Ed25519Vectors4.v` : compile (38 min, `Eval vm_compute` de la spécification), produit `ed25519-j4-vecteurs.out`.

## Diagnostic de `Ed25519Recover.v` (ligne 246 de l'ancienne version)
Dans le cas « sans retournement », `Hnoflip : u v = 0` avec `v := Zmod.xor par sign` (variable locale définie, `par := Zmod.and (word_of_byte …) (Zmod.of_Z (2^32) 1)`). `try subst v` ne dépliait pas `v`, d'où l'échec des trois variantes. Correctif (vérifié au REPL sur pc2, `HXf` accepté) : `unfold v in Hnoflip. rewrite bit_word_xor in Hnoflip. exact (Z.lxor_eq _ _ Hnoflip).` (appliqué aux deux branches `Hnoflip`, e1 ≠ 0 et e1 = 0 ; les `first [… (Show; fail 1)]` restants sont retirés). Dans `Ed25519Decode.v`, après les appels, `ok` est une variable locale : `subst ok` avant `rewrite bit_word_and`.

## Reste à faire (passation du 2026-11-29, ~12 h 30)
Verrou `~/coord` `sb4` pris par cette session (à libérer : `FAIT=1 ~/coord/claim.sh --release sb4 principal`).
1. **Build complet en cours sur pc2** : `cd ~/sb4/repo5 && bash scripts/build-j4.sh > ~/sb4/j4.log` (lancé vers 12 h, copie de la branche au commit c99a5a9 sans `.git` ; `WORK=~/sb4/j4`). Succès = ligne `PASS` en fin de `~/sb4/j4.log`, après `Ed25519Recover` (comptez 1 à 2 h ; le REPL a déjà dépensé 2 h de CPU sur le fichier sans verdict), `Ed25519Decode`, `Ed25519J4Size`, `Ed25519Vectors4` (38 min). Délais par fichier : Recover 4 h, Vectors4 1 h 30, autres 50 min. `pgrep -af build-j4` pour savoir s'il tourne (pc2 redémarre parfois ; en cas d'échec ou d'arrêt à Recover, corriger le fichier puis `KEEP=1 ONLY="proofs/Ed25519Recover proofs/Ed25519Decode proofs/Ed25519J4Size proofs/Ed25519Vectors4" bash scripts/build-j4.sh` depuis `~/sb4/repo5` après y avoir copié les fichiers corrigés).
2. REPL Rocq de Recover (`~/sb4/dbg`, processus `repl.sh`, PID 2216) : en train d'exécuter la branche e1 = 0 ; verdict dans `repl.out` après le repère de `mark.n` (octets) : cherchez `Error:` / `No more goals`. Si une erreur apparaît, le REPL permet de corriger sans tout rejouer (envoyer les phrases par `cat >> cmds.txt`, `Undo.` si besoin). À tuer par PID une fois le build fini (`kill 2215 2216 2213`).
3. Si tout passe : `ge_recover_x_ok` et `ge_decode_ok` sans `Admitted`, 153 contrôles de vecteurs OK (déjà obtenus avec `Recover` factice, cf. README), taille mesurée. Rebaser ou fusionner `jalon4` sur `main` seulement alors (le `main` local est à 5194c0f, `jalon4` part de 8c76079 ; conflits possibles sur `README*.md` et `docs/`).
4. Ensuite : équation de vérification en double base (jalon 5).

## Pièges (pc2, Rocq 9.2)
- `Set Printing Depth 2` rend le REPL très rapide mais masque aussi les messages (`idtac`, erreurs) : remettre `Set Printing Depth 100` pour lire.
- `lia` dans un contexte de preuve bedrock2 chargé peut ne jamais finir : isoler (`revert`, `generalize`, `clear - H`) avant `lia`.
- `pkill -f` avec un motif présent dans la propre ligne de commande du shell tue ce shell : passer par un PID.
- Les calculs sont partagés avec d'autres sessions : réservation `~/coord/claim.sh sb4 …` (prise).
