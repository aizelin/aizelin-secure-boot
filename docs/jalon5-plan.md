# Jalon 5 — `verify` complet en bedrock2 · Milestone 5: full `verify` in bedrock2

Branche `jalon5` (depuis `main` d4b351b, jalon 4 clos). Cadrage : `RISC-V/docs/secure-boot-bedrock2-cadrage.md` §3 (jalon 5 : « `verify` complet en bedrock2, correction fonctionnelle, tests croisés ») et §6.

## Plan (5 lignes)
1. **Cible** : `ed25519_verify` en bedrock2 calcule exactement `Ed25519.verify` (RFC 8032 §5.1.7, équation avec cofacteur `[8][S]B = [8]R + [8][k]A`), sur un tampon contigu `R ‖ A ‖ M` (le message haché de la RFC) et `S` (32 octets) ; sortie 1/0 ; mémoire hors zone de travail inchangée.
2. **5.1** `sc_check` : `S < ℓ` par `sc_reduce` puis `bytes_eq` (S < ℓ ⇔ S mod ℓ = S) ; pont limbes 32 bits ↔ octets (`limbs_to_bytes`). *Prouvé dans cette branche.*
3. **5.2** `ge_peq` (égalité projective `X1·Z2 = X2·Z1 ∧ Y1·Z2 = Y2·Z1` par `fe_mul2`, `to_bytes`, `bytes_eq`) et `ge_dbl3` (`pmul 8` = trois doublements, définitionnel dans `pmul_pos`).
4. **5.3** assemblage : décodage de A et R (`ge_decode`), contrôle S, `sha512(R‖A‖M)` puis `sc_reduce` (k), `ge_smul` sur B et sur A, `ge_add`, `ge_dbl3` des deux côtés, `ge_peq` ; preuve par composition des spécifications du jalon 4 et de `sha512` (jalon 2) contre `Ed25519.verify`.
5. **5.4** mesure (taille, instructions, pile) et tests croisés rejoués sur l'image compilée : vecteurs RFC 8032, signatures corrompues (message, R, S, S ≥ ℓ, clé), comparaison avec `Ed25519.verify` ; `Print Assumptions` du théorème final (3 axiomes standard au plus, attendu : aucun).

## Choix
- Spécification visée : `verify` (avec cofacteur), pas `verify_strict` : c'est la forme de la RFC et elle coûte seulement trois doublements de plus de chaque côté.
- Interface (limite de bedrock2 : 8 arguments) : `ed25519_verify(pbuf, len, pS, pC, pW)` ; `pbuf` = `R ‖ A ‖ M` de `len` octets (`len` ≥ 64), `pS` = S, `pC` = constantes (d, √−1, point de base en forme « cache »), `pW` = zone de travail (points, scalaires, tampons, 640 octets de K de SHA-512 et 256 de tampon de SHA-512). Le plan mémoire exact est fixé par le jalon 6 (étage 0).
- Pas de `Admitted` : un énoncé non démontré reste dans ce document, pas dans `proofs/`.

## État (2026-12-01)
- 5.1 fait : `sc_check` (`src/verify/Verify5Code.v`), `sc_check_ok` (`proofs/Ed25519ScCheck.v`) : `u ok = 1 <-> le_combine hb < L`, pont `limbs_bytes` / `le_combine_lbs` ; `Print Assumptions` : *Closed under the global context* ; compilé en 5 s contre l'arbre j4 de pc2 (`~/sb4/j4`).
- 5.2 à 5.4 : à faire.

---
**English.** Branch `jalon5`. Goal: an `ed25519_verify` in bedrock2 that computes exactly `Ed25519.verify` (RFC 8032, cofactored equation) over a contiguous `R ‖ A ‖ M` buffer and `S`. Steps: 5.1 `sc_check` (S < ℓ, via `sc_reduce` + `bytes_eq`; proved here), 5.2 `ge_peq` and `ge_dbl3`, 5.3 assembly and proof by composition of the milestone 2 and 4 specifications, 5.4 size measurement and cross tests on the compiled image; `Print Assumptions` on the final theorem. No `Admitted` is committed.

## Reprise
- **Compiler un fichier du jalon 5** (rapide, sans refaire le jalon 4) : sur pc2, `~/sbv/j5dev.sh proofs/Fichier.v` (dossier `~/sbv/j5dev/{src,proofs}`, contre `~/sb4/j4` et `~/sb4/fiat`, `rocq compile` direct, copier le fichier par scp). Dans le dépôt : `bash scripts/build-j5.sh` (WORK = arbre j4 compilé).
- **Pièges rencontrés** : `length` désigne `String.length` après `From Stdlib Require Import String` → écrire `List.length` ; la variable `mem` du `Section` masque le nom de mémoire d'un `intros` (utiliser `m0`) ; dans `repeat straightline`, les égalités `tr' = tr` sont déjà consommées (ne pas refaire `split; reflexivity`) ; lemmes de pont nécessitent `Context {mem : map.map word byte}`.
- **Suite 5.2** : `ge_peq(pP, pQ, pW)` : `fe_mul2` (X1·Z2, X2·Z1, puis Y), `fe25519_to_bytes`, `bytes_eq` ; spec : rend 1 ssi `Ed25519.peq (uP …) (uP …) = true`. Modèle d'appel : `proofs/Ed25519DecodeY.v` (appels de `to_bytes`/`bytes_eq` par `Proper_call`). `ge_dbl3` : trois `ge_dbl`, spec `pmul 8 P` (`pmul_pos 8` se réduit définitionnellement en trois `padd R R`, voir `step_model_spec` dans `Ed25519SmulLoop.v`).
- **Vérification du jalon 4 en clone neuf (étape A)** : lancée le 2026-12-01 sur pc2 (réservation `sb-j4-verif`, clone `~/sbv/clone` = main d4b351b, `WORK=~/sbv/work`, journal `~/sbv/j4.log`, rocq-guard + `bl.sh 4`). Le script `~/sbv/after.sh` attend la fin, puis écrit `~/sbv/RESULT.txt` (fin du journal, tailles, nombre de `Closed under…`, rejeu `tools/ed25519/run-tests.sh`, md5 des vecteurs) et enchaîne `scripts/build-j5.sh` sur la branche `jalon5` (journal `~/sbv/j5.log`). **Résultat non encore connu au moment de cette note : lire `~/sbv/RESULT.txt` avant de noter « PASS » dans `docs/jalon4-etat.md`.**
- **Relecture des docs du jalon 4 (faite à la main, pas de `check-docs` dans le dépôt)** : tailles cohérentes (4 476 + 19 248 + 5 404 = 29 128 = 7 282 × 4). À corriger : (1) les README FR/EN annoncent encore « Reste : fin du jalon 2, puis jalons 3–8 » (périmé : jalons 2 à 4 clos) ; (2) l'en-tête cite `RISC-V/docs/secure-boot-cadrage.md` (le fichier s'appelle `secure-boot-bedrock2-cadrage.md`) ; (3) `docs/jalon4-etat.md` n'existe qu'en français (le README EN y renvoie) ; (4) le corps pèse 18 600 octets au jalon 3 (neuf fonctions) et 19 248 dans `Ed25519J4Size` (ajoute `fe25519_copy` et `fe25519_from_word`), à signaler dans `docs/taille.md` ; (5) le cadrage §5 prévoit `scripts/check-docs` : absent.
