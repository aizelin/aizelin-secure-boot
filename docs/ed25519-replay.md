# Rejeu des vecteurs publics Ed25519

État au HEAD ae1a0fb (branche `jalon6`), 2026-12-07.

## Ce qui est rejoué
`tools/ed25519/replay-vecteurs.py` convertit les vecteurs de `outils/vecteurs-ed25519/` (Wycheproof `ed25519_test.json`, 210 vecteurs ; CCTV `ed25519vectors.json`, 914 vecteurs ; sources et commits épinglés dans `SOURCES.md`) au format du banc `tools/ed25519/verify.c`. Le banc exécute l'image RV32IM de `ed25519_verify` (sorties `build/rocq-out/ed25519-j5-{code,finfo}.out`) et contrôle aussi la mémoire hors zone de travail et la pile. Le verdict de la spécification vient de `Ed25519.verify` (`spec/Ed25519.v`) extraite en OCaml (`tools/ed25519/specv.ml`, régénérée à chaque lancement). Exécution en WSL Ubuntu-24.04 (`python tools/ed25519/replay-vecteurs.py`, ~2 min) ; détail par catégorie dans `build/replay-ed25519.json` (non versionné).

## Résultat
| | |
|---|---|
| Vecteurs au total | 1 124 |
| Dans l'interface du banc (clé 32 o, signature 64 o, message ≤ 4 032 o) | 1 112 |
| Image = spécification | 1 112 (0 désaccord) |
| Violations mémoire ou pile | 0 (pile maximale 382 mots sur 1 024 annoncés) |
| Wycheproof `valid` / `invalid` : résultat attendu obtenu | 169 / 169 |
| Wycheproof `acceptable` (MixedOrderPublicKey 21, SmallOrderPublicKey 8) | 29 acceptés |
| CCTV (aucun verdict attendu fourni) | 424 acceptés, 490 refusés, identiques à la spécification |

## Politique de la spécification, vue par les vecteurs
`Ed25519.verify` est la vérification **avec cofacteur** (`[8][S]B = [8](R + [k]A)`), RFC 8032 §5.1.7, avec `S < L` exigé et décodage RFC 8032 §5.1.3 (y ≥ p refusé). Conséquences observées, identiques pour l'image :
- Les points d'ordre faible et composantes d'ordre faible (A ou R) sont acceptés lorsque l'équation avec cofacteur tient (CCTV : tous les vecteurs `low_order_*` sans encodage non canonique sont acceptés).
- Tout vecteur CCTV portant `non_canonical_A` ou `non_canonical_R` est **refusé** (490 refusés). Ce n'est pas la règle ZIP-215 (qui les accepte) mais celle du RFC : divergence à connaître pour un échange avec une bibliothèque ZIP-215, pas un défaut.
- Malléabilité de S (S ≥ L) : refusée (Wycheproof `SignatureMalleability` 8/8).
- Les `acceptable` de Wycheproof sont acceptés ; une politique stricte (sans cofacteur, `verify_strict` de la spécification, non utilisée par l'image) en refuserait une partie.

## Hors interface (12 vecteurs, comptés à part)
Wycheproof, tous attendus `invalid` : wyche-30 à 32 (`TruncatedSignature`), 33 à 37 (`SignatureWithGarbage`), 38 à 41 (`CompressedSignature`). Leur signature n'a pas 64 octets : l'image prend une signature de taille fixe, la longueur est contrôlée par l'appelant, et `Ed25519.verify` les refuse par son test de longueur. Non rejoués sur l'image.

## Limites
- CCTV n'a pas de verdict de référence : la comparaison est image contre spécification, donc la politique (cofacteur, décodage strict) n'est pas validée contre une tierce implémentation.
- Aucune divergence entre image et spécification, aucun bug trouvé ; aucune preuve modifiée.
