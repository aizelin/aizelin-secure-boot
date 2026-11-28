# Jalon 4 — état (2026-11-28)

Branche `jalon4`. Build unique : `scripts/build-j4.sh` (arbre bedrock2 de fiat-crypto, `~/sb4/fiat` sur pc2 ; SHA-512, corps et Ed25519 compilés ensemble, SHA-512 passe).

## Démontré (compilé dans l'arbre unique, sans `Admitted`)
`Bits`, `Bytes`, `Sc25519` (réduction mod ℓ), `Ed25519Calls`, `Ed25519DecodeZ`, `Ed25519Fe`, `Ed25519Pow`, `Ed25519Point`, `Ed25519PointZ`, `Ed25519Smul`, `Ed25519SmulLoop` (`ge_smul_ok`), `Ed25519DecodeY`.

## En cours (non vérifié, commit « WIP »)
- `Ed25519Recover.v` (`ge_recover_x_ok`) : corrigé pas à pas (variables `Xc`/`par`/`Xf` absorbées par `straightline` — nommer par `set` après le dernier `repeat straightline`, jamais avec un corps qui est une variable ; `Hy` éclaté en `H`/`H0` ; `lia` à éviter dans ce contexte ; lemme `fe_drop_bounds` + `Hint Resolve … : ecancel_impl` pour FE → FN dans `ecancel_assumption`). Dernier essai lancé sur pc2 (`~/sb4/dbg/rec.out`) : reste la branche `e1 = 0` (`exists Xf. do 6 eexists`, avec `Show` en cas d'échec). Compter ~55 min par compilation (pc2 chargé) ; la partie avant `X13` coûte ~30 min.
- `Ed25519Decode.v` (`ge_decode`) : un `Admitted`.
- `Ed25519J4Size.v`, `Ed25519Vectors4.v` : écrits, jamais compilés dans l'arbre unique ; `tools/ed25519/run-tests.sh` rejoue les vecteurs.

## Suite exacte
1. Lire `~/sb4/dbg/rec.out` ; finir `Ed25519Recover.v`, copier dans `proofs/`.
2. `bash scripts/build-j4.sh` complet sur pc2 (timeout par fichier 3 000 s).
3. `ge_decode_ok`, puis l'équation de vérification en double base, puis jalon 5.
