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

## Etat exact au soir du 2026-11-28
- Commits : 69cd9cb (verifie), c6668e4 (WIP) ; correctifs de `Ed25519Recover.v` plus recents que c6668e4 dans la copie de travail `~/sb4/dbg/proofs/Ed25519Recover.v` (pc2) = fichier du depot.
- Compilation en cours sur pc2 : `cd ~/sb4/dbg; ./rc.sh proofs/Ed25519Recover.v > rec.out` (lancee 22:36, ~55 min). Journal : `~/sb4/dbg/rec.out` ; succes = ligne « ... Ko » sans `Error` et `proofs/Ed25519Recover.vo` present. Les deux premieres branches (e1 <> 0, retournement) ont deja passe ; en attente : HXf du cas sans retournement (`Z.lxor_eq`, avec `Show` si echec), puis branche e1 = 0.
- Si succes : copier le fichier (deja identique) dans un commit « Recover demontre », puis `scripts/build-j4.sh` complet. Si echec : lire l'erreur dans rec.out ; en cas de `Show`, le contexte de Hnoflip y est imprime.

## Mise a jour (fin de la compilation de 22:36)
La compilation a echoue en 51 min a `Ed25519Recover.v` ligne 246 (HXf du cas « sans retournement » de la branche e1 <> 0) : les trois variantes de `first [...]` ont echoue, puis `Show` n'existe pas comme tactique dans `by (...)`. Le but et `Hnoflip` ne sont donc pas connus : remplacer `(Show; fail 1)` par `(match goal with H : _ |- _ => idtac H end; fail 1)` ne suffit pas ; utiliser plutot `assert (HXf : ...). { try subst v. Show. Fail fail. }` (bloc `{ }`, `Show` au niveau des sentences) pour imprimer `Hnoflip`. Le cas « avec retournement » (Hflip) et le debut de la preuve passent. Rien de relance depuis.
