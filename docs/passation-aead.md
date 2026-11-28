# Passation AEAD (worktree chacha-cadrage-fa5946, branche claude/chacha-cadrage-fa5946)

## État
- `seal_ok` (AeadSeal.v) et `open_ok` (AeadOpen.v) en `Qed`, `Print Assumptions` : closed under the global context. `p1305_ctcmp` : `ctcmp_ok` (AeadCmp.v), même résultat.
- `aead_open(out, key, nonce, aad, alen, ct, len, ws)` : 8 arguments (limite du compilateur) ; le tag reçu est à `ct+len` ; `ws` : 272 octets (tag recalculé en `ws+256`). Retourne 1 (clair dans `out`) ou 0 (`out` inchangé).
- RV32IM (`proofs/AeadSize.v`) : 2 448 instructions (9 792 octets), pile 128 mots.
- Rejeu (`tools/aead/run-tests.sh`) : scellement 475 vecteurs, ouverture 2 286 vecteurs (1 811 rejets), 0 écart.
- `scripts/build-chacha.sh` : AeadCmp, AeadOpen et le rejeu d'ouverture inclus ; exécution complète en clone neuf sur pc2 (2026-11-28) : tous les `Print Assumptions` fermés, 475 + 2 286 vecteurs, 0 écart.

## Limites
- Le temps constant n'est pas un énoncé du théorème (pas de branche ni d'adresse dépendant du tag dans le code, mais non prouvé).
- Longueurs bornées à 10^6 octets (hypothèses de `seal_ok`/`open_ok`).

## Pièges
- Ne JAMAIS laisser le noyau/unifieur comparer `A.chacha20_block` déplié : lemme `block_form` puis rewrite.
- bedrock2 : 8 arguments au plus par fonction.
- `ecancel_assumption` choisit n'importe quelle hypothèse mémoire du même état : ne pas garder deux copies (`pose proof` + original) d'une hypothèse sur la même mémoire.
- Rocq sur pc2 : `~/chacha-j1/cc.sh proofs/F.v` (copie des fichiers par scp) ; reproduction complète : `~/chacha-final`, journal `~/chw/buildN-open.log`.
- Contraintes : aucun push ; e-mail noreply 281711080+kovarci@users.noreply.github.com ; trailer Co-Authored-By: Claude Sonnet 5.5.
