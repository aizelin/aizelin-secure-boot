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

## État (voir la fin du fichier pour la reprise)
Voir `## Reprise` ci-dessous.

---
**English.** Branch `jalon5`. Goal: an `ed25519_verify` in bedrock2 that computes exactly `Ed25519.verify` (RFC 8032, cofactored equation) over a contiguous `R ‖ A ‖ M` buffer and `S`. Steps: 5.1 `sc_check` (S < ℓ, via `sc_reduce` + `bytes_eq`; proved here), 5.2 `ge_peq` and `ge_dbl3`, 5.3 assembly and proof by composition of the milestone 2 and 4 specifications, 5.4 size measurement and cross tests on the compiled image; `Print Assumptions` on the final theorem. No `Admitted` is committed.

## Reprise
(à compléter en fin de session)
