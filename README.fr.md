<div align="center">

# aizelin-secure-boot

**Français** · [English](README.md)

**Vérification de signature Ed25519, SHA-512 et ChaCha20-Poly1305, écrits en bedrock2 pour RV32IM<br/>et démontrés en Rocq contre des spécifications des normes.**

![RISC-V RV32IM](https://img.shields.io/badge/RISC--V-RV32IM-283272)
![Rocq 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
[![Licence : Apache-2.0](https://img.shields.io/badge/licence-Apache--2.0-blue)](LICENSE)
[![CI : spec](https://github.com/aizelin/aizelin-secure-boot/actions/workflows/spec.yml/badge.svg)](https://github.com/aizelin/aizelin-secure-boot/actions/workflows/spec.yml)

[Jalons](#jalons) · [Compilation](#compilation) · [Reste](#reste) · [Signaler, citer](#signaler-citer) · [Licence](#licence)

</div>

---

Projet 6 d'Aizelin : démarrage sécurisé Ed25519. Cadrage : [`docs/secure-boot-bedrock2-cadrage.md`](https://github.com/aizelin/aizelin/blob/main/docs/secure-boot-bedrock2-cadrage.md) (dépôt Aizelin).

## En un coup d'œil

| | |
|---|---|
| **Ce que c'est** | SHA-512, vérification de signature Ed25519 (RFC 8032 §5.1.7) et ChaCha20-Poly1305 (RFC 8439) en bedrock2 pour RV32IM, avec leurs spécifications et leurs preuves en Rocq |
| **Ce qui est démontré** | Le code de chaque jalon contre sa spécification Rocq, sans axiome (`Print Assumptions` : « Closed under the global context » ; une exception, voir l'avertissement ci-dessous) : `sha512`, le corps GF(2^255-19), les points d'Edwards, `ed25519_verify` complet (`ed25519_verify_closed`, sur une table concrète de fonctions, sans hypothèse d'appelé), `aead_seal` et `aead_open` |
| **Ce qui est supposé** | Écrit ci-dessous : deux axiomes pour les théorèmes `Boot0*`, et les hypothèses du théorème `sha512` (constantes K en mémoire, tampons disjoints) |
| **Ce qui reste** | Jalons 6–8 : étage 0, composition avec `KReset.system_from_reset`, co-simulation ([Reste](#reste)) |
| **Aussi testé** | Des vecteurs de test (RFC 8032 et autres) rejoués sur l'image RV32IM compilée contre la spécification (comptes dans les sections de jalons) |
| **Compiler** | WSL, switch opam `riscv-verified` (Rocq 9.2.0) : `bash scripts/build.sh` ([Compilation](#compilation)) |
| **Licence** | [Apache License 2.0](LICENSE) |

> [!WARNING]
> Une exception à « aucun axiome » : les théorèmes `Boot0*` du jalon 5 (enchaînement du premier étage) dépendent de `functional_extensionality_dep` et de `propositional_extensionality`, hérités de riscv-coq.

## Jalons

| Jalon | Contenu |
|---|---|
| 0–1 | Spécifications `spec/Sha512.v` et `spec/Ed25519.v`, vérifiées par calcul (`vm_compute`) |
| 2 | SHA-512 en bedrock2 : `compress` et `sha512` complet |
| 3 | Corps GF(2^255-19) (sortie de fiat-crypto), relié à `spec/Ed25519.v` |
| 4 | Points d'Edwards, décodage de points, réduction mod ℓ |
| 5 | `ed25519_verify` complet, démontré contre `Ed25519.verify` et sur une table concrète de fonctions |
| ChaCha20-Poly1305 | `aead_seal` et `aead_open` (RFC 8439) |
| 6–8 | Reste ([Reste](#reste)) |

Chaque jalon s'ouvre d'un clic.

<details>
<summary>Jalons 0–1 : spécifications et tests par calcul</summary>

- `spec/Sha512.v` : SHA-512 (FIPS 180-4), constantes calculées depuis leur définition, exécutable par `vm_compute`.
- `spec/Ed25519.v` : Ed25519 (RFC 8032 §5.1) : clé publique, signature, `verify` (avec cofacteur) et `verify_strict` (sans).
- `spec/TestSha512.v` : « abc », message vide, message de 896 bits, constantes `H0` et `K`.
- `spec/TestEd25519.v` : RFC 8032 §7.1 (TEST 1, 2, 3, SHA(abc)) : clé publique, signature et `verify` ; point de base ; refus (message, R, S, clé, S ≥ ℓ, S + ℓ, longueur).
- Aucun axiome : pas de preuve, uniquement des calculs `vm_compute`.

</details>

<details>
<summary>Jalon 2 : SHA-512 en bedrock2 (RV32IM)</summary>

- `src/verify/Sha512Code.v` : `compress` (un bloc), `sha512` (remplissage, blocs, sortie) et leurs pas (`add64`, Σ/σ, `round_step`, `sched_step`…). Mots de 64 bits = paires (haut, bas) de mots de 32 bits ; boucles dont le corps est un appel de fonction.
- Prouvé (Qed, `Print Assumptions` : « Closed under the global context », aucun axiome), sémantique à fuites de bedrock2 (celle du noyau) : somme 64 bits, Σ0, Σ1, σ0, σ1 (`proofs/Sha512Prims.v`, `Sha512Bits.v`), `be32` (`Sha512Block.v`), `blk_step`, `sched_step`, `round_step`, `copy_step`, `fold_step` (`Sha512Steps/Sched/Round/Fold.v`) et **`compress`** (`Sha512Compress.v`) : `vals hs' = Sha512.compress (vals hs) (octets du bloc)` pour les constantes K en mémoire (`vals ks = Sha512.K`), règle de boucle à compteur dans `Sha512Loop.v`.
- Aussi prouvés : `put_be32`, `pad_step`, `copy_out` (`Sha512Tail.v`) et **`sha512`** complet (`Sha512Main.v`) : pour un message de `len` octets en mémoire (`len` < 2^32), les 64 octets écrits sont `Sha512.sha512` de ce message ; remplissage et blocs de `spec/Sha512.v` rapprochés dans `Sha512Pad.v` (`foldc`, `Tail`). Hypothèses : K en mémoire (`vals ks = Sha512.K`), tampons disjoints et de tailles données (640 + 64 + 64 + 256 octets). Test : `bash tools/sha512-test/run.sh` exécute le C engendré (`src/verify/sha512.gen.c`) en RV32IM sous QEMU sur 304 messages (0–300, 1 000, 4 096, un million de `a`) contre `hashlib` : identiques.
- Taille compilée par le compilateur prouvé (`proofs/Sha512Size.v`) : 1 119 instructions = **4 476 octets** pour tout le code (`sha512` + `compress` + pas), plus 640 octets de constantes K (données lues à `kp`), contre 4 Kio visés ; pile requise 69 mots ; tampons de l'appelant : 640 + 64 + 64 + 256 octets.
- Compilation : `B=<dossier d'un bedrock2 déjà construit> bash scripts/build-sha512.sh` (sans `B` la commande échoue). Dans un clone neuf, `bash scripts/build-j4.sh` recompile de toute façon les fichiers SHA-512.

</details>

<details>
<summary>Jalon 3 : corps GF(2^255-19)</summary>

Arithmétique du corps en bedrock2 (32 bits, RV32IM), sortie de [fiat-crypto](https://github.com/mit-plv/fiat-crypto) (licences MIT, Apache 2.0, BSD-1 ; commit dans `env/versions.env`), reliée à `spec/Ed25519.v` : `add`, `sub`, `mul`, `square`, `carry_add`, `carry_sub`, `from_bytes`, `to_bytes`, `inv` ; neuf théorèmes sans aucun axiome (`proofs/Field25519*.v`) ; code RV32IM : 18 600 octets ; 1 152 contrôles sur des valeurs de la RFC 8032 rejoués sur l'image compilée, 0 échec. Détail, limites et reproduction (`scripts/build-field.sh`) : [docs/field25519.md](docs/field25519.md).

</details>

<details>
<summary>Jalon 4 : points d'Edwards, décodage, réduction mod ℓ</summary>

En bedrock2 (32 bits, RV32IM), reliés à `spec/Ed25519.v` : addition et doublement de points, multiplication scalaire `ge_smul`, décodage d'ordonnée `ge_decode_y`, abscisse `ge_recover_x`, décodage `ge_decode`, réduction modulo ℓ `sc_reduce` (`proofs/Ed25519*.v`, `proofs/Sc25519.v`), tous démontrés (`ge_recover_x_ok`, `ge_decode_ok`, `ge_smul_ok`), sans `Admitted` ni axiome. Un seul arbre bedrock2 (celui de fiat-crypto) pour SHA-512, le corps et Ed25519 : `scripts/build-j4.sh`. Code RV32IM de l'ensemble : 7 282 instructions = 29 128 octets (SHA-512 4 476, corps 19 248, jalon 4 5 404), pile 348 mots ; 153 contrôles de vecteurs rejoués sur l'image compilée (`tools/ed25519/run-tests.sh`), 0 échec ; `ge_decode` ≈ 1,45 M instructions, `ge_smul` ≈ 8,1 M. État exact, correctifs et pièges : [docs/jalon4-etat.md](docs/jalon4-etat.md).

</details>

<details>
<summary>Jalon 5 : `verify` complet</summary>

`ed25519_verify(pbuf, len, pS, pC, pW)` en bedrock2 (RFC 8032 §5.1.7, équation avec cofacteur, tampon `R ‖ A ‖ M`) : contrôle S < ℓ (`sc_check`), décodage de A et R, SHA-512 puis réduction mod ℓ, deux multiplications scalaires, trois doublements de chaque côté, égalité projective. Démontré contre `Ed25519.verify` (`ed25519_verify_correct`), puis sur une table concrète de 55 fonctions **sans aucune hypothèse d'appelé** (`ed25519_verify_closed`, `proofs/Ed25519Closed.v`), sans `Admitted` ni axiome (`Print Assumptions` : « Closed under the global context »). Les théorèmes `Boot0*` de ce jalon (enchaînement du premier étage) dépendent en revanche de `functional_extensionality_dep` et de `propositional_extensionality`, hérités de riscv-coq. Code RV32IM de la table : 7 323 instructions = 29 292 octets (jalon 6a : −467 instructions = −1 868 octets de code mort, `fe25519_carry_add` et `fe25519_carry_sub` ; 7 790 et 31 160 au jalon 5), pile 382 mots, détail par fonction dans [docs/taille.md](docs/taille.md) et [docs/taille-j5.md](docs/taille-j5.md). Tests croisés : 760 vecteurs (RFC 8032, signatures corrompues sur le message, R, S dont S ≥ ℓ, la clé ; points d'ordre faible) rejoués sur l'image compilée contre `Ed25519.verify` extraite en OCaml (`tools/ed25519/run-tests-j5.sh`), 0 écart, mémoire et pile conformes ; 9,0 à 17,9 M d'instructions par vérification. État, méthode et pièges : [docs/jalon5-plan.md](docs/jalon5-plan.md).

</details>

<details>
<summary>ChaCha20-Poly1305 (RFC 8439)</summary>

`aead_seal` et `aead_open` en bedrock2 (RV32IM), prouvés contre `spec/Poly1305.v` (`seal_ok`, `open_ok`, sans axiome) ; l'ouverture compare les tags sans branche sur les données et ne déchiffre que si le tag est valide. Code RV32IM : 9 792 octets, pile 128 mots ; 475 vecteurs de scellement et 2 286 d'ouverture rejoués sur l'image, 0 écart. Détail et reproduction (`scripts/build-chacha.sh`) : [docs/chacha-cadrage.md](docs/chacha-cadrage.md).

</details>

## Compilation

Dans WSL, switch opam `riscv-verified` (Rocq 9.2.0) : `bash scripts/build.sh` (sous `scripts/rocq-guard.py`).

## Reste

> [!NOTE]
> Jalons 0–5 clos. Reste : jalons 6–8 : étage 0, composition avec `KReset.system_from_reset`, co-simulation.

Hors build par défaut (`bash scripts/build-long.sh`) : un million de `a` (PASS, 68 min) et RFC 8032 TEST 1024 (clé publique, signature, `verify`, `verify_strict` : PASS ; données dans `spec/vectors/`).

Jalon 0 : `AIZELIN_TAG` (v0.5-t9-abi), `env/versions.env`, `deps/README.md` (sous-modules non ajoutés), `.github/workflows/spec.yml` (CI : exécute `scripts/build.sh` dans le conteneur Rocq de la CI de bedrock2), mesure de taille : [docs/taille.md](docs/taille.md) (≈ 8,3 Kio en RV32IM).

## Signaler, citer

Une hypothèse oubliée, une phrase plus forte que la preuve, un lien cassé : ouvrir une *issue* avec le modèle « Gap or error » (écart ou erreur ; en français ou en anglais). Un défaut dans une preuve ou dans le code engendré : d'abord en privé, voir [SECURITY.fr.md](SECURITY.fr.md). Citer : [CITATION.cff](CITATION.cff).

## Licence

[Apache License 2.0](LICENSE) : usage libre, y compris commercial ; licence de brevets incluse.

> [!NOTE]
> CompCert reste sous sa propre licence (INRIA : usage non commercial ; usage commercial : licence AbsInt) ; il n'est ni inclus ni redistribué ici (sous-module : simple pointeur de commit).
