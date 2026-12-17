# ChaCha20-Poly1305 (RFC 8439) prouvé en bedrock2 pour RV32IM : cadrage

## Périmètre
Chiffrement authentifié `AEAD_CHACHA20_POLY1305` (RFC 8439 §2.8) : clé 32 octets, nonce 12 octets, AAD et message de longueur
quelconque, tag 16 octets. Un programme bedrock2 compilé en RV32IM, prouvé conforme à une spécification Rocq (`spec/`), avec les
mêmes conventions que les jalons 2 et 3 : spécification en listes de `Z`, vecteurs rejoués par `vm_compute`, `Print Assumptions`
sans axiome, image RV32IM mesurée.

## Spécification Rocq
- `spec/ChaCha20.v` (jalon 0, fait) : ronde quart, double ronde, bloc de 64 octets, chiffrement par flux, mots en `Z` modulo 2^32.
- `spec/TestChaCha20.v` : trois vecteurs du RFC, passent par `vm_compute` (Rocq 9.2.0) :
  - §2.1.1 ronde quart (`11111111 01020304 9b8d6f43 01234567` → `ea2a92f4 cb1cf8ce 4581472e 5881c4bb`) ;
  - §2.3.2 bloc (clé `00..1f`, nonce `000000090000004a00000000`, compteur 1) ;
  - §2.4.2 chiffrement du texte « Ladies and Gentlemen… » (114 octets) ; plus l'involution sur un préfixe.
- À écrire (jalon 1) : `spec/Poly1305.v` (clampage de `r`, boucle `acc = (acc + bloc‖0x01) * r mod 2^130-5`, tag = `acc + s mod 2^128`),
  `spec/ChaChaPoly.v` (clé à usage unique = bloc de compteur 0, remplissage à 16, longueurs en 8 octets petit-boutistes,
  déchiffrement = recalcul du tag puis égalité). Vecteurs à rejouer : §2.5.2 (Poly1305, message « Cryptographic Forum Research
  Group », tag `a8061dc1305136c6c22b8baf0c0127a9`), §2.6.2 (clé à usage unique), §2.8.2 (AEAD), annexe A.5 (déchiffrement).
- Propriété de sécurité exprimée dans la spécification : `open (seal …) = Some m` et `open` renvoie `None` si le tag diffère
  (l'égalité des tags est exigée sur les 16 octets).

## Voie de preuve
Constat sur l'arbre fiat-crypto épinglé (`f7f2d53`, déjà utilisé au jalon 3, sur la machine de build `~/ext/dl/fiat-crypto`) :

| Brique | Présent dans `src/Bedrock/End2End` | État |
|---|---|---|
| Bloc ChaCha20 en bedrock2 | `RupicolaCrypto/ChaCha20.v` (1 933 lignes, `chacha20_block_body_correct`, `Print Assumptions` en commentaire) | prouvé contre `RupicolaCrypto/Spec.v` ; compilé (1 min 42 s), `Print Assumptions` : closed under the global context ; compteur figé à 0 |
| Spécification ChaCha20-Poly1305 | `RupicolaCrypto/Spec.v` (`chacha20poly1305_aead_encrypt`) | spécification seule ; l'équivalence de `poly1305` avec la forme en `Z` est notée TODO dans le fichier |
| Corps 2^130-5 en bedrock2 | `Poly1305/Field1305.v` (`fe1305_` : from/to_bytes, add, sub, mul, square, carry) | opérations du corps prouvées (5 mots de 32 bits) ; compilé, `Print Assumptions` de from_bytes, to_bytes, mul, carry_add : closed under the global context |
| Boucle Poly1305, AEAD complet | absents | à faire |

Voie retenue :
1. Réutiliser l'arbre fiat : compiler `Field1305.v` et `RupicolaCrypto/ChaCha20.v` avec les révisions épinglées (`env/versions.env`),
   puis relier leurs spécifications à `spec/` comme `proofs/Field25519Bridge.v` le fait pour le corps 25519.
2. Poly1305 : écrire la boucle en bedrock2 au-dessus de `fe1305_*` (lecture de 16 octets, ajout du bit 2^128, multiplication par `r`,
   propagation de retenue), la prouver contre `spec/Poly1305.v` ; réduction finale par `fe1305_to_bytes`, puis addition de `s` modulo 2^128.
3. AEAD : programme qui enchaîne bloc 0, chiffrement, Poly1305 sur `AAD‖pad‖C‖pad‖longueurs`, comparaison de tags sans branche
   dépendant des données ; preuve par composition des deux spécifications.
4. Compilation RV32IM et rejeu des vecteurs sur l'image avec l'interpréteur de test du jalon 3.

## Jalons chiffrés (jours de travail)
| Jalon | Contenu | Jours |
|---|---|---|
| 0 | `spec/ChaCha20.v` + 3 vecteurs | fait |
| 1a | `spec/Poly1305.v` (Poly1305 + AEAD seal/open), vecteurs §2.5.2, §2.8.2, tag altéré rejeté | fait |
| 1b | compilation de `RupicolaCrypto/ChaCha20.v` dans notre arbre ; compteur en argument (`tools/patch_chacha20_ctr.py`) ; `Print Assumptions` : closed | fait |
| 1c | ponts `proofs/ChaChaBridge.v` (bloc, tout compteur 32 bits), `proofs/ChaChaMain.v` (théorème bedrock2 `chacha20_block_aizelin`), `proofs/Poly1305Bridge.v` (`spec/Poly1305.v` = `poly1305` de fiat) : closed | fait ; flux multi-blocs : `proofs/ChaChaLists.v`, `AeadEnc.v` |
| 4 | boucle Poly1305 bedrock2 et preuve : `proofs/Poly1305Code.v` (`p1305_zero17`, `p1305_load_block`, `p1305_step`, `p1305_blocks`, `p1305_clamp`, `p1305_finish`, `p1305`), théorème `poly1305_full` contre `spec/Poly1305.v`, closed under the global context ; corps 2^130-5 générique en `ext_spec` (`tools/gen_field1305.py`) | fait |
| 5 | AEAD : `aead_seal` (bloc 0, chiffrement par blocs de 64 octets, MAC sur `AAD‖pad‖C‖pad‖longueurs`) : `proofs/AeadCode.v`, `AeadLists.v`, `AeadMac.v`, `AeadLens.v`, `AeadEnc.v`, `AeadSeal.v` (`seal_ok` contre `P.aead_seal`), closed under the global context | scellement et ouverture faits : `aead_open` (tag recalculé, comparaison sans branche sur les données par `p1305_ctcmp` de `AeadCmp.v`, déchiffrement seulement si égal, sortie inchangée sinon), `open_ok` dans `AeadOpen.v` : théorème `open_ok` en `Qed`, closed under the global context ; le temps constant reste hors du théorème (aucune branche ni adresse ne dépend du tag, mais ce n'est pas énoncé) |
| 6 | RV32IM : compilation, taille, vecteurs sur l'image, script de reproduction | fait pour le scellement : Poly1305 seul (`proofs/Poly1305Size.v`) 1 522 instructions (6 088 octets), pile 104 mots ; `proofs/AeadSize.v` compile `aead_seal`, `aead_open` et leurs sous-fonctions (bloc ChaCha20, Poly1305) en 2 448 instructions (9 792 octets), pile 128 mots (`aead_open` compris) ; `tools/aead/run-tests.sh` rejoue sur cette image le vecteur §2.8.2 et 474 tirages (références `cryptography`) : 475 vecteurs, 0 écart pour le scellement ; ouverture : 2 286 vecteurs (RFC 8439 2.8.2, tirages valides, tag/chiffré/AAD/clé altérés : 1 811 rejets, sortie inchangée), 0 écart ; `scripts/build-chacha.sh` rejoue le tout |
| 7 | docs FR/EN, README | 1 |
| | Total | 22–30 |

## Risques
- `RupicolaCrypto/ChaCha20.v` dépend de Rupicola et d'une sémantique FE310 (`FE310CSemantics`) : il peut ne pas compiler tel quel
  avec nos révisions, ou prouver pour un autre modèle mémoire que celui du jalon 3 (gain du jalon 2 réduit si réécriture : +5 à 8 j).
- Le bit 2^128 de chaque bloc : `fe1305_from_bytes` lit 17 octets, pas 16 ; adaptation à prouver (jalon 4, risque principal).
- Entrées de longueur quelconque : la boucle sur les blocs partiels (dernier bloc < 16 ou < 64 octets) double les cas de preuve.
- Comparaison de tags : bedrock2 prouve l'absence de branche sur les données seulement si la preuve la formule ; le temps constant
  n'est pas une propriété du théorème de correction fonctionnelle. À énoncer séparément ou à documenter comme hors périmètre.
- Taille de pile et de code : à mesurer au jalon 6 (le corps 2^130-5 est plus petit que 25519).
- Rocq : builds lourds sur la machine de build (`-j2`, `rocq-guard.py`) ; un fichier de 2 000 lignes de Rupicola peut dépasser le plafond mémoire.

## État de l'art
- **HACL\*** (F\*/Low\*) : ChaCha20, Poly1305 et AEAD vérifiés en sûreté mémoire, correction fonctionnelle et indépendance aux secrets,
  extraits en C ; versions vectorisées. Chaîne de confiance : F\*, KaRaMeL, puis un compilateur C non vérifié.
- **EverCrypt/Vale** : ChaCha20-Poly1305 en assembleur vérifié (x64) via Vale.
- **fiat-crypto** : arithmétique modulaire générée et prouvée, dont 2^130-5 ; dans le commit épinglé, bloc ChaCha20 prouvé en bedrock2
  via Rupicola, mais sans boucle Poly1305 ni AEAD prouvés.
- **Jasmin/libjade** (EasyCrypt) : ChaCha20-Poly1305 avec preuves de correction et de temps constant, cible x86-64.
- Apport visé ici : l'AEAD complet prouvé jusqu'à une image RV32IM, avec un processeur lui aussi prouvé (pile Aizelin), sans compilateur C.
  Aucune comparaison de performance n'est revendiquée.
