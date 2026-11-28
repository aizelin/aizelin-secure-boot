# Passation AEAD (worktree chacha-cadrage-fa5946, branche claude/chacha-cadrage-fa5946)

Dernier commit : "AEAD : enc_range ..." (tout est commité). Rocq sur pc2 (~/chacha-j1, `/tmp/sync.sh <fichier>` copie spec+proofs et compile via cc.sh ; peut avoir disparu : refaire tar|ssh).

## Acquis (tous Qed, sans axiome)
AeadCode (xor_ok), AeadLists (mac_fold...), AeadMac (updpad_ok), AeadLens (lens_ok), AeadEnc (encrypt_ok), ChaChaLists (enc_len/enc_skip/enc_range/block_range...).

## Reste
1. `proofs/AeadSeal.v` : `seal_ok` admis ; la preuve couvre les 5 premiers appels (chacha20_block, clamp, from_bytes r, zero17, from_bytes acc), s'arrête à `Show. Admitted.`
   Suite : encrypt_ok (ks@ws+64), updpad_ok sur aad, updpad_ok sur ct (utiliser enc_range pour map unsigned (map of_Z H)=H), lens_ok, finish_ok (tag à out+len, clé @ws+16), puis lien final avec P.aead_seal via mac_fold, enc_*, clamp_val, tag_bytes. Passer Admitted -> Qed, `Print Assumptions` (attendu : closed).
2. Taille RV32IM : compiler les fonctions AEAD (+ chacha20_block/quarter) comme Poly1305Size.v ; rapporter instr/octets/pile.
3. Rejeu des vecteurs §2.8.2 sur l'image RV32IM (aujourd'hui seulement en spec, TestPoly1305.v).
4. scripts/build-chacha.sh : ajouter AeadCode AeadLists AeadMac AeadLens AeadEnc ChaChaLists AeadSeal (+ taille) dans la compilation ET dans le `cp` ; relancer le rejeu complet sur pc2 (nohup, log ~/chw/buildN.log).
5. Docs (jalons 5/6 FR+EN, "état seulement"), commit par étape, rapport <=10 lignes avec axiomes.

## Pièges
- Ne JAMAIS laisser le noyau/unifieur comparer `A.chacha20_block` déplié (Nat.iter 10 double_round) : ça boucle. Contournement : lemme `block_form` (exists ss st, ... combine ss st) puis rewrite.
- Ltac Section-local, Z_scope vs nat.
- Contraintes : rester dans le worktree, pas toucher jalon4, ne tuer que ses propres PIDs sur pc2, e-mail noreply 281711080+kovarci@users.noreply.github.com, trailer Co-Authored-By: Claude Sonnet 5.5.

6. Aussi demandé par le pair : `aead_open` (déchiffrement + vérification du tag en temps constant) après `seal_ok`.
