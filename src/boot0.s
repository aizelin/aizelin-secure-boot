# boot0 : étage 0 du démarrage sécurisé (jalon 6a). RV32IM, adresses du plan mémoire de proofs/BootPlan.v.
# Accroché à boot.s : le `mret` de boot.s (0x58) devient `jal x0, boot0` ; boot0 finit par ce même `mret`.
# Source de référence lisible ; le programme prouvé est proofs/Boot0.v (liste d'instructions riscv-coq). Les deux sont
# recoupés par scripts/boot0-check.sh (assembleur GNU contre Encode.encode).
# Symboles (donnés par --defsym / l'éditeur de liens, valeurs de BootPlan.v) :
#   PW=0x4000 PS=0x4D00 PBUF=0x4D20 SP0=0x8000 CST KC CRED TAB VERIFY
        .text
        .globl  boot0
boot0:
        lui     sp, 8                   # sp = 0x8000 (SP0)
        # K (640 octets) -> pW + 1968
        lui     t0, %hi(KC)
        addi    t0, t0, %lo(KC)
        lui     t1, 4                   # pW = 0x4000
        addi    t1, t1, 1968
        addi    t2, t1, 640
1:      lw      t3, 0(t0)
        sw      t3, 0(t1)
        addi    t0, t0, 4
        addi    t1, t1, 4
        bne     t1, t2, 1b
        # R || A (64 octets) -> tampon
        lui     t0, %hi(CRED)
        addi    t0, t0, %lo(CRED)
        lui     t1, %hi(PBUF)
        addi    t1, t1, %lo(PBUF)
        addi    t2, t1, 64
2:      lw      t3, 0(t0)
        sw      t3, 0(t1)
        addi    t0, t0, 4
        addi    t1, t1, 4
        bne     t1, t2, 2b
        # S (32 octets, t0 = CRED + 64) -> pS
        lui     t5, %hi(PS)
        addi    t5, t5, %lo(PS)
        addi    t6, t5, 32
3:      lw      t3, 0(t0)
        sw      t3, 0(t5)
        addi    t0, t0, 4
        addi    t5, t5, 4
        bne     t5, t6, 3b
        # table des segments (4 + 8n octets) -> tampon, à la suite de R || A
        lui     t0, %hi(TAB)
        addi    t0, t0, %lo(TAB)
        lw      t4, 0(t0)               # n
        slli    t2, t4, 3
        addi    t2, t2, 4
        add     t2, t2, t0              # fin de la table
4:      lw      t3, 0(t0)
        sw      t3, 0(t1)
        addi    t0, t0, 4
        addi    t1, t1, 4
        bne     t0, t2, 4b
        # octets des segments, dans l'ordre de la table
        lui     t0, %hi(TAB+4)
        addi    t0, t0, %lo(TAB+4)
5:      lw      t3, 0(t0)               # début du segment
        lw      t5, 4(t0)               # longueur
        add     t5, t3, t5              # fin
6:      lw      t6, 0(t3)
        sw      t6, 0(t1)
        addi    t3, t3, 4
        addi    t1, t1, 4
        bne     t3, t5, 6b
        addi    t0, t0, 8
        bne     t0, t2, 5b
        # ed25519_verify(pbuf, len, pS, pC, pW)
        lui     a0, %hi(PBUF)
        addi    a0, a0, %lo(PBUF)
        sub     a1, t1, a0              # len = 64 + |M|
        lui     a2, %hi(PS)
        addi    a2, a2, %lo(PS)
        lui     a3, %hi(CST)
        addi    a3, a3, %lo(CST)
        lui     a4, 4                   # pW = 0x4000
        jal     ra, VERIFY
        addi    t0, zero, 1
        bne     a0, t0, spin
        mret                            # seul point de sortie : verify a rendu 1
spin:   jal     zero, spin
