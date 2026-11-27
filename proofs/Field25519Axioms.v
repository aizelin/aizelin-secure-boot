(** Jalon 3 : axiomes des théorèmes du corps (voir README, section Corps GF(2^255-19)). *)
From AizelinSBProofs Require Import Field25519Bridge Field25519Codec.
Print Assumptions fe25519_add_Z.
Print Assumptions fe25519_sub_Z.
Print Assumptions fe25519_mul_Z.
Print Assumptions fe25519_square_Z.
Print Assumptions fe25519_carry_add_Z.
Print Assumptions fe25519_carry_sub_Z.
Print Assumptions fe25519_from_bytes_Z.
Print Assumptions fe25519_to_bytes_Z.
Print Assumptions fe25519_inv_Z.
