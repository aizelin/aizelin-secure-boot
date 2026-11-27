(** Axiomes des théorèmes de correction de SHA-512 (voir scripts/build-sha512.sh). *)
From AizelinSB Require Import Sha512Compress Sha512Steps Sha512Sched Sha512Round Sha512Fold Sha512Block Sha512Prims.
Print Assumptions Sha512Compress.compress_ok.
Print Assumptions Sha512Round.round_step_ok.
Print Assumptions Sha512Sched.sched_step_ok.
Print Assumptions Sha512Steps.blk_step_ok.
Print Assumptions Sha512Fold.fold_step_ok.
Print Assumptions Sha512Fold.copy_step_ok.
Print Assumptions Sha512Block.be32_ok.
Print Assumptions Sha512Prims.bsig0_ok.
From AizelinSB Require Import Sha512Main Sha512Tail Sha512Pad.
Print Assumptions Sha512Main.sha512_ok.
Print Assumptions Sha512Tail.pad_step_ok.
Print Assumptions Sha512Tail.copy_out_ok.
Print Assumptions Sha512Tail.put_be32_ok.
