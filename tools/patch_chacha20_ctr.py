import sys,re
src=open(sys.argv[1]).read()
def rep(old,new,count=None):
    global src
    n=src.count(old)
    if n==0: sys.exit("absent: "+old)
    if count is not None and n!=count: sys.exit("count %d != %d: %s"%(n,count,old))
    src=src.replace(old,new)
rep("Definition chacha20_block' (*256bit*)key (*32bit+96bit*)nonce :=","Definition chacha20_block' (*256bit*)key (ctr : word) (*32bit+96bit*)nonce :=",1)
rep("++ (bits.of_Z _ 0)::(map le_combine (chunk 4 nonce))","++ ctr::(map le_combine (chunk 4 nonce))",2)
rep('fnspec! "chacha20_block" out key nonce / (pt k n : list Byte.byte)','fnspec! "chacha20_block" out key ctr nonce / (pt k n : list Byte.byte)',1)
rep("ct = Spec.chacha20_block k (le_split 4 (bits.of_Z _ 0) ++ n) }","ct = Spec.chacha20_block k (le_split 4 ctr ++ n) }",1)
rep("""Lemma chacha20_block_ok key nonce
    : length key""","""Lemma chacha20_block_ok key ctr nonce
    : length key""",1)
rep("Spec.chacha20_block key ((le_split 4 (bits.of_Z _ 0))++nonce) = chacha20_block' key nonce.","Spec.chacha20_block key ((le_split 4 ctr)++nonce) = chacha20_block' key ctr nonce.",1)
rep("change (le_combine (LittleEndianList.le_split 4 (Zmod.unsigned (bits.of_Z _ 0)))) with (bits.of_Z 32 0).","rewrite le_combine_split_word.",1)
rep("++ bits.of_Z _ 0 :: map le_combine (chunk 4 nonce)))","++ ctr :: map le_combine (chunk 4 nonce)))",1)
rep('(defn! "chacha20_block" ("st", "key", "nonce") { chacha20_block },','(defn! "chacha20_block" ("st", "key", "ctr", "nonce") { chacha20_block },',1)
rep("replace (pred _) with (pred (Spec.chacha20_block k (le_split 4 (bits.of_Z _ 0) ++ n))) by reflexivity.","replace (pred _) with (pred (Spec.chacha20_block k (le_split 4 ctr ++ n))) by reflexivity.",1)
# lemma insertion before chacha20_block_ok section: put right after 'Definition le_split n (l : word)'
rep("Definition le_split n (l : word) := le_split n (Zmod.unsigned l).","""Definition le_split n (l : word) := le_split n (Zmod.unsigned l).

  Lemma le_combine_split_word (ctr : word) :
    le_combine (LittleEndianList.le_split 4 (Zmod.unsigned ctr)) = ctr.
  Proof.
    unfold le_combine. rewrite LittleEndianList.le_combine_split.
    rewrite Z.mod_small by (pose proof (Zmod.unsigned_range ctr); cbn in *; lia).
    apply Zmod.of_Z_unsigned.
  Qed.""",1)

rep("""    repeat (f_equal;[]).
    reflexivity.
  }
""","""    repeat (f_equal;[]).
    rewrite chunk_app_chunk by first [lia | apply LittleEndianList.length_le_split].
    cbn [map]. f_equal. exact (le_combine_split_word ctr).
  }
""",1)

src += "\nPrint Assumptions chacha20_block_body_correct.\n"
open(sys.argv[2],'w').write(src)
