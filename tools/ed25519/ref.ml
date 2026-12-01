(* Jalon 5 : engendre tools/ed25519/vecteurs-j5.txt. Les resultats attendus sont ceux de Ed25519.verify (specification Rocq,
   spec/Ed25519.v, extraite dans ed25519_ref.ml par ExtractRef.v) ; les signatures valides viennent de Ed25519.sign.
   Usage : ref msg1024.hex > vecteurs-j5.txt   (resume sur la sortie d'erreur). Deterministe (graine fixe). *)
module Z = Big_int_Z
module R = Ed25519_ref

let zi = Z.big_int_of_int
let ii = Z.int_of_big_int

(* octets : int array <-> liste de Z <-> hexa *)
let clean s = String.concat "" (String.split_on_char ' ' (String.concat "" (String.split_on_char '\n' (String.concat "" (String.split_on_char '\r' s)))))
let of_hex s = let s = clean s in Array.init (String.length s / 2) (fun i -> int_of_string ("0x" ^ String.sub s (2 * i) 2))
let to_hex a = String.concat "" (Array.to_list (Array.map (Printf.sprintf "%02x") a))
let zl a = Array.to_list (Array.map zi a)
let of_zl l = Array.of_list (List.map ii l)

let le32 z = Array.init 32 (fun i -> ii (Z.and_big_int (Z.shift_right_big_int z (8 * i)) (zi 255)))
let of_le a = Array.fold_right (fun b acc -> Z.add_big_int (zi b) (Z.mult_int_big_int 256 acc)) a Z.zero_big_int
let l_z = R.l
let be64 z = String.concat "" (List.init 8 (fun i -> Printf.sprintf "%02x" (ii (Z.and_big_int (Z.shift_right_big_int z (8 * (7 - i))) (zi 255)))))
let two256 = Z.power_int_positive_int 2 256

let verify pk msg sg = R.verify (zl pk) (zl msg) (zl sg)
let sign sk msg = of_zl (R.sign (zl sk) (zl msg))
let pubkey sk = of_zl (R.public_key (zl sk))

(* generateur pseudo-aleatoire xorshift32 *)
let st = ref 0x9e3779b9
let rnd () =
  let x = !st in
  let x = x lxor ((x lsl 13) land 0xffffffff) in
  let x = x lxor (x lsr 17) in
  let x = x lxor ((x lsl 5) land 0xffffffff) in
  st := x; x
let rbytes n = Array.init n (fun _ -> (rnd () lsr 7) land 255)

let nv = ref 0 and nacc = ref 0
let emit label pk msg sg =
  assert (Array.length pk = 32 && Array.length sg = 64);
  let e = verify pk msg sg in
  incr nv; if e then incr nacc;
  Printf.printf "V %d %s %s %s %s\n" (if e then 1 else 0) (to_hex pk) (if Array.length msg = 0 then "-" else to_hex msg) (to_hex sg) label

let flip a i bit = let b = Array.copy a in b.(i) <- b.(i) lxor (1 lsl bit); b
let setrange a off v = let b = Array.copy a in Array.blit v 0 b off (Array.length v); b
let sub a off len = Array.sub a off len

(* Signature avec S remplace par le scalaire s (32 octets) *)
let with_s sg s = setrange sg 32 s
let with_r sg r = setrange sg 0 r

let small_order = [
  "0100000000000000000000000000000000000000000000000000000000000000";   (* (0, 1) neutre *)
  "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f";   (* (0, -1), ordre 2 *)
  "0000000000000000000000000000000000000000000000000000000000000000";   (* y = 0, ordre 4 *)
  "0000000000000000000000000000000000000000000000000000000000000080";   (* y = 0, bit de signe *)
  "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05";   (* ordre 8 *)
  "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc85";
  "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a";
  "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac03fa" ]
let edge_enc = [
  "edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f";   (* y = p : non canonique *)
  "eeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f";   (* y = p + 1 *)
  "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f";   (* y = 2^255 - 1 *)
  "edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff";   (* y = p, signe 1 *)
  "0100000000000000000000000000000000000000000000000000000000000080";   (* y = 1, signe 1 : x = 0 refuse *)
  "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff";   (* y = p - 1, signe 1 : x = 0 refuse *)
  "0200000000000000000000000000000000000000000000000000000000000000";   (* y = 2 *)
  "0300000000000000000000000000000000000000000000000000000000000000";   (* y = 3 *)
  "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff" ]

let () =
  let msg1024 = of_hex (In_channel.with_open_bin Sys.argv.(1) In_channel.input_all) in
  assert (Array.length msg1024 = 1023);
  (* ---- en-tete : constantes ---- *)
  let (((bX, bY), bZ), bT) = R.b in
  Printf.printf "# Vecteurs j5 : attendu = Ed25519.verify (specification Rocq extraite en OCaml). Lignes : C d sqrt(-1) X Y Z T du point de base ; K (80 constantes SHA-512) ; V attendu pk msg sig etiquette\n";
  Printf.printf "C %s %s %s %s %s %s\n" (to_hex (le32 R.d)) (to_hex (le32 R.sqrt_m1)) (to_hex (le32 bX)) (to_hex (le32 bY)) (to_hex (le32 bZ)) (to_hex (le32 bT));
  Printf.printf "K %s\n" (String.concat " " (List.map be64 R.k));
  (* ---- RFC 8032 section 7.1 ---- *)
  let rfc = [
    ("rfc-test1", "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60", "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a", "",
     "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b");
    ("rfc-test2", "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb", "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c", "72",
     "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00");
    ("rfc-test3", "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7", "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025", "af82",
     "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a");
    ("rfc-sha-abc", "833fe62409237b9d62ec77587520911e9a759cec1d19755b7da901b96dca3d42", "ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf",
     "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f",
     "dc2a4459e7369633a52b1bf277839a00201009a3efbf3ecb69bea2186c26b58909351fc9ac90b3ecfdfbc7c66431e0303dca179c138ac17ad9bef1177331a704");
    ("rfc-test1024", "f5e5767cf153319517630f226876b86c8160cc583bc013744c6bf255f5cc0ee5", "278117fc144c72340f67d0f2316e8386ceffbf2b2428c9c51fef7c597f1d426e", to_hex msg1024,
     "0aab4c900501b3e24d7cdf4663326a3a87df5e4843b2cbdb67cbf6e460fec350aa5371b1508f9f4528ecea23c436d94b5e8fcd4f681e30a6ac00a9704a188a03") ] in
  let bases = ref [] in
  List.iter (fun (name, sk, pk, msg, sg) ->
      let sk = of_hex sk and pk = of_hex pk and msg = of_hex msg and sg = of_hex sg in
      (* controle de l'extraction : la cle publique et la signature de la RFC sont retrouvees par la specification *)
      if pubkey sk <> pk then (prerr_endline ("ECHEC extraction : cle publique " ^ name); exit 1);
      if sign sk msg <> sg then (prerr_endline ("ECHEC extraction : signature " ^ name); exit 1);
      bases := (name, pk, msg, sg) :: !bases) rfc;
  (* ---- signatures aleatoires : longueurs aux frontieres du bourrage de SHA-512 (len = 64 + |M|) ---- *)
  List.iter (fun n ->
      let sk = rbytes 32 and msg = rbytes n in
      let pk = pubkey sk in
      bases := (Printf.sprintf "rnd-m%d" n, pk, msg, sign sk msg) :: !bases)
    [ 0; 1; 7; 31; 47; 48; 49; 63; 64; 65; 111; 128; 200 ];
  let bases = List.rev !bases in
  (* ---- valides et mutations ---- *)
  let nb = List.length bases in
  List.iteri (fun bi (name, pk, msg, sg) ->
      let other_pk = let (_, pk, _, _) = List.nth bases ((bi + 1) mod nb) in pk in
      let lab s = name ^ "/" ^ s in
      let r = sub sg 0 32 and s = sub sg 32 32 in
      let sz = of_le s in
      emit (lab "valide") pk msg sg;
      let ml = Array.length msg in
      if ml > 0 then begin
        emit (lab "msg-bit0-premier") pk (flip msg 0 0) sg;
        emit (lab "msg-bit7-dernier") pk (flip msg (ml - 1) 7) sg;
        emit (lab "msg-tronque") pk (Array.sub msg 0 (ml - 1)) sg
      end;
      emit (lab "msg-prolonge") pk (Array.append msg [| 0 |]) sg;
      emit (lab "R-bit0") pk msg (flip sg 0 0);
      emit (lab "R-signe") pk msg (flip sg 31 7);
      emit (lab "R-bit3-octet15") pk msg (flip sg 15 3);
      emit (lab "R-neutre") pk msg (with_r sg (of_hex (List.hd small_order)));
      emit (lab "S-bit0") pk msg (flip sg 32 0);
      emit (lab "S-bit5-octet31") pk msg (flip sg 63 5);
      emit (lab "S+L") pk msg (with_s sg (le32 (Z.add_big_int sz l_z)));
      emit (lab "S+2L") pk msg (with_s sg (le32 (Z.add_big_int sz (Z.mult_int_big_int 2 l_z))));
      emit (lab "S=L") pk msg (with_s sg (le32 l_z));
      emit (lab "S=L-1") pk msg (with_s sg (le32 (Z.pred_big_int l_z)));
      emit (lab "S=0") pk msg (with_s sg (le32 Z.zero_big_int));
      emit (lab "S=2^256-1") pk msg (with_s sg (le32 (Z.pred_big_int two256)));
      emit (lab "pk-bit0") (flip pk 0 0) msg sg;
      emit (lab "pk-signe") (flip pk 31 7) msg sg;
      emit (lab "pk-bit4-octet20") (flip pk 20 4) msg sg;
      emit (lab "pk-neutre") (of_hex (List.hd small_order)) msg sg;
      emit (lab "pk-autre-cle") other_pk msg sg;
      ignore r)
    bases;
  (* ---- points d'ordre faible et encodages limites : toutes les paires (A, R), S = 0 puis S = 1 ---- *)
  let all_edge = small_order @ edge_enc in
  let abc = of_hex "616263" in
  List.iteri (fun i a ->
      List.iteri (fun j r ->
          let sg = Array.append (of_hex r) (le32 Z.zero_big_int) in
          emit (Printf.sprintf "AR-e%d-e%d-S0" i j) (of_hex a) [||] sg) all_edge) all_edge;
  List.iteri (fun i a ->
      List.iteri (fun j r ->
          let sg = Array.append (of_hex r) (le32 Z.unit_big_int) in
          emit (Printf.sprintf "AR-o%d-o%d-S1" i j) (of_hex a) abc sg) small_order) small_order;
  (* cle valide, R limite *)
  let (_, pk0, msg0, sg0) = List.hd bases in
  List.iteri (fun j r -> emit (Printf.sprintf "pk-valide-R-e%d" j) pk0 msg0 (with_r sg0 (of_hex r))) all_edge;
  Printf.eprintf "%d vecteurs, %d acceptes par la specification, %d refuses\n" !nv !nacc (!nv - !nacc)
