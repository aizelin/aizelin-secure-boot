(* Verdict de la specification (Ed25519.verify extrait en OCaml) sur des lignes "pk msg|- sig" en hexa, une par ligne :
   sortie "1" ou "0" par ligne.  Utilise par replay-vecteurs.py. *)
module Z = Big_int_Z
module R = Ed25519_ref
let zi = Z.big_int_of_int
let of_hex s = if s = "-" then [] else List.init (String.length s / 2) (fun i -> zi (int_of_string ("0x" ^ String.sub s (2 * i) 2)))
let () =
  try while true do
    match String.split_on_char ' ' (String.trim (input_line stdin)) with
    | [pk; m; sg] -> print_endline (if R.verify (of_hex pk) (of_hex m) (of_hex sg) then "1" else "0")
    | _ -> print_endline "?"
  done with End_of_file -> ()
