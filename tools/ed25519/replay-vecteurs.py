#!/usr/bin/env python3
"""Rejoue les vecteurs publics Wycheproof + CCTV (outils/vecteurs-ed25519) sur l'image RV32IM de ed25519_verify
(banc tools/ed25519/verify.c) et sur la specification Rocq extraite (spec/Ed25519.v, via specv.ml).
Prerequis : build/rocq-out/ed25519-j5-{code,finfo}.out ; WSL Ubuntu-24.04 avec gcc, rocq + ocamlfind zarith (switch opam riscv-verified).
Usage : python tools/ed25519/replay-vecteurs.py [DOSSIER_VECTEURS] [SORTIE.json]"""
import json, subprocess, sys, os, re, collections
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, "..", ".."))
vd = sys.argv[1] if len(sys.argv) > 1 else os.path.join(root, "..", "outils", "vecteurs-ed25519")
outjson = sys.argv[2] if len(sys.argv) > 2 else os.path.join(root, "build", "replay-ed25519.json")
work = os.path.join(root, "build", "replay-work"); os.makedirs(work, exist_ok=True)

def wsl(p):  # chemin Windows -> WSL
    p = os.path.abspath(p).replace("\\", "/"); return "/mnt/" + p[0].lower() + p[2:]
def sh(cmd):  # le script passe par un fichier (le quoting de wsl.exe mange les $ et ;)
    p = os.path.join(work, "etape.sh")
    open(p, "w", newline=chr(10)).write(cmd)
    return subprocess.run(["wsl", "-d", "Ubuntu-24.04", "--", "bash", "-l", wsl(p)], capture_output=True, text=True)

# 1. vecteurs
vs = []
w = json.load(open(os.path.join(vd, "wycheproof", "ed25519_test.json"), encoding="utf-8"))
for g in w["testGroups"]:
    pk = g["publicKey"]["pk"]
    for t in g["tests"]:
        vs.append(dict(id="wyche-%d" % t["tcId"], src="wycheproof", pk=pk, msg=t["msg"], sig=t["sig"],
                       exp={"valid": 1, "invalid": 0, "acceptable": "acceptable"}[t["result"]], flags=t.get("flags") or [], comment=t.get("comment", "")))
for t in json.load(open(os.path.join(vd, "cctv", "ed25519vectors.json"), encoding="utf-8")):
    # CCTV : pas de verdict attendu ; msg = texte ASCII
    vs.append(dict(id="cctv-%d" % t["number"], src="cctv", pk=t["key"], msg=t["msg"].encode().hex(), sig=t["sig"],
                   exp=None, flags=t["flags"], comment=""))
for v in vs: v["n"] = len(v["msg"]) // 2
inif = [v for v in vs if len(v["pk"]) == 64 and len(v["sig"]) == 128 and v["n"] <= 4096 - 64]
hors = [v for v in vs if v not in inif]

# 2. fichier du banc : lignes C et K reprises de vecteurs-j5.txt, V avec attendu 2 (sentinelle : le banc affiche alors
#    "ECHEC <id> : image N, specification 2" pour chaque vecteur, d'ou le resultat de l'image)
hdr = [l for l in open(os.path.join(here, "vecteurs-j5.txt"), encoding="utf-8") if l[0] in "CK"]
with open(os.path.join(work, "vecteurs.txt"), "w", newline="\n") as f:
    f.writelines(hdr)
    for v in inif: f.write("V 2 %s %s %s %s\n" % (v["pk"], v["msg"] or "-", v["sig"], v["id"]))
with open(os.path.join(work, "spec-in.txt"), "w", newline="\n") as f:
    for v in inif: f.write("%s %s %s\n" % (v["pk"], v["msg"] or "-", v["sig"]))

# 3. specification extraite en OCaml (regeneree)
r = sh("set -e; eval $(opam env --switch=riscv-verified); d=$(mktemp -d); cp %s/spec/Hex.v %s/spec/Sha512.v %s/spec/Ed25519.v %s/ExtractRef.v %s/specv.ml $d/;"
       " cd $d; for f in Hex Sha512 Ed25519; do rocq compile -Q $d AizelinSB $f.v; done; rocq compile -Q $d AizelinSB ExtractRef.v;"
       " ocamlfind ocamlopt -package zarith -linkpkg ed25519_ref.mli ed25519_ref.ml specv.ml -o specv 2>/dev/null;"
       " ./specv < %s/spec-in.txt > %s/spec-out.txt" % (wsl(root), wsl(root), wsl(root), wsl(here), wsl(here), wsl(work), wsl(work)))
if r.returncode: sys.exit("specification : " + r.stderr[-2000:])
spec = open(os.path.join(work, "spec-out.txt")).read().split()

# 4. image
ro = os.path.join(root, "build", "rocq-out")
r = sh("set -e; cd %s; cc -O2 -o verify %s/verify.c; tr -c '0-9\n' ' ' < %s/ed25519-j5-code.out | tr -s ' ' '\n' | grep -E '^[0-9]+$' > code.txt;"
       " tr -d '\n' < %s/ed25519-j5-finfo.out | grep -o '\"[a-z0-9_]*\", *[0-9]*' | sed 's/\"//g; s/,//' > finfo.txt;"
       " ./verify code.txt finfo.txt vecteurs.txt > stdout.txt 2> stderr.txt || true" % (wsl(work), wsl(here), wsl(ro), wsl(ro)))
if r.returncode: sys.exit("image : " + r.stderr[-2000:])
err = open(os.path.join(work, "stderr.txt"), encoding="utf-8", errors="replace").read().splitlines()
img = {}
other = []
for l in err:
    m = re.match(r"ECHEC (\S+) : image (\d+), specification 2", l)
    if m: img[m.group(1)] = int(m.group(2))
    else: other.append(l)
for v, s in zip(inif, spec):
    v["spec"] = int(s); v["img"] = img.get(v["id"])
print(open(os.path.join(work, "stdout.txt")).read().strip())
print("autres messages du banc (violations memoire/pile, sorties invalides) :", len(other), other[:5])

# 5. comparaison
def cat(v):
    return ",".join(v["flags"] or []) or "-"
res = collections.Counter(); desac = []
for v in inif:
    if v["img"] is None: res["sans-resultat"] += 1; desac.append(v); continue
    if v["img"] == v["spec"]: res["image=spec"] += 1
    else: res["image!=spec"] += 1; desac.append(v)
    e = v["exp"]
    if e in (0, 1):
        res["attendu-ok" if v["img"] == e else "attendu-ko"] += 1
        if v["img"] != e and v not in desac: desac.append(v)
    elif e == "acceptable": res["acceptable:%s" % ("accepte" if v["img"] else "rejete")] += 1
    else: res["cctv:%s" % ("accepte" if v["img"] else "rejete")] += 1
print(dict(res)); print("hors interface (pk!=32 o ou sig!=64 o ou msg trop long) :", len(hors))
bycat = collections.Counter((v["src"], v["exp"], v["img"], v["spec"], cat(v)) for v in inif)
json.dump(dict(total=len(vs), dans_interface=len(inif), hors_interface=[dict(id=v["id"], flags=v["flags"], exp=v["exp"]) for v in hors],
               resume=dict(res), desaccords=[{k: v[k] for k in ("id", "src", "exp", "img", "spec", "flags", "comment")} for v in desac],
               par_categorie=["%s | attendu=%s image=%s spec=%s | %s" % (*k, n) if False else "%s attendu=%s image=%s spec=%s %s x%d" % (*k, n) for k, n in sorted(bycat.items(), key=str)]),
          open(outjson, "w", encoding="utf-8"), indent=1)
print("ecrit", outjson)
