#!/usr/bin/env python3
"""Dump the certified data the capture certificates are built from.

Writes a Lean script into OUTDIR and runs it with `lake env lean` from the repository root
(after the library is built): the tile literals of the certified pairing entries `evenQEntry` /
`oddQEntry` with their tile tables, location table and per-mode data (OUTDIR/{even,odd}-dump.txt,
hexadecimal in chunks of 4096 bits), and the squared-norm bounds of `massCheck` rounded outward
to the grid 2^-40 (OUTDIR/{even,odd}-mass.txt; the odd mode e_z is handled in capture-center.py).
Usage (from the repository root): capture-dump.py OUTDIR
"""
import json, os, subprocess, sys

outdir = os.path.abspath(sys.argv[1])
# the numbers of tiles of the two sectors, from the tile layouts of generate-q-tiles.py
TILES = 'NavierStokes/Nonuniqueness/Ball/Data/QMatrix/tiles-{}.json'
T_EVEN, T_ODD = (len(json.load(open(TILES.format(sec)))) for sec in ('even', 'odd'))
os.makedirs(outdir, exist_ok=True)
script = f'''import NavierStokes.Nonuniqueness.Ball.QMatrix.Even
import NavierStokes.Nonuniqueness.Ball.QMatrix.Odd
import NavierStokes.Nonuniqueness.Ball.CaptureModeChecks
open NavierStokes.Nonuniqueness.Ball PDE.Fluid.Stokes.Ball CAS.Continuum

def hexSmall (n : ℕ) : String := String.ofList (Nat.toDigits 16 n)

def hex (n : ℕ) : String := Id.run do
  let k := n.log2 / 4096 + 1
  let mut parts : Array String := #[]
  for i in [0:k] do
    parts := parts.push (hexSmall ((n >>> (4096 * i)) % 2 ^ 4096))
  return ":".intercalate parts.toList

def kindNat : ModeKind → ℕ
  | .meridional => 0
  | .azimuthal => 1

def dumpSector (path : String) (N T : ℕ) (lit S W L R I : ℕ → ℕ) (locT locP locS : ℕ → ℕ → ℕ)
    (grp : ℕ → ℕ) (kind deg col num mag amp : ℕ → ℕ) (G : ℕ) : IO Unit := do
  let h ← IO.FS.Handle.mk path .write
  for n in List.range T do
    h.putStrLn s!"T {{n}} {{S n}} {{W n}} {{L n}} {{R n}} {{hex (I n)}} {{hex (lit n)}}"
  for gA in List.range G do
    for gB in List.range G do
      h.putStrLn s!"L {{gA}} {{gB}} {{locT gA gB}} {{locP gA gB}} {{locS gA gB}}"
  for a in List.range N do
    h.putStrLn s!"M {{a}} {{grp a}} {{kind a}} {{deg a}} {{col a}} {{num a}} {{mag a}} {{amp a}}"

def evenF (f : Fin 1257 → ℕ) (a : ℕ) : ℕ := if h : a < 1257 then f ⟨a, h⟩ else 0
def oddF (f : Fin 1260 → ℕ) (a : ℕ) : ℕ := if h : a < 1260 then f ⟨a, h⟩ else 0

def massBounds (md : RadialMode) : ℕ × ℕ :=
  let n := md.numerator
  let c := (n + 2 ^ 31) / 2 ^ 32
  let I := basisNormEnclosure md.kind md.degree (((c - 1 : ℕ) : ℚ) / 2 ^ 32)
    (((c + 1 : ℕ) : ℚ) / 2 ^ 32)
  (⌊I.lo * 2 ^ 40⌋.toNat, ⌈I.hi * 2 ^ 40⌉.toNat)

def dumpMass (path : String) (N start : ℕ) (md : ℕ → RadialMode) : IO Unit := do
  let h ← IO.FS.Handle.mk path .write
  for a in List.range N do
    if start ≤ a then
      let (lo, hi) := massBounds (md a)
      h.putStrLn s!"{{a}} {{lo}} {{hi}}"

#eval dumpSector "{outdir}/even-dump.txt" 1257 {T_EVEN}
  evenTileLit evenTileS evenTileW evenTileL evenTileRow evenTileIdx evenLocTile evenLocPos evenLocSwap
  (evenF evenGroupOf) (evenF fun a ↦ kindNat (evenMode a).kind) (evenF fun a ↦ (evenMode a).degree)
  (evenF fun a ↦ (evenMode a).column) (fun a ↦ (evenRadialMode a).numerator) evenNodeMag evenAmp 96
#eval dumpSector "{outdir}/odd-dump.txt" 1260 {T_ODD}
  oddTileLit oddTileS oddTileW oddTileL oddTileRow oddTileIdx oddLocTile oddLocPos oddLocSwap
  (oddF oddGroupOf) (oddF fun a ↦ kindNat (oddMode a).kind) (oddF fun a ↦ (oddMode a).degree)
  (oddF fun a ↦ (oddMode a).column) (fun a ↦ (oddRadialMode a).numerator) oddNodeMag oddAmp 95
#eval dumpMass "{outdir}/even-mass.txt" 1257 0 evenRadialMode
#eval dumpMass "{outdir}/odd-mass.txt" 1260 1 oddRadialMode
'''
path = os.path.join(outdir, 'CaptureDump.lean')
open(path, 'w').write(script)
subprocess.run(['lake', 'env', 'lean', path], check=True)
print('dumped into', outdir)
