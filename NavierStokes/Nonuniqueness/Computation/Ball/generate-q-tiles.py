#!/usr/bin/env python3
"""Generate the tile modules and the collectors of the certified compensation pairing.

Usage (from the repository root):
  python3 NavierStokes/Nonuniqueness/Computation/Ball/generate-q-tiles.py even
  python3 NavierStokes/Nonuniqueness/Computation/Ball/generate-q-tiles.py odd

The mode groups (kind, degree, first index, size) are read from Ball/Data/QMatrix/groups-*.json
(the blocks `evenBlocks` / `oddBlocks` of Ball/ModeIndex.lean with their root counts; the module
QMatrix/Groups.lean checks them against `evenMode` / `oddMode`). Every unordered pair of groups is
one block, stored with the larger group as row group; the blocks of a row group are split into
tiles by a cost model of the kernel check, fitted on kernel-profile runs of all 391 tiles of an
earlier layout. With `u` the nodes times frame slot pairs of a block, `p` its product slots per
node and `e` its entries, a tile takes about 10.8 s plus 0.25 ms u + 0.087 us u p + 1.7 ms e per
block (within 6 s of every run) and a peak of about 4.65 GB (the imports) plus 46 KB u + 115 B u p
per block (within 1.1 GB). The caps `TCAP = 40` s and `MCAP = 6.8` GB keep every tile below
60 s and 8 GB in the kernel profile. Consecutive tiles share a module, QMatrix/{Sec}Tiles/Part{m},
while the module stays below `PCAP = 150` s by the same model (the imports counted once); its
tiles are checked one after the other (`Elab.async false`), so that its peak is that of its
largest tile. The literals are precomputed (`precomputed%`): every module
is written through `mark` of scripts/precomputed.py, which gives them the size and hash of their
data files (`0 0x0` before `scripts/precomputed.py write` has written them).
"""
import importlib.util, json, math, os, sys
from pathlib import Path
_spec = importlib.util.spec_from_file_location(
    'precomputed', Path(__file__).resolve().parents[4] / 'scripts' / 'precomputed.py')
precomputed = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(precomputed)

def write(path, src):
    """Write the module `path` (relative to the repository root) in its precomputed% form."""
    module = os.path.splitext(path)[0].replace('/', '.')
    open(path, 'w').write(precomputed.mark(src, module))
ROOT = 'NavierStokes/Nonuniqueness/Ball'
sec=sys.argv[1]
Sec='Even' if sec=='even' else 'Odd'
outdir=f'{ROOT}/QMatrix/{Sec}Tiles'
g=json.load(open(f'{ROOT}/Data/QMatrix/groups-{sec}.json'))
fpc={('meridional','meridional'):4,('meridional','azimuthal'):2,('azimuthal','meridional'):2,('azimuthal','azimuthal'):1}
T0,M0=10.8,4.65
TCAP=float(os.environ.get('TCAP','40')); MCAP=float(os.environ.get('MCAP','6.8'))
PCAP=float(os.environ.get('PCAP','150'))
def cost(R,C):
    S=R[2]+2; u=fpc[(R[0][0],C[0][0])]*768; prod=S*(C[2]+1)
    return u*(2.48e-4+8.7e-8*prod)+1.7e-3*S*C[2], u*(4.6e4+115*prod)/1e9
pairs={}
n=len(g)
for i in range(n):
    for j in range(i,n):
        r,c=(i,j) if g[i][2]>=g[j][2] else (j,i)
        pairs.setdefault(r,[]).append(c)
tiles=[]
for r in sorted(pairs):
    cur=[];ct=T0;cm=M0
    for c in sorted(pairs[r]):
        t,m=cost(g[r],g[c])
        if cur and (ct+t>TCAP or cm+m>MCAP):
            tiles.append((r,cur,ct,cm)); cur=[];ct=T0;cm=M0
        cur.append(c);ct+=t;cm+=m
    if cur: tiles.append((r,cur,ct,cm))
# the widths of the location table (tile 16 bits, block 8 bits) and of the parameters (8 bits)
assert len(tiles) < 2**16 and all(len(cols) < 2**8 for (r, cols, ct, cm) in tiles)
meta=[]
os.makedirs(outdir,exist_ok=True)
for f in os.listdir(outdir):
    if f.endswith('.lean'): os.remove(os.path.join(outdir,f))
# the modules: consecutive tiles while the module stays below PCAP s (imports counted once)
parts=[]
for idx,(r,cols,ct,cm) in enumerate(tiles):
    if parts and T0+sum(tiles[i][2]-T0 for i in parts[-1])+(ct-T0)<=PCAP:
        parts[-1].append(idx)
    else:
        parts.append([idx])
bodies=[]
for idx,(r,cols,ct,cm) in enumerate(tiles):
    R=g[r]; S=R[2]+2; mb=max(g[c][2] for c in cols)
    d=max(0,math.ceil(math.log2(S*mb)))
    W=64*(3+S*mb)
    idxlit=sum(c<<(7*j) for j,c in enumerate(cols))
    hx=format(idxlit,'x')
    chunks=[]
    pos=0
    while hx:
        part=hx[-64:]; hx=hx[:-64]
        chunks.append((part,pos)); pos+=256
    terms=[]
    for part,p0 in chunks:
        terms.append(f"0x{part}" if p0==0 else f"0x{part} * 2 ^ {p0}")
    idxdef="\n    + ".join(terms)
    src=f"""/-- The column group indices of tile {idx}, in slots of `7` bits. -/
def {sec}Tile{idx}Idx : ℕ :=
  {idxdef}

/-- The certified block outputs of tile {idx}, precomputed (`precomputed%`). -/
def {sec}Tile{idx} : ℕ :=
  computed_nat% (tileCert {S} {d} {W} {sec}NodeRowE ({sec}Group {r})
    (tileInput {sec}Group {r} {len(cols)} {sec}Tile{idx}Idx))

/-- The stored {sec} tile `{idx}` equals `tileCert` for row group `{r}`. Its column list
`{sec}Tile{idx}Idx` has length `{len(cols)}` in `7`-bit slots; the stride is `{S}`, the halving
depth `{d}` and the block width `{W}` bits. -/
theorem {sec}Tile{idx}_eq : {sec}Tile{idx} = tileCert {S} {d} {W} {sec}NodeRowE ({sec}Group {r})
    (tileInput {sec}Group {r} {len(cols)} {sec}Tile{idx}Idx) := by
  cega [fast]

"""
    assert S < 2**8 and d < 2**8 and W < 2**24 and r < 2**8
    bodies.append(src)
    meta.append({'idx':idx,'row':r,'cols':cols,'S':S,'d':d,'W':W,'idx_lit':idxlit,'t':round(ct,1),'m':round(cm,2)})
for m,part in enumerate(parts):
    first,last=part[0],part[-1]
    what=(f"Tile {first}" if first==last else f"Tiles {first} to {last}")
    rows=sorted({tiles[i][0] for i in part})
    rowtxt=(f"row group {rows[0]}" if len(rows)==1 else f"row groups {rows[0]} to {rows[-1]}")
    src=f"""/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.Groups
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.Groups

/-!
# {what} of the {sec} compensation pairing

The blocks of {rowtxt} against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

""" + "".join(bodies[i] for i in part) + """end NavierStokes.Nonuniqueness.Ball
"""
    write(f'{outdir}/Part{m}.lean', src)
    for i in part:
        meta[i]['part']=m
print(sec, 'tiles', len(tiles), 'modules', len(parts))
# the layout, read by generate-q-entries.py
json.dump([{'row': r, 'cols': cols} for (r, cols, ct, cm) in tiles],
          open(f'{ROOT}/Data/QMatrix/tiles-{sec}.json', 'w'))

N=1257 if sec=='even' else 1260
G=len(g); T=len(meta)
imports="\n".join(f"public import NavierStokes.Nonuniqueness.Ball.QMatrix.{Sec}Tiles.Part{m}" for m in range(len(parts)))
metaimports="\n".join(f"public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.{Sec}Tiles.Part{m}" for m in range(len(parts)))
lit_arms="\n".join(f"  | {t['idx']} => {sec}Tile{t['idx']}" for t in meta)
idx_arms="\n".join(f"  | {t['idx']} => {sec}Tile{t['idx']}Idx" for t in meta)
vals=[t['S']+(t['d']<<8)+(t['W']<<16)+(t['row']<<40)+(len(t['cols'])<<48) for t in meta]
rows=[]
line="    "
for v in vals:
    item=f"{v}, "
    if len(line)+len(item)>98:
        rows.append(line.rstrip()); line="    "
    line+=item
rows.append(line.rstrip().rstrip(','))
metalist="\n".join(rows)
eq_arms="\n".join(f"  | {t['idx']}, _ => {sec}Tile{t['idx']}_eq" for t in meta)
src=f'''/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.AssemblySound
{imports}
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.AssemblySound
{metaimports}

/-!
# The certified compensation pairing of the {sec} modes

The {T} tiles of the {sec} sector hold the blocks of all pairs of the {G} mode groups, each
block once, with its row group the larger. `{sec}TileLit n` is the literal of tile `n` and
`{sec}TileLit_eq` its equation; the parameters of the tiles are packed in
`{sec}TileMetaTable`, and `{sec}LocTable` locates the block of every pair of groups. The checks
`{sec}Loc_spec`, `{sec}Tile_shape` and `{sec}Tile_flags` show that the table locates the right
blocks, that the strides fit, and that every block certificate passed. `{sec}QEntry a b` is the
certified entry of the pairing of the modes `a`, `b` on the grid `2 ^ (-35)`, and
`{sec}QEntry_spec`: it lies within `1/2` of `blockExact / 2 ^ 109` for the block of the two
groups.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Fluid.Stokes.Ball

/-- The literal of tile `n`. -/
def {sec}TileLit (n : ℕ) : ℕ :=
  match n with
{lit_arms}
  | _ => 0

/-- The column group indices of tile `n`. -/
def {sec}TileIdx (n : ℕ) : ℕ :=
  match n with
{idx_arms}
  | _ => 0

/-- The parameters of the tiles: stride (bits `0`-`7`), rounding depth (`8`-`15`), slot width
(`16`-`39`), row group (`40`-`47`) and number of blocks (`48`-`55`). -/
def {sec}TileMetaTable : ℕ := computed_nat% (listPack 56 [
{metalist}])

/-- The stride of tile `n`. -/
def {sec}TileS (n : ℕ) : ℕ := slot 8 0 (slot 56 n {sec}TileMetaTable)

/-- The rounding depth of tile `n`. -/
def {sec}TileD (n : ℕ) : ℕ := slot 8 1 (slot 56 n {sec}TileMetaTable)

/-- The slot width of the blocks of tile `n`. -/
def {sec}TileW (n : ℕ) : ℕ := slot 24 0 (slot 56 n {sec}TileMetaTable / 2 ^ 16)

/-- The row group of tile `n`. -/
def {sec}TileRow (n : ℕ) : ℕ := slot 8 5 (slot 56 n {sec}TileMetaTable)

/-- The number of blocks of tile `n`. -/
def {sec}TileL (n : ℕ) : ℕ := slot 8 6 (slot 56 n {sec}TileMetaTable)

/-- The column index literals of the tiles in slots of `512` bits. -/
def {sec}TileIdxTable : ℕ := computed_nat% (packSlots 512 {T} {sec}TileIdx)

/-- For each {sec} tile `n < {T}`, its `512`-bit slot in the index table is exactly
`{sec}TileIdx n`, the packed `7`-bit column-group indices. -/
theorem {sec}TileIdxTable_spec : ∀ n : Fin {T}, slot 512 n {sec}TileIdxTable = {sec}TileIdx n := by
  cega [fast, batch := {T}]

/-- The equation of tile `n`. -/
theorem {sec}TileLit_eq : ∀ n < {T}, {sec}TileLit n =
    tileCert ({sec}TileS n) ({sec}TileD n) ({sec}TileW n) {sec}NodeRowE
      ({sec}Group ({sec}TileRow n)) (tileInput {sec}Group ({sec}TileRow n) ({sec}TileL n)
        ({sec}TileIdx n)) := fun n hn ↦
  match n, hn with
{eq_arms}
  | _ + {T}, h => absurd h (by omega)

/-- The location table of the blocks. -/
def {sec}LocTable : ℕ :=
  computed_nat% (buildLoc {G} {T} {sec}TileRow {sec}TileL fun n ↦ slot 512 n {sec}TileIdxTable)

/-- The tile of the block of the groups `(gA, gB)`. -/
def {sec}LocTile (gA gB : ℕ) : ℕ := slot 16 0 (slot 32 (gA * {G} + gB) {sec}LocTable)

/-- The position of the block of the groups `(gA, gB)` in its tile. -/
def {sec}LocPos (gA gB : ℕ) : ℕ := slot 8 2 (slot 32 (gA * {G} + gB) {sec}LocTable)

/-- Whether the block of the groups `(gA, gB)` is stored as `(gB, gA)`. -/
def {sec}LocSwap (gA gB : ℕ) : ℕ := slot 1 24 (slot 32 (gA * {G} + gB) {sec}LocTable)

/-- The location table points every pair of groups to a block of the right groups. -/
theorem {sec}Loc_spec : ∀ gA gB : Fin {G}, {sec}LocTile gA gB < {T} ∧
    {sec}LocPos gA gB < {sec}TileL ({sec}LocTile gA gB) ∧
    ({sec}LocSwap gA gB = 0 → {sec}TileRow ({sec}LocTile gA gB) = gA ∧
      slot 7 ({sec}LocPos gA gB) (slot 512 ({sec}LocTile gA gB) {sec}TileIdxTable) = gB) ∧
    ({sec}LocSwap gA gB ≠ 0 → {sec}TileRow ({sec}LocTile gA gB) = gB ∧
      slot 7 ({sec}LocPos gA gB) (slot 512 ({sec}LocTile gA gB) {sec}TileIdxTable) = gA) := by
  cega [fast, batch := 512]

/-- The strides and slot widths of the tiles fit their blocks. -/
theorem {sec}Tile_shape : ∀ n : Fin {T},
    {sec}TileS n = ({sec}Group ({sec}TileRow n)).size + 2 ∧
      natAll ({sec}TileL n) (fun j ↦
        Nat.ble ({sec}Group (slot 7 j ({sec}TileIdx n))).size ({sec}Group ({sec}TileRow n)).size &&
        Nat.ble (64 * (3 + {sec}TileS n * ({sec}Group (slot 7 j ({sec}TileIdx n))).size))
          ({sec}TileW n)) = true := by
  cega [fast, batch := {T}]

/-- Every block certificate of every tile passed its checks. -/
theorem {sec}Tile_flags : ∀ n : Fin {T},
    natAll ({sec}TileL n) (fun j ↦ Nat.beq (slot 64 0 (slot ({sec}TileW n) j ({sec}TileLit n))) 1) =
      true := by
  cega [fast, batch := 8]

/-- The certified entry of the pairing of the {sec} modes `a`, `b`: the rounded integer
`∑ c a b / 2 ^ 109` of their block (on the grid `2 ^ (-35)` of the reduced pairing). -/
def {sec}QEntry (a b : Fin {N}) : ℤ :=
  let gA := {sec}GroupOf a
  let gB := {sec}GroupOf b
  let n := {sec}LocTile gA gB
  let q := if {sec}LocSwap gA gB = 0 then ({sec}Mode a).column + {sec}TileS n * ({sec}Mode b).column
    else ({sec}Mode b).column + {sec}TileS n * ({sec}Mode a).column
  (slot 64 (3 + q) (slot ({sec}TileW n) ({sec}LocPos gA gB) ({sec}TileLit n)) : ℤ) - 2 ^ 63

/-- The exact integer `∑ c a b` behind `{sec}QEntry a b`, from the block in its stored
orientation. -/
def {sec}QExact (a b : Fin {N}) : ℤ :=
  let gA := {sec}GroupOf a
  let gB := {sec}GroupOf b
  if {sec}LocSwap gA gB = 0 then
    blockExact {sec}NodeRowE ({sec}Group gA) ({sec}Group gB)
      (blockAngularRows ({sec}Group gA) ({sec}Group gB)) ({sec}Mode a).column ({sec}Mode b).column
  else
    blockExact {sec}NodeRowE ({sec}Group gB) ({sec}Group gA)
      (blockAngularRows ({sec}Group gB) ({sec}Group gA)) ({sec}Mode b).column ({sec}Mode a).column

/-- For `n < {T}` and `j < {sec}TileL n`, block slot `j` of the stored {sec} tile is the
`blockCert` for its row group and the column group in `7`-bit index slot `j`, using the tile's
stored stride, halving depth and block width. -/
theorem {sec}Tile_block {{n j : ℕ}} (hn : n < {T}) (hj : j < {sec}TileL n) :
    slot ({sec}TileW n) j ({sec}TileLit n) =
      blockCert ({sec}TileS n) ({sec}Group ({sec}TileRow n)).size
        ({sec}Group (slot 7 j ({sec}TileIdx n))).size ({sec}TileD n)
        (blockAccOf ({sec}TileS n) {sec}NodeRowE ({sec}Group ({sec}TileRow n))
          ({sec}Group (slot 7 j ({sec}TileIdx n)))
          (blockAngularRows ({sec}Group ({sec}TileRow n)) ({sec}Group (slot 7 j ({sec}TileIdx n)))))
    := by
  have hshape := ({sec}Tile_shape ⟨n, hn⟩).2
  rw [natAll_eq_true] at hshape
  rw [{sec}TileLit_eq n hn, slot_tileCert]
  · simp [tileInput, tileCols, List.getElem_map, List.getElem_range]
  · intro c hc
    simp only [tileInput, tileCols, List.map_map, List.mem_map, List.mem_range] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    have := hshape i hi
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    exact this.2
  · simpa [tileInput, tileCols] using hj

/-- For {sec} mode indices `a, b < {N}`, the stored entry differs by at most `1/2` from
`{sec}QExact a b / 2^109`, with the exact block sum read in its stored orientation. -/
theorem {sec}QEntry_spec (a b : Fin {N}) :
    |({sec}QEntry a b : ℝ) - ({sec}QExact a b : ℝ) / 2 ^ 109| ≤ 1 / 2 := by
  obtain ⟨hgA, -, -, -, hxA⟩ := {sec}GroupOf_spec a
  obtain ⟨hgB, -, -, -, hxB⟩ := {sec}GroupOf_spec b
  obtain ⟨hn, hj, h0, h1⟩ := {sec}Loc_spec ⟨_, hgA⟩ ⟨_, hgB⟩
  simp only at hn hj h0 h1
  unfold {sec}QEntry {sec}QExact
  simp only
  generalize {sec}GroupOf a = gA at *
  generalize {sec}GroupOf b = gB at *
  generalize hnn : {sec}LocTile gA gB = n at *
  generalize hjj : {sec}LocPos gA gB = j at *
  have hS : {sec}TileS n = ({sec}Group ({sec}TileRow n)).size + 2 := ({sec}Tile_shape ⟨n, hn⟩).1
  have hshape := ({sec}Tile_shape ⟨n, hn⟩).2
  simp only at hshape
  rw [natAll_eq_true] at hshape
  have hsz := hshape j hj
  simp only [Bool.and_eq_true, Nat.ble_eq] at hsz
  have hflag := {sec}Tile_flags ⟨n, hn⟩
  simp only at hflag
  rw [natAll_eq_true] at hflag
  have hf := hflag j hj
  simp only [Nat.beq_eq] at hf
  have hidx : slot 512 n {sec}TileIdxTable = {sec}TileIdx n := {sec}TileIdxTable_spec ⟨n, hn⟩
  have hblock := {sec}Tile_block hn hj
  have hne : slot ({sec}TileW n) j ({sec}TileLit n) ≠ 0 := by
    intro h0'
    rw [h0'] at hf
    simp [slot_eq] at hf
  by_cases hsw : {sec}LocSwap gA gB = 0
  · obtain ⟨hr, hc⟩ := h0 hsw
    rw [hidx] at hc
    rw [hr] at hS
    rw [hr, hc] at hblock hsz
    simp only [hsw, ↓reduceIte]
    rw [hblock] at hne ⊢
    have hE := blockCert_entry (by omega) (by omega) {sec}NodeRowE_slot_lt hne hxA hxB
    push_cast at hE ⊢
    convert hE using 4
    norm_num
  · obtain ⟨hr, hc⟩ := h1 hsw
    rw [hidx] at hc
    rw [hr] at hS
    rw [hr, hc] at hblock hsz
    simp only [hsw, ↓reduceIte]
    rw [hblock] at hne ⊢
    have hE := blockCert_entry (by omega) (by omega) {sec}NodeRowE_slot_lt hne hxB hxA
    push_cast at hE ⊢
    convert hE using 4
    norm_num

end NavierStokes.Nonuniqueness.Ball
'''
write(f'{ROOT}/QMatrix/{Sec}Tiles.lean', src)
print('collector', Sec, T)
