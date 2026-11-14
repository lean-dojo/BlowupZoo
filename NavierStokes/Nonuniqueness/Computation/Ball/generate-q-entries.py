#!/usr/bin/env python3
"""Generate the angular checks and the entry modules of the certified compensation pairing.

Usage (from the repository root, after generate-q-tiles.py even / odd):
  python3 NavierStokes/Nonuniqueness/Computation/Ball/generate-q-entries.py

Reads the tile layouts Ball/Data/QMatrix/tiles-{even,odd}.json written by generate-q-tiles.py and
the mode groups groups-{even,odd}.json, and writes for each sector
* QMatrix/{Even,Odd}AngularPairs.lean: the pairs of groups with a block (one bit set per row
  group) and the check `blockAngularCheck` of the angular rows of a pair;
* QMatrix/{Even,Odd}Angular/C*.lean: the shards of the angular checks, split at about 1000
  angular rows (kernel profile 17-28 s per shard);
* QMatrix/{Even,Odd}.lean: the entry bounds `evenQ_mem` / `oddQ_mem` with the weight bound
  `WEIGHT` of the block certificates (`2 ^ 65`: the largest stored weight sum is about
  `2.33e19`).
"""
import json, os
ROOT = 'NavierStokes/Nonuniqueness/Ball/QMatrix'
DATA = 'NavierStokes/Nonuniqueness/Ball/Data/QMatrix'
WEIGHT = 2 ** 65
SHARDS = {}
HDR = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module
"""
CAP = 1000
out = {}
for sec, S in [('even', 'Even'), ('odd', 'Odd')]:
    tiles = json.load(open(f'{DATA}/tiles-{sec}.json'))
    groups = json.load(open(f'{DATA}/groups-{sec}.json'))
    G = len(groups)
    kind = [g[0][0] for g in groups]
    fp = lambda a, b: {('meridional','meridional'):4, ('meridional','azimuthal'):2, ('azimuthal','meridional'):2, ('azimuthal','azimuthal'):1}[(kind[a], kind[b])]
    used = set()
    for t in tiles:
        for c in t['cols']:
            used.add(t['row'] * G + c)
    rows = [sum(1 << c for c in range(G) if r * G + c in used) for r in range(G)]
    shards = []; lo = 0; cost = 0
    for q in range(G * G):
        if q in used:
            cost += fp(q // G, q % G)
        if cost >= CAP:
            shards.append((lo, q + 1)); lo = q + 1; cost = 0
    if lo < G * G: shards.append((lo, G * G))
    out[sec] = (len(used), sum(fp(q // G, q % G) for q in used), len(shards))
    rowtext = ',\n'.join('  0x%x' % r for r in rows) + ']'
    with open(f'{ROOT}/{S}AngularPairs.lean', 'w') as f:
        f.write(HDR + f"""
public import NavierStokes.Nonuniqueness.Ball.QMatrix.WeightError
public import NavierStokes.Nonuniqueness.Ball.QMatrix.Groups

/-!
# The pairs of {sec} groups with a block

Bit `{G} gA + gB` of `{sec}AngularPairs` is set when a tile holds the block of the row group `gA`
and the column group `gB`; the shards `{S}Angular.C*` check the angular rows of these blocks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

/-- The pairs of {sec} groups with a block: bit `gB` of row `gA`. -/
def {sec}AngularPairs : List ℕ := [
{rowtext}

/-- Whether the pair `q = {G} gA + gB` of {sec} groups has a block. -/
def {sec}HasBlock (q : ℕ) : Bool := Nat.testBit ({sec}AngularPairs.getD (q / {G}) 0) (q % {G})

/-- The angular check of the pair `q` of {sec} groups, when it has a block. -/
def {sec}AngularAt (q : ℕ) : Bool :=
  !{sec}HasBlock q || blockAngularCheck ({sec}Group (q / {G})) ({sec}Group (q % {G}))

end NavierStokes.Nonuniqueness.Ball
""")
    os.makedirs(f'{ROOT}/{S}Angular', exist_ok=True)
    for s_, (a, b) in enumerate(shards):
        with open(f'{ROOT}/{S}Angular/C{s_}.lean', 'w') as f:
            f.write(HDR + f"""
public import NavierStokes.Nonuniqueness.Ball.QMatrix.{S}AngularPairs
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.{S}AngularPairs

/-!
# Angular rows of the {sec} blocks, pairs `{a}` to `{b - 1}`
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

/-- For flattened group-pair indices `{a} ≤ q < {b}` among the `{G}` {sec} groups,
`{sec}AngularAt q` holds: every pair with a stored block passes `blockAngularCheck`, while
pairs without a block are accepted by the implication. -/
theorem {sec}AngularCheck{s_} : ∀ q : Fin {b - a}, {sec}AngularAt ({a} + q) = true := by
  cega [fast, batch := 16]

end NavierStokes.Nonuniqueness.Ball
""")
    SHARDS[sec] = shards
print(out)
W = {'even': WEIGHT, 'odd': WEIGHT}
P = dict(
  even=dict(S='Even', s='even', N=1257, G=96, T=len(json.load(open(f'{DATA}/tiles-even.json')))),
  odd=dict(S='Odd', s='odd', N=1260, G=95, T=len(json.load(open(f'{DATA}/tiles-odd.json')))))
FACTS = {
'even': r'''
/-- The data of the even mode `a`: its radial mode matches it, the stored root is within
`2 ^ (-64)` of the exact root with numerator above `1`, and the checks of the mode hold. -/
theorem evenMode_facts (a : Fin 1257) :
    (evenRadialMode a).kind = (evenMode a).kind ∧
      (evenRadialMode a).degree = (evenMode a).degree ∧
      ((evenRadialMode a).numerator ≠ 0 →
        |evenRoot a - storedRootQ (evenRadialMode a)| ≤ 1 / 2 ^ 64 ∧
          1 < (evenRadialMode a).numerator) ∧
      ((evenRadialMode a).numerator = 0 → evenRoot a = 0) ∧
      |evenRoot a| ≤ ((evenRadialMode a).numerator + 1) / 2 ^ 64 ∧
      evenModeCheck a = true := by
  obtain ⟨hk, hd, hr, hN⟩ := evenRadialMode_spec a
  have hc := evenModeCheck_all a
  have hc' := hc
  simp only [evenModeCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.ble_eq,
    Nat.blt_eq, Nat.beq_eq] at hc'
  have hst : (storedRootQ (evenRadialMode a) : ℝ) = (evenRadialMode a).root radialRootExponent := by
    rw [storedRootQ, RadialMode.root]
    push_cast
    rfl
  have hr' : |evenRoot a - storedRootQ (evenRadialMode a)| ≤ 1 / 2 ^ 64 := by
    rw [hst]
    exact hr.le
  refine ⟨hk, hd, fun _ ↦ ⟨hr', ?_⟩, fun h ↦ absurd h hN, ?_, hc⟩
  · rcases hc'.2 with h | h
    · exact absurd h hN
    · exact h
  · have hst' : (storedRootQ (evenRadialMode a) : ℝ) = (evenRadialMode a).numerator / 2 ^ 64 := by
      rw [storedRootQ]
      push_cast
      rfl
    rw [hst'] at hr'
    have hpos := evenRoot_pos a
    rw [abs_of_pos hpos]
    rw [abs_le] at hr'
    have : (evenRoot a) ≤ (evenRadialMode a).numerator / 2 ^ 64 + 1 / 2 ^ 64 := by linarith [hr'.2]
    calc evenRoot a ≤ (evenRadialMode a).numerator / 2 ^ 64 + 1 / 2 ^ 64 := this
      _ = _ := by ring
''',
'odd': r'''
/-- The data of the odd mode `a`: its radial mode matches it, the stored root is within
`2 ^ (-64)` of the exact root with numerator above `1` (or the numerator and the root are `0`),
and the checks of the mode hold. -/
theorem oddMode_facts (a : Fin 1260) :
    (oddRadialMode a).kind = (oddMode a).kind ∧
      (oddRadialMode a).degree = (oddMode a).degree ∧
      ((oddRadialMode a).numerator ≠ 0 →
        |oddRoot a - storedRootQ (oddRadialMode a)| ≤ 1 / 2 ^ 64 ∧
          1 < (oddRadialMode a).numerator) ∧
      ((oddRadialMode a).numerator = 0 → oddRoot a = 0) ∧
      |oddRoot a| ≤ ((oddRadialMode a).numerator + 1) / 2 ^ 64 ∧
      oddModeCheck a = true := by
  obtain ⟨hk, hd, hr, h0⟩ := oddRadialMode_spec a
  have hc := oddModeCheck_all a
  have hc' := hc
  simp only [oddModeCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.ble_eq,
    Nat.blt_eq, Nat.beq_eq] at hc'
  have hst : (storedRootQ (oddRadialMode a) : ℝ) = (oddRadialMode a).numerator / 2 ^ 64 := by
    rw [storedRootQ]
    push_cast
    rfl
  have hst' : (storedRootQ (oddRadialMode a) : ℝ) = (oddRadialMode a).root radialRootExponent := by
    rw [storedRootQ, RadialMode.root]
    push_cast
    rfl
  by_cases ha : a = 0
  · subst ha
    have hN := h0 rfl
    have hroot := oddRoot_zero
    refine ⟨hk, hd, fun h ↦ absurd hN h, fun _ ↦ hroot, ?_, hc⟩
    rw [hroot, hN]
    norm_num
  · obtain ⟨hr1, hN⟩ := hr ha
    have hr' : |oddRoot a - storedRootQ (oddRadialMode a)| ≤ 1 / 2 ^ 64 := by
      rw [hst']
      exact hr1.le
    refine ⟨hk, hd, fun _ ↦ ⟨hr', ?_⟩, fun h ↦ absurd h hN, ?_, hc⟩
    · rcases hc'.2 with h | h
      · exact absurd h hN
      · exact h
    · rw [hst] at hr'
      have hpos := oddRoot_pos ha
      rw [abs_of_pos hpos]
      rw [abs_le] at hr'
      have : (oddRoot a) ≤ (oddRadialMode a).numerator / 2 ^ 64 + 1 / 2 ^ 64 := by
        linarith [hr'.2]
      calc oddRoot a ≤ (oddRadialMode a).numerator / 2 ^ 64 + 1 / 2 ^ 64 := this
        _ = _ := by ring
'''}
for sec, d in P.items():
    S, s, N, G, T = d['S'], d['s'], d['N'], d['G'], d['T']
    shards = SHARDS[sec]
    imports = '\n'.join(f'public import NavierStokes.Nonuniqueness.Ball.QMatrix.{S}Angular.C{i}' for i in range(len(shards)))
    cases = ''
    for i, (a, b) in enumerate(shards):
        last = i == len(shards) - 1
        guard = '' if last else f'  by_cases h{i} : q < {b}\n  · '
        ind = '    ' if not last else '  '
        body = (f'have h := {s}AngularCheck{i} ⟨q - {a}, by omega⟩\n{ind}simp only at h\n'
                f'{ind}rwa [show {a} + (q - {a}) = q by omega] at h')
        cases += (guard + body + '\n') if not last else ('  ' + body + '\n')
    WB = W[sec]
    text = f'''/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.{S}Tiles
public import NavierStokes.Nonuniqueness.Ball.QMatrix.BlockWeight
public import NavierStokes.Nonuniqueness.Ball.QMatrix.{S}ModeBounds
public import NavierStokes.Nonuniqueness.Ball.QMatrix.{S}NodeMag
{imports}
public import NavierStokes.Nonuniqueness.Ball.CaptureMatrices
public import NavierStokes.Nonuniqueness.Ball.ApproximateEigenfunctions
public import NavierStokes.Nonuniqueness.Ball.RadialNodeValues
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.{S}Tiles
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.BlockWeight
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.{S}AngularPairs
import NavierStokes.Nonuniqueness.Ball.RootBasisParameters

/-!
# The certified pairing matrix of the {s} modes

For the trial family `fun k ↦ {s}BasisFunction k ({s}Root k)` of the {s} sector,
`{s}Q_mem` bounds every entry of `ballCompensationMatrix` against the stored entry:
`|A_ab - {s}QValue a b| ≤ {s}QError a b` with

* `{s}QValue a b = 2π κ_a κ_b {s}QEntry a b / 2 ^ 35` (`{s}QEntry` on the grid `2 ^ (-35)` of the
  reduced pairing, `κ_a = {s}Kappa a` the frame weight of the mode);
* `{s}QError a b = 2π |κ_a κ_b| (ε_A μ_a μ_b + ε_R ā_a ā_b + ε_N (μ_a + μ_b) + ε_B)` with the
  rational magnitude bounds `μ_a = {s}QMag a` of the node factors, the amplitude bounds
  `ā_a = {s}QAmp a` and the constants `{s}QEpsA`, `{s}QEpsR`, `{s}QEpsN`, `{s}QEpsB`.

The proof applies `integral_block_entry_le` to the block holding the two modes, with the angular
checks of the shards `{S}Angular.C*`, the node bounds `abs_basisFrameRadial_{s}Node_sub_le`, the
magnitudes `{s}NodeMag`, the amplitudes and rates of `{s}ModeCheck_all`, and the stored weight
sums of the block certificates (`{s}Tile_weight`); for the blocks stored as `(gB, gA)` it uses the
symmetry of the pairing.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Fluid.Stokes.Ball NavierStokes.SpectralProfile Finset Real
open scoped RealInnerProductSpace

/-! ### Checks -/

/-- For every flattened index `q < {G*G}` of two {s} groups, a pair with a stored block
passes the angular-row check; `{s}AngularAt` accepts pairs without a stored block. -/
theorem {s}Angular_all (q : ℕ) (hq : q < {G * G}) : {s}AngularAt q = true := by
{cases}
/-- Every block of a tile has its pair of groups in the angular pair set. -/
theorem {s}Tile_hasBlock : ∀ n : Fin {T}, natAll ({s}TileL n) (fun j ↦
    {s}HasBlock ({s}TileRow n * {G} + slot 7 j ({s}TileIdx n))) = true := by
  cega [fast, batch := {T}]

/-- The stored weight sum of every block certificate is at most `{s}WeightBound`. -/
def {s}WeightBound : ℕ := {WB}

/-- In every {s} tile `n < {T}`, each block's weight sum, decoded by `certWeight` from
its two `64`-bit slots, is at most `{WB}` (`2^65`). -/
theorem {s}Tile_weight : ∀ n : Fin {T}, natAll ({s}TileL n) (fun j ↦
    Nat.ble (certWeight (slot ({s}TileW n) j ({s}TileLit n))) {s}WeightBound) = true := by
  cega [fast, batch := 8]

/-- Each of the `{G}` {s} mode groups has angular degree below `100`, the range of the
stored angular rows. -/
theorem {s}Group_degree : ∀ g : Fin {G}, ({s}Group g).degree < 100 := by
  cega [fast, batch := {G}]

/-! ### The modes -/
{FACTS[sec]}
/-- The frame weight `κ` of the {s} mode `a`. -/
def {s}Kappa (a : Fin {N}) : ℝ :=
  radialFrameWeight ({s}Mode a).kind ({s}Root a)
    (if ({s}Mode a).kind = .meridional then 0 else 2)

/-- The radial frame weight `{s}Kappa a` is nonnegative for every {s} mode `a < {N}`,
including the zero-root branch when present. -/
theorem {s}Kappa_nonneg (a : Fin {N}) : 0 ≤ {s}Kappa a := by
  unfold {s}Kappa
  rcases ({s}Mode a).kind with _ | _ <;> simp only [radialFrameWeight] <;>
    split_ifs <;> positivity

/-- The magnitude bound of the node factors of the {s} mode `a`. -/
def {s}QMag (a : Fin {N}) : ℚ := ({s}NodeMag a : ℚ) / 2 ^ 48

/-- The amplitude bound of the radial factors of the {s} mode `a`. -/
def {s}QAmp (a : Fin {N}) : ℚ := ({s}Amp a : ℚ) / 2 ^ 20

/-- For every {s} mode `a < {N}`, the sum of its three radial-component amplitudes is at
most `|{s}Kappa a| * {s}QAmp a`, where the stored amplitude bound has scale `2^20`. -/
theorem {s}Amp_le (a : Fin {N}) :
    ∑ i, basisRadialAmplitude ({s}Mode a).kind ({s}Mode a).degree ({s}Root a) i ≤
      |{s}Kappa a| * ({s}QAmp a : ℝ) := by
  obtain ⟨hk, hd, hroot, hzero, -, hc⟩ := {s}Mode_facts a
  simp only [{s}ModeCheck, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at hc
  have hamp := hc.1.1.1.1.1
  have hl : 1 ≤ ({s}RadialMode a).degree := hc.1.2
  have h := sum_basisRadialAmplitude_le hl hroot hzero
    (if ({s}RadialMode a).kind = .meridional then 0 else 2) rfl
  rw [hk, hd] at h
  rw [abs_of_nonneg ({s}Kappa_nonneg a)]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ ({s}Kappa_nonneg a))
  have : ((radialAmpBound ({s}RadialMode a) : ℚ) : ℝ) ≤ ((({s}Amp a : ℚ) / 2 ^ 20 : ℚ) : ℝ) :=
    Rat.cast_le.mpr hamp
  simpa [{s}QAmp] using this

/-- Every {s} mode `a < {N}` has `basisRadialRate` at radius `32` at most `25/4`, as
required by the composite radial quadrature error bound. -/
theorem {s}Rate_le (a : Fin {N}) :
    basisRadialRate 32 ({s}Mode a).degree ({s}Root a) ≤ 25 / 4 := by
  obtain ⟨-, hd, -, -, habs, hc⟩ := {s}Mode_facts a
  simp only [{s}ModeCheck, Bool.and_eq_true, Nat.ble_eq] at hc
  have h := hc.1.1.2
  unfold basisRadialRate
  rw [← hd]
  have h' : (({s}RadialMode a).numerator + 1 : ℝ) ≤
      (200 - ({s}RadialMode a).degree : ℕ) * 2 ^ 64 := by exact_mod_cast h
  have hle : ({s}RadialMode a).degree ≤ 200 := by
    by_contra hlt
    rw [Nat.sub_eq_zero_of_le (by omega)] at h
    omega
  push_cast [hle] at h'
  rw [div_le_iff₀ (by norm_num)]
  have : |{s}Root a| ≤ 200 - ({s}RadialMode a).degree := by
    refine habs.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

set_option exponentiation.threshold 400 in
/-- The node values of the {s} mode `a` for a frame index of its family. -/
theorem {s}Node_le (a : Fin {N}) {{I : Fin 3}} {{p : ℕ}} (hp : p < 24) (i : Fin 32) :
    |basisFrameRadial 32 ({s}Mode a).kind ({s}Mode a).degree ({s}Root a)
        (radialRule.panelNode 0 32 24 p i) I -
      radialFrameWeight ({s}Mode a).kind ({s}Root a) I *
        (((slot 210 a ({s}NodeRowE (min (radialFrameComponent ({s}Mode a).kind I) 1) p i) : ℝ) -
          2 ^ 61) / 2 ^ 48)| ≤
      |radialFrameWeight ({s}Mode a).kind ({s}Root a) I| * (1 / 2 ^ 48) := by
  have h := abs_basisFrameRadial_{s}Node_sub_le hp i a I
  obtain ⟨-, -, -, -, -, hc⟩ := {s}Mode_facts a
  simp only [{s}ModeCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hL0 := hc.1.1.1.1.2
  have hL1 := hc.1.1.1.2
  have hcomp : min (radialFrameComponent ({s}Mode a).kind I) 1 < 2 := by omega
  have hs := {s}NodeRowE_signedSlot hcomp hp i.isLt a.isLt
  have hs' : ((slot 210 a ({s}NodeRowE (min (radialFrameComponent ({s}Mode a).kind I) 1) p i) :
      ℝ) - 2 ^ 61) = (signedSlot radialNodeWidth a
        ({s}RadialNodeValue (min (radialFrameComponent ({s}Mode a).kind I) 1) p i) : ℝ) := by
    have h1 : (signedSlot 80 a ({s}RadialNodeValue (min (radialFrameComponent ({s}Mode a).kind I)
        1) p i % 2 ^ (80 * {N})) : ℤ) = signedSlot radialNodeWidth a ({s}RadialNodeValue
          (min (radialFrameComponent ({s}Mode a).kind I) 1) p i) := by
      unfold signedSlot
      rw [slot_mod_two_pow a.isLt]
    rw [← h1, ← hs]
    push_cast
    ring
  rw [hs']
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  set c := min (radialFrameComponent ({s}Mode a).kind I) 1
  have hL : radialRootLipschitz ({s}RadialMode a) (({s}RadialMode a).root radialRootExponent)
      radialRootError c ≤ 2 ^ 14 := by
    have e := radialLipschitzQ_eq ({s}RadialMode a) c
    rw [show radialRootError = 1 / 2 ^ 64 from rfl, show radialRootExponent = 64 from rfl, ← e]
    have hc2 : c = 0 ∨ c = 1 := by omega
    rcases hc2 with h0 | h0 <;> rw [h0]
    · have := (Rat.cast_le (K := ℝ)).mpr hL0
      push_cast at this
      exact this
    · have := (Rat.cast_le (K := ℝ)).mpr hL1
      push_cast at this
      exact this
  have hE : radialNodeError ≤ 2 ^ 264 / 32 := by
    unfold radialNodeError
    norm_num [radialCoeffMagnitude, radialPowerCount, radialPowerBits, radialTermsMax,
      radialCoeffBits, radialTailBits]
  have h2 : (2 : ℝ) ^ (radialPowerBits + radialCoeffBits) * (radialRootError *
      radialRootLipschitz ({s}RadialMode a) (({s}RadialMode a).root radialRootExponent)
        radialRootError c) ≤ 2 ^ 312 * (1 / 2 ^ 64 * 2 ^ 14) := by
    rw [show radialPowerBits + radialCoeffBits = 312 from rfl,
      show radialRootError = 1 / 2 ^ 64 from rfl]
    gcongr
  rw [show radialNodeShift = 264 from rfl, show radialNodeBits = 48 from rfl]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h3 : (radialNodeError + (2 : ℝ) ^ (radialPowerBits + radialCoeffBits) * (radialRootError *
      radialRootLipschitz ({s}RadialMode a) (({s}RadialMode a).root radialRootExponent)
        radialRootError c)) / 2 ^ 264 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ 312 * (1 / 2 ^ 64 * 2 ^ 14) = 2 ^ 264 / 4 := by norm_num
    linarith
  linarith

/-! ### The entries -/

/-- The certified value of the entry `(a, b)`. -/
def {s}QValue (a b : Fin {N}) : ℝ := 2 * π * {s}Kappa a * {s}Kappa b * {s}QEntry a b / 2 ^ 35

/-- The node weight error `3072 · 900 / 2 ^ 48` of the entries. -/
def {s}QEpsA : ℚ := 3072 * 900 / 2 ^ 48

/-- The remainder constant `2 ^ (-44)` of the composite rule. -/
def {s}QEpsR : ℚ := 1 / 2 ^ 44

/-- The constant of the node value errors: `2 ^ (-48) (Γ / 2 ^ 48 + 3072 · 900 / 2 ^ 48)`. -/
def {s}QEpsN : ℚ := (({s}WeightBound : ℚ) / 2 ^ 48 + 3072 * 900 / 2 ^ 48) / 2 ^ 48

/-- The constant part: `2 ^ (-48)` times `{s}QEpsN`, plus the rounding `2 ^ (-36)` of the
entries. -/
def {s}QEpsB : ℚ := {s}QEpsN / 2 ^ 48 + 1 / 2 ^ 36

/-- The error bound of the entry `(a, b)`. -/
def {s}QError (a b : Fin {N}) : ℝ :=
  2 * π * |{s}Kappa a * {s}Kappa b| * (({s}QEpsA : ℝ) * {s}QMag a * {s}QMag b +
    ({s}QEpsR : ℝ) * {s}QAmp a * {s}QAmp b + ({s}QEpsN : ℝ) * ({s}QMag a + {s}QMag b) +
      ({s}QEpsB : ℝ))

/-- **The pairing from one block.** For the modes `a`, `b` of the row and column groups of
block `j` of tile `n`, the pairing is `2π κ_a κ_b blockExact / 2 ^ 144` up to the error of
`integral_block_entry_le`. -/
theorem {s}_block_entry_le {{a b : Fin {N}}} {{n j : ℕ}} (hn : n < {T}) (hj : j < {s}TileL n)
    (hr : {s}TileRow n = {s}GroupOf a) (hc : slot 7 j ({s}TileIdx n) = {s}GroupOf b) :
    |ballCompensationMatrix (fun k ↦ {s}BasisFunction k ({s}Root k)) a b -
        2 * π * ({s}Kappa a * {s}Kappa b * ((blockExact {s}NodeRowE ({s}Group ({s}GroupOf a))
          ({s}Group ({s}GroupOf b)) (blockAngularRows ({s}Group ({s}GroupOf a))
            ({s}Group ({s}GroupOf b))) ({s}Mode a).column ({s}Mode b).column : ℝ) / 2 ^ 144))| ≤
      2 * π * (|{s}Kappa a * {s}Kappa b| * ((1 / 2 ^ 48 * ((({s}NodeMag b : ℝ) / 2 ^ 48) +
        1 / 2 ^ 48) + ({s}NodeMag a : ℝ) / 2 ^ 48 * (1 / 2 ^ 48)) *
          (({s}WeightBound : ℝ) / 2 ^ 48 + 3072 * (900 / 2 ^ 48)) +
        3072 * (900 / 2 ^ 48) * ((({s}NodeMag a : ℝ) / 2 ^ 48) * (({s}NodeMag b : ℝ) / 2 ^ 48)) +
          ({s}QAmp a : ℝ) * ({s}QAmp b : ℝ) / 2 ^ 44)) := by
  obtain ⟨hgA, hkA, hdA, hsA, hxA⟩ := {s}GroupOf_spec a
  obtain ⟨hgB, hkB, hdB, hsB, hxB⟩ := {s}GroupOf_spec b
  set G := {s}Group ({s}GroupOf a) with hG
  set G' := {s}Group ({s}GroupOf b) with hG'
  set x := ({s}Mode a).column
  set y := ({s}Mode b).column
  have hlA : G.degree < 100 := {s}Group_degree ⟨_, hgA⟩
  have hlB : G'.degree < 100 := {s}Group_degree ⟨_, hgB⟩
  -- the angular check of the block
  have hang : blockAngularCheck G G' = true := by
    have hq : {s}GroupOf a * {G} + {s}GroupOf b < {G * G} := by nlinarith
    have h := {s}Angular_all _ hq
    have hb := {s}Tile_hasBlock ⟨n, hn⟩
    simp only at hb
    rw [natAll_eq_true] at hb
    have hb' := hb j hj
    rw [hr, hc] at hb'
    unfold {s}AngularAt at h
    rw [hb'] at h
    have e1 : ({s}GroupOf a * {G} + {s}GroupOf b) / {G} = {s}GroupOf a := by omega
    have e2 : ({s}GroupOf a * {G} + {s}GroupOf b) % {G} = {s}GroupOf b := by omega
    simpa [e1, e2] using h
  -- the block certificate
  have hS : {s}TileS n = ({s}Group ({s}TileRow n)).size + 2 := ({s}Tile_shape ⟨n, hn⟩).1
  have hshape := ({s}Tile_shape ⟨n, hn⟩).2
  simp only at hshape
  rw [natAll_eq_true] at hshape
  have hsz := hshape j hj
  simp only [Bool.and_eq_true, Nat.ble_eq] at hsz
  have hflag := {s}Tile_flags ⟨n, hn⟩
  simp only at hflag
  rw [natAll_eq_true] at hflag
  have hf := hflag j hj
  simp only [Nat.beq_eq] at hf
  have hwt := {s}Tile_weight ⟨n, hn⟩
  simp only at hwt
  rw [natAll_eq_true] at hwt
  have hw := hwt j hj
  simp only [Nat.ble_eq] at hw
  have hblock := {s}Tile_block hn hj
  rw [hr, hc] at hblock hsz
  rw [hr] at hS
  have hne : slot ({s}TileW n) j ({s}TileLit n) ≠ 0 := by
    intro h0'
    rw [h0'] at hf
    simp [slot_eq] at hf
  rw [hblock] at hne hw
  have hΓ := sum_abs_weightReal_le (by omega) (by omega) hne
  have hΓ' : ∑ k ∈ range 768, ∑ j' ∈ range (fpCount G.kind G'.kind), |weightReal G G' k j'| ≤
      ({s}WeightBound : ℝ) / 2 ^ 48 := by
    refine hΓ.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast hw
  -- the node factors
  have hA : ∀ k < 768, ∀ j' < fpCount G.kind G'.kind, |basisFrameRadial 32 G.kind G.degree
      ({s}Root a) (nodeR k) (fpI G.kind G'.kind j') -
        {s}Kappa a * rowFactor {s}NodeRowE G G' x k j'| ≤ |{s}Kappa a| * (1 / 2 ^ 48) := by
    intro k hk j' hj'
    have hp : k / 32 < 24 := by omega
    have h := {s}Node_le a (I := fpI G.kind G'.kind j') hp ⟨k % 32, Nat.mod_lt _ (by norm_num)⟩
    obtain ⟨hw1, hw2⟩ := fp_row_facts hj' ({s}Root a)
    rw [← hkA, ← hdA, hw1, hw2] at h
    unfold rowFactor nodeRowAt nodeR {s}Kappa
    rw [← hkA, hsA]
    exact h
  have hB : ∀ k < 768, ∀ j' < fpCount G.kind G'.kind, |basisFrameRadial 32 G'.kind G'.degree
      ({s}Root b) (nodeR k) (fpJ G.kind G'.kind j') -
        {s}Kappa b * colFactor {s}NodeRowE G G' y k j'| ≤ |{s}Kappa b| * (1 / 2 ^ 48) := by
    intro k hk j' hj'
    have hp : k / 32 < 24 := by omega
    have h := {s}Node_le b (I := fpJ G.kind G'.kind j') hp ⟨k % 32, Nat.mod_lt _ (by norm_num)⟩
    obtain ⟨hw1, hw2⟩ := fp_col_facts hj' ({s}Root b)
    rw [← hkB, ← hdB, hw1, hw2] at h
    unfold colFactor nodeRowAt nodeR {s}Kappa
    rw [← hkB, hsB]
    exact h
  have hμ : ∀ k < 768, ∀ j' < fpCount G.kind G'.kind, |rowFactor {s}NodeRowE G G' x k j'| ≤
      ({s}NodeMag a : ℝ) / 2 ^ 48 := by
    intro k hk j' hj'
    have h := abs_{s}NodeRowE_sub_le (fpRow_lt G.kind G'.kind hj') (by omega : k / 32 < 24)
      (Nat.mod_lt k (by norm_num : 32 > 0)) a.isLt
    unfold rowFactor nodeRowAt
    rw [hsA, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have hμ' : ∀ k < 768, ∀ j' < fpCount G.kind G'.kind, |colFactor {s}NodeRowE G G' y k j'| ≤
      ({s}NodeMag b : ℝ) / 2 ^ 48 := by
    intro k hk j' hj'
    have h := abs_{s}NodeRowE_sub_le (fpCol_lt G.kind G'.kind hj') (by omega : k / 32 < 24)
      (Nat.mod_lt k (by norm_num : 32 > 0)) b.isLt
    unfold colFactor nodeRowAt
    rw [hsB, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have hP : BasisParameters G.kind G.degree ({s}Root a) := by
    rw [hkA, hdA]; exact basisParameters_{s}Root a
  have hP' : BasisParameters G'.kind G'.degree ({s}Root b) := by
    rw [hkB, hdB]; exact basisParameters_{s}Root b
  have hamp : ∑ i, basisRadialAmplitude G.kind G.degree ({s}Root a) i ≤
      |{s}Kappa a| * ({s}QAmp a : ℝ) := by rw [hkA, hdA]; exact {s}Amp_le a
  have hamp' : ∑ i, basisRadialAmplitude G'.kind G'.degree ({s}Root b) i ≤
      |{s}Kappa b| * ({s}QAmp b : ℝ) := by rw [hkB, hdB]; exact {s}Amp_le b
  have hrate : basisRadialRate 32 G.degree ({s}Root a) +
      basisRadialRate 32 G'.degree ({s}Root b) ≤ 25 / 2 := by
    rw [hdA, hdB]
    linarith [{s}Rate_le a, {s}Rate_le b]
  have h := integral_block_entry_le hP hP' hlA hlB hang hA hB hμ hμ' (by positivity)
    (by positivity) hΓ' hamp hamp' hrate
  unfold ballCompensationMatrix {s}BasisFunction
  simp only [Matrix.of_apply]
  rw [← hkA, ← hdA, ← hkB, ← hdB]
  exact h

/-- **Certified entries of the {s} pairing matrix.** -/
theorem {s}Q_mem (a b : Fin {N}) :
    |ballCompensationMatrix (fun k ↦ {s}BasisFunction k ({s}Root k)) a b - {s}QValue a b| ≤
      {s}QError a b := by
  have hspec := {s}QEntry_spec a b
  obtain ⟨hgA, -, -, -, -⟩ := {s}GroupOf_spec a
  obtain ⟨hgB, -, -, -, -⟩ := {s}GroupOf_spec b
  obtain ⟨hn, hj, h0, h1⟩ := {s}Loc_spec ⟨_, hgA⟩ ⟨_, hgB⟩
  simp only at hn hj h0 h1
  have hidx := {s}TileIdxTable_spec ⟨_, hn⟩
  simp only at hidx
  have hk0 := {s}Kappa_nonneg a
  have hk1 := {s}Kappa_nonneg b
  -- the stored entry against the exact block sum
  have hround : |2 * π * ({s}Kappa a * {s}Kappa b * (({s}QExact a b : ℝ) / 2 ^ 144)) -
      {s}QValue a b| ≤ 2 * π * (|{s}Kappa a * {s}Kappa b| * (1 / 2 ^ 36)) := by
    unfold {s}QValue
    have e : 2 * π * ({s}Kappa a * {s}Kappa b * (({s}QExact a b : ℝ) / 2 ^ 144)) -
        2 * π * {s}Kappa a * {s}Kappa b * {s}QEntry a b / 2 ^ 35 =
        2 * π * ({s}Kappa a * {s}Kappa b) * ((({s}QExact a b : ℝ) / 2 ^ 109 -
          {s}QEntry a b) / 2 ^ 35) := by ring
    rw [e, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 35), abs_sub_comm]
    have : |({s}QEntry a b : ℝ) - ({s}QExact a b : ℝ) / 2 ^ 109| / 2 ^ 35 ≤ 1 / 2 ^ 36 := by
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ 1 / 2 := hspec
        _ = 1 / 2 ^ 36 * 2 ^ 35 := by norm_num
    calc 2 * π * |{s}Kappa a * {s}Kappa b| * (|({s}QEntry a b : ℝ) - ({s}QExact a b : ℝ) /
          2 ^ 109| / 2 ^ 35) ≤ 2 * π * |{s}Kappa a * {s}Kappa b| * (1 / 2 ^ 36) := by gcongr
      _ = _ := by ring
  -- the block bound in the orientation of the block
  have hblk : |ballCompensationMatrix (fun k ↦ {s}BasisFunction k ({s}Root k)) a b -
      2 * π * ({s}Kappa a * {s}Kappa b * (({s}QExact a b : ℝ) / 2 ^ 144))| ≤
      2 * π * (|{s}Kappa a * {s}Kappa b| * ((1 / 2 ^ 48 * ((({s}NodeMag b : ℝ) / 2 ^ 48) +
        1 / 2 ^ 48) + ({s}NodeMag a : ℝ) / 2 ^ 48 * (1 / 2 ^ 48)) *
          (({s}WeightBound : ℝ) / 2 ^ 48 + 3072 * (900 / 2 ^ 48)) +
        3072 * (900 / 2 ^ 48) * ((({s}NodeMag a : ℝ) / 2 ^ 48) * (({s}NodeMag b : ℝ) / 2 ^ 48)) +
          ({s}QAmp a : ℝ) * ({s}QAmp b : ℝ) / 2 ^ 44)) := by
    by_cases hsw : {s}LocSwap ({s}GroupOf a) ({s}GroupOf b) = 0
    · obtain ⟨hr, hc⟩ := h0 hsw
      rw [hidx] at hc
      have h := {s}_block_entry_le hn hj hr hc
      unfold {s}QExact
      simp only [hsw, ↓reduceIte]
      exact h
    · obtain ⟨hr, hc⟩ := h1 hsw
      rw [hidx] at hc
      have h := {s}_block_entry_le (a := b) (b := a) hn hj hr hc
      unfold {s}QExact
      simp only [hsw, ↓reduceIte]
      rw [ballCompensationMatrix_comm, mul_comm ({s}Kappa a) ({s}Kappa b)]
      refine h.trans (le_of_eq ?_)
      ring
  refine (abs_sub_le _ _ _).trans ((add_le_add hblk hround).trans (le_of_eq ?_))
  unfold {s}QError {s}QMag {s}QEpsA {s}QEpsR {s}QEpsB {s}QEpsN
  push_cast
  ring

end NavierStokes.Nonuniqueness.Ball
'''
    open(f'{ROOT}/{S}.lean', 'w').write(text)
print('ok')
