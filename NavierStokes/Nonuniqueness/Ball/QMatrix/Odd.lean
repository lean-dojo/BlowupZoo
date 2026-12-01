/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles
public import NavierStokes.Nonuniqueness.Ball.QMatrix.BlockWeight
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddModeBounds
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddNodeMag
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddAngular.C0
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddAngular.C1
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddAngular.C2
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddAngular.C3
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddAngular.C4
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddAngular.C5
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddAngular.C6
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddAngular.C7
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddAngular.C8
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddAngular.C9
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddAngular.C10
public import NavierStokes.Nonuniqueness.Ball.CaptureMatrices
public import NavierStokes.Nonuniqueness.Ball.ApproximateEigenfunctions
public import NavierStokes.Nonuniqueness.Ball.RadialNodeValues
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.BlockWeight
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddAngularPairs
import NavierStokes.Nonuniqueness.Ball.RootBasisParameters

/-!
# The certified pairing matrix of the odd modes

For the trial family `fun k ↦ oddBasisFunction k (oddRoot k)` of the odd sector,
`oddQ_mem` bounds every entry of `ballCompensationMatrix` against the stored entry:
`|A_ab - oddQValue a b| ≤ oddQError a b` with

* `oddQValue a b = 2π κ_a κ_b oddQEntry a b / 2 ^ 35` (`oddQEntry` on the grid `2 ^ (-35)` of the
  reduced pairing, `κ_a = oddKappa a` the frame weight of the mode);
* `oddQError a b = 2π |κ_a κ_b| (ε_A μ_a μ_b + ε_R ā_a ā_b + ε_N (μ_a + μ_b) + ε_B)` with the
  rational magnitude bounds `μ_a = oddQMag a` of the node factors, the amplitude bounds
  `ā_a = oddQAmp a` and the constants `oddQEpsA`, `oddQEpsR`, `oddQEpsN`, `oddQEpsB`.

The proof applies `integral_block_entry_le` to the block holding the two modes, with the angular
checks of the shards `OddAngular.C*`, the node bounds `abs_basisFrameRadial_oddNode_sub_le`, the
magnitudes `oddNodeMag`, the amplitudes and rates of `oddModeCheck_all`, and the stored weight
sums of the block certificates (`oddTile_weight`); for the blocks stored as `(gB, gA)` it uses the
symmetry of the pairing.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Fluid.Stokes.Ball NavierStokes.SpectralProfile Finset Real
open scoped RealInnerProductSpace

/-! ### Checks -/

/-- For every flattened index `q < 9025` of two odd groups, a pair with a stored block
passes the angular-row check; `oddAngularAt` accepts pairs without a stored block. -/
theorem oddAngular_all (q : ℕ) (hq : q < 9025) : oddAngularAt q = true := by
  by_cases h0 : q < 327
  · have h := oddAngularCheck0 ⟨q - 0, by omega⟩
    simp only at h
    rwa [show 0 + (q - 0) = q by omega] at h
  by_cases h1 : q < 700
  · have h := oddAngularCheck1 ⟨q - 327, by omega⟩
    simp only at h
    rwa [show 327 + (q - 327) = q by omega] at h
  by_cases h2 : q < 1110
  · have h := oddAngularCheck2 ⟨q - 700, by omega⟩
    simp only at h
    rwa [show 700 + (q - 700) = q by omega] at h
  by_cases h3 : q < 1564
  · have h := oddAngularCheck3 ⟨q - 1110, by omega⟩
    simp only at h
    rwa [show 1110 + (q - 1110) = q by omega] at h
  by_cases h4 : q < 2123
  · have h := oddAngularCheck4 ⟨q - 1564, by omega⟩
    simp only at h
    rwa [show 1564 + (q - 1564) = q by omega] at h
  by_cases h5 : q < 2803
  · have h := oddAngularCheck5 ⟨q - 2123, by omega⟩
    simp only at h
    rwa [show 2123 + (q - 2123) = q by omega] at h
  by_cases h6 : q < 4131
  · have h := oddAngularCheck6 ⟨q - 2803, by omega⟩
    simp only at h
    rwa [show 2803 + (q - 2803) = q by omega] at h
  by_cases h7 : q < 5221
  · have h := oddAngularCheck7 ⟨q - 4131, by omega⟩
    simp only at h
    rwa [show 4131 + (q - 4131) = q by omega] at h
  by_cases h8 : q < 6121
  · have h := oddAngularCheck8 ⟨q - 5221, by omega⟩
    simp only at h
    rwa [show 5221 + (q - 5221) = q by omega] at h
  by_cases h9 : q < 7543
  · have h := oddAngularCheck9 ⟨q - 6121, by omega⟩
    simp only at h
    rwa [show 6121 + (q - 6121) = q by omega] at h
  have h := oddAngularCheck10 ⟨q - 7543, by omega⟩
  simp only at h
  rwa [show 7543 + (q - 7543) = q by omega] at h

/-- Every block of a tile has its pair of groups in the angular pair set. -/
theorem oddTile_hasBlock : ∀ n : Fin 319, natAll (oddTileL n) (fun j ↦
    oddHasBlock (oddTileRow n * 95 + slot 7 j (oddTileIdx n))) = true := by
  cega [fast, batch := 319]

/-- The stored weight sum of every block certificate is at most `oddWeightBound`. -/
def oddWeightBound : ℕ := 36893488147419103232

/-- In every odd tile `n < 319`, each block's weight sum, decoded by `certWeight` from
its two `64`-bit slots, is at most `36893488147419103232` (`2^65`). -/
theorem oddTile_weight : ∀ n : Fin 319, natAll (oddTileL n) (fun j ↦
    Nat.ble (certWeight (slot (oddTileW n) j (oddTileLit n))) oddWeightBound) = true := by
  cega [fast, batch := 8]

/-- Each of the `95` odd mode groups has angular degree below `100`, the range of the
stored angular rows. -/
theorem oddGroup_degree : ∀ g : Fin 95, (oddGroup g).degree < 100 := by
  cega [fast, batch := 95]

/-! ### The modes -/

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

/-- The frame weight `κ` of the odd mode `a`. -/
def oddKappa (a : Fin 1260) : ℝ :=
  radialFrameWeight (oddMode a).kind (oddRoot a)
    (if (oddMode a).kind = .meridional then 0 else 2)

/-- The radial frame weight `oddKappa a` is nonnegative for every odd mode `a < 1260`,
including the zero-root branch when present. -/
theorem oddKappa_nonneg (a : Fin 1260) : 0 ≤ oddKappa a := by
  unfold oddKappa
  rcases (oddMode a).kind with _ | _ <;> simp only [radialFrameWeight] <;>
    split_ifs <;> positivity

/-- The magnitude bound of the node factors of the odd mode `a`. -/
def oddQMag (a : Fin 1260) : ℚ := (oddNodeMag a : ℚ) / 2 ^ 48

/-- The amplitude bound of the radial factors of the odd mode `a`. -/
def oddQAmp (a : Fin 1260) : ℚ := (oddAmp a : ℚ) / 2 ^ 20

/-- For every odd mode `a < 1260`, the sum of its three radial-component amplitudes is at
most `|oddKappa a| * oddQAmp a`, where the stored amplitude bound has scale `2^20`. -/
theorem oddAmp_le (a : Fin 1260) :
    ∑ i, basisRadialAmplitude (oddMode a).kind (oddMode a).degree (oddRoot a) i ≤
      |oddKappa a| * (oddQAmp a : ℝ) := by
  obtain ⟨hk, hd, hroot, hzero, -, hc⟩ := oddMode_facts a
  simp only [oddModeCheck, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at hc
  have hamp := hc.1.1.1.1.1
  have hl : 1 ≤ (oddRadialMode a).degree := hc.1.2
  have h := sum_basisRadialAmplitude_le hl hroot hzero
    (if (oddRadialMode a).kind = .meridional then 0 else 2) rfl
  rw [hk, hd] at h
  rw [abs_of_nonneg (oddKappa_nonneg a)]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (oddKappa_nonneg a))
  have : ((radialAmpBound (oddRadialMode a) : ℚ) : ℝ) ≤ (((oddAmp a : ℚ) / 2 ^ 20 : ℚ) : ℝ) :=
    Rat.cast_le.mpr hamp
  simpa [oddQAmp] using this

/-- Every odd mode `a < 1260` has `basisRadialRate` at radius `32` at most `25/4`, as
required by the composite radial quadrature error bound. -/
theorem oddRate_le (a : Fin 1260) :
    basisRadialRate 32 (oddMode a).degree (oddRoot a) ≤ 25 / 4 := by
  obtain ⟨-, hd, -, -, habs, hc⟩ := oddMode_facts a
  simp only [oddModeCheck, Bool.and_eq_true, Nat.ble_eq] at hc
  have h := hc.1.1.2
  unfold basisRadialRate
  rw [← hd]
  have h' : ((oddRadialMode a).numerator + 1 : ℝ) ≤
      (200 - (oddRadialMode a).degree : ℕ) * 2 ^ 64 := by exact_mod_cast h
  have hle : (oddRadialMode a).degree ≤ 200 := by
    by_contra hlt
    rw [Nat.sub_eq_zero_of_le (by omega)] at h
    omega
  push_cast [hle] at h'
  rw [div_le_iff₀ (by norm_num)]
  have : |oddRoot a| ≤ 200 - (oddRadialMode a).degree := by
    refine habs.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

set_option exponentiation.threshold 400 in
/-- The node values of the odd mode `a` for a frame index of its family. -/
theorem oddNode_le (a : Fin 1260) {I : Fin 3} {p : ℕ} (hp : p < 24) (i : Fin 32) :
    |basisFrameRadial 32 (oddMode a).kind (oddMode a).degree (oddRoot a)
        (radialRule.panelNode 0 32 24 p i) I -
      radialFrameWeight (oddMode a).kind (oddRoot a) I *
        (((slot 210 a (oddNodeRowE (min (radialFrameComponent (oddMode a).kind I) 1) p i) : ℝ) -
          2 ^ 61) / 2 ^ 48)| ≤
      |radialFrameWeight (oddMode a).kind (oddRoot a) I| * (1 / 2 ^ 48) := by
  have h := abs_basisFrameRadial_oddNode_sub_le hp i a I
  obtain ⟨-, -, -, -, -, hc⟩ := oddMode_facts a
  simp only [oddModeCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hL0 := hc.1.1.1.1.2
  have hL1 := hc.1.1.1.2
  have hcomp : min (radialFrameComponent (oddMode a).kind I) 1 < 2 := by omega
  have hs := oddNodeRowE_signedSlot hcomp hp i.isLt a.isLt
  have hs' : ((slot 210 a (oddNodeRowE (min (radialFrameComponent (oddMode a).kind I) 1) p i) :
      ℝ) - 2 ^ 61) = (signedSlot radialNodeWidth a
        (oddRadialNodeValue (min (radialFrameComponent (oddMode a).kind I) 1) p i) : ℝ) := by
    have h1 : (signedSlot 80 a (oddRadialNodeValue (min (radialFrameComponent (oddMode a).kind I)
        1) p i % 2 ^ (80 * 1260)) : ℤ) = signedSlot radialNodeWidth a (oddRadialNodeValue
          (min (radialFrameComponent (oddMode a).kind I) 1) p i) := by
      unfold signedSlot
      rw [slot_mod_two_pow a.isLt]
    rw [← h1, ← hs]
    push_cast
    ring
  rw [hs']
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  set c := min (radialFrameComponent (oddMode a).kind I) 1
  have hL : radialRootLipschitz (oddRadialMode a) ((oddRadialMode a).root radialRootExponent)
      radialRootError c ≤ 2 ^ 14 := by
    have e := radialLipschitzQ_eq (oddRadialMode a) c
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
      radialRootLipschitz (oddRadialMode a) ((oddRadialMode a).root radialRootExponent)
        radialRootError c) ≤ 2 ^ 312 * (1 / 2 ^ 64 * 2 ^ 14) := by
    rw [show radialPowerBits + radialCoeffBits = 312 from rfl,
      show radialRootError = 1 / 2 ^ 64 from rfl]
    gcongr
  rw [show radialNodeShift = 264 from rfl, show radialNodeBits = 48 from rfl]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h3 : (radialNodeError + (2 : ℝ) ^ (radialPowerBits + radialCoeffBits) * (radialRootError *
      radialRootLipschitz (oddRadialMode a) ((oddRadialMode a).root radialRootExponent)
        radialRootError c)) / 2 ^ 264 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ 312 * (1 / 2 ^ 64 * 2 ^ 14) = 2 ^ 264 / 4 := by norm_num
    linarith
  linarith

/-! ### The entries -/

/-- The certified value of the entry `(a, b)`. -/
def oddQValue (a b : Fin 1260) : ℝ := 2 * π * oddKappa a * oddKappa b * oddQEntry a b / 2 ^ 35

/-- The node weight error `3072 · 900 / 2 ^ 48` of the entries. -/
def oddQEpsA : ℚ := 3072 * 900 / 2 ^ 48

/-- The remainder constant `2 ^ (-44)` of the composite rule. -/
def oddQEpsR : ℚ := 1 / 2 ^ 44

/-- The constant of the node value errors: `2 ^ (-48) (Γ / 2 ^ 48 + 3072 · 900 / 2 ^ 48)`. -/
def oddQEpsN : ℚ := ((oddWeightBound : ℚ) / 2 ^ 48 + 3072 * 900 / 2 ^ 48) / 2 ^ 48

/-- The constant part: `2 ^ (-48)` times `oddQEpsN`, plus the rounding `2 ^ (-36)` of the
entries. -/
def oddQEpsB : ℚ := oddQEpsN / 2 ^ 48 + 1 / 2 ^ 36

/-- The error bound of the entry `(a, b)`. -/
def oddQError (a b : Fin 1260) : ℝ :=
  2 * π * |oddKappa a * oddKappa b| * ((oddQEpsA : ℝ) * oddQMag a * oddQMag b +
    (oddQEpsR : ℝ) * oddQAmp a * oddQAmp b + (oddQEpsN : ℝ) * (oddQMag a + oddQMag b) +
      (oddQEpsB : ℝ))

/-- **The pairing from one block.** For the modes `a`, `b` of the row and column groups of
block `j` of tile `n`, the pairing is `2π κ_a κ_b blockExact / 2 ^ 144` up to the error of
`integral_block_entry_le`. -/
theorem odd_block_entry_le {a b : Fin 1260} {n j : ℕ} (hn : n < 319) (hj : j < oddTileL n)
    (hr : oddTileRow n = oddGroupOf a) (hc : slot 7 j (oddTileIdx n) = oddGroupOf b) :
    |ballCompensationMatrix (fun k ↦ oddBasisFunction k (oddRoot k)) a b -
        2 * π * (oddKappa a * oddKappa b * ((blockExact oddNodeRowE (oddGroup (oddGroupOf a))
          (oddGroup (oddGroupOf b)) (blockAngularRows (oddGroup (oddGroupOf a))
            (oddGroup (oddGroupOf b))) (oddMode a).column (oddMode b).column : ℝ) / 2 ^ 144))| ≤
      2 * π * (|oddKappa a * oddKappa b| * ((1 / 2 ^ 48 * (((oddNodeMag b : ℝ) / 2 ^ 48) +
        1 / 2 ^ 48) + (oddNodeMag a : ℝ) / 2 ^ 48 * (1 / 2 ^ 48)) *
          ((oddWeightBound : ℝ) / 2 ^ 48 + 3072 * (900 / 2 ^ 48)) +
        3072 * (900 / 2 ^ 48) * (((oddNodeMag a : ℝ) / 2 ^ 48) * ((oddNodeMag b : ℝ) / 2 ^ 48)) +
          (oddQAmp a : ℝ) * (oddQAmp b : ℝ) / 2 ^ 44)) := by
  obtain ⟨hgA, hkA, hdA, hsA, hxA⟩ := oddGroupOf_spec a
  obtain ⟨hgB, hkB, hdB, hsB, hxB⟩ := oddGroupOf_spec b
  set G := oddGroup (oddGroupOf a) with hG
  set G' := oddGroup (oddGroupOf b) with hG'
  set x := (oddMode a).column
  set y := (oddMode b).column
  have hlA : G.degree < 100 := oddGroup_degree ⟨_, hgA⟩
  have hlB : G'.degree < 100 := oddGroup_degree ⟨_, hgB⟩
  -- the angular check of the block
  have hang : blockAngularCheck G G' = true := by
    have hq : oddGroupOf a * 95 + oddGroupOf b < 9025 := by nlinarith
    have h := oddAngular_all _ hq
    have hb := oddTile_hasBlock ⟨n, hn⟩
    simp only at hb
    rw [natAll_eq_true] at hb
    have hb' := hb j hj
    rw [hr, hc] at hb'
    unfold oddAngularAt at h
    rw [hb'] at h
    have e1 : (oddGroupOf a * 95 + oddGroupOf b) / 95 = oddGroupOf a := by omega
    have e2 : (oddGroupOf a * 95 + oddGroupOf b) % 95 = oddGroupOf b := by omega
    simpa [e1, e2] using h
  -- the block certificate
  have hS : oddTileS n = (oddGroup (oddTileRow n)).size + 2 := (oddTile_shape ⟨n, hn⟩).1
  have hshape := (oddTile_shape ⟨n, hn⟩).2
  simp only at hshape
  rw [natAll_eq_true] at hshape
  have hsz := hshape j hj
  simp only [Bool.and_eq_true, Nat.ble_eq] at hsz
  have hflag := oddTile_flags ⟨n, hn⟩
  simp only at hflag
  rw [natAll_eq_true] at hflag
  have hf := hflag j hj
  simp only [Nat.beq_eq] at hf
  have hwt := oddTile_weight ⟨n, hn⟩
  simp only at hwt
  rw [natAll_eq_true] at hwt
  have hw := hwt j hj
  simp only [Nat.ble_eq] at hw
  have hblock := oddTile_block hn hj
  rw [hr, hc] at hblock hsz
  rw [hr] at hS
  have hne : slot (oddTileW n) j (oddTileLit n) ≠ 0 := by
    intro h0'
    rw [h0'] at hf
    simp [slot_eq] at hf
  rw [hblock] at hne hw
  have hΓ := sum_abs_weightReal_le (by omega) (by omega) hne
  have hΓ' : ∑ k ∈ range 768, ∑ j' ∈ range (fpCount G.kind G'.kind), |weightReal G G' k j'| ≤
      (oddWeightBound : ℝ) / 2 ^ 48 := by
    refine hΓ.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast hw
  -- the node factors
  have hA : ∀ k < 768, ∀ j' < fpCount G.kind G'.kind, |basisFrameRadial 32 G.kind G.degree
      (oddRoot a) (nodeR k) (fpI G.kind G'.kind j') -
        oddKappa a * rowFactor oddNodeRowE G G' x k j'| ≤ |oddKappa a| * (1 / 2 ^ 48) := by
    intro k hk j' hj'
    have hp : k / 32 < 24 := by omega
    have h := oddNode_le a (I := fpI G.kind G'.kind j') hp ⟨k % 32, Nat.mod_lt _ (by norm_num)⟩
    obtain ⟨hw1, hw2⟩ := fp_row_facts hj' (oddRoot a)
    rw [← hkA, ← hdA, hw1, hw2] at h
    unfold rowFactor nodeRowAt nodeR oddKappa
    rw [← hkA, hsA]
    exact h
  have hB : ∀ k < 768, ∀ j' < fpCount G.kind G'.kind, |basisFrameRadial 32 G'.kind G'.degree
      (oddRoot b) (nodeR k) (fpJ G.kind G'.kind j') -
        oddKappa b * colFactor oddNodeRowE G G' y k j'| ≤ |oddKappa b| * (1 / 2 ^ 48) := by
    intro k hk j' hj'
    have hp : k / 32 < 24 := by omega
    have h := oddNode_le b (I := fpJ G.kind G'.kind j') hp ⟨k % 32, Nat.mod_lt _ (by norm_num)⟩
    obtain ⟨hw1, hw2⟩ := fp_col_facts hj' (oddRoot b)
    rw [← hkB, ← hdB, hw1, hw2] at h
    unfold colFactor nodeRowAt nodeR oddKappa
    rw [← hkB, hsB]
    exact h
  have hμ : ∀ k < 768, ∀ j' < fpCount G.kind G'.kind, |rowFactor oddNodeRowE G G' x k j'| ≤
      (oddNodeMag a : ℝ) / 2 ^ 48 := by
    intro k hk j' hj'
    have h := abs_oddNodeRowE_sub_le (fpRow_lt G.kind G'.kind hj') (by omega : k / 32 < 24)
      (Nat.mod_lt k (by norm_num : 32 > 0)) a.isLt
    unfold rowFactor nodeRowAt
    rw [hsA, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have hμ' : ∀ k < 768, ∀ j' < fpCount G.kind G'.kind, |colFactor oddNodeRowE G G' y k j'| ≤
      (oddNodeMag b : ℝ) / 2 ^ 48 := by
    intro k hk j' hj'
    have h := abs_oddNodeRowE_sub_le (fpCol_lt G.kind G'.kind hj') (by omega : k / 32 < 24)
      (Nat.mod_lt k (by norm_num : 32 > 0)) b.isLt
    unfold colFactor nodeRowAt
    rw [hsB, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have hP : BasisParameters G.kind G.degree (oddRoot a) := by
    rw [hkA, hdA]; exact basisParameters_oddRoot a
  have hP' : BasisParameters G'.kind G'.degree (oddRoot b) := by
    rw [hkB, hdB]; exact basisParameters_oddRoot b
  have hamp : ∑ i, basisRadialAmplitude G.kind G.degree (oddRoot a) i ≤
      |oddKappa a| * (oddQAmp a : ℝ) := by rw [hkA, hdA]; exact oddAmp_le a
  have hamp' : ∑ i, basisRadialAmplitude G'.kind G'.degree (oddRoot b) i ≤
      |oddKappa b| * (oddQAmp b : ℝ) := by rw [hkB, hdB]; exact oddAmp_le b
  have hrate : basisRadialRate 32 G.degree (oddRoot a) +
      basisRadialRate 32 G'.degree (oddRoot b) ≤ 25 / 2 := by
    rw [hdA, hdB]
    linarith [oddRate_le a, oddRate_le b]
  have h := integral_block_entry_le hP hP' hlA hlB hang hA hB hμ hμ' (by positivity)
    (by positivity) hΓ' hamp hamp' hrate
  unfold ballCompensationMatrix oddBasisFunction
  simp only [Matrix.of_apply]
  rw [← hkA, ← hdA, ← hkB, ← hdB]
  exact h

/-- **Certified entries of the odd pairing matrix.** -/
theorem oddQ_mem (a b : Fin 1260) :
    |ballCompensationMatrix (fun k ↦ oddBasisFunction k (oddRoot k)) a b - oddQValue a b| ≤
      oddQError a b := by
  have hspec := oddQEntry_spec a b
  obtain ⟨hgA, -, -, -, -⟩ := oddGroupOf_spec a
  obtain ⟨hgB, -, -, -, -⟩ := oddGroupOf_spec b
  obtain ⟨hn, hj, h0, h1⟩ := oddLoc_spec ⟨_, hgA⟩ ⟨_, hgB⟩
  simp only at hn hj h0 h1
  have hidx := oddTileIdxTable_spec ⟨_, hn⟩
  simp only at hidx
  have hk0 := oddKappa_nonneg a
  have hk1 := oddKappa_nonneg b
  -- the stored entry against the exact block sum
  have hround : |2 * π * (oddKappa a * oddKappa b * ((oddQExact a b : ℝ) / 2 ^ 144)) -
      oddQValue a b| ≤ 2 * π * (|oddKappa a * oddKappa b| * (1 / 2 ^ 36)) := by
    unfold oddQValue
    have e : 2 * π * (oddKappa a * oddKappa b * ((oddQExact a b : ℝ) / 2 ^ 144)) -
        2 * π * oddKappa a * oddKappa b * oddQEntry a b / 2 ^ 35 =
        2 * π * (oddKappa a * oddKappa b) * (((oddQExact a b : ℝ) / 2 ^ 109 -
          oddQEntry a b) / 2 ^ 35) := by ring
    rw [e, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 35), abs_sub_comm]
    have : |(oddQEntry a b : ℝ) - (oddQExact a b : ℝ) / 2 ^ 109| / 2 ^ 35 ≤ 1 / 2 ^ 36 := by
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ 1 / 2 := hspec
        _ = 1 / 2 ^ 36 * 2 ^ 35 := by norm_num
    calc 2 * π * |oddKappa a * oddKappa b| * (|(oddQEntry a b : ℝ) - (oddQExact a b : ℝ) /
          2 ^ 109| / 2 ^ 35) ≤ 2 * π * |oddKappa a * oddKappa b| * (1 / 2 ^ 36) := by gcongr
      _ = _ := by ring
  -- the block bound in the orientation of the block
  have hblk : |ballCompensationMatrix (fun k ↦ oddBasisFunction k (oddRoot k)) a b -
      2 * π * (oddKappa a * oddKappa b * ((oddQExact a b : ℝ) / 2 ^ 144))| ≤
      2 * π * (|oddKappa a * oddKappa b| * ((1 / 2 ^ 48 * (((oddNodeMag b : ℝ) / 2 ^ 48) +
        1 / 2 ^ 48) + (oddNodeMag a : ℝ) / 2 ^ 48 * (1 / 2 ^ 48)) *
          ((oddWeightBound : ℝ) / 2 ^ 48 + 3072 * (900 / 2 ^ 48)) +
        3072 * (900 / 2 ^ 48) * (((oddNodeMag a : ℝ) / 2 ^ 48) * ((oddNodeMag b : ℝ) / 2 ^ 48)) +
          (oddQAmp a : ℝ) * (oddQAmp b : ℝ) / 2 ^ 44)) := by
    by_cases hsw : oddLocSwap (oddGroupOf a) (oddGroupOf b) = 0
    · obtain ⟨hr, hc⟩ := h0 hsw
      rw [hidx] at hc
      have h := odd_block_entry_le hn hj hr hc
      unfold oddQExact
      simp only [hsw, ↓reduceIte]
      exact h
    · obtain ⟨hr, hc⟩ := h1 hsw
      rw [hidx] at hc
      have h := odd_block_entry_le (a := b) (b := a) hn hj hr hc
      unfold oddQExact
      simp only [hsw, ↓reduceIte]
      rw [ballCompensationMatrix_comm, mul_comm (oddKappa a) (oddKappa b)]
      refine h.trans (le_of_eq ?_)
      ring
  refine (abs_sub_le _ _ _).trans ((add_le_add hblk hround).trans (le_of_eq ?_))
  unfold oddQError oddQMag oddQEpsA oddQEpsR oddQEpsB oddQEpsN
  push_cast
  ring

end NavierStokes.Nonuniqueness.Ball
