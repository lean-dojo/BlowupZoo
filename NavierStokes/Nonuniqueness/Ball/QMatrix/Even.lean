/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles
public import NavierStokes.Nonuniqueness.Ball.QMatrix.BlockWeight
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenModeBounds
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenNodeMag
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenAngular.C0
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenAngular.C1
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenAngular.C2
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenAngular.C3
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenAngular.C4
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenAngular.C5
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenAngular.C6
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenAngular.C7
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenAngular.C8
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenAngular.C9
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenAngular.C10
public import NavierStokes.Nonuniqueness.Ball.CaptureMatrices
public import NavierStokes.Nonuniqueness.Ball.ApproximateEigenfunctions
public import NavierStokes.Nonuniqueness.Ball.RadialNodeValues
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.BlockWeight
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenAngularPairs
import NavierStokes.Nonuniqueness.Ball.RootBasisParameters

/-!
# The certified pairing matrix of the even modes

For the trial family `fun k ↦ evenBasisFunction k (evenRoot k)` of the even sector,
`evenQ_mem` bounds every entry of `ballCompensationMatrix` against the stored entry:
`|A_ab - evenQValue a b| ≤ evenQError a b` with

* `evenQValue a b = 2π κ_a κ_b evenQEntry a b / 2 ^ 35` (`evenQEntry` on the grid `2 ^ (-35)` of the
  reduced pairing, `κ_a = evenKappa a` the frame weight of the mode);
* `evenQError a b = 2π |κ_a κ_b| (ε_A μ_a μ_b + ε_R ā_a ā_b + ε_N (μ_a + μ_b) + ε_B)` with the
  rational magnitude bounds `μ_a = evenQMag a` of the node factors, the amplitude bounds
  `ā_a = evenQAmp a` and the constants `evenQEpsA`, `evenQEpsR`, `evenQEpsN`, `evenQEpsB`.

The proof applies `integral_block_entry_le` to the block holding the two modes, with the angular
checks of the shards `EvenAngular.C*`, the node bounds `abs_basisFrameRadial_evenNode_sub_le`, the
magnitudes `evenNodeMag`, the amplitudes and rates of `evenModeCheck_all`, and the stored weight
sums of the block certificates (`evenTile_weight`); for the blocks stored as `(gB, gA)` it uses the
symmetry of the pairing.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Fluid.Stokes.Ball NavierStokes.SpectralProfile Finset Real
open scoped RealInnerProductSpace

/-! ### Checks -/

/-- For every flattened index `q < 9216` of two even groups, a pair with a stored block
passes the angular-row check; `evenAngularAt` accepts pairs without a stored block. -/
theorem evenAngular_all (q : ℕ) (hq : q < 9216) : evenAngularAt q = true := by
  by_cases h0 : q < 330
  · have h := evenAngularCheck0 ⟨q - 0, by omega⟩
    simp only at h
    rwa [show 0 + (q - 0) = q by omega] at h
  by_cases h1 : q < 706
  · have h := evenAngularCheck1 ⟨q - 330, by omega⟩
    simp only at h
    rwa [show 330 + (q - 330) = q by omega] at h
  by_cases h2 : q < 1121
  · have h := evenAngularCheck2 ⟨q - 706, by omega⟩
    simp only at h
    rwa [show 706 + (q - 706) = q by omega] at h
  by_cases h3 : q < 1579
  · have h := evenAngularCheck3 ⟨q - 1121, by omega⟩
    simp only at h
    rwa [show 1121 + (q - 1121) = q by omega] at h
  by_cases h4 : q < 2145
  · have h := evenAngularCheck4 ⟨q - 1579, by omega⟩
    simp only at h
    rwa [show 1579 + (q - 1579) = q by omega] at h
  by_cases h5 : q < 2831
  · have h := evenAngularCheck5 ⟨q - 2145, by omega⟩
    simp only at h
    rwa [show 2145 + (q - 2145) = q by omega] at h
  by_cases h6 : q < 4173
  · have h := evenAngularCheck6 ⟨q - 2831, by omega⟩
    simp only at h
    rwa [show 2831 + (q - 2831) = q by omega] at h
  by_cases h7 : q < 5261
  · have h := evenAngularCheck7 ⟨q - 4173, by omega⟩
    simp only at h
    rwa [show 4173 + (q - 4173) = q by omega] at h
  by_cases h8 : q < 6162
  · have h := evenAngularCheck8 ⟨q - 5261, by omega⟩
    simp only at h
    rwa [show 5261 + (q - 5261) = q by omega] at h
  by_cases h9 : q < 7435
  · have h := evenAngularCheck9 ⟨q - 6162, by omega⟩
    simp only at h
    rwa [show 6162 + (q - 6162) = q by omega] at h
  have h := evenAngularCheck10 ⟨q - 7435, by omega⟩
  simp only at h
  rwa [show 7435 + (q - 7435) = q by omega] at h

/-- Every block of a tile has its pair of groups in the angular pair set. -/
theorem evenTile_hasBlock : ∀ n : Fin 319, natAll (evenTileL n) (fun j ↦
    evenHasBlock (evenTileRow n * 96 + slot 7 j (evenTileIdx n))) = true := by
  cega [fast, batch := 319]

/-- The stored weight sum of every block certificate is at most `evenWeightBound`. -/
def evenWeightBound : ℕ := 36893488147419103232

/-- In every even tile `n < 319`, each block's weight sum, decoded by `certWeight` from
its two `64`-bit slots, is at most `36893488147419103232` (`2^65`). -/
theorem evenTile_weight : ∀ n : Fin 319, natAll (evenTileL n) (fun j ↦
    Nat.ble (certWeight (slot (evenTileW n) j (evenTileLit n))) evenWeightBound) = true := by
  cega [fast, batch := 8]

/-- Each of the `96` even mode groups has angular degree below `100`, the range of the
stored angular rows. -/
theorem evenGroup_degree : ∀ g : Fin 96, (evenGroup g).degree < 100 := by
  cega [fast, batch := 96]

/-! ### The modes -/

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

/-- The frame weight `κ` of the even mode `a`. -/
def evenKappa (a : Fin 1257) : ℝ :=
  radialFrameWeight (evenMode a).kind (evenRoot a)
    (if (evenMode a).kind = .meridional then 0 else 2)

/-- The radial frame weight `evenKappa a` is nonnegative for every even mode `a < 1257`,
including the zero-root branch when present. -/
theorem evenKappa_nonneg (a : Fin 1257) : 0 ≤ evenKappa a := by
  unfold evenKappa
  rcases (evenMode a).kind with _ | _ <;> simp only [radialFrameWeight] <;>
    split_ifs <;> positivity

/-- The magnitude bound of the node factors of the even mode `a`. -/
def evenQMag (a : Fin 1257) : ℚ := (evenNodeMag a : ℚ) / 2 ^ 48

/-- The amplitude bound of the radial factors of the even mode `a`. -/
def evenQAmp (a : Fin 1257) : ℚ := (evenAmp a : ℚ) / 2 ^ 20

/-- For every even mode `a < 1257`, the sum of its three radial-component amplitudes is at
most `|evenKappa a| * evenQAmp a`, where the stored amplitude bound has scale `2^20`. -/
theorem evenAmp_le (a : Fin 1257) :
    ∑ i, basisRadialAmplitude (evenMode a).kind (evenMode a).degree (evenRoot a) i ≤
      |evenKappa a| * (evenQAmp a : ℝ) := by
  obtain ⟨hk, hd, hroot, hzero, -, hc⟩ := evenMode_facts a
  simp only [evenModeCheck, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at hc
  have hamp := hc.1.1.1.1.1
  have hl : 1 ≤ (evenRadialMode a).degree := hc.1.2
  have h := sum_basisRadialAmplitude_le hl hroot hzero
    (if (evenRadialMode a).kind = .meridional then 0 else 2) rfl
  rw [hk, hd] at h
  rw [abs_of_nonneg (evenKappa_nonneg a)]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (evenKappa_nonneg a))
  have : ((radialAmpBound (evenRadialMode a) : ℚ) : ℝ) ≤ (((evenAmp a : ℚ) / 2 ^ 20 : ℚ) : ℝ) :=
    Rat.cast_le.mpr hamp
  simpa [evenQAmp] using this

/-- Every even mode `a < 1257` has `basisRadialRate` at radius `32` at most `25/4`, as
required by the composite radial quadrature error bound. -/
theorem evenRate_le (a : Fin 1257) :
    basisRadialRate 32 (evenMode a).degree (evenRoot a) ≤ 25 / 4 := by
  obtain ⟨-, hd, -, -, habs, hc⟩ := evenMode_facts a
  simp only [evenModeCheck, Bool.and_eq_true, Nat.ble_eq] at hc
  have h := hc.1.1.2
  unfold basisRadialRate
  rw [← hd]
  have h' : ((evenRadialMode a).numerator + 1 : ℝ) ≤
      (200 - (evenRadialMode a).degree : ℕ) * 2 ^ 64 := by exact_mod_cast h
  have hle : (evenRadialMode a).degree ≤ 200 := by
    by_contra hlt
    rw [Nat.sub_eq_zero_of_le (by omega)] at h
    omega
  push_cast [hle] at h'
  rw [div_le_iff₀ (by norm_num)]
  have : |evenRoot a| ≤ 200 - (evenRadialMode a).degree := by
    refine habs.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

set_option exponentiation.threshold 400 in
/-- The node values of the even mode `a` for a frame index of its family. -/
theorem evenNode_le (a : Fin 1257) {I : Fin 3} {p : ℕ} (hp : p < 24) (i : Fin 32) :
    |basisFrameRadial 32 (evenMode a).kind (evenMode a).degree (evenRoot a)
        (radialRule.panelNode 0 32 24 p i) I -
      radialFrameWeight (evenMode a).kind (evenRoot a) I *
        (((slot 210 a (evenNodeRowE (min (radialFrameComponent (evenMode a).kind I) 1) p i) : ℝ) -
          2 ^ 61) / 2 ^ 48)| ≤
      |radialFrameWeight (evenMode a).kind (evenRoot a) I| * (1 / 2 ^ 48) := by
  have h := abs_basisFrameRadial_evenNode_sub_le hp i a I
  obtain ⟨-, -, -, -, -, hc⟩ := evenMode_facts a
  simp only [evenModeCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hL0 := hc.1.1.1.1.2
  have hL1 := hc.1.1.1.2
  have hcomp : min (radialFrameComponent (evenMode a).kind I) 1 < 2 := by omega
  have hs := evenNodeRowE_signedSlot hcomp hp i.isLt a.isLt
  have hs' : ((slot 210 a (evenNodeRowE (min (radialFrameComponent (evenMode a).kind I) 1) p i) :
      ℝ) - 2 ^ 61) = (signedSlot radialNodeWidth a
        (evenRadialNodeValue (min (radialFrameComponent (evenMode a).kind I) 1) p i) : ℝ) := by
    have h1 : (signedSlot 80 a (evenRadialNodeValue (min (radialFrameComponent (evenMode a).kind I)
        1) p i % 2 ^ (80 * 1257)) : ℤ) = signedSlot radialNodeWidth a (evenRadialNodeValue
          (min (radialFrameComponent (evenMode a).kind I) 1) p i) := by
      unfold signedSlot
      rw [slot_mod_two_pow a.isLt]
    rw [← h1, ← hs]
    push_cast
    ring
  rw [hs']
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  set c := min (radialFrameComponent (evenMode a).kind I) 1
  have hL : radialRootLipschitz (evenRadialMode a) ((evenRadialMode a).root radialRootExponent)
      radialRootError c ≤ 2 ^ 14 := by
    have e := radialLipschitzQ_eq (evenRadialMode a) c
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
      radialRootLipschitz (evenRadialMode a) ((evenRadialMode a).root radialRootExponent)
        radialRootError c) ≤ 2 ^ 312 * (1 / 2 ^ 64 * 2 ^ 14) := by
    rw [show radialPowerBits + radialCoeffBits = 312 from rfl,
      show radialRootError = 1 / 2 ^ 64 from rfl]
    gcongr
  rw [show radialNodeShift = 264 from rfl, show radialNodeBits = 48 from rfl]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h3 : (radialNodeError + (2 : ℝ) ^ (radialPowerBits + radialCoeffBits) * (radialRootError *
      radialRootLipschitz (evenRadialMode a) ((evenRadialMode a).root radialRootExponent)
        radialRootError c)) / 2 ^ 264 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ 312 * (1 / 2 ^ 64 * 2 ^ 14) = 2 ^ 264 / 4 := by norm_num
    linarith
  linarith

/-! ### The entries -/

/-- The certified value of the entry `(a, b)`. -/
def evenQValue (a b : Fin 1257) : ℝ := 2 * π * evenKappa a * evenKappa b * evenQEntry a b / 2 ^ 35

/-- The node weight error `3072 · 900 / 2 ^ 48` of the entries. -/
def evenQEpsA : ℚ := 3072 * 900 / 2 ^ 48

/-- The remainder constant `2 ^ (-44)` of the composite rule. -/
def evenQEpsR : ℚ := 1 / 2 ^ 44

/-- The constant of the node value errors: `2 ^ (-48) (Γ / 2 ^ 48 + 3072 · 900 / 2 ^ 48)`. -/
def evenQEpsN : ℚ := ((evenWeightBound : ℚ) / 2 ^ 48 + 3072 * 900 / 2 ^ 48) / 2 ^ 48

/-- The constant part: `2 ^ (-48)` times `evenQEpsN`, plus the rounding `2 ^ (-36)` of the
entries. -/
def evenQEpsB : ℚ := evenQEpsN / 2 ^ 48 + 1 / 2 ^ 36

/-- The error bound of the entry `(a, b)`. -/
def evenQError (a b : Fin 1257) : ℝ :=
  2 * π * |evenKappa a * evenKappa b| * ((evenQEpsA : ℝ) * evenQMag a * evenQMag b +
    (evenQEpsR : ℝ) * evenQAmp a * evenQAmp b + (evenQEpsN : ℝ) * (evenQMag a + evenQMag b) +
      (evenQEpsB : ℝ))

/-- **The pairing from one block.** For the modes `a`, `b` of the row and column groups of
block `j` of tile `n`, the pairing is `2π κ_a κ_b blockExact / 2 ^ 144` up to the error of
`integral_block_entry_le`. -/
theorem even_block_entry_le {a b : Fin 1257} {n j : ℕ} (hn : n < 319) (hj : j < evenTileL n)
    (hr : evenTileRow n = evenGroupOf a) (hc : slot 7 j (evenTileIdx n) = evenGroupOf b) :
    |ballCompensationMatrix (fun k ↦ evenBasisFunction k (evenRoot k)) a b -
        2 * π * (evenKappa a * evenKappa b * ((blockExact evenNodeRowE (evenGroup (evenGroupOf a))
          (evenGroup (evenGroupOf b)) (blockAngularRows (evenGroup (evenGroupOf a))
            (evenGroup (evenGroupOf b))) (evenMode a).column (evenMode b).column : ℝ) / 2 ^ 144))| ≤
      2 * π * (|evenKappa a * evenKappa b| * ((1 / 2 ^ 48 * (((evenNodeMag b : ℝ) / 2 ^ 48) +
        1 / 2 ^ 48) + (evenNodeMag a : ℝ) / 2 ^ 48 * (1 / 2 ^ 48)) *
          ((evenWeightBound : ℝ) / 2 ^ 48 + 3072 * (900 / 2 ^ 48)) +
        3072 * (900 / 2 ^ 48) * (((evenNodeMag a : ℝ) / 2 ^ 48) * ((evenNodeMag b : ℝ) / 2 ^ 48)) +
          (evenQAmp a : ℝ) * (evenQAmp b : ℝ) / 2 ^ 44)) := by
  obtain ⟨hgA, hkA, hdA, hsA, hxA⟩ := evenGroupOf_spec a
  obtain ⟨hgB, hkB, hdB, hsB, hxB⟩ := evenGroupOf_spec b
  set G := evenGroup (evenGroupOf a) with hG
  set G' := evenGroup (evenGroupOf b) with hG'
  set x := (evenMode a).column
  set y := (evenMode b).column
  have hlA : G.degree < 100 := evenGroup_degree ⟨_, hgA⟩
  have hlB : G'.degree < 100 := evenGroup_degree ⟨_, hgB⟩
  -- the angular check of the block
  have hang : blockAngularCheck G G' = true := by
    have hq : evenGroupOf a * 96 + evenGroupOf b < 9216 := by nlinarith
    have h := evenAngular_all _ hq
    have hb := evenTile_hasBlock ⟨n, hn⟩
    simp only at hb
    rw [natAll_eq_true] at hb
    have hb' := hb j hj
    rw [hr, hc] at hb'
    unfold evenAngularAt at h
    rw [hb'] at h
    have e1 : (evenGroupOf a * 96 + evenGroupOf b) / 96 = evenGroupOf a := by omega
    have e2 : (evenGroupOf a * 96 + evenGroupOf b) % 96 = evenGroupOf b := by omega
    simpa [e1, e2] using h
  -- the block certificate
  have hS : evenTileS n = (evenGroup (evenTileRow n)).size + 2 := (evenTile_shape ⟨n, hn⟩).1
  have hshape := (evenTile_shape ⟨n, hn⟩).2
  simp only at hshape
  rw [natAll_eq_true] at hshape
  have hsz := hshape j hj
  simp only [Bool.and_eq_true, Nat.ble_eq] at hsz
  have hflag := evenTile_flags ⟨n, hn⟩
  simp only at hflag
  rw [natAll_eq_true] at hflag
  have hf := hflag j hj
  simp only [Nat.beq_eq] at hf
  have hwt := evenTile_weight ⟨n, hn⟩
  simp only at hwt
  rw [natAll_eq_true] at hwt
  have hw := hwt j hj
  simp only [Nat.ble_eq] at hw
  have hblock := evenTile_block hn hj
  rw [hr, hc] at hblock hsz
  rw [hr] at hS
  have hne : slot (evenTileW n) j (evenTileLit n) ≠ 0 := by
    intro h0'
    rw [h0'] at hf
    simp [slot_eq] at hf
  rw [hblock] at hne hw
  have hΓ := sum_abs_weightReal_le (by omega) (by omega) hne
  have hΓ' : ∑ k ∈ range 768, ∑ j' ∈ range (fpCount G.kind G'.kind), |weightReal G G' k j'| ≤
      (evenWeightBound : ℝ) / 2 ^ 48 := by
    refine hΓ.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast hw
  -- the node factors
  have hA : ∀ k < 768, ∀ j' < fpCount G.kind G'.kind, |basisFrameRadial 32 G.kind G.degree
      (evenRoot a) (nodeR k) (fpI G.kind G'.kind j') -
        evenKappa a * rowFactor evenNodeRowE G G' x k j'| ≤ |evenKappa a| * (1 / 2 ^ 48) := by
    intro k hk j' hj'
    have hp : k / 32 < 24 := by omega
    have h := evenNode_le a (I := fpI G.kind G'.kind j') hp ⟨k % 32, Nat.mod_lt _ (by norm_num)⟩
    obtain ⟨hw1, hw2⟩ := fp_row_facts hj' (evenRoot a)
    rw [← hkA, ← hdA, hw1, hw2] at h
    unfold rowFactor nodeRowAt nodeR evenKappa
    rw [← hkA, hsA]
    exact h
  have hB : ∀ k < 768, ∀ j' < fpCount G.kind G'.kind, |basisFrameRadial 32 G'.kind G'.degree
      (evenRoot b) (nodeR k) (fpJ G.kind G'.kind j') -
        evenKappa b * colFactor evenNodeRowE G G' y k j'| ≤ |evenKappa b| * (1 / 2 ^ 48) := by
    intro k hk j' hj'
    have hp : k / 32 < 24 := by omega
    have h := evenNode_le b (I := fpJ G.kind G'.kind j') hp ⟨k % 32, Nat.mod_lt _ (by norm_num)⟩
    obtain ⟨hw1, hw2⟩ := fp_col_facts hj' (evenRoot b)
    rw [← hkB, ← hdB, hw1, hw2] at h
    unfold colFactor nodeRowAt nodeR evenKappa
    rw [← hkB, hsB]
    exact h
  have hμ : ∀ k < 768, ∀ j' < fpCount G.kind G'.kind, |rowFactor evenNodeRowE G G' x k j'| ≤
      (evenNodeMag a : ℝ) / 2 ^ 48 := by
    intro k hk j' hj'
    have h := abs_evenNodeRowE_sub_le (fpRow_lt G.kind G'.kind hj') (by omega : k / 32 < 24)
      (Nat.mod_lt k (by norm_num : 32 > 0)) a.isLt
    unfold rowFactor nodeRowAt
    rw [hsA, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have hμ' : ∀ k < 768, ∀ j' < fpCount G.kind G'.kind, |colFactor evenNodeRowE G G' y k j'| ≤
      (evenNodeMag b : ℝ) / 2 ^ 48 := by
    intro k hk j' hj'
    have h := abs_evenNodeRowE_sub_le (fpCol_lt G.kind G'.kind hj') (by omega : k / 32 < 24)
      (Nat.mod_lt k (by norm_num : 32 > 0)) b.isLt
    unfold colFactor nodeRowAt
    rw [hsB, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have hP : BasisParameters G.kind G.degree (evenRoot a) := by
    rw [hkA, hdA]; exact basisParameters_evenRoot a
  have hP' : BasisParameters G'.kind G'.degree (evenRoot b) := by
    rw [hkB, hdB]; exact basisParameters_evenRoot b
  have hamp : ∑ i, basisRadialAmplitude G.kind G.degree (evenRoot a) i ≤
      |evenKappa a| * (evenQAmp a : ℝ) := by rw [hkA, hdA]; exact evenAmp_le a
  have hamp' : ∑ i, basisRadialAmplitude G'.kind G'.degree (evenRoot b) i ≤
      |evenKappa b| * (evenQAmp b : ℝ) := by rw [hkB, hdB]; exact evenAmp_le b
  have hrate : basisRadialRate 32 G.degree (evenRoot a) +
      basisRadialRate 32 G'.degree (evenRoot b) ≤ 25 / 2 := by
    rw [hdA, hdB]
    linarith [evenRate_le a, evenRate_le b]
  have h := integral_block_entry_le hP hP' hlA hlB hang hA hB hμ hμ' (by positivity)
    (by positivity) hΓ' hamp hamp' hrate
  unfold ballCompensationMatrix evenBasisFunction
  simp only [Matrix.of_apply]
  rw [← hkA, ← hdA, ← hkB, ← hdB]
  exact h

/-- **Certified entries of the even pairing matrix.** -/
theorem evenQ_mem (a b : Fin 1257) :
    |ballCompensationMatrix (fun k ↦ evenBasisFunction k (evenRoot k)) a b - evenQValue a b| ≤
      evenQError a b := by
  have hspec := evenQEntry_spec a b
  obtain ⟨hgA, -, -, -, -⟩ := evenGroupOf_spec a
  obtain ⟨hgB, -, -, -, -⟩ := evenGroupOf_spec b
  obtain ⟨hn, hj, h0, h1⟩ := evenLoc_spec ⟨_, hgA⟩ ⟨_, hgB⟩
  simp only at hn hj h0 h1
  have hidx := evenTileIdxTable_spec ⟨_, hn⟩
  simp only at hidx
  have hk0 := evenKappa_nonneg a
  have hk1 := evenKappa_nonneg b
  -- the stored entry against the exact block sum
  have hround : |2 * π * (evenKappa a * evenKappa b * ((evenQExact a b : ℝ) / 2 ^ 144)) -
      evenQValue a b| ≤ 2 * π * (|evenKappa a * evenKappa b| * (1 / 2 ^ 36)) := by
    unfold evenQValue
    have e : 2 * π * (evenKappa a * evenKappa b * ((evenQExact a b : ℝ) / 2 ^ 144)) -
        2 * π * evenKappa a * evenKappa b * evenQEntry a b / 2 ^ 35 =
        2 * π * (evenKappa a * evenKappa b) * (((evenQExact a b : ℝ) / 2 ^ 109 -
          evenQEntry a b) / 2 ^ 35) := by ring
    rw [e, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 35), abs_sub_comm]
    have : |(evenQEntry a b : ℝ) - (evenQExact a b : ℝ) / 2 ^ 109| / 2 ^ 35 ≤ 1 / 2 ^ 36 := by
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ 1 / 2 := hspec
        _ = 1 / 2 ^ 36 * 2 ^ 35 := by norm_num
    calc 2 * π * |evenKappa a * evenKappa b| * (|(evenQEntry a b : ℝ) - (evenQExact a b : ℝ) /
          2 ^ 109| / 2 ^ 35) ≤ 2 * π * |evenKappa a * evenKappa b| * (1 / 2 ^ 36) := by gcongr
      _ = _ := by ring
  -- the block bound in the orientation of the block
  have hblk : |ballCompensationMatrix (fun k ↦ evenBasisFunction k (evenRoot k)) a b -
      2 * π * (evenKappa a * evenKappa b * ((evenQExact a b : ℝ) / 2 ^ 144))| ≤
      2 * π * (|evenKappa a * evenKappa b| * ((1 / 2 ^ 48 * (((evenNodeMag b : ℝ) / 2 ^ 48) +
        1 / 2 ^ 48) + (evenNodeMag a : ℝ) / 2 ^ 48 * (1 / 2 ^ 48)) *
          ((evenWeightBound : ℝ) / 2 ^ 48 + 3072 * (900 / 2 ^ 48)) +
        3072 * (900 / 2 ^ 48) * (((evenNodeMag a : ℝ) / 2 ^ 48) * ((evenNodeMag b : ℝ) / 2 ^ 48)) +
          (evenQAmp a : ℝ) * (evenQAmp b : ℝ) / 2 ^ 44)) := by
    by_cases hsw : evenLocSwap (evenGroupOf a) (evenGroupOf b) = 0
    · obtain ⟨hr, hc⟩ := h0 hsw
      rw [hidx] at hc
      have h := even_block_entry_le hn hj hr hc
      unfold evenQExact
      simp only [hsw, ↓reduceIte]
      exact h
    · obtain ⟨hr, hc⟩ := h1 hsw
      rw [hidx] at hc
      have h := even_block_entry_le (a := b) (b := a) hn hj hr hc
      unfold evenQExact
      simp only [hsw, ↓reduceIte]
      rw [ballCompensationMatrix_comm, mul_comm (evenKappa a) (evenKappa b)]
      refine h.trans (le_of_eq ?_)
      ring
  refine (abs_sub_le _ _ _).trans ((add_le_add hblk hround).trans (le_of_eq ?_))
  unfold evenQError evenQMag evenQEpsA evenQEpsR evenQEpsB evenQEpsN
  push_cast
  ring

end NavierStokes.Nonuniqueness.Ball
