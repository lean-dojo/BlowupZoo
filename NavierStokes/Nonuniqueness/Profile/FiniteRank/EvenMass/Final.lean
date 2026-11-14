/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.MapChecks
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.CaptureCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks00
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks01
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks10
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks11
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks2_00
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks2_01
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks2_02
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks2_03
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks2_04
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks2_05
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks2_06
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks2_07
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks2_08
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks2_09
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks2_10
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks2_11
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks2_12
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks2_13
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks2_14
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks2_15
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks2_16
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks2_17
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ColumnChecks2_18
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.ConvBound
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MapNorms
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Fields
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FrozenEvenFields

/-!
# The mass map-norm bound of the even fields

The `76` row checks, the column checks of the integer Gram matrices `massHatPlus` and the field
rows give the mass of every combination of the stored even fields by the stored Gram matrix
`evenMassGram` (`integral_norm_sq_sum_smul_storedEvenField_le`), hence of the fields
`frozenEvenFields` (`integral_norm_sq_sum_smul_frozenEvenFields_le`). With the matrix
`Z = evenMapZ / 2^40` and the two `LDLᵀ` checks, the coordinate-map bound gives the field `hmap`
of the correction for the frozen even fields, given an enclosure of the ball Gram matrix of the
capture vectors within `2^-14` of the center `evenGramCenter / 2^60`
(`norm_massCLM_frozenEvenFields_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenMass

open MeasureTheory Finset PDE.Analysis CAS.Numerics
  NavierStokes.Nonuniqueness.FiniteRank
open SobolevSpace SobolevSpace.GraphSpace
open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Ball
open scoped RealInnerProductSpace

local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

/-- Each of the 76 weighted Gram batches is within `2^256` of `2^256` times its stored
signed 128-bit entries, for all 19 by 19 field pairs. Batch `t` starts at row `1 + 4 * t`;
the first 75 batches have four rows and the final batch has rows 301 through 303. -/
theorem massRows_check {t : ℕ} (ht : t < 76) :
    massPartialCheck trigTableLiteral606 evenRad evenPol evenSw massCol (1 + 4 * t)
      (massRangeCount t) 256 (fun n ↦ signedSlot 128 n (massRowSums t)) = true := by
  interval_cases t
  exacts [massRows00_check, massRows01_check, massRows02_check, massRows03_check, massRows04_check,
    massRows05_check, massRows06_check, massRows07_check, massRows08_check, massRows09_check,
    massRows10_check, massRows11_check, massRows12_check, massRows13_check, massRows14_check,
    massRows15_check, massRows16_check, massRows17_check, massRows18_check, massRows19_check,
    massRows20_check, massRows21_check, massRows22_check, massRows23_check, massRows24_check,
    massRows25_check, massRows26_check, massRows27_check, massRows28_check, massRows29_check,
    massRows30_check, massRows31_check, massRows32_check, massRows33_check, massRows34_check,
    massRows35_check, massRows36_check, massRows37_check, massRows38_check, massRows39_check,
    massRows40_check, massRows41_check, massRows42_check, massRows43_check, massRows44_check,
    massRows45_check, massRows46_check, massRows47_check, massRows48_check, massRows49_check,
    massRows50_check, massRows51_check, massRows52_check, massRows53_check, massRows54_check,
    massRows55_check, massRows56_check, massRows57_check, massRows58_check, massRows59_check,
    massRows60_check, massRows61_check, massRows62_check, massRows63_check, massRows64_check,
    massRows65_check, massRows66_check, massRows67_check, massRows68_check, massRows69_check,
    massRows70_check, massRows71_check, massRows72_check, massRows73_check, massRows74_check,
    massRows75_check]

/-- All 150 stored columns in each of the three components equal the packed columns of the
integer majorant Gram matrix `massHat`. -/
theorem massCol_eq {k : ℕ} (hk : k < 3) {l' : ℕ} (hl' : l' < 150) :
    massCol k l' = massHatColumn k l' := by
  interval_cases k
  · exact slot_eq_massHatColumn_of_chunksCheck massChunks0_check0 massChunks0_check1 hl'
  · exact slot_eq_massHatColumn_of_chunksCheck massChunks1_check0 massChunks1_check1 hl'
  · refine slot_eq_massHatColumn_of_chunkChecks (fun q hq ↦ ?_) hl'
    interval_cases q
    exacts [massChunk2_0_check, massChunk2_1_check, massChunk2_2_check, massChunk2_3_check,
      massChunk2_4_check, massChunk2_5_check, massChunk2_6_check, massChunk2_7_check,
      massChunk2_8_check, massChunk2_9_check, massChunk2_10_check, massChunk2_11_check,
      massChunk2_12_check, massChunk2_13_check, massChunk2_14_check, massChunk2_15_check,
      massChunk2_16_check, massChunk2_17_check, massChunk2_18_check]

/-- The row-weighted integer Gram matrix of the stored even fields over the rows `1 ≤ a ≤ 303`. -/
def evenMassRowSum (i j : ℕ) : ℤ :=
  ∑ a ∈ range 303, (massRowWeight trigTableLiteral606 (a + 1) : ℤ) *
    massRowGram trigTableLiteral606 (a + 1) evenRad evenPol evenSw massCol i j

/-- Summing the 76 batch errors bounds each entry of the weighted Gram matrix within
`76 * 2^256` of `2^256` times the stored matrix `evenMassGram`. -/
theorem abs_evenMassRowSum_sub_le {i j : ℕ} (hi : i < 19) (hj : j < 19) :
    |evenMassRowSum i j - 2 ^ 256 * evenMassGram i j| ≤ 76 * 2 ^ 256 := by
  have h := sum_range_303_eq_ranges (fun a ↦ (massRowWeight trigTableLiteral606 a : ℤ) *
    massRowGram trigTableLiteral606 a evenRad evenPol evenSw massCol i j)
  rw [evenMassRowSum, h, evenMassGram, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _t ∈ range 76, (2 : ℤ) ^ 256 := sum_le_sum fun t ht ↦ by
          rw [← massPartial_eq_sum]
          exact abs_massPartial_sub_le (massRows_check (mem_range.mp ht)) hi hj
    _ = 76 * 2 ^ 256 := by simp

/-- The row-weighted form of a combination. -/
theorem sum_massOmega_mul_form_eq (c : Fin 19 → ℝ) :
    ∑ a : Fin 304, massOmega trigTableLiteral606 a / 2 ^ 265 * ∑ i, ∑ j, c i * c j *
        (massRowGram trigTableLiteral606 a evenRad evenPol evenSw massCol i j : ℝ) =
      Real.pi / (606 * 2 ^ 330) * ∑ i, ∑ j, c i * c j * (evenMassRowSum i j : ℝ) := by
  rw [sum_massOmega_div_mul_eq trigTableLiteral606 (fun a ↦ ∑ i, ∑ j, c i * c j *
    (massRowGram trigTableLiteral606 a evenRad evenPol evenSw massCol i j : ℝ))]
  congr 1
  simp only [evenMassRowSum, Finset.mul_sum]
  push_cast
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun a _ ↦ by ring

/-- The weighted Gram matrix of the 19 stored even fields has a nonnegative quadratic form. -/
theorem evenMassRowSum_form_nonneg (c : Fin 19 → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * (evenMassRowSum i j : ℝ) := by
  have h := sum_massOmega_mul_form_eq c
  have hpos : 0 < Real.pi / (606 * 2 ^ 330) := by positivity
  have hnn : 0 ≤ ∑ a : Fin 304, massOmega trigTableLiteral606 a / 2 ^ 265 * ∑ i, ∑ j, c i * c j *
      (massRowGram trigTableLiteral606 a evenRad evenPol evenSw massCol i j : ℝ) :=
    sum_nonneg fun a _ ↦ mul_nonneg (div_nonneg (massOmega_nonneg _ a) (by positivity))
      (massRowGram_form_nonneg massConvBound_check (fun k hk l' hl' ↦ massCol_eq hk hl') a c)
  rw [h] at hnn
  exact (mul_nonneg_iff_of_pos_left hpos).mp hnn

/-- The stored Gram form bounds the weighted Gram form after scaling by `2^256`, with a
squared coefficient-norm error of `1444 = 19 * 76` from the entrywise batch errors. -/
theorem evenMassRowSum_form_le (c : Fin 19 → ℝ) :
    ∑ i, ∑ j, c i * c j * (evenMassRowSum i j : ℝ) ≤
      2 ^ 256 * (∑ i : Fin 19, ∑ j : Fin 19, (evenMassGram i j : ℝ) * c i * c j +
        1444 * ∑ j, c j ^ 2) := by
  have h := sum_sum_mul_mul_le_of_abs_sub_le (A := fun i j : Fin 19 ↦ (evenMassRowSum i j : ℝ))
    (B := fun i j : Fin 19 ↦ 2 ^ 256 * (evenMassGram i j : ℝ)) (e := 76 * 2 ^ 256)
    (by positivity) (fun i j ↦ by
      have := abs_evenMassRowSum_sub_le i.isLt j.isLt
      exact_mod_cast this) c
  have e : ∑ i : Fin 19, ∑ j : Fin 19, c i * c j * (2 ^ 256 * (evenMassGram i j : ℝ)) =
      2 ^ 256 * ∑ i : Fin 19, ∑ j : Fin 19, (evenMassGram i j : ℝ) * c i * c j := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  refine h.trans (le_of_eq ?_)
  rw [e]
  push_cast
  ring

set_option exponentiation.threshold 400 in
/-- The 304 quadrature weights sum to `π / (606 * 2^65)` times the certified integer
row-weight total. -/
theorem sum_massOmega_eq :
    ∑ a : Fin 304, massOmega trigTableLiteral606 a =
      Real.pi / (606 * 2 ^ 65) * 2246954853215722011966704 := by
  have h := sum_massOmega_div_mul_eq trigTableLiteral606 (fun _ ↦ (2 : ℝ) ^ 265)
  have hw := massRowWeight_sum
  rw [natSum_eq_sum] at hw
  have hw' : ∑ a ∈ range 303, (massRowWeight trigTableLiteral606 (a + 1) : ℝ) =
      2246954853215722011966704 := by
    exact_mod_cast hw
  simp only [div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ 265 ≠ 0)] at h
  rw [h, ← Finset.sum_mul, hw']
  ring

set_option exponentiation.threshold 400 in
/-- **The mass of a combination of the stored even fields.** -/
theorem integral_norm_sq_sum_smul_storedEvenField_le (c : Fin 19 → ℝ) :
    ∫ x, ‖∑ j, c j • (storedEvenField j).cartesianVelocity x‖ ^ 2 ≤
      4 * Real.pi * 22 ^ 3 * ((93412087671175 : ℝ) / 2 ^ 128 *
        (∑ i : Fin 19, ∑ j : Fin 19, (evenMassGram i j : ℝ) * c i * c j + 1444 * ∑ j, c j ^ 2) +
          (565577006436821825123093215261549 : ℝ) / 2 ^ 128 * ∑ j, c j ^ 2) := by
  have hcb := fun k hk ↦ NavierStokes.SpectralProfile.centralBinomLiteral_check ⟨k, hk⟩
  have h := integral_norm_sq_sum_smul_le_massRowGram (F := storedEvenField) storedEvenField_scale
    (fun j ↦ fieldRows j) hcb (T := fun κ ↦ (angularT κ : ℝ)) evenAngularRowsSound.part_le
    (fun κ ↦ Nat.cast_nonneg _) wordsSound_trigTableLiteral606 (by norm_num)
    (C := (coeffBound : ℝ) / 2 ^ 36)
    (fun j arr βk ↦ fieldCoeffSum_le_of_check (fieldRows j) (coeffSum j) arr βk)
    massConvBound_check (Mcol := massCol) (fun k hk l' hl' ↦ massCol_eq hk hl')
    (η := 1 / 4096) (by norm_num) c
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [sum_massOmega_mul_form_eq, sum_massOmega_eq]
  set X := ∑ i, ∑ j, c i * c j * (evenMassRowSum i j : ℝ)
  set Y := ∑ i : Fin 19, ∑ j : Fin 19, (evenMassGram i j : ℝ) * c i * c j + 1444 * ∑ j, c j ^ 2
  set N := ∑ j, c j ^ 2
  have hX0 : 0 ≤ X := evenMassRowSum_form_nonneg c
  have hXY : X ≤ 2 ^ 256 * Y := evenMassRowSum_form_le c
  have hN : 0 ≤ N := sum_nonneg fun j _ ↦ sq_nonneg _
  have hY : 0 ≤ Y := by
    have : (0 : ℝ) ≤ 2 ^ 256 * Y := hX0.trans hXY
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp this
  have hπ := Real.pi_lt_d6
  have hπ0 := Real.pi_pos
  have hΔ : ∑ k : Fin 3, massNodeError ((coeffBound : ℝ) / 2 ^ 36) (fun κ ↦ (angularT κ : ℝ)) k ^ 2
      ≤ (1352511 : ℝ) / 20000000000000000000 := by
    simp only [Fin.sum_univ_three, massNodeError, angularT, coeffBound]
    norm_num
  have h1 : (1 + 1 / 4096) * (Real.pi / (606 * 2 ^ 330) * X) ≤
      (93412087671175 : ℝ) / 2 ^ 128 * Y := by
    calc (1 + 1 / 4096) * (Real.pi / (606 * 2 ^ 330) * X)
        ≤ (1 + 1 / 4096) * (3.141593 / (606 * 2 ^ 330) * (2 ^ 256 * Y)) := by gcongr
      _ = ((1 + 1 / 4096) * (3.141593 / (606 * 2 ^ 330)) * 2 ^ 256) * Y := by ring
      _ ≤ (93412087671175 : ℝ) / 2 ^ 128 * Y := mul_le_mul_of_nonneg_right (by norm_num) hY
  have h2 : (1 + 1 / (1 / 4096)) * (Real.pi / (606 * 2 ^ 65) * 2246954853215722011966704 *
      (19 * ∑ k : Fin 3, massNodeError ((coeffBound : ℝ) / 2 ^ 36)
        (fun κ ↦ (angularT κ : ℝ)) k ^ 2)) * N ≤
      (565577006436821825123093215261549 : ℝ) / 2 ^ 128 * N := by
    refine mul_le_mul_of_nonneg_right ?_ hN
    have hΔ0 : 0 ≤ ∑ k : Fin 3, massNodeError ((coeffBound : ℝ) / 2 ^ 36)
        (fun κ ↦ (angularT κ : ℝ)) k ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    calc _ ≤ (1 + 1 / (1 / 4096)) * (3.141593 / (606 * 2 ^ 65) * 2246954853215722011966704 *
          (19 * ((1352511 : ℝ) / 20000000000000000000))) := by
          gcongr
      _ ≤ _ := by norm_num
  linarith

set_option exponentiation.threshold 400 in
/-- **The mass of a combination of the frozen even fields.** -/
theorem integral_norm_sq_sum_smul_frozenEvenFields_le (c : Fin 19 → ℝ) :
    ∫ x, ‖∑ j, c j • (frozenEvenFields j).cartesianVelocity x‖ ^ 2 ≤
      22 ^ 3 * ((93412087671175 : ℝ) / 2 ^ 128 *
        (∑ i : Fin 19, ∑ j : Fin 19, (evenMassGram i j : ℝ) * c i * c j + 1444 * ∑ j, c j ^ 2) +
          (565577006436821825123093215261549 : ℝ) / 2 ^ 128 * ∑ j, c j ^ 2) := by
  have hx : ∀ x, ‖∑ j, c j • (frozenEvenFields j).cartesianVelocity x‖ ^ 2 =
      eigenvectorNormalization ^ 2 * ‖∑ j, c j • (storedEvenField j).cartesianVelocity x‖ ^ 2 := by
    intro x
    simp only [cartesianVelocity_frozenEvenFields, Pi.smul_apply, smul_comm (c _),
      ← Finset.smul_sum, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
  simp only [hx]
  rw [integral_const_mul, eigenvectorNormalization_sq]
  have h := integral_norm_sq_sum_smul_storedEvenField_le c
  have hπ := Real.pi_pos
  calc (4 * Real.pi)⁻¹ * ∫ x, ‖∑ j, c j • (storedEvenField j).cartesianVelocity x‖ ^ 2
      ≤ (4 * Real.pi)⁻¹ * (4 * Real.pi * 22 ^ 3 * ((93412087671175 : ℝ) / 2 ^ 128 *
        (∑ i : Fin 19, ∑ j : Fin 19, (evenMassGram i j : ℝ) * c i * c j + 1444 * ∑ j, c j ^ 2) +
          (565577006436821825123093215261549 : ℝ) / 2 ^ 128 * ∑ j, c j ^ 2)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

/-- The capture eigenvalues are `evenMapLam / 2^108`. -/
theorem evenCaptureEigenvalue_eq_evenMapLam (j : Fin 19) :
    evenCaptureEigenvalue j = (evenMapLam j : ℝ) / 2 ^ 108 := by
  rw [evenCaptureEigenvalue_eq, evenEigenvalues, evenMapLam,
    FloatLib.Numerics.Interval.BinaryGrid.cast_toRat, FloatLib.Numerics.Interval.BinaryGrid.value,
    captureDeflation]
  have hs : ((FloatLib.Numerics.Interval.BinaryGrid.scale 96 : ℤ) : ℝ) = 2 ^ 96 := by
    simp [FloatLib.Numerics.Interval.BinaryGrid.scale, Int.shiftLeft_eq]
    norm_num
  rw [hs]
  push_cast
  ring

/-- Every stored capture-eigenvalue numerator `evenMapLam j` is nonzero. -/
theorem evenMapLam_ne_zero (j : Fin 19) : evenMapLam j ≠ 0 := by
  have h := evenCaptureEigenvalue_pos j
  rw [evenCaptureEigenvalue_eq_evenMapLam] at h
  intro h0
  rw [h0, Int.cast_zero, zero_div] at h
  exact lt_irrefl 0 h

/-- The capture vectors are dominated by the coordinate map `Z = evenMapZ / 2^40`, given an
enclosure of their ball Gram matrix within `2^-14` of the center `evenGramCenter / 2^60`. -/
theorem evenCapture_form_le
    (hH : ∀ i j, |evenCaptureGramIntegral i j - (evenGramCenter i j : ℝ) / 2 ^ 60| ≤ 1 / 2 ^ 14)
    (a : Fin 19 → ℝ) :
    ∑ i, ∑ j, evenCaptureGramIntegral i j / (evenCaptureEigenvalue i * evenCaptureEigenvalue j) *
      a i * a j ≤ ∑ k, (∑ j, (evenMapZ j k : ℝ) / 2 ^ 40 * a j) ^ 2 := by
  have h := form_le_of_ldltCheck_captureMapMatrix (Zi := fun j k ↦ evenMapZ j k)
    (lam := evenMapLam) (Hc := evenGramCenter) (z := 40) (e := 108) (t := 60) (h := 14)
    (by norm_num) (by norm_num) evenCapture_ldlt (H := evenCaptureGramIntegral) hH
    evenMapLam_ne_zero a
  simp only [evenCaptureEigenvalue_eq_evenMapLam]
  exact h

/-- **The field `hmap` for the frozen even fields**, given an enclosure of the ball Gram matrix
of the capture vectors within `2^-14` of the center `evenGramCenter / 2^60`. -/
theorem norm_massCLM_frozenEvenFields_le
    (hH : ∀ i j, |evenCaptureGramIntegral i j - (evenGramCenter i j : ℝ) / 2 ^ 60| ≤ 1 / 2 ^ 14)
    (g : M) :
    ‖Stationary.massCLM (∑ j, ⟪evenCaptureCoordinates j, g⟫ •
      (frozenEvenFields j).velocityH1 (frozenEvenFields_scale_pos j))‖ ≤
        (Frozen.mapNorm : ℝ) * ‖g‖ := by
  have hγ : (Frozen.mapNorm : ℝ) = 447 / 100 := by norm_num [Frozen.mapNorm]
  rw [hγ]
  refine norm_massCLM_sum_inner_smul_le frozenEvenFields frozenEvenFields_scale_pos
    (fun j k ↦ (evenMapZ j k : ℝ) / 2 ^ 40) (by norm_num) (fun a ↦ ?_) (fun y ↦ ?_) g
  · exact evenCapture_form_le hH a
  · have h := integral_norm_sq_sum_smul_frozenEvenFields_le (fun j ↦ ∑ k,
      (evenMapZ j k : ℝ) / 2 ^ 40 * y k)
    have hc := form_le_of_ldltCheck_massMapMatrix evenMass_ldlt y
    have hg : (6799147945210579344615341693633417456281 : ℝ) / 2 ^ 128 ≤
        (447 / 100) ^ 2 := by norm_num
    have hy : 0 ≤ ∑ k, y k ^ 2 := sum_nonneg fun k _ ↦ sq_nonneg _
    refine h.trans (le_trans (le_of_eq ?_) (hc.trans (mul_le_mul_of_nonneg_right hg hy)))
    push_cast
    ring

end NavierStokes.Nonuniqueness.FiniteRank.EvenMass
