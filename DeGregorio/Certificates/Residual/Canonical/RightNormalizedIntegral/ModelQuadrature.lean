/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelIntervals
public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelError
public import CAS.Continuum.Quadrature.UniformComposite

/-!
# Subcell bounds for the normalized residual model

Two subcells suffice on most panels. We use sixty-four on the final thirty-two
panels before the logarithmic endpoint panel, where division by the distance
to ten makes a uniform range less efficient. Every subcell bound concerns the
whole rational model on that subcell.
-/

@[expose] public section

open MeasureTheory Set CAS.Splines CAS.Continuum RationalInterval
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral

/-- A uniform subcell, expressed as displacement from the paper midpoint. -/
def displacementCell (n : ℕ) (j : Fin n) : RationalInterval where
  lo := -1 / 1600 + (j.val : ℚ) / (800 * n)
  hi := -1 / 1600 + ((j.val : ℚ) + 1) / (800 * n)
  hle := by
    have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
    have hp : (0 : ℚ) < 800 * n := by positivity
    apply add_le_add_right
    exact div_le_div_of_nonneg_right (by linarith) hp.le

/-- A rational upper bound for the integral of the model square on one subcell. -/
def subcellModelIntegralBound (i : Fin 8000) (n : ℕ) (j : Fin n) : ℚ :=
  let T := displacementCell n j
  (T.hi - T.lo) * ((modelRange i T).absMax / (10 - referenceMidpointQ i - T.hi)) ^ 2

/-- The panel bound sums its subcells before the certificate rounds up to an integer. -/
def modelIntegralBound (i : Fin 8000) : ℚ :=
  if i.val < 7967 then
    ∑ j : Fin 2, subcellModelIntegralBound i 2 j
  else
    ∑ j : Fin 64, subcellModelIntegralBound i 64 j

/-- Every displacement subcell remains in the original closed panel. -/
private theorem displacementCell_subset (n : ℕ) (j : Fin n) :
    -1 / 1600 ≤ (displacementCell n j).lo ∧
      (displacementCell n j).hi ≤ 1 / 1600 := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hnp : (0 : ℚ) < 800 * n := by positivity
  have hj : (j.val : ℚ) + 1 ≤ n := by exact_mod_cast j.isLt
  constructor
  · dsimp only [displacementCell]
    exact le_add_of_nonneg_right (by positivity)
  · dsimp only [displacementCell]
    have hd : ((j.val : ℚ) + 1) / (800 * n) ≤ 1 / 800 := by
      apply (div_le_iff₀ hnp).mpr
      linarith
    linarith

/-- A subcell before the last panel stays strictly below ten. -/
private theorem subcell_distance_pos (i : Fin 8000) (hi : i.val < 7999)
    (n : ℕ) (j : Fin n) :
    0 < 10 - referenceMidpointQ i - (displacementCell n j).hi := by
  have hj := (displacementCell_subset n j).2
  have hi' : (i.val : ℚ) ≤ 7998 := by exact_mod_cast (show i.val ≤ 7998 by omega)
  unfold referenceMidpointQ
  linarith

/-- The Horner interval controls the normalized model throughout its subcell. -/
private theorem abs_normalizedResidualModel_le_subcell (i : Fin 8000) (hi : i.val < 7999)
    (n : ℕ) (j : Fin n) {x : ℝ}
    (hx : (displacementCell n j).MemReal (x - (referenceMidpointQ i : ℝ))) :
    |normalizedResidualModel i x| ≤
      ((modelRange i (displacementCell n j)).absMax /
        (10 - referenceMidpointQ i - (displacementCell n j).hi) : ℚ) := by
  have hm := abs_le_absMax (modelRange_sound i (displacementCell n j) hx)
  have hpos : (0 : ℝ) <
      ((10 - referenceMidpointQ i - (displacementCell n j).hi : ℚ) : ℝ) :=
    Rat.cast_pos.mpr (subcell_distance_pos i hi n j)
  have hr : ((10 - referenceMidpointQ i - (displacementCell n j).hi : ℚ) : ℝ) ≤ 10 - x := by
    simp only [Rat.cast_sub, Rat.cast_ofNat]
    linarith [hx.2]
  have hx10 : x - 10 < 0 := by linarith
  unfold normalizedResidualModel
  rw [abs_div, abs_of_neg hx10, neg_sub, Rat.cast_div]
  exact div_le_div₀ ((abs_nonneg _).trans hm) hm hpos hr

/-- The displacement endpoints are precisely the uniform physical subcell endpoints. -/
private theorem displacementCell_endpoints (i : Fin 8000) (n : ℕ) (j : Fin n) :
    (referenceMidpointQ i : ℝ) + (displacementCell n j).lo =
        uniformMeshPoint (referenceMesh.panelLeft i) (referenceMesh.panelRight i) n j.val ∧
      (referenceMidpointQ i : ℝ) + (displacementCell n j).hi =
        uniformMeshPoint (referenceMesh.panelLeft i) (referenceMesh.panelRight i) n
          (j.val + 1) := by
  rw [← panelLeftQ_cast, ← panelRightQ_cast]
  simp only [displacementCell, uniformMeshPoint, referenceMidpointQ, panelLeftQ, panelRightQ]
  push_cast
  constructor <;> cas

/-- The rational subcell range bounds the integral of the squared model. -/
private theorem integral_normalizedResidualModel_sq_le_subcell (i : Fin 8000)
    (hi : i.val < 7999) (n : ℕ) (j : Fin n) :
    (∫ x in uniformMeshPoint (referenceMesh.panelLeft i) (referenceMesh.panelRight i) n j.val..
      uniformMeshPoint (referenceMesh.panelLeft i) (referenceMesh.panelRight i) n (j.val + 1),
      normalizedResidualModel i x ^ 2) ≤ (subcellModelIntegralBound i n j : ℝ) := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hab := referenceMesh.panelLeft_lt_panelRight i
  have hsub := Icc_uniformMeshPoint_subset hab.le j.isLt
  have horder := (uniformMeshPoint_strictMono hab hn (k := j.val)).le
  have hf := ((continuousOn_normalizedResidualModel i hi).pow 2).mono hsub
  let B : ℝ := ((modelRange i (displacementCell n j)).absMax /
    (10 - referenceMidpointQ i - (displacementCell n j).hi) : ℚ)
  have hbound := intervalIntegral.integral_mono_on (μ := volume) horder
    (hf.intervalIntegrable_of_Icc horder)
    (intervalIntegrable_const (c := B ^ 2))
    (fun x hx ↦ show normalizedResidualModel i x ^ 2 ≤ B ^ 2 from by
      have he := displacementCell_endpoints i n j
      have hx' : (displacementCell n j).MemReal (x - (referenceMidpointQ i : ℝ)) :=
        ⟨by linarith [hx.1, he.1], by linarith [hx.2, he.2]⟩
      have h := abs_normalizedResidualModel_le_subcell i hi n j hx'
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
  apply hbound.trans_eq
  rw [← (displacementCell_endpoints i n j).1, ← (displacementCell_endpoints i n j).2]
  simp only [subcellModelIntegralBound, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow]
  dsimp only [B]
  congr 1
  cas

/-- Summing subcell bounds controls the model on its full paper panel. -/
private theorem integral_normalizedResidualModel_sq_le_sum_subcells (i : Fin 8000)
    (hi : i.val < 7999) (n : ℕ) (hn : 0 < n) :
    (∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
      normalizedResidualModel i x ^ 2) ≤
        ((∑ j : Fin n, subcellModelIntegralBound i n j : ℚ) : ℝ) := by
  have hab := referenceMesh.panelLeft_lt_panelRight i
  have hf := (continuousOn_normalizedResidualModel i hi).pow 2
  have hpanel (k : ℕ) (hk : k < n) :
      IntervalIntegrable (fun x ↦ normalizedResidualModel i x ^ 2) volume
        (uniformMeshPoint (referenceMesh.panelLeft i) (referenceMesh.panelRight i) n k)
        (uniformMeshPoint (referenceMesh.panelLeft i) (referenceMesh.panelRight i) n (k + 1)) :=
    (hf.mono (Icc_uniformMeshPoint_subset hab.le hk)).intervalIntegrable_of_Icc
      (uniformMeshPoint_strictMono hab hn).le
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hpanel
  rw [Finset.sum_range, uniformMeshPoint_zero, uniformMeshPoint_end _ _ hn] at hsum
  rw [← hsum, Rat.cast_sum]
  exact Finset.sum_le_sum fun j _ ↦ integral_normalizedResidualModel_sq_le_subcell i hi n j

/-- The computable rational panel bound applies to the normalized model integral. -/
theorem integral_normalizedResidualModel_sq_le_modelIntegralBound (i : Fin 8000)
    (hi : i.val < 7999) :
    (∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
      normalizedResidualModel i x ^ 2) ≤ (modelIntegralBound i : ℝ) := by
  unfold modelIntegralBound
  split_ifs
  · exact integral_normalizedResidualModel_sq_le_sum_subcells i hi 2 (by norm_num)
  · exact integral_normalizedResidualModel_sq_le_sum_subcells i hi 64 (by norm_num)

end DeGregorio.Certificates.Residual.RightNormalizedIntegral
