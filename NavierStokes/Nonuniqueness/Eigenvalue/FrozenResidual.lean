/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.ResidualRule
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.Residual
public import NavierStokes.Nonuniqueness.Eigenvalue.Amplification

/-!
# The residual field of the frozen odd fields

The `residual` field of `EigenvalueCertificates frozenOddFields oddDualWeight`, with the pressure
multiplier `-1`, by the PSD split of `Determinant.residual_le_split_trace` with the intermediate
fields `κ_j T_j`:
* the Gram matrix of the strong residuals less the intermediate fields is `κ_a κ_b` times the
  residual Gram of the frozen fields less their tables (`abs_residualTable_sub_le`, from
  `Shifted.Zero.frozenResidualGram_enclosure`), within `resEpsA + 2^-50` of the midpoints
  `resA / 2^60` (`res_hA`);
* with bounds of the ball energies of the compensated dual fields less the frozen tables, the
  residual field holds (**`frozen_residual_field_of_ball`**), and in particular from node values
  of these energies by the radial rule (**`frozen_residual_field_of_rule`**).
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open scoped Sobolev RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Eigenvalue

open NavierStokes.Selfsimilar
open Shifted.Zero (residualGrams residualCertificate frozenResidualGram_enclosure)

/-- **The Gram matrix of the strong residuals less the intermediate fields.** -/
theorem abs_residualTable_sub_le (σ : Fin 25 → ℝ) (a b : Fin 25) :
    |(∫ x, ⟪determinantResidual frozenOddFields σ (-1) a x - oddIntermediate σ a x,
        determinantResidual frozenOddFields σ (-1) b x - oddIntermediate σ b x⟫) -
      σ a * σ b *
        (22 ^ 3 * ((Shifted.gramCenter residualGrams (min a b) (max a b) : ℝ) / 2 ^ 80))| ≤
      |σ a * σ b| * (22 ^ 3 * ((Shifted.finalErr residualCertificate (min a b) (max a b) : ℝ) +
        (Determinant.gramRad : ℝ) / 2 ^ 80)) := by
  rw [integral_inner_determinantResidual_sub, ← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rcases le_total (a : ℕ) b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab]
    have h := frozenResidualGram_enclosure hab b.isLt
    simp only [Fin.eta] at h
    exact h
  · rw [min_eq_right hab, max_eq_left hab]
    have h := frozenResidualGram_enclosure hab a.isLt
    simp only [Fin.eta] at h
    have e : (∫ x, ⟪(frozenOddFields a).linearizedPressureResidual refinedCandidate 0 (-1) x -
          Determinant.oddTableField 22 (Determinant.frozenP a) x,
        (frozenOddFields b).linearizedPressureResidual refinedCandidate 0 (-1) x -
          Determinant.oddTableField 22 (Determinant.frozenP b) x⟫) =
        ∫ x, ⟪(frozenOddFields b).linearizedPressureResidual refinedCandidate 0 (-1) x -
          Determinant.oddTableField 22 (Determinant.frozenP b) x,
        (frozenOddFields a).linearizedPressureResidual refinedCandidate 0 (-1) x -
          Determinant.oddTableField 22 (Determinant.frozenP a) x⟫ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
    rw [e]
    exact h

section Trace

open CAS.Numerics Determinant

/-- **The residual Gram of the fields less their tables** about the rational midpoints. -/
theorem res_hA (a b : Fin 25) :
    |(∫ x, ⟪determinantResidual frozenOddFields oddDualWeight (-1) a x -
        oddIntermediate oddDualWeight a x,
      determinantResidual frozenOddFields oddDualWeight (-1) b x -
        oddIntermediate oddDualWeight b x⟫) - dyadicMatrix resA 60 a b| ≤
      (resEpsA : ℝ) + 1 / 2 ^ 50 := by
  have h1 := (abs_residualTable_sub_le oddDualWeight a b).trans (res_hεA a b)
  set X : ℝ := 22 ^ 3 * ((Shifted.gramCenter residualGrams (min a b) (max a b) : ℝ) / 2 ^ 80)
  have h2 : |oddDualWeight a * oddDualWeight b * X - (resA a b : ℝ) / 2 ^ 60| ≤ 1 / 2 ^ 50 := by
    obtain ⟨hk1, hk2⟩ := oddDualWeight_mul_mem a b
    have hc := resAOk_eq
    unfold resAOk at hc
    rw [List.all_eq_true] at hc
    have hc2 := hc a (List.mem_finRange a)
    rw [List.all_eq_true] at hc2
    obtain ⟨hlo, hhi⟩ := of_decide_eq_true (hc2 b (List.mem_finRange b))
    have hlo' := (Rat.cast_le (K := ℝ)).mpr hlo
    have hhi' := (Rat.cast_le (K := ℝ)).mpr hhi
    push_cast at hlo' hhi'
    have eX : X = 22 ^ 3 *
        (Shifted.gramCenter residualGrams (min (a : ℕ) b) (max (a : ℕ) b) : ℝ) / 2 ^ 80 := by
      simp only [X]
      ring
    rw [eX]
    exact (abs_mul_sub_le_max hk1 hk2).trans (max_le hlo' hhi')
  have e : (∫ x, ⟪determinantResidual frozenOddFields oddDualWeight (-1) a x -
        oddIntermediate oddDualWeight a x,
      determinantResidual frozenOddFields oddDualWeight (-1) b x -
        oddIntermediate oddDualWeight b x⟫) - dyadicMatrix resA 60 a b =
      ((∫ x, ⟪determinantResidual frozenOddFields oddDualWeight (-1) a x -
        oddIntermediate oddDualWeight a x,
      determinantResidual frozenOddFields oddDualWeight (-1) b x -
        oddIntermediate oddDualWeight b x⟫) - oddDualWeight a * oddDualWeight b * X) +
      (oddDualWeight a * oddDualWeight b * X - (resA a b : ℝ) / 2 ^ 60) := by
    simp only [dyadicMatrix, Matrix.of_apply]
    ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

set_option maxRecDepth 2000 in
/-- **The residual field from the ball energies.** With bounds `T₂ a` of the ball energies of
the compensated dual fields less the frozen tables and `∑_a κ̂_a² T₂ a ≤ 3.9 · 10^-6`, the
residual field of the eigenvalue certificates holds with `p = -1`. -/
theorem frozen_residual_field_of_ball {T₂ : Fin 25 → ℝ}
    (h₂ : ∀ a, ∫ x in Metric.ball (0 : ℝ^3) 32,
      ‖Determinant.compensatedOddEigenfunction publishedCompensation a x -
          oddFrozenTable a x‖ ^ 2 ≤ T₂ a)
    (hT₂ : ∑ a, (ampKHi a a : ℝ) * T₂ a ≤ 39 / 10 ^ 7) :
    ∃ p : ℝ, ∀ h x : oddTests.weighted Frozen.energyWeight,
      |⟪∑ j, oddCoordinates oddTests energyWeight_pos h j •
          (massField (determinantResidual frozenOddFields oddDualWeight p j)
            (memLp_determinantResidual frozenOddFields frozenOddFields_scale_eq oddDualWeight p
              j) - massField (oddDualField j) (memLp_oddDualField j)),
        oddTests.weightedMass energyWeight_pos x⟫| ≤ Frozen.detResidualMax * ‖h‖ * ‖x‖ := by
  refine ⟨-1, fun h x ↦ ?_⟩
  have hAsymm : (dyadicMatrix resA 60).IsSymm := by
    refine Matrix.IsSymm.ext fun i j ↦ ?_
    simp only [dyadicMatrix, Matrix.of_apply, resA_symm i j]
  have hgR : (0 : ℝ) ≤ (resG : ℝ) / 2 ^ 40 / (Frozen.energyWeight : ℝ) := by
    unfold Frozen.energyWeight resG
    norm_num
  have hres := Determinant.residual_le_split_trace oddTests energyWeight_pos
    (oddTests.weightedGraphDomain energyWeight_pos)
    (oddTests.weightedLinearization energyWeight_pos frozenLinfty) oddDualField
    (determinantResidual frozenOddFields oddDualWeight (-1)) (oddIntermediate oddDualWeight)
    memLp_oddDualField
    (memLp_determinantResidual frozenOddFields frozenOddFields_scale_eq oddDualWeight (-1))
    (memLp_oddIntermediate oddDualWeight)
    (determinantField frozenOddFields frozenOddFields_scale_eq oddDualWeight)
    (determinantField_mem frozenOddFields frozenOddFields_scale_eq oddDualWeight)
    (weightedLinearization_determinantField frozenOddFields frozenOddFields_scale_eq oddDualWeight
      (-1)) (t := 8) (by norm_num) hAsymm res_hA (res_hB h₂ hT₂) res_hQ hgR res_hcert res_hδ h
  have h1 := ContinuousLinearMap.le_of_opNorm_le _ hres x
  rw [sub_apply, Real.norm_eq_abs] at h1
  have h2 : |oddTests.weightedLinearization energyWeight_pos frozenLinfty
      ⟨reconstruction (determinantField frozenOddFields frozenOddFields_scale_eq oddDualWeight)
          (oddCoordinates oddTests energyWeight_pos h),
        reconstruction_mem (determinantField_mem frozenOddFields frozenOddFields_scale_eq
          oddDualWeight) _⟩ x -
      coordTranspose (oddCoordinates oddTests energyWeight_pos)
        (oddCoordinates oddTests energyWeight_pos h) x| ≤ Frozen.detResidualMax * ‖h‖ * ‖x‖ := h1
  rwa [apply_reconstruction_sub_coordTranspose oddTests energyWeight_pos _
    (determinantField frozenOddFields frozenOddFields_scale_eq oddDualWeight)
    (determinantField_mem frozenOddFields frozenOddFields_scale_eq oddDualWeight)
    (determinantResidual frozenOddFields oddDualWeight (-1))
    (memLp_determinantResidual frozenOddFields frozenOddFields_scale_eq oddDualWeight (-1))
    (weightedLinearization_determinantField frozenOddFields frozenOddFields_scale_eq oddDualWeight
      (-1))] at h2

end Trace

section Rule

open CAS.Numerics Determinant Ball Real Finset

set_option maxRecDepth 2000 in
/-- **The residual field from node values of the ball energies.** -/
theorem frozen_residual_field_of_rule {y e : Fin 25 → ℕ → Fin 32 → ℝ}
    (hy : ∀ a, ∀ p < 40, ∀ i, |radialRule.panelNode 0 32 40 p i ^ 2 * (∫ θ in (0 : ℝ)..π,
      ‖Determinant.compensatedOddEigenfunction publishedCompensation a
          (PDE.CoordinateSystems.Spherical.point (radialRule.panelNode 0 32 40 p i) θ 0) -
        oddFrozenTable a
          (PDE.CoordinateSystems.Spherical.point (radialRule.panelNode 0 32 40 p i) θ 0)‖ ^ 2 *
          sin θ) - y a p i| ≤ e a p i)
    (hsum : ∑ a, (ampKHi a a : ℝ) * ballRuleBound (y a) (e a) ≤ 39 / 10 ^ 7) :
    ∃ p : ℝ, ∀ h x : oddTests.weighted Frozen.energyWeight,
      |⟪∑ j, oddCoordinates oddTests energyWeight_pos h j •
          (massField (determinantResidual frozenOddFields oddDualWeight p j)
            (memLp_determinantResidual frozenOddFields frozenOddFields_scale_eq oddDualWeight p
              j) - massField (oddDualField j) (memLp_oddDualField j)),
        oddTests.weightedMass energyWeight_pos x⟫| ≤ Frozen.detResidualMax * ‖h‖ * ‖x‖ := by
  refine frozen_residual_field_of_ball (T₂ := fun a ↦ ballRuleBound (y a) (e a))
    (fun a ↦ ?_) hsum
  have h := abs_integral_ball_oddTable_sub_le a (y a) (e a) (hy a)
  unfold ballRuleBound
  have := (abs_le.mp h).2
  change (∫ x in Metric.ball (0 : ℝ^3) 32,
      ‖Determinant.compensatedOddEigenfunction publishedCompensation a x -
    oddTableField 22 (frozenP a) x‖ ^ 2) ≤ _
  linarith

end Rule

end NavierStokes.Nonuniqueness.Eigenvalue
