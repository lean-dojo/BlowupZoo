/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactProfile
public import PDE.Fluid.NavierStokes.Stationary.ProfileSmoothness
import PDE.Analysis.MeasureTheory.Lp.DecayAtInfinity

/-!
# Smoothness of the exact profile

The exact profile `Ũ = exactProfile` of Proposition 1 of Hou, Wang and Yang is, almost everywhere,
the reference field `W = referenceField` plus a divergence-free velocity in `H¹(ℝ³)³`
(`exists_exactProfile_ae_eq_referenceField_add`), and `W` is smooth and divergence free with
bounded derivatives, `W ∈ L⁶ ∩ L⁴`, `∇W ∈ L³`, `DᵏW ∈ L²` for `k ≥ 1`, and all derivatives of its
stationary operator in `L²` (`referenceField_integrability`). The general smoothness theorem
`Stationary.contDiff_of_weak_profile` therefore applies as soon as the exact profile solves the
weak profile equation, which `exactProfile_spec_of_exists` gives from a split of the exact
correction.

`smoothExactProfile` is the canonical continuous member of the class of `exactProfile`, so it
agrees with `exactProfile` almost everywhere without any hypothesis
(`smoothExactProfile_ae_eq`). Given a split, it is the smooth member of that class: it is
smooth, every derivative of `smoothExactProfile - W` is square integrable, its Riesz pressure is
smooth, and the profile equation holds at every point (`smoothExactProfile_spec_of_exists`); it
is divergence free at every point (`divergence_smoothExactProfile_of_exists`), its derivatives of
positive order are square integrable, and all its derivatives are bounded, lie in `L⁴` and tend
to zero at infinity, from the Sobolev embedding for `smoothExactProfile - W` and the decay of
`W`; the gradient of its Riesz pressure is square integrable. The split itself comes from the
certificates of the frozen even fields (`exists_isExactCorrectionSplit`).

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Proposition 3 (proved in Section 2.1) and equation (2.16).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness

open MeasureTheory Filter NavierStokes.Nonuniqueness PDE
open scoped Topology

set_option linter.missingDocs true

/-- The smooth exact profile: the continuous member of the class of `exactProfile`. -/
def smoothExactProfile : ℝ^3 → ℝ^3 :=
  continuousRepresentative volume exactProfile

/-- The smooth exact profile agrees with the exact profile almost everywhere. -/
theorem smoothExactProfile_ae_eq : smoothExactProfile =ᵐ[volume] exactProfile :=
  continuousRepresentative_ae_eq _ _

/-- Given a split of the exact correction, the exact profile has a smooth member `U` with every
derivative of `U - referenceField` square integrable, a smooth Riesz pressure, and the profile
equation at every point, and `U` is divergence free. -/
theorem exists_smooth_exactProfile_of_exists (h : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂) :
    ∃ U : ℝ^3 → ℝ^3, ContDiff ℝ (⊤ : ℕ∞) U ∧ U =ᵐ[volume] exactProfile ∧
      (∀ k, MemLp (iteratedFDeriv ℝ k (U - referenceField)) 2 volume) ∧
      ContDiff ℝ (⊤ : ℕ∞) (rieszPressure U) ∧
      (∀ x, stationaryVelocityOperator U x + gradient (rieszPressure U) x = 0) ∧
      ∀ x, PDE.divergence U x = 0 := by
  obtain ⟨w₀, hw₀, hae⟩ := exists_exactProfile_ae_eq_referenceField_add
  obtain ⟨hdiv, -, -, hweak, -⟩ := exactProfile_spec_of_exists h
  have hw : Stationary.divergenceCLM (exactCorrection + w₀) = 0 := by
    rw [map_add, hdiv, hw₀, add_zero]
  obtain ⟨-, -, hDk, hF, h4⟩ := referenceField_integrability
  obtain ⟨U, hU, hUae, hU2, hP, heq⟩ := Stationary.contDiff_of_weak_profile referenceField
    contDiff_referenceField exists_bound_iteratedFDeriv_referenceField h4 hDk
    divergence_referenceField hF (exactCorrection + w₀) hw (hweak.congr_ae hae)
  refine ⟨U, hU, hUae.trans hae.symm, hU2, hP, heq, fun x ↦ ?_⟩
  have hR : U - referenceField =ᵐ[volume] Stationary.representative (exactCorrection + w₀) :=
    hUae.mono fun y hy ↦ by simp [hy]
  have hRd : ContDiff ℝ 1 (U - referenceField) :=
    (hU.sub contDiff_referenceField).of_le (by simp)
  have hsum : U = fun y ↦ referenceField y + (U - referenceField) y := by
    funext y
    simp
  rw [hsum, divergence_add_of_differentiableAt
    (contDiff_referenceField.differentiable (by simp) x) (hRd.differentiable one_ne_zero x),
    divergence_referenceField, Stationary.divergence_eq_zero_of_ae_eq_representative hRd hw hR,
    add_zero]

/-- **Smoothness of the exact profile.** Given a split of the exact correction, the smooth exact
profile is smooth, every derivative of `smoothExactProfile - referenceField` is square
integrable, its Riesz pressure is smooth, and the profile equation
`stationaryVelocityOperator Ũ + ∇P = 0`, `P = rieszPressure Ũ`, holds at every point. -/
theorem smoothExactProfile_spec_of_exists (h : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂) :
    ContDiff ℝ (⊤ : ℕ∞) smoothExactProfile ∧
      (∀ k, MemLp (iteratedFDeriv ℝ k (smoothExactProfile - referenceField)) 2 volume) ∧
      ContDiff ℝ (⊤ : ℕ∞) (rieszPressure smoothExactProfile) ∧
      ∀ x, stationaryVelocityOperator smoothExactProfile x +
        gradient (rieszPressure smoothExactProfile) x = 0 := by
  obtain ⟨U, hU, hUae, hU2, hP, heq, -⟩ := exists_smooth_exactProfile_of_exists h
  rw [show smoothExactProfile = U from continuousRepresentative_eq hU.continuous hUae]
  exact ⟨hU, hU2, hP, heq⟩

/-- Given a split of the exact correction, the smooth exact profile is divergence free at every
point. -/
theorem divergence_smoothExactProfile_of_exists (h : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂)
    (x : ℝ^3) : PDE.divergence smoothExactProfile x = 0 := by
  obtain ⟨U, hU, hUae, -, -, -, hdiv⟩ := exists_smooth_exactProfile_of_exists h
  rw [show smoothExactProfile = U from continuousRepresentative_eq hU.continuous hUae]
  exact hdiv x

/-- The near field of the smooth exact profile is square integrable. -/
theorem smoothExactProfile_nearField_memLp :
    MemLp (fun ξ ↦ smoothExactProfile ξ - (1 - unitCutoff ξ) • (‖ξ‖⁻¹ • angularDatum ξ)) 2
      volume :=
  exactProfile_nearField_memLp.ae_eq
    (smoothExactProfile_ae_eq.mono fun ξ hξ ↦ by simp only [hξ])

/-- Given a split of the exact correction, the smooth exact profile is the reference field plus a
smooth field with all derivatives square integrable. -/
private theorem smoothExactProfile_eq_add_of_exists (h : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothExactProfile - referenceField) ∧
      (∀ k, MemLp (iteratedFDeriv ℝ k (smoothExactProfile - referenceField)) 2 volume) ∧
      smoothExactProfile = referenceField + (smoothExactProfile - referenceField) := by
  obtain ⟨hU, hU2, -, -⟩ := smoothExactProfile_spec_of_exists h
  exact ⟨hU.sub contDiff_referenceField, hU2, (add_sub_cancel _ _).symm⟩

/-- Given a split of the exact correction, every derivative of positive order of the smooth exact
profile is square integrable. -/
theorem memLp_iteratedFDeriv_smoothExactProfile_of_exists
    (h : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂) {k : ℕ} (hk : 1 ≤ k) :
    MemLp (iteratedFDeriv ℝ k smoothExactProfile) 2 volume := by
  obtain ⟨hR, hR2, hsum⟩ := smoothExactProfile_eq_add_of_exists h
  rw [hsum, iteratedFDeriv_add (contDiff_referenceField.of_le (by exact_mod_cast le_top))
    (hR.of_le (by exact_mod_cast le_top))]
  exact (referenceField_integrability.2.2.1 k hk).add (hR2 k)

/-- Given a split of the exact correction, every derivative of the smooth exact profile is
bounded. -/
theorem exists_bound_iteratedFDeriv_smoothExactProfile_of_exists
    (h : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂) (k : ℕ) :
    ∃ C, ∀ x, ‖iteratedFDeriv ℝ k smoothExactProfile x‖ ≤ C := by
  obtain ⟨hR, hR2, hsum⟩ := smoothExactProfile_eq_add_of_exists h
  obtain ⟨C₁, h₁⟩ := exists_bound_iteratedFDeriv_referenceField k
  obtain ⟨C₂, h₂⟩ := SobolevSpace.GraphSpace.exists_bound_iteratedFDeriv_euclidean_of_memLp_two hR
    (k := k) fun m _ ↦ hR2 m
  refine ⟨C₁ + C₂, fun x ↦ ?_⟩
  rw [hsum, iteratedFDeriv_add_apply
    (contDiff_referenceField.of_le (m := k) (by exact_mod_cast le_top)).contDiffAt
    (hR.of_le (m := k) (by exact_mod_cast le_top)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (h₁ x) (h₂ x))

/-- Given a split of the exact correction, every derivative of the smooth exact profile lies in
`L⁴`. -/
theorem memLp_four_iteratedFDeriv_smoothExactProfile_of_exists
    (h : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂) (k : ℕ) :
    MemLp (iteratedFDeriv ℝ k smoothExactProfile) 4 volume := by
  obtain ⟨hR, hR2, hsum⟩ := smoothExactProfile_eq_add_of_exists h
  rw [hsum, iteratedFDeriv_add (contDiff_referenceField.of_le (by exact_mod_cast le_top))
    (hR.of_le (by exact_mod_cast le_top))]
  exact (memLp_four_iteratedFDeriv_referenceField k).add
    (SobolevSpace.GraphSpace.memLp_four_iteratedFDeriv_euclidean_of_memLp_two hR fun m _ ↦ hR2 m)

/-- Given a split of the exact correction, every derivative of the smooth exact profile tends
to zero at infinity: those of `referenceField` do, and those of the difference are square
integrable with bounded derivatives. -/
theorem tendsto_iteratedFDeriv_smoothExactProfile_of_exists
    (h : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂) (k : ℕ) :
    Tendsto (iteratedFDeriv ℝ k smoothExactProfile) (cocompact (ℝ^3)) (𝓝 0) := by
  obtain ⟨hR, hR2, hsum⟩ := smoothExactProfile_eq_add_of_exists h
  obtain ⟨C, hC⟩ := SobolevSpace.GraphSpace.exists_bound_iteratedFDeriv_euclidean_of_memLp_two hR
    (k := k + 1) fun m _ ↦ hR2 m
  have hRk : Tendsto (iteratedFDeriv ℝ k (smoothExactProfile - referenceField))
      (cocompact (ℝ^3)) (𝓝 0) :=
    (hR2 k).tendsto_cocompact_zero_of_norm_fderiv_le two_ne_zero ENNReal.ofNat_ne_top
      (hR.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top k))
      fun x ↦ (norm_fderiv_iteratedFDeriv).trans_le (hC x)
  rw [hsum, iteratedFDeriv_add (contDiff_referenceField.of_le (by exact_mod_cast le_top))
    (hR.of_le (by exact_mod_cast le_top))]
  have h₀ := (tendsto_iteratedFDeriv_referenceField k).add hRk
  rw [add_zero] at h₀
  exact h₀

/-- Given a split of the exact correction, the gradient of the Riesz pressure of the smooth exact
profile is square integrable. -/
theorem memLp_fderiv_rieszPressure_smoothExactProfile_of_exists
    (h : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂) :
    MemLp (fderiv ℝ (rieszPressure smoothExactProfile)) 2 volume := by
  have hU := (smoothExactProfile_spec_of_exists h).1
  have h0 := (memLp_four_iteratedFDeriv_smoothExactProfile_of_exists h 0).norm
  simp only [norm_iteratedFDeriv_zero] at h0
  exact memLp_fderiv_rieszPressure hU ((memLp_norm_iff hU.continuous.aestronglyMeasurable).mp h0)
    (exists_bound_iteratedFDeriv_smoothExactProfile_of_exists h)
    fun _ hk ↦ memLp_iteratedFDeriv_smoothExactProfile_of_exists h hk

end NavierStokes.Nonuniqueness
