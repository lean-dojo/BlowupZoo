/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.StrainScalars
public import EulerBlowup.Boundary.Stability.FiniteRankBounds
public import BoussinesqBlowup.Boundary.Stability.BudgetNonneg

/-!
# The scalar bounds of the Euler inner estimate

## Motivation

Six components of the energy are numbers: four strain functionals and two jets at the origin.
Each solves an ordinary differential equation along the Euler solution. Is its forcing within
the Boussinesq budget up to an error of size `δ + ν^{-γ}`? (step 4 of the Euler outline, the
scalars of Part I (5.68), (5.74)-(5.80) and Appendix D.1 for the Euler split; questions
`bb-steps` and `bb-euler`)

## The idea

The six scalars of `E_{4,m}` solve their ODEs along a bootstrap history with the right derivatives
`SplitHistory.scalarTendency` (`StrainScalars.lean`, `JetScalars.lean`). This file bounds their
forcings `G_k + d_k s_k` with the Boussinesq dampings `d_k` by the Boussinesq budgets `b_k` plus
`K (δ + ν^{-γ})` (`SplitHistory.IsScalarBound`), as `innerEstimate_of_forcingBounds` asks.

* The jet scalars `θ_xyx(0)`, `ω_xy(0)` are bounded by `exists_isScalarBound_jets`, from the
  bundle alone.
* The strain scalars have the forcings of the Boussinesq strain ODEs (5.68), (5.78) with the
  strain forcings of the Euler split, `G^E_ω = ∂ₜ⁺ω₁ - c̄_ω^N ω₁ - η₁` and
  `G^E_η = ∂ₜ⁺η₁ - 2 c̄_ω^N η₁` (`SplitHistory.strainForcing`), in place of the Boussinesq ones:
  `G₀ + d₀ s₀ = s₁ - (4/π) ⟨G^E_ω, χ_ode f_*⟩` and likewise for `s₁`, `s₃`, while `c_ω(ω)` adds the
  damping defect `(c̄_ω^N + k_strain(0) - λ̄) c_ω(ω₁)`, the strain response of the modes with the
  coefficients of the Euler split, and the term `(b_strain - c_ω(ω₁)) k_strain(0)` of the 3D
  strain coefficient `b_strain = u_x(φ₁)(0)` of the strain mode. The response and the 3D strain
  are bounded here: the coefficients of the Euler split are within the coefficient budgets up to
  `K δ` (`exists_abs_coefficient_le_of_bootstrap`, `exists_remainder_comparison`), and the
  budget `N_{Ŵ₂,ode}` of the bundle absorbs the rest.
* The four integrals `(4/π) |⟨G^E_j, q f_*⟩|` are the analytic input: they are the Euler form of
  the integrals (D.17) of Part I, Appendix D.1, and are a hypothesis of this module: within the
  Boussinesq budgets `Γ_k + N_k` up to `μ_k K (δ + ν^{-γ})` (`StrainForcingBounds`). The paper
  treats the difference of the Euler and the Boussinesq forcings as perturbative (Part I,
  Section 6.4.9); its proof needs the integration by parts of the transport difference with the
  divergence `(C_l/r) φ_x`, the velocity comparisons, the modified weight of `ξ₁` beyond `ν/2`
  in the `η` forcings and the domination of the forcing tables at the Euler state. That proof
  is `exists_strainForcingBounds` (`StrainForcingEstimate.lean`).

## Main results

* `exists_hasScalarEvolution_isScalarBound`: the scalar input of
  `innerEstimate_of_forcingBounds`. For `0 < γ ≤ 1/3` there are `K ≥ 0` and `ν₁ ≥ 1` such that
  every bootstrap history with `ν ≥ ν₁`, `δ ≤ ν₁⁻¹` has the scalar evolution with
  `G = scalarTendency` and the six scalar bounds with the error `K (δ + ν^{-γ})` (all profiles
  with `P.Spec`, all data and budgets with the bundle, all budgets of the mode vorticities, all
  constants with `StrainForcingBounds`).
* `StrainForcingBounds` (definition): the four strain forcing bounds, in the order of the
  scalars `c_ω(ω₁ χ_ode)`, `c_ω(η₁ χ_ode)`, `c_ω(ω)`, `c_ω(η₁)`.
* `SplitHistory.strainForcing` (definition): the strain forcings `G^E_ω`, `G^E_η`.
* `SplitHistory.IsSupportedHistory.scalarForcing_omegaCutoff_eq`,
  `SplitHistory.IsSupportedHistory.scalarForcing_etaCutoff_eq`,
  `SplitHistory.IsSupportedHistory.scalarForcing_omega_eq`,
  `SplitHistory.IsSupportedHistory.scalarForcing_eta_eq`: the forcings of the strain scalars as
  pairings of the strain forcings (all supported histories, all times of `(0, T₀)`).
* `SplitHistory.IsSupportedHistory.abs_scalarForcing_omegaCutoff_le`,
  `SplitHistory.IsSupportedHistory.abs_scalarForcing_etaCutoff_le`,
  `SplitHistory.IsSupportedHistory.abs_scalarForcing_eta_le`,
  `SplitHistory.IsSupportedHistory.abs_scalarForcing_omega_le`: the four bounds at one time.

## Relations

The scalar tendencies and the equations of the strain scalars are in `StrainScalars.lean`, the
jet scalars in `JetScalars.lean`; `SplitHistory.HasScalarEvolution` and
`SplitHistory.IsScalarBound` are defined in `ScalarComponents.lean`. The coefficients of the
split are bounded by `exists_abs_coefficient_le_of_bootstrap` and
`exists_remainder_comparison` (`FiniteRankBounds.lean`).

`exists_bootstrapEstimates` (`InnerInputs.lean`) uses
`exists_hasScalarEvolution_isScalarBound` with the bounds of `exists_strainForcingBounds`
(`StrainForcingEstimate.lean`) for the six scalar components of the inner estimate.

## What stays open

`StrainForcingBounds` is a hypothesis of `exists_hasScalarEvolution_isScalarBound`;
`StrainForcingEstimate.lean` proves it. `P.Spec`, the bundle and the vorticity budgets of the
modes are hypotheses. The constants `K` and `ν₁` are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.68), (5.74)-(5.80), (6.89),
  Section 6.4.9 and Appendix D.1.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter MeasureTheory Boussinesq Boussinesq.BoundaryBlowup PDE
open Boussinesq.HalfPlane (lifeSpan)
open scoped NNReal ENNReal Topology

set_option linter.missingDocs true

namespace SplitHistory

variable (S : SplitHistory) (P : FrozenProfile) (D : FiniteRankData) (χ : ℝ → ℝ) (ν : ℝ)

/-- **The strain forcings of the Euler split**, the Euler form of the forcings `G₁`, `G₂` of the
strain ODEs (5.68): `G^E_ω = ∂ₜ⁺ω₁ - c̄_ω^N ω₁ - η₁` and `G^E_η = ∂ₜ⁺η₁ - 2 c̄_ω^N η₁`, with the
rate `c̄_ω^N` of the numerical profile and the right time derivative `∂ₜ⁺W₁` of the energy
component. -/
def strainForcing (j : Fin 2) (t : ℝ) : ℝ^2 → ℝ :=
  ![fun x ↦ (S.remainderDeriv P D χ ν t).omega x -
      P.numericalVorticityRate * (S.remainder t).omega x - (S.remainder t).eta x,
    fun x ↦ (S.remainderDeriv P D χ ν t).eta x -
      2 * P.numericalVorticityRate * (S.remainder t).eta x] j

end SplitHistory

/-- **The strain forcing bounds of the Euler split**, the Euler form of the integrals (D.17) and of
the `c_ω(ω)` inequality of Part I, Appendix D.1: for every `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, bootstrap history
and time `t ∈ (0, T₀)` at which the bootstrap premise holds, the pairings of the strain forcings
`G^E_ω`, `G^E_η` with `χ_ode f_*` and `f_*` are within the Boussinesq budgets `Γ_k + N_k` up to
`μ_k K (δ + ν^{-γ})`, in the order of the scalars `c_ω(ω₁ χ_ode)`, `c_ω(η₁ χ_ode)`, `c_ω(ω)`,
`c_ω(η₁)` (budget indices `0, 1, 3, 2`). -/
structure StrainForcingBounds (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D)
    (χ : ℝ → ℝ) (ν₂ K ν₁ γ : ℝ) : Prop where
  /-- The forcing of `c_ω(ω₁ χ_ode)`. -/
  omegaCutoff : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory,
    S.IsBootstrapHistory P D χ ν ν₂ δ → ∀ t ∈ Ioo 0 S.horizon, S.IsInnerPremise P B χ ν t →
      4 / Real.pi * |strainPairing odeCutoff (S.strainForcing P D χ ν 0 t)| ≤
        B.scalar.strainLinear 0 + B.scalar.strainNonlinear 0 +
          scalarScale 0 * (K * (δ + ν ^ (-γ)))
  /-- The forcing of `c_ω(η₁ χ_ode)`. -/
  etaCutoff : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory,
    S.IsBootstrapHistory P D χ ν ν₂ δ → ∀ t ∈ Ioo 0 S.horizon, S.IsInnerPremise P B χ ν t →
      4 / Real.pi * |strainPairing odeCutoff (S.strainForcing P D χ ν 1 t)| ≤
        B.scalar.strainLinear 1 + B.scalar.strainNonlinear 1 +
          scalarScale 1 * (K * (δ + ν ^ (-γ)))
  /-- The forcing of `c_ω(ω)` through `ω₁`. -/
  omega : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory,
    S.IsBootstrapHistory P D χ ν ν₂ δ → ∀ t ∈ Ioo 0 S.horizon, S.IsInnerPremise P B χ ν t →
      4 / Real.pi * |strainPairing 1 (S.strainForcing P D χ ν 0 t)| ≤
        B.scalar.strainLinear 3 + B.scalar.strainNonlinear 3 +
          scalarScale 2 * (K * (δ + ν ^ (-γ)))
  /-- The forcing of `c_ω(η₁)`. -/
  eta : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory,
    S.IsBootstrapHistory P D χ ν ν₂ δ → ∀ t ∈ Ioo 0 S.horizon, S.IsInnerPremise P B χ ν t →
      4 / Real.pi * |strainPairing 1 (S.strainForcing P D χ ν 1 t)| ≤
        B.scalar.strainLinear 2 + B.scalar.strainNonlinear 2 +
          scalarScale 3 * (K * (δ + ν ^ (-γ)))

/-! ### The forcings of the strain scalars -/

private theorem strainPairing_sub_mul_sub {q T w e : ℝ^2 → ℝ} (a : ℝ)
    (hT : IntegrableOn (fun y ↦ q y * strainKernel y * T y) quadrant)
    (hw : IntegrableOn (fun y ↦ q y * strainKernel y * w y) quadrant)
    (he : IntegrableOn (fun y ↦ q y * strainKernel y * e y) quadrant) :
    strainPairing q (fun x ↦ T x - a * w x - e x) =
      strainPairing q T - a * strainPairing q w - strainPairing q e := by
  have hfun : (fun y ↦ q y * strainKernel y * (T y - a * w y - e y)) = fun y ↦
      q y * strainKernel y * T y - a * (q y * strainKernel y * w y) -
        q y * strainKernel y * e y := by
    funext y; ring
  have hw' : IntegrableOn (fun y ↦ a * (q y * strainKernel y * w y)) quadrant := hw.const_mul a
  have hTw : IntegrableOn (fun y ↦ q y * strainKernel y * T y -
      a * (q y * strainKernel y * w y)) quadrant := hT.sub hw'
  simp only [strainPairing]
  rw [hfun, integral_sub hTw he, integral_sub hT hw', integral_const_mul]

private theorem strainPairing_sub_mul {q T w : ℝ^2 → ℝ} (a : ℝ)
    (hT : IntegrableOn (fun y ↦ q y * strainKernel y * T y) quadrant)
    (hw : IntegrableOn (fun y ↦ q y * strainKernel y * w y) quadrant) :
    strainPairing q (fun x ↦ T x - a * w x) = strainPairing q T - a * strainPairing q w := by
  have hfun : (fun y ↦ q y * strainKernel y * (T y - a * w y)) = fun y ↦
      q y * strainKernel y * T y - a * (q y * strainKernel y * w y) := by
    funext y; ring
  have hw' : IntegrableOn (fun y ↦ a * (q y * strainKernel y * w y)) quadrant := hw.const_mul a
  simp only [strainPairing]
  rw [hfun, integral_sub hT hw', integral_const_mul]

namespace SplitHistory.IsSupportedHistory

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {χ : ℝ → ℝ} {ν ν₂ δ : ℝ}
  (h : S.IsSupportedHistory P D χ ν ν₂ δ) {B : Budgets D}
include h

/-- **The forcing of `c_ω(ω₁ χ_ode)`** at a time of `(0, T₀)`:
`G₀ + d₀ s₀ = c_ω(η₁ χ_ode) - (4/π) ⟨G^E_ω, χ_ode f_*⟩`. -/
theorem scalarForcing_omegaCutoff_eq (hP : P.Spec) (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν) (lbar : ℝ) {t : ℝ}
    (ht : t ∈ Ioo 0 S.horizon) :
    S.scalarTendency P D χ ν lbar 0 t + P.scalarDamping lbar 0 * S.scalarValue P χ ν 0 t =
      S.scalarValue P χ ν 1 t -
        4 / Real.pi * strainPairing odeCutoff (S.strainForcing P D χ ν 0 t) := by
  have hχ : ContinuousOn odeCutoff quadrant := continuous_odeCutoff.continuousOn
  have htI : t ∈ Icc 0 S.horizon := Ioo_subset_Icc_self ht
  have hT := (h.hasDerivWithinAt_strainPairing hP C hν hν0 hχ abs_odeCutoff_le_one 0 ht).1
  have hω := h.integrableOn_strainPairing hP C hν hν0 hχ abs_odeCutoff_le_one 0 htI
  have hη := h.integrableOn_strainPairing hP C hν hν0 hχ abs_odeCutoff_le_one 1 htI
  have hF : strainPairing odeCutoff (S.strainForcing P D χ ν 0 t) =
      strainPairing odeCutoff (S.remainderDeriv P D χ ν t).omega -
        P.numericalVorticityRate * strainPairing odeCutoff (S.remainder t).omega -
          strainPairing odeCutoff (S.remainder t).eta :=
    strainPairing_sub_mul_sub _ hT hω hη
  have hG : S.scalarTendency P D χ ν lbar 0 t =
      -(4 / Real.pi) * strainPairing odeCutoff (S.remainderDeriv P D χ ν t).omega := by
    simp [scalarTendency, ht]
  rw [hG, hF, show S.scalarValue P χ ν 0 t =
      -(4 / Real.pi) * strainPairing odeCutoff (S.remainder t).omega from
    strainAtOrigin_mul_eq _ _, show S.scalarValue P χ ν 1 t =
      -(4 / Real.pi) * strainPairing odeCutoff (S.remainder t).eta from
    strainAtOrigin_mul_eq _ _]
  simp only [FrozenProfile.scalarDamping, Matrix.cons_val_zero]
  ring

/-- **The forcing of `c_ω(η₁ χ_ode)`** at a time of `(0, T₀)`:
`G₁ + d₁ s₁ = -(4/π) ⟨G^E_η, χ_ode f_*⟩`. -/
theorem scalarForcing_etaCutoff_eq (hP : P.Spec) (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν) (lbar : ℝ) {t : ℝ}
    (ht : t ∈ Ioo 0 S.horizon) :
    S.scalarTendency P D χ ν lbar 1 t + P.scalarDamping lbar 1 * S.scalarValue P χ ν 1 t =
      -(4 / Real.pi) * strainPairing odeCutoff (S.strainForcing P D χ ν 1 t) := by
  have hχ : ContinuousOn odeCutoff quadrant := continuous_odeCutoff.continuousOn
  have htI : t ∈ Icc 0 S.horizon := Ioo_subset_Icc_self ht
  have hT := (h.hasDerivWithinAt_strainPairing hP C hν hν0 hχ abs_odeCutoff_le_one 1 ht).1
  have hη := h.integrableOn_strainPairing hP C hν hν0 hχ abs_odeCutoff_le_one 1 htI
  have hF : strainPairing odeCutoff (S.strainForcing P D χ ν 1 t) =
      strainPairing odeCutoff (S.remainderDeriv P D χ ν t).eta -
        2 * P.numericalVorticityRate * strainPairing odeCutoff (S.remainder t).eta :=
    strainPairing_sub_mul _ hT hη
  have hG : S.scalarTendency P D χ ν lbar 1 t =
      -(4 / Real.pi) * strainPairing odeCutoff (S.remainderDeriv P D χ ν t).eta := by
    simp [scalarTendency, ht]
  rw [hG, hF, show S.scalarValue P χ ν 1 t =
      -(4 / Real.pi) * strainPairing odeCutoff (S.remainder t).eta from
    strainAtOrigin_mul_eq _ _]
  simp only [FrozenProfile.scalarDamping, Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- **The forcing of `c_ω(η₁)`** at a time of `(0, T₀)`: `G₃ + d₃ s₃ = -(4/π) ⟨G^E_η, f_*⟩`. -/
theorem scalarForcing_eta_eq (hP : P.Spec) (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν) (lbar : ℝ) {t : ℝ}
    (ht : t ∈ Ioo 0 S.horizon) :
    S.scalarTendency P D χ ν lbar 3 t + P.scalarDamping lbar 3 * S.scalarValue P χ ν 3 t =
      -(4 / Real.pi) * strainPairing 1 (S.strainForcing P D χ ν 1 t) := by
  have h1 : ContinuousOn (1 : ℝ^2 → ℝ) quadrant := continuousOn_const
  have h11 : ∀ y, |(1 : ℝ^2 → ℝ) y| ≤ 1 := fun _ ↦ by simp
  have htI : t ∈ Icc 0 S.horizon := Ioo_subset_Icc_self ht
  have hT := (h.hasDerivWithinAt_strainPairing hP C hν hν0 h1 h11 1 ht).1
  have hη := h.integrableOn_strainPairing hP C hν hν0 h1 h11 1 htI
  have hF : strainPairing 1 (S.strainForcing P D χ ν 1 t) =
      strainPairing 1 (S.remainderDeriv P D χ ν t).eta -
        2 * P.numericalVorticityRate * strainPairing 1 (S.remainder t).eta :=
    strainPairing_sub_mul _ hT hη
  have hG : S.scalarTendency P D χ ν lbar 3 t =
      -(4 / Real.pi) * strainPairing 1 (S.remainderDeriv P D χ ν t).eta := by
    simp [scalarTendency, ht]
  rw [hG, hF, show S.scalarValue P χ ν 3 t =
      -(4 / Real.pi) * strainPairing 1 (S.remainder t).eta from strainAtOrigin_eq _]
  simp only [FrozenProfile.scalarDamping, Matrix.cons_val]
  ring

/-- **The forcing of `c_ω(ω)`** at a time of `(0, T₀)`, the stopping times of the modes included:
`G₂ + d₂ s₂ = c_ω(η₁) - (4/π) ⟨G^E_ω, f_*⟩ + (c̄_ω^N + k_strain(0) - λ̄) c_ω(ω₁) +
(b_strain(t) - c_ω(ω₁)) k_strain(0) + strainResponseForcing`, with the coefficients `b_m` of the
Euler split: the strain mode carries the 3D strain `b_strain = u_x(φ₁)(0)`, not `c_ω(ω₁)`. -/
theorem scalarForcing_omega_eq (hP : P.Spec) (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν) (lbar : ℝ) {t : ℝ}
    (ht : t ∈ Ioo 0 S.horizon) :
    S.scalarTendency P D χ ν lbar 2 t + P.scalarDamping lbar 2 * S.scalarValue P χ ν 2 t =
      S.scalarValue P χ ν 3 t - 4 / Real.pi * strainPairing 1 (S.strainForcing P D χ ν 0 t) +
        (P.numericalVorticityRate + D.kernel none (.inl none) 0 - lbar) *
          strainAtOrigin (S.remainder t).omega +
        (S.coefficient P D χ ν (.inl none) t - strainAtOrigin (S.remainder t).omega) *
          D.kernel none (.inl none) 0 +
        D.strainResponseForcing (S.coefficient P D χ ν) (fun m ↦ deriv (D.kernel none m))
          (fun m ↦ strainAtOrigin (D.jump m).omega) lbar t := by
  obtain ⟨Rs, -, -, hstrain, -⟩ := C.separated.exists_separated
  set Rv := Rs.toSeparatedVorticity hstrain
  have hk := C.hasDerivWithJump_kernel
  have htI : t ∈ Icc 0 S.horizon := Ioo_subset_Icc_self ht
  have hct : ∀ m, ContinuousOn (S.coefficient P D χ ν m) (Icc 0 t) := fun m ↦
    (h.split.continuousOn_coefficient m).mono (Icc_subset_Icc_right ht.2.le)
  have key := Rv.sum_responseDeriv_sub_eq (b := S.coefficient P D χ ν) (lbar := lbar) hk
    ht.1.le hct
  have hsplit := h.strainAtOrigin_perturbation_eq hP C hν hν0 htI
  have h1 : ContinuousOn (1 : ℝ^2 → ℝ) quadrant := continuousOn_const
  have h11 : ∀ y, |(1 : ℝ^2 → ℝ) y| ≤ 1 := fun _ ↦ by simp
  have hT := (h.hasDerivWithinAt_strainPairing hP C hν hν0 h1 h11 0 ht).1
  have hω := h.integrableOn_strainPairing hP C hν hν0 h1 h11 0 htI
  have hη := h.integrableOn_strainPairing hP C hν hν0 h1 h11 1 htI
  have hF : strainPairing 1 (S.strainForcing P D χ ν 0 t) =
      strainPairing 1 (S.remainderDeriv P D χ ν t).omega -
        P.numericalVorticityRate * strainPairing 1 (S.remainder t).omega -
          strainPairing 1 (S.remainder t).eta :=
    strainPairing_sub_mul_sub _ hT hω hη
  have hG : S.scalarTendency P D χ ν lbar 2 t =
      -(4 / Real.pi) * strainPairing 1 (S.remainderDeriv P D χ ν t).omega +
        S.finiteRankStrainDeriv P D χ ν t := by
    simp [scalarTendency, ht]
  have hx : strainAtOrigin (S.remainder t).omega =
      -(4 / Real.pi) * strainPairing 1 (S.remainder t).omega := strainAtOrigin_eq _
  have hs3 : S.scalarValue P χ ν 3 t = -(4 / Real.pi) * strainPairing 1 (S.remainder t).eta :=
    strainAtOrigin_eq _
  have hs2 : S.scalarValue P χ ν 2 t = strainAtOrigin (S.perturbation P χ ν t).omega := rfl
  rw [hG, hF, hs2, hsplit]
  simp only [FrozenProfile.scalarDamping, Matrix.cons_val, finiteRankStrainDeriv]
  linear_combination key - hs3 - P.numericalVorticityRate * hx

end SplitHistory.IsSupportedHistory

/-! ### The scalar bounds at one time -/

private theorem one_div_mul_abs_le {μ X A e : ℝ} (hμ : 0 < μ) (hX : |X| ≤ A + μ * e) :
    1 / μ * |X| ≤ A / μ + e := by
  rw [one_div_mul_eq_div, div_le_iff₀ hμ, add_mul, div_mul_cancel₀ _ hμ.ne']
  linarith

namespace SplitHistory.IsSupportedHistory

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {χ : ℝ → ℝ} {ν ν₂ δ : ℝ}
  (h : S.IsSupportedHistory P D χ ν ν₂ δ) {B : Budgets D}
include h

/-- **The bound of `c_ω(ω₁ χ_ode)`** at a time of `(0, T₀)`: from `E_{4,m}(t) ≤ E_*` and the
strain forcing bound with the error `μ₀ e`, `|G₀ + d₀ s₀| / μ₀ ≤ b₀ + e`. -/
theorem abs_scalarForcing_omegaCutoff_le (hP : P.Spec) (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν) {t : ℝ} (ht : t ∈ Ioo 0 S.horizon)
    (hE : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold) {e : ℝ}
    (hF : 4 / Real.pi * |strainPairing odeCutoff (S.strainForcing P D χ ν 0 t)| ≤
      B.scalar.strainLinear 0 + B.scalar.strainNonlinear 0 + scalarScale 0 * e) :
    1 / (scalarScale 0 : ℝ) * |S.scalarTendency P D χ ν B.strainDamping 0 t +
      P.scalarDamping B.strainDamping 0 * S.scalarValue P χ ν 0 t| ≤
      P.scalarBudget B.scalar 0 + e := by
  rw [h.scalarForcing_omegaCutoff_eq hP C hν hν0 _ ht, show P.scalarBudget B.scalar 0 =
    (B.scalar.strainLinear 0 + B.scalar.strainNonlinear 0 + scalarScale 1 * energyThreshold) /
      scalarScale 0 from rfl]
  have hs : |S.scalarValue P χ ν 1 t| ≤ scalarScale 1 * energyThreshold :=
    abs_scalarFunctional_le_of_modifiedEnergy₄ energyThreshold_pos.le hE 1
  have hpi : 0 < 4 / Real.pi := by positivity
  refine one_div_mul_abs_le (by norm_num [scalarScale]) ((abs_sub _ _).trans ?_)
  rw [abs_mul, abs_of_pos hpi]
  linarith

/-- **The bound of `c_ω(η₁ χ_ode)`** at a time of `(0, T₀)`: from the strain forcing bound with
the error `μ₁ e`, `|G₁ + d₁ s₁| / μ₁ ≤ b₁ + e`. -/
theorem abs_scalarForcing_etaCutoff_le (hP : P.Spec) (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν) {t : ℝ} (ht : t ∈ Ioo 0 S.horizon) {e : ℝ}
    (hF : 4 / Real.pi * |strainPairing odeCutoff (S.strainForcing P D χ ν 1 t)| ≤
      B.scalar.strainLinear 1 + B.scalar.strainNonlinear 1 + scalarScale 1 * e) :
    1 / (scalarScale 1 : ℝ) * |S.scalarTendency P D χ ν B.strainDamping 1 t +
      P.scalarDamping B.strainDamping 1 * S.scalarValue P χ ν 1 t| ≤
      P.scalarBudget B.scalar 1 + e := by
  rw [h.scalarForcing_etaCutoff_eq hP C hν hν0 _ ht, show P.scalarBudget B.scalar 1 =
    (B.scalar.strainLinear 1 + B.scalar.strainNonlinear 1) / scalarScale 1 from rfl]
  have hpi : 0 < 4 / Real.pi := by positivity
  refine one_div_mul_abs_le (by norm_num [scalarScale]) ?_
  rw [abs_mul, abs_neg, abs_of_pos hpi]
  exact hF

/-- **The bound of `c_ω(η₁)`** at a time of `(0, T₀)`: from the strain forcing bound with the
error `μ₃ e`, `|G₃ + d₃ s₃| / μ₃ ≤ b₃ + e`. -/
theorem abs_scalarForcing_eta_le (hP : P.Spec) (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν) {t : ℝ} (ht : t ∈ Ioo 0 S.horizon) {e : ℝ}
    (hF : 4 / Real.pi * |strainPairing 1 (S.strainForcing P D χ ν 1 t)| ≤
      B.scalar.strainLinear 2 + B.scalar.strainNonlinear 2 + scalarScale 3 * e) :
    1 / (scalarScale 3 : ℝ) * |S.scalarTendency P D χ ν B.strainDamping 3 t +
      P.scalarDamping B.strainDamping 3 * S.scalarValue P χ ν 3 t| ≤
      P.scalarBudget B.scalar 3 + e := by
  rw [h.scalarForcing_eta_eq hP C hν hν0 _ ht, show P.scalarBudget B.scalar 3 =
    (B.scalar.strainLinear 2 + B.scalar.strainNonlinear 2) / scalarScale 3 from rfl]
  have hpi : 0 < 4 / Real.pi := by positivity
  refine one_div_mul_abs_le (by norm_num [scalarScale]) ?_
  rw [abs_mul, abs_neg, abs_of_pos hpi]
  exact hF

/-- **The bound of `c_ω(ω)`** at a time of `(0, T₀)`: from `E_{4,m}(t) ≤ E_*`, the strain forcing
bound with the error `μ₂ e`, the bound `κ` of the difference `b_strain(t) - c_ω(ω₁)` of the 3D
and the planar strain of `ω₁`, and coefficient envelopes `|b_m| ≤ c_m E_* + η` on `[0, t]`,
`|G₂ + d₂ s₂| / μ₂ ≤ b₂ + e + (η Σ + κ |k_strain(0)|) / μ₂`, with
`Σ = ∑_{m ≠ strain} s^I_m + ∑_m (s^J_m + s^D_m)` of the strain budgets of the modes: the damping
defect and the strain response at the level `E_*` are within the budget `N_{Ŵ₂,ode}` of the
bundle. -/
theorem abs_scalarForcing_omega_le (hP : P.Spec) (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν) {t : ℝ} (ht : t ∈ Ioo 0 S.horizon)
    (hE : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold) {e η κ : ℝ} (hη : 0 ≤ η)
    (hF : 4 / Real.pi * |strainPairing 1 (S.strainForcing P D χ ν 0 t)| ≤
      B.scalar.strainLinear 3 + B.scalar.strainNonlinear 3 + scalarScale 2 * e)
    (hdef : |S.coefficient P D χ ν (.inl none) t - strainAtOrigin (S.remainder t).omega| ≤ κ)
    (hC : ∀ m, ∀ s ∈ Icc 0 t, |S.coefficient P D χ ν m s| ≤
      B.spaceTime.coefficient m * energyThreshold + η) :
    1 / (scalarScale 2 : ℝ) * |S.scalarTendency P D χ ν B.strainDamping 2 t +
      P.scalarDamping B.strainDamping 2 * S.scalarValue P χ ν 2 t| ≤
      P.scalarBudget B.scalar 2 + (e + (η * (∑ m ∈ Finset.univ.erase (.inl none),
        B.spaceTime.strainInitial m +
          ∑ m, (B.spaceTime.strainJump m + B.spaceTime.strainDefect m)) +
          κ * |D.kernel none (.inl none) 0|) / scalarScale 2) := by
  have hE0 := energyThreshold_pos
  have htI : t ∈ Icc 0 S.horizon := Ioo_subset_Icc_self ht
  have hμ2 : (0 : ℝ) < scalarScale 2 := by norm_num [scalarScale]
  have hpi : 0 < 4 / Real.pi := by positivity
  rw [h.scalarForcing_omega_eq hP C hν hν0 _ ht, show P.scalarBudget B.scalar 2 =
    (B.scalar.strainLinear 3 + B.scalar.strainNonlinear 3 + scalarScale 3 * energyThreshold +
      B.scalar.strainFiniteRank) / scalarScale 2 from rfl]
  refine one_div_mul_abs_le hμ2 ?_
  -- the strain of `ω₁`
  have h1 : ContinuousOn (1 : ℝ^2 → ℝ) quadrant := continuousOn_const
  have h11 : ∀ y, |(1 : ℝ^2 → ℝ) y| ≤ 1 := fun _ ↦ by simp
  have hint : IntegrableOn (fun y ↦ strainKernel y * (S.remainder t).omega y) quadrant :=
    (h.integrableOn_strainPairing hP C hν hν0 h1 h11 0 htI).congr_fun (fun y _ ↦ by simp)
      isOpen_quadrant.measurableSet
  have hxb := abs_strainAtOrigin_le_of_modifiedEnergy₄ C hE0.le hE hint
  -- the strain response at the level `E_*`
  obtain ⟨hI, hJ', hD⟩ := C.spaceTime.strain_bounds (k' := fun m ↦ deriv (D.kernel none m))
    (J := fun m ↦ strainAtOrigin (D.jump m).omega) (fun m ↦ Filter.EventuallyEq.rfl)
    (fun m ↦ rfl)
  have hRf := D.abs_strainResponseForcing_le (b := S.coefficient P D χ ν)
    (k' := fun m ↦ deriv (D.kernel none m)) (J := fun m ↦ strainAtOrigin (D.jump m).omega)
    (lbar := B.strainDamping) (c := B.spaceTime.coefficient) (η := fun _ ↦ η)
    ht.1.le hE0.le C.coefficient_nonneg (fun _ ↦ hη) C.strain.strainDefect_nonneg
    C.spaceTime.stoppingTime_pos hC hI hJ' hD
  have hηs : (∑ m ∈ Finset.univ.erase (.inl none), η * B.spaceTime.strainInitial m +
      ∑ m, η * (B.spaceTime.strainJump m + B.spaceTime.strainDefect m)) =
      η * (∑ m ∈ Finset.univ.erase (.inl none), B.spaceTime.strainInitial m +
        ∑ m, (B.spaceTime.strainJump m + B.spaceTime.strainDefect m)) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  rw [hηs] at hRf
  have hN := C.strain.finiteRank_le
  have hk₀ : strainAtOrigin (D.solution (.inl none) 0).omega = D.kernel none (.inl none) 0 := rfl
  rw [hk₀] at hN
  -- the pieces
  have hδC : |(P.numericalVorticityRate + D.kernel none (.inl none) 0 - B.strainDamping) *
      strainAtOrigin (S.remainder t).omega| ≤
      |P.numericalVorticityRate + D.kernel none (.inl none) 0 - B.strainDamping| *
        (vorticityStrainScale * energyThreshold) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxb (abs_nonneg _)
  have hDf : |(S.coefficient P D χ ν (.inl none) t - strainAtOrigin (S.remainder t).omega) *
      D.kernel none (.inl none) 0| ≤ κ * |D.kernel none (.inl none) 0| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hdef (abs_nonneg _)
  have hs3 : |S.scalarValue P χ ν 3 t| ≤ scalarScale 3 * energyThreshold :=
    abs_scalarFunctional_le_of_modifiedEnergy₄ hE0.le hE 3
  have hFa : |4 / Real.pi * strainPairing 1 (S.strainForcing P D χ ν 0 t)| ≤
      B.scalar.strainLinear 3 + B.scalar.strainNonlinear 3 + scalarScale 2 * e := by
    rw [abs_mul, abs_of_pos hpi]; exact hF
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)) le_rfl)).trans ?_
  rw [mul_add, mul_div_cancel₀ _ hμ2.ne']
  linarith

end SplitHistory.IsSupportedHistory

/-! ### The scalar input of the inner estimate -/

/-- **The scalar input of `innerEstimate_of_forcingBounds`**: from `P.Spec`, the bundle, the
vorticity budgets of the modes and the strain forcing bounds `H` (constant `K₀`, threshold
`ν₀ ≥ 1`), for `0 < γ ≤ 1/3` there are `K ≥ 0` and `ν₁ ≥ 1` such that every bootstrap history
with `ν ≥ ν₁`, `δ ≤ ν₁⁻¹` has the scalar evolution `HasScalarEvolution` with
`G = scalarTendency` and the six scalar bounds `IsScalarBound` with the error `K (δ + ν^{-γ})`.
With it the six scalar components of the energy obey the Boussinesq inequalities up to a small
error. Proof: the jet scalars, the damping defect, the strain response of the modes and the 3D
strain of the strain mode are bounded here; the strain forcing integrals are the input `H`. -/
theorem exists_hasScalarEvolution_isScalarBound {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} (hP : P.Spec) (C : Certificates P D B) {b : D.Mode → ℝ}
    (hV : ModeVorticityCertificates D b) (χ : ℝ → ℝ) (ν₂ : ℝ) {γ K₀ ν₀ : ℝ} (hγ : 0 < γ)
    (hγ3 : γ ≤ 1 / 3) (hK₀ : 0 ≤ K₀) (hν₀ : 1 ≤ ν₀)
    (H : StrainForcingBounds P D B χ ν₂ K₀ ν₀ γ) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory,
      S.IsBootstrapHistory P D χ ν ν₂ δ → ∃ G, S.HasScalarEvolution P χ ν G ∧
        ∀ k, S.IsScalarBound P B χ ν G k (K * (δ + ν ^ (-γ))) := by
  by_cases hχ : IsTruncationCutoff χ
  swap
  · refine ⟨0, 1, le_rfl, le_rfl, fun ν _ δ _ S hS ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, -⟩ := hS.admissible
    exact absurd hA.cutoff hχ
  -- the thresholds
  obtain ⟨KJ, νJ, hKJ, hνJ, hJets⟩ := exists_isScalarBound_jets hP C hV χ ν₂ hγ hγ3
  obtain ⟨KP, νP, -, hνP, hstr⟩ := exists_abs_rescaledStrain_profileStream_sub_le (D := D) hP hχ
  obtain ⟨Kr, νr, hKr, hνr, hcmp⟩ := exists_remainder_comparison hP C (χ := χ) (ν₂ := ν₂)
    (le_refl (1 : ℝ))
  obtain ⟨Kb, νb, hKb, hνb, hcoef⟩ := exists_abs_coefficient_le_of_bootstrap hP C (χ := χ)
    (ν₂ := ν₂) (le_refl (1 : ℝ))
  set ν₁ := max (max (max νJ ν₀) (max νr νb))
    (max νP⁻¹ (4 * max B.spaceTime.support 0 + 1)) with hν₁def
  have hJν : νJ ≤ ν₁ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have h0ν : ν₀ ≤ ν₁ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hrν : νr ≤ ν₁ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hbν : νb ≤ ν₁ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hPν : νP⁻¹ ≤ ν₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hLν : 4 * max B.spaceTime.support 0 + 1 ≤ ν₁ :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hν₁1 : 1 ≤ ν₁ := hνJ.trans hJν
  -- the constants
  have hE0 := energyThreshold_pos
  set v : ℝ := ∑ i, B.velocity.functional i with hvdef
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ (C.coefficient_ge.1 i).1
  set Kc := Kb * (1 + v) with hKcdef
  have hKc : 0 ≤ Kc := mul_nonneg hKb (by linarith)
  have hSsum0 : 0 ≤ ∑ m ∈ Finset.univ.erase (.inl none), B.spaceTime.strainInitial m +
      ∑ m, (B.spaceTime.strainJump m + B.spaceTime.strainDefect m) := add_nonneg
    (Finset.sum_nonneg fun m _ ↦ (abs_nonneg _).trans (C.spaceTime.strain_le m).1)
    (Finset.sum_nonneg fun m _ ↦ add_nonneg ((abs_nonneg _).trans (C.spaceTime.strain_le m).2.1)
      (C.strain.strainDefect_nonneg m))
  have hμ2 : (0 : ℝ) < scalarScale 2 := by norm_num [scalarScale]
  set K₂ := (Kc * (∑ m ∈ Finset.univ.erase (.inl none), B.spaceTime.strainInitial m +
      ∑ m, (B.spaceTime.strainJump m + B.spaceTime.strainDefect m)) +
    Kr * |D.kernel none (.inl none) 0|) / scalarScale 2 with hK₂
  have hK₂0 : 0 ≤ K₂ := div_nonneg (by positivity) hμ2.le
  refine ⟨K₀ + KJ + K₂, ν₁, by positivity, hν₁1, fun ν hν δ hδ S hS ↦ ?_⟩
  -- the history
  have hν1 : 1 ≤ ν := hν₁1.trans hν
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν1
  have hνL : 4 * B.spaceTime.support < ν := by
    have : B.spaceTime.support ≤ max B.spaceTime.support 0 := le_max_left _ _
    linarith
  have hδle : ∀ {x : ℝ}, 0 < x → x ≤ ν₁ → δ ≤ x⁻¹ := fun hx hxν ↦ hδ.trans (inv_anti₀ hx hxν)
  have hδ0 := hS.delta_pos
  have hνγ : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
  have he0 : 0 ≤ δ + ν ^ (-γ) := by positivity
  have hδe : δ ≤ δ + ν ^ (-γ) := le_add_of_nonneg_right hνγ
  have hδP : δ ≤ νP := by
    have := hδle (inv_pos.2 hνP) hPν
    rwa [inv_inv] at this
  have hd : ∃ K, ∀ t ∈ Icc 0 S.horizon,
      |rescaledStrain (S.scale t) (S.profileStream t)| ≤ K := by
    refine ⟨|strainAtOrigin P.vorticity| + KP * (δ + ν ^ (-(1 / 3 : ℝ))), fun t ht ↦ ?_⟩
    have h1 := hstr hS.toIsSupportedHistory hν1 hδP t ht
    have h2 := abs_sub_abs_le_abs_sub (rescaledStrain (S.scale t) (S.profileStream t))
      (strainAtOrigin P.vorticity)
    linarith
  refine ⟨S.scalarTendency P D χ ν B.strainDamping,
    hS.hasScalarEvolution hP C hνL hν0 hd B.strainDamping, fun k t ht hp ↦ ?_⟩
  have hK₀e : 0 ≤ K₀ * (δ + ν ^ (-γ)) := mul_nonneg hK₀ he0
  have hKJe : 0 ≤ KJ * (δ + ν ^ (-γ)) := mul_nonneg hKJ he0
  have hK₂e : 0 ≤ K₂ * (δ + ν ^ (-γ)) := mul_nonneg hK₂0 he0
  have hsplitK : (K₀ + KJ + K₂) * (δ + ν ^ (-γ)) =
      K₀ * (δ + ν ^ (-γ)) + KJ * (δ + ν ^ (-γ)) + K₂ * (δ + ν ^ (-γ)) := by ring
  -- the endpoints
  by_cases htI : t ∉ Ioo 0 S.horizon
  · have hz : S.scalarTendency P D χ ν B.strainDamping k t +
        P.scalarDamping B.strainDamping k * S.scalarValue P χ ν k t = 0 := by
      rw [SplitHistory.scalarTendency, ite_eq_right htI]
      ring
    rw [hz, abs_zero, mul_zero]
    exact add_nonneg (C.scalarBudget_nonneg k) (by positivity)
  push Not at htI
  have hEt : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold :=
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t ⟨ht.1, le_rfl⟩).trans hp.1.le
  have hh := hS.toIsSupportedHistory
  rw [hsplitK]
  fin_cases k
  · have hb := hh.abs_scalarForcing_omegaCutoff_le hP C hνL hν0 htI hEt
      (H.omegaCutoff ν (h0ν.trans hν) δ (hδle (by linarith) h0ν) S hS t htI hp)
    simp only [Fin.zero_eta]
    linarith
  · have hb := hh.abs_scalarForcing_etaCutoff_le hP C hνL hν0 htI
      (H.etaCutoff ν (h0ν.trans hν) δ (hδle (by linarith) h0ν) S hS t htI hp)
    simp only [Fin.mk_one]
    linarith
  · -- `c_ω(ω)`: the coefficients of the split and the 3D strain of the strain mode
    have hEs : ∀ s ∈ Icc 0 t, S.energy P χ ν s ≤ ENNReal.ofReal energyThreshold := fun s hs ↦
      (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) s hs).trans hp.1.le
    have hdef := (hcmp ν (hrν.trans hν) δ (hδle (by linarith) hrν) S hh t ht hEt).1
    have hCoef : ∀ m, ∀ s ∈ Icc 0 t, |S.coefficient P D χ ν m s| ≤
        B.spaceTime.coefficient m * energyThreshold + Kc * δ := by
      intro m s hs
      have hsI : s ∈ Icc 0 S.horizon := ⟨hs.1, hs.2.trans ht.2⟩
      obtain ⟨hcs, hci⟩ := hcoef ν (hbν.trans hν) δ (hδle (by linarith) hbν) S hh s hsI
        (hEs s hs)
      have hKbc : Kb * δ ≤ Kc * δ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hKb (by linarith)) hδ0.le
      rcases m with (_ | i) | k
      · have h5 := C.coefficient_ge.2.1
        have : (vorticityStrainScale : ℝ) * energyThreshold ≤
            B.spaceTime.coefficient (.inl none) * energyThreshold :=
          mul_le_mul_of_nonneg_right h5 hE0.le
        linarith
      · have hvi : B.velocity.functional i ≤ v :=
          Finset.single_le_sum (f := fun i ↦ B.velocity.functional i)
            (fun i _ ↦ (C.coefficient_ge.1 i).1) (Finset.mem_univ i)
        have hci' := (C.coefficient_ge.1 i).2
        have hv0i := (C.coefficient_ge.1 i).1
        have h1 : B.velocity.functional i * energyThreshold ≤
            B.spaceTime.coefficient (.inl (some i)) * energyThreshold :=
          mul_le_mul_of_nonneg_right hci' hE0.le
        have h2 : B.velocity.functional i * (Kb * δ) ≤ Kc * δ := by
          have : B.velocity.functional i * (Kb * δ) ≤ (1 + v) * (Kb * δ) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hKb hδ0.le)
          linarith [show (1 + v) * (Kb * δ) = Kc * δ by rw [hKcdef]; ring]
        have := hci i
        nlinarith
      · have hlt := (hp.2 s hs k).le
        have hck := C.coefficient_ge.2.2 k
        have h1 : B.scalar.nonlinearMode k * energyThreshold ≤
            B.spaceTime.coefficient (.inr k) * energyThreshold :=
          mul_le_mul_of_nonneg_right hck hE0.le
        have : S.coefficient P D χ ν (.inr k) s = S.nonlinearCoefficient P χ ν k s := rfl
        rw [this]
        nlinarith [mul_nonneg hKc hδ0.le]
    have hb := hh.abs_scalarForcing_omega_le hP C hνL hν0 htI hEt (mul_nonneg hKc hδ0.le)
      (H.omega ν (h0ν.trans hν) δ (hδle (by linarith) h0ν) S hS t htI hp) hdef hCoef
    have hK₂δ : (Kc * δ * (∑ m ∈ Finset.univ.erase (.inl none), B.spaceTime.strainInitial m +
        ∑ m, (B.spaceTime.strainJump m + B.spaceTime.strainDefect m)) +
        Kr * δ * |D.kernel none (.inl none) 0|) / scalarScale 2 ≤ K₂ * (δ + ν ^ (-γ)) := by
      have e : (Kc * δ * (∑ m ∈ Finset.univ.erase (.inl none), B.spaceTime.strainInitial m +
          ∑ m, (B.spaceTime.strainJump m + B.spaceTime.strainDefect m)) +
          Kr * δ * |D.kernel none (.inl none) 0|) / scalarScale 2 = K₂ * δ := by
        rw [hK₂]; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left hδe hK₂0
    simp only [Fin.reduceFinMk]
    linarith
  · have hb := hh.abs_scalarForcing_eta_le hP C hνL hν0 htI
      (H.eta ν (h0ν.trans hν) δ (hδle (by linarith) h0ν) S hS t htI hp)
    simp only [Fin.reduceFinMk]
    linarith
  · obtain ⟨hJ4, -⟩ := hJets ν (hJν.trans hν) δ (hδle (by linarith) hJν) S hS t ht hp
    have hG : S.scalarTendency P D χ ν B.strainDamping 4 t = S.etaJetTendency t := by
      rw [SplitHistory.scalarTendency, ite_eq_left htI]
      rfl
    simp only [Fin.reduceFinMk]
    rw [hG]
    linarith
  · obtain ⟨-, hJ5⟩ := hJets ν (hJν.trans hν) δ (hδle (by linarith) hJν) S hS t ht hp
    have hG : S.scalarTendency P D χ ν B.strainDamping 5 t = S.omegaJetTendency t := by
      rw [SplitHistory.scalarTendency, ite_eq_left htI]
      rfl
    simp only [Fin.reduceFinMk]
    rw [hG]
    linarith

end Euler.BoundaryBlowup
