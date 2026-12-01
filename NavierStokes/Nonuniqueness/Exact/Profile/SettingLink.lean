/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Profile.Coercivity
public import NavierStokes.Nonuniqueness.Exact.Profile.ProfilePerturbation
public import NavierStokes.Nonuniqueness.Exact.Ball.Setting
public import NavierStokes.Nonuniqueness.Ball.SectorRestriction
public import Upstream.PDEAtlas.Spaces.Sobolev.Calculus.LipschitzCoefficient
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.BallPairings
public import PDE.Fluid.NavierStokes.CompensatedSimilarityForm

/-!
# The linear estimate (4.23) on every ball, from the setting of the ball `Ω`

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Sections 4.2 and 4.3
(pp. 30-34).

## Motivation

Lemma 3 is a statement about the forms of a setting on `Ω = B(0, 32)`: the energy, the mass and
`⟨u, Q v⟩_Ω` on the fields of a symmetry sector. The estimate (4.23) is about a field of
`H¹₀(B(0, ρ))³` for a large ball. `Profile.le_finiteRankForm` proves (4.23) from Lemma 3 once the
two are identified. When does a field of the large ball give a field of the setting with the right
forms, and what is left to assume?

## The idea

Restrict. A divergence-free field `u` of `H¹₀(B(0, ρ))³` in a symmetry sector, `ρ ≥ 32`, has a
restriction `g` to `Ω` in the sector space, with the same values and the same weak gradient on
`Ω`. So its mass and its Dirichlet energy over `Ω` are at most those of `u`. The matrix field
`Q` vanishes outside `Ω`, so every integral with `Q` over `B(0, ρ)` is an integral over `Ω`:
`∫ ⟨Q u, u⟩ = ⟨g, Q g⟩_Ω`, and the pairing of `u` with `qⱼ = λ̄ⱼ⁻¹ Q ψ̄ⱼ` is
`λ̄ⱼ⁻¹ ⟨g, Q ψ̄ⱼ⟩_Ω`. The residual pairing `ρⱼ` is what is left of `⟨fⱼ, u⟩` after `⟨g, Q ψ̄ⱼ⟩_Ω`.
With these, Lemma 3 and the compensation inequality (4.71) give (4.23).

What is left is exactly what a certificate provides: the constants of the setting
(`K₅`, `K₆`, `ε₃`, `ε₄`), the pointwise inequality (4.71), and the bound `Θ_r` of the residual
term, stated in the whole space.

## Main results

* `le_finiteRankForm_of_sector` (all spectral bases of a sector, all tables, all matrix fields that
  vanish outside `Ω`, all backgrounds, all balls `ρ ≥ 32`, all fields of the sector): (4.23)
  with the constants `M₁`, `M₂` of the setting, for coordinates `qⱼ` that represent
  `λ̄ⱼ⁻¹ Q ψ̄ⱼ` and any right sides `fⱼ`. The retained modes enter through functions that
  represent them, so the statement does not depend on how a mode is written.
* `BallProblems.le_profileForm_of_sector` (all data of Section 4.3 whose `qⱼ` are `λ̄ⱼ⁻¹ Q ψ̄ⱼ` for
  a table of the even sector): the hypothesis `h423` of `Profile.exists_profilePerturbation`, with
  the residual bound stated for the even divergence-free fields of `L²(ℝ³)`.
* `le_finiteRankForm_zeroExtend` (the same generality as `le_finiteRankForm_of_sector`, for classes
  of `L²(ℝ³)³` with representatives): the estimate with the finite-rank term paired through the
  zero extension, the hypothesis `h423` of `Eigenpair.Fields.exists_eigenpairPerturbation`.

## Relations

`Profile.le_finiteRankForm` (`Coercivity.lean`) is the estimate for an abstract setting. The
restriction is level 8's `Ball.exists_sectorSubmodule_restrict`, and
`Ball.norm_sq_le_of_ae_eq_restrict` compares the norms. The forms of the setting are those of
`Ball.EigenTable.setting`. The pairings become integrals by
`inner_solenoidalMassCoordinates_eq_setIntegral` and
`integral_inner_representative_zeroExtendBall`; the matrix inequality is
`SobolevSpace.ae_firstOrderRows_add_ge`. Level 8 proves the same passage for its own data in
`Ball.capture_of_sectorSubmodule_capture` and `profileForm_coercive`. The November instances
are `November.le_profileForm_even` (`Candidates/ProfilePerturbation.lean`), for the profile, and
`November.le_finiteRankForm_odd` (`Candidates/EigenpairPerturbation.lean`), for the eigenpair.

## What stays open

Nothing here. The constants of the setting, (4.71) and the residual bounds are hypotheses; for
the November data they are the statements of Section 4.5.1.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry
open PDE.Fluid.Stokes.Ball NavierStokes.Nonuniqueness.Ball
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact.Profile

set_option linter.missingDocs true

local notation "Vb" ρ => IncompressibleFlow.SolenoidalSpace
  (ZeroBoundaryVectorSpace.divergence (n := 3) (Ω := Metric.ball (0 : ℝ^3) ρ))

variable {m : ℕ}

/-- **The linear estimate (4.23) on a ball `B(0, ρ)`, `ρ ≥ 32`, from the setting of a sector of
`Ω = B(0, 32)`**, p. 34. Let `T` be a table of retained eigenpairs over a spectral basis of a
sector, `K` a symmetric matrix field on `Ω` with `0 ≤ ⟨K v, v⟩ ≤ Λ |v|²`, represented by a
bounded field `Kf` on `ℝ³` that vanishes outside `Ω`, and let `K₅`, `K₆` bound the suprema
(4.17), (4.19) of the setting. Let `b` be coefficients on the ball whose first-order rows are
the partial derivatives of `Ū`, with zero weak divergence, and assume the compensation
inequality (4.71), `-η₁ |w|² ≤ ⟨(∇Ū + Kf) w, w⟩`, away from the origin. Let the functions `ψⱼ`
represent the retained modes `ψ̄ⱼ` on `Ω`, let `qⱼ` be coordinates on the ball that represent
`λ̄ⱼ⁻¹ Kf ψⱼ`, and `fⱼ` any right sides. If the field `u` of the sector satisfies the residual
bound

`|∑ⱼ ⟪qⱼ, u⟫ (⟪fⱼ, u⟫ - ∫ ⟨Kf ψ̄ⱼ, u⟩)| ≤ Θ_r ‖u‖²`,

then `(¼ - η₁ - M₂) ‖u‖² + (1 - M₁) ‖∇u‖² ≤ ⟨L^U u, u⟩ + ∑ⱼ ⟪qⱼ, u⟫ ⟪fⱼ, u⟫`, with `M₁`, `M₂`
of (4.20) for the constants `η₂`, `ε₃`, `ε₄`, `λ_Q` of the setting and for `K₅`, `K₆`, `Θ_r`.

The side conditions are those of Lemma 3: the Gram defect of the retained modes is below one
(`hG`), `ε₄ < 1`, `K₅, K₆ ≥ 0` and the weight `η₂` of the setting is positive (`hη`).

The proof restricts `u` to `Ω` and applies `Profile.le_finiteRankForm`. -/
theorem le_finiteRankForm_of_sector {odd : Bool} {D : Ball.SpectralData odd}
    (T : Ball.EigenTable D m)
    (K : Lp (ℝ^3 →L[ℝ] ℝ^3) ∞ (volume.restrict (Metric.ball (0 : ℝ^3) 32)))
    (hsymm : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v w : ℝ^3,
      ⟪K x v, w⟫ = ⟪v, K x w⟫)
    (hnonneg : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v : ℝ^3, 0 ≤ ⟪K x v, v⟫)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hle : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v : ℝ^3,
      ⟪K x v, v⟫ ≤ Λ * ‖v‖ ^ 2)
    {η : ℝ} (hη : 0 < η) {Kf : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3} (hKf : MemLp Kf ∞ volume)
    (hK : (K : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) 32)] Kf)
    (hK0 : ∀ x : ℝ^3, 32 ≤ ‖x‖ → Kf x = 0)
    (hG : (T.setting K hsymm hnonneg hΛ hle hη).gramDefect < 1)
    (hε₄ : (T.setting K hsymm hnonneg hΛ hle hη).ε₄ < 1) {K₅ K₆ Θr η₁ : ℝ}
    (hK₅ : (T.setting K hsymm hnonneg hΛ hle hη).IsApproximationRate K₅)
    (hK₆ : (T.setting K hsymm hnonneg hΛ hle hη).IsK6 K₆) (hK₅0 : 0 ≤ K₅) (hK₆0 : 0 ≤ K₆)
    {ρ : ℝ} (hρ : 32 ≤ ρ) {Ubar : ℝ^3 → ℝ^3}
    (b : Fin 3 → W^{1,∞}(Metric.ball (0 : ℝ^3) ρ))
    (hdiv : ∑ i, (b i : WkpAmbientOn 3 1 ∞ (Metric.ball (0 : ℝ^3) ρ))
      (singleDerivIndex 3 i) = 0)
    (hb : ∀ i j, ((b i : WkpAmbientOn 3 1 ∞ (Metric.ball (0 : ℝ^3) ρ))
      (singleDerivIndex 3 j) : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)]
        PDE.partialDeriv j fun x ↦ Ubar x i)
    (h471 : ∀ x : ℝ^3, x ≠ 0 → DifferentiableAt ℝ Ubar x ∧
      ∀ w : ℝ^3, -η₁ * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ Ubar x w + Kf x w, w⟫)
    (ψ : Fin m → ℝ^3 → ℝ^3)
    (hψ : ∀ j, (sectorValue 32 odd (T.mode j) : ℝ^3 → ℝ^3)
      =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) 32)] ψ j)
    (q f : Fin m → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)))
    (hq : ∀ j i, (q j i : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)]
      fun x ↦ ((T.eigenvalue j)⁻¹ • Kf x (ψ j x)) i)
    (u : Vb ρ) (hsec : Symmetry.IsInSector odd (ballField ρ u))
    (hΘ : |∑ j, ⟪q j, solenoidalMassCoordinates u⟫ *
        (⟪f j, solenoidalMassCoordinates u⟫ - ∫ x in Metric.ball (0 : ℝ^3) ρ,
          ⟪Kf x (ψ j x),
            (ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) :
              ℝ^3 → ℝ^3) x⟫)| ≤
      Θr * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2) :
    (1 / 4 - η₁ - M2 (T.setting K hsymm hnonneg hΛ hle hη).η₂
          (M1 K₅ K₆ (T.setting K hsymm hnonneg hΛ hle hη).ε₄)
          (T.setting K hsymm hnonneg hΛ hle hη).ε₃
          (T.setting K hsymm hnonneg hΛ hle hη).lamQ Θr) *
        ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
      (1 - M1 K₅ K₆ (T.setting K hsymm hnonneg hΛ hle hη).ε₄) *
        ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
      similarityPrincipalForm Metric.isOpen_ball Metric.isBounded_ball b 0
          (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) +
        ∑ j, ⟪q j, solenoidalMassCoordinates u⟫ * ⟪f j, solenoidalMassCoordinates u⟫ := by
  set S := T.setting K hsymm hnonneg hΛ hle hη
  -- The restriction of `u` to `Ω`, in the sector space.
  obtain ⟨g, hgv, hgg⟩ := exists_sectorSubmodule_restrict hρ odd
    (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) (LinearMap.mem_ker.mp u.2) hsec
  have hKρ : MemLp Kf ∞ (domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)) :=
    hKf.mono_measure Measure.restrict_le_self
  -- An integral over the large ball of a function that vanishes where `Kf` does is over `Ω`.
  have hΩ (F : ℝ^3 → ℝ) (hF : ∀ x, Kf x = 0 → F x = 0) :
      ∫ x in Metric.ball (0 : ℝ^3) ρ, F x = ∫ x in Metric.ball (0 : ℝ^3) 32, F x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
      (Metric.ball_subset_ball hρ) fun x hx ↦ hF x (hK0 x (by
        have h := hx.2
        rwa [mem_ball_zero_iff, not_lt] at h))
  -- `∫ ⟨Kf u, u⟩` over the large ball is the form `⟨g, K g⟩_Ω` of the setting.
  have hQgg : (∑ k, ∑ j, ⟪SobolevSpace.operatorEntry Kf hKρ k j •
        baseCoordCLM ((u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) j),
        baseCoordCLM ((u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) k)⟫) = S.Q g g := by
    rw [sum_inner_smul_baseCoordCLM_eq_integral _ Kf (SobolevSpace.operatorEntry_ae Kf hKρ),
      hΩ _ fun x hx ↦ by rw [hx, zero_apply, inner_zero_left]]
    change _ = sectorOperatorForm 32 odd K g g
    rw [sectorOperatorForm_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hK, hgv] with x hKx hx
    rw [hKx, show (sectorValue 32 odd g : ℝ^3 → ℝ^3) x = _ from hx]
  -- `∫ ⟨Kf ψ̄ⱼ, u⟩` over the large ball is `⟨g, K ψ̄ⱼ⟩_Ω`.
  have hlin (j : Fin m) : ∫ x in Metric.ball (0 : ℝ^3) ρ,
      ⟪Kf x (ψ j x),
        (ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) :
          ℝ^3 → ℝ^3) x⟫ = S.Q g (S.mode j) := by
    rw [hΩ _ fun x hx ↦ by rw [hx, zero_apply, inner_zero_left],
      S.Q_symm]
    change _ = sectorOperatorForm 32 odd K (T.mode j) g
    rw [sectorOperatorForm_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hK, hgv, hψ j] with x hKx hx hψx
    rw [hKx, show (sectorValue 32 odd g : ℝ^3 → ℝ^3) x = _ from hx, hψx]
  -- The pairing with `qⱼ` is `λ̄ⱼ⁻¹ ⟨g, K ψ̄ⱼ⟩_Ω`.
  have hqj (j : Fin m) : ⟪q j, solenoidalMassCoordinates u⟫ =
      S.Q g (S.mode j) / S.eigenvalue j := by
    rw [inner_solenoidalMassCoordinates_eq_setIntegral (q j) (hq j) u]
    simp only [real_inner_smul_left]
    rw [integral_const_mul, hlin j, div_eq_inv_mul]
    rfl
  refine le_finiteRankForm S hG hε₄ hη.le hK₅ hK₆ hK₅0 hK₆0 Metric.isOpen_ball
      Metric.isBounded_ball b
    (SobolevSpace.operatorEntry Kf hKρ) hdiv
    (SobolevSpace.ae_firstOrderRows_add_ge b (fun k j ↦ hb k j) _ Kf
      (SobolevSpace.operatorEntry_ae Kf hKρ)
      ((volume.ae_ne (0 : ℝ^3)).mono fun x hx ↦ h471 x hx)) q f u g
    (fun j ↦ ⟪f j, solenoidalMassCoordinates u⟫ - S.Q g (S.mode j)) hQgg hqj
    (fun j ↦ (add_sub_cancel _ _).symm) ?_ ?_ ?_
  · -- The Dirichlet energy over `Ω` is at most that of `u`.
    change sectorEnergyForm 32 0 odd g g ≤ _
    rw [sectorEnergyForm_apply, zero_mul, add_zero, real_inner_self_eq_norm_sq]
    exact norm_sq_le_of_ae_eq_restrict hρ _ _ hgg
  · -- The mass over `Ω` is at most that of `u`.
    change sectorMassForm 32 odd g g ≤ _
    rw [sectorMassForm_apply, real_inner_self_eq_norm_sq]
    exact norm_sq_le_of_ae_eq_restrict hρ _ _ hgv
  · -- The residual term, in the forms of the setting.
    refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)) hΘ
    rw [hqj j, hlin j]
    ring

/-- **The hypothesis (4.23) of `Profile.exists_profilePerturbation` from the setting of the even
sector.** Let `P` be data of Section 4.3 with `ρ₀ ≥ 32` whose fields `qⱼ` are `λ̄ⱼ⁻¹ Kf ψⱼ` for a
table `T` of the even sector, functions `ψⱼ` that represent its retained modes and a matrix field as
in `le_finiteRankForm_of_sector`, and whose backgrounds have the partial derivatives of `Ū` as
first-order rows. Assume (4.71) away from the origin and the
residual bound in the whole space: for every even divergence-free `w ∈ L²(ℝ³)`,

`|∑ⱼ ⟨λ̄ⱼ⁻¹ Kf ψ̄ⱼ, w⟩ (⟨fⱼ, w⟩ - ⟨Kf ψ̄ⱼ, w⟩)| ≤ Θ_r ‖w‖²`.

Then on every ball `B(0, ρ)`, `ρ ≥ ρ₀`, the profile form satisfies (4.23) with `M₁`, `M₂` of
(4.20) for the constants of the setting and for any `K₅`, `K₆ ≥ 0` that bound the suprema
(4.17), (4.19) of the setting, under the side conditions of `le_finiteRankForm_of_sector` (`hG`,
`ε₄ < 1`, `hη`). The whole-space bound is used at the zero extension of the field. -/
theorem BallProblems.le_profileForm_of_sector {Ubar EU : ℝ^3 → ℝ^3} {ρ₀ : ℝ}
    (P : BallProblems (Fin m) Ubar EU ρ₀) (hρ₀ : 32 ≤ ρ₀) {D : Ball.SpectralData false}
    (T : Ball.EigenTable D m)
    (K : Lp (ℝ^3 →L[ℝ] ℝ^3) ∞ (volume.restrict (Metric.ball (0 : ℝ^3) 32)))
    (hsymm : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v w : ℝ^3,
      ⟪K x v, w⟫ = ⟪v, K x w⟫)
    (hnonneg : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v : ℝ^3, 0 ≤ ⟪K x v, v⟫)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hle : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v : ℝ^3,
      ⟪K x v, v⟫ ≤ Λ * ‖v‖ ^ 2)
    {η : ℝ} (hη : 0 < η) {Kf : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3} (hKf : MemLp Kf ∞ volume)
    (hK : (K : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) 32)] Kf)
    (hK0 : ∀ x : ℝ^3, 32 ≤ ‖x‖ → Kf x = 0)
    (hG : (T.setting K hsymm hnonneg hΛ hle hη).gramDefect < 1)
    (hε₄ : (T.setting K hsymm hnonneg hΛ hle hη).ε₄ < 1) {K₅ K₆ Θr η₁ : ℝ}
    (hK₅ : (T.setting K hsymm hnonneg hΛ hle hη).IsApproximationRate K₅)
    (hK₆ : (T.setting K hsymm hnonneg hΛ hle hη).IsK6 K₆) (hK₅0 : 0 ≤ K₅) (hK₆0 : 0 ≤ K₆)
    (hb : ∀ ρ, ρ₀ ≤ ρ → ∀ i j,
      ((P.background ρ i : WkpAmbientOn 3 1 ∞ (Metric.ball (0 : ℝ^3) ρ))
        (singleDerivIndex 3 j) : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)]
          PDE.partialDeriv j fun x ↦ Ubar x i)
    (h471 : ∀ x : ℝ^3, x ≠ 0 → DifferentiableAt ℝ Ubar x ∧
      ∀ w : ℝ^3, -η₁ * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ Ubar x w + Kf x w, w⟫)
    (ψ : Fin m → ℝ^3 → ℝ^3)
    (hψ : ∀ j, (sectorValue 32 false (T.mode j) : ℝ^3 → ℝ^3)
      =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) 32)] ψ j)
    (hq : ∀ j i, (P.q j i : ℝ^3 → ℝ) =ᵐ[volume]
      fun x ↦ ((T.eigenvalue j)⁻¹ • Kf x (ψ j x)) i)
    (hΘ : ∀ w : ℝ^3 → ℝ^3, MemLp w 2 volume →
      IncompressibleFlow.DistributionallyDivergenceFree w → IsEvenAxisymmetric w →
      |∑ j, (∫ x, ⟪(T.eigenvalue j)⁻¹ • Kf x (ψ j x), w x⟫) *
          ((∫ x, ⟪P.f j x, w x⟫) - ∫ x, ⟪Kf x (ψ j x), w x⟫)| ≤
        Θr * ∫ x, ‖w x‖ ^ 2)
    {ρ : ℝ} (hρ : ρ₀ ≤ ρ) (u : Vb ρ) (hu : u ∈ evenSector ρ) :
    (1 / 4 - η₁ - M2 (T.setting K hsymm hnonneg hΛ hle hη).η₂
          (M1 K₅ K₆ (T.setting K hsymm hnonneg hΛ hle hη).ε₄)
          (T.setting K hsymm hnonneg hΛ hle hη).ε₃
          (T.setting K hsymm hnonneg hΛ hle hη).lamQ Θr) *
        ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
      (1 - M1 K₅ K₆ (T.setting K hsymm hnonneg hΛ hle hη).ε₄) *
        ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
      P.profileForm ρ u u := by
  rw [P.profileForm_eq ρ hρ u u]
  have hqB (j : Fin m) (i : Fin 3) := (P.qB_ae ρ hρ j i).trans (ae_restrict_of_ae (hq j i))
  refine Profile.le_finiteRankForm_of_sector T K hsymm hnonneg hΛ hle hη hKf hK hK0 hG hε₄ hK₅ hK₆
    hK₅0 hK₆0 (hρ₀.trans hρ) (P.background ρ) (P.background_div ρ hρ) (hb ρ hρ) h471 ψ hψ (P.qB ρ)
    (P.fB ρ) hqB u (isInSector_false_iff.mpr (mem_evenSector_iff.mp hu)) ?_
  -- The residual bound at the zero extension of `u`.
  have h := hΘ _ (Stationary.memLp_representative _)
    (Stationary.distributionallyDivergenceFree_representative
      (divergenceCLM_zeroExtendBall (LinearMap.mem_ker.mp u.2)))
    (mem_evenSectorH1_iff.mp (zeroExtendBall_mem_evenSectorH1 hu))
  rw [integral_norm_sq_representative_zeroExtendBall] at h
  simp only [integral_inner_representative_zeroExtendBall] at h
  simp only [inner_solenoidalMassCoordinates_eq_setIntegral (P.qB ρ _) (hqB _) u,
    inner_solenoidalMassCoordinates_eq_setIntegral (P.fB ρ _) (P.fB_ae ρ hρ _) u]
  exact h

/-- **The linear estimate (4.23) with the finite-rank term paired through the zero extension**,
the form of Section 4.4. In the setting of `le_finiteRankForm_of_sector`, let `qⱼ`, `fⱼ` be classes
of `L²(ℝ³)³` represented by square integrable functions `qfⱼ = λ̄ⱼ⁻¹ Kf ψⱼ` and `ffⱼ`. If the zero
extension `ũ` of the field `u` satisfies the residual bound

`|∑ⱼ ⟨qfⱼ, ũ⟩ (⟨ffⱼ, ũ⟩ - ⟨Kf ψⱼ, ũ⟩)| ≤ Θ_r ‖ũ‖²`,

then `(¼ - η₁ - M₂) ‖u‖² + (1 - M₁) ‖∇u‖² ≤ ⟨L^U u, u⟩ + ∑ⱼ ⟪qⱼ, ũ⟫ ⟪fⱼ, ũ⟫`, under the side
conditions of `le_finiteRankForm_of_sector`. The classes are restricted to the ball, where their
pairings with `u` are the integrals over the ball, and `le_finiteRankForm_of_sector` applies. -/
theorem le_finiteRankForm_zeroExtend {odd : Bool} {D : Ball.SpectralData odd}
    (T : Ball.EigenTable D m)
    (K : Lp (ℝ^3 →L[ℝ] ℝ^3) ∞ (volume.restrict (Metric.ball (0 : ℝ^3) 32)))
    (hsymm : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v w : ℝ^3,
      ⟪K x v, w⟫ = ⟪v, K x w⟫)
    (hnonneg : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v : ℝ^3, 0 ≤ ⟪K x v, v⟫)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hle : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) 32)), ∀ v : ℝ^3,
      ⟪K x v, v⟫ ≤ Λ * ‖v‖ ^ 2)
    {η : ℝ} (hη : 0 < η) {Kf : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3} (hKf : MemLp Kf ∞ volume)
    (hK : (K : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) 32)] Kf)
    (hK0 : ∀ x : ℝ^3, 32 ≤ ‖x‖ → Kf x = 0)
    (hG : (T.setting K hsymm hnonneg hΛ hle hη).gramDefect < 1)
    (hε₄ : (T.setting K hsymm hnonneg hΛ hle hη).ε₄ < 1) {K₅ K₆ Θr η₁ : ℝ}
    (hK₅ : (T.setting K hsymm hnonneg hΛ hle hη).IsApproximationRate K₅)
    (hK₆ : (T.setting K hsymm hnonneg hΛ hle hη).IsK6 K₆) (hK₅0 : 0 ≤ K₅) (hK₆0 : 0 ≤ K₆)
    {ρ : ℝ} (hρ : 32 ≤ ρ) {Ubar : ℝ^3 → ℝ^3}
    (b : Fin 3 → W^{1,∞}(Metric.ball (0 : ℝ^3) ρ))
    (hdiv : ∑ i, (b i : WkpAmbientOn 3 1 ∞ (Metric.ball (0 : ℝ^3) ρ))
      (singleDerivIndex 3 i) = 0)
    (hb : ∀ i j, ((b i : WkpAmbientOn 3 1 ∞ (Metric.ball (0 : ℝ^3) ρ))
      (singleDerivIndex 3 j) : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)]
        PDE.partialDeriv j fun x ↦ Ubar x i)
    (h471 : ∀ x : ℝ^3, x ≠ 0 → DifferentiableAt ℝ Ubar x ∧
      ∀ w : ℝ^3, -η₁ * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ Ubar x w + Kf x w, w⟫)
    (ψ : Fin m → ℝ^3 → ℝ^3)
    (hψ : ∀ j, (sectorValue 32 odd (T.mode j) : ℝ^3 → ℝ^3)
      =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) 32)] ψ j)
    (q f : Fin m → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)) {qf ff : Fin m → ℝ^3 → ℝ^3}
    (hqf : ∀ j, MemLp (qf j) 2 volume) (hff : ∀ j, MemLp (ff j) 2 volume)
    (hq : ∀ j i, (q j i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ qf j x i)
    (hf : ∀ j i, (f j i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ ff j x i)
    (hqψ : ∀ j, ∀ᵐ x ∂(volume : Measure (ℝ^3)), qf j x = (T.eigenvalue j)⁻¹ • Kf x (ψ j x))
    (u : Vb ρ) (hsec : Symmetry.IsInSector odd (ballField ρ u))
    (hΘ : |∑ j, (∫ x, ⟪qf j x, Stationary.representative
          (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))) x⟫) *
        ((∫ x, ⟪ff j x, Stationary.representative
            (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))) x⟫) -
          ∫ x, ⟪Kf x (ψ j x), Stationary.representative
            (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))) x⟫)| ≤
      Θr * ∫ x, ‖Stationary.representative
        (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))) x‖ ^ 2) :
    (1 / 4 - η₁ - M2 (T.setting K hsymm hnonneg hΛ hle hη).η₂
          (M1 K₅ K₆ (T.setting K hsymm hnonneg hΛ hle hη).ε₄)
          (T.setting K hsymm hnonneg hΛ hle hη).ε₃
          (T.setting K hsymm hnonneg hΛ hle hη).lamQ Θr) *
        ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
      (1 - M1 K₅ K₆ (T.setting K hsymm hnonneg hΛ hle hη).ε₄) *
        ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
      similarityPrincipalForm Metric.isOpen_ball Metric.isBounded_ball b 0
          (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) +
        ∑ j, ⟪q j, Stationary.massCLM
            (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))⟫ *
          ⟪f j, Stationary.massCLM
            (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))⟫ := by
  -- The classes restricted to the ball.
  let R : PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ) →L[ℝ]
      PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)) :=
    ContinuousLinearMap.piLpMap 2 fun _ : Fin 3 ↦
      restrictDerivLp (n := 3) (p := 2) (subset_univ (Metric.ball (0 : ℝ^3) ρ))
  have hR (g : PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)) {gf : ℝ^3 → ℝ^3}
      (hg : ∀ i, (g i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ gf x i) (i : Fin 3) :
      (R g i : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)] fun x ↦ gf x i :=
    (restrictDerivLp_apply_ae (subset_univ (Metric.ball (0 : ℝ^3) ρ)) (g i)).trans
      (ae_restrict_of_ae (hg i))
  -- The four pairings are integrals over the ball.
  have hA (j : Fin m) :=
    inner_solenoidalMassCoordinates_eq_setIntegral (R (q j)) (hR (q j) (hq j)) u
  have hB (j : Fin m) :=
    inner_solenoidalMassCoordinates_eq_setIntegral (R (f j)) (hR (f j) (hf j)) u
  have hC (j : Fin m) := inner_massCLM_zeroExtendBall_eq_setIntegral (q j) (hqf j) (hq j)
    (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))
  have hD (j : Fin m) := inner_massCLM_zeroExtendBall_eq_setIntegral (f j) (hff j) (hf j)
    (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))
  rw [integral_norm_sq_representative_zeroExtendBall] at hΘ
  simp only [integral_inner_representative_zeroExtendBall] at hΘ
  have h := le_finiteRankForm_of_sector T K hsymm hnonneg hΛ hle hη hKf hK hK0 hG hε₄ hK₅
      hK₆ hK₅0 hK₆0 hρ
    b hdiv hb h471 ψ hψ (fun j ↦ R (q j)) (fun j ↦ R (f j))
    (fun j i ↦ (hR (q j) (hq j) i).trans
      ((ae_restrict_of_ae (hqψ j)).mono fun x hx ↦ congrArg (fun v : ℝ^3 ↦ v i) hx)) u hsec
    (by simp only [hA, hB]; exact hΘ)
  simp only [hA, hB] at h
  simp only [hC, hD]
  exact h

end NavierStokes.Nonuniqueness.Exact.Profile
