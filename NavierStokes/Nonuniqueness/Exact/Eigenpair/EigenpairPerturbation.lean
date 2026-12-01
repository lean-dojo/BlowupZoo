/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Statement.Perturbations
public import NavierStokes.Nonuniqueness.Exact.Eigenpair.Estimates
public import PDE.Fluid.NavierStokes.Nonuniqueness.BallScalarFeedback
public import PDE.Fluid.NavierStokes.Nonuniqueness.BallExtension
public import PDE.Fluid.NavierStokes.Nonuniqueness.Symmetry.Closed

/-!
# Proposition 2 of Hou, Wang and Yang: the exact unstable eigenpair

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Proposition 2 (p. 6) and its
proof in Section 4.4 (pp. 38-42). The proposition reads:

> **Proposition 2 (Exact unstable eigenpair)** If Assumptions 1, 6, and 7 hold, then there
> exists `(λ, v)` satisfying the following equation in the distributional sense:
> `-½ v - ½ ξ·∇v - Δv + Π(Ũ·∇v + U·∇v̄ + v·∇Ũ + v̄·∇U) = λ̄ v + λ v̄ + λ v - Π E_v`,
> `div v = 0` (1.18). […] Additionally, `v ∈ H¹` satisfies the orthogonality condition
> `⟨v, v̄⟩ = 0`, and the following estimate holds for `(v, λ)`: `‖v‖_{L²} + |λ| ≲ ε_v + ε_U`.

## Motivation

Near the approximate eigenpair `(λ̄, v̄)` of the linearization at the exact profile, is there an
exact eigenpair `(λ̄ + λ, v̄ + v)` with `v` orthogonal to `v̄`, and how large are `v` and `λ`?

## The idea

Write `v = v₁ + G^v v₁` (4.46) and `λ = λ_lin(v) + λ_con` (4.6). On the space (4.10) of fields
orthogonal to `v̄`, truncated to a ball, the map (4.48) freezes the scalar
`λ_lin((I + G^v) v₁)` at the input and solves a linear problem for the output. The form is
coercive by (4.55) as long as the scalar is at most `(M₅ + ε₅ / √η_v) R_v` (4.61), which holds
on the input ball (4.60). Testing with the output gives (4.62), and Assumption 7 puts the
output strictly inside the ball. The map is continuous in `L⁴`, so Schauder's theorem gives a
fixed point on every ball, and the fixed points have a weak limit `v₁` in `H¹(ℝ³)`. The limit
is orthogonal to `v̄`, divergence-free and in the odd class, it keeps the bound of the ball,
and it satisfies every tested equation of the balls, because `λ_lin` is a bounded linear
functional and so is weakly continuous.

## Main results

* `truncatedSpace`: the space (4.10) of the ball `B(0, ρ)`: divergence-free zero-boundary
  fields of the odd class, orthogonal to `v̄`. `isClosed_truncatedSpace`: it is closed.
* `exists_correction` (all forms on the balls with the stated bounds): the correction `v₁`,
  with its constraints, the bound of Assumption 7 and the tested equations.
* `eigenpairPerturbation_of_correction` (all data): from a correction with (1.18) to the pair of
  Proposition 2 and its bound.
* `exists_eigenpairPerturbation` (all data with the stated bounds, and the identification of the
  tested equations with (1.18) as a hypothesis): Proposition 2, with the bound
  `‖v‖₂ + |λ| ≤ (1 + Θ_φ^v) N₀ / √η_v + λ_con-bound + (M₅ + ε₅ / √η_v) N₀`,
  `N₀ = ε̂_v / (2 ((ã - η_v b) (b - c / (2 √η_v)))^{1/2})`.

## Readings

* The forms `B ρ` (the four contributions of (4.55) without the feedback), `C ρ`
  (`(f, g) ↦ ⟨(I + G^v) f, g⟩`) and the load `-Ê_v` are data on each ball, with their bounds as
  hypotheses: (4.55) with the coefficients of (4.56), `Θ_s`, (4.53), (4.58).
* `λ_lin((I + G^v) ·)` is a bounded linear functional `ℓ` of whole-space `H¹` velocities, as
  (4.49) shows: "`λ_lin (I + G^v)` extends to a continuous linear functional on `L²`".
* Each test is represented on large balls by a field of the truncated space (`htest`). For a
  smooth compactly supported divergence-free odd `φ` orthogonal to `v̄` this is `φ` itself.
* `exists_eigenpairPerturbation` takes as a hypothesis (`h118`) that a correction satisfying the
  tested equations satisfies (1.18) against every divergence-free test field. This is the step "By
  symmetry […] the remaining component along `v̄` vanishes by (4.6)" (p. 42) together with the
  identification of the tested functionals. `Fields.eigenpairPerturbationEquation` and `direction`
  of `Eigenpair/Conclusion.lean` prove it for the forms of the fields.

## Relations

`exists_correction` is `NavierStokes.Nonuniqueness.exists_tendsto_weak_of_ball_scalar_feedback`
with the constants of Assumption 7 (`EigenpairBoundedMapping`, `aTilde` of `Constants/Defs.lean`)
and `abs_le_mul_radius`. `exists_eigenpairPerturbation` produces the structure
`EigenpairPerturbation` of
`Statement/Perturbations.lean`. The level's own proof finds the eigenpair by a determinant
argument (`NavierStokes/Nonuniqueness/Eigenvalue/`), not by this fixed point.

## What stays open

Nothing at this level of generality. `Eigenpair/Fields.lean` constructs the forms on the balls
from the fields of Section 4.4 and proves the testing identities, `Eigenpair/Coercivity.lean`
and `Eigenpair/Bounds.lean` prove the estimates, and `Eigenpair/Conclusion.lean` proves the
step `h118`, including the direction of `v̄`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert Topology

namespace NavierStokes.Nonuniqueness.Exact.Eigenpair

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))
local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 univ)
local notation "Vb" ρ => IncompressibleFlow.SolenoidalSpace
  (ZeroBoundaryVectorSpace.divergence (n := 3) (Ω := Metric.ball (0 : ℝ^3) ρ))

/-- The functional `u ↦ ⟨u, v̄⟩_{L²}` on the divergence-free zero-boundary fields of a ball. -/
def pairingWith (vbar : H) (ρ : ℝ) : StrongDual ℝ (Vb ρ) :=
  (innerSL ℝ (Stationary.massCLM vbar)).comp (Stationary.massCLM.comp
    ((zeroExtendBall ρ).comp (ZeroBoundaryVectorSpace.divergence (n := 3)
      (Ω := Metric.ball (0 : ℝ^3) ρ)).ker.subtypeL))

/-- **The space (4.10) on a ball**, `H¹_R` of Section 4.4: the divergence-free zero-boundary
fields of `B(0, ρ)` in the odd class with `⟨u, v̄⟩ = 0`. -/
def truncatedSpace (vbar : H) (ρ : ℝ) : Submodule ℝ (Vb ρ) :=
  oddSector ρ ⊓ LinearMap.ker (pairingWith vbar ρ).toLinearMap

/-- A field is in the truncated space when it is in the odd class and orthogonal to `v̄`. -/
theorem mem_truncatedSpace {vbar : H} {ρ : ℝ} {u : Vb ρ} :
    u ∈ truncatedSpace vbar ρ ↔ u ∈ oddSector ρ ∧ ⟪Stationary.massCLM vbar,
      Stationary.massCLM (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))⟫ = 0 :=
  Iff.rfl

/-- The truncated space is closed. -/
theorem isClosed_truncatedSpace (vbar : H) (ρ : ℝ) :
    IsClosed (truncatedSpace vbar ρ : Set (Vb ρ)) :=
  (oddSector_isClosed ρ).inter (pairingWith vbar ρ).isClosed_ker

/-- **The correction `v₁` of Proposition 2** (Section 4.4). For every `ρ ≥ ρ₀` let `B ρ` and
`C ρ` be forms and `ell ρ` a load on the ball with, on the truncated space: (4.55) without the
feedback, `a ‖u‖² + b ‖∇u‖² - c ‖u‖ ‖∇u‖ ≤ B u u`; `|C u u| ≤ Θ_s ‖u‖²`; and (4.58),
`|ell g| ≤ ε̂ ‖g‖`. Let `ℓ` be a bounded linear functional with (4.53),
`|ℓ w| ≤ (M₅ + ε₅ / √η) ‖w‖_{H¹,η}` for the divergence-free `w` of the odd class orthogonal to
`v̄`, that is continuous in `L²` ("`λ_lin (I + G^v)` extends to a continuous linear functional
on `L²`", p. 39). Under
Assumption 7 every ball has a fixed point of the map (4.48), and their weak limit `v₁` is in
the odd class, divergence-free and orthogonal to `v̄`, satisfies

`‖v₁‖²_{H¹,η} ≤ ε̂² / (4 (ã - η b) (b - c / (2 √η))) < R²`,

and every tested equation `lin t v₁ - ℓ(v₁) coef t v₁ = forcing t` that the balls represent. -/
theorem exists_correction {T : Type*} (vbar : H) (ρ₀ : ℝ)
    (J : ∀ ρ : ℝ, H¹₀(Metric.ball (0 : ℝ^3) ρ) →L[ℝ] DerivLp 3 4 (Metric.ball (0 : ℝ^3) ρ))
    (hinj : ∀ ρ, ρ₀ ≤ ρ → Function.Injective (J ρ))
    (hcompact : ∀ ρ, ρ₀ ≤ ρ → IsCompactOperator (J ρ))
    (B C : ∀ ρ : ℝ, (Vb ρ) →L[ℝ] StrongDual ℝ (Vb ρ)) (ell : ∀ ρ : ℝ, StrongDual ℝ (Vb ρ))
    (ℓ : StrongDual ℝ H)
    (hJ : ∀ ρ u, (J ρ u : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)]
      (baseCoordCLM u : ℝ^3 → ℝ))
    {a b c η R Θs M₅ ε₅ εhat Cℓ : ℝ} (h7 : EigenpairBoundedMapping η R a b c Θs M₅ ε₅ εhat)
    (hc : 0 ≤ c) (hM₅ : 0 ≤ M₅) (hε₅ : 0 ≤ ε₅) (hCℓ : 0 ≤ Cℓ)
    (h455 : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ truncatedSpace vbar ρ,
      a * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
        b * ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 -
        c * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ *
          ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ≤
            B ρ u u)
    (hΘs : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ truncatedSpace vbar ρ, |C ρ u u| ≤
      Θs * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2)
    (h453 : ∀ w ∈ oddSectorH1, Stationary.divergenceCLM w = 0 →
      ⟪Stationary.massCLM w, Stationary.massCLM vbar⟫ = 0 → |ℓ w| ≤ (M₅ + ε₅ / √η) *
        √(η * ‖Stationary.massCLM w‖ ^ 2 + ‖Stationary.gradientCLM w‖ ^ 2))
    (hℓmass : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ truncatedSpace vbar ρ,
      |ℓ (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))| ≤
        Cℓ * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖)
    (h458 : ∀ ρ, ρ₀ ≤ ρ → ∀ v ∈ truncatedSpace vbar ρ, |ell ρ v| ≤
      εhat * ‖ZeroBoundaryVectorSpace.toLp (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖)
    (lin coef : T → StrongDual ℝ H) (forcing : T → ℝ)
    (htest : ∀ t, ∃ ρ₁, ∀ ρ, ρ₁ ≤ ρ → ρ₀ ≤ ρ → ∃ g ∈ truncatedSpace vbar ρ,
      ell ρ g = forcing t ∧ ∀ u ∈ truncatedSpace vbar ρ,
        B ρ u g = lin t (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))) ∧
        C ρ u g = coef t (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))) :
    ∃ v₁ : H, v₁ ∈ oddSectorH1 ∧ Stationary.divergenceCLM v₁ = 0 ∧
      ⟪Stationary.massCLM v₁, Stationary.massCLM vbar⟫ = 0 ∧
      η * ‖Stationary.massCLM v₁‖ ^ 2 + ‖Stationary.gradientCLM v₁‖ ^ 2 ≤ R ^ 2 ∧
      η * ‖Stationary.massCLM v₁‖ ^ 2 + ‖Stationary.gradientCLM v₁‖ ^ 2 ≤
        εhat ^ 2 / (4 * (aTilde a Θs M₅ ε₅ η R - η * b) * (b - c / (2 * √η))) ∧
      ∀ t, lin t v₁ - ℓ v₁ * coef t v₁ = forcing t := by
  have haT : aTilde a Θs M₅ ε₅ η R = a - Θs * ((M₅ + ε₅ / √η) * R) := by
    unfold aTilde
    ring
  -- A functional that is continuous in `L²` is continuous for the `L⁴` norm of each ball.
  choose cJ hcJ0 hcJ using fun ρ ↦
    exists_norm_toLp_le_mul_norm_solenoidalL4Embedding ρ (J ρ) (hJ ρ)
  obtain ⟨w, U, F, hU, hweak, hwb, hweq⟩ :=
    exists_tendsto_weak_of_ball_scalar_feedback ρ₀ (truncatedSpace vbar)
      (fun ρ _ ↦ isClosed_truncatedSpace vbar ρ) J hinj hcompact B C ell ℓ
      (γ := fun ρ ↦ Cℓ * cJ ρ) h7.η_pos h7.R_pos hc
      (fun ρ _ ↦ mul_nonneg hCℓ (hcJ0 ρ)) h455 hΘs
      (fun ρ _ u hu hball ↦ by
        have hW := h453 (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))
          (zeroExtendBall_mem_oddSectorH1 (mem_truncatedSpace.mp hu).1)
          (divergenceCLM_zeroExtendBall u.2)
          (by rw [real_inner_comm]; exact (mem_truncatedSpace.mp hu).2)
        rw [norm_massCLM_zeroExtendBall, norm_gradientCLM_zeroExtendBall] at hW
        exact abs_le_mul_radius h7.η_pos h7.R_pos.le hM₅ hε₅ hW hball)
      (fun ρ hρ u hu ↦ (hℓmass ρ hρ u hu).trans
        ((mul_le_mul_of_nonneg_left (hcJ ρ u) hCℓ).trans (le_of_eq (mul_assoc _ _ _).symm)))
      h458 h7.lt_b (haT ▸ h7.capacity) lin coef forcing htest
  rw [← haT] at hwb
  -- The linear constraints of the ball solutions pass to the weak limit.
  have hodd : w ∈ oddSectorH1 :=
    Symmetry.mem_oddSectorH1_iff_sectorConstraint.mpr
      (PDE.Analysis.constraints_eq_zero_of_tendsto_weak (Symmetry.sectorConstraint true) hweak
        (Eventually.of_forall fun n ↦ by
          obtain ⟨ρ, -, u, hu, hUn⟩ := hU n
          rw [hUn]
          exact Symmetry.mem_oddSectorH1_iff_sectorConstraint.mp
            (zeroExtendBall_mem_oddSectorH1 (mem_truncatedSpace.mp hu).1)))
  have hdiv : Stationary.divergenceCLM w = 0 :=
    PDE.Analysis.constraints_eq_zero_of_tendsto_weak (fun _ : Unit ↦ Stationary.divergenceCLM)
      hweak (Eventually.of_forall fun n _ ↦ by
        obtain ⟨ρ, -, u, -, hUn⟩ := hU n
        rw [hUn]
        exact divergenceCLM_zeroExtendBall u.2) ()
  have horth : ⟪Stationary.massCLM vbar, Stationary.massCLM w⟫ = 0 :=
    PDE.Analysis.constraints_eq_zero_of_tendsto_weak
      (fun _ : Unit ↦ (innerSL ℝ (Stationary.massCLM vbar)).comp Stationary.massCLM)
      hweak (Eventually.of_forall fun n _ ↦ by
        obtain ⟨ρ, -, u, hu, hUn⟩ := hU n
        rw [hUn]
        exact (mem_truncatedSpace.mp hu).2) ()
  refine ⟨w, hodd, hdiv, by rw [real_inner_comm]; exact horth, hwb.trans (min_le_left _ _),
    hwb.trans (min_le_right _ _), hweq⟩

/-- **From the correction to Proposition 2.** Let `v₁` be divergence-free and orthogonal to
`v̄`, with `‖v₁‖²_{H¹,η} ≤ ε̂² / (4 (ã - η b) (b - c / (2 √η)))` and
`|ℓ(v₁)| ≤ (M₅ + ε₅ / √η) ‖v₁‖_{H¹,η}`, and let `(λ, v) = (ℓ(v₁) + λ_con, v₁ + G^v v₁)` satisfy
(1.18). Then `(λ, v)` is the pair of Proposition 2, with

`‖v‖₂ + |λ| ≤ (1 + Θ_φ) N₀ / √η + lcon + (M₅ + ε₅ / √η) N₀`,
`N₀ = ε̂ / (2 ((ã - η b) (b - c / (2 √η)))^{1/2})`. -/
theorem eigenpairPerturbation_of_correction {F : Type*} [Fintype F] {Ubar : ℝ^3 → ℝ^3} {U : H}
    {lambdabar : ℝ} {vbar : H} {Ev : ℝ^3 → ℝ^3} (ℓ : StrongDual ℝ H) (q : F → M) (Φ : F → H)
    (lamCon : ℝ) {a b c η R Θs M₅ ε₅ εhat Θφ lcon epsU epsv : ℝ}
    (h7 : EigenpairBoundedMapping η R a b c Θs M₅ ε₅ εhat) (hM₅ : 0 ≤ M₅) (hε₅ : 0 ≤ ε₅)
    (hεhat : 0 ≤ εhat) (hΘφ : 0 ≤ Θφ) (heps : 0 < epsv + epsU)
    (hΦdiv : ∀ j, Stationary.divergenceCLM (Φ j) = 0)
    (hΦorth : ∀ j, ⟪Stationary.massCLM (Φ j), Stationary.massCLM vbar⟫ = 0)
    (h481 : ∀ w : H, ‖Stationary.massCLM (finiteRankCorrection q Φ w)‖ ≤
      Θφ * ‖Stationary.massCLM w‖)
    (hlcon : |lamCon| ≤ lcon) {v₁ : H} (hdiv : Stationary.divergenceCLM v₁ = 0)
    (horth : ⟪Stationary.massCLM v₁, Stationary.massCLM vbar⟫ = 0)
    (hN : η * ‖Stationary.massCLM v₁‖ ^ 2 + ‖Stationary.gradientCLM v₁‖ ^ 2 ≤
      εhat ^ 2 / (4 * (aTilde a Θs M₅ ε₅ η R - η * b) * (b - c / (2 * √η))))
    (hℓ : |ℓ v₁| ≤ (M₅ + ε₅ / √η) *
      √(η * ‖Stationary.massCLM v₁‖ ^ 2 + ‖Stationary.gradientCLM v₁‖ ^ 2))
    (h118 : EigenpairPerturbationEquation Ubar U lambdabar (ℓ v₁ + lamCon) vbar
      (v₁ + finiteRankCorrection q Φ v₁) Ev) :
    EigenpairPerturbation Ubar U lambdabar vbar Ev epsU epsv
      (((1 + Θφ) / √η * (εhat / (2 * √((aTilde a Θs M₅ ε₅ η R - η * b) *
          (b - c / (2 * √η))))) + lcon +
        (M₅ + ε₅ / √η) * (εhat / (2 * √((aTilde a Θs M₅ ε₅ η R - η * b) *
          (b - c / (2 * √η)))))) / (epsv + epsU)) (ℓ v₁ + lamCon)
      (v₁ + finiteRankCorrection q Φ v₁) := by
  have hη := h7.η_pos
  have hsη : 0 < √η := Real.sqrt_pos.mpr hη
  set D := (aTilde a Θs M₅ ε₅ η R - η * b) * (b - c / (2 * √η)) with hD
  have hDpos : 0 < D := mul_pos (sub_pos.mpr h7.lt_aTilde) (sub_pos.mpr h7.lt_b)
  set N₀ := εhat / (2 * √D) with hN₀
  -- The weighted norm of `v₁` is at most `N₀`.
  have hnorm : √(η * ‖Stationary.massCLM v₁‖ ^ 2 + ‖Stationary.gradientCLM v₁‖ ^ 2) ≤ N₀ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hN.trans (le_of_eq ?_)⟩
    rw [hN₀, div_pow, mul_pow, Real.sq_sqrt hDpos.le, hD]
    ring
  have hmass : ‖Stationary.massCLM v₁‖ ≤ N₀ / √η := by
    rw [le_div_iff₀ hsη]
    refine le_trans (Real.le_sqrt_of_sq_le ?_) hnorm
    rw [mul_pow, Real.sq_sqrt hη.le]
    nlinarith [sq_nonneg ‖Stationary.gradientCLM v₁‖]
  refine ⟨?_, h118, ?_, ?_⟩
  · rw [map_add, hdiv, zero_add]
    exact divergenceCLM_finiteRankCorrection hΦdiv v₁
  · rw [map_add, inner_add_left, horth, zero_add, finiteRankCorrection_apply, map_sum, sum_inner]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, inner_smul_left, hΦorth j, mul_zero]
  · rw [div_mul_cancel₀ _ heps.ne']
    have h1 : ‖Stationary.massCLM (v₁ + finiteRankCorrection q Φ v₁)‖ ≤
        (1 + Θφ) / √η * N₀ := by
      calc
        _ ≤ ‖Stationary.massCLM v₁‖ + ‖Stationary.massCLM (finiteRankCorrection q Φ v₁)‖ := by
          rw [map_add]
          exact norm_add_le _ _
        _ ≤ (1 + Θφ) * ‖Stationary.massCLM v₁‖ := by linarith [h481 v₁]
        _ ≤ (1 + Θφ) * (N₀ / √η) := mul_le_mul_of_nonneg_left hmass (by linarith)
        _ = (1 + Θφ) / √η * N₀ := by ring
    have h2 : |ℓ v₁ + lamCon| ≤ (M₅ + ε₅ / √η) * N₀ + lcon :=
      (abs_add_le _ _).trans (add_le_add (hℓ.trans
        (mul_le_mul_of_nonneg_left hnorm (by positivity))) hlcon)
    linarith

/-- **Proposition 2 (Exact unstable eigenpair)**, p. 6, from the correction `v₁` of
`exists_correction`: `v = v₁ + G^v v₁` and `λ = λ_lin(v) + λ_con`, where `G^v` is the
finite-rank map of the fields `qⱼ`, `φ̄ⱼ` of (4.46), with `φ̄ⱼ` divergence-free and orthogonal to
`v̄`, and with the bound `Θ_φ^v` of (4.21). The bound of the proposition is

`‖v‖₂ + |λ| ≤ (1 + Θ_φ) N₀ / √η + lcon + (M₅ + ε₅ / √η) N₀`,
`N₀ = ε̂ / (2 ((ã - η b) (b - c / (2 √η)))^{1/2})`,

with `lcon ≥ |λ_con|`; it is written as `C (ε_v + ε_U)` with `C` the quotient. The hypothesis
`h118` is the step that turns the tested equations of the correction into (1.18) against every
divergence-free test field. -/
theorem exists_eigenpairPerturbation {T F : Type*} [Fintype F] (Ubar : ℝ^3 → ℝ^3) (U : H)
    (lambdabar : ℝ) (vbar : H) (Ev : ℝ^3 → ℝ^3) (ρ₀ : ℝ)
    (J : ∀ ρ : ℝ, H¹₀(Metric.ball (0 : ℝ^3) ρ) →L[ℝ] DerivLp 3 4 (Metric.ball (0 : ℝ^3) ρ))
    (hinj : ∀ ρ, ρ₀ ≤ ρ → Function.Injective (J ρ))
    (hcompact : ∀ ρ, ρ₀ ≤ ρ → IsCompactOperator (J ρ))
    (B C : ∀ ρ : ℝ, (Vb ρ) →L[ℝ] StrongDual ℝ (Vb ρ)) (ell : ∀ ρ : ℝ, StrongDual ℝ (Vb ρ))
    (ℓ : StrongDual ℝ H) (q : F → M) (Φ : F → H) (lamCon : ℝ)
    (hJ : ∀ ρ u, (J ρ u : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)]
      (baseCoordCLM u : ℝ^3 → ℝ))
    {a b c η R Θs M₅ ε₅ εhat Θφ lcon epsU epsv Cℓ : ℝ}
    (h7 : EigenpairBoundedMapping η R a b c Θs M₅ ε₅ εhat) (hc : 0 ≤ c)
    (hM₅ : 0 ≤ M₅) (hε₅ : 0 ≤ ε₅) (hCℓ : 0 ≤ Cℓ) (hεhat : 0 ≤ εhat) (hΘφ : 0 ≤ Θφ)
    (heps : 0 < epsv + epsU)
    (hΦdiv : ∀ j, Stationary.divergenceCLM (Φ j) = 0)
    (hΦorth : ∀ j, ⟪Stationary.massCLM (Φ j), Stationary.massCLM vbar⟫ = 0)
    (h481 : ∀ w : H, ‖Stationary.massCLM (finiteRankCorrection q Φ w)‖ ≤
      Θφ * ‖Stationary.massCLM w‖)
    (hlcon : |lamCon| ≤ lcon)
    (h455 : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ truncatedSpace vbar ρ,
      a * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
        b * ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 -
        c * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ *
          ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ≤
            B ρ u u)
    (hΘs : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ truncatedSpace vbar ρ, |C ρ u u| ≤
      Θs * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2)
    (h453 : ∀ w ∈ oddSectorH1, Stationary.divergenceCLM w = 0 →
      ⟪Stationary.massCLM w, Stationary.massCLM vbar⟫ = 0 → |ℓ w| ≤ (M₅ + ε₅ / √η) *
        √(η * ‖Stationary.massCLM w‖ ^ 2 + ‖Stationary.gradientCLM w‖ ^ 2))
    (hℓmass : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ truncatedSpace vbar ρ,
      |ℓ (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))| ≤
        Cℓ * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖)
    (h458 : ∀ ρ, ρ₀ ≤ ρ → ∀ v ∈ truncatedSpace vbar ρ, |ell ρ v| ≤
      εhat * ‖ZeroBoundaryVectorSpace.toLp (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖)
    (lin coef : T → StrongDual ℝ H) (forcing : T → ℝ)
    (htest : ∀ t, ∃ ρ₁, ∀ ρ, ρ₁ ≤ ρ → ρ₀ ≤ ρ → ∃ g ∈ truncatedSpace vbar ρ,
      ell ρ g = forcing t ∧ ∀ u ∈ truncatedSpace vbar ρ,
        B ρ u g = lin t (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))) ∧
        C ρ u g = coef t (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))))
    (h118 : ∀ v₁ : H, v₁ ∈ oddSectorH1 → Stationary.divergenceCLM v₁ = 0 →
      ⟪Stationary.massCLM v₁, Stationary.massCLM vbar⟫ = 0 →
      (∀ t, lin t v₁ - ℓ v₁ * coef t v₁ = forcing t) →
      EigenpairPerturbationEquation Ubar U lambdabar (ℓ v₁ + lamCon) vbar
          (v₁ + finiteRankCorrection q Φ v₁) Ev) :
    ∃ (lam : ℝ) (v : H), EigenpairPerturbation Ubar U lambdabar vbar Ev epsU epsv
      (((1 + Θφ) / √η * (εhat / (2 * √((aTilde a Θs M₅ ε₅ η R - η * b) *
          (b - c / (2 * √η))))) + lcon +
        (M₅ + ε₅ / √η) * (εhat / (2 * √((aTilde a Θs M₅ ε₅ η R - η * b) *
          (b - c / (2 * √η)))))) / (epsv + epsU)) lam v := by
  obtain ⟨v₁, hodd, hdiv, horth, -, hN, heq⟩ := exists_correction vbar ρ₀ J hinj hcompact B C
    ell ℓ hJ h7 hc hM₅ hε₅ hCℓ h455 hΘs h453 hℓmass h458 lin coef forcing htest
  exact
      ⟨_, _, eigenpairPerturbation_of_correction ℓ q Φ lamCon h7 hM₅ hε₅ hεhat hΘφ heps hΦdiv hΦorth
    h481 hlcon hdiv horth hN (h453 v₁ hodd hdiv horth) (h118 v₁ hodd hdiv horth heq)⟩

end NavierStokes.Nonuniqueness.Exact.Eigenpair
