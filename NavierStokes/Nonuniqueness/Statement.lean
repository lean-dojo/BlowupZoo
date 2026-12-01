/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib

/-!
# The statement of nonuniqueness for suitable Leray–Hopf solutions

`NavierStokes.Nonuniqueness.Statement` is Theorem 1 of Hou, Wang and Yang (arXiv:2509.25116v3) in
the terms of Mathlib alone: a compactly supported divergence-free datum `u₀`, smooth away from the
origin and in every `Lᵠ` with `q < 3`, with a sequence of pairwise distinct suitable Leray–Hopf
solutions of the unforced Navier–Stokes equations on `ℝ³ × [0, 1]`, each smooth on `(0, 1] × ℝ³`
and in `Lˢ(0, 1; Lᵠ)` for all `q, s ∈ ℝ≥0∞` with `q ≥ 2`, `s ≥ 1` and `3/q + 2/s > 1`. The
notions are those of the paper: `LerayHopf.IsSolution` is Definition 1 (with the energy
inequality integrated to `t`), `LerayHopf.IsSuitable` is Remark 1 with a pressure in
`L^{3/2}_loc`, and the weak gradient `LerayHopf.IsWeakGradient` and the distributional divergence
`LerayHopf.IsDivergenceFree` are tested against smooth compactly supported functions.

The file is a copy of the definitions of the Comparator challenge
`ComparatorChallenges.NavierStokesNonuniqueness`, which was written from the paper alone and whose
docstring records how each phrase of Theorem 1 is read; Comparator checks that
`NavierStokes.nonuniqueness` proves exactly that statement. The proof is
`Statement.of_unstableProfile` (`NavierStokes.Nonuniqueness.Statement.OfUnstableProfile`), with the
suitable Leray–Hopf solutions of the physical family constructed for LeanPDE's
`of_unstableProfile`, their smoothness up to time one (`contDiffOn_physicalVelocity_Ioc`) and their
mixed norms at the endpoint exponents (`eLpNorm_eLpNorm_velocitySlice_lt_top`).

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Theorem 1, Definition 1 and Remark 1, with equations (1.1) and (1.2).
* J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta Math. 63 (1934),
  193–248, [doi:10.1007/BF02547354](https://doi.org/10.1007/BF02547354).
  Turbulent (weak) solutions in the whole space and their existence for all times `t > 0`.
* H. Sohr, *The Navier–Stokes Equations: An Elementary Functional Analytic Approach*,
  Birkhäuser Advanced Texts, Birkhäuser, Basel, 2001,
  [doi:10.1007/978-3-0348-8255-2](https://doi.org/10.1007/978-3-0348-8255-2).
  The full nonlinear Navier–Stokes equations.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped ContDiff ENNReal Laplacian

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace LerayHopf

/-- The partial derivative `∂ⱼf(x)` of a function on `ℝ³`. -/
noncomputable def partialDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (j : Fin 3)
    (f : ℝ³ → F) (x : ℝ³) : F :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

/-- The divergence `∑ⱼ ∂ⱼwⱼ(x)` of a vector field on `ℝ³`. -/
noncomputable def divergence (w : ℝ³ → ℝ³) (x : ℝ³) : ℝ :=
  ∑ j, partialDeriv j w x j

/-- `v` is divergence-free in the sense of distributions on `ℝ³`: `∫ v · ∇φ = 0` for every smooth
compactly supported `φ`. -/
def IsDivergenceFree (v : ℝ³ → ℝ³) : Prop :=
  ∀ φ : ℝ³ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, fderiv ℝ φ x (v x) = 0

/-- For almost every `t ∈ (0, T)`, `G t` is the weak gradient of `u t`: for every smooth compactly
supported `φ` and every `j`, `∫ φ ∂ⱼu(t) = −∫ (∂ⱼφ) u(t)` with `∂ⱼu(t) = G t · j`. -/
def IsWeakGradient (T : ℝ) (u : ℝ → ℝ³ → ℝ³) (G : ℝ → ℝ³ → Fin 3 → ℝ³) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ φ : ℝ³ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ j : Fin 3, ∫ x, φ x • G t x j = -∫ x, partialDeriv j φ x • u t x

/-- Definition 1: `u` is a Leray–Hopf solution on `ℝ³ × [0, T)` with initial data `u₀` and weak
gradient `G`. Definition 1 assumes `T > 0` and `u₀ ∈ L²_σ`; the theorem below supplies both. -/
structure IsSolution (T : ℝ) (u₀ : ℝ³ → ℝ³) (u : ℝ → ℝ³ → ℝ³) (G : ℝ → ℝ³ → Fin 3 → ℝ³) :
    Prop where
  /-- The initial condition of (1.1), `u(0, ·) = u₀`. -/
  initialValue : u 0 =ᵐ[volume] u₀
  /-- `u` is measurable on `(0, T) × ℝ³`. -/
  aestronglyMeasurable : AEStronglyMeasurable (uncurry u) (volume.restrict (Ioo 0 T ×ˢ univ))
  /-- `∇u` is measurable on `(0, T) × ℝ³`. -/
  aestronglyMeasurable_gradient :
    AEStronglyMeasurable (uncurry G) (volume.restrict (Ioo 0 T ×ˢ univ))
  /-- `u(t) ∈ L²_σ` for almost every `t`; the `L^∞` bound in time is the energy inequality. -/
  memLp_two : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), MemLp (u t) 2
  /-- `u(t)` is divergence-free for almost every `t`. -/
  divergenceFree : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), IsDivergenceFree (u t)
  /-- `u(t) ∈ H¹` with weak gradient `G t` for almost every `t`; the `L²` bound in time is the
  energy inequality. -/
  weakGradient : IsWeakGradient T u G
  /-- Property 1, the weak form of (1.1) against divergence-free test fields `v` vanishing near
  `t = T`: `−∫₀^T ⟨u, ∂ₜv⟩ + ∫₀^T ⟨∇u, ∇v⟩ + ∫₀^T ⟨u·∇u, v⟩ = ⟨u₀, v(0, ·)⟩`. -/
  weakForm : ∀ v : ℝ → ℝ³ → ℝ³, ContDiff ℝ ∞ (uncurry v) → HasCompactSupport (uncurry v) →
    tsupport (uncurry v) ⊆ Iio T ×ˢ univ → (∀ t x, divergence (v t) x = 0) →
    -(∫ t in Ioo 0 T, ∫ x, inner ℝ (u t x) (deriv (fun s => v s x) t)) +
        (∫ t in Ioo 0 T, ∫ x, ∑ j, inner ℝ (G t x j) (partialDeriv j (v t) x)) +
        (∫ t in Ioo 0 T, ∫ x, inner ℝ (∑ j, u t x j • G t x j) (v t x)) =
      ∫ x, inner ℝ (u₀ x) (v 0 x)
  /-- Property 2, the energy inequality `½‖u(t)‖² + ∫₀^t ‖∇u‖² ≤ ½‖u₀‖²` at every `t ∈ [0, T)`. -/
  energyInequality : ∀ t ∈ Ico 0 T,
    2⁻¹ * (∫⁻ x, ‖u t x‖ₑ ^ 2) + (∫⁻ s in Ioo 0 t, ∫⁻ x, ∑ j, ‖G s x j‖ₑ ^ 2) ≤
      2⁻¹ * ∫⁻ x, ‖u₀ x‖ₑ ^ 2

/-- Remark 1: `u` (with weak gradient `G`) is suitable on `(0, T) × ℝ³` with pressure `p`. -/
structure IsSuitable (T : ℝ) (u : ℝ → ℝ³ → ℝ³) (p : ℝ → ℝ³ → ℝ) (G : ℝ → ℝ³ → Fin 3 → ℝ³) :
    Prop where
  /-- `p ∈ L^{3/2}` on every compact subset of `(0, T) × ℝ³`. -/
  memLp_pressure : ∀ K : Set (ℝ × ℝ³), IsCompact K → K ⊆ Ioo 0 T ×ˢ univ →
    MemLp (uncurry p) (3 / 2) (volume.restrict K)
  /-- `(u, p)` solves (1.1) in the sense of distributions on `(0, T) × ℝ³`:
  `∫∫ −⟨u, ∂ₜw⟩ + ⟨∇u, ∇w⟩ + ⟨u·∇u, w⟩ − p div w = 0` for every smooth compactly supported `w`. -/
  navierStokes : ∀ w : ℝ → ℝ³ → ℝ³, ContDiff ℝ ∞ (uncurry w) → HasCompactSupport (uncurry w) →
    tsupport (uncurry w) ⊆ Ioo 0 T ×ˢ univ →
    ∫ z : ℝ × ℝ³, (-inner ℝ (u z.1 z.2) (deriv (fun s => w s z.2) z.1) +
        ∑ j, inner ℝ (G z.1 z.2 j) (partialDeriv j (w z.1) z.2) +
        inner ℝ (∑ j, u z.1 z.2 j • G z.1 z.2 j) (w z.1 z.2) -
        p z.1 z.2 * divergence (w z.1) z.2) = 0
  /-- The local energy inequality (1.2), `(∂ₜ − Δ)½|u|² + |∇u|² + div((½|u|² + p)u) ≤ 0`, tested
  against every nonnegative smooth `φ` with compact support in `(0, T) × ℝ³`:
  `∫∫ |∇u|² φ ≤ ∫∫ ½|u|² (∂ₜφ + Δφ) + (½|u|² + p) u·∇φ`. -/
  localEnergyInequality : ∀ φ : ℝ → ℝ³ → ℝ, ContDiff ℝ ∞ (uncurry φ) →
    HasCompactSupport (uncurry φ) → tsupport (uncurry φ) ⊆ Ioo 0 T ×ˢ univ → (∀ t x, 0 ≤ φ t x) →
    ∫ z : ℝ × ℝ³, (∑ j, ‖G z.1 z.2 j‖ ^ 2) * φ z.1 z.2 ≤
      ∫ z : ℝ × ℝ³, (2⁻¹ * ‖u z.1 z.2‖ ^ 2 * (deriv (fun s => φ s z.2) z.1 + Δ (φ z.1) z.2) +
        (2⁻¹ * ‖u z.1 z.2‖ ^ 2 + p z.1 z.2) * fderiv ℝ (φ z.1) z.2 (u z.1 z.2))

end LerayHopf

namespace NavierStokes.Nonuniqueness

/-- Theorem 1 of Hou, Wang and Yang: there is a divergence-free initial datum `u₀` of compact
support, smooth away from the origin and in `L^q` for every `q < 3`, with infinitely many distinct
suitable Leray–Hopf solutions on `ℝ³ × [0, 1]`, each smooth for positive times and in
`L^s([0, 1]; L^q(ℝ³))` whenever `q ≥ 2`, `s ≥ 1` and `3/q + 2/s > 1`. -/
def Statement : Prop :=
  ∃ u₀ : ℝ³ → ℝ³, HasCompactSupport u₀ ∧ LerayHopf.IsDivergenceFree u₀ ∧ ContDiffOn ℝ ∞ u₀ {0}ᶜ ∧
    (∀ q : ℝ≥0∞, q < 3 → MemLp u₀ q) ∧
    ∃ (u : ℕ → ℝ → ℝ³ → ℝ³) (p : ℕ → ℝ → ℝ³ → ℝ) (G : ℕ → ℝ → ℝ³ → Fin 3 → ℝ³),
      (∀ n, LerayHopf.IsSolution 1 u₀ (u n) (G n) ∧ LerayHopf.IsSuitable 1 (u n) (p n) (G n) ∧
        ContDiffOn ℝ ∞ (uncurry (u n)) (Ioc 0 1 ×ˢ univ) ∧
        ∀ q s : ℝ≥0∞, 2 ≤ q → 1 ≤ s → 1 < 3 / q + 2 / s →
          eLpNorm (fun t => eLpNorm (u n t) q volume) s (volume.restrict (Ioo 0 1)) < ⊤) ∧
      Pairwise fun m n =>
        ¬ uncurry (u m) =ᵐ[volume.restrict (Ioo 0 1 ×ˢ univ)] uncurry (u n)

end NavierStokes.Nonuniqueness
