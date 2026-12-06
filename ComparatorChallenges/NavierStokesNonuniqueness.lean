/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib

/-!
# Comparator challenge: nonuniqueness of suitable Leray–Hopf solutions

Theorem 1 of T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, written from the paper alone, from arXiv:2509.25116v2:
(1.1), Definition 1, Remark 1 with (1.2) and Theorem 1. In v3 these read the same word for word but
for the reference number of Definition 1 and the limit of the integral in its energy inequality:
`T` in v2 (the typo below), `t` in v3 and here. Only Mathlib is imported and every notion is defined
below. The file is a module, as the library's statement file is: elaborated as a plain file the same
text gives the same types and values, and other reducibility hints for `LerayHopf.IsWeakGradient`,
`LerayHopf.IsDivergenceFree` and `NavierStokes.Nonuniqueness.Statement`, which Comparator compares.

The equations are the unforced Navier–Stokes equations on ℝ³ with viscosity 1,

  ∂ₜu + u·∇u − Δu + ∇p = 0,   div u = 0,   u(0, ·) = u_in.

The last sentence of Theorem 1, that the solutions just miss the condition (1.3) of Prodi and Serrin,
is not part of this statement. The challenge `NavierStokesNonuniquenessExact` states it, as its
reading (E6), and the library proves it as
`NavierStokes.Nonuniqueness.Exact.not_isProdiSerrin_of_lerayHopfFamily`.

## Conventions

* The velocity is `u : ℝ → ℝ³ → ℝ³` with `u t x` the paper's `u(t, x)`, the pressure
  `p : ℝ → ℝ³ → ℝ`. Only times in `[0, 1]` enter; the values at other times are never used.
* The weak spatial gradient is carried along as `G : ℝ → ℝ³ → Fin 3 → ℝ³` with
  `G t x j = ∂ⱼu(t, x)`. For almost every `t` the identity in `IsWeakGradient` determines `G t`
  almost everywhere, so the existential quantifier over `G` in the theorem adds nothing. The paper's
  `|∇u|²` and `⟨∇u, ∇v⟩` are the Frobenius ones, `∑ⱼ ‖∂ⱼu‖²` and `∑ⱼ ⟨∂ⱼu, ∂ⱼv⟩`.
* The statement is the proposition `NavierStokes.Nonuniqueness.Statement` and the theorem is
  `NavierStokes.nonuniqueness`, the names of the library's statement and headline theorem, so that
  Comparator checks that theorem itself.
* Energies are written with lower Lebesgue integrals in `ℝ≥0∞`, so no integral there can take the
  junk value `0`. The Bochner integrals in the weak formulations have integrable integrands under
  the other clauses (the energy inequality bounds `u` in `L^∞L²` and `G` in `L²L²`, the pressure is
  in `L^{3/2}_loc`, test functions are smooth with compact support), so they are the true integrals.

## Readings

* (typo) Definition 1 writes the dissipation in the energy inequality as `∫₀^T ‖∇u‖²`; the intended
  form, used here, is `∫₀^t ‖∇u‖²`.
* (R1) "`L^s([0, 1]; L^q(ℝ³))` for any `q ⩾ 2`, `3/q + 2/s > 1`": the exponents range over
  `ℝ≥0∞` with `2 ≤ q ≤ ∞` and `1 ≤ s ≤ ∞`, the infinite endpoints included. The paper's
  Prodi–Serrin condition (1.3) writes `q < ∞` and `s < ∞` when it means them. In `ℝ≥0∞`,
  `3/∞ = 0`, so `q = ∞` asks for `s < 2` and `s = ∞` for `q < 3`.
* (R2) "smooth for positive times" for solutions on `ℝ³ × [0, 1]`: smooth on `(0, 1] × ℝ³`,
  one-sided at `t = 1` (`ContDiffOn` on `Ioc 0 1 ×ˢ univ`).
* (R3) Theorem 1 says `ℝ³ × [0, 1]`, Definition 1 is written on `ℝ³ × [0, T)`: we take Definition 1
  with `T = 1`. With (R2) nothing is lost at `t = 1`: the energy inequality at `t = 1` follows from
  the one for `t < 1` by Fatou's lemma and monotone convergence.
* (R4) The energy inequality is required at every `t ∈ [0, T)`: the paper's display does not
  quantify `t`, and "for every `t`" is the usual form for the weakly continuous representative
  (Definition 1 cites Sohr's book; the passage itself was not checked). The initial condition
  `u(0, ·) = u_in` of (1.1) is required of the representative as well (`initialValue`); Definition 1
  encodes it through the weak form, and setting a solution to `u_in` at the single time `0` changes
  nothing else (its energy inequality at `t = 0` then holds with equality).
* (R5) Remark 1 "suitable": the `p` of (1.2) is the pressure of (1.1). As in
  Caffarelli–Kohn–Nirenberg, `p ∈ L^{3/2}_loc((0, T) × ℝ³)`, the pair `(u, p)` solves (1.1) in the
  sense of distributions on `(0, T) × ℝ³`, and (1.2) holds against every nonnegative test function.
* (R6) The test fields `v ∈ C₀^∞([0, T); C₀,σ^∞(ℝ³))` of Definition 1 are taken smooth on all of
  `ℝ × ℝ³`, divergence-free at every time, with compact support contained in `(-∞, T) × ℝ³`. Values
  at negative times do not enter, and every test field on `[0, T) × ℝ³` has such an extension
  (Seeley's reflection acts linearly in time and keeps the divergence zero).
* (R7) "infinitely many distinct": a sequence of solutions, pairwise different on a set of positive
  measure in `(0, 1) × ℝ³` (distinct as elements of `L^∞((0, 1); L²)`).
* (R8) "`L^q` for any `q < 3`" is read literally, every `q < 3` in `ℝ≥0∞`. The exponents below `2`
  add nothing, as `u_in` has compact support; at `q = 0`, `MemLp` is a.e. strong measurability.
* (R9) "smooth for positive times" is said of the solutions, which Definition 1 calls the velocity
  fields `u`; the pressure is determined by the distributional equations only up to a function of
  time and is not required to be smooth.

The predicates below are meant inside the theorem, which supplies their context: `IsSolution` as
Definition 1 takes `T > 0` and `u_in ∈ L²_σ` for granted, `IsDivergenceFree` is meant for locally
integrable fields, and `IsSuitable` for Leray–Hopf solutions.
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
  /-- Property 2, the energy inequality `½‖u(t)‖² + ∫₀^t ‖∇u‖² ≤ ½‖u₀‖²` at every `t ∈ [0, T)` (v2
  of the paper prints `∫₀^T`, corrected here to `∫₀^t`, which v3 prints). -/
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

/-- **Theorem 1 of Hou, Wang and Yang**, the nonuniqueness of suitable Leray–Hopf solutions of
the unforced Navier–Stokes equations (`NavierStokes.Nonuniqueness.Statement`). -/
theorem NavierStokes.nonuniqueness : NavierStokes.Nonuniqueness.Statement := by
  sorry
