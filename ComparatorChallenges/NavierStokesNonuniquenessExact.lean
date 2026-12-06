/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib

/-!
# Comparator challenge: Theorems 1 and 2 of Hou, Wang and Yang, as v3 prints them

Theorems 1 and 2 of T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to
the unforced incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3 (pp. 1 and 4),
written from the text of v3 alone: the equations (1.1), Definition 1 (Leray–Hopf solution),
Remark 1 (suitability), the condition (1.3) of Prodi and Serrin, the constraint (1.8), the system
(1.12), the far field (1.13) and the two theorems. Only Mathlib is imported and every notion is
defined below. Theorem 1 is stated in full, with its last sentence: none of the solutions
satisfies (1.3), on any interval `[0, T)`.

Where the printed words leave a choice, the readings are those of the paper-exact proof
(`NavierStokes/Nonuniqueness/Exact/README.md`, the printed theorem phrase by phrase). The
challenge `NavierStokesNonuniqueness` reads three phrases of Theorem 1 so that they ask for more
than the printed words: the initial value, the infinite exponents and the exponents of the datum
below one. Of the three, only the infinite exponents add mathematical content: the exponents below
one follow from the compact support of the datum, and the initial value only fixes the
representative at `t = 0`. This file reads them as printed.

Five predicates are those of the namespace `LerayHopf` of the challenge
`NavierStokesNonuniqueness`, word for word, in the namespace of this file: `Printed.partialDeriv`,
`Printed.divergence`, the distributional divergence `Printed.IsDivergenceFree`, the weak gradient
in time `Printed.IsWeakGradient`, and Remark 1, `Printed.IsSuitable`. The conventions of that file
and its readings (R5) and (R6), of Remark 1 and of the test fields of Definition 1, hold here too.
Its Definition 1, `LerayHopf.IsSolution`, is not taken over: Definition 1 here is
`Printed.IsLerayHopf`. One convention of that file does not carry over: the clause on (1.3)
quantifies over every `T > 0`, so it reads times after `1`; its cases `T > 1` follow from the case
`T = 1`, since (1.3) on `[0, T)` implies (1.3) on every shorter interval.

Remark 1 ("suitable", `Printed.IsSuitable`) is read as Caffarelli, Kohn and Nirenberg do, as in
reading (R5) of `NavierStokesNonuniqueness`: a pressure `p ∈ L^{3/2}_loc((0, T) × ℝ³)` with which
`(u, p)` solves (1.1) in the sense of distributions on `(0, T) × ℝ³`, and (1.2) against every
nonnegative test function. The paper's own proof concludes suitability in this sense: "Positive-time
smoothness also implies that (1.2) holds with equality, and hence the solutions are suitable"
(p. 20).

## Readings of Theorem 1

* (E1) Definition 1 is `Printed.IsLerayHopf`, with `T > 0` and `u_in ∈ L²_σ` supplied by the
  theorem. The datum enters through the right-hand side of the weak form only, as Definition 1
  prints it; there is no clause `u(0, ·) = u_in`. The energy inequality integrates the
  dissipation up to `t`, as v3 prints it, and holds at every `t ∈ [0, T)`: the printed display
  leaves `t` free, and "at every `t`" is the usual form for the weakly continuous representative
  ("A Leray–Hopf solution is weakly continuous in time", p. 2), as reading (R4) of
  `NavierStokesNonuniqueness` says. At a time where `u(t)` is not measurable, the lower Lebesgue
  integral of `‖u(t)‖²` is a lower integral; for the solutions of the theorem, smooth for
  positive times, that can happen at `t = 0` only. The spaces
  `L^∞_loc([0, T); L²_σ)` and `L²_loc([0, T); H¹_σ)` are measurability, `u(t) ∈ L²_σ` and
  `∇u(t) = G t` for almost every `t`, and the bounds that the energy inequality gives.
* (E2) "on `ℝ³ × [0, 1]`": Definition 1 with `T = 1`. "Smooth for positive times" is smooth on
  `(0, 1] × ℝ³`, one-sided at `t = 1`, and is said of the velocities only. Nothing is lost at
  `t = 1`, as reading (R3) of `NavierStokesNonuniqueness` says: the solutions are smooth on
  `(0, 1] × ℝ³`, so the energy inequality at `t = 1` follows from the one for `t < 1`, by Fatou's
  lemma for the kinetic energy and monotone convergence for the dissipation.
* (E3) "`u_loc ∈ … L^q` for any `q < 3`": `L^q` for every real `q` with `1 ≤ q < 3`. The lower
  bound loses nothing: `u_loc` has compact support, a set of finite measure, so `L^1` gives
  `L^q` for every `0 < q < 1`.
* (E4) "The solutions are `L^s([0, 1]; L^q(ℝ³))`, for any `q ⩾ 2`, `3/q + 2/s > 1`": real
  exponents `q ≥ 2` and `s ≥ 1` with `3/q + 2/s > 1`, and the mixed norm on `[0, 1]` is finite.
  The lower bound `s ≥ 1` loses nothing: `[0, 1]` has finite measure, so the case `s = 1`, which
  satisfies `3/q + 2/s > 1` for every `q`, gives every `s < 1`. The end points `q = ∞` and
  `s = ∞` are left out. Page 1 prints "for any `q ⩾ 2`, `3/q + 2/s > 1`" without saying whether
  `∞` is allowed; the reading with end points, which `NavierStokesNonuniqueness` takes, asks for
  more, and this reading is weaker than that one.
* (E5) "infinitely many distinct": a sequence of solutions that differ pairwise on a set of
  positive measure of `[0, 1] × ℝ³`.
* (E6) "They just miss the Prodi–Serrin condition that guarantees a unique solution, see (1.3)":
  the solutions lie in every `L^s L^q` of (E4), and none of them satisfies (1.3) on `[0, T)`, for
  any `T > 0`. In (1.3) the exponents are real, `3 < q`, `2 < s` and `3/q + 2/s ≤ 1`, and
  `u ∈ L^s_loc([0, T); L^q(ℝ³))` means a finite mixed norm on every compact subset of `[0, T)`.
  (In Mathlib a finite `eLpNorm` includes a.e. strong measurability, so the norms in time and
  the `MemLp` clauses are of measurable functions.)

## Readings of Theorem 2

* (E7) "a weak solution `(Ũ, ṽ, λ̃)` to the system (1.12)": a solution in the sense of
  distributions, as Propositions 1 and 2 say, tested with smooth compactly supported
  divergence-free fields `φ`, against which the Leray projection `Π` drops out. Every derivative
  is moved onto `φ`, and the convective terms are taken in divergence form, which `div Ũ = 0` and
  `div ṽ = 0` allow. With `(Dφ a)ᵢ = ∑ⱼ aⱼ ∂ⱼφᵢ`, the first two lines of (1.12) read
  `∫ Ũ·φ + ½ Ũ·(Dφ ξ) - Ũ·(Dφ Ũ) - Ũ·Δφ = 0` and
  `∫ ṽ·φ + ½ ṽ·(Dφ ξ) - ṽ·(Dφ Ũ) - Ũ·(Dφ ṽ) - ṽ·Δφ = λ̃ ∫ ṽ·φ`, and the last two are
  `div Ũ = 0` and `div ṽ = 0` in distributions on `ℝ³`. `λ̃` is real. Testing against
  divergence-free fields is equivalent to the projected equations of (1.12): the difference of
  the two forms is a gradient that is also divergence-free, hence harmonic, and under (1.13) and
  `ṽ ∈ L²` it decays at infinity, so it vanishes. The paper says the same on p. 3: "We stress that
  the pressure and the Leray projection formulations are interchangeable."
* (E8) "`Ũ ∈ H¹_loc`": `Ũ` and a weak gradient of it are square integrable on every compact set.
  "`ṽ ∈ H¹`": `ṽ` and a weak gradient of it are square integrable.
* (E9) `ṽ` is not zero almost everywhere. Theorem 2 does not print it, but without it the second
  equation holds with `ṽ = 0` for every `λ̃`. It is the "Therefore, `ṽ` is nontrivial" of
  Proposition 2 (p. 6).
* (E10) "`Ũ` is smooth": `C^∞` on all of `ℝ³`.
* (E11) "for a suitable `A` with the divergence-free constraint (1.8)": some function `A` on `ℝ³`,
  of which (1.8) and (1.13) use only the values at unit vectors `ξ/|ξ|`, such that
  `div(|x|⁻¹ A(x/|x|)) = 0` in distributions on `ℝ³`. (1.13) is a big-O as `|ξ| → ∞`, along the
  cocompact filter. For a continuous `Ũ`, (1.13) makes `A` continuous on the unit sphere, as the
  uniform limit of `r Ũ(r ·)` as `r → ∞`.

As in `NavierStokesNonuniqueness`, energies are lower Lebesgue integrals, and the Bochner
integrals have integrable integrands under the other clauses (the energy inequality and (E8)
bound the fields in `L²` or `L²_loc`, (E11) makes `|x|⁻¹ A(x/|x|)` locally integrable, and the
test functions are smooth with compact support), so they are the true integrals.

The statement is the proposition `NavierStokes.Nonuniqueness.StatementExact`, the conjunction of
`Printed.TheoremOne` and `Printed.TheoremTwo`, and the theorem is
`NavierStokes.nonuniqueness_exact`.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped ContDiff ENNReal Laplacian

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace NavierStokes.Nonuniqueness.Printed

/-! ### Definition 1 and Remark 1: the predicates of `NavierStokesNonuniqueness` -/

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

/-! ### Theorem 1 -/

/-- Definition 1 as printed: `u` is a Leray–Hopf solution on `ℝ³ × [0, T)` with initial data
`u₀` and weak gradient `G`. It is `LerayHopf.IsSolution` of `NavierStokesNonuniqueness` without
the initial value: the datum enters through the weak form. Definition 1 assumes `T > 0` and
`u₀ ∈ L²_σ`; the theorem below supplies both. -/
structure IsLerayHopf (T : ℝ) (u₀ : ℝ³ → ℝ³) (u : ℝ → ℝ³ → ℝ³) (G : ℝ → ℝ³ → Fin 3 → ℝ³) :
    Prop where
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
  /-- Property 1, the weak form against divergence-free test fields `v` vanishing near `t = T`:
  `−∫₀^T ⟨u, ∂ₜv⟩ + ∫₀^T ⟨∇u, ∇v⟩ + ∫₀^T ⟨u·∇u, v⟩ = ⟨u₀, v(0, ·)⟩`. -/
  weakForm : ∀ v : ℝ → ℝ³ → ℝ³, ContDiff ℝ ∞ (uncurry v) → HasCompactSupport (uncurry v) →
    tsupport (uncurry v) ⊆ Iio T ×ˢ univ → (∀ t x, divergence (v t) x = 0) →
    -(∫ t in Ioo 0 T, ∫ x, inner ℝ (u t x) (deriv (fun s => v s x) t)) +
        (∫ t in Ioo 0 T, ∫ x, ∑ j, inner ℝ (G t x j) (partialDeriv j (v t) x)) +
        (∫ t in Ioo 0 T, ∫ x, inner ℝ (∑ j, u t x j • G t x j) (v t x)) =
      ∫ x, inner ℝ (u₀ x) (v 0 x)
  /-- Property 2, the energy inequality `½‖u(t)‖² + ∫₀^t ‖∇u‖² ≤ ½‖u₀‖²` at every
  `t ∈ [0, T)`. -/
  energyInequality : ∀ t ∈ Ico 0 T,
    2⁻¹ * (∫⁻ x, ‖u t x‖ₑ ^ 2) + (∫⁻ s in Ioo 0 t, ∫⁻ x, ∑ j, ‖G s x j‖ₑ ^ 2) ≤
      2⁻¹ * ∫⁻ x, ‖u₀ x‖ₑ ^ 2

/-- The condition (1.3) of Prodi and Serrin on `[0, T)`: `u ∈ L^s_loc([0, T); L^q(ℝ³))` for some
real `3 < q` and `2 < s` with `3/q + 2/s ≤ 1`, that is, the mixed norm is finite on every compact
subset of `[0, T)`. -/
def IsProdiSerrin (T : ℝ) (u : ℝ → ℝ³ → ℝ³) : Prop :=
  ∃ q s : ℝ, 3 < q ∧ 2 < s ∧ 3 / q + 2 / s ≤ 1 ∧ ∀ K : Set ℝ, IsCompact K → K ⊆ Ico 0 T →
    eLpNorm (fun t => eLpNorm (u t) (ENNReal.ofReal q) volume) (ENNReal.ofReal s)
      (volume.restrict K) < ⊤

/-- Theorem 1 of Hou, Wang and Yang: there is a divergence-free initial datum `u₀` of compact
support, smooth away from the origin and in `L^q` for every real `1 ≤ q < 3`, with infinitely many
distinct suitable Leray–Hopf solutions on `ℝ³ × [0, 1]`. Each is in `L^s([0, 1]; L^q(ℝ³))` for all
real `q ≥ 2` and `s ≥ 1` with `3/q + 2/s > 1`, is smooth for positive times, and does not satisfy
the condition (1.3) of Prodi and Serrin on any `[0, T)`. -/
def TheoremOne : Prop :=
  ∃ u₀ : ℝ³ → ℝ³, HasCompactSupport u₀ ∧ IsDivergenceFree u₀ ∧ ContDiffOn ℝ ∞ u₀ {0}ᶜ ∧
    (∀ q : ℝ, 1 ≤ q → q < 3 → MemLp u₀ (ENNReal.ofReal q)) ∧
    ∃ (u : ℕ → ℝ → ℝ³ → ℝ³) (p : ℕ → ℝ → ℝ³ → ℝ) (G : ℕ → ℝ → ℝ³ → Fin 3 → ℝ³),
      (∀ n, IsLerayHopf 1 u₀ (u n) (G n) ∧ IsSuitable 1 (u n) (p n) (G n) ∧
        ContDiffOn ℝ ∞ (uncurry (u n)) (Ioc 0 1 ×ˢ univ) ∧
        (∀ q s : ℝ, 2 ≤ q → 1 ≤ s → 1 < 3 / q + 2 / s →
          eLpNorm (fun t => eLpNorm (u n t) (ENNReal.ofReal q) volume) (ENNReal.ofReal s)
            (volume.restrict (Icc 0 1)) < ⊤) ∧
        ∀ T, 0 < T → ¬ IsProdiSerrin T (u n)) ∧
      Pairwise fun m n =>
        ¬ uncurry (u m) =ᵐ[volume.restrict (Icc 0 1 ×ˢ univ)] uncurry (u n)

/-! ### Theorem 2 -/

/-- `G` is a weak gradient of `v` on `ℝ³`: for every smooth compactly supported `φ` and every `j`,
`∫ φ ∂ⱼv = −∫ (∂ⱼφ) v` with `∂ⱼv = G · j`. -/
def HasWeakGradient (v : ℝ³ → ℝ³) (G : ℝ³ → Fin 3 → ℝ³) : Prop :=
  ∀ φ : ℝ³ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ j : Fin 3, ∫ x, φ x • G x j = -∫ x, partialDeriv j φ x • v x

/-- `v ∈ H¹(ℝ³)³`: `v` and a weak gradient of it are square integrable. -/
def MemH1 (v : ℝ³ → ℝ³) : Prop :=
  ∃ G : ℝ³ → Fin 3 → ℝ³, HasWeakGradient v G ∧ MemLp v 2 ∧ ∀ j, MemLp (fun x => G x j) 2

/-- `U ∈ H¹_loc(ℝ³)³`: `U` and a weak gradient of it are square integrable on every compact
set. -/
def MemH1Loc (U : ℝ³ → ℝ³) : Prop :=
  ∃ G : ℝ³ → Fin 3 → ℝ³, HasWeakGradient U G ∧ ∀ K : Set ℝ³, IsCompact K →
    MemLp U 2 (volume.restrict K) ∧ ∀ j, MemLp (fun x => G x j) 2 (volume.restrict K)

/-- A test field of (1.12): smooth, compactly supported and divergence-free. -/
def IsTestField (φ : ℝ³ → ℝ³) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ∀ x, divergence φ x = 0

/-- The first and third equations of (1.12), `−½Ũ − ½ξ·∇Ũ + Π(Ũ·∇Ũ) − ΔŨ = 0` and `div Ũ = 0`,
in the sense of distributions: `div Ũ = 0`, and for every test field `φ`,
`∫ Ũ·φ + ½ Ũ·(Dφ ξ) − Ũ·(Dφ Ũ) − Ũ·Δφ = 0`. -/
def IsWeakProfile (U : ℝ³ → ℝ³) : Prop :=
  IsDivergenceFree U ∧ ∀ φ : ℝ³ → ℝ³, IsTestField φ →
    ∫ x, (inner ℝ (U x) (φ x) + 2⁻¹ * inner ℝ (U x) (fderiv ℝ φ x x) -
      inner ℝ (U x) (fderiv ℝ φ x (U x)) - inner ℝ (U x) (Δ φ x)) = 0

/-- The second and fourth equations of (1.12),
`−½ṽ − ½ξ·∇ṽ + Π(Ũ·∇ṽ + ṽ·∇Ũ) − Δṽ = λ̃ṽ` and `div ṽ = 0`, in the sense of distributions:
`div ṽ = 0`, and for every test field `φ`,
`∫ ṽ·φ + ½ ṽ·(Dφ ξ) − ṽ·(Dφ Ũ) − Ũ·(Dφ ṽ) − ṽ·Δφ = λ̃ ∫ ṽ·φ`. -/
def IsWeakEigenpair (U v : ℝ³ → ℝ³) (lam : ℝ) : Prop :=
  IsDivergenceFree v ∧ ∀ φ : ℝ³ → ℝ³, IsTestField φ →
    ∫ x, (inner ℝ (v x) (φ x) + 2⁻¹ * inner ℝ (v x) (fderiv ℝ φ x x) -
      inner ℝ (v x) (fderiv ℝ φ x (U x)) - inner ℝ (U x) (fderiv ℝ φ x (v x)) -
      inner ℝ (v x) (Δ φ x)) = lam * ∫ x, inner ℝ (v x) (φ x)

/-- Theorem 2 of Hou, Wang and Yang: there is a weak solution `(Ũ, ṽ, λ̃)` of (1.12) with
`λ̃ < 0`, `Ũ ∈ H¹_loc`, `ṽ ∈ H¹` and `ṽ ≠ 0`, such that `Ũ` is smooth and has the far field
(1.13), `Ũ(ξ) = |ξ|⁻¹ A(ξ/|ξ|) + O(|ξ|⁻²)` as `|ξ| → ∞`, for an `A` with the divergence-free
constraint (1.8), `div(|x|⁻¹ A(x/|x|)) = 0`. -/
def TheoremTwo : Prop :=
  ∃ (U v : ℝ³ → ℝ³) (lam : ℝ) (A : ℝ³ → ℝ³),
    IsWeakProfile U ∧ IsWeakEigenpair U v lam ∧ lam < 0 ∧ MemH1Loc U ∧ MemH1 v ∧
      ¬ v =ᵐ[volume] 0 ∧ ContDiff ℝ ∞ U ∧
      IsDivergenceFree (fun x => ‖x‖⁻¹ • A (‖x‖⁻¹ • x)) ∧
      Asymptotics.IsBigO (Filter.cocompact ℝ³) (fun ξ => U ξ - ‖ξ‖⁻¹ • A (‖ξ‖⁻¹ • ξ))
        fun ξ => ‖ξ‖⁻¹ ^ 2

end NavierStokes.Nonuniqueness.Printed

namespace NavierStokes.Nonuniqueness

/-- Theorems 1 and 2 of Hou, Wang and Yang, as arXiv:2509.25116v3 prints them. -/
def StatementExact : Prop :=
  Printed.TheoremOne ∧ Printed.TheoremTwo

end NavierStokes.Nonuniqueness

/-- **Theorems 1 and 2 of Hou, Wang and Yang**, as arXiv:2509.25116v3 prints them
(`NavierStokes.Nonuniqueness.StatementExact`): the nonuniqueness of suitable Leray–Hopf solutions
of the unforced Navier–Stokes equations, with the last sentence of Theorem 1, and the smooth
self-similar profile with its unstable eigenpair. -/
theorem NavierStokes.nonuniqueness_exact : NavierStokes.Nonuniqueness.StatementExact := by
  sorry
