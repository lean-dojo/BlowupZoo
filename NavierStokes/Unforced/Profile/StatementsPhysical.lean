/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Profile.StatementsSlice

/-!
# A profile in physical variables, and the statements that make it a mild solution

In the variables `t` and `x` a profile `W(s, y)` is `u(t, x) = λ W(s, λx)`, with
`s = s₀ - log(1 - t)` and `λ = (1 - t)^(-1/2)`, for `t < 1`. `Breakdown.physicalField` is this
field, and seven propositions about it end in `Breakdown.PhysicalMild`: in a realization `Rlz`,
`t ↦ Rlz.embed (u(t))` is a mild solution on `[0, T]`, `0 < T < 1`, if `s ↦ Rlz.embed (W s)` is
continuous. `NavierStokes.Unforced.Profile.TimeDeriv` and six more modules prove them, and
`NavierStokes.Unforced.CertTorus.WindowResidual` uses the field too.

## Motivation

A profile `W(s, y)` solves the equations in self-similar variables. The Navier–Stokes
equations are in the variables `t` and `x`. This module defines the profile in physical
variables, for times before one, and states the chain of properties that leads from the
profile equation to a mild solution in every realization. It serves step 1 of the chain, from
a profile to an orbit (question `unforced`). The chains space, torus, weak, cell and
fractional reach the module.

## The idea

For a starting time `s₀` put `s = s₀ - log(1 - t)` and `λ = (1 - t)^(-1/2)`. The field is
`u(t, x) = λ W(s, λx)` and the pressure is `p(t, x) = λ² q(s, λx)`, for `t < 1`. The statements
follow the proof: the time derivative of `u` in terms of `W`; the momentum equation
`∂ₜu = Δu - (u·∇)u - ∇p` (unit viscosity); a Lipschitz bound in time with decay in space;
continuity in time of the differences in `L²`; the derivative of the pairing with a test
field; the weak form; and the conclusion that the embedded field is a mild solution on
`[0, T]` for `T < 1`.

## Main results

Apart from the basic lemmas of its last section, the module has definitions only.

* **definition** `Breakdown.physicalField`, `Breakdown.physicalPressure`,
  `Breakdown.physicalScale`, `Breakdown.physicalTime`: the field `u`, the pressure `p`, the
  factor `λ = ((1 - t)⁻¹)^(1/2)` and the time `s = s₀ - log(1 - t)`.
* **definition** `Breakdown.PhysicalTimeDeriv`: for `W` smooth in `(s, y)` and `t < 1`,
  `∂ₜu(t, x) = λ³ (∂ₛW + ½ W + ½ (y·∇)W)(s, λx)`.
* **definition** `Breakdown.PhysicalMomentum`: for a similarity profile and `t < 1`,
  `∂ₜu = Δu - (u·∇)u - ∇p` at every point.
* **definition** `Breakdown.PhysicalDifference`: for `T < 1` there is `K` with
  `‖u(t, x) - u(t', x)‖ ≤ K |t - t'| / (1 + ‖x‖)³` on `[0, T]`.
* **definition** `Breakdown.PhysicalL2`: on `[0, T]` the differences `u(t) - u(t')` are square
  integrable and tend to zero in `L²` as `t → t'`.
* **definition** `Breakdown.PhysicalPairingDeriv`: for a test field `φ` and `t < 1`,
  `d/dt ∫ u · φ = ∫ (Δu - (u·∇)u - ∇p) · φ`.
* **definition** `Breakdown.PhysicalWeak`: for a test field `φ` and `t < 1`,
  `d/dt ∫ u · φ = -∫ ∇u : ∇φ - ∫ (u·∇)u · φ`.
* **definition** `Breakdown.PhysicalMild`: for every realization `Rlz` and every similarity
  profile with `s ↦ Rlz.embed (W s)` continuous, `t ↦ Rlz.embed (u(t))` is a mild solution on
  `[0, T]` for `0 < T < 1`.
* **general lemma** `Breakdown.physicalField_continuous`, in the last section of the file: basic
  facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.Profile.StatementsSlice`, which defines
`Breakdown.IsSimilarityProfile`. The modules `NavierStokes.Unforced.Profile.TimeDeriv`,
`NavierStokes.Unforced.Profile.Momentum`, `NavierStokes.Unforced.Profile.Difference`,
`NavierStokes.Unforced.Profile.L2`, `NavierStokes.Unforced.Profile.PairingDeriv`,
`NavierStokes.Unforced.Profile.Weak` and `NavierStokes.Unforced.Profile.Mild` prove the
statements in this order. `Breakdown.physicalField` is used in 11 modules, among them
`NavierStokes.Unforced.CertTorus.RegularStatements`. It is not the same as
`Breakdown.SmoothFlow.physField` of the folder `Uniqueness`, the field of a Fourier symbol.

## What stays open

Apart from the basic lemmas of the last section, nothing is claimed here: the rest only states. The
statements are about a given similarity profile and about times before one. -/

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

def physicalScale (t : ℝ) : ℝ := Real.sqrt ((1 - t)⁻¹)

def physicalTime (s₀ t : ℝ) : ℝ := s₀ - Real.log (1 - t)

/-- The profile `W` in physical variables at the time `t`, the field `x ↦ λ W(s, λx)`. Here
`λ = √((1 - t)⁻¹)` and `s = s₀ - log (1 - t)`, so the definition is
`dilateField ((1 - t)⁻¹) (W (physicalTime s₀ t))`, and the statements of this file take `t < 1`.
`Breakdown.PhysicalMomentum` says that, for a similarity profile, it solves `∂ₜu = Δu - (u·∇)u - ∇p`
with the pressure `physicalPressure q s₀ t`, and `Breakdown.PhysicalMild` that its embedding is a
mild solution if `s ↦ Rlz.embed (W s)` is continuous. -/
def physicalField (W : ℝ → Space → Space) (s₀ t : ℝ) : Space → Space :=
  dilateField ((1 - t)⁻¹) (W (physicalTime s₀ t))

def physicalPressure (q : ℝ → Space → ℝ) (s₀ t : ℝ) : Space → ℝ :=
  fun x => (1 - t)⁻¹ * q (physicalTime s₀ t) (physicalScale t • x)

/-- The proposition that for `W` smooth in `(s, y)` and `t < 1`,
`∂ₜu(t, x) = λ³ (∂ₛW + ½ W + ½ (y·∇)W)(s, λx)`. Here `u(t) = physicalField W s₀ t` is the profile in
physical variables, `λ = physicalScale t` is `√((1 - t)⁻¹)` and `s = physicalTime s₀ t` is
`s₀ - log(1 - t)`. -/
def PhysicalTimeDeriv : Prop :=
  ∀ W : ℝ → Space → Space, ContDiff ℝ ∞ (fun z : ℝ × Space => W z.1 z.2) →
    ∀ s₀ t : ℝ, t < 1 → ∀ x : Space,
      HasDerivAt (fun τ => physicalField W s₀ τ x)
        (physicalScale t ^ 3 •
          (deriv (fun σ => W σ (physicalScale t • x)) (physicalTime s₀ t)
            + (1 / 2 : ℝ) • W (physicalTime s₀ t) (physicalScale t • x)
            + (1 / 2 : ℝ) • fderiv ℝ (W (physicalTime s₀ t)) (physicalScale t • x)
                (physicalScale t • x))) t

/-- The proposition that for a similarity profile `(W, q)` and `t < 1`, `∂ₜu = Δu - (u·∇)u - ∇p` at
every point. Here `u(t) = physicalField W s₀ t` and `p(t) = physicalPressure q s₀ t` are the profile
and its pressure in physical variables. -/
def PhysicalMomentum : Prop :=
  ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (C : ℝ), IsSimilarityProfile W q C →
    ∀ s₀ t : ℝ, t < 1 → ∀ x : Space,
      HasDerivAt (fun τ => physicalField W s₀ τ x)
        (sumSecondPartialsAt (physicalField W s₀ t) x - advectionAt (physicalField W s₀ t) x
          - gradientAt (physicalPressure q s₀ t) x) t

/-- The proposition that for a similarity profile `W` and `T < 1` there is `K` with
`‖u(t, x) - u(t', x)‖ ≤ K |t - t'| / (1 + ‖x‖)³` for `t`, `t'` in `[0, T]`. Here
`u(t) = physicalField W s₀ t` is the profile in physical variables. -/
def PhysicalDifference : Prop :=
  ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (C : ℝ), IsSimilarityProfile W q C →
    ∀ s₀ T : ℝ, T < 1 → ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ x : Space,
      ‖physicalField W s₀ t x - physicalField W s₀ t' x‖ ≤ K * |t - t'| / (1 + ‖x‖) ^ 3

/-- The proposition that for a similarity profile `W` and `T < 1`, the differences `u(t) - u(t')` on
`[0, T]` are in `L²` and tend to zero in `L²` as `t → t'`. Here `u(t) = physicalField W s₀ t` is the
profile in physical variables. -/
def PhysicalL2 : Prop :=
  ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (C : ℝ), IsSimilarityProfile W q C →
    ∀ s₀ T : ℝ, T < 1 →
      (∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T,
        Integrable (fun x => ‖physicalField W s₀ t x - physicalField W s₀ t' x‖ ^ 2)) ∧
      (∀ t₀ ∈ Icc 0 T, Filter.Tendsto
        (fun t => ∫ x, ‖physicalField W s₀ t x - physicalField W s₀ t₀ x‖ ^ 2)
        (nhdsWithin t₀ (Icc 0 T)) (nhds 0))

/-- The proposition that for a similarity profile `(W, q)`, a test field `φ` and `t < 1`,
`d/dt ∫ u · φ = ∫ (Δu - (u·∇)u - ∇p) · φ`. Here `u(t) = physicalField W s₀ t` and
`p(t) = physicalPressure q s₀ t` are the profile and its pressure in physical variables. -/
def PhysicalPairingDeriv : Prop :=
  ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (C : ℝ), IsSimilarityProfile W q C →
    ∀ s₀ t : ℝ, t < 1 → ∀ φ, IsTestField φ →
      HasDerivAt (fun τ => fieldPairing (physicalField W s₀ τ) φ)
        (∫ x, inner ℝ (sumSecondPartialsAt (physicalField W s₀ t) x
          - advectionAt (physicalField W s₀ t) x
          - gradientAt (physicalPressure q s₀ t) x) (φ x)) t

/-- The proposition that for a similarity profile `(W, q)`, a test field `φ` and `t < 1`,
`d/dt ∫ u · φ = -∫ ∇u : ∇φ - ∫ (u·∇)u · φ`. Here `u(t) = physicalField W s₀ t` is the profile in
physical variables. -/
def PhysicalWeak : Prop :=
  ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (C : ℝ), IsSimilarityProfile W q C →
    ∀ s₀ t : ℝ, t < 1 → ∀ φ, IsTestField φ →
      HasDerivAt (fun τ => fieldPairing (physicalField W s₀ τ) φ)
        (-gradientPairing (physicalField W s₀ t) φ
          - advectionPairing (physicalField W s₀ t) φ) t

/-- The proposition that the profile in physical variables embeds to a mild solution:
`t ↦ Rlz.embed (physicalField W s₀ t)` is mild on `[0, T]` for `0 < T < 1`. It is stated for every
realization `Rlz` and every similarity profile `W` with `s ↦ Rlz.embed (W s)` continuous. -/
def PhysicalMild : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (Rlz : Realization X) (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (C : ℝ),
    IsSimilarityProfile W q C → Continuous (fun s => Rlz.embed (W s)) →
    ∀ s₀ T : ℝ, 0 < T → T < 1 →
      Rlz.F.IsMildOnIcc (fun t => Rlz.embed (physicalField W s₀ t)) 0 T

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory Set Real in
open scoped ContDiff in
/-- If `(s, y) ↦ W s y` is smooth on `ℝ × ℝ³`, then for all real `s₀` and `t` the field
`physicalField W s₀ t`, that is `x ↦ λ • W (s₀ - log (1 - t)) (λ • x)` with `λ = √((1 - t)⁻¹)`,
is continuous on `ℝ³`. -/
theorem physicalField_continuous {W : ℝ → Breakdown.Space → Breakdown.Space}
    (hW : ContDiff ℝ ∞ (fun z : ℝ × Breakdown.Space => W z.1 z.2)) (s₀ t : ℝ) :
    Continuous (physicalField W s₀ t) := by
  have h1 : Continuous (fun y : Breakdown.Space => W (physicalTime s₀ t) y) :=
    hW.continuous.comp (continuous_const.prodMk continuous_id)
  unfold physicalField dilateField
  exact (h1.comp (continuous_id.const_smul (Real.sqrt (1 - t)⁻¹))).const_smul (Real.sqrt (1 - t)⁻¹)

end Breakdown
