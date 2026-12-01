/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StHeldParts
import PDE.Analysis.MeasureTheory.Integral.CollarEstimate

/-!
# The residual of the held problem and the statements of its limit under parameters

## Motivation

The continuity of the multipliers of the held solutions in the parameter rests on a
compactness statement for sequences of held solutions. This module defines the residual of
the held equation and states the parts of that compactness argument as propositions. It
serves the analogue with fractional dissipation of the step "a certificate gives a weak
profile" (question `unforced`); the cell layer of the unforced equations also reaches it.

## The idea

For a state `(v, G, H, P)` of the linear problem at the parameter `p` and multipliers `κ`
the residual is `fullField + (∇v)v + defect`, the left side of the held equation without
its gradient field. The statements say: the residual is in `L²` and of the class; weak
fractional powers and weak gradients keep the symmetry of the class; and along parameters
`pₙ → q` with held solutions of bounded size there are a subsequence and a limit state at
`q` such that the pairings of the residuals with every solenoidal field converge.

## Main results

Apart from the basic lemmas of its last section, the module has only definitions: one field and six
propositions.

* **definition** `Breakdown.SteadyCert.FracCertData.heldResidual`: the residual
  `d.fullField α p v G H P κ y + G y (v y) + d.defect α p y`.
* **definition** `Breakdown.SteadyCert.HeldResidualSquareStatement`,
  `Breakdown.SteadyCert.HeldResidualClassStatement`: for a certificate, `p` in the box, a
  state of the linear problem and any `κ`, the residual is in `L²` and satisfies
  `IsClassField d.order`; the second proposition is the symmetry alone.
* **definition** `Breakdown.SteadyCert.WeakPowerClassStatement`: for `1 < α < 5/4`, a
  measurable `v` in `L⁶` of the class and a weak fractional power `P` of `v`, `P` is of the
  class.
* **definition** `Breakdown.SteadyCert.GradientClassStatement`: for a measurable `v` in
  `L⁶` of the class with square integrable weak gradient `G`,
  `G(R y)(R w) = R G(y)(w)` almost everywhere for the rotation by `2π/m` and for the
  reflection.
* **definition** `Breakdown.SteadyCert.HeldStateLimitStatement`: for held solutions at
  `pₙ → q` with `size ≤ R` there are a subsequence and a state at `q` such that the energy
  of the limit is at most the energy along the subsequence plus any `ε`, eventually; the
  gradients converge weakly against square integrable fields of matrices; and the
  pairings of the residuals with `κ = 0` against every solenoidal `L²` field converge to
  the pairing of the limit residual.
* **definition** `Breakdown.SteadyCert.HeldWeakLimitStatement`: the same situation with
  the multipliers included: the limit state has multipliers `κ₀` with `size ≤ R`, the
  multipliers and the pin values converge along the subsequence, and the pairings of the
  full residuals converge.
* **general lemma** `Breakdown.SteadyCert.residual_expand`, `Breakdown.SteadyCert.residual_pair`,
  `Breakdown.SteadyCert.residual_sum`, in the last section of the file: basic facts that several
  modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.FracCert.StHeldParts`.
`NavierStokes.Unforced.FracCert.HeldLimit` proves the four statements on the residual and
the classes and derives `Breakdown.SteadyCert.heldLimit_of`;
`Breakdown.SteadyCert.heldStateLimitProved` proves `HeldStateLimitStatement`. The modules
`FracCert.HeldStateLimitA*` and `FracCert.HeldStateLimitB*` build on these definitions.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here: the rest is definitions. -/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace SteadyCert

namespace FracCertData

variable {k N : ℕ} (d : FracCertData k N)

def heldResidual (α : ℝ) (p : Fin k → ℝ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P : Space → Space) (κ : Fin k → ℝ) (y : Space) : Space :=
  d.fullField α p v G H P κ y + G y (v y) + d.defect α p y

end FracCertData

def HeldResidualSquareStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d →
    ∀ p ∈ box d.radius, ∀ v G H P, d.IsLinearState α p v G H P → ∀ κ : Fin k → ℝ,
      MemLp (d.heldResidual α p v G H P κ) 2 volume ∧ IsClassField d.order (d.heldResidual α p v G H P κ)

def HeldWeakLimitStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d →
    ∀ (p : ℕ → Fin k → ℝ) (q : Fin k → ℝ), (∀ n, p n ∈ box d.radius) → q ∈ box d.radius →
      Filter.Tendsto p Filter.atTop (nhds q) →
      ∀ (u : ℕ → Space → Space) (G : ℕ → Space → (Space →L[ℝ] Space))
        (H : ℕ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P : ℕ → Space → Space) (κ : ℕ → Fin k → ℝ)
        (R : ℝ), (∀ n, d.IsHeldSolution α (p n) (u n) (G n) (H n) (P n) (κ n)) →
        (∀ n, d.size (G n) (H n) (κ n) ≤ R) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u₀ G₀ H₀ P₀, ∃ κ₀ : Fin k → ℝ,
          d.IsLinearState α q u₀ G₀ H₀ P₀ ∧ d.size G₀ H₀ κ₀ ≤ R ∧
          Filter.Tendsto (fun n => κ (φ n)) Filter.atTop (nhds κ₀) ∧
          Filter.Tendsto (fun n => d.pins (G (φ n))) Filter.atTop (nhds (d.pins G₀)) ∧
          ∀ ζ : Space → Space, IsSolenoidalL2 ζ →
            Filter.Tendsto (fun n => ∫ y, inner ℝ
              (d.heldResidual α (p (φ n)) (u (φ n)) (G (φ n)) (H (φ n)) (P (φ n)) (κ (φ n)) y) (ζ y))
              Filter.atTop (nhds (∫ y, inner ℝ (d.heldResidual α q u₀ G₀ H₀ P₀ κ₀ y) (ζ y)))

def WeakPowerClassStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (m : ℕ) (v P : Space → Space), AEStronglyMeasurable v volume →
    MemLp v 6 volume → IsClassField m v → IsWeakFractionalPower α v P → IsClassField m P

def GradientClassStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space)), AEStronglyMeasurable v volume →
    MemLp v 6 volume → AEStronglyMeasurable G volume → Integrable (fun y => entrySq (G y)) →
    IsWeakGradientOf v G → IsClassField m v →
    (∀ᵐ y ∂volume, ∀ w, G (turnStep m y) (turnStep m w) = turnStep m (G y w)) ∧
      ∀ᵐ y ∂volume, ∀ w, G (mirror y) (mirror w) = mirror (G y w)

def HeldResidualClassStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d →
    ∀ p ∈ box d.radius, ∀ v G H P, d.IsLinearState α p v G H P → ∀ κ : Fin k → ℝ,
      IsClassField d.order (d.heldResidual α p v G H P κ)

def HeldStateLimitStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d →
    ∀ (p : ℕ → Fin k → ℝ) (q : Fin k → ℝ), (∀ n, p n ∈ box d.radius) → q ∈ box d.radius →
      Filter.Tendsto p Filter.atTop (nhds q) →
      ∀ (u : ℕ → Space → Space) (G : ℕ → Space → (Space →L[ℝ] Space))
        (H : ℕ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P : ℕ → Space → Space) (κ : ℕ → Fin k → ℝ)
        (R : ℝ), (∀ n, d.IsHeldSolution α (p n) (u n) (G n) (H n) (P n) (κ n)) →
        (∀ n, d.size (G n) (H n) (κ n) ≤ R) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u₀ G₀ H₀ P₀, d.IsLinearState α q u₀ G₀ H₀ P₀ ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, d.energy G₀ H₀ ≤ d.energy (G (φ n)) (H (φ n)) + ε) ∧
          (∀ E : Space → (Space →L[ℝ] Space), AEStronglyMeasurable E volume →
            Integrable (fun y => entrySq (E y)) →
            Filter.Tendsto (fun n => ∫ y, entryInner (G (φ n) y) (E y)) Filter.atTop
              (nhds (∫ y, entryInner (G₀ y) (E y)))) ∧
          ∀ ζ : Space → Space, IsSolenoidalL2 ζ →
            Filter.Tendsto (fun n => ∫ y, inner ℝ
              (d.heldResidual α (p (φ n)) (u (φ n)) (G (φ n)) (H (φ n)) (P (φ n)) 0 y) (ζ y))
              Filter.atTop (nhds (∫ y, inner ℝ (d.heldResidual α q u₀ G₀ H₀ P₀ 0 y) (ζ y)))


end SteadyCert

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.SteadyCert

section

open MeasureTheory
open scoped ContDiff ENNReal

/-- With `D = driftField α (d.rotationRate p)`, the held residual `d.heldResidual α p v G H P κ y`
is the sum of `D v G y`, `D (d.profile p) (d.gradProfile p) y`, `P y`, `d.profilePower p y`,
`(d.gradProfile p y + G y) (d.profile p y + v y)` and
`∑ i, (d.multiplier p i + κ i) • d.actuator i y`. The two terms with `d.splitVisc` cancel. -/
theorem residual_expand {k N : ℕ} (d : FracCertData k N) (α : ℝ) (p : Fin k → ℝ) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P : Space → Space)
    (κ : Fin k → ℝ) :
    d.heldResidual α p v G H P κ = fun y =>
      driftField α (d.rotationRate p) v G y + driftField α (d.rotationRate p) (d.profile p) (d.gradProfile p) y
        + P y + d.profilePower p y + (d.gradProfile p y + G y) (d.profile p y + v y)
        + ∑ i, (d.multiplier p i + κ i) • d.actuator i y := by
  funext y
  simp only [FracCertData.heldResidual, FracCertData.fullField, FracCertData.localField,
    FracCertData.splitField, FracCertData.defect, symProduct, add_smul, Finset.sum_add_distrib,
    add_apply, map_add, smul_smul]
  norm_num
  abel

/-- The held residual is affine in the multipliers `κ`: for every `y`,
`d.heldResidual α p v G H P κ y = d.heldResidual α p v G H P 0 y + ∑ i, κ i • d.actuator i y`. -/
theorem residual_sum {k N : ℕ} (d : FracCertData k N) (α : ℝ) (p : Fin k → ℝ) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P : Space → Space)
    (κ : Fin k → ℝ) (y : Space) :
    d.heldResidual α p v G H P κ y = d.heldResidual α p v G H P 0 y + ∑ i, κ i • d.actuator i y := by
  simp only [FracCertData.heldResidual, FracCertData.fullField, FracCertData.localField, Pi.zero_apply,
    zero_smul, Finset.sum_const_zero, add_zero]
  abel

end

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- Let `d.heldResidual α p v G H P 0`, the field `ζ` and every actuator `d.actuator i` be in `L²`.
Then `∫ y, inner ℝ (d.heldResidual α p v G H P κ y) (ζ y)` is the same integral with `κ = 0`
plus `∑ i, κ i * ∫ y, inner ℝ (d.actuator i y) (ζ y)`. By the expansion of the residual in `κ`
and the linearity of the integral. -/
theorem residual_pair {k N : ℕ} (d : FracCertData k N) (α : ℝ) (p : Fin k → ℝ) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P : Space → Space)
    (κ : Fin k → ℝ) (ζ : Space → Space) (h0 : MemLp (d.heldResidual α p v G H P 0) 2 volume)
    (hζ : MemLp ζ 2 volume) (ha : ∀ i, MemLp (d.actuator i) 2 volume) :
    ∫ y, inner ℝ (d.heldResidual α p v G H P κ y) (ζ y) =
      (∫ y, inner ℝ (d.heldResidual α p v G H P 0 y) (ζ y)) +
        ∑ i, κ i * ∫ y, inner ℝ (d.actuator i y) (ζ y) := by
  have e : (fun y => inner ℝ (d.heldResidual α p v G H P κ y) (ζ y)) = fun y =>
      inner ℝ (d.heldResidual α p v G H P 0 y) (ζ y) + ∑ i, κ i * inner ℝ (d.actuator i y) (ζ y) := by
    funext y
    rw [residual_sum, inner_add_left, sum_inner]
    simp only [real_inner_smul_left]
  have i1 := MeasureTheory.integrable_inner_of_memLp_two h0 hζ
  have i2 : Integrable (fun y => ∑ i, κ i * inner ℝ (d.actuator i y) (ζ y)) :=
    integrable_finsetSum _ (fun i _ => (MeasureTheory.integrable_inner_of_memLp_two (ha i) hζ).const_mul (κ i))
  rw [e, integral_add i1 i2, integral_finsetSum _ (fun i _ => (MeasureTheory.integrable_inner_of_memLp_two (ha i) hζ).const_mul (κ i))]
  simp only [integral_const_mul]

end Breakdown.SteadyCert
