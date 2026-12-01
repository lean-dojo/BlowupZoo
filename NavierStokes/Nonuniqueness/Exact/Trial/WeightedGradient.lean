/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassRule
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.WeightedParity
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.PeriodOrbitForm

/-!
# The weighted gradient tables of a decaying field

## Motivation

(4.80) of arXiv:2509.25116v3 (p. 43) bounds `‖∇(G^U f)‖_{L²}`. With Remark 8 (p. 33) this needs
the Gram matrix of the gradients of the 18 even inverse fields over `ℝ³`. In the compactified
radius the volume element is `s³ sin² β / cos⁴ β dβ dω`. Is the gradient of a decaying field,
times `sin β / cos² β`, a trigonometric polynomial in `(β, θ)`, with parities that make a rule on
the nodes of `[0, π/2]²` exact for its square?

## The idea

Yes. Every entry of the frame matrix `CompactifiedTrig.gradient` of level 8 carries the factor
`cos² β`. Replacing this factor by `sin β` gives the weighted table, entry by entry. For a
decaying field the velocity tables are sines of even frequency in `β`, so they are odd about
`β = 0` and about `β = π/2`, and then so are all nine weighted entries: each is `sin β` times a
table of the parity of `cos β` at that end, or a velocity table itself. So the products of two
weighted entries are even about both ends, and the weighted entries vanish at `β = 0` and at
`β = π/2`. In `θ` the parities are those of the frame matrix of the derivative of an
axisymmetric field that is even in `z`.

## Main results

* `CompactifiedTrig.weightedGradient` (definition, all tables over any field) and
  `eval_weightedGradient` (scope: all real tables, all `β` with `cos β ≠ 0`): the weighted table
  and its values `sin β / cos² β` times those of `gradient`. In this entry and the next two the
  target degrees are at least `(Mβ + 3, Mθ + 1)` for tables of degree `(Mβ, Mθ)`.
* `Supported.weightedGradient_parityAtβ_end` (both ends `a = 0` and `a = π/2`, all supported
  tables that are odd about `a`), with its two cases `Supported.weightedGradient_parityAtβ_zero`
  and `Supported.weightedGradient_parityAtβ_pi_div_two`.
* `Supported.weightedGradient_parityAtθ_zero` (all supported tables with the parities about
  `θ = 0` of an axisymmetric field) and `Supported.weightedGradient_parityAtθ_pi_div_two` (all
  supported tables with the parities about `θ = π/2` of a field even in `z`).
* `DecayingCoefficients.weightedGradientTrig` and `inner_frame_fderiv_weighted` (all decaying
  fields of positive scale): the nine tables of degree `(2M+5, 2L+1)` are the weighted frame
  components of the derivative.
* `DecayingCoefficients.weightedGradientTrig_parityAtβ_zero`,
  `weightedGradientTrig_parityAtβ_pi_div_two`, `weightedGradientTrig_parityAtθ_zero`,
  `weightedGradientTrig_parityAtθ_pi_div_two`, `eval_weightedGradientTrig_zero`,
  `eval_weightedGradientTrig_pi_div_two`, `eval_weightedGradientTrig_eq_mul` (all decaying
  fields).

## Relations

The definition is the twin of `CompactifiedTrig.weightedOriginGradient`
(`Profile/FiniteRank/Odd/WeightedTrig.lean`) for `CompactifiedTrig.gradient` in place of
`originGradient`, and the parity proofs follow `OddCoefficients.weightedGradientTrig_parityAtβ_zero`
(`Profile/FiniteRank/Odd/WeightedParity.lean`) and
`DecayingCoefficients.fieldOperatorTrig_parityAtβ_zero` (`Profile/FiniteRank/OperatorEnergy.lean`).
`gradientParityθ₀` is level 8's. Level 8 has the same parities in `θ` for the tables that are
not weighted (`DecayingCoefficients.gradientTrig_parityAtθ_zero`,
`gradientTrig_parityAtθ_pi_div_two`, `Profile/FiniteRank/GradientMesh.lean`).
`Exact/Trial/GramRules.lean` integrates the squares.

## What stays open

The parities about `θ = π/2` are stated for fields even in `z` only. For fields odd in `z` the
same proof would give level 8's `gradientParityθπ`; that statement is not in the tree.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2

variable {Mβ Mθ Nβ Nθ : ℕ} {R : Type} [Field R]

/-- The weighted frame matrix `(sin β / cos² β) ⟪e_i, (Du) e_j⟫` of the velocity derivative:
`gradient` with the factor `cos² β` of each entry replaced by `sin β`. -/
def weightedGradient (s : R) (U : Fin 3 → TrigPoly2 Mβ Mθ R) :
    Fin 3 → Fin 3 → TrigPoly2 Nβ Nθ R :=
  ![![(1 / s) • (sinβ.mul (cosβ.mul (U 0).dβ - sinβ.mul (U 0))).resize,
      (1 / s) • (sinβ.mul ((divSinβ (U 0)).dθ - divSinβ (U 1))).resize,
      -(1 / s) • (sinβ.mul (divSinβ (U 2))).resize],
    ![(1 / s) • (sinβ.mul (cosβ.mul (U 1).dβ - sinβ.mul (U 1))).resize,
      (1 / s) • (sinβ.mul ((divSinβ (U 1)).dθ + divSinβ (U 0))).resize,
      -(1 / s) • (sinβ.mul (cosθ.mul (swirlDivSinβθ U))).resize],
    ![(1 / s) • (sinβ.mul (cosβ.mul (U 2).dβ - sinβ.mul (U 2))).resize,
      (1 / s) • (sinβ.mul (divSinβ (U 2)).dθ).resize,
      (1 / s) • ((sinβ.mul (divSinβ (U 0))).resize +
        (sinβ.mul (cosθ.mul (polarDivSinβθ U))).resize)]]

/-- The weighted derivative table is `sin β / cos² β` times `gradient`, where `cos β ≠ 0`. -/
theorem eval_weightedGradient (s : ℝ) (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) {β : ℝ}
    (hc : Real.cos β ≠ 0) (θ : ℝ) (h₁ : Mβ + 3 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ) (i j : Fin 3) :
    (weightedGradient s U i j : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      Real.sin β / Real.cos β ^ 2 * (gradient s U i j : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  -- The proof of `eval_weightedOriginGradient`, with `eval_add` for the entry `(2, 2)`.
  fin_cases i <;> fin_cases j <;>
    simp only [weightedGradient, gradient, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp (disch := omega) only [eval_smul, eval_sub, eval_add, eval_resize, eval_mul,
      eval_sinβ, eval_cosβ, eval_cosθ, Algebra.algebraMap_self, RingHom.id_apply] <;>
    field_simp

namespace Supported

variable {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ}

/-- For supported tables that are odd about an end `a` of the quarter period, `a = 0` or
`a = π/2`, every weighted gradient entry is odd about `a`. At both ends `sin β` and `cos β` have
opposite parities, so each entry is `sin β` times a table of the parity of `cos β`, or a velocity
table itself. -/
theorem weightedGradient_parityAtβ_end (hU : Supported U) (s : ℝ) {a : ℝ}
    (ha : a = 0 ∨ a = Real.pi / 2) (h0 : ParityAtβ a false (U 0))
    (h1 : ParityAtβ a false (U 1)) (h2 : ParityAtβ a false (U 2)) (h₁ : Mβ + 3 ≤ Nβ)
    (h₂ : Mθ + 1 ≤ Nθ) (i j : Fin 3) :
    ParityAtβ a false (weightedGradient s U i j : TrigPoly2 Nβ Nθ ℝ) := by
  have s0 := hU.coeff_cos_β 0
  have s1 := hU.coeff_cos_β 1
  have s2 := hU.coeff_cos_β 2
  have u1 := hU.divSinβ_polar_coeff_cos_θ
  have u2 := hU.divSinβ_swirl_coeff_cos_θ
  rcases ha with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    simp only [weightedGradient, polarDivSinβθ, swirlDivSinβθ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    trig_parity

/-- For supported tables that are odd about `β = 0`, every weighted gradient entry is odd about
`β = 0`. -/
theorem weightedGradient_parityAtβ_zero (hU : Supported U) (s : ℝ)
    (h0 : ParityAtβ 0 false (U 0)) (h1 : ParityAtβ 0 false (U 1))
    (h2 : ParityAtβ 0 false (U 2)) (h₁ : Mβ + 3 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ) (i j : Fin 3) :
    ParityAtβ 0 false (weightedGradient s U i j : TrigPoly2 Nβ Nθ ℝ) :=
  hU.weightedGradient_parityAtβ_end s (Or.inl rfl) h0 h1 h2 h₁ h₂ i j

/-- For supported tables that are odd about `β = π/2`, every weighted gradient entry is odd about
`β = π/2`. -/
theorem weightedGradient_parityAtβ_pi_div_two (hU : Supported U) (s : ℝ)
    (h0 : ParityAtβ (Real.pi / 2) false (U 0)) (h1 : ParityAtβ (Real.pi / 2) false (U 1))
    (h2 : ParityAtβ (Real.pi / 2) false (U 2)) (h₁ : Mβ + 3 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ)
    (i j : Fin 3) :
    ParityAtβ (Real.pi / 2) false (weightedGradient s U i j : TrigPoly2 Nβ Nθ ℝ) :=
  hU.weightedGradient_parityAtβ_end s (Or.inr rfl) h0 h1 h2 h₁ h₂ i j

end Supported

end NavierStokes.SpectralProfile.CompactifiedTrig

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical Set
open NavierStokes.SpectralProfile.CompactifiedTrig (Supported gradient weightedGradient
  eval_weightedGradient polarDivSinβθ swirlDivSinβθ)
open scoped RealInnerProductSpace

/-- The parities in `θ` about `π/2` of the frame matrix of the derivative of an axisymmetric
velocity that is even in `z`. They are the opposites of `gradientParityθπ`. -/
def evenGradientParityθπ : Fin 3 → Fin 3 → Bool :=
  ![![true, false, true], ![false, true, false], ![true, false, true]]

end NavierStokes.Nonuniqueness.FiniteRank

namespace NavierStokes.SpectralProfile.CompactifiedTrig.Supported

open PDE.Analysis PDE.Analysis.TrigPoly2
open NavierStokes.Nonuniqueness.FiniteRank (gradientParityθ₀ evenGradientParityθπ)

variable {Mβ Mθ Nβ Nθ : ℕ} {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ}

/-- For supported tables with the parities about `θ = 0` of an axisymmetric velocity (radial
even, polar and swirl odd), the weighted gradient has the parities `gradientParityθ₀`. -/
theorem weightedGradient_parityAtθ_zero (hU : Supported U) (s : ℝ)
    (h0 : ParityAtθ 0 true (U 0)) (h1 : ParityAtθ 0 false (U 1)) (h2 : ParityAtθ 0 false (U 2))
    (h₁ : Mβ + 3 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ) (i j : Fin 3) :
    ParityAtθ 0 (gradientParityθ₀ i j) (weightedGradient s U i j : TrigPoly2 Nβ Nθ ℝ) := by
  have s0 := hU.coeff_cos_β 0
  have s1 := hU.coeff_cos_β 1
  have s2 := hU.coeff_cos_β 2
  have u1 := hU.divSinβ_polar_coeff_cos_θ
  have u2 := hU.divSinβ_swirl_coeff_cos_θ
  -- A `θ`-derivative changes the parity. Under a sum the tactic would leave the changed sign
  -- unevaluated, so the two derivatives enter as tables of known parity, as in level 8's
  -- `DecayingCoefficients.gradientTrig_parityAtθ_zero`.
  have a0 : ParityAtθ 0 false (divSinβ (U 0)).dθ := by trig_parity
  have a1 : ParityAtθ 0 true (divSinβ (U 1)).dθ := by trig_parity
  fin_cases i <;> fin_cases j <;>
    simp only [weightedGradient, polarDivSinβθ, swirlDivSinβθ, gradientParityθ₀,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals
    set A0 := (divSinβ (U 0)).dθ
    set A1 := (divSinβ (U 1)).dθ
    trig_parity

/-- For supported tables with the parities about `θ = π/2` of an axisymmetric velocity even in
`z` (radial and swirl even, polar odd), the weighted gradient has the parities
`evenGradientParityθπ`. -/
theorem weightedGradient_parityAtθ_pi_div_two (hU : Supported U) (s : ℝ)
    (h0 : ParityAtθ (Real.pi / 2) true (U 0)) (h1 : ParityAtθ (Real.pi / 2) false (U 1))
    (h2 : ParityAtθ (Real.pi / 2) true (U 2)) (h₁ : Mβ + 3 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ)
    (i j : Fin 3) :
    ParityAtθ (Real.pi / 2) (evenGradientParityθπ i j)
      (weightedGradient s U i j : TrigPoly2 Nβ Nθ ℝ) := by
  have s0 := hU.coeff_cos_β 0
  have s1 := hU.coeff_cos_β 1
  have s2 := hU.coeff_cos_β 2
  have u1 := hU.divSinβ_polar_coeff_cos_θ
  have u2 := hU.divSinβ_swirl_coeff_cos_θ
  -- As above: the two `θ`-derivatives enter as tables of known parity.
  have a0 : ParityAtθ (Real.pi / 2) false (divSinβ (U 0)).dθ := by trig_parity
  have a1 : ParityAtθ (Real.pi / 2) true (divSinβ (U 1)).dθ := by trig_parity
  fin_cases i <;> fin_cases j <;>
    simp only [weightedGradient, polarDivSinβθ, swirlDivSinβθ, evenGradientParityθπ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals
    set A0 := (divSinβ (U 0)).dθ
    set A1 := (divSinβ (U 1)).dθ
    trig_parity

end NavierStokes.SpectralProfile.CompactifiedTrig.Supported

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical Set
open NavierStokes.SpectralProfile.CompactifiedTrig (Supported gradient weightedGradient
  eval_weightedGradient)
open scoped RealInnerProductSpace

namespace DecayingCoefficients

variable {M L : ℕ} (B : DecayingCoefficients M L)

/-- The weighted derivative tables `(sin β / cos² β) ⟪e_i, (Dφ) e_j⟫` of a decaying field, in the
frame order radial, polar, azimuthal. -/
def weightedGradientTrig (i j : Fin 3) : TrigPoly2 (2 * M + 5) (2 * L + 1) ℝ :=
  weightedGradient B.scale B.velocityTrig i j

variable {β θ : ℝ}

/-- Where `cos β ≠ 0`, the weighted derivative tables are `sin β / cos² β` times the gradient
tables. -/
theorem eval_weightedGradientTrig_eq_mul (hc : Real.cos β ≠ 0) (θ : ℝ) (i j : Fin 3) :
    (B.weightedGradientTrig i j).eval β θ =
      Real.sin β / Real.cos β ^ 2 * (B.gradientTrig i j).eval β θ :=
  eval_weightedGradient (Nβ := 2 * M + 5) (Nθ := 2 * L + 1) B.scale B.velocityTrig hc θ
    (by omega) (by omega) i j

/-- **The weighted frame matrix of the derivative of a decaying field is the weighted derivative
table**, at every point of compactified radius `β ∈ (0, π/2)` and polar angle `θ ∈ (0, π)`. -/
theorem inner_frame_fderiv_weighted (hs : 0 < B.scale) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (i j : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ i,
      fderiv ℝ B.cartesianVelocity (point (B.scale * Real.tan β) θ φ) (frame θ φ j)⟫ =
        (B.weightedGradientTrig i j).eval β θ := by
  have hc : Real.cos β ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩).ne'
  rw [B.inner_frame_fderiv_cartesianVelocity_point hs hβ hθ φ i j]
  exact (B.eval_weightedGradientTrig_eq_mul hc θ i j).symm

/-- Every weighted gradient entry of a decaying field is odd about `β = 0`. -/
theorem weightedGradientTrig_parityAtβ_zero (i j : Fin 3) :
    ParityAtβ 0 false (B.weightedGradientTrig i j) :=
  B.velocityTrig_supported.weightedGradient_parityAtβ_zero B.scale
    (B.velocityTrig_parityAtβ_zero 0) (B.velocityTrig_parityAtβ_zero 1)
    (B.velocityTrig_parityAtβ_zero 2) (by omega) (by omega) i j

/-- Every weighted gradient entry of a decaying field is odd about `β = π/2`. -/
theorem weightedGradientTrig_parityAtβ_pi_div_two (i j : Fin 3) :
    ParityAtβ (Real.pi / 2) false (B.weightedGradientTrig i j) :=
  B.velocityTrig_supported.weightedGradient_parityAtβ_pi_div_two B.scale
    (B.velocityTrig_parityAtβ_pi_div_two 0) (B.velocityTrig_parityAtβ_pi_div_two 1)
    (B.velocityTrig_parityAtβ_pi_div_two 2) (by omega) (by omega) i j

/-- The weighted gradient of a decaying field has the parities `gradientParityθ₀` about
`θ = 0`. -/
theorem weightedGradientTrig_parityAtθ_zero (i j : Fin 3) :
    ParityAtθ 0 (gradientParityθ₀ i j) (B.weightedGradientTrig i j) :=
  B.velocityTrig_supported.weightedGradient_parityAtθ_zero B.scale
    (B.velocityTrig_parityAtθ_zero 0) (B.velocityTrig_parityAtθ_zero 1)
    (B.velocityTrig_parityAtθ_zero 2) (by omega) (by omega) i j

/-- The weighted gradient of a decaying field has the parities `evenGradientParityθπ` about
`θ = π/2`. -/
theorem weightedGradientTrig_parityAtθ_pi_div_two (i j : Fin 3) :
    ParityAtθ (Real.pi / 2) (evenGradientParityθπ i j) (B.weightedGradientTrig i j) :=
  B.velocityTrig_supported.weightedGradient_parityAtθ_pi_div_two B.scale
    (B.velocityTrig_parityAtθ_pi_div_two 0) (B.velocityTrig_parityAtθ_pi_div_two 1)
    (B.velocityTrig_parityAtθ_pi_div_two 2) (by omega) (by omega) i j

/-- The weighted gradient tables of a decaying field vanish at `β = 0`. -/
theorem eval_weightedGradientTrig_zero (θ : ℝ) (i j : Fin 3) :
    (B.weightedGradientTrig i j).eval 0 θ = 0 :=
  eval_zero_of_parityAtβ_zero_false (B.weightedGradientTrig_parityAtβ_zero i j) θ

/-- The weighted gradient tables of a decaying field vanish at `β = π/2`. -/
theorem eval_weightedGradientTrig_pi_div_two (θ : ℝ) (i j : Fin 3) :
    (B.weightedGradientTrig i j).eval (Real.pi / 2) θ = 0 :=
  eval_pi_div_two_of_parityAtβ_pi_div_two_false
    (B.weightedGradientTrig_parityAtβ_pi_div_two i j) θ

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
