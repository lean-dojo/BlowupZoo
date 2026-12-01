/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalMaterialCoefficientBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.CoefficientTimeProduct

/-!
# Time derivatives of a field read along the flow

The time derivatives of `f ∘ X` at a fixed label, for the flow `X` of a smooth periodic velocity
`U`, are material derivatives of `f`. `TorusEuler.exists_terminalMaterialPullbackCost`: if `U` and
`f` satisfy `TerminalMixedJetBound 0 T q 1 D` with the amplitudes `Aᵤ` and `A`, and
`|Dʲ X| ≤ Cₓ j * D^(5j)`, then `f ∘ X` satisfies it with the slope `6` and the amplitude
`A (1 + D Aᵤ)^q`. The amplitude depends on the time order and not on the number of label
derivatives. `Euler.Torus.Terminal.FlowTimeCoefficients` and
`Euler.Torus.Terminal.StageCoefficientBounds` apply it.

## Motivation

The coefficient `M = (∇U) ∘ X` of a step and the residual of the parent in labels, `R_U ∘ X`,
are Eulerian fields read along the flow of the parent. Section 2 of the auxiliary note bounds
their time derivatives at a fixed label, in the paragraph on the time derivatives of the
coefficients: `∂ₜˡ (f ∘ X) = (Dₜˡ f) ∘ X` with `Dₜ = ∂ₜ + U·∇`, the material derivatives are
bounded by powers of the frequency of the parent, and the composition estimate (5.7) of the
paper passes the bound to labels at every order. Do the time derivatives of `f ∘ X` satisfy a
bound whose amplitude depends on the time order only? This module proves it, in the form of
`TerminalMixedJetBound`. It gives the bound for `M` and the bound (2.2) of the note for the
residual, in the proof of the auxiliary theorem on terminal smoothness.

## The idea

One material derivative of a field uses one time order and multiplies the amplitude by
`1 + D^p A_U`, where `A_U` is the amplitude of the velocity: the time derivative keeps the
amplitude and the advection term `(U·∇) f` costs one space derivative and one factor of the
velocity. Iterating `j` times gives the amplitude `A (1 + D^p A_U)^j`, with constants that
depend on `j` and on the orders. The time derivative of order `i` of `f ∘ X` at a fixed label
is the material derivative of order `i` of `f`, evaluated on the flow. Its label derivatives
are those of a composition with the flow map, and the bound for compositions costs `D⁶` for
each label derivative when the flow has label derivatives of size `D^(5j)` and the field has
space derivatives of size `D^j`. The amplitude is not affected, so its exponent depends on the
time order `q` and not on the number of label derivatives.

## Main results

* **lemma** `TorusEuler.exists_terminalMaterialIterateCost`: for all `j` and `q` there are
  constants such that, if a smooth velocity `U` and a smooth field `f` on a slab satisfy bounds
  of time order `q + j` with the same `D` and slope `p` and the amplitudes `A_U` and `A`, then
  the material derivative of order `j` of `f` satisfies the bound of time order `q` with the
  amplitude `A (1 + D^p A_U)^j`.
* **all** `TorusEuler.exists_terminalMaterialPullbackCost`: for every `q` there are constants
  such that, for every flow `X` on `[0, T]` of a velocity `U` that is smooth on the slab and
  periodic, with label derivatives of order `j ≥ 1` of the flow at most `Cₓ j * D^(5j)`,
  `D ≥ 1`: if `U` and a smooth field `f` satisfy bounds of time order `q` with slope `1` and
  the amplitudes `A_U` and `A`, then `(t, x) ↦ f(t, X(t, x))` satisfies
  `TerminalMixedJetBound 0 T q 6 D (A (1 + D A_U)^q)`.

## Relations

The step of the iteration is `TerminalMixedJetBound.materialStep`
(`Euler.Torus.Terminal.CoefficientTimeProduct`). The identity between time derivatives along the
flow and material derivatives is `IsLabelFlowOn.terminal_iteratedDerivWithin_pullback`
(`Euler.Torus.Terminal.MaterialDerivative`), and the bound for compositions is
`TorusEuler.norm_iteratedFDeriv_parentComposition_le` (`Euler.Torus.Flow.CoframeDerivativeBounds`).
The second theorem is used in `TorusEuler.exists_terminalFlowLinearJetBounds` for `f = ∇U` and
in `Euler.Torus.Terminal.StageCoefficientBounds` for the residual of a stage.

## What stays open

The bounds for the velocity, for the field and for the label derivatives of the flow are
hypotheses. For a stage they come from `Euler.Torus.Terminal.ParentTime` and from the bounds
for the flow of the main theorem. The constants are not computed, and the slope `6` is not
sharp.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The amplitude of `j` material derivatives is bounded by a degree-`j`
polynomial built from the parent velocity amplitude and the derivative scale. Precisely: for
nonnegative sequences `Cᵤ`, `C₀` and all `j`, `q` there are constants `C n ≥ 0` such that, for
every velocity `U` and field `f` that are smooth on a slab `[a, b] × ℝ³`, `a < b`: if `U`
satisfies `TerminalMixedJetBound a b (q + j) p D Aᵤ Cᵤ` and `f` satisfies
`TerminalMixedJetBound a b (q + j) p D A C₀`, with `D, A, Aᵤ ≥ 0`, then the material derivative
of order `j` of `f`, `terminalMaterialIterate a b U j f`, satisfies
`TerminalMixedJetBound a b q p D (A * (1 + D ^ p * Aᵤ) ^ j) C`. So each material derivative uses
one time order and costs one factor `1 + D ^ p * Aᵤ`, and the constants do not depend on the
fields. The bound for a field read along the flow follows from it. The proof is an induction on
`j` with `TerminalMixedJetBound.materialStep`. -/
theorem exists_terminalMaterialIterateCost (Cᵤ C₀ : ℕ → ℝ)
    (hCᵤ : ∀ n, 0 ≤ Cᵤ n) (hC₀ : ∀ n, 0 ≤ C₀ n) (j q : ℕ) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ {a b D A Aᵤ : ℝ} {p : ℕ}
      {U : Velocity} {f : ℝ → Vec3 → E}, a < b →
      0 ≤ D → 0 ≤ A → 0 ≤ Aᵤ →
      ContDiffOn ℝ ∞ (Function.uncurry U) (Icc a b ×ˢ (univ : Set Vec3)) →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ (univ : Set Vec3)) →
      TerminalMixedJetBound a b (q+j) p D Aᵤ Cᵤ U →
      TerminalMixedJetBound a b (q+j) p D A C₀ f →
      TerminalMixedJetBound a b q p D (A * (1 + D ^ p * Aᵤ) ^ j) C
        (terminalMaterialIterate a b U j f) := by
  induction j generalizing q with
  | zero =>
    refine ⟨C₀, hC₀, ?_⟩
    intro a b D A Aᵤ p U f _ _ _ _ _ _ _ hf
    simpa only [Nat.add_zero, pow_zero, mul_one, terminalMaterialIterate_zero] using hf
  | succ j ih =>
    obtain ⟨C, hC, hB⟩ := ih (q+1)
    let B : (Vec3 →L[ℝ] E) →L[ℝ] Vec3 →L[ℝ] E := (ContinuousLinearMap.apply ℝ E).flip
    let Cnew (n : ℕ) := C n + terminalMixedProductCost q B (fun k => C (k+1)) Cᵤ n
    have hCnew (n : ℕ) : 0 ≤ Cnew n :=
      add_nonneg (hC n) (terminalMixedProductCost_nonneg q B (fun k => hC (k+1)) hCᵤ n)
    refine ⟨Cnew, hCnew, ?_⟩
    intro a b D A Aᵤ p U f hab hD hA hAᵤ hUreg hfreg hU hf
    have hq : q + 1 + j = q + (j + 1) := by omega
    have hprev := hB hab hD hA hAᵤ hUreg hfreg (hq.symm ▸ hU) (hq.symm ▸ hf)
    have hPrevReg := terminal_contDiffOn_materialIterate hab hUreg hfreg j
    have hAmp : 0 ≤ A * (1 + D ^ p * Aᵤ) ^ j := by positivity
    simpa only [Cnew, B, terminalMaterialIterate_succ, pow_succ, mul_assoc] using
      hprev.materialStep hab hD hAmp hAᵤ hC hCᵤ
        (hU.mono_order (by omega : q ≤ q + (j + 1))) hPrevReg hUreg

private theorem le_orderCap (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n) {n j : ℕ} (hj : j ≤ n) :
    C j ≤ 1 + ∑ r ∈ Finset.range (n + 1), C r :=
  (Finset.single_le_sum (fun r _ => hC r) (Finset.mem_range.2 (Nat.lt_succ_iff.2 hj))).trans
    (le_add_of_nonneg_left zero_le_one)

set_option maxHeartbeats 1000000 in
/-- The label pullback of a smooth parent quantity inherits every controlled
time jet. The spatial derivative slope is six and does not depend on the
number of time derivatives. Precisely: for nonnegative sequences `Cᵤ`, `C₀`, `Cₓ` and every `q`
there are constants `C n ≥ 0` such that the following holds for every flow `X` on `[0, T]`,
`T > 0`, of a velocity `U` that is smooth on the slab and periodic, every smooth field `f`, and
`D ≥ 1`, `A, Aᵤ ≥ 0`. If `U` satisfies `TerminalMixedJetBound 0 T q 1 D Aᵤ Cᵤ`, `f` satisfies
`TerminalMixedJetBound 0 T q 1 D A C₀`, and the label derivatives of order `j ≥ 1` of the flow
map `X 0 t` are at most `Cₓ j * D ^ (5 * j)`, then the field read along the flow,
`(t, x) ↦ f t (X 0 t x)`, satisfies `TerminalMixedJetBound 0 T q 6 D (A * (1 + D * Aᵤ) ^ q) C`.
The amplitude depends on the time order `q` and not on the number of label derivatives. This
is the form of the composition estimate (5.7) of the paper for time derivatives, and it bounds
`(∇U) ∘ X` and the residual of the parent in labels.

The proof writes the time derivative of order `i` of `f ∘ X` as the material derivative of
order `i` of `f` on the flow, bounds the material derivative by
`exists_terminalMaterialIterateCost`, and applies the bound for compositions with the flow
map. -/
theorem exists_terminalMaterialPullbackCost (Cᵤ C₀ Cₓ : ℕ → ℝ)
    (hCᵤ : ∀ n, 0 ≤ Cᵤ n) (hC₀ : ∀ n, 0 ≤ C₀ n) (hCₓ : ∀ n, 0 ≤ Cₓ n) (q : ℕ) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ {T D A Aᵤ : ℝ}
      {U : Velocity} {X : ℝ → Velocity} {f : ℝ → Vec3 → E}, 0 < T →
      1 ≤ D → 0 ≤ A → 0 ≤ Aᵤ → IsLabelFlowOn U X (Icc 0 T) →
      ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)) →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 T ×ˢ (univ : Set Vec3)) →
      (∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t)) →
      TerminalMixedJetBound 0 T q 1 D Aᵤ Cᵤ U →
      TerminalMixedJetBound 0 T q 1 D A C₀ f →
      (∀ j, 1 ≤ j → ∀ t ∈ Icc 0 T, ∀ x,
        ‖iteratedFDeriv ℝ j (X 0 t) x‖ ≤ Cₓ j * D ^ (5 * j)) →
      TerminalMixedJetBound 0 T q 6 D (A * (1 + D * Aᵤ) ^ q) C
        (fun t x => f t (X 0 t x)) := by
  -- constants for the material derivatives of every order `i`, and the constants of the result
  have hAll (i : ℕ) := exists_terminalMaterialIterateCost (E := E) Cᵤ C₀ hCᵤ hC₀ i 0
  choose L hL hBound using hAll
  let Cflow (n : ℕ) := 1 + ∑ j ∈ Finset.range (n + 1), Cₓ j
  let Cout (n : ℕ) := 1 + ∑ i ∈ Finset.range (q+1), ∑ j ∈ Finset.range (n+1), L i j
  let C (n : ℕ) := (n.factorial : ℝ) * Cout n * Cflow n ^ n
  have hFlow (n : ℕ) : 1 ≤ Cflow n := one_le_finsetJetConstant Cₓ hCₓ n
  have hOut (n : ℕ) : 1 ≤ Cout n := one_le_finsetJetConstant
    (fun i => ∑ j ∈ Finset.range (n+1), L i j) (fun i => Finset.sum_nonneg fun j _ => hL i j) q
  have hC (n : ℕ) : 0 ≤ C n := mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hOut n)))
    (pow_nonneg (zero_le_one.trans (hFlow n)) _)
  refine ⟨C, hC, ?_⟩
  intro T D A Aᵤ U X f hT hD hA hAᵤ hX hUreg hfreg hper hU hf hXjets
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hG : 1 ≤ 1 + D * Aᵤ := le_add_of_nonneg_right (mul_nonneg hD₀ hAᵤ)
  have ht₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  intro i hi n t ht x
  let g := terminalMaterialIterate 0 T U i f
  have hg : ContDiffOn ℝ ∞ (Function.uncurry g) (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    terminal_contDiffOn_materialIterate hT hUreg hfreg i
  -- the time derivative of order `i` along the flow is the material derivative on the flow
  have heq : slabTimeJet 0 T i (fun r y => f r (X 0 r y)) t = g t ∘ X 0 t :=
    funext (hX.terminal_iteratedDerivWithin_pullback hT hUreg hfreg ht₀ i ht)
  rw [heq]
  -- the space derivatives of the material derivative
  have hgin := hBound i hT hD₀ hA hAᵤ hUreg hfreg
    (hU.mono_order (by simpa using hi)) (hf.mono_order (by simpa using hi))
  have hg₀ : ∀ j y, ‖iteratedFDeriv ℝ j (g t) y‖ ≤ L i j * (A * (1 + D * Aᵤ)^i) * D^j := by
    intro j y
    simpa only [slabTimeJet_zero, pow_one, one_mul] using hgin 0 le_rfl j t ht y
  have hCout (j : ℕ) (hj : j ≤ n) : L i j ≤ Cout n := by
    refine (Finset.single_le_sum (fun r _ => hL i r) (Finset.mem_range.2 (Nat.lt_succ_iff.2 hj))).trans ?_
    exact le_orderCap (fun k => ∑ r ∈ Finset.range (n+1), L k r)
      (fun k => Finset.sum_nonneg fun r _ => hL k r) hi
  have hgCap (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j (g t) (X 0 t x)‖ ≤ Cout n * (A * (1 + D * Aᵤ)^q) * D^j := by
    exact (hg₀ j _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (hCout j hj) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG hi) hA)
        (by positivity) (zero_le_one.trans (hOut n))) (pow_nonneg hD₀ _))
  have hXreg := contDiff_spatialSlice (hX.contDiffOn_forwardLabelFlow hT hUreg hper) ht
  -- the label derivatives of the composition with the flow map
  exact norm_iteratedFDeriv_parentComposition_le
    ((contDiff_spatialSlice hg ht).of_le (by simp)) (hXreg.of_le (by simp)) x hD (hFlow n)
    (zero_le_one.trans (hOut n)) (by positivity)
    (fun j hj hjn => (hXjets j hj t ht x).trans
      (mul_le_mul_of_nonneg_right (le_orderCap Cₓ hCₓ hjn) (pow_nonneg hD₀ _))) hgCap

end

end TorusEuler
