/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalHalfHolderTimeProduct.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.MeanTimeCalculus

/-!
# The Leibniz rule in time for a matrix field times a vector field in the Hölder space

The time derivative of order `n` of the product `K v` of a matrix field and a vector field, both
smooth curves in time with values in half-Hölder spaces, is
`Σ_{i ≤ n} (n choose i) (∂ₜⁱ K) (∂ₜⁿ⁻ⁱ v)`. `TorusEuler.terminalTimeJet_coefficientMul` proves this
on `[0, T]`, `T > 0`, with derivatives taken within the interval, so the rule holds at the two ends
too. `Euler.Torus.Terminal.MeanTimeBounds` uses it to bound the time derivatives of the mean
correction.

## Motivation

Section 2 of the auxiliary note differentiates the mean equation in time. The equation contains
the products `K v` and `𝒟 v` of a matrix field of the labels with the label velocity `v`, where
both factors are curves in time with values in the space `C^{0,1/2}` of the torus of labels. What
is the time derivative of order `n` of such a product? This module proves the Leibniz rule for
it. The rule is used to bound the time derivatives of the mean correction by its source, the
inequality (2.3) of the note, in the proof of the auxiliary theorem on terminal smoothness.

## The idea

Multiplication by a half-Hölder matrix field is a bounded operator on half-Hölder vector fields,
and the product is the pointwise product at each label. Evaluation at a label is a bounded
linear functional, so it commutes with time derivatives. At a fixed label the product is a
curve of matrices applied to a curve of vectors, for which the Leibniz rule is known. Since two
half-Hölder fields with the same values at all labels are equal, the rule holds in the Hölder
space. All derivatives are taken within the closed interval `[0, T]`, so the rule holds at the
two ends too.

## Main results

* **lemma** `TorusEuler.terminalTimeJet_coefficientMul`: let `T > 0` and let `K(t)`, a matrix
  field, and `v(t)`, a vector field, be smooth curves on `[0, T]` with values in the half-Hölder
  spaces of the torus of labels. Then for every `n` and every `t ∈ [0, T]`,
  `∂ₜⁿ (K v) = Σ_{i ≤ n} (n choose i) (∂ₜⁱ K) (∂ₜⁿ⁻ⁱ v)`.

## Relations

The rule at a fixed label is `TorusEuler.terminalIteratedDerivWithin_clm_apply`, and the
commutation with evaluation is `TorusEuler.terminalIteratedDerivWithin_clm`, both from
`Euler.Torus.Terminal.MeanTimeCalculus`, where `TorusEuler.terminalTimeJet` is defined. The
multiplication is `HalfHolder.coefficientMul` (`Euler.Torus.Endpoint.CoefficientCompatibility`).
The lemma is used in `Euler.Torus.Terminal.MeanTimeBounds`.

## What stays open

Nothing of interest: the statement is an identity. The smoothness in time of the two curves is
a hypothesis. `TorusEuler.terminalMeanProductWords_timeJet_bound`, which applies the lemma,
assumes it too, and it is supplied for the coefficients and the mean of a step in the later
modules on the mean correction.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler

noncomputable section

local notation "Labels" => UnitAddTorus (Fin 3)
local notation "W" => HalfHolder Labels Vec3
local notation "K½" => HalfHolder Labels (Vec3 →L[ℝ] Vec3)
local notation "Time(" T ")" => Icc (0 : ℝ) T

private theorem terminalTimeJet_halfHolder_eval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Time(T)) (a : Labels)
    {f : ℝ → HalfHolder Labels E} (hf : ContDiffOn ℝ ∞ f Time(T)) (n : ℕ) :
    terminalTimeJet T n (fun r => HalfHolder.eval a (f r)) t =
      HalfHolder.eval a (terminalTimeJet T n f t) :=
  terminalIteratedDerivWithin_clm (uniqueDiffOn_Icc hT) (HalfHolder.eval a) hf n ht

/-- The within-slab time jets of the actual half-Hölder multiplication
satisfy Leibniz's rule, including the two endpoint times. Let `T > 0`, and let `K` and `v` be
smooth curves on `[0, T]` with values in the half-Hölder matrix fields and vector fields on the
torus of labels. Then at every `t ∈ [0, T]` the derivative of order `n` within `[0, T]` of
`r ↦ (K r).coefficientMul (v r)` is the sum over `i ≤ n` of `n choose i` times the derivative of
order `i` of `K` multiplied with the derivative of order `n - i` of `v`. The time derivatives of
the differentiated mean equation are expanded with it
(`Euler.Torus.Terminal.MeanTimeBounds`). The proof evaluates both sides at a label, where the
rule is `terminalIteratedDerivWithin_clm_apply`, and uses that evaluation at a label commutes
with time derivatives. -/
theorem terminalTimeJet_coefficientMul {T : ℝ} (hT : 0 < T)
    {K : ℝ → K½} {v : ℝ → W}
    (hK : ContDiffOn ℝ ∞ K Time(T)) (hv : ContDiffOn ℝ ∞ v Time(T))
    (n : ℕ) (t : ℝ) (ht : t ∈ Time(T)) :
    terminalTimeJet T n (fun r => (K r).coefficientMul (v r)) t =
      ∑ i ∈ Finset.range (n + 1), n.choose i •
        (terminalTimeJet T i K t).coefficientMul (terminalTimeJet T (n - i) v t) := by
  apply HalfHolder.ext
  intro a
  let C (r : ℝ) : Vec3 →L[ℝ] Vec3 := HalfHolder.eval a (K r)
  let u (r : ℝ) : Vec3 := HalfHolder.eval a (v r)
  have hC : ContDiffOn ℝ ∞ C Time(T) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := K½) (F := Vec3 →L[ℝ] Vec3)
      (HalfHolder.eval a)).comp_contDiffOn hK
  have hu : ContDiffOn ℝ ∞ u Time(T) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := W) (F := Vec3)
      (HalfHolder.eval a)).comp_contDiffOn hv
  have hp : ContDiffOn ℝ ∞ (fun r => (K r).coefficientMul (v r)) Time(T) :=
    (HalfHolder.contDiffOn_coefficientMul hK).clm_apply hv
  calc
    _ = terminalTimeJet T n (fun r => C r (u r)) t := by
      rw [← terminalTimeJet_halfHolder_eval hT ht a hp n]
      simp only [HalfHolder.eval_coefficientMul, C, u]
    _ = ∑ i ∈ Finset.range (n + 1), n.choose i •
        terminalTimeJet T i C t (terminalTimeJet T (n - i) u t) :=
      terminalIteratedDerivWithin_clm_apply (uniqueDiffOn_Icc hT) hC hu n ht
    _ = _ := by
      simp only [map_sum, map_nsmul, HalfHolder.eval_coefficientMul, C, u,
        terminalTimeJet_halfHolder_eval hT ht a hK, terminalTimeJet_halfHolder_eval hT ht a hv]

end

end TorusEuler
