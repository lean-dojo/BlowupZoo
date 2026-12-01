/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalReciprocalTimeBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.CoefficientTimeProduct

/-!
# Time derivatives of a reciprocal, and of `λ² / |κ|²`

The reciprocal `g = 1/f` of a scalar field without zeros satisfies `∂ₜg = -(∂ₜf) g²`, which bounds
its time derivatives by induction. `TorusEuler.terminalMixedJetBound_of_reciprocal`: if `f`
satisfies `TerminalMixedJetBound` at the time order `q` with size `A`, and `1/f` at the order zero
with size `B`, then `1/f` satisfies it at the order `q` with size
`terminalReciprocalTimeAmplitude A B q`. The sizes are `W₀ = B`, `W_{q+1} = W_q + A W_q²`, and the
slope is unchanged. `TorusEuler.terminalMixedJetBound_inv_norm_sq` is the case `f = |κ|²`, which
`Euler.Torus.Terminal.StageCoefficientBounds` applies to the wave vector.

## Motivation

One of the coefficients of a step whose time derivatives Section 2 of the auxiliary note on
terminal smoothness bounds is the reciprocal `λ² / |κ|²` of the squared normalized wave vector.
The note obtains its time derivatives from the differentiated inverse identities of reciprocal
coefficients. Suppose that a scalar field `f` without zeros and its time derivatives through
the order `q` obey bounds with a fixed cost per spatial derivative, and that `1 / f` obeys such
a bound without time derivatives. Which bound does `1 / f` obey through the time order `q`?
This module proves that the cost per spatial derivative is the same and that the size is given
by a recursion in `q`, a polynomial in the two sizes. It serves the auxiliary theorem on
terminal smoothness.

## The idea

The reciprocal `g = 1 / f` satisfies `∂ₜg = -(∂ₜf) g²`. If `g` is bounded through the time order
`q`, with all spatial derivatives, and `∂ₜf` too, then the product rule, applied twice, bounds
`∂ₜg` through the order `q`, which is `g` through the order `q + 1`. A product of two fields
with the same cost per spatial derivative has that cost again, and its size is the product of
the sizes. So the size `W_q` of the reciprocal satisfies `W_0 = B` and
`W_{q+1} = W_q + A W_q²`, where `A` is the size of `f` and `B` that of `1 / f` at the time order
zero. For `f = |κ|²` the size of `f` is the square of the size of `κ`, by the product rule for
the inner product.

## Main results

* **definition** `TorusEuler.terminalReciprocalTimeAmplitude`: the sizes `W_q` with `W_0 = B` and
  `W_{q+1} = W_q + A * W_q²`.
* **definition** `TorusEuler.terminalReciprocalTimeCost`: the constants at each spatial order
  that go with these sizes, built from the constants of `f` and of `1 / f` by the product rule.
* **lemma** `TorusEuler.terminalMixedJetBound_of_reciprocal`: let `f` be a scalar field that is
  smooth on `[a, b] × ℝ³`, `a < b`, and has no zero there. If `1 / f` satisfies
  `TerminalMixedJetBound` at the time order zero with the size `B` and the constants `C₀`, and `f`
  satisfies it at the time order `q` with the size `A` and the constants `C`, with the same `D`
  and the same slope `p`, then `1 / f` satisfies it at the time order `q` with the size
  `terminalReciprocalTimeAmplitude A B q` and the constants `terminalReciprocalTimeCost C C₀ q`.
* **lemma** `TorusEuler.terminalMixedJetBound_inv_norm_sq`: the same for `1 / |κ|²`, where `κ` is
  a smooth vector field without zeros that satisfies the bound at the time order `q` with the
  size `A`: the size of the reciprocal is `terminalReciprocalTimeAmplitude (A * A) B q`.

## Relations

The bounds are of the form `TorusEuler.TerminalMixedJetBound`
(`Euler.Torus.Terminal.CoefficientTimeBase`): the spatial derivative of order `n` of a time
derivative of order at most `q` is at most `C n * A * D ^ (p * n)`. The product rule is
`TorusEuler.TerminalMixedJetBound.bilinear` with the constants
`TorusEuler.terminalMixedProductCost` (`Euler.Torus.Terminal.CoefficientTimeProduct`). Later use:
`TorusEuler.InductiveEulerStage.OnSlab.exists_terminalStageCoefficientBounds` applies
`terminalMixedJetBound_inv_norm_sq` to the wave vector of a step, and
`TorusEuler.ScheduledEulerConstruction.exists_scheduledReciprocalPower` bounds the size
`terminalReciprocalTimeAmplitude` by a power of the bound of the parent.

## What stays open

The bound for `f` and the bound for `1 / f` at the time order zero are hypotheses; for the wave
vector of a step they are supplied in `Euler.Torus.Terminal.StageCoefficientBounds`. For a
fixed time order the size is a polynomial in `A` and `B`. Its degree doubles with each time
order, and no better growth in `q` is claimed.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

/-- Time differentiation of a reciprocal needs only polynomial growth in the
derivative amplitude and the initial reciprocal amplitude. The sequence is defined by `W 0 = B`
and `W (q + 1) = W q + A * (W q * W q)`: `B` is the size of the reciprocal `1 / f` without time
derivatives, `A` the size of `f` with its time derivatives, and `W q` the size of `1 / f` with
its time derivatives through the order `q` (`terminalMixedJetBound_of_reciprocal`). -/
def terminalReciprocalTimeAmplitude (A B : ℝ) : ℕ → ℝ
  | 0 => B
  | q+1 =>
    let W := terminalReciprocalTimeAmplitude A B q
    W + A * (W * W)

/-- For `A ≥ 0` and `B ≥ 0` every term of the sequence `terminalReciprocalTimeAmplitude A B` is
nonnegative. -/
theorem terminalReciprocalTimeAmplitude_nonneg {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∀ q, 0 ≤ terminalReciprocalTimeAmplitude A B q := by
  intro q
  induction q with
  | zero => exact hB
  | succ q ih => exact add_nonneg ih (mul_nonneg hA (mul_nonneg ih ih))

/-- A spatial order cost for the reciprocal at each bounded time order. The constants at the
time order zero are `C₀`, those of `1 / f` without time derivatives. At the time order `q + 1`
the constant at the spatial order `n` is the one at the time order `q` plus the constant of the
product `(∂ₜf) * (1 / f)²` given by the product rule (`terminalMixedProductCost`), where `C` are
the constants of `f`. They go with the sizes `terminalReciprocalTimeAmplitude` in
`terminalMixedJetBound_of_reciprocal`. -/
def terminalReciprocalTimeCost (C C₀ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => C₀
  | q+1 =>
    let M := terminalReciprocalTimeCost C C₀ q
    let S := terminalMixedProductCost q (ContinuousLinearMap.mul ℝ ℝ) M M
    fun n => M n + terminalMixedProductCost q (-(ContinuousLinearMap.mul ℝ ℝ)) C S n

/-- If the constants `C n` and `C₀ n` are nonnegative, so are the constants
`terminalReciprocalTimeCost C C₀ q n` at every time order `q` and spatial order `n`. -/
theorem terminalReciprocalTimeCost_nonneg {C C₀ : ℕ → ℝ}
    (hC : ∀ n, 0 ≤ C n) (hC₀ : ∀ n, 0 ≤ C₀ n) :
    ∀ q n, 0 ≤ terminalReciprocalTimeCost C C₀ q n := by
  intro q
  induction q with
  | zero => exact hC₀
  | succ q ih =>
    exact fun n => add_nonneg (ih n) (terminalMixedProductCost_nonneg q
      (-(ContinuousLinearMap.mul ℝ ℝ)) hC (terminalMixedProductCost_nonneg q _ ih ih) n)

set_option maxHeartbeats 750000 in
/-- A reciprocal preserves the common spatial slope when the spatial
reciprocal estimates at time order zero and the coefficient time jets
are supplied. In detail: let `f` be a scalar field that is smooth on `[a, b] × ℝ³`, `a < b`, and
has no zero there, and let `D`, `A`, `B`, `C n`, `C₀ n` be nonnegative. Assume that the spatial
derivatives of order `n` of `1 / f` are at most `C₀ n * B * D ^ (p * n)` on the slab, and that
those of the time derivatives of order at most `q` of `f` are at most `C n * A * D ^ (p * n)`.
Then the spatial derivatives of order `n` of the time derivatives of order at most `q` of
`1 / f` are at most `terminalReciprocalTimeCost C C₀ q n` times
`terminalReciprocalTimeAmplitude A B q` times `D ^ (p * n)`. This is the differentiated inverse
identity of Section 2 of the auxiliary note; `terminalMixedJetBound_inv_norm_sq` applies it to
`|κ|²`. The proof is an induction on `q` with the identity `∂ₜ(1 / f) = -(∂ₜf) (1 / f)²` and the
product rule `TerminalMixedJetBound.bilinear`. -/
theorem terminalMixedJetBound_of_reciprocal {a b D A B : ℝ} {p : ℕ} {C C₀ : ℕ → ℝ}
    {f : ℝ → Vec3 → ℝ}
    (hab : a < b) (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : ∀ n, 0 ≤ C n) (hC₀ : ∀ n, 0 ≤ C₀ n)
    (hfreg : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ (univ : Set Vec3)))
    (hnz : ∀ t ∈ Icc a b, ∀ x, f t x ≠ 0)
    (hg₀ : TerminalMixedJetBound a b 0 p D B C₀ (fun t x => (f t x)⁻¹)) (q : ℕ)
    (hf : TerminalMixedJetBound a b q p D A C f) :
    TerminalMixedJetBound a b q p D (terminalReciprocalTimeAmplitude A B q)
      (terminalReciprocalTimeCost C C₀ q) (fun t x => (f t x)⁻¹) := by
  let g (t : ℝ) (x : Vec3) := (f t x)⁻¹
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hgreg : ContDiffOn ℝ ∞ (Function.uncurry g) (Icc a b ×ˢ (univ : Set Vec3)) :=
    hfreg.inv (fun z hz => hnz z.1 hz.1 z.2)
  induction q with
  | zero => exact hg₀
  | succ q ih =>
    let W := terminalReciprocalTimeAmplitude A B q
    let M := terminalReciprocalTimeCost C C₀ q
    let S := terminalMixedProductCost q L M M
    let P := terminalMixedProductCost q (-L) C S
    let Wnew := W + A * (W * W)
    let fd (t : ℝ) (x : Vec3) := derivWithin (fun r => f r x) (Icc a b) t
    have hq := ih (hf.mono_order (Nat.le_succ q))
    have hW : 0 ≤ W := terminalReciprocalTimeAmplitude_nonneg hA hB q
    have hM : ∀ n, 0 ≤ M n := terminalReciprocalTimeCost_nonneg hC hC₀ q
    have hS : ∀ n, 0 ≤ S n := terminalMixedProductCost_nonneg q L hM hM
    have hP : ∀ n, 0 ≤ P n := terminalMixedProductCost_nonneg q (-L) hC hS
    -- the square of the reciprocal, then its product with the time derivative of `f`
    have hh : TerminalMixedJetBound a b q p D (W * W) S (fun t x => g t x * g t x) :=
      TerminalMixedJetBound.bilinear L hab hD hW hW hM hM hq hq hgreg hgreg
    have hRight := TerminalMixedJetBound.bilinear (-L) hab hD hA (mul_nonneg hW hW) hC hS
      hf.timeDerivative hh (contDiffOn_sliceTimeDerivWithin_Icc hab hfreg) (hgreg.mul hgreg)
    -- the identity `∂ₜ(1 / f) = -(∂ₜf) (1 / f)²` on the closed interval
    have hODE (t : ℝ) (ht : t ∈ Icc a b) (x : Vec3) :
        (-L) (fd t x) (g t x * g t x) = derivWithin (fun r => g r x) (Icc a b) t := by
      have h := ((contDiffOn_timeSlice hfreg x).differentiableOn (by simp) t ht).hasDerivWithinAt
      have hi := (h.inv (hnz t ht x)).derivWithin (uniqueDiffOn_Icc hab t ht)
      rw [show derivWithin (fun r => g r x) (Icc a b) t = _ from hi]
      change -(fd t x * (g t x * g t x)) = -fd t x / (f t x)^2
      dsimp only [g]
      rw [div_eq_mul_inv, pow_two, mul_inv_rev]; ring
    have hTime := hRight.congr hODE
    have hWright : 0 ≤ A * (W * W) := mul_nonneg hA (mul_nonneg hW hW)
    have hWold : W ≤ Wnew := le_add_of_nonneg_right hWright
    have hWinc : A * (W * W) ≤ Wnew := le_add_of_nonneg_left hW
    have hWnew : 0 ≤ Wnew := hW.trans hWold
    -- the time orders up to `q` by the induction hypothesis, the order `q + 1` by the identity
    intro i hi n t ht x
    by_cases h : i ≤ q
    · exact ((hq.mono_amplitude hD hM hWold).mono_constant hD hWnew
        (fun m => le_add_of_nonneg_right (hP m))) i h n t ht x
    · have heq : i = q + 1 := by omega
      rw [heq, slabTimeJet_succ']
      exact ((hTime.mono_amplitude hD hP hWinc).mono_constant hD hWnew
        (fun m => le_add_of_nonneg_left (hM m))) q le_rfl n t ht x

/-- The normalized covector's squared-norm reciprocal has controlled jets
at the same spatial slope as the covector. In detail: let `κ` be a vector field that is smooth
on `[a, b] × ℝ³`, `a < b`, and has no zero there, and let `D`, `A`, `B`, `C n`, `C₀ n` be
nonnegative. Assume that `κ` satisfies `TerminalMixedJetBound` at the time order `q` with the
size `A`, the constants `C` and the slope `p`, and that `1 / |κ|²` satisfies it at the time order
zero with the size `B` and the constants `C₀`. Then `1 / |κ|²` satisfies it at the time order `q`,
with the same slope, the size `terminalReciprocalTimeAmplitude (A * A) B q` and constants built
from `C` and `C₀`. In a step `κ` is the wave vector divided by the frequency, so this is the
coefficient `λ² / |κ|²` of the paper;
`InductiveEulerStage.OnSlab.exists_terminalStageCoefficientBounds` uses it. The proof bounds
`|κ|² = κ·κ` by the product rule and applies `terminalMixedJetBound_of_reciprocal`. -/
theorem terminalMixedJetBound_inv_norm_sq {a b D A B : ℝ} {q p : ℕ}
    {C C₀ : ℕ → ℝ} {κ : ℝ → Vec3 → Vec3}
    (hab : a < b) (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : ∀ n, 0 ≤ C n) (hC₀ : ∀ n, 0 ≤ C₀ n)
    (hκreg : ContDiffOn ℝ ∞ (Function.uncurry κ) (Icc a b ×ˢ (univ : Set Vec3)))
    (hκnz : ∀ t ∈ Icc a b, ∀ x, κ t x ≠ 0)
    (hκ : TerminalMixedJetBound a b q p D A C κ)
    (hrec : TerminalMixedJetBound a b 0 p D B C₀ (fun t x => (‖κ t x‖ ^ 2)⁻¹)) :
    TerminalMixedJetBound a b q p D (terminalReciprocalTimeAmplitude (A*A) B q)
      (terminalReciprocalTimeCost (terminalMixedProductCost q (innerSL ℝ : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ) C C) C₀ q)
      (fun t x => (‖κ t x‖ ^ 2)⁻¹) := by
  let L : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ := innerSL ℝ
  have hbound := TerminalMixedJetBound.bilinear L hab hD hA hA hC hC hκ hκ hκreg hκreg
  have hnorm := hbound.congr (fun t _ x => real_inner_self_eq_norm_sq (κ t x))
  have hreg := hκreg.norm_sq ℝ
  exact terminalMixedJetBound_of_reciprocal (f := fun t x => ‖κ t x‖ ^ 2) hab hD (mul_nonneg hA hA) hB
    (terminalMixedProductCost_nonneg q L hC hC) hC₀ hreg
    (fun t ht x => pow_ne_zero _ (norm_ne_zero_iff.mpr (hκnz t ht x))) hrec q hnorm

end

end TorusEuler
