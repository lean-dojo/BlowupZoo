/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalCoefficientTimeEvolution.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.CoefficientTimeProduct

/-!
# Time derivatives of solutions of linear equations in time

For a solution of `∂ₜ g = B(f, g)` with `B` bilinear, bounds for the time derivatives of the
coefficient `f` pass to those of `g`. `TorusEuler.terminalMixedJetBound_of_linearODE` says: if `g`
satisfies `TerminalMixedJetBound` at time order `0` with amplitude `A₀` and `f` at time order `q`
with amplitude `A ≥ 1`, then `g` satisfies it at time order `q` with amplitude `A₀ * A ^ q`.
`TorusEuler.IsLabelFlowOn.terminal_hasDerivWithinAt_inverseDeformation` gives the equation for the
inverse of the gradient of a flow. `Euler.Torus.Terminal.FlowTimeCoefficients` applies both.

## Motivation

The gradient `DₐX` of the flow of the parent, its inverse and the transported wave vector solve
linear differential equations in time whose coefficient is `M = (∇U) ∘ X`:
`∂ₜ DₐX = M DₐX` and `∂ₜ (DₐX)⁻¹ = -(DₐX)⁻¹ M`. How do bounds for the time derivatives of `M` pass
to the time derivatives of these solutions? This is the step of Section 2 of the auxiliary note,
in the paragraph on the time derivatives of the coefficients, that obtains the time derivatives
of the remaining coefficients from their differential equations. It is needed to bound the time
derivatives of all coefficients of a step by powers of the frequency of the parent, for the
auxiliary theorem on terminal smoothness.

## The idea

Let `∂ₜ g = B(f, g)` with `B` bilinear, at every point of space. Differentiating the equation
`i` times in time expresses the time derivative of order `i + 1` of `g` through the time
derivatives up to the order `i` of the coefficient `f` and of `g`. So a bound for `g` without
time derivatives and a bound for `f` up to the time order `q` give, by induction, a bound for
`g` up to the time order `q`. Each time derivative multiplies the amplitude by the amplitude of
`f`, and the product rule for the predicate `TerminalMixedJetBound` carries all space
derivatives along, so the power of the amplitude depends on the time order and not on the
number of space derivatives.

## Main results

* **lemma** `TorusEuler.terminalMixedJetBound_of_linearODE`: let `f` and `g` be smooth on the slab
  `[a, b] × ℝ³`, `a < b`, with `∂ₜ g = B(f, g)` there. If `g` satisfies a bound of time order `0`
  with the amplitude `A₀ ≥ 0` and `f` satisfies a bound of time order `q` with the amplitude
  `A ≥ 1`, with the same scale `D ≥ 0` and slope, then `g` satisfies the bound of time order `q`
  with the amplitude `A₀ * A ^ q` and the constants `terminalLinearODECost B C C₀ q`.
* **definition** `TorusEuler.terminalLinearODECost`: these constants, defined by recursion on the
  time order from the constants of `f` and of `g`.
* **all** `TorusEuler.IsLabelFlowOn.terminal_hasDerivWithinAt_inverseDeformation`: for every
  flow `X` on `[0, T]`, `T > 0`, of a velocity `U` that is smooth on the slab and periodic, the
  inverse of the gradient of the flow, read at the label `x`, has the time derivative
  `-(DₐX)⁻¹ ∘ (∇U)(t, X(t, x))` at every time of `[0, T]`, the ends included.

## Relations

The induction uses `TerminalMixedJetBound.bilinear` (`Euler.Torus.Terminal.CoefficientTimeProduct`).
The equation for the inverse follows from the equation for the gradient of the flow,
`IsLabelFlowOn.labelDerivative_evolves`, and from `IsLabelFlowOn.labelDerivative_inverse`
(`Euler.Torus.Flow`), by differentiating `(DₐX)⁻¹ DₐX = Id`. Both results are used by
`TorusEuler.exists_terminalFlowLinearJetBounds` (`Euler.Torus.Terminal.FlowTimeCoefficients`),
once for `DₐX` and once for its inverse.

## What stays open

The bound of time order `0` for the solution and the bound for the coefficient are hypotheses.
Where the lemma is applied they come from `TorusEuler.exists_parent_coefficientJetBounds` and
from `TorusEuler.exists_terminalMaterialPullbackCost`. The constants are not computed in closed
form.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The spatial cost at each time order for a linear equation with a
time-dependent coefficient. `terminalLinearODECost B C C₀ q n` is the constant at the spatial
order `n` in the bound of time order `q` for a solution of `∂ₜ g = B(f, g)`, when `C` are the
constants of the coefficient `f` and `C₀` those of `g` at the time order `0`. At each step of
the recursion on `q` the constant of the product `B(f, g)` at the previous order,
`terminalMixedProductCost`, is added. -/
def terminalLinearODECost (B : E →L[ℝ] F →L[ℝ] F) (C C₀ : ℕ → ℝ) :
    ℕ → ℕ → ℝ
  | 0 => C₀
  | q+1 =>
    let M := terminalLinearODECost B C C₀ q
    fun n => M n + terminalMixedProductCost q B C M n

/-- The constants `terminalLinearODECost B C C₀ q n` are nonnegative when the constants `C` and
`C₀` are. -/
theorem terminalLinearODECost_nonneg (B : E →L[ℝ] F →L[ℝ] F) {C C₀ : ℕ → ℝ}
    (hC : ∀ n, 0 ≤ C n) (hC₀ : ∀ n, 0 ≤ C₀ n) :
    ∀ q n, 0 ≤ terminalLinearODECost B C C₀ q n := by
  intro q
  induction q with
  | zero => exact hC₀
  | succ q ih =>
    exact fun n => add_nonneg (ih n) (terminalMixedProductCost_nonneg q B hC ih n)

set_option maxHeartbeats 450000 in
/-- Time differentiation of a linear equation uses the coefficient and the
solution through the previous time order. Let `f` and `g` be smooth on the slab `[a, b] × ℝ³`,
`a < b`, with `∂ₜ g = B (f, g)` at every point of the slab, `B` a bounded bilinear map. Let `g`
satisfy `TerminalMixedJetBound` at the time order `0` with the amplitude `A₀ ≥ 0` and the
constants `C₀`, and `f` at the time order `q` with the amplitude `A ≥ 1` and the constants `C`,
for the same scale `D ≥ 0` and slope `p`. Then `g` satisfies it at the time order `q` with the
amplitude `A₀ * A ^ q` and the constants `terminalLinearODECost B C C₀ q`. This gives the time
derivatives of the gradient of the flow and of its inverse from those of `(∇U) ∘ X`
(`TorusEuler.exists_terminalFlowLinearJetBounds`). The proof is an induction on `q`: the time
derivative of order `q + 1` of `g` is the time derivative of order `q` of `B (f, g)`, which
`TerminalMixedJetBound.bilinear` bounds. -/
theorem terminalMixedJetBound_of_linearODE {a b D A A₀ : ℝ} {p : ℕ} {C C₀ : ℕ → ℝ}
    {f : ℝ → Vec3 → E} {g : ℝ → Vec3 → F}
    (B : E →L[ℝ] F →L[ℝ] F) (hab : a < b)
    (hD : 0 ≤ D) (hA : 1 ≤ A) (hA₀ : 0 ≤ A₀)
    (hC : ∀ n, 0 ≤ C n) (hC₀ : ∀ n, 0 ≤ C₀ n)
    (hfreg : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ (univ : Set Vec3)))
    (hgreg : ContDiffOn ℝ ∞ (Function.uncurry g) (Icc a b ×ˢ (univ : Set Vec3)))
    (hODE : ∀ t ∈ Icc a b, ∀ x, derivWithin (fun r => g r x) (Icc a b) t = B (f t x) (g t x))
    (hg₀ : TerminalMixedJetBound a b 0 p D A₀ C₀ g) (q : ℕ)
    (hf : TerminalMixedJetBound a b q p D A C f) :
    TerminalMixedJetBound a b q p D (A₀ * A ^ q) (terminalLinearODECost B C C₀ q) g := by
  induction q with
  | zero => simpa only [terminalLinearODECost, pow_zero, mul_one] using hg₀
  | succ q ih =>
    let M := terminalLinearODECost B C C₀ q
    let P := terminalMixedProductCost q B C M
    let Aold := A₀ * A ^ q
    let Anew := A₀ * A ^ (q + 1)
    have hq := ih (hf.mono_order (Nat.le_succ q))
    have hM : ∀ n, 0 ≤ M n := terminalLinearODECost_nonneg B hC hC₀ q
    have hP : ∀ n, 0 ≤ P n := terminalMixedProductCost_nonneg q B hC hM
    have hAold : 0 ≤ Aold := mul_nonneg hA₀ (pow_nonneg (zero_le_one.trans hA) _)
    have hn : Aold ≤ Anew := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hA (Nat.le_succ _)) hA₀
    have hg' := TerminalMixedJetBound.bilinear B hab hD (zero_le_one.trans hA) hAold
      hC hM (hf.mono_order (Nat.le_succ q)) hq hfreg hgreg
    have hgTime := hg'.congr (fun t ht x => (hODE t ht x).symm)
    intro i hi n t ht x
    by_cases h : i ≤ q
    · exact ((hq.mono_amplitude hD hM hn).mono_constant hD (hAold.trans hn)
        (fun m => le_add_of_nonneg_right (hP m))) i h n t ht x
    · have heq : i = q + 1 := by omega
      rw [heq, slabTimeJet_succ']
      have hbound := hgTime q le_rfl n t ht x
      rw [show A * (A₀ * A ^ q) = Anew by dsimp only [Anew]; rw [pow_succ]; ring] at hbound
      exact hbound.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hM n)) (hAold.trans hn))
        (pow_nonneg hD _))

variable {U : Velocity} {X : ℝ → Velocity} {T : ℝ}

/-- The actual inverse deformation satisfies the inverse variational equation
at every point on the slab. Let `X` be the flow on `[0, T]`, `T > 0`, of a velocity `U` that is
smooth on the slab and periodic at each time. Write `G(t, x)` for the derivative of the inverse
flow map `X t 0` at the point `X 0 t x`, which is the inverse of the gradient of the flow at the
label `x`. Then `r ↦ G(r, x)` has at every `t ∈ [0, T]` the derivative within `[0, T]` equal to
`-G(t, x) ∘ ∇U(t, X 0 t x)`. In the notation of the auxiliary note this is
`((DₐX)⁻¹)ₜ = -(DₐX)⁻¹ M`. It is the differential equation from which the time derivatives of the
inverse deformation are bounded. The proof differentiates the identity `G ∘ DₐX = Id` in time
and uses the equation `∂ₜ DₐX = M DₐX`. -/
theorem IsLabelFlowOn.terminal_hasDerivWithinAt_inverseDeformation
    (hX : IsLabelFlowOn U X (Icc 0 T)) (hT : 0 < T)
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (x : Vec3) :
    HasDerivWithinAt (fun r => fderiv ℝ (X r 0) (X 0 r x))
      (-((fderiv ℝ (X t 0) (X 0 t x)).comp (fderiv ℝ (U t) (X 0 t x)))) (Icc 0 T) t := by
  let F (r : ℝ) := fderiv ℝ (X 0 r) x
  let G (r : ℝ) := fderiv ℝ (X r 0) (X 0 r x)
  let M := fderiv ℝ (U t) (X 0 t x)
  let dG := derivWithin G (Icc 0 T) t
  have h₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hU₂ : ContDiffOn ℝ 2 (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    hU.of_le (by simp)
  -- the inverse gradient `G` is differentiable in time within the interval, with derivative `dG`
  have hreg := hX.contDiffOn_inverseLabelDerivative hT hU hper
  have htime : ContDiffOn ℝ ∞ G (Icc 0 T) :=
    contDiffOn_timeSlice (f := fun r a => fderiv ℝ (X r 0) (X 0 r a)) hreg x
  have hG : HasDerivWithinAt G dG (Icc 0 T) t :=
    (htime.differentiableOn (by simp) t ht).hasDerivWithinAt
  -- the equation `∂ₜF = M F` for the gradient `F` of the flow, and the identity `G F = Id`
  have hF : HasDerivWithinAt F (M.comp (F t)) (Icc 0 T) t :=
    (hX.labelDerivative_evolves hT hU₂ hper h₀ x).2 t ht
  have hInv : ∀ r ∈ Icc 0 T, (G r).comp (F r) = ContinuousLinearMap.id ℝ Vec3 :=
    fun r hr => (hX.labelDerivative_inverse hT hU₂ hper h₀ hr x).1
  -- differentiate the identity in time: `dG F + G M F = 0`
  have hEq : dG.comp (F t) + (G t).comp (M.comp (F t)) = 0 := by
    have hcomp := hG.clm_comp hF
    calc
      _ = derivWithin (fun r => (G r).comp (F r)) (Icc 0 T) t :=
        (hcomp.derivWithin (uniqueDiffOn_Icc hT t ht)).symm
      _ = derivWithin (fun _ => ContinuousLinearMap.id ℝ Vec3) (Icc 0 T) t :=
        derivWithin_congr hInv (hInv t ht)
      _ = 0 := by simp
  -- apply both sides to `G y` and use `F G = Id`: this gives `dG = -G M`
  have hFG := (hX.labelDerivative_inverse hT hU₂ hper h₀ ht x).2
  have hdG : dG = -((G t).comp M) := by
    apply ContinuousLinearMap.ext
    intro y
    have hfg : F t (G t y) = y := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        congrArg (fun B : Vec3 →L[ℝ] Vec3 => B y) hFG
    have h := congrArg (fun B : Vec3 →L[ℝ] Vec3 => B (G t y)) hEq
    simp only [add_apply, ContinuousLinearMap.comp_apply, hfg,
      zero_apply] at h
    exact eq_neg_of_add_eq_zero_left h
  exact hdG ▸ hG

end

end TorusEuler
