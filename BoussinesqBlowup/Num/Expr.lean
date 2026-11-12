/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Num.Kernel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Formulas and their interval evaluators

The language in which the checker writes right-hand sides: `Expr` has variables, rational constants,
sums, differences, products, negation, squares, quotients and square roots. A formula has three
readings. `evalR` is its value over the reals. `evalI` returns an interval for the value, or `none`
when it would divide by an interval that is not strictly positive or take the square root of one
that is not nonnegative. `evalD` is forward-mode differentiation on intervals: it carries an
interval for the value and one for the derivative along a path.

`evalI_sound` and `evalD_sound` prove that the returned intervals contain the truth. They are the
two interpreters of chapter 06 of the book, used by `pLeafOK` in `BoussinesqBlowup.Num.CheckP`.

## References

* R. E. Moore, R. B. Kearfott and M. J. Cloud, *Introduction to Interval Analysis*, SIAM,
  Philadelphia, 2009, [doi:10.1137/1.9780898717716](https://doi.org/10.1137/1.9780898717716).
  Chapter 5, Introduction to Interval Functions (for `evalI`).
* W. Tucker, *Validated Numerics: A Short Introduction to Rigorous Computations*, Princeton
  University Press, 2011, [doi:10.1515/9781400838974](https://doi.org/10.1515/9781400838974).
  Chapter Four, Automatic Differentiation (for `evalD`).
-/

public section

noncomputable section

namespace BoussinesqBlowup.Num

/-- Formulas of the checker: variables indexed by natural numbers, rational constants, and the
operations `+`, `-`, `*`, negation, squaring, `/` and `√`. -/
inductive Expr where
  | var (i : ℕ)
  | const (q : ℚ)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
  | sqr (a : Expr)
  | div (a b : Expr)
  | sqrt (a : Expr)
deriving DecidableEq, Repr, Inhabited

/-- The real value of a formula, given real values `ρ i` for the variables. -/
@[expose] def evalR : Expr → (ℕ → ℝ) → ℝ
  | .var i, ρ => ρ i
  | .const q, _ => (q : ℝ)
  | .add a b, ρ => evalR a ρ + evalR b ρ
  | .sub a b, ρ => evalR a ρ - evalR b ρ
  | .mul a b, ρ => evalR a ρ * evalR b ρ
  | .neg a, ρ => -evalR a ρ
  | .sqr a, ρ => evalR a ρ ^ 2
  | .div a b, ρ => evalR a ρ / evalR b ρ
  | .sqrt a, ρ => Real.sqrt (evalR a ρ)

/-- Interval evaluation of a formula from intervals `σ i` for the variables. Returns `none` on a
division by an interval whose lower end is not positive, or a square root of one whose lower end is
negative. -/
@[expose] def evalI : Expr → (ℕ → FixedInterval) → Option FixedInterval
  | .var i, σ => some (σ i)
  | .const q, _ => some (FixedInterval.const q)
  | .add a b, σ =>
    match evalI a σ, evalI b σ with
    | some I, some J => some (I.add J)
    | _, _ => none
  | .sub a b, σ =>
    match evalI a σ, evalI b σ with
    | some I, some J => some (I.sub J)
    | _, _ => none
  | .mul a b, σ =>
    match evalI a σ, evalI b σ with
    | some I, some J => some (I.mul J)
    | _, _ => none
  | .neg a, σ =>
    match evalI a σ with
    | some I => some I.neg
    | none => none
  | .sqr a, σ =>
    match evalI a σ with
    | some I => some I.sqr
    | none => none
  | .div a b, σ =>
    match evalI a σ, evalI b σ with
    | some I, some J => if 0 < J.lo then some (I.div J) else none
    | _, _ => none
  | .sqrt a, σ =>
    match evalI a σ with
    | some I => if 0 ≤ I.lo then some I.sqrt else none
    | none => none

/-- Forward-mode differentiation on intervals: each variable carries an interval for its value and
one for its derivative, and each operation applies its derivative rule (the product rule, the
quotient rule, `(√v)' = v' / (2√v)`). Returns `none` where `evalI` would, and also when a square
root's lower end is not positive. -/
@[expose]
def evalD : Expr → (ℕ → FixedInterval × FixedInterval) → Option (FixedInterval × FixedInterval)
  | .var i, σ => some (σ i)
  | .const q, _ => some (FixedInterval.const q, ⟨0, 0⟩)
  | .add a b, σ =>
    match evalD a σ, evalD b σ with
    | some (V₁, D₁), some (V₂, D₂) => some (V₁.add V₂, D₁.add D₂)
    | _, _ => none
  | .sub a b, σ =>
    match evalD a σ, evalD b σ with
    | some (V₁, D₁), some (V₂, D₂) => some (V₁.sub V₂, D₁.sub D₂)
    | _, _ => none
  | .mul a b, σ =>
    match evalD a σ, evalD b σ with
    | some (V₁, D₁), some (V₂, D₂) => some (V₁.mul V₂, (D₁.mul V₂).add (V₁.mul D₂))
    | _, _ => none
  | .neg a, σ =>
    match evalD a σ with
    | some (V, D) => some (V.neg, D.neg)
    | none => none
  | .sqr a, σ =>
    match evalD a σ with
    | some (V, D) => let P := V.mul D; some (V.sqr, P.add P)
    | none => none
  | .div a b, σ =>
    match evalD a σ, evalD b σ with
    | some (V₁, D₁), some (V₂, D₂) =>
      if 0 < V₂.lo then
        let Q := V₁.div V₂
        some (Q, (D₁.sub (Q.mul D₂)).div V₂)
      else none
    | _, _ => none
  | .sqrt a, σ =>
    match evalD a σ with
    | some (V, D) =>
      if 0 ≤ V.lo then
        let S := V.sqrt
        if 0 < S.lo then some (S, D.div (S.add S)) else none
      else none
    | none => none

/-- Soundness of `evalI`: if each `ρ i` lies in `σ i` and `evalI e σ = some I`, then the real value
`evalR e ρ` lies in `I`. The proof is an induction on the formula through the rules of
`BoussinesqBlowup.Num.Kernel`. -/
theorem evalI_sound (e : Expr) {ρ : ℕ → ℝ} {σ : ℕ → FixedInterval}
    (hρ : ∀ i, FixedInterval.mem (ρ i) (σ i))
    {I : FixedInterval} (h : evalI e σ = some I) : FixedInterval.mem (evalR e ρ) I := by
  induction e generalizing I with
  | var i =>
    simp only [evalI, Option.some.injEq] at h
    subst h
    exact hρ i
  | const q =>
    simp only [evalI, Option.some.injEq] at h
    subst h
    exact FixedInterval.mem_const q
  | add a b iha ihb =>
    cases ha : evalI a σ with
    | none => simp [evalI, ha] at h
    | some I₁ =>
      cases hb : evalI b σ with
      | none => simp [evalI, ha, hb] at h
      | some I₂ =>
        simp only [evalI, ha, hb, Option.some.injEq] at h
        subst h
        exact FixedInterval.mem_add (iha ha) (ihb hb)
  | sub a b iha ihb =>
    cases ha : evalI a σ with
    | none => simp [evalI, ha] at h
    | some I₁ =>
      cases hb : evalI b σ with
      | none => simp [evalI, ha, hb] at h
      | some I₂ =>
        simp only [evalI, ha, hb, Option.some.injEq] at h
        subst h
        exact FixedInterval.mem_sub (iha ha) (ihb hb)
  | mul a b iha ihb =>
    cases ha : evalI a σ with
    | none => simp [evalI, ha] at h
    | some I₁ =>
      cases hb : evalI b σ with
      | none => simp [evalI, ha, hb] at h
      | some I₂ =>
        simp only [evalI, ha, hb, Option.some.injEq] at h
        subst h
        exact FixedInterval.mem_mul (iha ha) (ihb hb)
  | neg a iha =>
    cases ha : evalI a σ with
    | none => simp [evalI, ha] at h
    | some I₁ =>
      simp only [evalI, ha, Option.some.injEq] at h
      subst h
      exact FixedInterval.mem_neg (iha ha)
  | sqr a iha =>
    cases ha : evalI a σ with
    | none => simp [evalI, ha] at h
    | some I₁ =>
      simp only [evalI, ha, Option.some.injEq] at h
      subst h
      exact FixedInterval.mem_sqr (iha ha)
  | div a b iha ihb =>
    cases ha : evalI a σ with
    | none => simp [evalI, ha] at h
    | some I₁ =>
      cases hb : evalI b σ with
      | none => simp [evalI, ha, hb] at h
      | some I₂ =>
        simp only [evalI, ha, hb] at h
        by_cases hpos : 0 < I₂.lo
        · simp only [hpos, ite_true, Option.some.injEq] at h
          subst h
          exact FixedInterval.mem_div (iha ha) (ihb hb) hpos
        · simp [hpos] at h
  | sqrt a iha =>
    cases ha : evalI a σ with
    | none => simp [evalI, ha] at h
    | some I₁ =>
      simp only [evalI, ha] at h
      by_cases hnn : 0 ≤ I₁.lo
      · simp only [hnn, ite_true, Option.some.injEq] at h
        subst h
        exact FixedInterval.mem_sqrt (iha ha) hnn
      · simp [hnn] at h

/-- Soundness of `evalD`. If each variable is a function `f i` with `f i ζ` in the first interval of
`σ i`, derivative `d i` at `ζ`, and `d i` in the second interval, then the formula composed with the
`f i` has a derivative at `ζ`, and value and derivative lie in the two returned intervals. -/
theorem evalD_sound (e : Expr) {f : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {ζ : ℝ}
    {σ : ℕ → FixedInterval × FixedInterval}
    (hf : ∀ i, FixedInterval.mem (f i ζ) (σ i).1 ∧ HasDerivAt (f i) (d i) ζ ∧
      FixedInterval.mem (d i) (σ i).2)
    {V W : FixedInterval} (h : evalD e σ = some (V, W)) :
    FixedInterval.mem (evalR e (fun i ↦ f i ζ)) V ∧
      ∃ w : ℝ, HasDerivAt (fun t ↦ evalR e (fun i ↦ f i t)) w ζ ∧ FixedInterval.mem w W := by
  induction e generalizing V W with
  | var i =>
    simp only [evalD, Option.some.injEq] at h
    have hV : (σ i).1 = V := by rw [h]
    have hW : (σ i).2 = W := by rw [h]
    refine ⟨hV ▸ (hf i).1, d i, ?_, hW ▸ (hf i).2.2⟩
    simp only [evalR]
    exact (hf i).2.1
  | const q =>
    simp only [evalD, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨FixedInterval.mem_const q, 0, ?_, FixedInterval.mem_zero⟩
    simp only [evalR]
    exact hasDerivAt_const ζ (q : ℝ)
  | add a b iha ihb =>
    cases ha : evalD a σ with
    | none => simp [evalD, ha] at h
    | some pa =>
      obtain ⟨V₁, D₁⟩ := pa
      cases hb : evalD b σ with
      | none => simp [evalD, ha, hb] at h
      | some pb =>
        obtain ⟨V₂, D₂⟩ := pb
        simp only [evalD, ha, hb, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hva, w₁, hd₁, hw₁⟩ := iha ha
        obtain ⟨hvb, w₂, hd₂, hw₂⟩ := ihb hb
        refine ⟨FixedInterval.mem_add hva hvb, w₁ + w₂, ?_, FixedInterval.mem_add hw₁ hw₂⟩
        simp only [evalR]
        exact hd₁.fun_add hd₂
  | sub a b iha ihb =>
    cases ha : evalD a σ with
    | none => simp [evalD, ha] at h
    | some pa =>
      obtain ⟨V₁, D₁⟩ := pa
      cases hb : evalD b σ with
      | none => simp [evalD, ha, hb] at h
      | some pb =>
        obtain ⟨V₂, D₂⟩ := pb
        simp only [evalD, ha, hb, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hva, w₁, hd₁, hw₁⟩ := iha ha
        obtain ⟨hvb, w₂, hd₂, hw₂⟩ := ihb hb
        refine ⟨FixedInterval.mem_sub hva hvb, w₁ - w₂, ?_, FixedInterval.mem_sub hw₁ hw₂⟩
        simp only [evalR]
        exact hd₁.fun_sub hd₂
  | mul a b iha ihb =>
    cases ha : evalD a σ with
    | none => simp [evalD, ha] at h
    | some pa =>
      obtain ⟨V₁, D₁⟩ := pa
      cases hb : evalD b σ with
      | none => simp [evalD, ha, hb] at h
      | some pb =>
        obtain ⟨V₂, D₂⟩ := pb
        simp only [evalD, ha, hb, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hva, w₁, hd₁, hw₁⟩ := iha ha
        obtain ⟨hvb, w₂, hd₂, hw₂⟩ := ihb hb
        refine ⟨FixedInterval.mem_mul hva hvb, w₁ * evalR b (fun i ↦ f i ζ) +
            evalR a (fun i ↦ f i ζ) * w₂, ?_,
          FixedInterval.mem_add (FixedInterval.mem_mul hw₁ hvb) (FixedInterval.mem_mul hva hw₂)⟩
        simp only [evalR]
        exact hd₁.fun_mul hd₂
  | neg a iha =>
    cases ha : evalD a σ with
    | none => simp [evalD, ha] at h
    | some pa =>
      obtain ⟨V₁, D₁⟩ := pa
      simp only [evalD, ha, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hva, w₁, hd₁, hw₁⟩ := iha ha
      refine ⟨FixedInterval.mem_neg hva, -w₁, ?_, FixedInterval.mem_neg hw₁⟩
      simp only [evalR]
      exact hd₁.fun_neg
  | sqr a iha =>
    cases ha : evalD a σ with
    | none => simp [evalD, ha] at h
    | some pa =>
      obtain ⟨V₁, D₁⟩ := pa
      simp only [evalD, ha, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hva, w₁, hd₁, hw₁⟩ := iha ha
      refine ⟨FixedInterval.mem_sqr hva, evalR a (fun i ↦ f i ζ) * w₁ +
          evalR a (fun i ↦ f i ζ) * w₁, ?_,
        FixedInterval.mem_add (FixedInterval.mem_mul hva hw₁) (FixedInterval.mem_mul hva hw₁)⟩
      simp only [evalR, pow_two]
      exact (hd₁.fun_mul hd₁).congr_deriv (by ring)
  | div a b iha ihb =>
    cases ha : evalD a σ with
    | none => simp [evalD, ha] at h
    | some pa =>
      obtain ⟨V₁, D₁⟩ := pa
      cases hb : evalD b σ with
      | none => simp [evalD, ha, hb] at h
      | some pb =>
        obtain ⟨V₂, D₂⟩ := pb
        simp only [evalD, ha, hb] at h
        by_cases hpos : 0 < V₂.lo
        · simp only [hpos, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hva, w₁, hd₁, hw₁⟩ := iha ha
          obtain ⟨hvb, w₂, hd₂, hw₂⟩ := ihb hb
          have hb0 : 0 < evalR b (fun i ↦ f i ζ) := FixedInterval.pos_of_mem hvb hpos
          refine ⟨FixedInterval.mem_div hva hvb hpos,
            (w₁ - evalR a (fun i ↦ f i ζ) / evalR b (fun i ↦ f i ζ) * w₂) /
              evalR b (fun i ↦ f i ζ), ?_,
            FixedInterval.mem_div (FixedInterval.mem_sub hw₁
              (FixedInterval.mem_mul (FixedInterval.mem_div hva hvb hpos) hw₂)) hvb hpos⟩
          simp only [evalR]
          refine (hd₁.fun_div hd₂ hb0.ne').congr_deriv ?_
          field_simp
        · simp [hpos] at h
  | sqrt a iha =>
    cases ha : evalD a σ with
    | none => simp [evalD, ha] at h
    | some pa =>
      obtain ⟨V₁, D₁⟩ := pa
      simp only [evalD, ha] at h
      by_cases hnn : 0 ≤ V₁.lo
      · by_cases hS : 0 < (V₁.sqrt).lo
        · simp only [hnn, hS, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hva, w₁, hd₁, hw₁⟩ := iha ha
          have hs : FixedInterval.mem (Real.sqrt (evalR a (fun i ↦ f i ζ))) V₁.sqrt :=
            FixedInterval.mem_sqrt hva hnn
          have hspos : 0 < Real.sqrt (evalR a (fun i ↦ f i ζ)) := FixedInterval.pos_of_mem hs hS
          have ha0 : 0 < evalR a (fun i ↦ f i ζ) := Real.sqrt_pos.mp hspos
          have h2 : 0 < (V₁.sqrt.add V₁.sqrt).lo := by
            simp only [FixedInterval.add, iadd_eq]
            omega
          refine ⟨hs, w₁ / (Real.sqrt (evalR a (fun i ↦ f i ζ)) +
              Real.sqrt (evalR a (fun i ↦ f i ζ))), ?_,
            FixedInterval.mem_div hw₁ (FixedInterval.mem_add hs hs) h2⟩
          simp only [evalR]
          refine (hd₁.sqrt ha0.ne').congr_deriv ?_
          ring
        · simp [hnn, hS] at h
      · simp [hnn] at h

end BoussinesqBlowup.Num
