/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Num.Expr
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
# Difference quotients of expressions

`evalD_div_sound` proves that `evalD` encloses the values of a formula on two environments and
their difference quotient. The dressed-field checker uses it to enclose the change caused by
perturbations without differentiating those perturbation functions.
-/

public section

noncomputable section

namespace BoussinesqBlowup.Num

/-- `evalD` read on two environments: if `ρ₁` and `ρ₂` lie in the value intervals and their
difference quotient `(ρ₂ - ρ₁) / c` lies in the second intervals, then the formula's values at `ρ₁`
and `ρ₂` lie in `V` and its difference quotient lies in `W`. -/
theorem evalD_div_sound (e : Expr) {ρ₁ ρ₂ : ℕ → ℝ} {c : ℝ} {σ : ℕ → FixedInterval × FixedInterval}
    (hρ : ∀ k, FixedInterval.mem (ρ₁ k) (σ k).1 ∧ FixedInterval.mem (ρ₂ k) (σ k).1 ∧
      FixedInterval.mem ((ρ₂ k - ρ₁ k) / c) (σ k).2)
    {V W : FixedInterval} (h : evalD e σ = some (V, W)) :
    FixedInterval.mem (evalR e ρ₁) V ∧ FixedInterval.mem (evalR e ρ₂) V ∧
    FixedInterval.mem ((evalR e ρ₂ - evalR e ρ₁) / c) W := by
  induction e generalizing V W with
  | var i =>
    simp only [evalD, Option.some.injEq] at h
    have hV : (σ i).1 = V := by rw [h]
    have hW : (σ i).2 = W := by rw [h]
    simp only [evalR]
    exact ⟨hV ▸ (hρ i).1, hV ▸ (hρ i).2.1, hW ▸ (hρ i).2.2⟩
  | const q =>
    simp only [evalD, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [evalR, sub_self, zero_div]
    exact ⟨FixedInterval.mem_const q, FixedInterval.mem_const q, FixedInterval.mem_zero⟩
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
        obtain ⟨ha₁, ha₂, hda⟩ := iha ha
        obtain ⟨hb₁, hb₂, hdb⟩ := ihb hb
        simp only [evalR]
        refine ⟨FixedInterval.mem_add ha₁ hb₁, FixedInterval.mem_add ha₂ hb₂, ?_⟩
        have e : (evalR a ρ₂ + evalR b ρ₂ - (evalR a ρ₁ + evalR b ρ₁)) / c
            = (evalR a ρ₂ - evalR a ρ₁) / c + (evalR b ρ₂ - evalR b ρ₁) / c := by ring
        rw [e]
        exact FixedInterval.mem_add hda hdb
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
        obtain ⟨ha₁, ha₂, hda⟩ := iha ha
        obtain ⟨hb₁, hb₂, hdb⟩ := ihb hb
        simp only [evalR]
        refine ⟨FixedInterval.mem_sub ha₁ hb₁, FixedInterval.mem_sub ha₂ hb₂, ?_⟩
        have e : (evalR a ρ₂ - evalR b ρ₂ - (evalR a ρ₁ - evalR b ρ₁)) / c
            = (evalR a ρ₂ - evalR a ρ₁) / c - (evalR b ρ₂ - evalR b ρ₁) / c := by ring
        rw [e]
        exact FixedInterval.mem_sub hda hdb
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
        obtain ⟨ha₁, ha₂, hda⟩ := iha ha
        obtain ⟨hb₁, hb₂, hdb⟩ := ihb hb
        simp only [evalR]
        refine ⟨FixedInterval.mem_mul ha₁ hb₁, FixedInterval.mem_mul ha₂ hb₂, ?_⟩
        have e : (evalR a ρ₂ * evalR b ρ₂ - evalR a ρ₁ * evalR b ρ₁) / c
            = (evalR a ρ₂ - evalR a ρ₁) / c * evalR b ρ₂ +
              evalR a ρ₁ * ((evalR b ρ₂ - evalR b ρ₁) / c) := by ring
        rw [e]
        exact FixedInterval.mem_add (FixedInterval.mem_mul hda hb₂) (FixedInterval.mem_mul ha₁ hdb)
  | neg a iha =>
    cases ha : evalD a σ with
    | none => simp [evalD, ha] at h
    | some pa =>
      obtain ⟨V₁, D₁⟩ := pa
      simp only [evalD, ha, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨ha₁, ha₂, hda⟩ := iha ha
      simp only [evalR]
      refine ⟨FixedInterval.mem_neg ha₁, FixedInterval.mem_neg ha₂, ?_⟩
      have e : (-evalR a ρ₂ - -evalR a ρ₁) / c = -((evalR a ρ₂ - evalR a ρ₁) / c) := by ring
      rw [e]
      exact FixedInterval.mem_neg hda
  | sqr a iha =>
    cases ha : evalD a σ with
    | none => simp [evalD, ha] at h
    | some pa =>
      obtain ⟨V₁, D₁⟩ := pa
      simp only [evalD, ha, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨ha₁, ha₂, hda⟩ := iha ha
      simp only [evalR]
      refine ⟨FixedInterval.mem_sqr ha₁, FixedInterval.mem_sqr ha₂, ?_⟩
      have e : (evalR a ρ₂ ^ 2 - evalR a ρ₁ ^ 2) / c
          = evalR a ρ₂ * ((evalR a ρ₂ - evalR a ρ₁) / c) +
            evalR a ρ₁ * ((evalR a ρ₂ - evalR a ρ₁) / c) := by ring
      rw [e]
      exact FixedInterval.mem_add (FixedInterval.mem_mul ha₂ hda) (FixedInterval.mem_mul ha₁ hda)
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
          obtain ⟨ha₁, ha₂, hda⟩ := iha ha
          obtain ⟨hb₁, hb₂, hdb⟩ := ihb hb
          have hb0₁ : 0 < evalR b ρ₁ := FixedInterval.pos_of_mem hb₁ hpos
          have hb0₂ : 0 < evalR b ρ₂ := FixedInterval.pos_of_mem hb₂ hpos
          simp only [evalR]
          refine ⟨FixedInterval.mem_div ha₁ hb₁ hpos, FixedInterval.mem_div ha₂ hb₂ hpos, ?_⟩
          have hne₁ : evalR b ρ₁ ≠ 0 := hb0₁.ne'
          have hne₂ : evalR b ρ₂ ≠ 0 := hb0₂.ne'
          have e : evalR a ρ₂ / evalR b ρ₂ - evalR a ρ₁ / evalR b ρ₁
              = ((evalR a ρ₂ - evalR a ρ₁) - evalR a ρ₁ / evalR b ρ₁ * (evalR b ρ₂ - evalR b ρ₁)) /
                evalR b ρ₂ := by
            field_simp
            ring
          have e' : (evalR a ρ₂ / evalR b ρ₂ - evalR a ρ₁ / evalR b ρ₁) / c
              = ((evalR a ρ₂ - evalR a ρ₁) / c - evalR a ρ₁ / evalR b ρ₁ *
                ((evalR b ρ₂ - evalR b ρ₁) / c)) / evalR b ρ₂ := by
            rw [e]
            ring
          rw [e']
          exact FixedInterval.mem_div
              (FixedInterval.mem_sub hda
                (FixedInterval.mem_mul (FixedInterval.mem_div ha₁ hb₁ hpos) hdb)) hb₂ hpos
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
          obtain ⟨ha₁, ha₂, hda⟩ := iha ha
          have hs₁ : FixedInterval.mem (Real.sqrt (evalR a ρ₁)) V₁.sqrt :=
            FixedInterval.mem_sqrt ha₁ hnn
          have hs₂ : FixedInterval.mem (Real.sqrt (evalR a ρ₂)) V₁.sqrt :=
            FixedInterval.mem_sqrt ha₂ hnn
          have hp₁ : 0 < Real.sqrt (evalR a ρ₁) := FixedInterval.pos_of_mem hs₁ hS
          have hp₂ : 0 < Real.sqrt (evalR a ρ₂) := FixedInterval.pos_of_mem hs₂ hS
          have ha0₁ : 0 ≤ evalR a ρ₁ := FixedInterval.nonneg_of_mem ha₁ hnn
          have ha0₂ : 0 ≤ evalR a ρ₂ := FixedInterval.nonneg_of_mem ha₂ hnn
          have h2 : 0 < (V₁.sqrt.add V₁.sqrt).lo := by
            simp only [FixedInterval.add, iadd_eq]
            omega
          simp only [evalR]
          refine ⟨hs₁, hs₂, ?_⟩
          have hne : Real.sqrt (evalR a ρ₂) + Real.sqrt (evalR a ρ₁) ≠ 0 := (add_pos hp₂ hp₁).ne'
          have e : Real.sqrt (evalR a ρ₂) - Real.sqrt (evalR a ρ₁)
              = (evalR a ρ₂ - evalR a ρ₁) / (Real.sqrt (evalR a ρ₂) + Real.sqrt (evalR a ρ₁)) := by
            rw [eq_div_iff hne]
            have q₁ := Real.mul_self_sqrt ha0₁
            have q₂ := Real.mul_self_sqrt ha0₂
            nlinarith [q₁, q₂]
          have e' : (Real.sqrt (evalR a ρ₂) - Real.sqrt (evalR a ρ₁)) / c
              = (evalR a ρ₂ - evalR a ρ₁) / c /
                (Real.sqrt (evalR a ρ₂) + Real.sqrt (evalR a ρ₁)) := by
            rw [e]
            ring
          rw [e']
          exact FixedInterval.mem_div hda (FixedInterval.mem_add hs₂ hs₁) h2
        · simp [hnn, hS] at h
      · simp [hnn] at h

end BoussinesqBlowup.Num
