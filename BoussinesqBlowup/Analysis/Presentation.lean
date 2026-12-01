/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Analysis.CNorm.Leibniz

/-!
# Presentations of oscillating functions

A layer oscillates at a large frequency `N`. A presentation `Pres` stores a number `L` of bands and
amplitudes `g l s t x` for `l ≤ L` and slots `s ∈ {0, 1}`, standing for the sum of
`g l s t x · sin(N l X(t, x) + s π / 2)` with `X` the phase, so that the slot `s = 1` turns the sine
into a cosine (`slotPhase`). Presentations add, negate, multiply by functions and multiply with
each other by the product to sum formulas (`Pres.mul`), and the estimates are stated for the
amplitudes.
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace BoussinesqBlowup.Analysis

/-- A presentation of an oscillating function by a number of bands `L` and amplitudes `g l s t x`,
the coefficient of `sin(N l X + s π / 2)`. -/
structure Pres where
  /-- The number of bands. -/
  L : ℕ
  /-- The amplitude of band `l` in slot `s` at time `t` and point `x`. -/
  g : ℕ → Fin 2 → ℝ → ℝ^2 → ℝ

/-- The phase shift `s π / 2` of slot `s`, zero for the sine and `π / 2` for the cosine. -/
@[expose] def slotPhase (s : Fin 2) : ℝ := (s : ℕ) * (Real.pi / 2)

namespace Pres

/-- The amplitude of band `l` in slot `s`, and zero above the number of bands. -/
@[expose]
def coef (P : Pres) (l : ℕ) (s : Fin 2) (t : ℝ) (x : ℝ^2) : ℝ := if l ≤ P.L then P.g l s t x else 0

/-- The presentation of the zero function. -/
@[expose] def zero : Pres := ⟨0, fun _ _ _ _ ↦ 0⟩

/-- The sum of two presentations, with as many bands as the longer one. -/
@[expose]
def add (P Q : Pres) : Pres := ⟨max P.L Q.L, fun l s t x ↦ P.coef l s t x + Q.coef l s t x⟩

/-- The negation of a presentation. -/
@[expose] def neg (P : Pres) : Pres := ⟨P.L, fun l s t x ↦ -P.g l s t x⟩

/-- Multiplication of every amplitude by the function `a t x`. -/
@[expose]
def smulFun (a : ℝ → ℝ^2 → ℝ) (P : Pres) : Pres := ⟨P.L, fun l s t x ↦ a t x * P.g l s t x⟩

/-- The non-oscillating part of a presentation, the amplitude of band zero in the cosine slot. -/
@[expose] def P0 (P : Pres) : ℝ → ℝ^2 → ℝ := P.g 0 1

/-- The presentation without its band zero. -/
@[expose] def Ppos (P : Pres) : Pres := ⟨P.L, fun l s t x ↦ if l = 0 then 0 else P.g l s t x⟩

/-- The product of two presentations by the product to sum formulas: bands `l₁` and `l₂` give bands
`l₁ + l₂` and `|l₁ - l₂|`, with the signs of `sin a cos b = (sin(a + b) + sin(a - b)) / 2` and
its companions. -/
@[expose] def mul (P Q : Pres) : Pres :=
  ⟨P.L + Q.L, fun l s t x ↦
    ∑ l₁ ∈ Finset.range (P.L + 1), ∑ l₂ ∈ Finset.range (Q.L + 1),
      (if s = 0 then
        ((if l₁ + l₂ =
            l then (P.g l₁ 0 t x * Q.g l₂ 1 t x + P.g l₁ 1 t x * Q.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (((l₁ : ℤ) - l₂).sign : ℝ) *
                (P.g l₁ 0 t x * Q.g l₂ 1 t x - P.g l₁ 1 t x * Q.g l₂ 0 t x) / 2
          else 0))
      else
        ((if l₁ + l₂ =
            l then (P.g l₁ 1 t x * Q.g l₂ 1 t x - P.g l₁ 0 t x * Q.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (P.g l₁ 1 t x * Q.g l₂ 1 t x + P.g l₁ 0 t x * Q.g l₂ 0 t x) / 2 else 0)))⟩

/-- The dot product `U₀ V₀ + U₁ V₁` of two vectors of presentations. -/
@[expose] def dot (U V : Fin 2 → Pres) : Pres := add (mul (U 0) (V 0)) (mul (U 1) (V 1))

end Pres

end BoussinesqBlowup.Analysis
