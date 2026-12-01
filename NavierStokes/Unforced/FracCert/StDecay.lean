/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StKernel
public import NavierStokes.Unforced.FracCert.StWeakRegular
public import NavierStokes.Unforced.FracCert.StMildProfile
public import PDE.Analysis.Complex.Definitions

/-!
# Statements for the decay of a rotating profile

## Motivation

A rotating profile in the sense of the fractional statements must decay, with all its
derivatives, like `|y|^{-(2α-1)}`, and its pressure gradient and fractional power like
`|y|^{-(4α-1)}`. This module states the steps of the proof of the decay, so that each proof
module imports the statements and not the other proofs. It serves the step "a weak rotating
profile is a profile" of the analogue with fractional dissipation (question `unforced`).

## The idea

The field of the profile is a fixed point of the far field operator: the integral over the
self-similar time `τ` of the rescaled and rotated fractional heat flow, for the time
`1 - e^{-τ}`, applied through the kernel `projDivKernel` to the tensor `Uⱼ Uₖ`. The operator
improves decay: a bound of the heat step for a tensor with weights gives a bound of the far
field operator with the weight `(1 + |y|)^{min b (2α-1+j)}`. Starting from a first bound, the
decay of the derivatives of every order follows by induction.

## Main results

Apart from the basic lemmas of its last section, the module has definitions only.

* **definition** `Breakdown.FracCert.tensorSq`, `Breakdown.FracCert.heatDivConv`,
  `Breakdown.FracCert.farFieldOp`, `Breakdown.FracCert.profileField`: the tensor `Vⱼ Vₖ`; the
  convolution of a tensor with the real part of the kernel; the far field operator; the field
  `physField (symbolX U)` of an element `U` of `X`.
* **definition** `Breakdown.FracCert.HeatDivBoundStatement`: for `1 < α < 5/4`, weights with
  `0 ≤ β < 3` and `0 ≤ b ≤ β + 1 + j`, and `0 < t ≤ 1`, the derivative of order `j` of
  `heatDivConv α t F` with the weight `(1 + |x|)ᵇ` is at most `C t^{-1/(2α)} (A + B)`, where `A`
  and `B` bound the weighted derivative of order `j` of `F` and the weighted `F`.
* **definition** `Breakdown.FracCert.FarFieldBoundStatement`: under the same conditions and
  `b ≠ 2α - 1 + j`, the far field operator of `F` is `Cʲ` and its derivative of order `j` with
  the weight `(1 + |y|)^{min b (2α-1+j)}` is at most `C (A + B)`.
* **definition** `Breakdown.FracCert.ProfileFixedPointStatement`: for a weak rotating profile
  `U` with all moments, `profileField U = farFieldOp α a (tensorSq (profileField U))`.
* **definition** `Breakdown.FracCert.ProfileDecayBaseStatement`,
  `Breakdown.FracCert.ProfileDecayStepStatement`, `Breakdown.FracCert.ProfileDecay`: the bound
  `|U(y)| ≤ C (1 + |y|)^{-(2α-1)}`; the step from the derivatives of order less than `j` to the
  order `j`; and the decay `‖∇ʲU(y)‖ ≤ C (1 + |y|)^{-(2α-1+j)}` for all `j`.
* **definition** `Breakdown.FracCert.PowerDecayStatement`,
  `Breakdown.FracCert.PressureDecayStatement`: under `ProfileDecay`, the fractional power of
  the field is smooth and its derivatives of order `j` decay like `(1 + |y|)^{-(4α-1+j)}`; so
  do the derivatives of order `j + 1` of every smooth pressure that solves the profile
  equation with the field.
* **definition** `Breakdown.FracCert.ProfileNonzeroStatement`: the field of a nonzero `U` with
  all moments is not identically zero.
* **general lemma** `Breakdown.FracCert.tensorSq_continuous`, `Breakdown.FracCert.tensorSq_norm_le`,
  in the last section of the file: basic facts that several modules use. Each has its own docstring.

## Relations

The module uses the kernel of `NavierStokes.Unforced.FracCert.StKernel`, the weak profile of
`NavierStokes.Unforced.FracCert.StWeak` and `HasAllMoments` of
`NavierStokes.Unforced.FracCert.StatementsSmooth`. The propositions are proved in
`NavierStokes.Unforced.FracCert.DecayHeatDiv`, `NavierStokes.Unforced.FracCert.DecayFarField`,
`NavierStokes.Unforced.FracCert.DecayFixedPoint`, `NavierStokes.Unforced.FracCert.DecayBase`,
`NavierStokes.Unforced.FracCert.DecayStep`, `NavierStokes.Unforced.FracCert.DecayPower`,
`NavierStokes.Unforced.FracCert.DecayPressure` and `NavierStokes.Unforced.FracCert.DecayNonzero`,
and `Breakdown.FracCert.weakToProfile_of` uses them.

## What stays open

Apart from the basic lemmas of the last section, nothing is claimed here: the rest only defines and
states. -/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq Breakdown.SmoothFlow

def tensorSq (V : Space → Space) (y : Space) : Fin 3 → Fin 3 → ℝ := fun j k => V y j * V y k

def heatDivConv (α t : ℝ) (F : Space → Fin 3 → Fin 3 → ℝ) (x : Space) : Space :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    (fun i => ∑ j : Fin 3, ∑ k : Fin 3, ∫ z, (projDivKernel α t i j k (x - z)).re * F z j k)

def farFieldOp (α a : ℝ) (F : Space → Fin 3 → Fin 3 → ℝ) (y : Space) : Space :=
  -∫ τ in Ioi (0 : ℝ), pushForward (axialRotation (a * τ))
    (scaleField α (Real.exp (-τ)) (heatDivConv α (1 - Real.exp (-τ)) F)) y

def profileField (U : X) : Space → Space := physField (symbolX U)

def HeatDivBoundStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (β b : ℝ) (j : ℕ), 0 ≤ β → β < 3 → 0 ≤ b → b ≤ β + 1 + j →
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ (F : Space → Fin 3 → Fin 3 → ℝ) (A B : ℝ), ContDiff ℝ j F →
      (∀ y, (1 + ‖y‖) ^ b * ‖iteratedFDeriv ℝ j F y‖ ≤ A) → (∀ y, (1 + ‖y‖) ^ β * ‖F y‖ ≤ B) →
      ∀ x, (1 + ‖x‖) ^ b * ‖iteratedFDeriv ℝ j (heatDivConv α t F) x‖ ≤ C * t ^ (-(1 / (2 * α))) * (A + B)

def FarFieldBoundStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a β b : ℝ) (j : ℕ), 0 ≤ β → β < 3 → 0 ≤ b → b ≤ β + 1 + j →
    b ≠ 2 * α - 1 + j →
    ∃ C : ℝ, ∀ (F : Space → Fin 3 → Fin 3 → ℝ) (A B : ℝ), ContDiff ℝ j F →
      (∀ y, (1 + ‖y‖) ^ b * ‖iteratedFDeriv ℝ j F y‖ ≤ A) → (∀ y, (1 + ‖y‖) ^ β * ‖F y‖ ≤ B) →
      ContDiff ℝ j (farFieldOp α a F) ∧
      ∀ y, (1 + ‖y‖) ^ (min b (2 * α - 1 + j)) * ‖iteratedFDeriv ℝ j (farFieldOp α a F) y‖ ≤ C * (A + B)

def ProfileFixedPointStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), IsWeakRotatingProfile α a U → HasAllMoments U →
    ∀ y, profileField U y = farFieldOp α a (tensorSq (profileField U)) y

def ProfileDecayBaseStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), IsWeakRotatingProfile α a U → HasAllMoments U →
    ∃ C : ℝ, ∀ y, ‖profileField U y‖ ≤ C * (1 + ‖y‖) ^ (-(2 * α - 1))

def ProfileDecayStepStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), IsWeakRotatingProfile α a U → HasAllMoments U →
    ∀ j : ℕ, (∀ i < j, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ i (profileField U) y‖ ≤
        C * (1 + ‖y‖) ^ (-(2 * α - 1 + i))) →
      ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ j (profileField U) y‖ ≤ C * (1 + ‖y‖) ^ (-(2 * α - 1 + j))

def ProfileDecay (α : ℝ) (U : X) : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ j (profileField U) y‖ ≤ C * (1 + ‖y‖) ^ (-(2 * α - 1 + j))

def PowerDecayStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), IsWeakRotatingProfile α a U → HasAllMoments U →
    ProfileDecay α U → ContDiff ℝ ∞ (fractionalPowerAt α (profileField U)) ∧
      ∀ j : ℕ, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ j (fractionalPowerAt α (profileField U)) y‖ ≤
        C * (1 + ‖y‖) ^ (-(4 * α - 1 + j))

def PressureDecayStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), IsWeakRotatingProfile α a U → HasAllMoments U →
    ProfileDecay α U → ∀ P : Space → ℝ, ContDiff ℝ ∞ P →
    (∀ y, rotatingProfileResidual α a 1 (profileField U) P y = 0) →
      ∀ j : ℕ, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ (j + 1) P y‖ ≤ C * (1 + ‖y‖) ^ (-(4 * α - 1 + j))

def ProfileNonzeroStatement : Prop :=
  ∀ (U : X), U ≠ 0 → HasAllMoments U → ∃ y, profileField U y ≠ 0

end Breakdown.FracCert

/-! ### Lemmas shared by several modules -/

namespace Breakdown.FracCert

section

open MeasureTheory Set Real
open scoped ENNReal ContDiff FourierTransform SchwartzMap

/-- For a vector field `V` on `ℝ³`, if `0 ≤ C` and `‖V y‖ ≤ C` for every `y`, then the tensor
`tensorSq V y`, with the entries `V y j * V y k`, has norm at most `C * C` at every `y`. The
norm is the largest absolute value of an entry, and `|V y j| ≤ ‖V y‖`. -/
theorem tensorSq_norm_le {V : Space → Space} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y, ‖V y‖ ≤ C) (y : Space) :
    ‖tensorSq V y‖ ≤ C * C := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hC0)).2 fun j => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hC0)).2 fun k => ?_
  rw [tensorSq, norm_mul]
  exact mul_le_mul ((PiLp.norm_apply_le _ _).trans (hC y)) ((PiLp.norm_apply_le _ _).trans (hC y))
    (norm_nonneg _) hC0

/-- If the vector field `V` on `ℝ³` is continuous, then the tensor field `tensorSq V`, with the
entries `V y j * V y k`, is continuous. Each entry is a product of two continuous coordinates. -/
theorem tensorSq_continuous {V : Space → Space} (hV : Continuous V) : Continuous (tensorSq V) := by
  unfold tensorSq
  refine continuous_pi fun j => continuous_pi fun k => ?_
  exact ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp hV)).mul
    ((continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp hV))

end

end Breakdown.FracCert
