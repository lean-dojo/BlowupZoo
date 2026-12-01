/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.RegularStatements
public import PDE.Analysis.Complex.Definitions

/-!
# The derivative of an integral in time is the integral of the derivatives

A derivative on the Fourier side can be taken under an integral in time with values in `X`: if
`G(s) = ∂^α F(s)` for all `s` in `(a, b)`, then `∫ G = ∂^α ∫ F`, the integrals taken from `a` to
`b`. This is `Breakdown.FarField.derivIntegral_holds`, the proposition `DerivIntegral`, for `F` and
`G` integrable on the interval. The proof cuts the monomial at a level `N`, where it is a bounded
multiplier that commutes with the integral, and then takes `N` large.
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed` uses it as a hypothesis of
`Breakdown.FarField.PicardDerivBoundOfCalculus`.

## Motivation

The Duhamel term of a mild solution is an integral in time with values in `X`. To
differentiate it the proof needs that a derivative on the Fourier side can be taken under the
integral: if `G(s) = ∂^α F(s)` for all `s`, then `∫ G = ∂^α ∫ F`. This is the proposition
`DerivIntegral`. It serves the regularity of an orbit in the proof that a weak profile gives
a profile, on the way from a cell system to the statement on the torus (question `unforced`).

## The idea

Multiplication by the monomial is not a bounded operator on `L²`, so it cannot be moved
through the integral directly. Cut the monomial `m` at the level `N`: `truncSymbol` is `m`
where `|m| ≤ N` and zero elsewhere, `truncCut` is the indicator of that set. Both are bounded
symbols and define bounded operators `P` and `Q` on `L²`, with `P F(s) = Q G(s)` for all `s`.
Bounded operators commute with the integral, so `P ∫ F = Q ∫ G`. At almost every `ξ` this
holds for all `N` at once. For `N ≥ |m(ξ)|` it reads `symX (∫ G) ξ = m(ξ) symX (∫ F) ξ`.

## Main results

* **all** `Breakdown.FarField.derivIntegral_holds`: the proposition `DerivIntegral`. For
  `a ≤ b` and `F, G : ℝ → X` integrable on the interval, if `IsDerivX α (F s) (G s)` for all
  `s` in `(a, b)`, then `IsDerivX α (∫ F) (∫ G)`, the integrals taken from `a` to `b`.
* **all** `Breakdown.FarField.Internal.DerivIntegral.truncate_eq`: under the same hypotheses,
  for every `N` and almost every `ξ`,
  `truncCut α N ξ · symX (∫ G) ξ = truncSymbol α N ξ · symX (∫ F) ξ`.
* **definition** `Breakdown.FarField.Internal.DerivIntegral.multOp`,
  `Breakdown.FarField.Internal.DerivIntegral.truncSymbol`,
  `Breakdown.FarField.Internal.DerivIntegral.truncCut`: the operator on `L²` of multiplication
  by a scalar symbol, and the two cut symbols.
* **general lemma** `Breakdown.FarField.Internal.DerivIntegral.multOp_ae`: for a measurable bounded
  symbol `c`, `multOp c f = c · f` almost everywhere.

There are 9 further lemmas on these symbols.

## Relations

`Breakdown.FarField.DerivIntegral` is defined in
`NavierStokes.Unforced.CertTorus.RegularStatements`. The theorem is used in
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed`, as a hypothesis of
`Breakdown.FarField.PicardDerivBoundOfCalculus`.

## What stays open

Nothing: the statement is proved for all integrable curves in `X`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.FarField

open Freq

namespace Internal.DerivIntegral

def multOp (c : Space → ℂ) : L2C →L[ℝ] L2C :=
  fieldOp (ContinuousLinearEquiv.refl ℝ Space) (fun ξ => cmul (c ξ))

/-- For a measurable bounded symbol `c`, `multOp c f = c · f` almost everywhere. -/
theorem multOp_ae {c : Space → ℂ} (hc : Measurable c) {C : ℝ} (hC : ∀ ξ, ‖c ξ‖ ≤ C)
    (f : L2C) : (multOp c f : Space → Coef) =ᵐ[volume] fun ξ => c ξ • f ξ := by
  have hm : AEStronglyMeasurable (fun ξ => cmul (c ξ)) volume :=
    Freq.continuous_cmul.comp_aestronglyMeasurable hc.aestronglyMeasurable
  have hb : ∀ ξ, ‖cmul (c ξ)‖ ≤ C := fun ξ => (Freq.norm_cmul_le _).trans (hC ξ)
  have h := Breakdown.Freq.fieldOpRealized (ContinuousLinearEquiv.refl ℝ Space) _ C hm hb f
  filter_upwards [h] with ξ hξ
  rw [multOp, hξ]
  rfl

def truncSymbol {n : ℕ} (α : Fin n → Fin 3) (N : ℕ) (ξ : Space) : ℂ :=
  if ‖monoSymbol α ξ‖ ≤ N then monoSymbol α ξ else 0

def truncCut {n : ℕ} (α : Fin n → Fin 3) (N : ℕ) (ξ : Space) : ℂ :=
  if ‖monoSymbol α ξ‖ ≤ N then 1 else 0

theorem measurable_truncSymbol {n : ℕ} (α : Fin n → Fin 3) (N : ℕ) :
    Measurable (truncSymbol α N) :=
  Measurable.ite (measurableSet_le (continuous_monoSymbol α).measurable.norm measurable_const)
    (continuous_monoSymbol α).measurable measurable_const

theorem measurable_truncCut {n : ℕ} (α : Fin n → Fin 3) (N : ℕ) :
    Measurable (truncCut α N) :=
  Measurable.ite (measurableSet_le (continuous_monoSymbol α).measurable.norm measurable_const)
    measurable_const measurable_const

theorem norm_truncSymbol_le {n : ℕ} (α : Fin n → Fin 3) (N : ℕ) (ξ : Space) :
    ‖truncSymbol α N ξ‖ ≤ N := by
  unfold truncSymbol
  split_ifs with h
  · exact h
  · simp

theorem norm_truncCut_le {n : ℕ} (α : Fin n → Fin 3) (N : ℕ) (ξ : Space) :
    ‖truncCut α N ξ‖ ≤ 1 := by
  unfold truncCut
  split_ifs <;> simp

/-- If `F, G : ℝ → X` are integrable on `[a, b]` and `IsDerivX α (F s) (G s)` for all `s` in
`(a, b)`, a truncated form of `IsDerivX α (∫ F) (∫ G)` holds. For every `N` and almost every `ξ`,
`truncCut α N ξ · symX (∫ G) ξ = truncSymbol α N ξ · symX (∫ F) ξ`, the integrals taken from `a` to
`b` with `a ≤ b`. -/
theorem truncate_eq {n : ℕ} (α : Fin n → Fin 3) (N : ℕ) (F G : ℝ → X) (a b : ℝ) (hab : a ≤ b)
    (hF : IntervalIntegrable F volume a b) (hG : IntervalIntegrable G volume a b)
    (hFG : ∀ s ∈ Ioo a b, IsDerivX α (F s) (G s)) :
    ∀ᵐ ξ ∂volume, truncCut α N ξ • symX (∫ s in a..b, G s) ξ =
      truncSymbol α N ξ • symX (∫ s in a..b, F s) ξ := by
  have hP := multOp_ae (measurable_truncSymbol α N) (norm_truncSymbol_le α N)
  have hQ := multOp_ae (measurable_truncCut α N) (norm_truncCut_le α N)
  let P : X →L[ℝ] L2C := multOp (truncSymbol α N) ∘L Sig.subtypeL
  let Q : X →L[ℝ] L2C := multOp (truncCut α N) ∘L Sig.subtypeL
  have hPx : ∀ x : X, P x = multOp (truncSymbol α N) (x : L2C) := fun x => rfl
  have hQx : ∀ x : X, Q x = multOp (truncCut α N) (x : L2C) := fun x => rfl
  have hpt : EqOn (fun s => P (F s)) (fun s => Q (G s)) (Ioo a b) := by
    intro s hs
    simp only [hPx, hQx]
    apply Lp.ext
    filter_upwards [hP (F s : L2C), hQ (G s : L2C), hFG s hs] with ξ h1 h2 h3
    rw [h1, h2]
    change truncSymbol α N ξ • symX (F s) ξ = truncCut α N ξ • symX (G s) ξ
    rw [h3]
    unfold truncSymbol truncCut
    split_ifs <;> simp
  have hint : P (∫ s in a..b, F s) = Q (∫ s in a..b, G s) := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm P hF,
      ← ContinuousLinearMap.intervalIntegral_comp_comm Q hG,
      intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hpt
  rw [hPx, hQx] at hint
  filter_upwards [hP ((∫ s in a..b, F s : X) : L2C), hQ ((∫ s in a..b, G s : X) : L2C)]
    with ξ h1 h2
  change truncCut α N ξ • ((∫ s in a..b, G s : X) : L2C) ξ =
    truncSymbol α N ξ • ((∫ s in a..b, F s : X) : L2C) ξ
  rw [← h1, ← h2, hint]

end Internal.DerivIntegral

open Internal.DerivIntegral in
/-- The proposition `DerivIntegral`. For `a ≤ b` and `F, G : ℝ → X` integrable on the interval, if
`IsDerivX α (F s) (G s)` for all `s` in `(a, b)`, then `IsDerivX α (∫ F) (∫ G)`, the integrals taken
from `a` to `b`. -/
theorem derivIntegral_holds : DerivIntegral := by
  intro n α F G a b hab hF hG hFG
  have h := ae_all_iff.2 fun N : ℕ => truncate_eq α N F G a b hab hF hG hFG
  filter_upwards [h] with ξ hξ
  obtain ⟨N, hN⟩ := exists_nat_ge ‖monoSymbol α ξ‖
  have e := hξ N
  unfold truncSymbol truncCut at e
  rw [ite_eq_left hN, ite_eq_left hN, one_smul] at e
  exact e

end Breakdown.FarField
