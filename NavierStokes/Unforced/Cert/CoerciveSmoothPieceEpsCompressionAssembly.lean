/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsRestDefs
import PDE.Analysis.Complex.Numbers

/-!
# From a compression of a product to a bound of its pairing with the curl modes

At a point `(σ, y)`, let modes `c_ι` satisfy `|Z_ι - c_ι| ≤ E_ι` for `ι ∈ ±T`, with `Z_ι` the modes
of a field, and let their pairing with the modes `ω_ι` of `curl v` be at most `K` in absolute value.
`Breakdown.Coercive.Internal.SmoothPieceEpsCompression.assemble` shows that the series of
`restPart T wt v Z` is summable, with sum bounded by `Σ_ι wt |ω_ι| E_ι + K`. It assumes `wt y ≥ 0`,
`E ≥ 0` and that the pairing and `Σ_ι wt |ω_ι| E_ι` converge.
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompression` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps` use it.

## Motivation

A compression of a product gives modes `c_ι` that are close to the modes of the product on
the piece and whose pairing with the curl modes is bounded. How does this bound the pairing
of the product itself? This module proves the step, once for all four products of the curl
estimate. It serves the coercive theorems (chains coercive and cell; question `unforced`).

## The idea

Fix a point `(σ, y)`. The term of the mode `ι` is
`restPart = Re(i sgn_T(ι) wt ω_ι · conj Z_ι)` with `ω_ι` the mode of `curl v`. Write
`Z_ι = c_ι + (Z_ι - c_ι)`. The term vanishes outside `±T`, and on `±T` the second part is at
most `wt |ω_ι| E_ι` by the inequality of Cauchy and Schwarz, when `|Z_ι - c_ι| ≤ E_ι`. If the
series of `wt |ω_ι| E_ι` and the series of the terms with `c_ι` are summable, so is the
series of `restPart`, and its sum differs from the sum with `c_ι` by at most
`Σ_ι wt |ω_ι| E_ι`.

## Main results

* **general lemma** `Breakdown.Coercive.Internal.SmoothPieceEpsCompression.assemble`: let
  `wt y ≥ 0`, `E ≥ 0`, `|Z_ι - c_ι| ≤ E_ι` for `ι ∈ ±T`, the series of `wt |ω_ι| E_ι` summable, the
  series of `Re(i sgn_T(ι) wt ω_ι · conj c_ι)` summable with sum of absolute value at most `K`. Then
  the series of `restPart T wt v Z` is summable, and its sum and minus its sum are at most
  `Σ_ι wt |ω_ι| E_ι + K`.
* **general lemma** `Breakdown.Coercive.Internal.SmoothPieceEpsCompression.term_abs_le`:
  `|Re(i sgn_T(ι) wt ω_ι · conj u)| ≤ ind(ι ∈ ±T) wt |ω_ι| |u|` for `wt y ≥ 0`.
* **general lemma** `Breakdown.Coercive.Internal.SmoothPieceEpsCompression.ind_nonneg`,
  `Breakdown.Coercive.Internal.SmoothPieceEpsCompression.ind_le_one`: the indicator of `±T`
  lies in `[0, 1]`.

The module has no further public declarations.

## Relations

The module imports the definitions `Breakdown.Coercive.Internal.SmoothPieceEpsCore.restPart`
and `Breakdown.Coercive.Internal.SmoothPieceEpsCore.vortMode` of
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsRestDefs`.
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompression` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps` use the assembly lemma.

## What stays open

Nothing: the lemmas are proved as stated. The existence of the modes `c_ι` is a hypothesis
here.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothPieceEpsCompression

open Internal.SmoothPieceEpsCore

theorem ind_nonneg (T : Set (ℤ × ℤ)) (ι : ℤ × ℤ) : 0 ≤ ModeWeights.ind (PieceWeights.inPiece T ι) := by
  unfold ModeWeights.ind; split_ifs <;> norm_num

theorem ind_le_one (T : Set (ℤ × ℤ)) (ι : ℤ × ℤ) : ModeWeights.ind (PieceWeights.inPiece T ι) ≤ 1 := by
  unfold ModeWeights.ind; split_ifs <;> norm_num

/-- For `wt y ≥ 0`, `|Re(i sgn_T(ι) wt ω_ι · conj u)| ≤ ind(ι ∈ ±T) wt |ω_ι| |u|`. Here
`ω_ι = vortMode v ι σ y`, `u` is a complex vector, and `sgn_T(ι) = PieceWeights.sgn T ι` is `1` on
`T`, `-1` on `-T` and `0` elsewhere. -/
theorem term_abs_le (T : Set (ℤ × ℤ)) (wt : Space → ℝ) (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ)
    (y : Space) (u : Fin 3 → ℂ) (hwt : 0 ≤ wt y) :
    |(Complex.I * ((PieceWeights.sgn T ι * wt y : ℝ) : ℂ) * cdot (vortMode v ι σ y) u).re|
      ≤ ModeWeights.ind (PieceWeights.inPiece T ι) * wt y * vortAmp (gradField v) ι σ y
        * Real.sqrt (cnormSq u) := by
  refine (abs_re_I_mul_le _ _).trans ?_
  rw [abs_mul, abs_sgn_eq_ind, abs_of_nonneg hwt, mul_assoc _ (vortAmp _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (Internal.Field.norm_cdot_le_sqrt _ _)
    (mul_nonneg (ind_nonneg T ι) hwt)

/-- If `|Z_ι - c_ι| ≤ E_ι` for `ι ∈ ±T`, the series of `restPart T wt v Z` is summable, and its sum
and minus its sum are at most `Σ_ι wt |ω_ι| E_ι + K`. It also assumes `wt y ≥ 0`, `E ≥ 0`, the
series of `wt |ω_ι| E_ι` summable, and the series of `Re(i sgn_T(ι) wt ω_ι · conj c_ι)` summable
with sum of absolute value at most `K`. Here `ω_ι = vortMode v ι σ y`, `Z_ι = modeVel ι Z σ y`, and
`restPart T wt v Z ι σ y = Re(i sgn_T(ι) wt ω_ι · conj Z_ι)`. -/
theorem assemble (T : Set (ℤ × ℤ)) (wt : Space → ℝ) (v Z : ℝ → Space → Space) (σ : ℝ) (y : Space)
    (c : ℤ × ℤ → Fin 3 → ℂ) (E : ℤ × ℤ → ℝ) (K : ℝ) (hwt : 0 ≤ wt y) (hE0 : ∀ ι, 0 ≤ E ι)
    (hE : ∀ ι, PieceWeights.inPiece T ι → Real.sqrt (cnormSq (modeVel ι Z σ y - c ι)) ≤ E ι)
    (hEs : Summable (fun ι => wt y * vortAmp (gradField v) ι σ y * E ι))
    (hcs : Summable (fun ι =>
      (Complex.I * ((PieceWeights.sgn T ι * wt y : ℝ) : ℂ) * cdot (vortMode v ι σ y) (c ι)).re))
    (hcK : |∑' ι, (Complex.I * ((PieceWeights.sgn T ι * wt y : ℝ) : ℂ) * cdot (vortMode v ι σ y) (c ι)).re|
      ≤ K) :
    Summable (fun ι => restPart T wt v Z ι σ y) ∧
      -(∑' ι, restPart T wt v Z ι σ y) ≤ (∑' ι, wt y * vortAmp (gradField v) ι σ y * E ι) + K ∧
      (∑' ι, restPart T wt v Z ι σ y) ≤ (∑' ι, wt y * vortAmp (gradField v) ι σ y * E ι) + K := by
  set p : ℤ × ℤ → ℝ := fun ι =>
    (Complex.I * ((PieceWeights.sgn T ι * wt y : ℝ) : ℂ) * cdot (vortMode v ι σ y) (c ι)).re
  set d : ℤ × ℤ → ℝ := fun ι =>
    (Complex.I * ((PieceWeights.sgn T ι * wt y : ℝ) : ℂ) * cdot (vortMode v ι σ y) (modeVel ι Z σ y - c ι)).re
  have hsplit : ∀ ι, restPart T wt v Z ι σ y = p ι + d ι := by
    intro ι
    simp only [restPart, p, d, cdot_sub, mul_sub, Complex.sub_re]
    ring
  have hd : ∀ ι, |d ι| ≤ wt y * vortAmp (gradField v) ι σ y * E ι := by
    intro ι
    refine (term_abs_le T wt v ι σ y _ hwt).trans ?_
    have ha : 0 ≤ vortAmp (gradField v) ι σ y := Real.sqrt_nonneg _
    by_cases hi : PieceWeights.inPiece T ι
    · have h1 : ModeWeights.ind (PieceWeights.inPiece T ι) = 1 := by
        unfold ModeWeights.ind; rw [ite_eq_left hi]
      rw [h1, one_mul]
      exact mul_le_mul_of_nonneg_left (hE ι hi) (mul_nonneg hwt ha)
    · have h0 : ModeWeights.ind (PieceWeights.inPiece T ι) = 0 := by
        unfold ModeWeights.ind; rw [ite_eq_right hi]
      rw [h0, zero_mul, zero_mul, zero_mul]
      exact mul_nonneg (mul_nonneg hwt ha) (hE0 ι)
  have hds : Summable d := (hEs.of_nonneg_of_le (fun ι => abs_nonneg _) hd).of_abs
  have hrs : Summable (fun ι => restPart T wt v Z ι σ y) := by
    have e : (fun ι => restPart T wt v Z ι σ y) = fun ι => p ι + d ι := funext hsplit
    rw [e]
    exact hcs.add hds
  have hsum : ∑' ι, restPart T wt v Z ι σ y = (∑' ι, p ι) + ∑' ι, d ι := by
    rw [tsum_congr hsplit, hcs.tsum_add hds]
  have hdab : |∑' ι, d ι| ≤ ∑' ι, wt y * vortAmp (gradField v) ι σ y * E ι := by
    have h1 : ‖∑' ι, d ι‖ ≤ ∑' ι, ‖d ι‖ := norm_tsum_le_tsum_norm hds.norm
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans (hds.abs.tsum_le_tsum hd hEs)
  have hpK : |∑' ι, p ι| ≤ K := hcK
  refine ⟨hrs, ?_, ?_⟩
  · rw [hsum]
    linarith [neg_abs_le (∑' ι, p ι), neg_abs_le (∑' ι, d ι)]
  · rw [hsum]
    linarith [le_abs_self (∑' ι, p ι), le_abs_self (∑' ι, d ι)]

end Internal.SmoothPieceEpsCompression

end Coercive

end Breakdown
