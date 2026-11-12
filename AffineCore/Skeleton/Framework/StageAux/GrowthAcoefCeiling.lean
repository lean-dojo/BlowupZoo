/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.GrowthAdequate
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
import Mathlib.Tactic.Monotonicity.Lemmas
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
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Ceilings for the growth coefficient in the growth boxes

Upper bounds for the coefficient `acoef` of the new layer during growth. With the gradient ratio of
the previous layer, the relative tilt and the old gradients bounded, `acoef` is at most the previous
gradient times the sine of the largest relative tilt plus `|A0|` and the old mass, over `N` times
the smallest covector length (`acoef_top_le_of_ratios`). Applied to the recovered bands this gives
`acoefHiBox` (`acoef_top_le_box_of_inRecovered`), and to the assumed bands `acoefHiAssumed`
(`acoef_top_le_assumed`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace HitsFromBoxes

open Protocol BoxesGrowth

/-- A ceiling for the top acoef from positive second chart entries, a floor `chiLo` on the top
chart length, a window on the top tilt gap and the previous and old amplitude ratio windows. -/
private theorem acoef_top_le_of_ratios {n : ℕ} (P : Planting (n + 1)) (F : Frozen n) (eta : ℝ → ℝ)
    (t : ℝ) (x : StageState (n + 1)) (hn : 1 ≤ n) (hη : ∀ τ : ℝ, 0 ≤ eta τ ∧ eta τ ≤ 1)
    (hN : 0 < P.Nlay (Fin.last n)) (hsig : ∀ k : Fin (n + 1), k.val + 1 ≤ n → 0 < F.sig k)
    {chiLo vLo vHi aPrev aOld : ℝ} (hchiLo : 0 < chiLo) (hlo0 : 0 ≤ vLo * F.s (Fin.last n))
    (hhi : vHi * F.s (Fin.last n) ≤ Real.pi / 2)
    (hζ2 : 0 < Readings.zeta P x (Fin.last n) 1) (hζp2 : 0 < Readings.zeta P x (prevIdx n) 1)
    (hchi : chiLo ≤ ‖Readings.zeta P x (Fin.last n)‖)
    (hvth : vLo * F.s (Fin.last n) ≤ relTilt P x (Fin.last n) ∧
      relTilt P x (Fin.last n) ≤ vHi * F.s (Fin.last n))
    (haprev : 1 - aPrev ≤ ampRatio P F.sig x (prevIdx n) ∧
      ampRatio P F.sig x (prevIdx n) ≤ 1 + aPrev)
    (hold : ∀ i : Fin (n + 1), i.val + 2 ≤ n →
      1 - aOld ≤ ampRatio P F.sig x i ∧ ampRatio P F.sig x i ≤ 1 + aOld) :
    Readings.acoef eta P t x (Fin.last n) ≤
      ((1 + aPrev) * F.sig (prevIdx n) ^ 2 * Real.sin (vHi * F.s (Fin.last n)) + |P.A0| +
        ∑ k : Fin (n + 1), if k.val + 2 ≤ n then (1 + aOld) * F.sig k ^ 2 else 0) /
        (P.Nlay (Fin.last n) * chiLo) := by
  have hprevlt : prevIdx n < Fin.last n := by rw [Fin.lt_def]; simp [prevIdx]; omega
  have hℓ : 0 < P.Nlay (Fin.last n) * chiLo := mul_pos hN hchiLo
  have hℓfloor : P.Nlay (Fin.last n) * chiLo ≤
      P.Nlay (Fin.last n) * ‖Readings.zeta P x (Fin.last n)‖ :=
    mul_le_mul_of_nonneg_left hchi hN.le
  have hσp : 0 < F.sig (prevIdx n) := hsig _ (by simp [prevIdx]; omega)
  have hσ2 : 0 < F.sig (prevIdx n) ^ 2 := by positivity
  have hA' : Readings.Aamp P x (prevIdx n) =
      ampRatio P F.sig x (prevIdx n) * F.sig (prevIdx n) ^ 2 := by
    unfold ampRatio; field_simp
  have hAp : Readings.Aamp P x (prevIdx n) ≤ (1 + aPrev) * F.sig (prevIdx n) ^ 2 := by nlinarith
  have hang : Real.arcsin (Readings.ehat P x (Fin.last n) 0) -
      Real.arcsin (Readings.ehat P x (prevIdx n) 0) =
      relTilt P x (Fin.last n) := by
    rw [relTilt_last hn]; rfl
  have hsin : Real.sin (Real.arcsin (Readings.ehat P x (Fin.last n) 0) -
      Real.arcsin (Readings.ehat P x (prevIdx n) 0)) ≤
      Real.sin (vHi * F.s (Fin.last n)) := by
    rw [hang]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [hlo0, hvth.1, Real.pi_pos]) hhi hvth.2
  have hsinϑ0 : 0 ≤ Real.sin (Real.arcsin (Readings.ehat P x (Fin.last n) 0) -
      Real.arcsin (Readings.ehat P x (prevIdx n) 0)) := by
    rw [hang]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (hlo0.trans hvth.1)
        (by linarith [hvth.2, hhi, Real.pi_pos])
  have hw0 : 0 ≤ Readings.ramp eta P t (prevIdx n) := (hη _).1
  have hw1 : Readings.ramp eta P t (prevIdx n) ≤ 1 := (hη _).2
  have hpar0 : 0 ≤ (1 + aPrev) * F.sig (prevIdx n) ^ 2 := by cas
  have hceil : Readings.ramp eta P t (prevIdx n) * Readings.Aamp P x (prevIdx n) *
      Real.sin (Real.arcsin (Readings.ehat P x (Fin.last n) 0) -
        Real.arcsin (Readings.ehat P x (prevIdx n) 0)) ≤
      (1 + aPrev) * F.sig (prevIdx n) ^ 2 * Real.sin (vHi * F.s (Fin.last n)) := by
    by_cases hA0 : 0 ≤ Readings.Aamp P x (prevIdx n)
    · have h1 : Readings.ramp eta P t (prevIdx n) * Readings.Aamp P x (prevIdx n) ≤
          (1 + aPrev) * F.sig (prevIdx n) ^ 2 :=
        (mul_le_of_le_one_left hA0 hw1).trans hAp
      exact mul_le_mul h1 hsin hsinϑ0 ((mul_nonneg hw0 hA0).trans h1)
    · have hA0 : Readings.Aamp P x (prevIdx n) < 0 := lt_of_not_ge hA0
      have h1 : Readings.ramp eta P t (prevIdx n) * Readings.Aamp P x (prevIdx n) *
          Real.sin (Real.arcsin (Readings.ehat P x (Fin.last n) 0) -
            Real.arcsin (Readings.ehat P x (prevIdx n) 0)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hw0 hA0.le) hsinϑ0
      have h2 : 0 ≤ (1 + aPrev) * F.sig (prevIdx n) ^ 2 * Real.sin (vHi * F.s (Fin.last n)) :=
        mul_nonneg hpar0 (hsinϑ0.trans hsin)
      linarith
  have hK : ∑ k : Fin (n + 1), (if k < Fin.last n ∧ k ≠ prevIdx n then
      |Readings.ramp eta P t k * Readings.Aamp P x k| else 0) ≤ (∑ k : Fin (n + 1), if k.val + 2 ≤
          n then (1 + aOld) * F.sig k ^ 2 else 0) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hiff : (k < Fin.last n ∧ k ≠ prevIdx n) ↔ k.val + 2 ≤ n := by
      rw [Fin.lt_def, Ne, Fin.ext_iff]; simp [prevIdx]; omega
    by_cases hk : k.val + 2 ≤ n
    · rw [ite_eq_left (hiff.2 hk), ite_eq_left hk, abs_mul]
      have hA := hold k hk
      have hσ : 0 < F.sig k := hsig k (by omega)
      have hσk2 : 0 < F.sig k ^ 2 := by positivity
      have hAk : Readings.Aamp P x k = ampRatio P F.sig x k * F.sig k ^ 2 := by
        unfold ampRatio; field_simp
      have hAabs : |Readings.Aamp P x k| ≤ (1 + aOld) * F.sig k ^ 2 := by
        rw [hAk, abs_mul, abs_of_pos hσk2]
        exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [hA.1], hA.2⟩) hσk2.le
      have hwabs : |Readings.ramp eta P t k| ≤ 1 := by
        obtain ⟨ hη0, hη1 ⟩ := hη (P.Gam k * (t - P.tin k))
        unfold Readings.ramp
        rw [abs_le]; exact ⟨by linarith, hη1⟩
      calc |Readings.ramp eta P t k| * |Readings.Aamp P x k| ≤ 1 * ((1 + aOld) * F.sig k ^ 2) :=
            mul_le_mul hwabs hAabs (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [ite_eq_right (fun h ↦ hk (hiff.1 h)), ite_eq_right hk]
  have hK0 : 0 ≤ (∑ k : Fin (n + 1), if k.val + 2 ≤ n then (1 + aOld) * F.sig k ^ 2 else 0) :=
    le_trans (Finset.sum_nonneg fun k _ ↦ by split_ifs; exacts [abs_nonneg _, le_rfl]) hK
  have hnum : 0 ≤ (1 + aPrev) * F.sig (prevIdx n) ^ 2 * Real.sin (vHi * F.s (Fin.last n)) + |P.A0| +
      (∑ k : Fin (n + 1), if k.val + 2 ≤ n then (1 + aOld) * F.sig k ^ 2 else 0) :=
    add_nonneg (add_nonneg (mul_nonneg hpar0 (hsinϑ0.trans hsin)) (abs_nonneg _)) hK0
  exact SteerAcoefState.acoef_ceiling_two eta P t x (Fin.last n) (prevIdx n) hprevlt _ _ _ hℓ hnum
      hζ2 hζp2 hN hℓfloor
    hceil hK


/-- In the recovered growth bands, `acoef` of the new layer is at most
`GrowthAdequate.acoefHiBox`. -/
theorem acoef_top_le_box_of_inRecovered (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n)
    (eta : ℝ → ℝ) (t : ℝ) (x : StageState (n + 1)) (hn : 1 ≤ n)
    (hη : ∀ τ : ℝ, 0 ≤ eta τ ∧ eta τ ≤ 1)
    (hN : 0 < P.Nlay (Fin.last n)) (hchiLo : 0 < c.chiLoR)
    (hsig : ∀ k : Fin (n + 1), k.val + 1 ≤ n → 0 < F.sig k)
    (hlo0 : 0 ≤ c.vthTopLoR * F.s (Fin.last n)) (hhi : c.vthTopHiR * F.s (Fin.last n) ≤ Real.pi / 2)
    (hrec : (growthBoxes c P F).InRecovered x) :
    Readings.acoef eta P t x (Fin.last n) ≤ GrowthAdequate.acoefHiBox c P F := by
  obtain ⟨hconf, -, -, hvth, -, hchi, -, haprev, -, -, hold, -⟩ := (inRecovered_iff c P F x).1 hrec
  exact acoef_top_le_of_ratios P F eta t x hn hη hN hsig hchiLo hlo0 hhi
      (zeta2_pos_of_confining hconf _)
    (zeta2_pos_of_confining hconf _) hchi.1 hvth haprev (fun i hi ↦ (hold i hi).2)

/-- The assumed old gradient mass `Σ (1 + aOldA) σ_k²` over the layers below the previous one. -/
@[expose] def oldMassA (c : Consts) {n : ℕ} (F : Frozen n) : ℝ :=
  ∑ k : Fin (n + 1), if k.val + 2 ≤ n then (1 + c.aOldA) * F.sig k ^ 2 else 0

/-- Upper bound for `acoef` of the new layer in the assumed growth bands. -/
@[expose] def acoefHiAssumed (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n) : ℝ :=
  ((1 + c.aPrevA) * F.sig (prevIdx n) ^ 2 * Real.sin (c.vthTopHiA * F.s (Fin.last n)) +
    |P.A0| + oldMassA c F) /
    (P.Nlay (Fin.last n) * c.chiLoA)

/-- In the assumed growth bands, `acoef` of the new layer is at most `acoefHiAssumed`. -/
theorem acoef_top_le_assumed (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n)
    (eta : ℝ → ℝ) (t : ℝ) (x : StageState (n + 1)) (hn : 1 ≤ n)
    (hη : ∀ τ : ℝ, 0 ≤ eta τ ∧ eta τ ≤ 1)
    (hN : 0 < P.Nlay (Fin.last n)) {th : StageField.Thresholds} (hz2th : 0 ≤ th.z2Lo)
    (hU : x ∈ StageField.Uopen th P) (hchiLo : 0 < c.chiLoA)
    (hsig : ∀ k : Fin (n + 1), k.val + 1 ≤ n → 0 < F.sig k)
    (hlo0 : 0 ≤ c.vthTopLoA * F.s (Fin.last n)) (hhi : c.vthTopHiA * F.s (Fin.last n) ≤ Real.pi / 2)
    (hass : (growthBoxes c P F).InAssumed x) :
    Readings.acoef eta P t x (Fin.last n) ≤ acoefHiAssumed c P F := by
  obtain ⟨-, -, hvth, -, hchi, -, haprev, -, -, hold, -⟩ := (inAssumed_iff c P F x).1 hass
  exact acoef_top_le_of_ratios P F eta t x hn hη hN hsig hchiLo hlo0 hhi
    (hz2th.trans_lt ((hU (Fin.last n)).2.2 (by simp)))
    (hz2th.trans_lt ((hU (prevIdx n)).2.2 (by simp [prevIdx]; omega))) hchi.1 hvth haprev
    (fun i hi ↦ (hold i hi).2)

end HitsFromBoxes
end StageAux
end Skeleton
end AffineCore
