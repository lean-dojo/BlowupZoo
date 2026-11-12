/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.AcoefFloorAbs
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
# A floor for the growth coefficient in the recovered growth bands

In the recovered growth bands `acoef` of the new layer is at least `acoefLoPoint`: the previous
gradient times the sine of the smallest relative tilt, minus the base and the old mass, over
`N chiHiR` (`acoef_top_ge_of_inRecovered`). This floor gives the growth rate of the amplitude and so
the hit of the target.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace HitsFromBoxes

open Protocol BoxesGrowth

/-- The recovered old gradient mass `Σ (1 + aOldR) σ_k²` of the layers below the previous one. -/
@[expose] def oldMass (c : Consts) {n : ℕ} (F : Frozen n) : ℝ :=
  ∑ k : Fin (n + 1), if k.val + 2 ≤ n then (1 + c.aOldR) * F.sig k ^ 2 else 0

/-- The floor `((1 - aPrevR) σ² sin (vthTopLoR s) - |A0| - oldMass) / (N chiHiR)` for `acoef` of the
new layer. -/
@[expose] def acoefLoPoint (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n) : ℝ :=
  ((1 - c.aPrevR) * F.sig (prevIdx n) ^ 2 * Real.sin (c.vthTopLoR * F.s (Fin.last n)) -
    |P.A0| - oldMass c F) /
    (P.Nlay (Fin.last n) * c.chiHiR)

/-- For `n ≥ 1` the relative tilt of the top layer is the difference of the tilts of the top two
layers. -/
theorem relTilt_last {n : ℕ} (hn : 1 ≤ n) (P : Planting (n + 1)) (x : StageState (n + 1)) :
    relTilt P x (Fin.last n) = tiltChart P x (Fin.last n) - tiltChart P x (prevIdx n) := by
  unfold relTilt
  rw [dite_eq_right (show ¬ (Fin.last n).val = 0 by simp; omega)]
  have hidx : (⟨(Fin.last n).val - 1, by simp⟩ : Fin (n + 1)) = prevIdx n := by rfl
  rw [hidx]

/-- On `confining` every covector has vertical component at least `1/8`. -/
private theorem zeta2_ge_eighth_of_confining {c : Consts} {n : ℕ} {P : Planting (n + 1)}
    {F : Frozen n} {x : StageState (n + 1)} (hx : x ∈ confining c P F) (i : Fin (n + 1)) :
    (1 / 8 : ℝ) ≤ Readings.zeta P x i 1 := by
  rw [zeta_eq_adjT_of_mem_confining hx i]
  exact (hx.2 i).2.2.2.2.1.1

/-- On `confining` every covector points upwards. -/
theorem zeta2_pos_of_confining {c : Consts} {n : ℕ} {P : Planting (n + 1)} {F : Frozen n}
    {x : StageState (n + 1)} (hx : x ∈ confining c P F) (i : Fin (n + 1)) :
    0 < Readings.zeta P x i 1 :=
  lt_of_lt_of_le (by norm_num) (zeta2_ge_eighth_of_confining hx i)

/-- In the recovered growth bands, `acoefLoPoint ≤ acoef` for the new layer. -/
theorem acoef_top_ge_of_inRecovered (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n)
    (eta : ℝ → ℝ) (t : ℝ) (x : StageState (n + 1)) (hn : 1 ≤ n)
    (hη : ∀ τ : ℝ, 0 ≤ eta τ ∧ eta τ ≤ 1)
    (hw : Readings.ramp eta P t (prevIdx n) = 1) (hN : 0 < P.Nlay (Fin.last n))
    (haPrev : c.aPrevR ≤ 1) (hlo0 : 0 ≤ c.vthTopLoR * F.s (Fin.last n))
    (hhi : c.vthTopHiR * F.s (Fin.last n) ≤ Real.pi / 2)
    (hsig : ∀ k : Fin (n + 1), k.val + 1 ≤ n → 0 < F.sig k)
    (hnum : 0 ≤ (1 - c.aPrevR) * F.sig (prevIdx n) ^ 2 * Real.sin (c.vthTopLoR * F.s (Fin.last n)) -
      |P.A0| - oldMass c F)
    (hrec : (growthBoxes c P F).InRecovered x) :
    acoefLoPoint c P F ≤ Readings.acoef eta P t x (Fin.last n) := by
  have hrec' := (inRecovered_iff c P F x).1 hrec
  obtain ⟨ hconf, _, -, hvth, -, hchi, -, haprev, -, -, hold, - ⟩ := hrec'
  have hprevlt : prevIdx n < Fin.last n := by
    rw [Fin.lt_def]; simp [prevIdx]; omega
  have hK : ∑ k : Fin (n + 1), (if k < Fin.last n ∧ k ≠ prevIdx n then
      |Readings.ramp eta P t k * Readings.Aamp P x k| else 0) ≤ oldMass c F := by
    unfold oldMass
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hiff : (k < Fin.last n ∧ k ≠ prevIdx n) ↔ k.val + 2 ≤ n := by
      rw [Fin.lt_def, Ne, Fin.ext_iff]
      simp [prevIdx]
      omega
    by_cases hk : k.val + 2 ≤ n
    · rw [ite_eq_left (hiff.2 hk), ite_eq_left hk, abs_mul]
      obtain ⟨ -, hA ⟩ := hold k hk
      have hσ : 0 < F.sig k := hsig k (by omega)
      have hσ2 : 0 < F.sig k ^ 2 := by positivity
      have hA' : Readings.Aamp P x k = ampRatio P F.sig x k * F.sig k ^ 2 := by
        unfold ampRatio; field_simp
      have hAabs : |Readings.Aamp P x k| ≤ (1 + c.aOldR) * F.sig k ^ 2 := by
        rw [hA', abs_mul, abs_of_pos hσ2]
        exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [hA.1], hA.2⟩) hσ2.le
      have hwabs : |Readings.ramp eta P t k| ≤ 1 := by
        unfold Readings.ramp
        obtain ⟨ hη0, hη1 ⟩ := hη (P.Gam k * (t - P.tin k))
        rw [abs_le]
        exact ⟨by linarith, hη1⟩
      calc |Readings.ramp eta P t k| * |Readings.Aamp P x k| ≤ 1 * ((1 + c.aOldR) * F.sig k ^ 2) :=
            mul_le_mul hwabs hAabs (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [ite_eq_right (fun h ↦ hk (hiff.1 h)), ite_eq_right hk]
  have hσp : 0 < F.sig (prevIdx n) := hsig _ (by simp [prevIdx]; omega)
  have hAp : (1 - c.aPrevR) * F.sig (prevIdx n) ^ 2 ≤ Readings.Aamp P x (prevIdx n) := by
    have hA' : Readings.Aamp P x (prevIdx n) =
        ampRatio P F.sig x (prevIdx n) * F.sig (prevIdx n) ^ 2 := by
      unfold ampRatio; field_simp
    rw [hA']
    exact mul_le_mul_of_nonneg_right haprev.1 (sq_nonneg _)
  have hang : Real.arcsin (Readings.ehat P x (Fin.last n) 0) -
      Real.arcsin (Readings.ehat P x (prevIdx n) 0) =
      relTilt P x (Fin.last n) := by
    rw [relTilt_last hn]
    change tiltChart P x (Fin.last n) - tiltChart P x (prevIdx n) = _
    rfl
  have hsin : Real.sin (c.vthTopLoR * F.s (Fin.last n)) ≤ Real.sin (relTilt P x (Fin.last n)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (hvth.2.trans hhi) hvth.1
  have hsin0 : 0 ≤ Real.sin (c.vthTopLoR * F.s (Fin.last n)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hlo0 (by linarith [hvth.1, hvth.2, hhi, Real.pi_pos])
  have hfloor : (1 - c.aPrevR) * F.sig (prevIdx n) ^ 2 * Real.sin (c.vthTopLoR * F.s (Fin.last n)) ≤
      Readings.ramp eta P t (prevIdx n) * Readings.Aamp P x (prevIdx n) *
        Real.sin (Real.arcsin (Readings.ehat P x (Fin.last n) 0) -
          Real.arcsin (Readings.ehat P x (prevIdx n) 0)) := by
    rw [hw, one_mul, hang]
    have hA0 : 0 ≤ (1 - c.aPrevR) * F.sig (prevIdx n) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    exact mul_le_mul hAp hsin hsin0 (hA0.trans hAp)
  have hζ2 : 0 < Readings.zeta P x (Fin.last n) 1 := zeta2_pos_of_confining hconf _
  have hD : P.Nlay (Fin.last n) * ‖Readings.zeta P x (Fin.last n)‖ ≤
      P.Nlay (Fin.last n) * c.chiHiR :=
    mul_le_mul_of_nonneg_left hchi.2 hN.le
  unfold acoefLoPoint
  exact AcoefFloorAbs.acoef_floor_two eta P t x (Fin.last n) (prevIdx n) hprevlt _ _ _ hnum hζ2
    (zeta2_pos_of_confining hconf _) hN hD hfloor hK

end HitsFromBoxes
end StageAux
end Skeleton
end AffineCore
