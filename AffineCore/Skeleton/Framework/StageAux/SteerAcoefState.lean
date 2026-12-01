/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.PlantFacts

import AffineCore.Skeleton.Framework.StageAux.AcoefFloorAbs
public import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
import AffineCore.Skeleton.Framework.StageAux.RecoverG
import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.RecoverBLeaves
import CAS.CEGA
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
# The coefficient of the top layer during the steer

We bound the coefficient `a` of the newest layer at any state in the assumed steer boxes. The
numerator `-⟨ζ^⊥, Gbelow⟩` splits into the contribution of the previous layer, which is
`ramp · Aamp · sin` of the tilt gap, the base amplitude `|A0|`, and the old layers further down,
whose ramped amplitudes add up to at most the carried old mass `oldMassS`. Dividing by the chart
length gives the floor `acoefLoSteer` and the ceiling `acoefHiSteer` (`acoef_top_ge_steer`,
`acoef_top_le_steer`).

The slope `Omega / Theta` of a layer is bounded from above when `a ≥ 0` and `b` is bounded, since
`slope' = b - a slope^2` (`slope_le_of_bcoef_le`, `slope_le_two_phase`). `slopeHiSteer` is the
resulting ceiling on the top slope during the steer.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SteerAcoefState

open Protocol BoxesGeneric GrowthReadings

/-- The carried old mass of stage `j`: the sum of `(1 + aOldTolA) σ_k^2` over the layers `k` with
`k + 2 ≤ j`. -/
@[expose] def oldMassS (cS : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : ℝ :=
  ∑ k : Fin (j + 1), if k.val + 2 ≤ j then (1 + cS.carried.aOldTolA) * sigAt pd k ^ 2 else 0

/-- The floor of the top coefficient `a` during the steer:
`((1 - aPrevTolA) σ_{j-1}^2 sin(vthTopLoA s_j) - |A0| - oldMassS) / (N lenHiA)`, with `s_j` the tilt
scale of the stage. -/
@[expose] def acoefLoSteer (cS : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : ℝ :=
  ((1 - cS.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 * Real.sin (cS.vthTopLoA * tiltScaleAt pd j) -
    |(setupAt pd j).P.A0| - oldMassS cS pd j) /
    ((setupAt pd j).inp.Nlay * cS.lenHiA)

/-- The ceiling of the top coefficient `a` during the steer:
`((1 + aPrevTolA) σ_{j-1}^2 sin(vthTopHiA s_j) + |A0| + oldMassS) / (N lenLoA)`. -/
@[expose] def acoefHiSteer (cS : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : ℝ :=
  ((1 + cS.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 * Real.sin (cS.vthTopHiA * tiltScaleAt pd j) +
    |(setupAt pd j).P.A0| + oldMassS cS pd j) / ((setupAt pd j).inp.Nlay * cS.lenLoA)

/-- For layers `p < i` with positive vertical covector components, the numerator `-⟨ζ_i^⊥, Gbelow⟩`
is at most `‖ζ_i‖ (ramp_p Aamp_p sin(gap) + |A0| + K)`, where the gap is the difference of the tilt
angles of `ζ_i` and `ζ_p` and `K` bounds the ramped amplitudes of the other layers below `i`. -/
private theorem neg_inner_perp_Gbelow_le_two {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (y : StageState m)
    (i p : Fin m) (hp : p < i) (K : ℝ)
    (hζ2 : 0 < Readings.zeta P y i 1) (hζp2 : 0 < Readings.zeta P y p 1)
    (hK : ∑ k : Fin m, (if k < i ∧
      k ≠ p then |Readings.ramp eta P t k * Readings.Aamp P y k| else 0) ≤ K) :
    -(inner ℝ (Mat2.perp (Readings.zeta P y i)) (Readings.Gbelow eta P t y (i.val + 1))) ≤
      ‖Readings.zeta P y i‖ * (Readings.ramp eta P t p * Readings.Aamp P y p *
        Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin (Readings.ehat P y p 0)) +
          |P.A0| + K) := by
  have h := (abs_le.1
    (AcoefFloorAbs.abs_neg_inner_perp_Gbelow_sub_le_two eta P t y i p hp K hζ2 hζp2 hK)).2
  linarith

/-- A ceiling `a_i ≤ (g + |A0| + K) / ℓ` for a ceiling `g` on the term of layer `p`, a bound `K` on
the other layers and a floor `ℓ` on `N_i ‖ζ_i‖`. -/
theorem acoef_ceiling_two {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (y : StageState m)
    (i p : Fin m) (hp : p < i) (g K ℓ : ℝ) (hℓ : 0 < ℓ) (hnum : 0 ≤ g + |P.A0| + K)
    (hζ2 : 0 < Readings.zeta P y i 1) (hζp2 : 0 < Readings.zeta P y p 1)
    (hN : 0 < P.Nlay i) (hℓfloor : ℓ ≤ P.Nlay i * ‖Readings.zeta P y i‖)
    (hceil : Readings.ramp eta P t p * Readings.Aamp P y p *
        Real.sin (Real.arcsin (Readings.ehat P y i 0) - Real.arcsin (Readings.ehat P y p 0)) ≤ g)
    (hK : ∑ k : Fin m, (if k < i ∧
      k ≠ p then |Readings.ramp eta P t k * Readings.Aamp P y k| else 0) ≤ K) :
    Readings.acoef eta P t y i ≤ (g + |P.A0| + K) / ℓ := by
  have hζ : Readings.zeta P y i ≠ 0 := fun h ↦ by rw [h] at hζ2; exact lt_irrefl _ hζ2
  have hn : 0 < ‖Readings.zeta P y i‖ := norm_pos_iff.2 hζ
  have hG := neg_inner_perp_Gbelow_le_two eta P t y i p hp K hζ2 hζp2 hK
  unfold Readings.acoef
  calc -(inner ℝ (Mat2.perp (Readings.zeta P y i)) (Readings.Gbelow eta P t y (i.val + 1))) /
        (P.Nlay i * ‖Readings.zeta P y i‖ ^ 2)
      ≤ ‖Readings.zeta P y i‖ * (g + |P.A0| + K) / (P.Nlay i * ‖Readings.zeta P y i‖ ^ 2) := by
        refine div_le_div_of_nonneg_right (hG.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) hn.le
    _ = (g + |P.A0| + K) / (P.Nlay i * ‖Readings.zeta P y i‖) := by field_simp
    _ ≤ (g + |P.A0| + K) / ℓ := div_le_div_of_nonneg_left hnum hℓ hℓfloor

/-- The ramped amplitudes of the layers below the previous one add up to at most the carried
old mass. -/
private theorem sum_abs_ramp_Aamp_old_le (c : CarriedConsts) (pd : ProtocolData) (j : ℕ) (t : ℝ)
    (x : StageState (j + 1)) (hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1)
    (hsig : ∀ k : Fin (j + 1), k.val + 1 ≤ j → 0 < sigAt pd k)
    (hold : ∀ i : Fin (j - 1), (spec_AratioOld c pd j i).lo ≤ (spec_AratioOld c pd j i).f x ∧
      (spec_AratioOld c pd j i).f x ≤ (spec_AratioOld c pd j i).hi) :
    ∑ k : Fin (j + 1), (if k < Fin.last j ∧ k ≠ prevIdx j then
      |Readings.ramp pd.pr.eta (setupAt pd j).P t k * Readings.Aamp (setupAt pd j).P x k| else 0) ≤
      ∑ k : Fin (j + 1), if k.val + 2 ≤ j then (1 + c.aOldTolA) * sigAt pd k ^ 2 else 0 := by
  set Q := (setupAt pd j).P
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hiff : (k < Fin.last j ∧ k ≠ prevIdx j) ↔ k.val + 2 ≤ j := by
    rw [Fin.lt_def, Ne, Fin.ext_iff]; simp [prevIdx]; omega
  by_cases hk : k.val + 2 ≤ j
  · rw [ite_eq_left (hiff.2 hk), ite_eq_left hk, abs_mul]
    have hold := hold ⟨k.val, by omega⟩
    have hkk : (⟨(⟨k.val, by omega⟩ : Fin (j - 1)).val, by omega⟩ : Fin (j + 1)) = k := Fin.ext rfl
    change 1 - c.aOldTolA ≤ Readings.Aamp Q x ⟨k.val, _⟩ / sigAt pd k.val ^ 2 ∧
      Readings.Aamp Q x ⟨k.val, _⟩ / sigAt pd k.val ^ 2 ≤ 1 + c.aOldTolA at hold
    rw [hkk] at hold
    have hσ : 0 < sigAt pd k := hsig k (by omega)
    have hσk2 : 0 < sigAt pd k ^ 2 := by positivity
    have hAabs : |Readings.Aamp Q x k| ≤ (1 + c.aOldTolA) * sigAt pd k ^ 2 := by
      have hA' : Readings.Aamp Q x k = (Readings.Aamp Q x k / sigAt pd k ^ 2) * sigAt pd k ^ 2 := by
        field_simp
      rw [hA', abs_mul, abs_of_pos hσk2]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [hold.1], hold.2⟩) hσk2.le
    have hwabs : |Readings.ramp pd.pr.eta Q t k| ≤ 1 := by
      unfold Readings.ramp
      obtain ⟨hη0, hη1⟩ := hη (Q.Gam k * (t - Q.tin k))
      rw [abs_le]; exact ⟨by linarith, hη1⟩
    calc |Readings.ramp pd.pr.eta Q t k| * |Readings.Aamp Q x k| ≤
          1 * ((1 + c.aOldTolA) * sigAt pd k ^ 2) :=
        mul_le_mul hwabs hAabs (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  · rw [ite_eq_right (fun h ↦ hk (hiff.1 h)), ite_eq_right hk]

/-- A floor for the top acoef at full previous ramp from a window `[lo, hi]` on the top tilt gap,
the carried bounds on the previous and old amplitude ratios and a ceiling `ℓ` on the top chart
length. -/
theorem acoef_top_ge_of_bounds (c : CarriedConsts) (pd : ProtocolData) (j : ℕ) (hj : 1 ≤ j)
    (t : ℝ) (x : StageState (j + 1)) (hz2th : 0 ≤ pd.th.z2Lo)
    (hU : x ∈ StageField.Uopen pd.th (setupAt pd j).P)
    (hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1)
    (hw : Readings.ramp pd.pr.eta (setupAt pd j).P t (prevIdx j) = 1)
    (hN : 0 < (setupAt pd j).inp.Nlay)
    (hNP : (setupAt pd j).P.Nlay (Fin.last j) = (setupAt pd j).inp.Nlay)
    (haPrev : c.aPrevTolA ≤ 1)
    (hsig : ∀ k : Fin (j + 1), k.val + 1 ≤ j → 0 < sigAt pd k)
    {lo hi ℓ : ℝ} (hang0 : 0 ≤ lo) (hangHi : hi ≤ Real.pi / 2)
    (hϑ : lo ≤ varthetaIdx (setupAt pd j).P x (Fin.last j) ∧
      varthetaIdx (setupAt pd j).P x (Fin.last j) ≤ hi)
    (haprev : (specAratioPrev c pd j).lo ≤ (specAratioPrev c pd j).f x ∧
      (specAratioPrev c pd j).f x ≤ (specAratioPrev c pd j).hi)
    (hold : ∀ i : Fin (j - 1), (spec_AratioOld c pd j i).lo ≤ (spec_AratioOld c pd j i).f x ∧
      (spec_AratioOld c pd j i).f x ≤ (spec_AratioOld c pd j i).hi)
    (hlen : ‖Readings.zeta (setupAt pd j).P x (Fin.last j)‖ ≤ ℓ)
    (hnum : 0 ≤ (1 - c.aPrevTolA) * sigAt pd (j - 1) ^ 2 * Real.sin lo - |(setupAt pd j).P.A0| -
      ∑ k : Fin (j + 1), if k.val + 2 ≤ j then (1 + c.aOldTolA) * sigAt pd k ^ 2 else 0) :
    ((1 - c.aPrevTolA) * sigAt pd (j - 1) ^ 2 * Real.sin lo - |(setupAt pd j).P.A0| -
        ∑ k : Fin (j + 1), if k.val + 2 ≤ j then (1 + c.aOldTolA) * sigAt pd k ^ 2 else 0) /
      ((setupAt pd j).inp.Nlay * ℓ) ≤
        Readings.acoef pd.pr.eta (setupAt pd j).P t x (Fin.last j) := by
  set Q := (setupAt pd j).P
  have hprevlt : prevIdx j < Fin.last j := by rw [Fin.lt_def]; simp [prevIdx]; omega
  have hζ2 : 0 < Readings.zeta Q x (Fin.last j) 1 :=
    hz2th.trans_lt ((hU (Fin.last j)).2.2 (by simp))
  have hζp2 : 0 < Readings.zeta Q x (prevIdx j) 1 :=
    hz2th.trans_lt ((hU (prevIdx j)).2.2 (by simp [prevIdx]; omega))
  have hσp : 0 < sigAt pd (j - 1) := by
    have := hsig (prevIdx j) (by simp [prevIdx]; omega)
    simpa [prevIdx] using this
  have hAp : (1 - c.aPrevTolA) * sigAt pd (j - 1) ^ 2 ≤ Readings.Aamp Q x (prevIdx j) := by
    have hσ2 : 0 < sigAt pd (j - 1) ^ 2 := by positivity
    have h := haprev.1
    change 1 - c.aPrevTolA ≤ Readings.Aamp Q x (prevIdx j) / sigAt pd (j - 1) ^ 2 at h
    rwa [le_div_iff₀ hσ2] at h
  have hdiff : varthetaIdx Q x (Fin.last j) = tiltIdx Q x (Fin.last j) - tiltIdx Q x (prevIdx j) :=
    RecoverBLeaves.varthetaIdx_last hj _ _
  have hsin : Real.sin lo ≤
      Real.sin (Real.arcsin (Readings.ehat Q x (Fin.last j) 0) -
        Real.arcsin (Readings.ehat Q x (prevIdx j) 0)) := by
    rw [show Real.arcsin (Readings.ehat Q x (Fin.last j) 0) -
        Real.arcsin (Readings.ehat Q x (prevIdx j) 0) =
      varthetaIdx Q x (Fin.last j) from hdiff.symm]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (hϑ.2.trans hangHi) hϑ.1
  have hsin0 : 0 ≤ Real.sin lo :=
    Real.sin_nonneg_of_nonneg_of_le_pi hang0 (by linarith [hϑ.1, hϑ.2, hangHi, Real.pi_pos])
  have hfloor : (1 - c.aPrevTolA) * sigAt pd (j - 1) ^ 2 * Real.sin lo ≤
      Readings.ramp pd.pr.eta Q t (prevIdx j) * Readings.Aamp Q x (prevIdx j) *
        Real.sin (Real.arcsin (Readings.ehat Q x (Fin.last j) 0) -
          Real.arcsin (Readings.ehat Q x (prevIdx j) 0)) := by
    rw [hw, one_mul]
    have hA0 : 0 ≤ (1 - c.aPrevTolA) * sigAt pd (j - 1) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    exact mul_le_mul hAp hsin hsin0 (hA0.trans hAp)
  have hNpos : 0 < Q.Nlay (Fin.last j) := by rw [hNP]; exact hN
  have hD : Q.Nlay (Fin.last j) * ‖Readings.zeta Q x (Fin.last j)‖ ≤
      (setupAt pd j).inp.Nlay * ℓ := by
    cas
  exact AcoefFloorAbs.acoef_floor_two pd.pr.eta Q t x (Fin.last j) (prevIdx j) hprevlt _ _ _ hnum
      hζ2 hζp2 hNpos hD
    hfloor (sum_abs_ramp_Aamp_old_le c pd j t x hη hsig hold)

/-- In the assumed steer boxes of stage `j ≥ 1`, with a nonnegative numerator, the top coefficient
is at least `acoefLoSteer`. -/
theorem acoef_top_ge_steer (cS : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) (hj : 1 ≤ j) (t : ℝ)
    (x : StageState (j + 1)) (hz2th : 0 ≤ pd.th.z2Lo)
    (hU : x ∈ StageField.Uopen pd.th (setupAt pd j).P)
    (hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1)
    (hw : Readings.ramp pd.pr.eta (setupAt pd j).P t (prevIdx j) = 1)
    (hN : 0 < (setupAt pd j).inp.Nlay)
    (hNP : (setupAt pd j).P.Nlay (Fin.last j) = (setupAt pd j).inp.Nlay)
    (haPrev : cS.carried.aPrevTolA ≤ 1)
    (hang0 : 0 ≤ cS.vthTopLoA * tiltScaleAt pd j)
    (hangHi : cS.vthTopHiA * tiltScaleAt pd j ≤ Real.pi / 2)
    (hsig : ∀ k : Fin (j + 1), k.val + 1 ≤ j → 0 < sigAt pd k)
    (hnum : 0 ≤ (1 - cS.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 *
      Real.sin (cS.vthTopLoA * tiltScaleAt pd j) -
      |(setupAt pd j).P.A0| - oldMassS cS pd j)
    (hA : (steerBoxes cS pd j).InAssumed x) :
    acoefLoSteer cS pd j ≤ Readings.acoef pd.pr.eta (setupAt pd j).P t x (Fin.last j) :=
  acoef_top_ge_of_bounds cS.carried pd j hj t x hz2th hU hη hw hN hNP haPrev hsig hang0 hangHi
    (bound_of_inAssumed_steer hA (spec_varthetaTopS_mem cS pd j))
    (bound_of_inAssumed_steer hA (spec_AratioPrev_mem_steer cS pd j))
    (fun i ↦ bound_of_inAssumed_steer hA (spec_AratioOld_mem_steer cS pd j i))
    (bound_of_inAssumed_steer hA (spec_zetaLenTopS_mem cS pd j)).2 hnum

/-- A ceiling for the top acoef from a window `[lo, hi]` on the top tilt gap, the carried
bounds on the previous and old amplitude ratios and a floor `ℓ` on the top chart length. -/
theorem acoef_top_le_of_bounds (c : CarriedConsts) (pd : ProtocolData) (j : ℕ) (hj : 1 ≤ j)
    (t : ℝ) (x : StageState (j + 1)) (hz2th : 0 ≤ pd.th.z2Lo)
    (hU : x ∈ StageField.Uopen pd.th (setupAt pd j).P)
    (hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1)
    (hN : 0 < (setupAt pd j).inp.Nlay)
    (hNP : (setupAt pd j).P.Nlay (Fin.last j) = (setupAt pd j).inp.Nlay)
    (hsig : ∀ k : Fin (j + 1), k.val + 1 ≤ j → 0 < sigAt pd k)
    {lo hi ℓ : ℝ} (hang0 : 0 ≤ lo) (hangHi : hi ≤ Real.pi / 2) (hℓ : 0 < ℓ)
    (hϑ : lo ≤ varthetaIdx (setupAt pd j).P x (Fin.last j) ∧
      varthetaIdx (setupAt pd j).P x (Fin.last j) ≤ hi)
    (haprev : (specAratioPrev c pd j).lo ≤ (specAratioPrev c pd j).f x ∧
      (specAratioPrev c pd j).f x ≤ (specAratioPrev c pd j).hi)
    (hold : ∀ i : Fin (j - 1), (spec_AratioOld c pd j i).lo ≤ (spec_AratioOld c pd j i).f x ∧
      (spec_AratioOld c pd j i).f x ≤ (spec_AratioOld c pd j i).hi)
    (hlen : ℓ ≤ ‖Readings.zeta (setupAt pd j).P x (Fin.last j)‖) :
    Readings.acoef pd.pr.eta (setupAt pd j).P t x (Fin.last j) ≤
      ((1 + c.aPrevTolA) * sigAt pd (j - 1) ^ 2 * Real.sin hi + |(setupAt pd j).P.A0| +
        ∑ k : Fin (j + 1), if k.val + 2 ≤ j then (1 + c.aOldTolA) * sigAt pd k ^ 2 else 0) /
      ((setupAt pd j).inp.Nlay * ℓ) := by
  set Q := (setupAt pd j).P
  have hprevlt : prevIdx j < Fin.last j := by rw [Fin.lt_def]; simp [prevIdx]; omega
  have hζ2 : 0 < Readings.zeta Q x (Fin.last j) 1 :=
    hz2th.trans_lt ((hU (Fin.last j)).2.2 (by simp))
  have hζp2 : 0 < Readings.zeta Q x (prevIdx j) 1 :=
    hz2th.trans_lt ((hU (prevIdx j)).2.2 (by simp [prevIdx]; omega))
  have hσp : 0 < sigAt pd (j - 1) := by
    have := hsig (prevIdx j) (by simp [prevIdx]; omega)
    simpa [prevIdx] using this
  have hσ2 : 0 < sigAt pd (j - 1) ^ 2 := by positivity
  have hApHi : Readings.Aamp Q x (prevIdx j) ≤ (1 + c.aPrevTolA) * sigAt pd (j - 1) ^ 2 := by
    have h := haprev.2
    change Readings.Aamp Q x (prevIdx j) / sigAt pd (j - 1) ^ 2 ≤ 1 + c.aPrevTolA at h
    rwa [div_le_iff₀ hσ2] at h
  have ha'0 : 0 ≤ c.aPrevTolA := by
    have h1 := haprev.1; have h2 := haprev.2
    change 1 - c.aPrevTolA ≤ Readings.Aamp Q x (prevIdx j) / sigAt pd (j - 1) ^ 2 at h1
    change Readings.Aamp Q x (prevIdx j) / sigAt pd (j - 1) ^ 2 ≤ 1 + c.aPrevTolA at h2
    linarith
  have hgnn0 : 0 ≤ (1 + c.aPrevTolA) * sigAt pd (j - 1) ^ 2 := mul_nonneg (by linarith) hσ2.le
  have hdiff : varthetaIdx Q x (Fin.last j) = tiltIdx Q x (Fin.last j) - tiltIdx Q x (prevIdx j) :=
    RecoverBLeaves.varthetaIdx_last hj _ _
  have hsinHi : Real.sin (Real.arcsin (Readings.ehat Q x (Fin.last j) 0) -
      Real.arcsin (Readings.ehat Q x (prevIdx j) 0)) ≤
      Real.sin hi := by
    rw [show Real.arcsin (Readings.ehat Q x (Fin.last j) 0) -
        Real.arcsin (Readings.ehat Q x (prevIdx j) 0) =
      varthetaIdx Q x (Fin.last j) from hdiff.symm]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hang0]) hangHi hϑ.2
  have hsin0 : 0 ≤ Real.sin (Real.arcsin (Readings.ehat Q x (Fin.last j) 0) -
      Real.arcsin (Readings.ehat Q x (prevIdx j) 0)) := by
    rw [show Real.arcsin (Readings.ehat Q x (Fin.last j) 0) -
        Real.arcsin (Readings.ehat Q x (prevIdx j) 0) =
      varthetaIdx Q x (Fin.last j) from hdiff.symm]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (hang0.trans hϑ.1)
        (by linarith [hϑ.2, hangHi, Real.pi_pos])
  have hsinHi0 : 0 ≤ Real.sin hi := hsin0.trans hsinHi
  have hceil : Readings.ramp pd.pr.eta Q t (prevIdx j) * Readings.Aamp Q x (prevIdx j) *
      Real.sin (Real.arcsin (Readings.ehat Q x (Fin.last j) 0) -
        Real.arcsin (Readings.ehat Q x (prevIdx j) 0)) ≤
      (1 + c.aPrevTolA) * sigAt pd (j - 1) ^ 2 * Real.sin hi := by
    obtain ⟨hw0, hw1⟩ := hη (Q.Gam (prevIdx j) * (t - Q.tin (prevIdx j)))
    have hw0' : 0 ≤ Readings.ramp pd.pr.eta Q t (prevIdx j) := hw0
    have hw1' : Readings.ramp pd.pr.eta Q t (prevIdx j) ≤ 1 := hw1
    rcases le_or_gt 0 (Readings.Aamp Q x (prevIdx j)) with hAp0 | hApneg
    · have h1 : Readings.ramp pd.pr.eta Q t (prevIdx j) * Readings.Aamp Q x (prevIdx j) ≤
          (1 + c.aPrevTolA) * sigAt pd (j - 1) ^ 2 :=
        le_trans (mul_le_of_le_one_left hAp0 hw1') hApHi
      have h0 : 0 ≤ Readings.ramp pd.pr.eta Q t (prevIdx j) * Readings.Aamp Q x (prevIdx j) :=
        mul_nonneg hw0' hAp0
      exact mul_le_mul h1 hsinHi hsin0 (h0.trans h1)
    · have hneg : Readings.ramp pd.pr.eta Q t (prevIdx j) * Readings.Aamp Q x (prevIdx j) *
          Real.sin (Real.arcsin (Readings.ehat Q x (Fin.last j) 0) -
            Real.arcsin (Readings.ehat Q x (prevIdx j) 0)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hw0' hApneg.le) hsin0
      exact hneg.trans (mul_nonneg hgnn0 hsinHi0)
  have hK := sum_abs_ramp_Aamp_old_le c pd j t x hη hsig hold
  have hKnn : 0 ≤ ∑ k : Fin (j + 1), if k.val + 2 ≤
      j then (1 + c.aOldTolA) * sigAt pd k ^ 2 else 0 :=
    le_trans (Finset.sum_nonneg fun k _ ↦ by split_ifs; exacts [abs_nonneg _, le_rfl]) hK
  have hNpos : 0 < Q.Nlay (Fin.last j) := by rw [hNP]; exact hN
  have hℓfloor : (setupAt pd j).inp.Nlay * ℓ ≤
      Q.Nlay (Fin.last j) * ‖Readings.zeta Q x (Fin.last j)‖ := by
    cas
  have hnum : 0 ≤ (1 + c.aPrevTolA) * sigAt pd (j - 1) ^ 2 * Real.sin hi + |Q.A0| +
      ∑ k : Fin (j + 1), if k.val + 2 ≤ j then (1 + c.aOldTolA) * sigAt pd k ^ 2 else 0 :=
    add_nonneg (add_nonneg (mul_nonneg hgnn0 hsinHi0) (abs_nonneg _)) hKnn
  exact acoef_ceiling_two pd.pr.eta Q t x (Fin.last j) (prevIdx j) hprevlt _ _ _
      (mul_pos hN hℓ) hnum
    hζ2 hζp2 hNpos hℓfloor hceil hK

/-- In the assumed steer boxes of stage `j ≥ 1`, with the tilt window inside `[0, π/2]` and positive
clocks, the top coefficient is at most `acoefHiSteer`. -/
theorem acoef_top_le_steer (cS : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) (hj : 1 ≤ j) (t : ℝ)
    (x : StageState (j + 1)) (hz2th : 0 ≤ pd.th.z2Lo)
    (hU : x ∈ StageField.Uopen pd.th (setupAt pd j).P)
    (hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1)
    (hN : 0 < (setupAt pd j).inp.Nlay)
    (hlenLo : 0 < cS.lenLoA)
    (hang0 : 0 ≤ cS.vthTopLoA * tiltScaleAt pd j)
    (hangHi : cS.vthTopHiA * tiltScaleAt pd j ≤ Real.pi / 2)
    (hsig : ∀ k : Fin (j + 1), k.val + 1 ≤ j → 0 < sigAt pd k)
    (hA : (steerBoxes cS pd j).InAssumed x) :
    Readings.acoef pd.pr.eta (setupAt pd j).P t x (Fin.last j) ≤ acoefHiSteer cS pd j :=
  acoef_top_le_of_bounds cS.carried pd j hj t x hz2th hU hη hN
    (Planting.Nlay_plant_last _ _ _ _ _) hsig hang0 hangHi hlenLo
    (bound_of_inAssumed_steer hA (spec_varthetaTopS_mem cS pd j))
    (bound_of_inAssumed_steer hA (spec_AratioPrev_mem_steer cS pd j))
    (fun i ↦ bound_of_inAssumed_steer hA (spec_AratioOld_mem_steer cS pd j i))
    (bound_of_inAssumed_steer hA (spec_zetaLenTopS_mem cS pd j)).1

/-- The ceiling on the top slope during the steer: the blend ceiling `rHiR · ustar` plus the growth
`N lenHiA phiTopHiR s_j / Gam` from the tilt and `N lamMax lenHiA H2 / (Lam Gam)` from the kick. -/
@[expose] def slopeHiSteer (cB : BlendBoxConsts) (cS : SteerBoxConsts) (P : DesignParams)
    (pd : ProtocolData) (j : ℕ) : ℝ :=
  cB.rHiR * ustarAt pd j +
    (setupAt pd j).inp.Nlay * (cS.lenHiA * (cB.phiTopHiR * tiltScaleAt pd j)) *
      (1 / (setupAt pd j).inp.Gam) +
    (setupAt pd j).inp.Nlay * ((setupAt pd j).inp.lamMax * cS.lenHiA * P.H2) *
      (1 / ((setupAt pd j).inp.Lam * (setupAt pd j).inp.Gam))

/-- Along a solution with `Theta_i ≠ 0`, `a_i ≥ 0` and `b_i ≤ B`, the slope grows at most linearly:
`slope(t) ≤ slope(a) + B (t - a)`. The slope solves `slope' = b - a slope^2`. -/
private theorem slope_le_of_bcoef_le {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a c B : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a c x) (i : Fin m)
    (hΘ : ∀ t ∈ Icc a c, (x t).Theta i ≠ 0)
    (ha : ∀ t ∈ Ioo a c, 0 ≤ Readings.acoef eta P t (x t) i)
    (hb : ∀ t ∈ Ioo a c, Readings.bcoef P (x t) i ≤ B) :
    ∀ t ∈ Icc a c, Readings.slope (x t) i ≤ Readings.slope (x a) i + B * (t - a) := by
  have hcont : ContinuousOn (fun s ↦ Readings.slope (x s) i) (Icc a c) := by
    unfold Readings.slope
    exact (Along.continuousOn_Omega hx i).div (Along.continuousOn_Theta hx i) hΘ
  have hder : ∀ t ∈ Ioo a c, HasDerivAt (fun s ↦ Readings.slope (x s) i)
      (Readings.bcoef P (x t) i - Readings.acoef eta P t (x t) i * Readings.slope (x t) i ^ 2) t :=
    fun t ht ↦ Along.hasDerivAt_slope hx ht i (hΘ t (Ioo_subset_Icc_self ht))
  have hrate : ∀ t ∈ Ioo a c,
      Readings.bcoef P (x t) i - Readings.acoef eta P t (x t) i * Readings.slope (x t)
        i ^ 2 ≤ B := by
    intro t ht
    have := mul_nonneg (ha t ht) (sq_nonneg (Readings.slope (x t) i))
    linarith [hb t ht]
  intro t ht
  have h := RecoverG.Scalar.sub_le_mul_of_deriv_le_left hcont hder hrate t ht
  linarith

/-- The same bound with two rates, `b_i ≤ B₁` up to a time `td` and `b_i ≤ B₂` after it:
`slope(t) ≤ slope(a) + B₁ (td - a) + B₂ max(0, c - td)`. -/
theorem slope_le_two_phase {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a c td B₁ B₂ : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a c x) (i : Fin m)
    (hΘ : ∀ t ∈ Icc a c, (x t).Theta i ≠ 0)
    (ha : ∀ t ∈ Ioo a c, 0 ≤ Readings.acoef eta P t (x t) i)
    (htd : a ≤ td) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hb₁ : ∀ t ∈ Ioo a c, t ≤ td → Readings.bcoef P (x t) i ≤ B₁)
    (hb₂ : ∀ t ∈ Ioo a c, td ≤ t → Readings.bcoef P (x t) i ≤ B₂) :
    ∀ t ∈ Icc a c, Readings.slope (x t) i ≤ Readings.slope (x a) i + B₁ * (td - a) +
      B₂ * max 0 (c - td) := by
  intro t ht
  have hmax0 : 0 ≤ B₂ * max 0 (c - td) := mul_nonneg hB₂ (le_max_left _ _)
  rcases le_or_gt t td with htle | htgt
  · have hx1 : ODE.SolvesOn (StageField.fieldWith eta P u) U a (min c td) x := hx.mono le_rfl
        (min_le_left _ _)
    have h := slope_le_of_bcoef_le hx1 i (fun s hs ↦ hΘ s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩)
      (fun s hs ↦ ha s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩)
      (fun s hs ↦ hb₁ s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
        (le_of_lt (lt_of_lt_of_le hs.2 (min_le_right _ _))))
      t ⟨ht.1, le_min ht.2 htle⟩
    have : B₁ * (t - a) ≤ B₁ * (td - a) := mul_le_mul_of_nonneg_left (by linarith) hB₁
    linarith
  · have htdc : td ≤ c := htgt.le.trans ht.2
    have hx1 : ODE.SolvesOn (StageField.fieldWith eta P u) U a td x := hx.mono le_rfl htdc
    have h1 := slope_le_of_bcoef_le hx1 i (fun s hs ↦ hΘ s ⟨hs.1, hs.2.trans htdc⟩)
      (fun s hs ↦ ha s ⟨hs.1, lt_of_lt_of_le hs.2 htdc⟩)
      (fun s hs ↦ hb₁ s ⟨hs.1, lt_of_lt_of_le hs.2 htdc⟩ hs.2.le) td ⟨htd, le_rfl⟩
    have hx2 : ODE.SolvesOn (StageField.fieldWith eta P u) U td c x := hx.mono htd le_rfl
    have h2 := slope_le_of_bcoef_le hx2 i (fun s hs ↦ hΘ s ⟨htd.trans hs.1, hs.2⟩)
      (fun s hs ↦ ha s ⟨lt_of_le_of_lt htd hs.1, hs.2⟩)
      (fun s hs ↦ hb₂ s ⟨lt_of_le_of_lt htd hs.1, hs.2⟩ hs.1.le) t ⟨htgt.le, ht.2⟩
    have : B₂ * (t - td) ≤ B₂ * max 0 (c - td) :=
      mul_le_mul_of_nonneg_left
        ((show t - td ≤ c - td by linarith [ht.2]).trans (le_max_right _ _)) hB₂
    linarith

end SteerAcoefState
end StageAux
end Skeleton
end AffineCore

end
