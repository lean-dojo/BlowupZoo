/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes

import BoussinesqBlowup.Hypotheses
public import BoussinesqBlowup.Tower.Gluing
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
# The designed fields and the blowup time

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `dtj`: The `j`-th time derivative within `[0, ∞)` of a field at a fixed point.
* `Tstar_le_gap_aux`: A tower satisfying the shared specification obeys the gap law with its own
  `frakA` and `rho`.
* `Tstar_le_varsigma_aux`: Under the gap law the stage time from stage `2` on is at most `1.2 frakA
  (n - 1)^(-1/2)`.
* `Tstar_le`: The blowup time is finite: the parking times are bounded, `Tstar ≤ t 2 + 0.06`, every
  `t k` is below `Tstar`, and `t k → Tstar`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace SolutionConstruction

open Layer Tower

namespace Designed

variable {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)

/-- The `j`-th time derivative within `[0, ∞)` of a field at a fixed point. -/
@[expose] def dtj (j : ℕ) (F : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  iteratedDerivWithin j (fun τ ↦ F τ x) (Ici 0) t

end Designed

variable {κ : ℝ} {Pr : Profiles}

/-- A tower satisfying the shared specification obeys the gap law with its own `frakA` and `rho`. -/
theorem Tstar_le_gap_aux (NStar : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpecCore NStar T) :
    Schedule.GapLaw T.frakA T.rho := by
  have hred : ∀ k, 1 ≤ k → T.StateCore k := hT.state
  have hκ := hT.kpos
  have hApos : ∀ n, 0 < T.Aflat n := fun n ↦ (hred (n + 1) (by omega)).Aflat_pos n (by omega)
  have hA0 : T.frakA 0 = κ * T.base.A0 := by
    unfold TowerData.frakA;
        rw [BoussinesqBlowup.TowerEstimates.TowerData.schedule_prefix_aux_aflat0]
  refine ⟨fun n ↦ mul_pos hκ (hApos n), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA0]; exact (hred 1 le_rfl).S7_base
  · intro n _
    unfold TowerData.frakA TowerData.rho
    have := hApos (n - 1)
    field_simp
  · intro n hn
    exact (hred n hn).S7_rho n hn le_rfl
  · rw [hA0]; exact (hred 1 le_rfl).S7_rho1
  · intro n hn
    have h := (hred (n + 1) (by omega)).S7_gap (n + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at h
    convert h using 3
    push_cast; ring

/-- Under the gap law the stage time from stage `2` on is at most `1.2 frakA (n - 1)^(-1/2)`. -/
theorem Tstar_le_varsigma_aux (T : TowerData κ Pr) (hg : Schedule.GapLaw T.frakA T.rho) (n : ℕ)
    (hn : 2 ≤ n) : T.varsigma n ≤ 1.2 * T.frakA (n - 1) ^ (-(1 / 2 : ℝ)) := by
  have hb : 0 < T.frakA (n - 1) := hg.frakA_pos _
  have hr : 0 < T.rho n := lt_of_lt_of_le (by norm_num) (hg.rho_floor n (by omega))
  have hmult : T.frakA n = T.frakA (n - 1) * T.rho n := hg.mult n (by omega)
  have hst : T.steerSched (n + 1) = 55.2 * T.frakA n ^ (1 / 3 : ℝ) * T.rho n ^ (-(1 / 2 : ℝ)) := by
    unfold TowerData.steerSched Schedule.steerR
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  have key : (T.frakA (n - 1) * T.rho n) ^ (-(1 / 6 : ℝ)) =
      (T.frakA (n - 1) * T.rho n) ^ (1 / 3 : ℝ) * T.rho n ^ (-(1 / 2 : ℝ)) *
        T.frakA (n - 1) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.mul_rpow hb.le hr.le, Real.mul_rpow hb.le hr.le]
    have eb : T.frakA (n - 1) ^ (-(1 / 6 : ℝ)) =
        T.frakA (n - 1) ^ (1 / 3 : ℝ) * T.frakA (n - 1) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hb]; norm_num
    have er : T.rho n ^ (-(1 / 6 : ℝ)) = T.rho n ^ (1 / 3 : ℝ) * T.rho n ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hr]; norm_num
    rw [eb, er]; ring
  have h2 : 3.8 * (T.steerSched (n + 1))⁻¹ * T.frakA n ^ (-(1 / 6 : ℝ)) =
      3.8 / 55.2 * T.frakA (n - 1) ^ (-(1 / 2 : ℝ)) := by
    rw [hst, hmult, key]
    field_simp
  have hx : 0 ≤ T.frakA (n - 1) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hb.le _
  unfold TowerData.varsigma
  rw [h2]
  nlinarith

/-- The blowup time is finite: the parking times are bounded, `Tstar ≤ t 2 + 0.06`, every `t k` is
below `Tstar`, and `t k → Tstar`. -/
theorem Tstar_le (NStar Cg : ℝ → ℝ)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    BddAbove (Set.range T.t) ∧ T.Tstar ≤ T.t 2 + 0.06 ∧ (∀ k, T.t k < T.Tstar) ∧
    Tendsto T.t atTop (𝓝 T.Tstar) := by
  have hred : ∀ k, 1 ≤ k → T.StateRed k := fun k hk ↦ (hT.state k hk).1
  have hg := Tstar_le_gap_aux NStar T hT.toCore
  have hsm : StrictMono T.t := fun a b hab ↦
    (hred (b + 1) (by omega)).t_mono (show a ≤ b + 1 by omega) (show b ≤ b + 1 by omega) hab
  have hmono : Monotone T.t := hsm.monotone
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, d = fun n ↦ T.t (n + 1) - T.t n := ⟨_, rfl⟩
  have hd0 : ∀ n, 0 ≤ d n := fun n ↦ by
    rw [hd]; exact sub_nonneg.mpr (hmono (Nat.le_succ n))
  have hdle : ∀ n, 2 ≤ n → d n ≤ 1.2 * T.frakA (n - 1) ^ (-(1 / 2 : ℝ)) := fun n hn ↦ by
    rw [hd]; exact (hT.length n (by omega)).trans (Tstar_le_varsigma_aux T hg n hn)
  obtain ⟨hsum, htail⟩ := Schedule.tail_time_le T.frakA T.rho hg d hd0 hdle
  have htel : ∀ m, ∑ j ∈ Finset.range m, d (j + 2) = T.t (m + 2) - T.t 2 := by
    intro m
    induction m with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ, ih, hd]
      simp only
      rw [show i + 1 + 2 = i + 2 + 1 by omega]
      ring
  have hbound : ∀ k, T.t k ≤ T.t 2 + 0.06 := by
    intro k
    rcases le_or_gt k 2 with hk | hk
    · linarith [hmono hk]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      have hpart : ∑ j ∈ Finset.range m, d (j + 2) ≤ ∑' j, d (j + 2) :=
        Summable.sum_le_tsum (Finset.range m) (fun j _ ↦ hd0 _) hsum
      rw [htel] at hpart
      linarith
  have hbdd : BddAbove (Set.range T.t) := ⟨T.t 2 + 0.06, by rintro _ ⟨k, rfl⟩; exact hbound k⟩
  unfold TowerData.Tstar
  refine ⟨hbdd, ciSup_le hbound, fun k ↦ ?_, tendsto_atTop_ciSup hmono hbdd⟩
  exact (hsm (Nat.lt_succ_self k)).trans_le (le_ciSup hbdd (k + 1))

end SolutionConstruction
end BoussinesqBlowup
