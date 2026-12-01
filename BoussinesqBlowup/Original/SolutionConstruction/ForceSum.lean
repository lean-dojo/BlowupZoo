/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.ScheduleSizes

import BoussinesqBlowup.Original.Hypotheses
public import BoussinesqBlowup.Original.Tower.Gluing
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

The designed temperature, vorticity and velocity of a finished tower are the sums of its layers,
each switched on at its entry time, plus the stirrer. Their Boussinesq residuals `fTheta` and
`fOmega` define the force of the blowup solution (chapter 10).

We also bound the blowup time and the temperature. `Tstar_le` reads the gap law off a tower
satisfying `TowerSpec` (`Tstar_le_gap_aux`) and shows that the parking times increase to a finite
`Tstar ≤ t 2 + 0.06`. `theta_bounded` shows that the designed temperature stays bounded up to
`Tstar`, since layer `m` contributes at most `3 e^(-m)`.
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

/-- The designed temperature: the sum of the temperatures of the layers that have entered by time
`t`. -/
@[expose] def theta (t : ℝ) (x : R2) : ℝ := ∑' m, if T.tIn m ≤ t then T.θL m t x else 0
/-- The designed vorticity: the stirrer vorticity plus the vorticities of the layers that have
entered by time `t`. -/
@[expose]
def omega (t : ℝ) (x : R2) : ℝ := T.omSt t x + ∑' m, if T.tIn m ≤ t then T.omL m t x else 0
/-- The designed velocity: the stirrer velocity plus the velocities of the layers that have entered
by time `t`. -/
@[expose] def vel (t : ℝ) (x : R2) : R2 := T.uSt t x + ∑' m, if T.tIn m ≤ t then T.uL m t x else 0
/-- The temperature residual `∂_t θ + u · ∇θ` of the designed fields. -/
@[expose] def fTheta (t : ℝ) (x : R2) : ℝ := pdt (theta T) t x + advect (vel T t) (theta T t) x
/-- The vorticity residual `∂_t ω + u · ∇ω - κ ∂_1 θ` of the designed fields, the curl of the force.
-/
@[expose] def fOmega (t : ℝ) (x : R2) : ℝ :=
  pdt (omega T) t x + advect (vel T t) (omega T t) x - κ * pd 0 (theta T t) x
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

/-- A tower satisfying `TowerSpec` is in its reduced state at every stage. -/
theorem theta_bounded_red_aux (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T)
    (k : ℕ) (hk : 1 ≤ k) : T.StateRed k :=
  (hT.state k hk).1

/-- The parking times of a tower satisfying `TowerSpec` increase. -/
theorem theta_bounded_mono_aux (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    Monotone T.t := by
  intro a b hab
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  · exact ((theta_bounded_red_aux NStar Cg T hT (b + 1) (by omega)).t_mono
      (show a ≤ b + 1 by omega) (show b ≤ b + 1 by omega) h).le

/-- The log frequencies at least double: `log N m ≥ 316 · 2^(m - 1)`. -/
theorem theta_bounded_logN_aux (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    ∀ m, 1 ≤ m → (316 : ℝ) * 2 ^ (m - 1) ≤ Real.log (T.N m) := by
  intro m hm
  induction m with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have h1 := hT.basesmall.2.2
      have h2 : κ * T.base.A0 = 1e5 := hT.base.normalisation
      rw [h2] at h1
      have h3 : (316 : ℝ) ≤ Real.sqrt 1e5 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      simpa using h3.trans h1
    · have ih' := ih hpos
      have hg :=
        ((theta_bounded_red_aux NStar Cg T hT (n + 1) (by omega)).S7_gauge n hpos le_rfl).2.2.2
      have : (316 : ℝ) * 2 ^ (n + 1 - 1) = 2 * (316 * 2 ^ (n - 1)) := by
        rw [Nat.add_sub_cancel]
        conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
        ring
      rw [this]
      linarith

/-- The parked amplitude of layer `m` is at most `e^(-m)`. -/
theorem theta_bounded_park_aux (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T)
    (m : ℕ) (hm : 1 ≤ m) : (T.P m).thetaPark ≤ Real.exp (-1) ^ m := by
  have hlog := theta_bounded_logN_aux NStar Cg T hT m hm
  have hNm : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right (by omega)]
  rw [hNm] at hlog
  have hNpos : 0 < (T.P m).N := Real.exp_pos _
  have h2m : (m : ℝ) ≤ 2 * 2 ^ (m - 1) := by
    have h2 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
    have : (2 : ℝ) ^ m = 2 * 2 ^ (m - 1) := by cas
    linarith
  have hXpos : (0 : ℝ) < 2 ^ (m - 1) := pow_pos (by norm_num) _
  have hN1 : 1 ≤ (T.P m).N := by
    have : 0 ≤ Real.log (T.P m).N := by linarith
    rwa [Real.log_nonneg_iff hNpos] at this
  unfold LayerParams.thetaPark
  calc (T.P m).N ^ (-1 + (T.P m).β) ≤ (T.P m).N ^ (-(79 / 80 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [(T.P m).β_le])
    _ = Real.exp (-(79 / 80 : ℝ) * Real.log (T.P m).N) := by
        rw [Real.rpow_def_of_pos hNpos, mul_comm]
    _ ≤ Real.exp (-(m : ℝ)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (-1) ^ m := by rw [← Real.exp_nat_mul]; ring_nf

/-- Each layer's temperature is at most `3 θpark` in size at every time after its entry. -/
theorem theta_bounded_layer_aux (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (m : ℕ) (hm : 1 ≤ m)
    (t : ℝ) (htin : T.tIn m ≤ t) (k₀ : ℕ) (htk : t ≤ T.t k₀) (x : R2) :
    |T.θL m t x| ≤ 3 * (T.P m).thetaPark := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  set k' := max k₀ m
  have hk1 : 1 ≤ k' := le_trans hm (le_max_right _ _)
  have htk' : t ≤ T.t (k' + 1) := le_trans htk (hmono (by omega))
  obtain ⟨hD, hrun⟩ := hT.run k' hk1
  have hI : T.t (k' + 1) ∈ T.I (k' + 1) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, ⟨R, hKin, hAmp, K, hS4, hG, -⟩, -⟩ :=
    hT.older (k' + 1) (by omega) (T.t (k' + 1)) hI m hm (by omega)
  have hreal := (hrun.realised m hm (by omega) R hKin t ⟨htin, htk'⟩ x).1
  have hNm : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right (by omega)]
  have hthr : Layer.NthrUniform Pr (T.P m).β (Cg (T.P m).β) ≤ (T.P m).N := by
    rw [← hNm]; exact (hNuni _ (T.P m).β_pos).trans (hT.thresholds m hm)
  have hsup :=
    (Layer.nthrUniform_spec Pr (T.P m).β (Cg (T.P m).β) (T.P m) rfl hthr R K (T.N (m - 1))
    hG hS4 hAmp).1 t ⟨htin, htk'⟩ x
  rw [hreal]
  exact hsup

/-- The designed temperature is bounded on `[0, Tstar) × ℝ^2`. -/
theorem theta_bounded (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    ∃ Mθ : ℝ, ∀ t ∈ Ico 0 T.Tstar, ∀ x, |Designed.theta T t x| ≤ Mθ := by
  obtain ⟨Cχ, hCχ⟩ := Pr.hχ.smooth.continuous.bounded_above_of_compact_support Pr.hχ.compact
  have hCχ0 : 0 ≤ Cχ := le_trans (norm_nonneg _) (hCχ 0)
  set M₀ : ℝ := |T.base.Theta0| * Cχ with hM₀
  have hM₀0 : 0 ≤ M₀ := mul_nonneg (abs_nonneg _) hCχ0
  set b : ℕ → ℝ := fun m ↦ 3 * Real.exp (-1) ^ m + if m = 0 then M₀ else 0 with hb
  have hbsum : Summable b :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by norm_num))).mul_left 3).add
      (hasSum_ite_eq 0 M₀).summable
  obtain ⟨hbdd, -, _, -⟩ := Tstar_le NStar Cg T hT
  refine ⟨∑' m, b m, fun t ht x ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, t < T.t k₀ := by
    have := ht.2
    unfold TowerData.Tstar at this
    exact (lt_ciSup_iff hbdd).1 this
  have hterm : ∀ m, ‖(if T.tIn m ≤ t then T.θL m t x else 0)‖ ≤ b m := by
    intro m
    have hb0 : 0 ≤ 3 * Real.exp (-1) ^ m := by positivity
    by_cases hin : T.tIn m ≤ t
    · rw [ite_eq_left hin, Real.norm_eq_abs]
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        simp only [hb, ite_true, pow_zero, mul_one]
        have hθ := hT.base.theta0 t ht.1 x
        rw [hθ, abs_mul, abs_mul]
        have hs : |Real.sin (inner ℝ (T.xi 0 t) x)| ≤ 1 := Real.abs_sin_le_one _
        have hc : |Pr.χ0 (rot (-(T.ψ t)) x)| ≤ Cχ := by
          simpa [Real.norm_eq_abs] using hCχ (rot (-(T.ψ t)) x)
        have h1 : |T.base.Theta0| * |Real.sin (inner ℝ (T.xi 0 t) x)| ≤ |T.base.Theta0| :=
          mul_le_of_le_one_right (abs_nonneg _) hs
        have h2 : |T.base.Theta0| * |Real.sin (inner ℝ (T.xi 0 t) x)| * |Pr.χ0 (rot (-(T.ψ t)) x)| ≤
            |T.base.Theta0| * Cχ :=
          mul_le_mul h1 hc (abs_nonneg _) (abs_nonneg _)
        linarith [hM₀]
      · have h1 := theta_bounded_layer_aux NStar Cg hNuni T hT m hpos t hin k₀ hk₀.le x
        have h2 := theta_bounded_park_aux NStar Cg T hT m hpos
        simp only [hb, ite_eq_right (show m ≠ 0 by omega), add_zero]
        linarith
    · rw [ite_eq_right hin, norm_zero]
      simp only [hb]
      have : 0 ≤ (if m = 0 then M₀ else 0) := by split <;> linarith
      linarith
  have := tsum_of_norm_bounded hbsum.hasSum hterm
  simpa [Designed.theta, Real.norm_eq_abs] using this

end SolutionConstruction
end BoussinesqBlowup
