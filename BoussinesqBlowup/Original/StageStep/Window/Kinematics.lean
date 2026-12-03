/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Layer.Propagator

public import BoussinesqBlowup.Original.TowerData.RunClass
import BoussinesqBlowup.Original.TowerData.Base
import BoussinesqBlowup.Original.TowerEstimates.Reduced
import CAS.CEGA
import BoussinesqBlowup.Original.StageStep.Landing.Prefix.LeverTilt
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
import Mathlib.Data.Rat.Cast.OfScientific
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

/-!
# Kinematics on the free window

Before its manoeuvre starts, a stage run holds the parent still by the window law, and the child
grows freely. On the free window the parent stays parked, with zero tilt, `whatD` and vorticity
(`lever_shear_zero_on_window`), and the child's growth and `whatD` are continuous and solve the
amplitude system `growth' = σ a whatD` (`child_window_kinematics`). Defines the normalised child
tilt `childZ = childC k / psi0 (k + 1)`, which is the slope `ξ_1 / ξ_0` of the child's wave vector
when the parent's wave vector is vertical and upward (`child_sweep_band_aux_childZ`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

namespace TowerData

variable {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)

/-- The normalised child tilt `childC k / psi0 (k + 1)`. -/
@[expose] def childZ (k : ℕ) (t' : ℝ) : ℝ := T.childC k t' / T.psi0 (k + 1)

end TowerData

/-- On the free window of a stage run the parent stays parked: its tilt, `whatD` and vorticity are
zero and its growth keeps its value at `t k`. -/
theorem lever_shear_zero_on_window {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hS : T.State Cg k) (βnext : ℝ) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (hrun : T.IsStageRun flatScheme T' k c βnext)
    (hcond : ∀ s ∈ Icc (T.t k) (T'.manStart (k + 1)), StageRecords Cg Cε T T' k s) :
    ∀ t' ∈ Icc (T.t k) (T'.manStart (k + 1)),
      T'.tauTilt k t' = 0 ∧ T'.whatD k t' = 0 ∧ T'.Omega k t' = 0 ∧
      T'.growth k t' = T'.growth k (T.t k) := by
  have hSR := hS.1
  have ht0D : T.t k < T'.manStart (k + 1) := hrun.win_pos
  have htD1 : T'.manStart (k + 1) < T'.t (k + 1) := hrun.tD_gt.2
  have htkm1 : T.t (k - 1) < T.t k :=
    hSR.t_mono (show k - 1 ∈ {i : ℕ | i ≤ k} by change k - 1 ≤ k; omega) (show k ∈
      {i : ℕ | i ≤ k} by
      change k ≤ k; exact le_rfl) (by omega)
  have htInk : T'.tIn k = T.t (k - 1) := by
    change T'.t (k - 1) = _; exact (hrun.agrees.times (k - 1) (by omega)).1
  have hk0 : k ≠ 0 := by omega
  have ht0 : 0 ≤ T.t k := by
    rw [← hSR.t_zero]
    exact hSR.t_mono.monotoneOn (show 0 ∈ {i : ℕ | i ≤ k} from show 0 ≤ k from Nat.zero_le _)
      (show k ∈ {i : ℕ | i ≤ k} from show k ≤ k from le_rfl) (Nat.zero_le _)
  obtain ⟨_, -, hPDE, -, -⟩ := hcond (T'.manStart (k + 1)) ⟨ht0D.le, le_rfl⟩
  obtain ⟨⟨Rk, hRk, -, Kk, hHk, _⟩, -⟩ := hPDE k hk le_rfl
  have hpart := isPartialRun_of_isStageRun T T' k c βnext hrun ht0 (T'.manStart (k + 1))
      ⟨ht0D.le, htD1.le⟩
  have hpe : ∃ ψref : ℝ → ℝ, ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) (T'.manStart (k + 1)),
        HasDerivWithinAt ψref (-(T'.Strue k t'))
          (Icc (T'.manStart (k + 1)) (T'.manStart (k + 1))) t') ∧
      ∀ t' ∈ Icc (T'.manStart (k + 1)) (T'.manStart (k + 1)), |T'.ψ t' - ψref t'| <
        Real.pi / 2 := by
    refine ⟨T'.ψ, rfl, fun t' ht' ↦ ?_, fun t' _ ↦ by rw [sub_self, abs_zero]; positivity⟩
    have hteq : t' = T'.manStart (k + 1) := le_antisymm ht'.2 ht'.1
    have hlaw := hrun.window_law t' ⟨by rw [hteq]; exact ht0D.le, ht'.2⟩
    exact hlaw.mono (Icc_subset_Icc ht0D.le le_rfl)
  have htilt :=
    (lever_tilt_eq_excursion T T' k hk c βnext (T'.manStart (k + 1)) hpart Cg hS hHk.wf hpe).1
  have hτ0 : ∀ t ∈ Icc (T.t k) (T'.manStart (k + 1)), T'.tauTilt k t = 0 :=
    fun t ht ↦ htilt t ⟨ht.1, by rw [min_self]; exact ht.2⟩
  have hb0 : ∀ t ∈ Icc (T.t k) (T'.manStart (k + 1)), Rk.b t = 0 := by
    intro t ht
    rw [WindowKit.lever_shear_zero_on_window_aux_b T' k hk (T'.manStart (k + 1)) t Rk hRk
      ⟨by rw [htInk]; exact htkm1.le.trans ht.1, ht.2⟩]
    exact WindowKit.lever_shear_zero_on_window_aux_vertical (T'.xiN k t) (hτ0 t ht)
  have hode := WindowKit.lever_shear_zero_on_window_aux_ode T' k (T'.manStart (k + 1)) Rk hRk
    (by rw [htInk]; exact htkm1.le.trans ht0D.le)
  rw [htInk] at hode
  have hW0 : T'.whatD k (T.t k) = 0 := by
    have hΩ := hSR.S1_sign.2
    obtain ⟨R₀, hR₀, -, K₀, -, hG₀, -⟩ := hS.2.kin k hk le_rfl
    have hκ : 0 < κ := hG₀.kappa.1
    have hA4 : 1 ≤ T.Aflat4 k := by
      have h := hG₀.Aflat.1
      have : (T.bg k (T.t k)).Aflat = T.Aflat4 k := by
        simp only [TowerData.Aflat4, TowerData.Glt, Background.Aflat, Background.G,
            TowerData.bg, min_self,
          min_eq_left (show T.tIn k ≤ T.t k from htkm1.le)]
      rwa [this] at h
    have hnu : 0 < T.nu k := by
      unfold TowerData.nu
      refine mul_pos ?_ (Real.sqrt_pos.2 (div_pos hκ (by linarith)))
      unfold TowerData.N; rw [ite_eq_right hk0]; exact Real.exp_pos _
    have hramp : T.ramp k (T.t k) = 1 := by
      unfold TowerData.ramp
      apply Pr.hw.one
      have hre := hSR.ramp_end k hk le_rfl
      have hNpos : 0 < T.N (k - 1) := by
        unfold TowerData.N; split_ifs
        · exact T.base.N0_pos
        · exact Real.exp_pos _
      have h1 : (T.N (k - 1))⁻¹ ≤ T.t k - T.tIn k := by linarith
      calc (1 : ℝ) = T.N (k - 1) * (T.N (k - 1))⁻¹ := by rw [mul_inv_cancel₀ hNpos.ne']
        _ ≤ T.N (k - 1) * (T.t k - T.tIn k) := mul_le_mul_of_nonneg_left h1 hNpos.le
    have hseed : 0 < (T.P k).thetaSeed := by
      unfold LayerParams.thetaSeed LayerParams.N; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
    unfold TowerData.Omega at hΩ
    rw [ite_eq_right hk0, hramp] at hΩ
    unfold TowerData.sgnAmp at hΩ
    have hT : T.whatD k (T.t k) = 0 := by
      have h1 : T.nu k * ((T.P k).thetaSeed * T.whatD k (T.t k)) = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hnu.ne'
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hseed.ne'
        · exact h'
    have hwhat : T'.whatD k (T.t k) = T.whatD k (T.t k) := by
      unfold TowerData.whatD
      rw [htInk, show T.tIn k = T.t (k - 1) from rfl,
        (hrun.agrees.kin k le_rfl (T.t (k - 1)) htkm1.le (T.t k) le_rfl).2]
    rw [hwhat, hT]
  have hWc : ContinuousOn (T'.whatD k) (Icc (T.t k) (T'.manStart (k + 1))) :=
    fun t ht ↦ ((hode t ⟨htkm1.le.trans ht.1, ht.2⟩).2.continuousWithinAt).mono
      (Icc_subset_Icc htkm1.le le_rfl)
  have hWzero : ∀ t ∈ Icc (T.t k) (T'.manStart (k + 1)), T'.whatD k t = 0 := by
    have h := constant_of_has_deriv_right_zero hWc (fun x hx ↦ by
      have hd := (hode x ⟨htkm1.le.trans hx.1, hx.2.le⟩).2
      rw [hb0 x ⟨hx.1, hx.2.le⟩, mul_zero, zero_mul] at hd
      exact hd.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE hx.2)
        (Icc_subset_Icc (htkm1.le.trans hx.1) le_rfl)))
    intro t ht; rw [h t ht, hW0]
  have hGc : ContinuousOn (T'.growth k) (Icc (T.t k) (T'.manStart (k + 1))) :=
    fun t ht ↦ ((hode t ⟨htkm1.le.trans ht.1, ht.2⟩).1.continuousWithinAt).mono
      (Icc_subset_Icc htkm1.le le_rfl)
  have hGconst := constant_of_has_deriv_right_zero hGc (fun x hx ↦ by
    have hd := (hode x ⟨htkm1.le.trans hx.1, hx.2.le⟩).1
    rw [hWzero x ⟨hx.1, hx.2.le⟩, mul_zero] at hd
    exact hd.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE hx.2)
      (Icc_subset_Icc (htkm1.le.trans hx.1) le_rfl)))
  intro t ht
  refine ⟨hτ0 t ht, hWzero t ht, ?_, hGconst t ht⟩
  unfold TowerData.Omega
  rw [ite_eq_right hk0, hWzero t ht]; ring

/-- With positive `frakA k` and `rho k`, the scheduled steering constant of layer `k + 1` and the
tilt of any parameters that use it are positive. -/
theorem steerSched_pos {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ) (hA : 0 < T.frakA k)
    (hρ : 0 < T.rho k) (P : LayerParams) (hP : P.steer = T.steerSched (k + 1)) :
    0 < T.steerSched (k + 1) ∧ 0 < P.psi0 := by
  have hst : 0 < T.steerSched (k + 1) := by
    unfold TowerData.steerSched Schedule.steerR
    split_ifs with h
    · positivity
    · rw [Nat.add_sub_cancel]; positivity
  refine ⟨hst, ?_⟩
  unfold LayerParams.psi0
  rw [hP]
  exact mul_pos hst (Real.rpow_pos_of_pos P.aPrev_pos _)

/-- On the free window the child's growth and `whatD` are continuous and solve the amplitude system
`growth' = σ a whatD`, `whatD' = σ b growth` with the coefficients of its recipe. -/
theorem child_window_kinematics {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ) (βnext : ℝ)
    (c : ControlMember flatScheme) (T' : TowerData κ Pr)
    (hrun : T.IsStageRun flatScheme T' k c βnext)
    (R : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) (T'.t (k + 1))))
    (hR : T'.IsKinOn (k + 1) (T'.t (k + 1)) R) :
    ContinuousOn (T'.growth (k + 1)) (Icc (T.t k) (T'.manStart (k + 1))) ∧
    ContinuousOn (T'.whatD (k + 1)) (Icc (T.t k) (T'.manStart (k + 1))) ∧
    (∀ t' ∈ Ioo (T.t k) (T'.manStart (k + 1)),
      HasDerivAt (T'.growth (k + 1))
        ((T'.bg (k + 1) (T'.t (k + 1))).sigma κ * R.a t' * T'.whatD (k + 1) t') t' ∧
      HasDerivAt (T'.whatD (k + 1))
        ((T'.bg (k + 1) (T'.t (k + 1))).sigma κ * R.b t' * T'.growth (k + 1) t') t') ∧
    T'.growth (k + 1) (T.t k) = 1 ∧ T'.whatD (k + 1) (T.t k) = 0 := by
  have htk : T'.t k = T.t k := (hrun.agrees.times k le_rfl).1
  have htIn : (T'.bg (k + 1) (T'.t (k + 1))).tIn = T.t k := by cas
  have hτ : (T'.bg (k + 1) (T'.t (k + 1))).τ = T'.t (k + 1) := rfl
  have htInT : T'.tIn (k + 1) = T.t k := by cas
  obtain ⟨hlt1, hlt2⟩ := hrun.tD_gt
  set J : Set ℝ := Icc (T.t k) (T'.t (k + 1))
  have hJeq : Icc (T'.bg (k + 1) (T'.t (k + 1))).tIn (T'.bg (k + 1) (T'.t (k + 1))).τ = J := by
    grind
  have hJK : Icc (T'.tIn (k + 1)) (T'.t (k + 1)) = J := by rw [htInT]
  have hsJ : T.t k ∈ J := ⟨le_rfl, by linarith⟩
  have hwinJ : Icc (T.t k) (T'.manStart (k + 1)) ⊆ J := Icc_subset_Icc le_rfl hlt2.le
  have heqn : ∀ t' ∈ J, HasDerivWithinAt (fun τ ↦ R.Rhat τ (T.t k))
      ((((T'.bg (k + 1) (T'.t (k + 1))).sigma κ •
        ampGen (R.a t') (R.b t')).comp (R.Rhat t' (T.t k)))) J t' := by
    intro t' ht'
    have h := R.prop.eqn (T.t k) (by rw [hJeq]; exact hsJ) t' (by rw [hJeq]; exact ht')
    rw [hJeq] at h
    exact h
  have hReq : ∀ t' ∈ J, R.Rhat t' (T.t k) = T'.Rhat (k + 1) t' (T.t k) := by
    intro t' ht'
    exact hR.Rhat_eq (T.t k) (by rw [hJK]; exact hsJ) t' (by rw [hJK]; exact ht')
  have hgrowth_def : T'.growth (k + 1) = fun τ ↦ T'.Rhat (k + 1) τ (T.t k) (e 0) 0 := by
    funext τ; change T'.Rhat (k + 1) τ (T'.tIn (k + 1)) (e 0) 0 = _; rw [htInT]
  have hwhat_def : T'.whatD (k + 1) = fun τ ↦ T'.Rhat (k + 1) τ (T.t k) (e 0) 1 := by
    funext τ; change T'.Rhat (k + 1) τ (T'.tIn (k + 1)) (e 0) 1 = _; rw [htInT]
  have hvec : ∀ t' ∈ J, HasDerivWithinAt (fun τ ↦ T'.Rhat (k + 1) τ (T.t k) (e 0))
      ((((T'.bg (k + 1) (T'.t (k + 1))).sigma κ • ampGen (R.a t') (R.b t')).comp
        (T'.Rhat (k + 1) t' (T.t k))) (e 0)) J t' := by
    intro t' ht'
    have h1 : HasDerivWithinAt (fun τ ↦ T'.Rhat (k + 1) τ (T.t k))
        ((((T'.bg (k + 1) (T'.t (k + 1))).sigma κ • ampGen (R.a t') (R.b t')).comp
          (T'.Rhat (k + 1) t' (T.t k)))) J t' := by
      rw [← hReq t' ht']
      exact (heqn t' ht').congr_of_mem (fun τ hτ ↦ (hReq τ hτ).symm) ht'
    simpa using h1.clm_apply (hasDerivWithinAt_const t' J (e 0))
  have hG : ∀ t' ∈ J, HasDerivWithinAt (T'.growth (k + 1))
      ((T'.bg (k + 1) (T'.t (k + 1))).sigma κ * R.a t' * T'.whatD (k + 1) t') J t' := by
    intro t' ht'
    rw [hgrowth_def]
    refine (Tower.hasDerivWithinAt_apply_coord (hvec t' ht') 0).congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
      (ampGen_opNorm_apply_aux _ _ _).1, hwhat_def, mul_assoc]
  have hW : ∀ t' ∈ J, HasDerivWithinAt (T'.whatD (k + 1))
      ((T'.bg (k + 1) (T'.t (k + 1))).sigma κ * R.b t' * T'.growth (k + 1) t') J t' := by
    intro t' ht'
    rw [hwhat_def]
    refine (Tower.hasDerivWithinAt_apply_coord (hvec t' ht') 1).congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
      (ampGen_opNorm_apply_aux _ _ _).2, hgrowth_def, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (fun t' ht' ↦ (hG t' (hwinJ ht')).continuousWithinAt.mono hwinJ)
  · exact (fun t' ht' ↦ (hW t' (hwinJ ht')).continuousWithinAt.mono hwinJ)
  · intro t' ht'
    have hmemJ : t' ∈ J := hwinJ (Ioo_subset_Icc_self ht')
    have hnhds : J ∈ nhds t' := Icc_mem_nhds ht'.1 (lt_trans ht'.2 hlt2)
    exact ⟨(hG t' hmemJ).hasDerivAt hnhds, (hW t' hmemJ).hasDerivAt hnhds⟩
  · rw [hgrowth_def]
    change T'.Rhat (k + 1) (T.t k) (T.t k) (e 0) 0 = 1
    rw [← hReq (T.t k) hsJ, R.prop.init (T.t k) (by rw [hJeq]; exact hsJ)]
    simp [e]
  · rw [hwhat_def]
    change T'.Rhat (k + 1) (T.t k) (T.t k) (e 0) 1 = 0
    rw [← hReq (T.t k) hsJ, R.prop.init (T.t k) (by rw [hJeq]; exact hsJ)]
    simp [e]

/-- When the parent's wave vector is vertical and upward, the normalised child tilt is the slope
`ξ_1 / ξ_0` of the child's unit frequency wave vector. -/
theorem child_sweep_band_aux_childZ {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ) (t' y : ℝ)
    (hy : 0 < y) (hxi : T.xiN k t' = y • e 1) (hψ : T.psi0 (k + 1) ≠ 0) :
    T.childZ k t' = (T.xiN (k + 1) t') 1 / (T.xiN (k + 1) t') 0 := by
  obtain ⟨h1, h2, -, -, -⟩ := WindowKit.child_sweep_band_aux_frame (T.xiN (k + 1) t')
  have hne : ‖e 1‖ = 1 := by simp [e]
  have hnorm : ‖T.xiN k t'‖ = y := by
    rw [hxi, norm_smul, Real.norm_eq_abs, abs_of_pos hy, hne, mul_one]
  have hunit : (‖T.xiN k t'‖)⁻¹ • T.xiN k t' = e 1 := by
    rw [hnorm, hxi, smul_smul, inv_mul_cancel₀ hy.ne', one_smul]
  unfold TowerData.childZ TowerData.childC
  rw [hunit, h1, h2]
  field_simp

/-- The bookkeeping facts on the free window: positivity of `κ`, the times and their order, the
agreement of the old layers with `T`, the flat values and the small tilts and error sizes. -/
theorem child_sweep_band_aux_consts {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hS : T.State Cg k) (βnext : ℝ) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (hrun : T.IsStageRun flatScheme T' k c βnext)
    (hcond : ∀ s ∈ Icc (T.t k) (T'.manStart (k + 1)), StageRecords Cg Cε T T' k s)
    (habs10 : Abs10UpTo (k + 1) (T'.epsJ Cε) (fun j ↦ T'.psi0 j)) :
    0 < κ ∧ T'.t k = T.t k ∧ T.t k < T'.manStart (k + 1) ∧ T'.manStart (k + 1) < T'.t (k + 1) ∧
    T'.tIn (k + 1) = T.t k ∧ T'.tIn k = T.t (k - 1) ∧ T.t (k - 1) < T.t k ∧
    (∀ i ≤ k, 0 < T'.Aflat i ∧ T'.Aflat i = T.Aflat i ∧ T'.t i = T.t i ∧
      ∀ t' ≤ T.t k, T'.xiN i t' = T.xiN i t') ∧
    (∑ i ∈ Finset.range (k - 1), T'.sigmaFlat i ≤ 1.1e-5 * T'.sigmaFlat (k - 1)) ∧
    T'.epsJ Cε k * T'.sigmaFlat k ≤ 1e-5 * T'.sigmaFlat (k - 1) ∧
    (0 < T'.psi0 k ∧ T'.psi0 k ≤ 0.01) ∧ 0 < T'.psi0 (k + 1) ∧ 0 < T'.sigmaFlat (k - 1) ∧
    (∀ i < k, 0 ≤ T'.epsJ Cε i ∧ T'.epsJ Cε i ≤ 2.7e-8) ∧ T.Aflat 0 = T.base.A0 := by
  have hSR := hS.1
  obtain ⟨hκ, hAflat0, hκA0⟩ := WindowKit.child_sweep_band_aux_kappa T k Cg hS
  have hagree := WindowKit.child_sweep_band_aux_agree T T' k hrun.agrees hSR.t_mono
  have htk : T'.t k = T.t k := (hagree k le_rfl).2.2.2.2.2
  have ht0D : T.t k < T'.manStart (k + 1) := hrun.win_pos
  have htD1 : T'.manStart (k + 1) < T'.t (k + 1) := hrun.tD_gt.2
  have htkm1 : T.t (k - 1) < T.t k :=
    hSR.t_mono (show k - 1 ∈ {i : ℕ | i ≤ k} by change k - 1 ≤ k; omega) (show k ∈
      {i : ℕ | i ≤ k} by
      change k ≤ k; exact le_rfl) (by omega)
  have htInk : T'.tIn k = T.t (k - 1) := by
    change T'.t (k - 1) = _; exact (hagree (k - 1) (by omega)).2.2.2.2.2
  have htInk1 : T'.tIn (k + 1) = T.t k := by cas
  obtain ⟨hSC, _, hPDE, -, _⟩ := hcond (T'.manStart (k + 1)) ⟨ht0D.le, le_rfl⟩
  have hAk : ∀ u ∈ Icc (T.t k) (T'.manStart (k + 1)),
      Real.exp (-(1e-6 : ℝ)) ≤ T'.Agrad k u / T'.Aflat k := fun u hu ↦ (hSC.2.2.2.2.1 u hu).1
  have hAflat_pos : ∀ i ≤ k, 0 < T'.Aflat i := by
    intro i hi; rw [(hagree i hi).2.2.1]; exact hSR.Aflat_pos i hi
  have hψk : 0 < T'.psi0 k ∧ T'.psi0 k ≤ 0.01 := by
    obtain ⟨⟨Rk, -, -, Kk, -, hGk, -⟩, -⟩ := hPDE k hk le_rfl
    exact ⟨hGk.psi0_pos, hGk.psi0_le⟩
  have hψ0 : 0 < T'.psi0 (k + 1) := by
    have hfr : 0 < T.frakA k := by
      unfold TowerData.frakA; exact mul_pos hκ (hSR.Aflat_pos k le_rfl)
    have hρ : 0 < T.rho k := by
      unfold TowerData.rho
      exact div_pos (hSR.Aflat_pos k le_rfl) (hSR.Aflat_pos (k - 1) (by omega))
    exact (steerSched_pos T k hfr hρ (T'.P (k + 1)) hrun.sched.1).2
  have hσpos : 0 < T'.sigmaFlat (k - 1) :=
    Real.sqrt_pos.2 (mul_pos hκ (hAflat_pos (k - 1) (by omega)))
  have hsqσ : ∀ i, T'.sigmaFlat i = Real.sqrt κ * Real.sqrt (T'.Aflat i) :=
    fun i ↦ Real.sqrt_mul hκ.le _
  have hladder := WindowKit.geometric_ladder_sums (fun i ↦ T'.Aflat i) k hk
      (fun i hi ↦ hAflat_pos i hi)
    (fun i h1 h2 ↦ by
      have hρ := hSR.S7_rho i h1 h2
      change (1e10 : ℝ) * T'.Aflat (i - 1) ≤ T'.Aflat i
      rw [(hagree i h2).2.2.1, (hagree (i - 1) (by omega)).2.2.1]
      unfold TowerData.rho at hρ
      rw [le_div_iff₀ (hSR.Aflat_pos (i - 1) (by omega))] at hρ
      exact hρ)
  have hsumσ : ∑ i ∈ Finset.range (k - 1), T'.sigmaFlat i ≤ 1.1e-5 * T'.sigmaFlat (k - 1) := by
    have h := mul_le_mul_of_nonneg_left hladder.2 (Real.sqrt_nonneg κ)
    rw [Finset.mul_sum] at h
    simp_rw [hsqσ]
    calc ∑ i ∈ Finset.range (k - 1), Real.sqrt κ * Real.sqrt (T'.Aflat i)
        ≤ Real.sqrt κ * (1.1e-5 * Real.sqrt (T'.Aflat (k - 1))) := h
      _ = 1.1e-5 * (Real.sqrt κ * Real.sqrt (T'.Aflat (k - 1))) := by ring
  have hεold : ∀ i < k, 0 ≤ T'.epsJ Cε i ∧ T'.epsJ Cε i ≤ 2.7e-8 := by
    intro i hi
    obtain ⟨-, hab, -⟩ := habs10
    obtain ⟨h0, h1⟩ := hab i (by omega)
    obtain ⟨⟨Ri, -, -, Ki, -, hGi, -⟩, -⟩ := hPDE (i + 1) (by omega) (by omega)
    have hp : T'.psi0 (i + 1) ≤ 0.01 := hGi.psi0_le
    have hp0 : 0 < T'.psi0 (i + 1) := hGi.psi0_pos
    refine ⟨h0, h1.trans ?_⟩
    have : T'.psi0 (i + 1) ^ 2 ≤ 0.01 ^ 2 := pow_le_pow_left₀ hp0.le hp 2
    nlinarith
  have hεk : T'.epsJ Cε k * T'.sigmaFlat k ≤ 1e-5 * T'.sigmaFlat (k - 1) := by
    obtain ⟨-, hab, -⟩ := habs10
    obtain ⟨_, hε⟩ := hab k le_rfl
    have hρ10 : (1e10 : ℝ) ≤ T.rho k := hSR.S7_rho k hk le_rfl
    have hρpos : 0 < T.rho k := lt_of_lt_of_le (by norm_num) hρ10
    have hσk : T'.sigmaFlat k = T'.sigmaFlat (k - 1) * Real.sqrt (T.rho k) := by
      rw [hsqσ, hsqσ, mul_assoc, ← Real.sqrt_mul (hAflat_pos (k - 1) (by omega)).le]
      congr 2
      rw [(hagree k le_rfl).2.2.1, (hagree (k - 1) (by omega)).2.2.1]
      unfold TowerData.rho
      field_simp [(hSR.Aflat_pos (k - 1) (by omega)).ne']
    have hAm : Real.exp (-1e-6) * T.frakA k ≤ T'.frakAman k := by
      unfold TowerData.frakAman TowerData.frakA
      have h1 := hAk (T'.manStart (k + 1)) ⟨ht0D.le, le_rfl⟩
      rw [le_div_iff₀ (hAflat_pos k le_rfl), (hagree k le_rfl).2.2.1] at h1
      nlinarith [hκ.le]
    have hψeq : T'.psi0 (k + 1) = (T'.P (k + 1)).steer * (T'.P (k + 1)).aPrev ^
        (-(1 / 3 : ℝ)) := rfl
    rw [hrun.sched.1, hrun.sched.2] at hψeq
    have hbudget : T'.epsJ Cε k * Real.sqrt (T.rho k) ≤ 1e-5 := by
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · have hk1' : k = 1 := by omega
        have hsteer : T.steerSched (k + 1) = 0.45 / Real.sqrt 2 := by
          unfold TowerData.steerSched Schedule.steerR; rw [ite_eq_left (by omega)]
        rw [hsteer] at hψeq
        have hρ1 := hSR.S7_rho1
        have hA1 : Real.exp (-1e-6) * 1e5 * T.rho k ≤ T'.frakAman k := by
          refine le_trans ?_ hAm
          have hfr : T.frakA k = κ * T.Aflat 0 * T.rho k := by
            unfold TowerData.frakA TowerData.rho; rw [hk1']
            field_simp [(hSR.Aflat_pos 0 (by omega)).ne']
          rw [hfr]
          have := Real.exp_pos (-1e-6)
          nlinarith [mul_le_mul_of_nonneg_left hκA0 (mul_nonneg this.le hρpos.le)]
        have hρbig : (2.8e23 : ℝ) ≤ T.rho k := by
          rw [hk1']
          refine le_trans ?_ hρ1
          have h5 : (1 : ℝ) ≤ κ * T.base.A0 / 1e5 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1e5), one_mul]
            simpa only [hAflat0] using hκA0
          nlinarith [one_le_pow₀ (n := 2) h5]
        exact (WindowKit.window_jet_budget (T'.epsJ Cε k) (T'.psi0 (k + 1)) (T.rho k) (T.frakA k)
            (T'.frakAman k)
          hε (Or.inr ⟨hA1, hρbig, hψeq⟩)).1
      · have hsteer : T.steerSched (k + 1) =
            55.2 * T.frakA k ^ (1 / 3 : ℝ) * T.rho k ^ (-(1 / 2 : ℝ)) := by
          unfold TowerData.steerSched Schedule.steerR; rw [ite_eq_right (by omega)]; simp
        rw [hsteer] at hψeq
        have hfrpos : 0 < T.frakA k := mul_pos hκ (hSR.Aflat_pos k le_rfl)
        exact (WindowKit.window_jet_budget (T'.epsJ Cε k) (T'.psi0 (k + 1)) (T.rho k) (T.frakA k)
            (T'.frakAman k)
          hε (Or.inl ⟨hfrpos, hAm, hρ10, by rw [hψeq]⟩)).1
    rw [hσk]
    calc T'.epsJ Cε k * (T'.sigmaFlat (k - 1) * Real.sqrt (T.rho k))
        = (T'.epsJ Cε k * Real.sqrt (T.rho k)) * T'.sigmaFlat (k - 1) := by ring
      _ ≤ 1e-5 * T'.sigmaFlat (k - 1) := mul_le_mul_of_nonneg_right hbudget hσpos.le
  exact ⟨hκ, htk, ht0D, htD1, htInk1, htInk, htkm1,
    fun i hi ↦ ⟨hAflat_pos i hi, (hagree i hi).2.2.1, (hagree i hi).2.2.2.2.2, fun t' ht' ↦
      ((hagree i hi).1 t' ht').1⟩,
    hsumσ, hεk, hψk, hψ0, hσpos, hεold, hAflat0⟩

end Tower
end BoussinesqBlowup
