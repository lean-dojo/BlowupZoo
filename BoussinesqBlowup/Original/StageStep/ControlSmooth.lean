/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic

public import BoussinesqBlowup.Original.TowerData.RunClass
import BoussinesqBlowup.Original.TowerData.Base
import BoussinesqBlowup.Original.StageStep.Landing.Prefix.LeverTilt
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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

/-!
# The hold phase follows the window law

After the over-tilt the stage law holds the parent still. `hold_is_window_law` shows that on the
hold phase of a stage run, from the end `t (k + 1)` of the stage on, the stirrer turns at the rate
`-Strue (k + 1)`, the window law of the parked child. The auxiliary lemmas supply the geometry: a
vertical wave vector, the rotation rate it then feels, and a bound on the realised over-tilt angle.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- If the tilt `τ` satisfies both `tan τ = ψ0 / C` with the tilt coordinate `C` of `ξ` relative to
`ζ` and `tan τ = -ζ_0 / ζ_1`, then `ξ` is vertical, `ξ_0 = 0`. -/
theorem hold_is_window_law_aux_vertical (ξ ζ : R2) (ψ₀ τ : ℝ) (hψ₀ : ψ₀ ≠ 0)
    (hQ : 0 < inner ℝ (perp ξ) ζ)
    (hC : 0 < ψ₀ * inner ℝ ξ ((‖ζ‖)⁻¹ • ζ) / inner ℝ (perp ξ) ((‖ζ‖)⁻¹ • ζ))
    (htan : Real.tan τ = ψ₀ / (ψ₀ * inner ℝ ξ ((‖ζ‖)⁻¹ • ζ) / inner ℝ (perp ξ) ((‖ζ‖)⁻¹ • ζ)))
    (htau : Real.tan τ = -(ζ 0) / ζ 1) :
    ξ 0 = 0 := by
  have hin := inner_coord
  obtain ⟨hp0, hp1⟩ := frame2D_facts_aux_perp_coord ξ
  have hsm : ∀ i, ((‖ζ‖)⁻¹ • ζ) i = (‖ζ‖)⁻¹ * ζ i := fun i ↦ by simp
  simp only [hin, hp0, hp1, hsm] at hQ hC htan
  set a := ζ 0
  set b := ζ 1
  set x0 := ξ 0
  set x1 := ξ 1 with hx1
  have hC' : ψ₀ * (x0 * ((‖ζ‖)⁻¹ * a) + x1 * ((‖ζ‖)⁻¹ * b)) /
      (-x1 * ((‖ζ‖)⁻¹ * a) + x0 * ((‖ζ‖)⁻¹ * b)) =
      ψ₀ * (x0 * a + x1 * b) / (-x1 * a + x0 * b) := by grind
  rw [hC'] at hC htan
  have hQne : (-x1 * a + x0 * b) ≠ 0 := hQ.ne'
  have hP : x0 * a + x1 * b ≠ 0 := by grind
  have hratio : ψ₀ / (ψ₀ * (x0 * a + x1 * b) / (-x1 * a + x0 * b)) =
      (-x1 * a + x0 * b) / (x0 * a + x1 * b) := by
    field_simp
  rw [hratio] at htan
  rw [htan] at htau
  by_cases hb0 : b = 0
  · exfalso
    rw [hb0, div_zero, div_eq_zero_iff] at htau
    rw [hb0] at hQ hP
    rcases htau with h | h
    · linarith
    · exact hP h
  have hcross : (-x1 * a + x0 * b) * b = -a * (x0 * a + x1 * b) := (div_eq_div_iff hP hb0).1 htau
  have hsq : x0 * (a ^ 2 + b ^ 2) = 0 := by nlinarith
  have hpos : 0 < a ^ 2 + b ^ 2 := by positivity
  exact (mul_eq_zero.1 hsq).resolve_right hpos.ne'

/-- For a vertical `ξ` and a gradient `D` with `(D e_0)_1 = 0`, the rotation rate of `ξ` under
`D - d J` is `-d`. -/
theorem hold_is_window_law_aux_strue (ξ : R2) (D : R2 →L[ℝ] R2) (d : ℝ)
    (h0 : ξ 0 = 0) (h1 : ξ 1 ≠ 0)
    (hD : (D (e 0)) 1 = 0) :
    -(inner ℝ ξ (D (perp ξ) - d • perp (perp ξ))) / ‖ξ‖ ^ 2 = -d := by
  have hin := inner_coord
  have hp : perp ξ = (-(ξ 1)) • e 0 := by
    unfold perp; rw [h0, zero_smul, add_zero]
  have hpp : perp (perp ξ) = (-(ξ 1)) • e 1 := by
    obtain ⟨q0, q1⟩ := frame2D_facts_aux_perp_coord ξ
    change (-(perp ξ 1)) • e 0 + (perp ξ 0) • e 1 = _
    rw [q0, q1, h0, neg_zero, zero_smul, zero_add]
  have hnorm : ‖ξ‖ ^ 2 = ξ 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hin, h0]; ring
  rw [hpp, hp, map_smul, hnorm, hin]
  have e10 : (e 1 : R2) 0 = 0 := by simp [BoussinesqBlowup.e]
  have e11 : (e 1 : R2) 1 = 1 := by simp [BoussinesqBlowup.e]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h0, hD, e10, e11]
  field_simp
  ring

/-- For `0 < ψ0 ≤ 0.01` the angle `ψ0` times the realised flat over-tilt control is below `π / 2`.
-/
theorem hold_is_window_law_aux_pe_lt (ψ₀ σv D sv : ℝ) (C : ℝ → ℝ) (hψ₀ : 0 < ψ₀)
    (hψ₀' : ψ₀ ≤ 0.01) (s : ℝ) :
    |ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv D sv C s| < Real.pi / 2 := by
  have hpi : (0.01 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have harc : ∀ y : ℝ, |ψ₀ * (Real.arctan y / ψ₀)| < Real.pi / 2 := by
    intro y
    rw [mul_div_cancel₀ _ hψ₀.ne']
    exact abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan y, Real.arctan_lt_pi_div_two y⟩
  unfold ReducedSystem.flatRealizedControl
  split_ifs with h1 h2
  · obtain ⟨h0, h1'⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux s
    unfold flatControl
    rw [abs_of_nonneg (mul_nonneg hψ₀.le h0)]
    calc ψ₀ * flatStep s ≤ ψ₀ * 1 := mul_le_mul_of_nonneg_left h1' hψ₀.le
      _ < Real.pi / 2 := by linarith
  · unfold ReducedSystem.flatOverTiltControl; exact harc _
  · unfold holdControl; exact harc _

/-- On a stage run that has passed its end `t (k + 1)`, with its records holding up to `t₁`, the
stirrer angle has derivative `-Strue (k + 1)` on `(t (k + 1), t₁)` and the same right derivative at
`t (k + 1)`. -/
theorem hold_is_window_law {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ) (T₀ T : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ) (hrun : T₀.IsStageRun flatScheme T k c βnext)
    (hpart : IsPartialRun T₀ T k c βnext t₁) (ht₁ : T.t (k + 1) < t₁)
    (hrec : ∀ s ∈ Icc (T₀.t k) t₁, StageRecords Cg Cε T₀ T k s)
    (hS : T₀.State Cg k) (hwf : (T.bg (k + 1) t₁).WellFormed) (hβ : 0 < βnext)
    (hψ₀le : T.psi0 (k + 1) ≤ 0.01) :
    (∀ t' ∈ Ioo (T.t (k + 1)) t₁, HasDerivAt T.ψ (-(T.Strue (k + 1) t')) t') ∧
    HasDerivWithinAt T.ψ (-(T.Strue (k + 1) (T.t (k + 1)))) (Ici (T.t (k + 1))) (T.t (k + 1)) := by
  have hpart' := hpart
  obtain ⟨hagree, hβeq, -, _, _, -, -, -, -, hsmooth, -, -, hman, hkin⟩ := hpart
  obtain ⟨hms1, hms2⟩ := hrun.tD_gt
  have hTk : T.t k = T₀.t k := (hagree.times k le_rfl).1
  have htk0 : 0 < T₀.t k := by
    have h := hS.1.t_mono (show (0 : ℕ) ∈ {i | i ≤ k} by simp)
        (show k ∈ {i | i ≤ k} by simp) (by omega)
    rwa [hS.1.t_zero] at h
  have hmst₁ : T.manStart (k + 1) ≤ t₁ := (hms2.trans ht₁).le
  have hin := inner_coord
  have hdiff : ∀ t' ∈ Ioo (T₀.t k) t₁, DifferentiableAt ℝ T.ψ t' := by
    intro t' ht'
    have h0 : 0 < t' := htk0.trans ht'.1
    exact ((hsmooth.differentiableOn (by simp)) t' ⟨h0.le, ht'.2.le⟩).differentiableAt
        (Icc_mem_nhds h0 ht'.2)
  obtain ⟨-, ψref, pe, C, SD, hinit, hrefder, hexc, hCψ⟩ := hman hmst₁
  obtain ⟨ψref₀, _, -, hexc₀⟩ := hrun.manoeuvre
  obtain ⟨sv, σv, hsv, hbefore, hcross, -, hpe, hSD⟩ := hexc
  obtain ⟨sv₀, σv₀, hsv₀, hbefore₀, hcross₀, -, -, hSD₀⟩ := hexc₀
  have hD : (0.2 : ℝ) ≤ c.D := c.lo
  have hslow_eq : ∀ t, T.slow k t = T.varpiS k * (t - T.manStart (k + 1)) := fun t ↦ rfl
  have hϖ : 0 < T.varpiS k := by
    have h1 : 0 < T.slow k (T.t (k + 1)) := by rw [hSD₀]; linarith
    rw [hslow_eq] at h1
    rcases mul_pos_iff.1 h1 with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · linarith
  have hψ₀pos : 0 < T.psi0 (k + 1) := by
    have h : T.varpiS k = T.psi0 (k + 1) * Real.sqrt (κ * T.Agrad k (T.manStart (k + 1))) := rfl
    rw [h] at hϖ
    rcases mul_pos_iff.1 hϖ with ⟨h', -⟩ | ⟨-, h'⟩
    · exact h'
    · exact absurd h' (not_lt.2 (Real.sqrt_nonneg _))
  have hψ₀0 : T.psi0 (k + 1) ≠ 0 := hψ₀pos.ne'
  have hinv : ∀ t, T.ofSlow k (T.slow k t) = t := by
    intro t
    have hϖ' := hϖ.ne'
    unfold TowerData.varpiS at hϖ'
    unfold TowerData.ofSlow TowerData.slow TowerData.varpiS
    rw [mul_div_cancel_left₀ _ hϖ']
    ring
  have hinv' : ∀ s, T.slow k (T.ofSlow k s) = s := by
    intro s
    rw [hslow_eq]
    unfold TowerData.ofSlow
    field_simp
    ring
  have hslow_le : ∀ t t', t ≤ t' → T.slow k t ≤ T.slow k t' := fun t t' h ↦ by
    rw [hslow_eq, hslow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have hCagree : ∀ s ∈ Icc 0 (T.slow k t₁), C s = T.childC k (T.ofSlow k s) := by
    intro s hs
    have hlo : T.manStart (k + 1) ≤ T.ofSlow k s := by
      unfold TowerData.ofSlow; have := div_nonneg hs.1 hϖ.le; linarith
    have hhi : T.ofSlow k s ≤ t₁ := by
      have h : T.ofSlow k s ≤ T.ofSlow k (T.slow k t₁) := by
        unfold TowerData.ofSlow
        have := div_le_div_of_nonneg_right hs.2 hϖ.le
        linarith
      rwa [hinv] at h
    have h := (hCψ (T.ofSlow k s) ⟨hlo, hhi⟩).1
    rwa [hinv'] at h
  have hsvt₁ : sv₀ ≤ T.slow k t₁ := by
    have := hslow_le _ _ ht₁.le
    rw [hSD₀] at this; linarith
  have hsv_eq : sv = sv₀ := by
    rcases lt_trichotomy sv sv₀ with h | h | h
    · exfalso
      have h1 := hbefore₀ sv ⟨hsv.le, h⟩
      have h2 := hcross
      rw [hCagree sv ⟨hsv.le, h.le.trans hsvt₁⟩] at h2
      linarith
    · exact h
    · exfalso
      have h1 := hbefore sv₀ ⟨hsv₀.le, h⟩
      rw [hCagree sv₀ ⟨hsv₀.le, hsvt₁⟩] at h1
      linarith
  have hSD' : SD = T.slow k (T.t (k + 1)) := by rw [hSD, hsv_eq, hSD₀]
  have hpe_hold : ∀ t ∈ Icc (T.t (k + 1)) t₁, pe (T.slow k t) =
      Real.arctan (T.psi0 (k + 1) / T.childC k t) := by
    intro t ht
    have hmt : T.manStart (k + 1) ≤ t := hms2.le.trans ht.1
    have hCt := (hCψ t ⟨hmt, ht.2⟩).1
    have hge : sv + c.D ≤ T.slow k t := by rw [← hSD, hSD']; exact hslow_le _ _ ht.1
    have hs0 : 0 ≤ T.slow k t := by linarith
    rw [hpe _ hs0]
    unfold ReducedSystem.flatRealizedControl
    rw [ite_eq_right (by linarith)]
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [ite_eq_left heq.symm.le, ← heq]
      unfold ReducedSystem.flatOverTiltControl ReducedSystem.flatBeta ReducedSystem.flatHump
      have hu : flatStep ((sv + c.D - sv) / ReducedSystem.u0) = 1 := by
        apply ReducedSystem.flatStep_of_one_le
        rw [le_div_iff₀ (by unfold ReducedSystem.u0; norm_num)]
        unfold ReducedSystem.u0; linarith
      have hu' : flatStep ((sv + c.D - sv - c.D + ReducedSystem.u0) / ReducedSystem.u0) = 1 := by
        apply ReducedSystem.flatStep_of_one_le
        rw [show sv + c.D - sv - c.D + ReducedSystem.u0 = ReducedSystem.u0 by ring,
            div_self (by unfold ReducedSystem.u0; norm_num)]
      rw [← heq] at hCt
      rw [hu, hu', hCt]
      simp only [sub_self, mul_zero, add_zero, zero_add, mul_one]
      field_simp
    · rw [ite_eq_right (not_le.2 hgt)]
      unfold holdControl
      rw [hCt]
      field_simp
  obtain ⟨-, -, hpde1, -, -⟩ := hrec t₁ ⟨hms1.le.trans hmst₁, le_rfl⟩
  obtain ⟨⟨R', _, -, K', hS4', -, -⟩, -⟩ := hpde1 k hk le_rfl
  have hwfk : (T.bg k t₁).WellFormed := hS4'.wf
  have hpeH : ∃ ψr : ℝ → ℝ, ψr (T.manStart (k + 1)) = T.ψ (T.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T.manStart (k + 1)) t₁,
        HasDerivWithinAt ψr (-(T.Strue k t')) (Icc (T.manStart (k + 1)) t₁) t') ∧
      ∀ t' ∈ Icc (T.manStart (k + 1)) t₁, |T.ψ t' - ψr t'| < Real.pi / 2 := by
    refine ⟨ψref, hinit, hrefder, fun t' ht' ↦ ?_⟩
    have hs0 : 0 ≤ T.slow k t' := by rw [hslow_eq]; exact mul_nonneg hϖ.le (by linarith [ht'.1])
    rw [(hCψ t' ht').2, add_sub_cancel_left, hpe _ hs0]
    exact hold_is_window_law_aux_pe_lt _ _ _ _ _ hψ₀pos hψ₀le _
  have hlt := (lever_tilt_eq_excursion T₀ T k hk c βnext t₁ hpart' Cg hS hwfk hpeH).2.2.2 hmst₁
      ψref hinit hrefder
  have htilt : ∀ t ∈ Icc (T.t (k + 1)) t₁, T.tauTilt k t =
      Real.arctan (T.psi0 (k + 1) / T.childC k t) := by
    intro t ht
    have hmt : T.manStart (k + 1) ≤ t := hms2.le.trans ht.1
    rw [hlt t ⟨hmt, ht.2⟩, ← hpe_hold t ht]
    have := (hCψ t ⟨hmt, ht.2⟩).2
    linarith
  have hvert : ∀ t ∈ Icc (T.t (k + 1)) t₁, T.xiN (k + 1) t 0 = 0 ∧ T.xiN (k + 1) t 1 ≠ 0 := by
    intro t ht
    have hmt : T.manStart (k + 1) ≤ t := hms2.le.trans ht.1
    have htI : t ∈ Icc (T₀.t k) t₁ := ⟨hms1.le.trans hmt, ht.2⟩
    obtain ⟨-, hdrive, -, -, -⟩ := hrec t htI
    obtain ⟨-, -, hfloor, hlevel, -, -⟩ := hdrive
    have hfl : T.psi0 (k + 1) / Real.tan (T.psi0 (k + 1)) ≤ T.childC k t := by
      apply hfloor hmt
      refine ⟨sv₀, ⟨hsv₀.le, ?_⟩, hcross₀⟩
      have := hslow_le _ _ ht.1
      rw [hSD₀] at this; linarith
    have htanψ : 0 < Real.tan (T.psi0 (k + 1)) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two hψ₀pos (by linarith [Real.pi_gt_three])
    have hCpos : 0 < T.childC k t := lt_of_lt_of_le (div_pos hψ₀pos htanψ) hfl
    have htan1 : Real.tan (T.tauTilt k t) = T.psi0 (k + 1) / T.childC k t := by
      rw [htilt t ht, Real.tan_arctan]
    have htan2 : Real.tan (T.tauTilt k t) = -(T.xiN k t 0) / T.xiN k t 1 := by
      unfold TowerData.tauTilt TowerData.zc
      rw [Complex.tan_arg]
      simp
    have hx0 : T.xiN (k + 1) t 0 = 0 :=
      hold_is_window_law_aux_vertical (T.xiN (k + 1) t) (T.xiN k t) (T.psi0 (k + 1)) _ hψ₀0 hlevel
        (by unfold TowerData.childC at hCpos; exact hCpos)
          (by unfold TowerData.childC at htan1; exact htan1) htan2
    refine ⟨hx0, fun h1 ↦ ?_⟩
    rw [hin, (frame2D_facts_aux_perp_coord _).1,
        (frame2D_facts_aux_perp_coord _).2, hx0, h1] at hlevel
    simp at hlevel
  obtain ⟨R, hK, -⟩ := hkin (k + 1) (by omega) le_rfl
  have hM : 1 ≤ (T.P (k + 1)).M := by
    unfold LayerParams.M
    apply Nat.ceil_pos.2
    rw [hβeq]; positivity
  have htrans := hasDerivWithinAt_xiN (T.bg (k + 1) t₁) hwf (T.P (k + 1)).M hM R.Xt R.phase
  have hxiR : ∀ t ∈ Icc (T.t k) t₁, Layer.xiN R.Xt t = T.xiN (k + 1) t := by
    intro t ht
    have hX : Analysis.Poly.eval (R.Xt t) = T.X (k + 1) t := funext fun x ↦ hK.X_eq t ht x
    rw [TowerData.xiN, ite_eq_right (by omega : k + 1 ≠ 0), Layer.xiN,
        TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec, hX]
  have hD_eq : ∀ t ∈ Icc (T.t k) t₁, (T.bg (k + 1) t₁).D t = T.Dlt (k + 1) t := by
    intro t ht
    change fderiv ℝ (fun x ↦ T.Ult (k + 1) (min t t₁) x) 0 =
        fderiv ℝ (fun x ↦ T.Ult (k + 1) (min t t) x) 0
    rw [min_eq_left ht.2, min_self]
  have hξ : ∀ t ∈ Icc (T.t k) t₁, HasDerivWithinAt (T.xiN (k + 1))
      (-(ContinuousLinearMap.adjoint (T.Dlt (k + 1) t) (T.xiN (k + 1) t))) (Icc (T.t k) t₁) t := by
    intro t ht
    have h := htrans t ht
    rw [hxiR t ht, hD_eq t ht] at h
    exact h.congr_of_mem (fun s hs ↦ (hxiR s hs).symm) ht
  have hξ0 : ∀ t ∈ Icc (T.t k) t₁, HasDerivWithinAt (fun s ↦ T.xiN (k + 1) s 0)
      (-(ContinuousLinearMap.adjoint (T.Dlt (k + 1) t) (T.xiN (k + 1) t)) 0)
        (Icc (T.t k) t₁) t := by
    intro t ht
    exact (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t (hξ t ht)
  have hcoord : ∀ t, (ContinuousLinearMap.adjoint (T.Dlt (k + 1) t) (T.xiN (k + 1) t)) 0 =
      inner ℝ (T.Dlt (k + 1) t (e 0)) (T.xiN (k + 1) t) := by
    intro t
    have h1 := EuclideanSpace.inner_single_left (𝕜 := ℝ) (0 : Fin 2) (1 : ℝ)
      (ContinuousLinearMap.adjoint (T.Dlt (k + 1) t) (T.xiN (k + 1) t))
    simp only [map_one, one_mul] at h1
    rw [← h1, ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hshear : ∀ t ∈ Icc (T.t (k + 1)) t₁,
      -(ContinuousLinearMap.adjoint (T.Dlt (k + 1) t) (T.xiN (k + 1) t)) 0 = 0 →
      (T.Dlt (k + 1) t (e 0)) 1 = 0 := by
    intro t ht h
    obtain ⟨hx0, hx1⟩ := hvert t ht
    rw [hcoord, hin, hx0] at h
    have : (T.Dlt (k + 1) t (e 0)) 1 * T.xiN (k + 1) t 1 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hx1
  have hStrue : ∀ t ∈ Icc (T.t (k + 1)) t₁, (T.Dlt (k + 1) t (e 0)) 1 = 0 →
      T.Strue (k + 1) t = -(deriv T.ψ t) := by
    intro t ht hD1
    obtain ⟨hx0, hx1⟩ := hvert t ht
    unfold TowerData.Strue
    exact hold_is_window_law_aux_strue _ _ _ hx0 hx1 hD1
  have htk1 : T.t k < T.t (k + 1) := by rw [hTk]; exact hms1.trans hms2
  constructor
  · intro t' ht'
    have hI : t' ∈ Icc (T.t k) t₁ := ⟨(htk1.trans ht'.1).le, ht'.2.le⟩
    have hg0 : HasDerivAt (fun s ↦ T.xiN (k + 1) s 0) 0 t' := by
      apply (hasDerivAt_const t' (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
      exact (hvert s ⟨hs.1.le, hs.2.le⟩).1
    have hg1 : HasDerivAt (fun s ↦ T.xiN (k + 1) s 0)
        (-(ContinuousLinearMap.adjoint (T.Dlt (k + 1) t') (T.xiN (k + 1) t')) 0) t' :=
      (hξ0 t' hI).hasDerivAt (Icc_mem_nhds (htk1.trans ht'.1) ht'.2)
    have heq := hg0.unique hg1
    have hD1 := hshear t' ⟨ht'.1.le, ht'.2.le⟩ heq.symm
    rw [hStrue t' ⟨ht'.1.le, ht'.2.le⟩ hD1, neg_neg]
    exact (hdiff t' ⟨by rw [← hTk]; exact htk1.trans ht'.1, ht'.2⟩).hasDerivAt
  · have hI : T.t (k + 1) ∈ Icc (T.t k) t₁ := ⟨htk1.le, ht₁.le⟩
    have hev : (fun s ↦ T.xiN (k + 1) s 0) =ᶠ[𝓝[Ici (T.t (k + 1))] (T.t (k + 1))] fun _ ↦
        (0 : ℝ) := by
      filter_upwards [Ico_mem_nhdsGE ht₁] with s hs
      exact (hvert s ⟨hs.1, hs.2.le⟩).1
    have hg0 : HasDerivWithinAt (fun s ↦ T.xiN (k + 1) s 0) 0 (Ici (T.t (k + 1))) (T.t (k + 1)) :=
      (hasDerivWithinAt_const (T.t (k + 1)) (Ici (T.t (k + 1))) (0 : ℝ)).congr_of_eventuallyEq hev
        (hvert _ ⟨le_rfl, ht₁.le⟩).1
    have hg1 : HasDerivWithinAt (fun s ↦ T.xiN (k + 1) s 0)
        (-(ContinuousLinearMap.adjoint (T.Dlt (k + 1) (T.t (k + 1)))
          (T.xiN (k + 1) (T.t (k + 1)))) 0)
        (Ici (T.t (k + 1))) (T.t (k + 1)) :=
      ((hξ0 _ hI).hasDerivAt (Icc_mem_nhds htk1 ht₁)).hasDerivWithinAt
    have heq := (uniqueDiffWithinAt_Ici (T.t (k + 1))).eq_deriv _ hg0 hg1
    have hD1 := hshear _ ⟨le_rfl, ht₁.le⟩ heq.symm
    rw [hStrue _ ⟨le_rfl, ht₁.le⟩ hD1, neg_neg]
    exact (hdiff _ ⟨hms1.trans hms2, ht₁⟩).hasDerivAt.hasDerivWithinAt

end Tower
end BoussinesqBlowup
