/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Evolution.MemberRuns.PreCrossing.TowerRows

public import EulerBlowup.Tower.BaseRun.Reduced.DressedEquation
public import EulerBlowup.StageStep.NextStage.StateNext.Child

/-!
# The built first stage

`base_built_ring` turns a landed base run into the conditions of stage one: the numbers of the
first layer, the schedule condition `Abs10Sched` at stage 2, the PDE state and the ring site jet
bounds of layer 1 at its landing. `base_exists_cell_gauge` checks the gauge hypothesis of the
layer estimates along every partial run. The reduced equation of the base stage
(`base_reduced_ring`) is in `EulerBlowup.Tower.BaseRun.Reduced.DressedEquation`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff
namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- Numbers of the first layer with the base conditions: `κ_c A₀ = 10⁵`, `0.0068 ≤ ψ₀ ≤ 0.0069` and
`1449 ≤ γ* ≤ 1471`. -/
private theorem base_built_ring_aux_numbers {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (T : TowerData g b.kapC Pr) (hB : T.BaseOKRing Cg b) :
    b.kapC * T.pl.base.A0 = 1e5 ∧
      0 < (T.pl.P 1).psi0 ∧ (0.0068 : ℝ) ≤ (T.pl.P 1).psi0 ∧ (T.pl.P 1).psi0 ≤ 0.0069 ∧
      (1449 : ℝ) ≤ (T.pl.P 1).gammaStar ∧ (T.pl.P 1).gammaStar ≤ 1471 := by
  have hnorm : b.kapC * T.pl.base.A0 = 1e5 := hB.normalisation
  have hψ : (T.pl.P 1).psi0 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold LayerParams.psi0; rw [hB.steer1, hB.units1, hnorm]
  have hs2lo : (1.4142 : ℝ) ≤ Real.sqrt 2 := by cega
  have hs2hi : Real.sqrt 2 ≤ 1.4143 := by cas
  have hcube : ∀ {y : ℝ}, 0 < y → (y ^ (3 : ℕ) ≤ 1e5 → y ≤ (1e5 : ℝ) ^ (1 / 3 : ℝ)) ∧
      (1e5 ≤ y ^ (3 : ℕ) → (1e5 : ℝ) ^ (1 / 3 : ℝ) ≤ y) := by
    intro y hy
    have hroot : ((1e5 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 1e5 := by cas
    have hr0 : 0 ≤ (1e5 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by norm_num) _
    constructor
    · intro h; by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt hr0 (by norm_num : (3 : ℕ) ≠ 0); rw [hroot] at this; linarith
    · intro h; by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt hy.le (by norm_num : (3 : ℕ) ≠ 0); rw [hroot] at this; linarith
  have hclo : (46.4 : ℝ) ≤ (1e5 : ℝ) ^ (1 / 3 : ℝ) :=
    (hcube (by norm_num : (0 : ℝ) < 46.4)).1 (by norm_num)
  have hchi : (1e5 : ℝ) ^ (1 / 3 : ℝ) ≤ 46.5 :=
    (hcube (by norm_num : (0 : ℝ) < 46.5)).2 (by norm_num)
  have hinv : (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) = ((1e5 : ℝ) ^ (1 / 3 : ℝ))⁻¹ :=
    Real.rpow_neg (by norm_num) _
  have hc0 : 0 < (1e5 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hψ' : (T.pl.P 1).psi0 = 0.45 / (Real.sqrt 2 * (1e5 : ℝ) ^ (1 / 3 : ℝ)) := by grind
  have hden_lo : (1.4142 * 46.4 : ℝ) ≤ Real.sqrt 2 * (1e5 : ℝ) ^ (1 / 3 : ℝ) :=
    mul_le_mul hs2lo hclo (by norm_num) (Real.sqrt_nonneg _)
  have hden_hi : Real.sqrt 2 * (1e5 : ℝ) ^ (1 / 3 : ℝ) ≤ 1.4143 * 46.5 :=
    mul_le_mul hs2hi hchi hc0.le (by norm_num)
  have hden0 : 0 < Real.sqrt 2 * (1e5 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hψlo : (0.0068 : ℝ) ≤ (T.pl.P 1).psi0 := by
    rw [hψ', le_div_iff₀ hden0]; nlinarith
  have hψhi : (T.pl.P 1).psi0 ≤ 0.0069 := by
    rw [hψ', div_le_iff₀ hden0]; nlinarith
  have hψpos : 0 < (T.pl.P 1).psi0 := lt_of_lt_of_le (by norm_num) hψlo
  refine ⟨hnorm, hψpos, hψlo, hψhi, ?_, ?_⟩
  · unfold LayerParams.gammaStar; rw [le_div_iff₀ hψpos]; nlinarith
  · unfold LayerParams.gammaStar; rw [div_le_iff₀ hψpos]; nlinarith

/-- The schedule condition `Abs10Sched` at stage 2 for the landed base run, from
`ψ₀ |ξ₁(t₁)| ∈ [3.2, 5.7]`. -/
private theorem base_built_ring_aux_abs10 {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (hκ' : b.kapC ≤ 1e5)
    (T : TowerData g b.kapC Pr) (hB : T.BaseOKRing Cg b)
    (hLf : 2 ≤ T.pl.base.firstFreeLength) (Cε : ℝ → ℝ)
    (hCε : 0 ≤ Cε (1 / 80))
    (hNabs : Tower.NthrAbs (1 / 80) (Cε (1 / 80)) ≤ T.pl.N 1) (hms : T.pl.manStart 1 ≤ T.pl.t 1)
    (hlam : Real.exp (T.pl.P 1).Λ ≤ T.pl.growth 1 (T.pl.t 1) ∧
      T.pl.growth 1 (T.pl.t 1) * (T.pl.P 1).thetaSeed ≤ 32 * (T.pl.P 1).thetaPark)
      (hgrowth : 0 < T.pl.growth 1 (T.pl.t 1))
    (hW3 : T.pl.psi0 1 * ‖T.pl.xiN 1 (T.pl.t 1)‖ ∈ Icc (3.2 : ℝ) 5.7) :
    T.pl.Abs10Sched Cε 2 := by
  obtain ⟨hnorm, hψpos, hψlo, hψhi, -, -⟩ := base_built_ring_aux_numbers Cg b T hB
  have hκ : 0 < b.kapC := by
    unfold RingBaseParams.kapC kappa0; have := b.Gbar0_pos; have := g.r₀_pos; positivity
  have hβ : (T.pl.P 1).β = 1 / 80 := hB.beta1
  set p : LayerParams := T.pl.P 1 with hp
  set N : ℝ := p.N with hNdef
  clear_value p N
  have hNk : T.pl.N 1 = N := by rw [hNdef, hp]; simp [Tower.TowerData.N]
  rw [hNk] at hNabs
  obtain ⟨hNe, -, hthr⟩ := Tower.nthrAbs_spec (1 / 80) (Cε (1 / 80)) N hNabs
      (by norm_num) (by norm_num)
  have hNpos : 0 < N := (Real.exp_pos 1).trans_le hNe
  set L : ℝ := Real.log N with hLdef
  clear_value L
  have hL1 : 1 ≤ L := by rw [hLdef, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hL0 : 0 < L := by linarith
  set Q : ℝ := N ^ (-((1 / 80 : ℝ) / 2)) * L ^ (Cε (1 / 80)) * (L / (1 / 80)) ^ 2 with hQ
  clear_value Q
  have hQ1 : Q ≤ 1e-6 := hthr
  have hLC : 1 ≤ L ^ (Cε (1 / 80)) := Real.one_le_rpow hL1 hCε
  have hNβ2 : 0 < N ^ (-((1 / 80 : ℝ) / 2)) := Real.rpow_pos_of_pos hNpos _
  have hsmall : N ^ (-((1 / 80 : ℝ) / 2)) ≤ 1e-6 := by
    have h1 : N ^ (-((1 / 80 : ℝ) / 2)) * 1 * 1 ≤ Q := by
      rw [hQ]
      refine mul_le_mul (mul_le_mul_of_nonneg_left hLC hNβ2.le) ?_ zero_le_one (by positivity)
      have : (80 : ℝ) ≤ L / (1 / 80) := by rw [le_div_iff₀ (by norm_num)]; linarith
      exact one_le_pow₀ (by linarith)
    linarith
  have hL2 : 2 ≤ L := by
    by_contra hlt
    push Not at hlt
    have hexp : N ^ (-((1 / 80 : ℝ) / 2)) = Real.exp (-(L / 160)) := by
      rw [Real.rpow_def_of_pos hNpos, hLdef]; congr 1; ring
    have h1 : Real.exp (-(1 / 80 : ℝ)) ≤ Real.exp (-(L / 160)) := Real.exp_le_exp.2 (by linarith)
    have h2 : -(1 / 80 : ℝ) + 1 ≤ Real.exp (-(1 / 80 : ℝ)) := Real.add_one_le_exp _
    linarith [hexp ▸ hsmall]
  have hε : T.pl.epsJ Cε 1 = N ^ (-(3 * (1 / 80 : ℝ) / 2)) * L ^ (Cε (1 / 80)) := by
    unfold Tower.TowerData.epsJ Tower.TowerData.gaugeJ; rw [ite_eq_right one_ne_zero,
        hNk, ← hp, hβ, ← hLdef]
  have hε0 : 0 ≤ T.pl.epsJ Cε 1 := by rw [hε]; positivity
  have hNβ : 0 < N ^ (-(1 / 80 : ℝ)) := Real.rpow_pos_of_pos hNpos _
  have hεenv : T.pl.epsJ Cε 1 ≤ N ^ (-(1 / 80 : ℝ)) * (1e-6 / (6400 * L ^ 2)) := by
    have hsplit : N ^ (-(3 * (1 / 80 : ℝ) / 2)) =
        N ^ (-(1 / 80 : ℝ)) * N ^ (-((1 / 80 : ℝ) / 2)) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hkey : N ^ (-((1 / 80 : ℝ) / 2)) * L ^ (Cε (1 / 80)) = Q / (6400 * L ^ 2) := by
      rw [hQ]; field_simp; ring
    rw [hε, hsplit, mul_assoc, hkey]
    refine mul_le_mul_of_nonneg_left ?_ hNβ.le
    exact div_le_div_of_nonneg_right hQ1 (by positivity)
  have hNβle : N ^ (-(1 / 80 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [Real.add_one_le_exp (1 : ℝ), hNe]) (by norm_num)
  have hm0 : p.m0 = 0 := by
    unfold LayerParams.m0; rw [hβ]; norm_num
  have hexpΛ : p.thetaSeed * Real.exp p.Λ = N ^ ((1 / 80 : ℝ) - 1) := by
    have hN' : N = Real.exp (p.Λ / ((p.m0 : ℝ) + p.β)) := by rw [hNdef]; rfl
    rw [hm0, hβ, Nat.cast_zero, zero_add] at hN'
    have heΛ : Real.exp p.Λ = N ^ (1 / 80 : ℝ) := by
      rw [hN', ← Real.exp_mul]; congr 1; field_simp
    unfold LayerParams.thetaSeed
    rw [← hNdef, hm0, Nat.cast_zero, sub_zero, heΛ, ← Real.rpow_add hNpos]
    congr 1; ring
  have htIn : T.pl.tIn 1 = 0 := by
    unfold Tower.TowerData.tIn; rw [show 1 - 1 = 0 from rfl]; exact hB.t_zero
  have hsq : 0 < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
  have hms1 : T.pl.manStart 1 = T.pl.base.firstFreeLength / Real.sqrt 1e5 := by
    rw [hB.manStart1, hnorm]
  have hN0ge : Real.sqrt 1e5 / 2 ≤ T.pl.base.N0 := by rw [← hnorm]; exact hB.N0_ge
  have hramp : T.pl.ramp 1 (T.pl.t 1) = 1 := by
    unfold Tower.TowerData.ramp
    apply Pr.hw.one
    rw [show 1 - 1 = 0 from rfl, htIn, sub_zero]
    have hN0' : T.pl.N 0 = T.pl.base.N0 := by simp [Tower.TowerData.N]
    rw [hN0']
    have ht1 : T.pl.base.firstFreeLength / Real.sqrt 1e5 ≤ T.pl.t 1 := hms1 ▸ hms
    have h2 : Real.sqrt 1e5 * (T.pl.base.firstFreeLength / Real.sqrt 1e5) =
        T.pl.base.firstFreeLength := by field_simp
    have ht1nn : 0 ≤ T.pl.t 1 := le_trans (by positivity) ht1
    nlinarith [mul_le_mul_of_nonneg_left ht1 hsq.le, mul_le_mul_of_nonneg_right hN0ge ht1nn]
  have hseedpos : 0 < p.thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos (by rw [← hNdef]; exact hNpos) _
  have hThetaEq : |T.pl.Theta 1 (T.pl.t 1)| = p.thetaSeed * T.pl.growth 1 (T.pl.t 1) := by
    unfold Tower.TowerData.Theta
    rw [ite_eq_right one_ne_zero, hramp, one_mul, Tower.TowerData.sgnAmp, abs_mul, abs_neg, abs_one,
        one_mul, abs_mul, ← hp,
      abs_of_pos hseedpos, abs_of_pos hgrowth]
  have hpark : p.thetaPark = N ^ ((1 / 80 : ℝ) - 1) := by
    unfold LayerParams.thetaPark; rw [← hNdef, hβ]; congr 1; ring
  have hThetaLe : |T.pl.Theta 1 (T.pl.t 1)| ≤ 32 * N ^ ((1 / 80 : ℝ) - 1) := by linarith
  have hThetaGe : N ^ ((1 / 80 : ℝ) - 1) ≤ |T.pl.Theta 1 (T.pl.t 1)| := by
    rw [hThetaEq, ← hexpΛ]; exact mul_le_mul_of_nonneg_left hlam.1 hseedpos.le
  have hψeq : T.pl.psi0 1 = p.psi0 := by unfold Tower.TowerData.psi0; rw [hp]
  rw [hψeq] at hW3
  have hxiN : ‖T.pl.xiN 1 (T.pl.t 1)‖ ≤ 5.7 / p.psi0 := by rw [le_div_iff₀ hψpos]; linarith [hW3.2]
  have hxiNpos : 0 < ‖T.pl.xiN 1 (T.pl.t 1)‖ := by
    by_contra h; push Not at h
    have : p.psi0 * ‖T.pl.xiN 1 (T.pl.t 1)‖ ≤ 0 := mul_nonpos_iff.2 (Or.inl ⟨hψpos.le, h⟩)
    linarith [hW3.1]
  have hNβ' : 0 < N ^ (1 / 80 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hNN : N ^ ((1 / 80 : ℝ) - 1) * N = N ^ (1 / 80 : ℝ) := by
    nth_rw 2 [← Real.rpow_one N]; rw [← Real.rpow_add hNpos]; norm_num
  have hAflatEq : T.pl.Aflat 1 = |T.pl.Theta 1 (T.pl.t 1)| * N * ‖T.pl.xiN 1 (T.pl.t 1)‖ := by
    unfold Tower.TowerData.Aflat TowerData.Agrad TowerData.xi
    rw [norm_smul, hNk, Real.norm_eq_abs, abs_of_pos hNpos]; ring
  have hAflat : T.pl.Aflat 1 ≤ 32 * (N ^ (1 / 80 : ℝ) * ‖T.pl.xiN 1 (T.pl.t 1)‖) := by
    rw [hAflatEq]
    calc |T.pl.Theta 1 (T.pl.t 1)| * N * ‖T.pl.xiN 1 (T.pl.t 1)‖
        ≤ (32 * N ^ ((1 / 80 : ℝ) - 1)) * N * ‖T.pl.xiN 1 (T.pl.t 1)‖ := by gcongr
      _ = 32 * (N ^ (1 / 80 : ℝ) * ‖T.pl.xiN 1 (T.pl.t 1)‖) := by rw [← hNN]; ring
  have hAflatGe : N ^ (1 / 80 : ℝ) * ‖T.pl.xiN 1 (T.pl.t 1)‖ ≤ T.pl.Aflat 1 := by
    rw [hAflatEq, ← hNN]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hThetaGe hNpos.le) (norm_nonneg _)
  have hF : T.pl.frakA 1 ≤ 32 * 8.4e7 * N ^ (1 / 80 : ℝ) := by
    unfold Tower.TowerData.frakA
    have h1 : ‖T.pl.xiN 1 (T.pl.t 1)‖ ≤ 5.7 / 0.0068 :=
      hxiN.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hψlo)
    have h3 : b.kapC * ‖T.pl.xiN 1 (T.pl.t 1)‖ ≤ 8.4e7 :=
      calc b.kapC * ‖T.pl.xiN 1 (T.pl.t 1)‖ ≤
            1e5 * (5.7 / 0.0068) := mul_le_mul hκ' h1 (norm_nonneg _) (by norm_num)
        _ ≤ 8.4e7 := by norm_num
    calc b.kapC * T.pl.Aflat 1 ≤ b.kapC * (32 * (N ^ (1 / 80 : ℝ) * ‖T.pl.xiN 1 (T.pl.t 1)‖)) :=
          mul_le_mul_of_nonneg_left hAflat hκ.le
      _ = 32 * (b.kapC * ‖T.pl.xiN 1 (T.pl.t 1)‖) * N ^ (1 / 80 : ℝ) := by ring
      _ ≤ 32 * 8.4e7 * N ^ (1 / 80 : ℝ) := by gcongr
  have hFpos : 0 < T.pl.frakA 1 := by
    unfold Tower.TowerData.frakA; exact mul_pos hκ (lt_of_lt_of_le (mul_pos hNβ' hxiNpos) hAflatGe)
  set M3 : ℝ := 1391 * N ^ ((1 / 80 : ℝ) / 3) with hM3
  have hM3pos : 0 < M3 := by rw [hM3]; positivity
  have hFcube : T.pl.frakA 1 ≤ M3 ^ 3 := by
    have h3 : (N ^ ((1 / 80 : ℝ) / 3)) ^ 3 = N ^ (1 / 80 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    calc T.pl.frakA 1 ≤ 32 * 8.4e7 * N ^ (1 / 80 : ℝ) := hF
      _ ≤ 1391 ^ 3 * N ^ (1 / 80 : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) hNβ'.le
      _ = M3 ^ 3 := by rw [hM3, mul_pow, h3]
  have hF13 : T.pl.frakA 1 ^ (1 / 3 : ℝ) ≤ M3 := by
    calc T.pl.frakA 1 ^ (1 / 3 : ℝ) ≤
          (M3 ^ 3) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hFpos.le hFcube (by norm_num)
      _ = M3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hM3pos.le]; norm_num
  have hψS : T.pl.psi0Sched 2 = 0.45 / Real.sqrt 2 * (T.pl.frakA 1) ^ (-(1 / 3 : ℝ)) := by rfl
  have ha : (0.318 : ℝ) ≤ 0.45 / Real.sqrt 2 := by cega
  have hψSlow : 0.318 / M3 ≤ T.pl.psi0Sched 2 := by
    rw [hψS, Real.rpow_neg hFpos.le, ← div_eq_mul_inv]
    have hF13pos : 0 < T.pl.frakA 1 ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hFpos _
    calc 0.318 / M3 ≤ 0.318 / T.pl.frakA 1 ^ (1 / 3 : ℝ) := div_le_div_of_nonneg_left
          (by norm_num) hF13pos hF13
      _ ≤ (0.45 / Real.sqrt 2) / T.pl.frakA 1 ^ (1 / 3 : ℝ) :=
        div_le_div_of_nonneg_right ha hF13pos.le
  have hNcmp : M3 ^ 2 * N ^ (-(1 / 80 : ℝ)) ≤ 1391 ^ 2 := by
    have h1 : M3 ^ 2 * N ^ (-(1 / 80 : ℝ)) = 1391 ^ 2 * N ^ (-(1 / 80 : ℝ) / 3) := by
      rw [hM3, mul_pow, ← Real.rpow_natCast (N ^ ((1/80 : ℝ)/3)) 2, ← Real.rpow_mul hNpos.le,
          mul_assoc, ← Real.rpow_add hNpos]
      norm_num
    rw [h1]
    have h2 : N ^ (-(1 / 80 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [Real.add_one_le_exp (1 : ℝ), hNe]) (by norm_num)
    calc (1391 : ℝ) ^ 2 * N ^ (-(1 / 80 : ℝ) / 3) ≤
          1391 ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 1391 ^ 2 := mul_one _
  have hclauseA : T.pl.epsJ Cε 1 ≤ 2.7e-4 * (Real.exp (-0.05) * T.pl.psi0Sched 2) ^ 2 := by
    have hexp : (0.95 : ℝ) ≤ Real.exp (-0.05) := by
      have := Real.add_one_le_exp (-0.05 : ℝ); linarith only [this]
    have hL2000 : 2000 ≤ L := by
      have hexp' : N ^ (-((1 / 80 : ℝ) / 2)) = Real.exp (-(L / 160)) := by
        rw [Real.rpow_def_of_pos hNpos, hLdef]; congr 1; ring
      have h0 : Real.exp (-(L / 160)) ≤ 1e-6 := by rw [← hexp']; exact hsmall
      by_contra hlt
      push Not at hlt
      have h1 : Real.exp (-(12.5 : ℝ)) < Real.exp (-(L / 160)) := Real.exp_lt_exp.2 (by linarith)
      have h2 : (1e-6 : ℝ) < Real.exp (-(12.5 : ℝ)) := by cega
      linarith
    have hL4 : 4e6 ≤ L ^ 2 := by
      calc (4e6 : ℝ) = 2000 * 2000 := by norm_num
        _ ≤ L * L := mul_le_mul hL2000 hL2000 (by norm_num) (by linarith)
        _ = L ^ 2 := (sq L).symm
    have h1 : T.pl.epsJ Cε 1 ≤ N ^ (-(1 / 80 : ℝ)) * 3.91e-17 := by
      refine hεenv.trans (mul_le_mul_of_nonneg_left ?_ hNβ.le)
      rw [div_le_iff₀ (by positivity)]; linarith only [hL4]
    have h2 : 2.7e-4 * (0.95 * (0.318 / M3)) ^ 2 ≤
        2.7e-4 * (Real.exp (-0.05) * T.pl.psi0Sched 2) ^ 2 := by
      have : 0.95 * (0.318 / M3) ≤ Real.exp (-0.05) * T.pl.psi0Sched 2 :=
        mul_le_mul hexp hψSlow (by positivity) (Real.exp_pos _).le
      have h0 : 0 ≤ 0.95 * (0.318 / M3) := by positivity
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 this 2) (by norm_num)
    refine le_trans h1 (le_trans ?_ h2)
    rw [show 2.7e-4 * (0.95 * (0.318 / M3)) ^ 2 =
        (2.7e-4 * 0.95 ^ 2 * 0.318 ^ 2) / M3 ^ 2 by field_simp,
      le_div_iff₀ (by positivity)]
    calc N ^ (-(1 / 80 : ℝ)) * 3.91e-17 * M3 ^ 2 =
          3.91e-17 * (M3 ^ 2 * N ^ (-(1 / 80 : ℝ))) := by ring
      _ ≤ 3.91e-17 * 1391 ^ 2 := mul_le_mul_of_nonneg_left hNcmp (by norm_num)
      _ ≤ 2.7e-4 * 0.95 ^ 2 * 0.318 ^ 2 := by norm_num
  have hclauseB : T.pl.epsJ Cε 1 ≤ 1e-8 * (2 : ℝ) ^ (-(((1 : ℕ) : ℝ) + 1)) := by
    rw [show (-(((1 : ℕ) : ℝ) + 1)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have h1 : T.pl.epsJ Cε 1 ≤ 1 * (1e-6 / (6400 * L ^ 2)) :=
      hεenv.trans (mul_le_mul_of_nonneg_right hNβle (by positivity))
    have hL4 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    have h2 : 1e-6 / (6400 * L ^ 2) ≤ 1e-6 / 6400 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hL4])
    rw [one_mul] at h1
    exact h1.trans (h2.trans (by norm_num))
  have hε00 : T.pl.epsJ Cε 0 = 0 := by simp [Tower.TowerData.epsJ]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rcases Nat.lt_or_ge j 1 with h | h
    · have hj0 : j = 0 := by omega
      subst hj0; rw [hε00]; exact ⟨le_rfl, by positivity⟩
    · have hj1 : j = 1 := by omega
      subst hj1; exact ⟨hε0, hclauseA⟩
  · rcases Nat.lt_or_ge j 1 with h | h
    · have hj0 : j = 0 := by omega
      subst hj0; rw [hε00]; positivity
    · have hj1 : j = 1 := by omega
      subst hj1; exact hclauseB

/-- The PDE state at stage one for the landed base run, from its stage PDE facts, sizes, carried
rows, growth monotonicity after `tv` and the abandonment of the base layer. -/
private theorem base_built_ring_aux_statePDE {g : RingGeom} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g) (Cg : ℝ → ℝ)
    (T : TowerData g b.kapC Pr) (hβ : (T.pl.P 1).β = 1 / 80) (htIn : T.pl.tIn 1 = 0)
    (hN0eq : T.pl.N (1 - 1) = T.pl.base.N0)
    (hIF1g : T.StagePDEAtRing Cg 1 (T.pl.t 1))
    (hsizesCg : (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b).sizes T Cg 1 (T.pl.t 1))
    (hforce : T.ForceOKAtRing K 1 (T.pl.t 1)) (hIL : T.pl.IntervalL 1 0 (T.pl.t 1))
    (hLnode : T.Lnode Cg 1 0 (T.pl.t 1)) (hLjets : T.Ljets Cg 1 0 (T.pl.t 1))
    (hLnode0 : T.Lnode0 Cg 0 (T.pl.t 1))
    (CR' : ℝ) (hCR' : 0 < CR') (hCR'le : 2 * CR' ≤ (T.pl.P 1).gauge (Cg (1 / 80)))
    (hH1 : T.pl.H1m 1 CR' (T.pl.t 1))
    (hamp : ∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1), 0 ≤ T.pl.growth 1 u ∧
      T.pl.growth 1 u * (T.pl.P 1).thetaSeed ≤ 32 * (T.pl.P 1).thetaPark)
    (tv : ℝ) (htv : T.pl.tIn 1 < tv ∧ tv < T.pl.t 1)
    (hburn : ∀ t' ∈ Icc (T.pl.tIn 1) (T.pl.tIn 1 + (T.pl.base.N0)⁻¹),
      ‖T.pl.Rhat 1 t' (T.pl.tIn 1)‖ ≤ Real.exp 3)
    (hmono : MonotoneOn (T.pl.growth 1) (Icc tv (T.pl.t 1)) ∧
      (∀ t' ∈ Ico tv (T.pl.t 1), 0 < T.pl.whatD 1 t') ∧
      T.pl.whatD 1 (T.pl.t 1) = 0)
    (hlam : Real.exp (T.pl.P 1).Λ ≤ T.pl.growth 1 (T.pl.t 1) ∧
      T.pl.growth 1 (T.pl.t 1) * (T.pl.P 1).thetaSeed ≤ 31 * (T.pl.P 1).thetaPark)
    (habd : T.pl.Abandoned 0 (T.pl.t 1) (T.pl.t 1)) :
    T.StatePDE (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) Cg 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, hLnode0, ?_, ?_, ?_⟩
  · intro m hm hm1
    obtain rfl : m = 1 := le_antisymm hm1 hm
    exact ⟨hIF1g, hsizesCg, hforce⟩
  · intro m hm hm1 r _
    obtain rfl : m = 1 := le_antisymm hm1 hm
    exact hsizesCg
  · intro m hm hm1
    obtain rfl : m = 1 := le_antisymm hm1 hm
    rw [htIn]; exact hIL
  · intro m hm hm1
    obtain rfl : m = 1 := le_antisymm hm1 hm
    rw [htIn]; exact hLnode
  · intro m hm hm1
    obtain rfl : m = 1 := le_antisymm hm1 hm
    rw [htIn]; exact hLjets
  · intro m hm hm1
    obtain rfl : m = 1 := le_antisymm hm1 hm
    refine ⟨CR', hCR', by rw [hβ]; exact hCR'le, hH1, ?_⟩
    intro s hs u hu
    have h := hH1 s hs u hu
    have hg : 0 ≤ CR' * T.pl.growth 1 u := mul_nonneg hCR'.le (hamp u ⟨hs.1.trans hu.1, hu.2⟩).1
    calc ‖T.pl.Rhat 1 u s‖ * T.pl.growth 1 s ≤ CR' * T.pl.growth 1 u := h
      _ ≤ 1.05 * CR' * T.pl.growth 1 u := by linarith only [hg]
  · intro m hm hm1
    obtain rfl : m = 1 := le_antisymm hm1 hm
    refine ⟨tv, htv.1, htv.2, ?_, hmono.1, hmono.2.1, hmono.2.2, hlam.1, hlam.2⟩
    rw [hN0eq]; exact hburn
  · intro m hm
    obtain rfl : m = 0 := by omega
    exact habd

/-- Ring site jet bounds of layer 1 at its landing, from the growth conditions and the base sizes
below `log N₁`. -/
private theorem base_built_ring_aux_jets1 (g : RingGeom) (Pr : Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g)
    (Cr Cg Cε : ℝ → ℝ)
    (hC1 : 2 ≤ Cr (1 / 80)) (hCrg : ∀ β : ℝ, Cr β ≤ Cg β) (Nrow NStar thr4 : ℝ → ℝ) (Kc : ThrConsts)
    (hrows : (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b).rows Cr Cε Nrow NStar)
    (p : Tower.BaseParams)
    (T₀ T : TowerData g b.kapC Pr) (c : ControlMember flatScheme)
    (hrun : T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev)
    (hB : T.BaseOKRing Cg b) (hbase' : T.pl.base = p) (hreg : T.RunRegular 0 (T.pl.t 1))
    (hβ : (T.pl.P 1).β = 1 / 80)
    (ht₀0 : T₀.pl.t 0 = 0) (hL2 : 2 ≤ T.pl.base.firstFreeLength)
    (hland : T.pl.whatD 1 (T.pl.t 1) = 0) (hgrowth : 0 < T.pl.growth 1 (T.pl.t 1))
    (hW3 : T.pl.psi0 1 * ‖T.pl.xiN 1 (T.pl.t 1)‖ ∈ Icc (3.2 : ℝ) 5.7)
    (hlam : Real.exp (T.pl.P 1).Λ ≤ T.pl.growth 1 (T.pl.t 1) ∧
      T.pl.growth 1 (T.pl.t 1) * (T.pl.P 1).thetaSeed ≤ 32 * (T.pl.P 1).thetaPark)
    (tv : ℝ) (hhab : ∀ R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 (T.pl.t 1)),
      T.IsKinOnRing 1 (T.pl.t 1) R →
      Layer.HabRing R (T.pl.psi0 1) ((1e4 / T.pl.psi0 1) ^ 2) tv (T.pl.t 1) (T.pl.t 1) ∧
      Layer.HabSelDip R tv (T.pl.t 1) 0)
    (hIF1 : T.StagePDEAtRing Cr 1 (T.pl.t 1))
    (hsizesCr : (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b).sizes T Cr 1 (T.pl.t 1))
    (hLnode : T.Lnode Cg 1 0 (T.pl.t 1))
    (hNstar : NStarRing thr4 Cg Kc (1 / 80) ≤ T.pl.N 1) (hNrow : Nrow (1 / 80) ≤ T.pl.N 1)
    (hNexp80 : Real.exp 80 ≤ T.pl.N 1)
    (hNA : (T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) +
      b.Gbar0 + g.r₀ + g.r₀⁻¹) ^ 2 ≤ Real.log (T.pl.N 1)) :
    SiteJetBoundsRing T (T.epsJRing Cε) 1 (T.pl.t 1) := by
  have ht0 : T.pl.t 0 = 0 := hB.t_zero
  have htIn : T.pl.tIn 1 = 0 := by change T.pl.t 0 = 0; exact ht0
  have hms : 0 < T.pl.manStart 1 ∧ T.pl.manStart 1 < T.pl.t 1 := by
    have h := hrun.tD_gt; rw [ht₀0] at h; exact h
  have ht1 : 0 < T.pl.t 1 := hms.1.trans hms.2
  have hκA : b.kapC * T.pl.base.A0 = 1e5 := hB.normalisation
  have hκpos : 0 < b.kapC := by
    unfold RingBaseParams.kapC kappa0; have := b.Gbar0_pos; have := g.r₀_pos; positivity
  have hσ : Real.sqrt (b.kapC * T.pl.base.A0) = Real.sqrt 1e5 := by rw [hκA]
  have hσpos : 0 < Real.sqrt (1e5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hN1 : T.pl.N 1 = (T.pl.P 1).N := by unfold Tower.TowerData.N; rw [ite_eq_right one_ne_zero]
  have hN0eq : T.pl.N (1 - 1) = T.pl.base.N0 := by unfold Tower.TowerData.N; rw [ite_eq_left rfl]
  have hN0pos : 0 < T.pl.base.N0 := T.pl.base.N0_pos
  have hA0pos : 0 < T.pl.base.A0 := lt_of_lt_of_le one_pos T.pl.base.A0_ge
  have hNe : Real.exp 1 ≤ T.pl.N 1 := le_trans (Real.exp_le_exp.2 (by norm_num)) hNexp80
  have hN1pos : 0 < T.pl.N 1 := (Real.exp_pos _).trans_le hNe
  have hlog1 : 1 ≤ Real.log (T.pl.N 1) := by rw [Real.le_log_iff_exp_le hN1pos]; exact hNe
  have ht1mem : T.pl.t 1 ∈ Icc (T.pl.tIn 1) (T.pl.t 1) := ⟨by rw [htIn]; exact ht1.le, le_rfl⟩
  obtain ⟨R, hKR, hamp1, Kc', hRH, hglob, ε, hε, hdress⟩ := hIF1
  obtain ⟨-, habsC⟩ := nstarRing_spec thr4 Cg Kc (1 / 80) (T.pl.N 1) (by norm_num) (by norm_num)
    (by linarith only [hC1, hCrg (1 / 80)]) hNstar
  have hgP : Tower.gaugeP (Cg (1 / 80)) (T.pl.N 1) = T.gaugeL Cg 1 := by
    unfold Tower.gaugeP TowerData.gaugeL LayerParams.gauge; rw [hβ, hN1]
  have hdrift := habsC.abs5R_drift.1
  rw [hgP] at hdrift
  have hβL : T.betaL 1 = 1 / 80 := hβ
  have hgaugeN : T.gaugeL Cg 1 ≤ T.pl.N 1 ^ ((T.pl.P 1).β / 4) := by
    rw [hβ]
    have hpos : 0 < T.pl.N 1 ^ (-2 + 2 * (1 / 80 : ℝ)) := Real.rpow_pos_of_pos hN1pos _
    have e1 : T.pl.N 1 ^ (-2 + 9 * (1 / 80 : ℝ) / 4) =
        T.pl.N 1 ^ (-2 + 2 * (1 / 80 : ℝ)) * T.pl.N 1 ^ ((1 / 80 : ℝ) / 4) := by
      rw [← Real.rpow_add hN1pos]; norm_num
    rw [e1] at hdrift
    exact le_of_mul_le_mul_left hdrift hpos
  obtain ⟨R₀, hKR₀, hθ₀, hω₀, hu₀, -, _, -⟩ := hrun.kin_realised 1 le_rfl le_rfl
  have hcong := layerR_congr_of_isKinOnRing K T 1 (T.pl.t 1) (T.pl.N (1 - 1)) χ₀ R₀ R hKR₀ hKR
  have hcoreF : ∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1),
      HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u) := by
    intro u hu
    rw [htIn] at hu
    have hxc := hreg.siteOK u hu
    rw [hB.GamBar_eq]
    have hηd : ∀ s : ℝ, s ≤ g.R₀ / 2 → HasDerivAt b.η 0 s := by
      intro s hs
      have hdiff : DifferentiableAt ℝ b.η s :=
        (b.η_smooth.differentiable (by simp)).differentiableAt
      have hw : HasDerivWithinAt b.η 0 (Iic s) s := by
        have hc : HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) 0 (Iic s) s :=
          hasDerivWithinAt_const s (Iic s) 1
        exact hc.congr (fun y hy ↦ b.η_one y (le_trans hy hs)) (b.η_one s hs)
      have := hdiff.hasDerivAt
      have huniq : derivWithin b.η (Iic s) s = deriv b.η s :=
        hdiff.derivWithin (uniqueDiffWithinAt_Iic s)
      rw [← hw.derivWithin (uniqueDiffWithinAt_Iic s), huniq]
      exact hdiff.hasDerivAt
    rcases eq_or_ne (T.xc u) 0 with h0 | h0
    · rw [h0]
      have hev : (fun x : R2 ↦ b.GamBar x) =ᶠ[𝓝 (0 : R2)] fun _ ↦ b.Gbar0 := by
        refine Filter.eventuallyEq_of_mem
            (Metric.ball_mem_nhds 0 (by linarith [g.R₀_pos] : (0 : ℝ) < g.R₀ / 2)) ?_
        intro x hx
        rw [Metric.mem_ball, dist_zero_right] at hx
        change b.Gbar0 * b.η ‖x‖ = b.Gbar0
        rw [b.η_one _ hx.le, mul_one]
      exact (hasFDerivAt_const b.Gbar0 (0 : R2)).congr_of_eventuallyEq hev
    · have hn : HasFDerivAt (fun x : R2 ↦ ‖x‖) (fderiv ℝ (fun x : R2 ↦ ‖x‖) (T.xc u)) (T.xc u) :=
        ((contDiffAt_norm (n := 1) ℝ h0).differentiableAt one_ne_zero).hasFDerivAt
      have hcomp := ((hηd ‖T.xc u‖ hxc).comp_hasFDerivAt (T.xc u) hn).const_mul b.Gbar0
      simp only [zero_smul, smul_zero] at hcomp
      exact hcomp
  have hnd : T.node 1 (T.pl.tIn 1) = T.xc (T.pl.tIn 1) :=
    hrun.nodeKin.insert 1 le_rfl le_rfl (by rw [htIn]; exact ht1.le)
  have hrel : ‖T.nodeRel 1 (T.pl.t 1)‖ ≤ T.pl.N 1 ^ (-2 + 9 / 4 * (T.pl.P 1).β) := by
    have h := hLnode.dist (T.pl.t 1) ⟨ht1.le, le_rfl⟩
    rw [hβL] at h; rw [hβ]
    refine h.trans ?_
    have : T.pl.N 1 ^ (-2 + 9 / 4 * (1 / 80 : ℝ)) = T.pl.N 1 ^ (-2 + 9 * (1 / 80 : ℝ) / 4) := by
      norm_num
    rw [this]; exact hdrift
  obtain ⟨hab1, -⟩ := hhab R hKR
  have hμc : ContinuousOn (T.nbg 1 (T.pl.t 1)).mu (Icc (T.pl.tIn 1) (T.pl.t 1)) := hab1.mu_cont
  have hrad : ∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1), 0 < g.rad (T.node 1 u) := by
    intro u hu
    have h := hreg.nodesOK 1 le_rfl u hu
    have h1 : |(T.node 1 u) 1| ≤ ‖T.node 1 u‖ := by
      have := PiLp.norm_apply_le (T.node 1 u) 1; rwa [Real.norm_eq_abs] at this
    change 0 < g.r₀ + (T.node 1 u) 1
    have := g.R₀_le; have := g.r₀_pos
    linarith [(abs_le.1 (h1.trans h)).1]
  have hnodeD : ∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1),
      HasDerivWithinAt (T.node 1) (T.Vlt 1 u (T.nodeRel 1 u)) (Icc (T.pl.tIn 1) (T.pl.t 1)) u :=
        fun u hu ↦
    hrun.nodeKin.nodes 1 le_rfl u hu (by rw [htIn] at hu; exact hu.1)
  have hvcont : ContinuousOn (fun u ↦ T.Vlt 1 u (T.nodeRel 1 u)) (Icc (T.pl.tIn 1) (T.pl.t 1)) :=
    hrun.nodeKin.nodes_cont 1 le_rfl
  obtain ⟨-, himu⟩ := Evolution.run_solvesStagePre_aux_imu T 1 (T.pl.t 1) hnodeD hvcont
      hrad (by rw [htIn])
  have hconj : Real.exp ((T.nbg 1 (T.pl.t 1)).imu (T.pl.t 1)) = T.conjFactor 1 (T.pl.t 1) := by
    have htIn1 : T.pl.tIn 1 < T.pl.t 1 := by rw [htIn]; exact ht1
    have hF : ContinuousWithinAt (fun t ↦ Real.exp ((T.nbg 1 (T.pl.t 1)).imu t))
        (Ioo (T.pl.tIn 1) (T.pl.t 1)) (T.pl.t 1) := by
      have hprim : ContinuousOn (T.nbg 1 (T.pl.t 1)).imu (Icc (T.pl.tIn 1) (T.pl.t 1)) := by
        have hfun : (T.nbg 1 (T.pl.t 1)).imu = fun t ↦ ∫ s in (T.pl.tIn 1)..t,
            (T.nbg 1 (T.pl.t 1)).mu s := rfl
        rw [hfun]
        have hint : IntegrableOn (T.nbg 1 (T.pl.t 1)).mu (uIcc (T.pl.tIn 1) (T.pl.t 1)) volume := by
          rw [uIcc_of_le htIn1.le]; exact hμc.integrableOn_Icc
        have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
        rwa [uIcc_of_le htIn1.le] at h
      exact ((Real.continuous_exp.continuousAt).comp_continuousWithinAt
          (hprim _ ⟨htIn1.le, le_rfl⟩)).mono Ioo_subset_Icc_self
    have hG : ContinuousWithinAt (fun t ↦ T.conjFactor 1 t) (Ioo (T.pl.tIn 1) (T.pl.t 1))
        (T.pl.t 1) := by
      have hnc : ContinuousOn (T.node 1) (Icc (T.pl.tIn 1) (T.pl.t 1)) :=
        (hreg.nodes 1 le_rfl).continuousOn
      have hr : ContinuousOn (fun t ↦ g.rad (T.node 1 t)) (Icc (T.pl.tIn 1) (T.pl.t 1)) := by
        change ContinuousOn (fun t ↦ g.r₀ + (T.node 1 t) 1) _
        exact continuousOn_const.add
            (((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous).comp_continuousOn hnc)
      exact ((hr _ ⟨htIn1.le, le_rfl⟩).div_const _).mono Ioo_subset_Icc_self
    have : (𝓝[Ioo (T.pl.tIn 1) (T.pl.t 1)] (T.pl.t 1)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo htIn1.ne]; exact ⟨htIn1.le, le_rfl⟩)
    refine tendsto_nhds_unique (hF.tendsto.congr' ?_) hG.tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (himu t ht).1
  have hnode1 : T.node 1 0 = 0 := by rw [← htIn, hnd, htIn, hB.xc_zero]
  have hAflat : (T.nbg 1 (T.pl.t 1)).Aflat = T.pl.base.A0 :=
    base_reduced_ring_s_lit3_4_aux_habAflat Cg b p T hB hbase' hnode1 _ ht1.le htIn
  have hBσ : (T.nbg 1 (T.pl.t 1)).sigma b.kapC = Real.sqrt (b.kapC * T.pl.base.A0) := by
    unfold Layer.Background.sigma; rw [hAflat]
  have hΩ1 : T.pl.Omega 1 (T.pl.t 1) = 0 := by
    unfold Tower.TowerData.Omega; rw [ite_eq_right one_ne_zero, hland]; simp
  have hm0 : (T.pl.P 1).m0 = 0 := by unfold LayerParams.m0; rw [hβ]; norm_num
  have heN : Real.exp (T.pl.P 1).Λ = T.pl.N 1 ^ (1 / 80 : ℝ) := by
    rw [hN1]; unfold LayerParams.N
    rw [hm0, hβ, Nat.cast_zero, zero_add, ← Real.exp_mul]; congr 1; field_simp
  have hGlo : T.pl.N 1 ^ (1 / 80 : ℝ) ≤ T.pl.growth 1 (T.pl.t 1) := heN ▸ hlam.1
  have hseed1 : (T.pl.P 1).thetaSeed = (T.pl.N 1)⁻¹ := by
    unfold LayerParams.thetaSeed; rw [hm0, ← hN1]; simp only [Nat.cast_zero, sub_zero];
        exact Real.rpow_neg_one (T.pl.N 1)
  have hms1 : T.pl.manStart 1 = T.pl.base.firstFreeLength / Real.sqrt 1e5 := by
    rw [hB.manStart1, hκA]
  have hN0ge : Real.sqrt 1e5 / 2 ≤ T.pl.base.N0 := by rw [← hσ]; exact hB.N0_ge
  have hrampEnd : T.pl.tIn 1 + (T.pl.N (1 - 1))⁻¹ ≤ T.pl.t 1 := by
    rw [hN0eq, htIn, zero_add]
    have h1 : (T.pl.base.N0)⁻¹ ≤ 2 / Real.sqrt 1e5 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hN0pos hσpos]; linarith only [hN0ge]
    have h2 : 2 / Real.sqrt 1e5 ≤ T.pl.manStart 1 := by
      rw [hms1]; exact div_le_div_of_nonneg_right hL2 hσpos.le
    exact (h1.trans h2).trans hms.2.le
  have hramp : T.pl.ramp 1 (T.pl.t 1) = 1 := by
    unfold Tower.TowerData.ramp
    apply Pr.hw.one
    rw [htIn, sub_zero]
    have h := hrampEnd; rw [htIn, zero_add] at h
    have hNp : 0 < T.pl.N (1 - 1) := by rw [hN0eq]; exact hN0pos
    calc (1 : ℝ) = T.pl.N (1 - 1) * (T.pl.N (1 - 1))⁻¹ := by field_simp
      _ ≤ T.pl.N (1 - 1) * T.pl.t 1 := mul_le_mul_of_nonneg_left h hNp.le
  have hTheta : |T.pl.Theta 1 (T.pl.t 1)| = (T.pl.N 1)⁻¹ * T.pl.growth 1 (T.pl.t 1) := by
    unfold Tower.TowerData.Theta; rw [ite_eq_right one_ne_zero, hramp, hseed1, one_mul];
        unfold Tower.TowerData.sgnAmp
    rw [abs_mul, show |(-1 : ℝ)| = 1 by norm_num, one_mul,
        abs_of_nonneg (mul_nonneg (inv_nonneg.2 hN1pos.le) hgrowth.le)]
  have hξpos : 0 < ‖T.pl.xiN 1 (T.pl.t 1)‖ := by
    rcases (norm_nonneg (T.pl.xiN 1 (T.pl.t 1))).eq_or_lt with h0 | h0
    · have h := hW3.1; rw [← h0, mul_zero] at h; linarith
    · exact h0
  have hψsmall : T.pl.psi0 1 ≤ 1 / 100 := by
    unfold Tower.TowerData.psi0 LayerParams.psi0; rw [hB.steer1, hB.units1, hκA];
        exact base_drive_aux_psi0_small
  have hξ100 : 320 ≤ ‖T.pl.xiN 1 (T.pl.t 1)‖ := by
    have h1 : (3.2 : ℝ) ≤ T.pl.psi0 1 * ‖T.pl.xiN 1 (T.pl.t 1)‖ := hW3.1
    have h2 : T.pl.psi0 1 * ‖T.pl.xiN 1 (T.pl.t 1)‖ ≤ 1 / 100 * ‖T.pl.xiN 1 (T.pl.t 1)‖ :=
      mul_le_mul_of_nonneg_right hψsmall hξpos.le
    linarith only [h1, h2]
  have hAflat1 : T.pl.Aflat 1 = T.pl.growth 1 (T.pl.t 1) * ‖T.pl.xiN 1 (T.pl.t 1)‖ := by
    unfold Tower.TowerData.Aflat Tower.TowerData.Agrad Tower.TowerData.xi
    rw [norm_smul, Real.norm_of_nonneg hN1pos.le, hTheta]; field_simp
  have hNβpos : 0 < T.pl.N 1 ^ (1 / 80 : ℝ) := Real.rpow_pos_of_pos hN1pos _
  have hAf1pos : 0 < T.pl.Aflat 1 := by rw [hAflat1]; exact mul_pos hgrowth hξpos
  have hAf1ge : T.pl.N 1 ^ (1 / 80 : ℝ) * ‖T.pl.xiN 1 (T.pl.t 1)‖ ≤ T.pl.Aflat 1 := by
    rw [hAflat1]; exact mul_le_mul_of_nonneg_right hGlo hξpos.le
  have hσf : T.pl.sigmaFlat 1 = Real.sqrt (b.kapC * T.pl.Aflat 1) := rfl
  have hσfpos : 0 < T.pl.sigmaFlat 1 := by rw [hσf]; exact Real.sqrt_pos.2 (mul_pos hκpos hAf1pos)
  have hgJ : 1 ≤ T.pl.gaugeJ Cr 1 := by
    unfold Tower.TowerData.gaugeJ; rw [hβ]
    exact Real.one_le_rpow hlog1 (by linarith only [hC1])
  have hA0L : T.pl.base.A0 ≤ Real.log (T.pl.N 1) := by
    have hs : 0 ≤ T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) + b.Gbar0 +
        g.r₀ + g.r₀⁻¹ := by
      have := g.r₀_pos; have := b.Gbar0_pos; have : 0 ≤ Real.sqrt (b.kapC * T.pl.base.A0) :=
        Real.sqrt_nonneg _
      have := hN0pos; have := hA0pos; have : 0 < g.r₀⁻¹ := inv_pos.2 g.r₀_pos; linarith
    have h1 : T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) + b.Gbar0 + g.r₀ +
        g.r₀⁻¹ ≤ Real.log (T.pl.N 1) := by
      set S := T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) +
          b.Gbar0 + g.r₀ + g.r₀⁻¹
      rcases le_or_gt S 1 with hS1 | hS1
      · exact hS1.trans hlog1
      · have : S ≤ S ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith only [hS1]) hS1.le
        exact this.trans hNA
    have := g.r₀_pos; have := b.Gbar0_pos; have : 0 ≤ Real.sqrt (b.kapC * T.pl.base.A0) :=
      Real.sqrt_nonneg _
    have := hN0pos; have : 0 < g.r₀⁻¹ := inv_pos.2 g.r₀_pos; linarith
  have hLN : Real.log (T.pl.N 1) ≤ 320 * T.pl.N 1 ^ (1 / 80 : ℝ) := by
    have h := Real.add_one_le_exp (Real.log (T.pl.N 1) / 80)
    have he : Real.exp (Real.log (T.pl.N 1) / 80) = T.pl.N 1 ^ (1 / 80 : ℝ) := by
      rw [Real.rpow_def_of_pos hN1pos]; congr 1; ring
    rw [he] at h; linarith only [h, hlog1]
  have hLn1 : T.Lnode Cg 1 (T.pl.t 1) (T.pl.t 1) :=
    { vel := fun hp u hu ↦ hLnode.vel hp u ⟨ht1.le.trans hu.1, hu.2⟩
      vel_normal := fun hp u hu ↦ hLnode.vel_normal hp u ⟨ht1.le.trans hu.1, hu.2⟩
      vel_normal_fine := fun hp u hu ↦ hLnode.vel_normal_fine hp u ⟨ht1.le.trans hu.1, hu.2⟩
      sep_normal := fun u hu ↦ hLnode.sep_normal u ⟨ht1.le.trans hu.1, hu.2⟩
      sep := fun u hu ↦ hLnode.sep u ⟨ht1.le.trans hu.1, hu.2⟩
      dist := fun u hu ↦ hLnode.dist u ⟨ht1.le.trans hu.1, hu.2⟩ }
  have hOm : |T.pl.Omega 1 (T.pl.t 1)| ≤ 3.3 * T.pl.sigmaFlat 1 := by rw [hΩ1, abs_zero]; positivity
  have hnuΘ : (T.nbg 1 (T.pl.t 1)).nu b.kapC (T.pl.N 1) * |T.pl.Theta 1 (T.pl.t 1)| ≤
      T.pl.N 1 ^ ((T.pl.P 1).β / 2) * T.pl.gaugeJ Cr 1 * T.pl.sigmaFlat 1 := by
    unfold Layer.Background.nu
    rw [hAflat, hTheta, hβ, hσf, hAflat1]
    set G := T.pl.growth 1 (T.pl.t 1)
    have hGhi : G ≤ 32 * T.pl.N 1 ^ (1 / 80 : ℝ) := by
      have h2 := hlam.2
      have hpark : (T.pl.P 1).thetaPark = T.pl.N 1 ^ (1 / 80 : ℝ) * (T.pl.N 1)⁻¹ := by
        unfold LayerParams.thetaPark; rw [← hN1, hβ, Real.rpow_add hN1pos, Real.rpow_neg_one]; ring
      rw [hseed1, hpark] at h2
      have h3 : G * (T.pl.N 1)⁻¹ * T.pl.N 1 ≤
          32 * (T.pl.N 1 ^ (1 / 80 : ℝ) * (T.pl.N 1)⁻¹) * T.pl.N 1 :=
        mul_le_mul_of_nonneg_right h2 hN1pos.le
      field_simp at h3; linarith
    have hlhs : T.pl.N 1 * Real.sqrt (b.kapC / T.pl.base.A0) * ((T.pl.N 1)⁻¹ * G) =
        Real.sqrt b.kapC / Real.sqrt T.pl.base.A0 * G := by
      rw [Real.sqrt_div hκpos.le]; field_simp
    rw [hlhs]
    have hsA : 1 ≤ Real.sqrt T.pl.base.A0 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt T.pl.base.A0_ge
    have hκs : 0 ≤ Real.sqrt b.kapC := Real.sqrt_nonneg _
    have h1 : Real.sqrt b.kapC / Real.sqrt T.pl.base.A0 * G ≤ Real.sqrt b.kapC * G :=
      mul_le_mul_of_nonneg_right (div_le_self hκs hsA) hgrowth.le
    refine h1.trans ?_
    have hR0 : 0 ≤ T.pl.N 1 ^ ((1 / 80 : ℝ) / 2) * T.pl.gaugeJ Cr 1 *
        Real.sqrt (b.kapC * (G * ‖T.pl.xiN 1 (T.pl.t 1)‖)) := by positivity
    refine (pow_le_pow_iff_left₀ (by positivity) hR0 two_ne_zero).1 ?_
    have hsq1 : (Real.sqrt b.kapC * G) ^ 2 = b.kapC * G ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hκpos.le]
    have hsq2 :
        (T.pl.N 1 ^ ((1 / 80 : ℝ) / 2) * T.pl.gaugeJ Cr 1 *
          Real.sqrt (b.kapC * (G * ‖T.pl.xiN 1 (T.pl.t 1)‖))) ^ 2 =
        T.pl.N 1 ^ (1 / 80 : ℝ) * T.pl.gaugeJ Cr 1 ^ 2 *
          (b.kapC * (G * ‖T.pl.xiN 1 (T.pl.t 1)‖)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          ← Real.rpow_natCast (T.pl.N 1 ^ ((1/80 : ℝ)/2)) 2,
        ← Real.rpow_mul hN1pos.le]; norm_num
    rw [hsq1, hsq2]
    have hgJ2 : 1 ≤ T.pl.gaugeJ Cr 1 ^ 2 := one_le_pow₀ hgJ
    have hGξ : G ≤ T.pl.N 1 ^ (1 / 80 : ℝ) * ‖T.pl.xiN 1 (T.pl.t 1)‖ :=
      hGhi.trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith only [hξ100]) hNβpos.le)
    calc b.kapC * G ^ 2 = b.kapC * G * G := by ring
      _ ≤ b.kapC * G * (T.pl.N 1 ^ (1 / 80 : ℝ) * ‖T.pl.xiN 1 (T.pl.t 1)‖) :=
          mul_le_mul_of_nonneg_left hGξ (by positivity)
      _ = T.pl.N 1 ^ (1 / 80 : ℝ) * 1 * (b.kapC * (G * ‖T.pl.xiN 1 (T.pl.t 1)‖)) := by ring
      _ ≤ T.pl.N 1 ^ (1 / 80 : ℝ) * T.pl.gaugeJ Cr 1 ^ 2 *
          (b.kapC * (G * ‖T.pl.xiN 1 (T.pl.t 1)‖)) := by gcongr
  have hσB : (T.nbg 1 (T.pl.t 1)).sigma b.kapC ≤ T.pl.gaugeJ Cr 1 * T.pl.sigmaFlat 1 := by
    rw [hBσ, hσf]
    have h1 : b.kapC * T.pl.base.A0 ≤ b.kapC * T.pl.Aflat 1 := by
      refine mul_le_mul_of_nonneg_left ?_ hκpos.le
      calc T.pl.base.A0 ≤ Real.log (T.pl.N 1) := hA0L
        _ ≤ 320 * T.pl.N 1 ^ (1 / 80 : ℝ) := hLN
        _ = T.pl.N 1 ^ (1 / 80 : ℝ) * 320 := by ring
        _ ≤ T.pl.N 1 ^ (1 / 80 : ℝ) * ‖T.pl.xiN 1 (T.pl.t 1)‖ :=
            mul_le_mul_of_nonneg_left (by linarith only [hξ100]) hNβpos.le
        _ ≤ T.pl.Aflat 1 := hAf1ge
    calc Real.sqrt (b.kapC * T.pl.base.A0) ≤ Real.sqrt (b.kapC * T.pl.Aflat 1) :=
          Real.sqrt_le_sqrt h1
      _ = 1 * _ := (one_mul _).symm
      _ ≤ T.pl.gaugeJ Cr 1 * _ := mul_le_mul_of_nonneg_right hgJ (Real.sqrt_nonneg _)
  exact hrows.2.1 T Cg 1 (T.pl.t 1) (T.pl.t 1) R Kc' le_rfl (T.pl.P 1).β_pos (T.pl.P 1).β_le
    (by rw [hβ]; exact hNrow) (by rw [hN0eq]; exact hN0pos) hCrg hgaugeN ht1mem hrampEnd hKR hRH
      hglob hamp1 hsizesCr
    ⟨ε, hε, hdress⟩ hcoreF hnd hrel hconj
    (fun x ↦ by
      rw [← (hcong (T.pl.t 1) ht1mem (x - T.nodeRel 1 (T.pl.t 1))).1];
          exact hθ₀ (T.pl.t 1) ht1mem x)
    (fun x ↦ by
      rw [← (hcong (T.pl.t 1) ht1mem (x - T.nodeRel 1 (T.pl.t 1))).2.2.1];
          exact hu₀ (T.pl.t 1) ht1mem x)
    (fun x ↦ by
      rw [← (hcong (T.pl.t 1) ht1mem (x - T.nodeRel 1 (T.pl.t 1))).2.1];
          exact hω₀ (T.pl.t 1) ht1mem x)
    le_rfl hOm hnuΘ hσB hLn1

/-- The built first stage: from a landed base run with its selection, growth conditions and gauges,
a tower whose first stage satisfies the stage one conditions, with `N₁ ≥ 139 √(κ_c A₀)`, the free
window and the base sizes below `log N₁`. -/
theorem base_built_ring (g : RingGeom) (Pr : Profiles)
    (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (b : RingBaseParams g) (hb : b.kapC ≤ 1e5) :
    ∃ C₁ : ℝ, ∀ Cr Cg Cε : ℝ → ℝ, C₁ ≤ Cr (1 / 80) → (∀ β : ℝ, Cr β ≤ Cg β) →
    (∀ β : ℝ, Cg β ≤ Cε β) →
      ∀ (Nrow NStar thr4 : ℝ → ℝ) (Kc : ThrConsts), Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀ →
      (∀ β : ℝ, thr4RingOf g K hK Pr Cr χ₀ hχ β ≤ thr4 β) →
      (∀ β : ℝ, thr4RingOf g K hK Pr Cg χ₀ hχ β ≤ thr4 β) →
      (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b).rows Cr Cε Nrow NStar →
      ∀ (p : Tower.BaseParams), b.kapC * p.A0 = 1e5 → Real.sqrt (b.kapC * p.A0) / 2 ≤ p.N0 →
        3e4 ≤ p.N0 * g.r₀ → ∀ (T₀ T : TowerData g b.kapC Pr) (c : ControlMember flatScheme),
        T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K Cg b p (T₀.pl.P 1).Λ →
        T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T 0 c (1 / 80) (T₀.pl.P 1).Λ
          (T₀.pl.P 1).aPrev → T.BaseOKRing Cg b → T.pl.base = T₀.pl.base →
        T.RunRegular 0 (T.pl.t 1) → (T.pl.P 1).β = 1 / 80 →
        T.pl.whatD 1 (T.pl.t 1) = 0 → 0 < T.pl.growth 1 (T.pl.t 1) →
        T.pl.psi0 1 * ‖T.pl.xiN 1 (T.pl.t 1)‖ ∈ Icc (3.2 : ℝ) 5.7 → T.pl.slow 0 (T.pl.t 1) ≤ 3.8 →
        (Real.exp (T.pl.P 1).Λ ≤ T.pl.growth 1 (T.pl.t 1) ∧
          T.pl.growth 1 (T.pl.t 1) * (T.pl.P 1).thetaSeed ≤ 31 * (T.pl.P 1).thetaPark) →
        ∀ CR' : ℝ, 0 < CR' → 2 * CR' ≤ (T.pl.P 1).gauge (Cg (1 / 80)) → T.pl.H1m 1 CR' (T.pl.t 1) →
        T.pl.H2m 1 (T.pl.t 1) →
        T.pl.IntervalL 1 0 (T.pl.t 1) →
        ∀ tv : ℝ, T.pl.tIn 1 < tv ∧ tv < T.pl.t 1 →
        (∀ t' ∈ Icc (T.pl.tIn 1) (T.pl.tIn 1 + (T.pl.base.N0)⁻¹),
          ‖T.pl.Rhat 1 t' (T.pl.tIn 1)‖ ≤ Real.exp 3) →
        (MonotoneOn (T.pl.growth 1) (Icc tv (T.pl.t 1)) ∧
          (∀ t' ∈ Ico tv (T.pl.t 1), 0 < T.pl.whatD 1 t') ∧
          T.pl.whatD 1 (T.pl.t 1) = 0) →
        (∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1), 0 ≤ T.pl.growth 1 u ∧
          T.pl.growth 1 u * (T.pl.P 1).thetaSeed ≤ 32 * (T.pl.P 1).thetaPark) →
        (∀ u ∈ Icc 0 (T.pl.t 1), |deriv T.pl.ψ u| ≤ 1) →
        (∀ u ∈ Icc 0 (T.pl.t 1), |T.pl.Om0 u| ≤ 3.3 * Real.sqrt (b.kapC * T.pl.base.A0)) →
        T.pl.Abandoned 0 (T.pl.t 1) (T.pl.t 1) →
        (∀ R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 (T.pl.t 1)),
          T.IsKinOnRing 1 (T.pl.t 1) R →
          Layer.HabRing R (T.pl.psi0 1) ((1e4 / T.pl.psi0 1) ^ 2) tv (T.pl.t 1) (T.pl.t 1) ∧
          Layer.HabSelDip R tv (T.pl.t 1) 0) →
        (∀ s ∈ Icc (T.pl.manStart 1) (T.pl.t 1),
          (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b).stagePDE T Cr 1 s) →
        (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b).sizes T Cr 1 (T.pl.t 1) →
        (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b).sizes T Cg 1 (T.pl.t 1) →
        T.Lnode Cg 1 0 (T.pl.t 1) → T.Ljets Cg 1 0 (T.pl.t 1) →
        (∀ s ∈ Icc 0 (T.pl.t 1), T.Lnode0 Cg 0 s ∧ T.LjetsBase Cg 0 s ∧
          T.dTot 0 s ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 ∧
          SiteJetBoundsRing T (T.epsJRing Cε) 0 s) →
        T.node 1 0 = T.xc 0 →
        NStarRing thr4 Cg Kc (1 / 80) ≤ T.pl.N 1 → Nrow (1 / 80) ≤ T.pl.N 1 →
        Tower.NthrAbs (1 / 80) (Cε (1 / 80)) ≤ T.pl.N 1 →
        Real.exp (Cε (1 / 80) + 80) ≤ T.pl.N 1 →
        (T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) +
          b.Gbar0 + g.r₀ + g.r₀⁻¹) ^ 2 ≤ Real.log (T.pl.N 1) →
        T.pl.base.firstFreeLength / Real.sqrt (b.kapC * T.pl.base.A0) ≤ Real.log (T.pl.N 1) →
        (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b).childBuilt T Cr 1 ∧
          T.StatePDE (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) Cg 1 ∧ T.pl.Abs10Sched Cε 2 ∧
          (∀ i, i ≤ 1 → ∀ s ∈ Icc (T.pl.t i) (T.pl.t 1), SiteJetBoundsRing T (T.epsJRing Cε) i s) ∧
          139 * Real.sqrt (b.kapC * T.pl.base.A0) ≤ T.pl.N 1 ∧
          T.pl.base.firstFreeLength / Real.sqrt (b.kapC * T.pl.base.A0) ≤ Real.log (T.pl.N 1) ∧
          (T.pl.base.N0 ≤ Real.log (T.pl.N 1) ∧ T.pl.base.A0 ≤ Real.log (T.pl.N 1) ∧
            Real.sqrt (b.kapC * T.pl.base.A0) ≤ Real.log (T.pl.N 1) ∧
            b.Gbar0 ≤ Real.log (T.pl.N 1) ∧
            g.r₀⁻¹ ≤ Real.log (T.pl.N 1) ∧ g.r₀ ≤ Real.log (T.pl.N 1)) := by
  refine ⟨2, ?_⟩
  intro Cr Cg Cε hC1 hCrg hCgε Nrow NStar thr4 Kc _ hthr4 _ hrows p _ hN0 _ T₀ T c hT₀ hrun hB hbase
      hreg hβ hland hgrowth
    hW3 _ hlam CR' hCR' hCR'le hH1 _ hIL tv htv hburn hmono hamp _ _ habd hhab hIF hsizesCr hsizesCg
      hLnode hLjets hnode0 hnode10
    hNstar hNrow hNabs hNexp hNA hLσ
  have hθ0 : 0 ≤ (T.pl.P 1).thetaPark := (T.pl.P 1).thetaPark_pos.le
  have hlam32 : Real.exp (T.pl.P 1).Λ ≤ T.pl.growth 1 (T.pl.t 1) ∧
      T.pl.growth 1 (T.pl.t 1) * (T.pl.P 1).thetaSeed ≤ 32 * (T.pl.P 1).thetaPark :=
    ⟨hlam.1, hlam.2.trans (by nlinarith only [hθ0])⟩
  have ht₀0 : T₀.pl.t 0 = 0 := hT₀.t_zero
  have ht0 : T.pl.t 0 = 0 := hB.t_zero
  have htIn : T.pl.tIn 1 = 0 := by change T.pl.t 0 = 0; exact ht0
  have hms : 0 < T.pl.manStart 1 ∧ T.pl.manStart 1 < T.pl.t 1 := by
    have h := hrun.tD_gt; rw [ht₀0] at h; exact h
  have ht1 : 0 < T.pl.t 1 := hms.1.trans hms.2
  have hbase' : T.pl.base = p := by rw [hbase, hT₀.base]
  have hκA : b.kapC * T.pl.base.A0 = 1e5 := hB.normalisation
  have hσ : Real.sqrt (b.kapC * T.pl.base.A0) = Real.sqrt 1e5 := by rw [hκA]
  have hσpos : 0 < Real.sqrt (1e5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have h316 : (316 : ℝ) ≤ Real.sqrt 1e5 := by cega
  have h317 : Real.sqrt 1e5 ≤ 317 := by cega
  have hL2 : 2 ≤ T.pl.base.firstFreeLength := by rw [hbase']; exact hT₀.two_le
  have hN1 : T.pl.N 1 = (T.pl.P 1).N := by unfold Tower.TowerData.N; rw [ite_eq_right one_ne_zero]
  have hN0eq : T.pl.N (1 - 1) = T.pl.base.N0 := by unfold Tower.TowerData.N; rw [ite_eq_left rfl]
  have hN0pos : 0 < T.pl.base.N0 := T.pl.base.N0_pos
  have hCr0 : 0 ≤ Cr (1 / 80) := by linarith only [hC1]
  have hCε0 : 0 ≤ Cε (1 / 80) := by linarith only [hC1, hCrg (1 / 80), hCgε (1 / 80)]
  have hNexp80 : Real.exp 80 ≤ T.pl.N 1 :=
    le_trans (Real.exp_le_exp.2 (by linarith only [hCε0])) hNexp
  have hsum1 : 1 ≤ T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) + b.Gbar0 +
      g.r₀ + g.r₀⁻¹ := by
    have h1 := T.pl.base.A0_ge
    have h2 : 0 ≤ Real.sqrt (b.kapC * T.pl.base.A0) := Real.sqrt_nonneg _
    have h3 := b.Gbar0_pos; have h4 := g.r₀_pos; have h5 : 0 < g.r₀⁻¹ := inv_pos.2 g.r₀_pos
    have h6 := T.pl.base.N0_pos
    linarith only [h1, h2, h3, h4, h5, h6]
  have hsumL : T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) + b.Gbar0 + g.r₀ +
      g.r₀⁻¹ ≤ Real.log (T.pl.N 1) := by
    set S := T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) +
        b.Gbar0 + g.r₀ + g.r₀⁻¹
    have h1 : S ≤ S ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith only [hsum1]) hsum1
    exact h1.trans hNA
  have hA0pos : 0 < T.pl.base.A0 := lt_of_lt_of_le one_pos T.pl.base.A0_ge
  have hr0 := g.r₀_pos
  have hri : 0 < g.r₀⁻¹ := inv_pos.2 g.r₀_pos
  have hG0 := b.Gbar0_pos
  have hsix : T.pl.base.N0 ≤ Real.log (T.pl.N 1) ∧ T.pl.base.A0 ≤ Real.log (T.pl.N 1) ∧
      Real.sqrt (b.kapC * T.pl.base.A0) ≤ Real.log (T.pl.N 1) ∧ b.Gbar0 ≤ Real.log (T.pl.N 1) ∧
      g.r₀⁻¹ ≤ Real.log (T.pl.N 1) ∧ g.r₀ ≤ Real.log (T.pl.N 1) := by grind
  have hnode1 : T.node 1 0 = 0 := by rw [hnode10, hB.xc_zero]
  have hAflat : (T.nbg 1 (T.pl.t 1)).Aflat = T.pl.base.A0 :=
    base_reduced_ring_s_lit3_4_aux_habAflat Cg b p T hB hbase' hnode1 _ ht1.le htIn
  have hBσ : (T.nbg 1 (T.pl.t 1)).sigma b.kapC = Real.sqrt (b.kapC * T.pl.base.A0) := by
    unfold Layer.Background.sigma; rw [hAflat]
  have ht1mem : T.pl.t 1 ∈ Icc (T.pl.tIn 1) (T.pl.t 1) := ⟨by rw [htIn]; exact ht1.le, le_rfl⟩
  have hIF1 : T.StagePDEAtRing Cr 1 (T.pl.t 1) := hIF (T.pl.t 1) ⟨hms.2.le, le_rfl⟩
  have hIF1g : T.StagePDEAtRing Cg 1 (T.pl.t 1) :=
    stagePDEAtRing_mono T Cr Cg hCrg 1 (T.pl.t 1) hIF1
  have hthr4N : thr4 (1 / 80) ≤ T.pl.N 1 :=
    (nstarRing_spec thr4 Cg Kc (1 / 80) (T.pl.N 1) (by norm_num) (by norm_num)
      (by linarith only [hC1, hCrg (1 / 80)]) hNstar).1
  have hthr48' : ∀ (β : ℝ), β = 1 / 80 → ∀ (h0 : 0 ≤ Cr β),
      Classical.choose (Layer.cnorm_good_forces_le_ring g K hK Pr β (Cr β) h0) ≤ (T.pl.P 1).N := by
    intro β hβ' h0
    subst hβ'
    have h :=
      (thr4RingOf_spec g K hK Pr Cr χ₀ hχ (1 / 80) (T.pl.N 1) ((hthr4 (1 / 80)).trans hthr4N)).2
    have key : ∀ (x y : {x : ℝ // 0 ≤ x}), x = y →
        Classical.choose (Layer.cnorm_good_forces_le_ring g K hK Pr (1 / 80) x.val x.property) =
          Classical.choose (Layer.cnorm_good_forces_le_ring g K hK Pr (1 / 80) y.val
              y.property) := by
      intro x y hxy; subst hxy; rfl
    have e := key ⟨max (Cr (1 / 80)) 0, le_max_right _ _⟩ ⟨Cr (1 / 80), h0⟩
        (Subtype.ext (max_eq_left h0))
    rw [← hN1, ← e]; exact h
  have hthr48 := hthr48' (T.pl.P 1).β hβ (by rw [hβ]; exact hCr0)
  have hburnR : ∀ R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 (T.pl.t 1)),
      T.IsKinOnRing 1 (T.pl.t 1) R →
      (∀ t ∈ Icc (T.pl.tIn 1) (T.pl.t 1), t ≤ T.pl.tIn 1 + (T.pl.N (1 - 1))⁻¹ →
        ‖R.Rtil t (T.pl.tIn 1)‖ ≤ Real.exp 3) ∧
        (T.pl.N (1 - 1))⁻¹ ≤ 2 / (T.nbg 1 (T.pl.t 1)).sigma b.kapC := by
    intro R hKR
    refine ⟨fun t ht htb ↦ ?_, ?_⟩
    · rw [hKR.Rtil_eq (T.pl.tIn 1) ⟨le_rfl, by rw [htIn]; exact ht1.le⟩ t ht]
      exact hburn t ⟨ht.1, by rw [hN0eq] at htb; exact htb⟩
    · rw [hN0eq, hBσ, hσ, inv_eq_one_div, div_le_div_iff₀ hN0pos hσpos]
      have := hB.N0_ge; rw [hσ] at this; linarith only [this]
  have hforce : T.ForceOKAtRing K 1 (T.pl.t 1) :=
    force_on_era_ring K hK T Cr 1 (T.pl.t 1) (by rw [hβ]; exact hCr0) hthr48 hIF1 hburnR
  have hPDE : T.StatePDE (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) Cg 1 :=
    base_built_ring_aux_statePDE K hK χ₀ hχ η b Cg T hβ htIn hN0eq hIF1g hsizesCg hforce
      hIL hLnode hLjets
      (hnode0 (T.pl.t 1) ⟨ht1.le, le_rfl⟩).1 CR' hCR' hCR'le hH1 hamp tv htv hburn hmono hlam habd
  have habs10 : T.pl.Abs10Sched Cε 2 :=
    base_built_ring_aux_abs10 Cg b hb T hB hL2 Cε hCε0 hNabs hms.2.le hlam32 hgrowth hW3
  refine ⟨hsizesCr, hPDE, habs10, ?_, ?_, hLσ, hsix⟩
  · intro i hi s hs
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · rw [ht0] at hs; exact (hnode0 s hs).2.2.2
    · have hs1 : s = T.pl.t 1 := le_antisymm hs.2 hs.1
      subst hs1
      exact base_built_ring_aux_jets1 g Pr K hK χ₀ hχ η b Cr Cg Cε hC1 hCrg Nrow NStar thr4 Kc hrows
          p T₀ T c hrun hB hbase'
        hreg hβ ht₀0 hL2 hland hgrowth hW3 hlam32 tv hhab hIF1 hsizesCr hLnode hNstar
          hNrow hNexp80 hNA
  · have h1 : (139 * 317 : ℝ) ≤ Real.exp 80 := by cega
    have h2 := mul_le_mul_of_nonneg_left h317 (by norm_num : (0 : ℝ) ≤ 139)
    rw [hσ]; linarith only [h2, h1, hNexp80]

/-- Gauge cell of the base run: with `κ_c`, `1/κ_c`, `N₀` and `A₀` below the gauge, every partial
base run satisfies the gauge hypothesis for layer 1 at every time. -/
theorem base_exists_cell_gauge (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (p : Tower.BaseParams)
    (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (Kc : Layer.S4Const) (hKcCR : Kc.CR' ≤ T₀.gaugeL Cg 1) (hKcP : Kc.P ≤ T₀.gaugeL Cg 1)
    (hKcT : Kc.Tera ≤ T₀.gaugeL Cg 1)
    (hKcCX : Kc.CX ≤ T₀.gaugeL Cg 1) (hNe : Real.exp 1 ≤ T₀.pl.N 1)
    (hγ : (T₀.pl.P 1).gammaStar ≤ T₀.gaugeL Cg 1)
    (hκ1 : b.kapC ≤ T₀.gaugeL Cg 1) (hκ2 : (T₀.gaugeL Cg 1)⁻¹ ≤ b.kapC)
    (hN0g : p.N0 ≤ T₀.gaugeL Cg 1) (hA0g : p.A0 ≤ T₀.gaugeL Cg 1) :
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ → T'.BaseOKRing Cg b →
      ∀ s ∈ Icc 0 t₁, Layer.GaugeHyp b.kapC (T'.pl.P 1) (T'.nbg 1 s).toBackground Kc (T'.pl.N 0)
        (Cg (T'.pl.P 1).β) := by
  intro T' c t₁ hrun hB' s hs
  have hB₀ := hT₀.baseOK
  obtain ⟨hA, hβ', -, -, -, -, hΛ, -, -, -, -, -, -, -, -, -, -, -, hNK, -⟩ := id hrun
  have hbase' : T'.pl.base = p := hA.pl.base.trans hT₀.base
  have hP : T'.pl.P 1 = T₀.pl.P 1 := by
    have h1 : (T'.pl.P 1).β = (T₀.pl.P 1).β := by rw [hβ', hB₀.beta1]
    have h2 : (T'.pl.P 1).Λ = (T₀.pl.P 1).Λ := hΛ
    have h3 : (T'.pl.P 1).steer = (T₀.pl.P 1).steer := by rw [hB'.steer1, hB₀.steer1]
    have h4 : (T'.pl.P 1).aPrev = (T₀.pl.P 1).aPrev := by
      rw [hB'.units1, hB₀.units1, hbase', hT₀.base]
    rcases hq : T'.pl.P 1 with ⟨β1, Λ1, s1, a1, p1, p2, p3⟩
    rcases hq0 : T₀.pl.P 1 with ⟨β0, Λ0, s0, a0, q1, q2, q3⟩
    rw [hq, hq0] at h1 h2 h3 h4
    simp only at h1 h2 h3 h4
    subst h1; subst h2; subst h3; subst h4; rfl
  have htIn : T'.pl.tIn 1 = 0 := by change T'.pl.t 0 = 0; exact hB'.t_zero
  have hnode1 : T'.node 1 0 = 0 := by
    have h := hNK.insert 1 le_rfl le_rfl (by rw [htIn]; exact hs.1.trans hs.2)
    rw [htIn, hB'.xc_zero] at h; exact h
  have hAflat : Layer.Background.Aflat (T'.nbg 1 s).toBackground = p.A0 := by
    have := base_reduced_ring_s_lit3_4_aux_habAflat Cg b p T' hB' hbase' hnode1 s hs.1 htIn
    rw [hbase'] at this; exact this
  have hκA : b.kapC * p.A0 = 1e5 := by rw [← hT₀.base]; exact hB₀.normalisation
  have hN1 : T₀.pl.N 1 = (T₀.pl.P 1).N := by simp [Tower.TowerData.N]
  have hN0' : T'.pl.N 0 = p.N0 := by simp [Tower.TowerData.N, hbase']
  have hψ : (T₀.pl.P 1).psi0 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold Layer.LayerParams.psi0; rw [hB₀.steer1, hB₀.units1, hT₀.base, hκA]
  have hψpos : 0 < (T₀.pl.P 1).psi0 := by cas
  have hψle : (T₀.pl.P 1).psi0 ≤ 0.01 := by
    rw [hψ, Real.rpow_neg (by norm_num)]
    have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    have ha : 0.45 / Real.sqrt 2 ≤ 0.45 := div_le_self (by norm_num) hs1
    have hcube : (46 : ℝ) ≤ (1e5 : ℝ) ^ (1 / 3 : ℝ) := by cega
    have hb : ((1e5 : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤ (46 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hcube
    calc 0.45 / Real.sqrt 2 * ((1e5 : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤ 0.45 * (46 : ℝ)⁻¹ :=
          mul_le_mul ha hb (inv_nonneg.2 (Real.rpow_nonneg (by norm_num) _)) (by norm_num)
      _ ≤ 0.01 := by norm_num
  have hκpos : 0 < b.kapC := by
    by_contra h
    rw [not_lt] at h
    nlinarith [mul_nonneg (neg_nonneg.2 h) (zero_le_one.trans p.A0_ge), hκA]
  have hN0ge : 1 ≤ p.N0 := by
    have h := hB₀.N0_ge
    rw [hT₀.base, hκA] at h
    have h316 : (316 : ℝ) ≤ Real.sqrt 1e5 := by cega
    linarith
  rw [hP, hN0']
  exact
    { N_ge := hN1 ▸ hNe
      psi0_le := hψle
      CR' := hKcCR
      P := hKcP
      Tera := hKcT
      CX := hKcCX
      gammaStar := hγ
      psi0_pos := hψpos
      Aflat := ⟨hAflat ▸ p.A0_ge, hAflat ▸ hA0g⟩
      kappa := ⟨hκpos, hκ1, hκ2⟩
      Nprev := ⟨hN0ge, hN0g⟩ }

end EulerBlowup.Ring.Tower
