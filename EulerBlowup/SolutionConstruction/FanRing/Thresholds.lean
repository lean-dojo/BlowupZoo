/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.TangentCone.Prod
import BoussinesqBlowup.Kit.Bootstrap
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanErrors.StructGauge

public import EulerBlowup.SolutionConstruction.FanRing.Thresholds.RowTransport

/-!
# The layer cut and the scales of the fan

The cut-off of a layer used by the fan bridge (`fanBridge_layer_cut`): the vorticity and velocity
of layer `l`, switched on at its entry time, are jointly smooth in time and space. The
`Snd_scale4_ring_aux_...` lemmas give the room in the frequencies, `N_(m-1) ≤ N_m^(β/4)`, and the
bound `N_m^(-3β/2) sqrt A_m ≤ C ψ₀(m + 1)²` (`Snd_scale4_ring_aux_size`), and every `ψ₀` of the
ring tower is at most `1/100` (`fanBridge_psi0_le_one`). The thresholds `ThresholdsR`, the
staircase facts and the row transport are in
`EulerBlowup.SolutionConstruction.FanRing.Thresholds.RowTransport`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- For `k ≥ 2`, `A_(k+1) ≤ 364.8 N^β / ψ₀` and `ψ₀`, the steering parameter are positive. -/
theorem Snd_scale4_ring_aux_size3a {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {b : RingBaseParams g}
    (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) (hk2 : 2 ≤ k) :
    T.pl.Aflat (k + 1) ≤ 364.8 * (T.pl.P (k + 1)).N ^ (T.pl.P (k + 1)).β / (T.pl.P (k + 1)).psi0 ∧
      0 < (T.pl.P (k + 1)).psi0 ∧ 0 < (T.pl.P (k + 1)).steer := by
  have hk : 1 ≤ k := by omega
  have hκ := hT.kpos
  obtain ⟨hSR, _⟩ := hT.state (k + 1) (by omega)
  obtain ⟨hlam, -, hsched⟩ := hT.params k hk
  set p : LayerParams := T.pl.P (k + 1) with hp
  set β : ℝ := p.β with hβdef
  set N : ℝ := p.N with hNdef
  clear_value p β N
  set m0r : ℝ := (p.m0 : ℝ) with hm0r
  clear_value m0r
  have hNk : T.pl.N (k + 1) = N := by rw [hNdef, hp]; simp [TowerData.N]
  have hNpos : 0 < N := by rw [hNdef]; unfold LayerParams.N; exact Real.exp_pos _
  have hframe : ∀ a : ℝ, ‖frameE2 a‖ = 1 := fun a ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hc : frameE2 a 0 = -Real.sin a ∧ frameE2 a 1 = Real.cos a := by
      constructor <;> simp [frameE2, e]
    rw [hc.1, hc.2, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        Real.sin_sq_add_cos_sq, Real.sqrt_one]
  have hA0 : T.pl.Aflat 0 = T.pl.base.A0 := by
    unfold TowerData.Aflat TowerData.Agrad TowerData.Theta TowerData.xi TowerData.N TowerData.xiN
    simp only [ite_true, norm_smul, hframe, mul_one, Real.norm_eq_abs, BaseParams.Theta0]
    rw [abs_neg, abs_div, abs_of_pos T.pl.base.N0_pos,
        abs_of_pos (lt_of_lt_of_le one_pos T.pl.base.A0_ge),
      div_mul_cancel₀ _ T.pl.base.N0_pos.ne']
  have hAind : ∀ i, i ≤ k + 1 → (1e10 : ℝ) ^ i * T.pl.base.A0 ≤ T.pl.Aflat i := by
    intro i
    induction i with
    | zero => intro _; rw [hA0]; simp
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hpos : 0 < T.pl.Aflat i := hSR.Aflat_pos i (by omega)
      have hrho : (1e10 : ℝ) ≤ T.pl.rho (i + 1) := hSR.S7_rho (i + 1) (by omega) hi
      have heq : T.pl.Aflat (i + 1) = T.pl.rho (i + 1) * T.pl.Aflat i := by
        unfold TowerData.rho; rw [Nat.add_sub_cancel, div_mul_cancel₀ _ hpos.ne']
      rw [heq, pow_succ]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1e10 by norm_num) i]
  have hAge1 : ∀ i, i ≤ k + 1 → (1 : ℝ) ≤ T.pl.Aflat i := by
    intro i hi
    have h1 := hAind i hi
    have h2 : (1 : ℝ) ≤ (1e10 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    nlinarith [T.pl.base.A0_ge]
  have hfrakApos : ∀ i, i ≤ k + 1 → 0 < T.pl.frakA i := fun i hi ↦ by
    unfold TowerData.frakA; exact mul_pos hκ (lt_of_lt_of_le one_pos (hAge1 i hi))
  have hramp : T.pl.ramp (k + 1) (T.pl.t (k + 1)) = 1 := by
    unfold TowerData.ramp
    apply Pr.hw.one
    have hre := hSR.ramp_end (k + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hre
    have hNk0 : 0 < T.pl.N k := by
      simp only [TowerData.N, show k ≠ 0 by omega, ↓reduceIte]; unfold LayerParams.N;
          exact Real.exp_pos _
    rw [Nat.add_sub_cancel]
    have : (T.pl.N k)⁻¹ ≤ T.pl.t (k + 1) - T.pl.tIn (k + 1) := by linarith
    calc (1 : ℝ) = T.pl.N k * (T.pl.N k)⁻¹ := by field_simp
      _ ≤ T.pl.N k * (T.pl.t (k + 1) - T.pl.tIn (k + 1)) := mul_le_mul_of_nonneg_left this hNk0.le
  have hTheta : |T.pl.Theta (k + 1) (T.pl.t (k + 1))| ≤ 64 * N ^ (β - 1) := by
    unfold TowerData.Theta
    have hseedpos : 0 < p.thetaSeed := by
      unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos
          (by unfold LayerParams.N; exact Real.exp_pos _) _
    rw [ite_eq_right (Nat.succ_ne_zero k), hramp, one_mul, TowerData.sgnAmp, abs_mul, abs_neg,
        abs_one, one_mul, abs_mul, ← hp,
      abs_of_pos hseedpos]
    have hNβ0 : 0 ≤ N ^ (β - 1) := Real.rpow_nonneg hNpos.le _
    (obtain ⟨hlo, hhi⟩ := hlam
     have hgpos : 0 < T.pl.growth (k + 1) (T.pl.t (k + 1)) := (Real.exp_pos _).trans_le hlo
     rw [abs_of_pos hgpos]
     have hpark : p.thetaPark = N ^ (β - 1) := by
       unfold LayerParams.thetaPark; rw [← hNdef, ← hβdef]; congr 1; ring
     have hhi' : T.pl.growth (k + 1) (T.pl.t (k + 1)) * p.thetaSeed ≤ 64 * p.thetaPark := by
       linarith
     calc p.thetaSeed * T.pl.growth (k + 1) (T.pl.t (k + 1)) =
           T.pl.growth (k + 1) (T.pl.t (k + 1)) * p.thetaSeed := mul_comm _ _
       _ ≤ 64 * p.thetaPark := hhi'
       _ = 64 * N ^ (β - 1) := by rw [hpark])
  have hst : 0 < p.steer := by
    rw [hsched]; unfold TowerData.steerSched Schedule.steerR
    split_ifs
    · positivity
    · exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (hfrakApos _ (by omega)) _))
        (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) (hSR.S7_rho _ (by omega) (by omega))) _)
  have hψ₀pos : 0 < p.psi0 := by
    unfold LayerParams.psi0; exact mul_pos hst (Real.rpow_pos_of_pos p.aPrev_pos _)
  have hxiN : ‖T.pl.xiN (k + 1) (T.pl.t (k + 1))‖ ≤ 5.7 / p.psi0 := by
    have hW := (hSR.W3_stretch (k + 1) (by omega) le_rfl).2
    rw [le_div_iff₀ hψ₀pos]; unfold TowerData.psi0 at hW; rw [← hp] at hW; linarith
  have hAnew : T.pl.Aflat (k + 1) ≤ 364.8 * N ^ β / p.psi0 := by
    unfold TowerData.Aflat TowerData.Agrad TowerData.xi
    rw [norm_smul, hNk, Real.norm_eq_abs, abs_of_pos hNpos]
    calc |T.pl.Theta (k + 1) (T.pl.t (k + 1))| * (N * ‖T.pl.xiN (k + 1) (T.pl.t (k + 1))‖)
        ≤ (64 * N ^ (β - 1)) * (N * (5.7 / p.psi0)) :=
          mul_le_mul hTheta (mul_le_mul_of_nonneg_left hxiN hNpos.le) (by positivity)
            (by positivity)
      _ = (64 * 5.7) * (N ^ (β - 1) * N ^ (1 : ℝ)) / p.psi0 := by rw [Real.rpow_one]; ring
      _ = (64 * 5.7) * N ^ β / p.psi0 := by rw [← Real.rpow_add hNpos, show β - 1 + 1 = β by ring]
      _ = 364.8 * N ^ β / p.psi0 := by norm_num
  exact ⟨hAnew, hψ₀pos, hst⟩

/-- For `k ≥ 2`, `ψ₀` of layers `k + 1` and `k + 2` are at least `27.6 ρ_k^(-1/2)` and
`52.8 ρ_(k+1)^(-1/2)`. -/
theorem Snd_scale4_ring_aux_size3b {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {b : RingBaseParams g}
    (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) (hk2 : 2 ≤ k) :
    27.6 * T.pl.rho k ^ (-(1 / 2 : ℝ)) ≤ (T.pl.P (k + 1)).psi0 ∧
      52.8 * T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ)) ≤ T.pl.psi0 (k + 2) ∧ 0 < T.pl.psi0 (k + 2) := by
  have hk : 1 ≤ k := by omega
  have hκ := hT.kpos
  obtain ⟨hSR, hPDE⟩ := hT.state (k + 1) (by omega)
  obtain ⟨hlam, -, hsched⟩ := hT.params k hk
  set p : LayerParams := T.pl.P (k + 1) with hp
  set β : ℝ := p.β with hβdef
  set N : ℝ := p.N with hNdef
  clear_value p β N
  set m0r : ℝ := (p.m0 : ℝ) with hm0r
  clear_value m0r
  have hAge1 : ∀ i, i ≤ k + 1 → (1 : ℝ) ≤ T.pl.Aflat i :=
    fun i _ ↦ SolutionConstruction.fan_err_rows_aux_Aflat_ge NStar T.pl hT.toCore i
  have hfrakApos : ∀ i, i ≤ k + 1 → 0 < T.pl.frakA i := fun i hi ↦ by
    unfold TowerData.frakA; exact mul_pos hκ (lt_of_lt_of_le one_pos (hAge1 i hi))
  have hst : 0 < p.steer := by
    rw [hsched]; unfold TowerData.steerSched Schedule.steerR
    split_ifs
    · positivity
    · exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (hfrakApos _ (by omega)) _))
        (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) (hSR.S7_rho _ (by omega) (by omega))) _)
  have haPrev : p.aPrev ≤ 8 * T.pl.frakA k := by
    rw [hp, (hSR.sched (k + 1) (by omega) le_rfl).2, Nat.add_sub_cancel]
    unfold TowerData.frakA
    have hman := hSR.man_mem (k + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hman
    have hAw := (hPDE.L k hk (by omega)).A_window (T.pl.manStart (k + 1))
      ⟨(show T.pl.tIn k ≤ T.pl.t k from by
          unfold TowerData.tIn
          exact (hSR.t_mono.le_iff_le (by simp only [Set.mem_ofPred_eq]; omega)
            (by simp only [Set.mem_ofPred_eq]; omega)).2 (Nat.sub_le k 1)).trans hman.1.le,
        hman.2.le⟩ hman.1.le
    calc κc * T.pl.Agrad k (T.pl.manStart (k + 1)) ≤
          κc * (8 * T.pl.Aflat k) := mul_le_mul_of_nonneg_left hAw.2 hκ.le
      _ = 8 * (κc * T.pl.Aflat k) := by ring
  have hFk := hfrakApos k (by omega)
  have h8 : (8 * T.pl.frakA k) ^ (-(1 / 3 : ℝ)) = T.pl.frakA k ^ (-(1 / 3 : ℝ)) / 2 := by
    rw [Real.mul_rpow (by norm_num) hFk.le,
      show (8 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 2 by
        rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)];
            norm_num [Real.rpow_neg_one]]
    ring
  have hψlow : p.steer * T.pl.frakA k ^ (-(1 / 3 : ℝ)) / 2 ≤ p.psi0 := by
    unfold LayerParams.psi0
    rw [mul_div_assoc, ← h8]
    exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos p.aPrev_pos haPrev (by norm_num)) hst.le
  have hsteer : p.steer = 55.2 * T.pl.frakA k ^ (1 / 3 : ℝ) * T.pl.rho k ^ (-(1 / 2 : ℝ)) := by
    rw [hsched]; unfold TowerData.steerSched Schedule.steerR
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  have hcancel : T.pl.frakA k ^ (1 / 3 : ℝ) * T.pl.frakA k ^ (-(1 / 3 : ℝ)) = 1 := by cas
  have hψk : 27.6 * T.pl.rho k ^ (-(1 / 2 : ℝ)) ≤ p.psi0 := by
    refine le_trans ?_ hψlow
    rw [hsteer]
    have : 55.2 * T.pl.frakA k ^ (1 / 3 : ℝ) * T.pl.rho k ^ (-(1 / 2 : ℝ)) * T.pl.frakA k ^
        (-(1 / 3 : ℝ)) / 2 =
        27.6 * T.pl.rho k ^ (-(1 / 2 : ℝ)) *
          (T.pl.frakA k ^ (1 / 3 : ℝ) * T.pl.frakA k ^ (-(1 / 3 : ℝ))) := by ring
    rw [this, hcancel, mul_one]
  have hψS : T.pl.psi0Sched (k + 2) = 55.2 * T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ)) := by
    unfold TowerData.psi0Sched TowerData.steerSched Schedule.steerR
    rw [ite_eq_right (by omega), show k + 2 - 1 = k + 1 by omega]
    have hF' := hfrakApos (k + 1) le_rfl
    calc 55.2 * T.pl.frakA (k + 1) ^ (1 / 3 : ℝ) * T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ)) *
          T.pl.frakA (k + 1) ^ (-(1 / 3 : ℝ))
        = 55.2 * T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ)) *
          (T.pl.frakA (k + 1) ^ (1 / 3 : ℝ) * T.pl.frakA (k + 1) ^ (-(1 / 3 : ℝ))) := by ring
      _ = 55.2 * T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hF']; norm_num
  obtain ⟨_, -⟩ := hT.state (k + 2) (by omega)
  have hsz := (Tower.schedule_sizes_ring _ T Cg (k + 2) (hT.state (k + 2) (by omega))).1 (k + 2)
      (by omega) le_rfl
  obtain ⟨hψ2pos, -, hψ2lo, -⟩ := hsz
  have hρ1 : (1e10 : ℝ) ≤ T.pl.rho (k + 1) := hSR.S7_rho (k + 1) (by omega) le_rfl
  have hρ1pos : 0 < T.pl.rho (k + 1) := lt_of_lt_of_le (by norm_num) hρ1
  have hexp : (0.958 : ℝ) ≤ Real.exp (-0.042) := by cega
  have hψ2 : 52.8 * T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ)) ≤ T.pl.psi0 (k + 2) := by
    rw [hψS] at hψ2lo
    have h0 : 0 ≤ T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hρ1pos.le _
    nlinarith
  exact ⟨hψk, hψ2, hψ2pos⟩

/-- For `k ≥ 2`, `N^(-3β/2) sqrt A_(k+1) ≤ ψ₀(k + 2)²`. -/
private theorem Snd_scale4_ring_aux_size3 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {b : RingBaseParams g}
    (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) (hk2 : 2 ≤ k) :
    T.pl.N (k + 1) ^ (-(3 / 2 * (T.pl.P (k + 1)).β)) * Real.sqrt (T.pl.Aflat (k + 1)) ≤
      T.pl.psi0 (k + 2) ^ 2 := by
  have hk : 1 ≤ k := by omega
  obtain ⟨hSR, _⟩ := hT.state (k + 1) (by omega)
  obtain ⟨hlam, -, hsched⟩ := hT.params k hk
  obtain ⟨hAnew, hψ₀pos, -⟩ := Snd_scale4_ring_aux_size3a NStar Cr Cg K hK χ₀ hχ η T hT k hk2
  obtain ⟨hψk, hψ2, hψ2pos⟩ := Snd_scale4_ring_aux_size3b NStar Cr Cg K hK χ₀ hχ η T hT k hk2
  set p : LayerParams := T.pl.P (k + 1) with hp
  set β : ℝ := p.β with hβdef
  set N : ℝ := p.N with hNdef
  clear_value p β N
  set m0r : ℝ := (p.m0 : ℝ) with hm0r
  clear_value m0r
  have hNk : T.pl.N (k + 1) = N := by rw [hNdef, hp]; simp [TowerData.N]
  have hNpos : 0 < N := by rw [hNdef]; unfold LayerParams.N; exact Real.exp_pos _
  have hρk : (1e10 : ℝ) ≤ T.pl.rho k := hSR.S7_rho k hk (by omega)
  have hρkpos : 0 < T.pl.rho k := lt_of_lt_of_le (by norm_num) hρk
  have hρ1 : (1e10 : ℝ) ≤ T.pl.rho (k + 1) := hSR.S7_rho (k + 1) (by omega) le_rfl
  have hρ1pos : 0 < T.pl.rho (k + 1) := lt_of_lt_of_le (by norm_num) hρ1
  have hAk1pos : 0 < T.pl.Aflat (k + 1) := hSR.Aflat_pos (k + 1) le_rfl
  have hrho1 : T.pl.rho (k + 1) = T.pl.Aflat (k + 1) / T.pl.Aflat k := by rfl
  have hAk_ge : T.pl.rho k ≤ T.pl.Aflat k := by
    have hkm : T.pl.Aflat k = T.pl.rho k * T.pl.Aflat (k - 1) := by
      unfold TowerData.rho; rw [div_mul_cancel₀ _ (hSR.Aflat_pos (k - 1) (by omega)).ne']
    rw [hkm]
    have := SolutionConstruction.fan_err_rows_aux_Aflat_ge NStar T.pl hT.toCore (k - 1)
    nlinarith
  have hρhalf : T.pl.rho k ^ (-(1 / 2 : ℝ)) * T.pl.rho k ^ (1 / 2 : ℝ) = 1 := by cas
  have hinvψ : 1 / p.psi0 ≤ T.pl.rho k ^ (1 / 2 : ℝ) / 27.6 := by
    rw [div_le_div_iff₀ hψ₀pos (by norm_num)]
    have h0 : 0 ≤ T.pl.rho k ^ (1 / 2 : ℝ) := Real.rpow_nonneg hρkpos.le _
    calc 1 * 27.6 = 27.6 * T.pl.rho k ^ (-(1 / 2 : ℝ)) * T.pl.rho k ^
          (1 / 2 : ℝ) := by rw [mul_assoc, hρhalf]; ring
      _ ≤ p.psi0 * T.pl.rho k ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hψk h0
      _ = T.pl.rho k ^ (1 / 2 : ℝ) * p.psi0 := mul_comm _ _
  set x : ℝ := N ^ (-β) * T.pl.Aflat (k + 1) with hxdef
  have hx0 : 0 ≤ x := by rw [hxdef]; exact mul_nonneg (Real.rpow_nonneg hNpos.le _) hAk1pos.le
  have hNβ : 0 < N ^ β := Real.rpow_pos_of_pos hNpos _
  have hxle : x ≤ T.pl.rho k ^ (2 / 3 : ℝ) := by
    rw [hxdef]
    have h1 : N ^ (-β) * T.pl.Aflat (k + 1) ≤ 364.8 / p.psi0 := by
      rw [Real.rpow_neg hNpos.le, inv_mul_le_iff₀ hNβ]
      calc T.pl.Aflat (k + 1) ≤ 364.8 * N ^ β / p.psi0 := hAnew
        _ = N ^ β * (364.8 / p.psi0) := by ring
    have h2 : 364.8 / p.psi0 = 364.8 * (1 / p.psi0) := by ring
    rw [h2] at h1
    have h0 := Real.rpow_nonneg hρkpos.le (1 / 2 : ℝ)
    have hsix : (13.22 : ℝ) ≤ T.pl.rho k ^ (1 / 6 : ℝ) := by
      have h6 : ((13.22 : ℝ) ^ (6 : ℕ)) ^ ((6 : ℕ) : ℝ)⁻¹ = 13.22 :=
        Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
      have hle : (13.22 : ℝ) ^ (6 : ℕ) ≤ T.pl.rho k := le_trans (by norm_num) hρk
      have := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ ((6 : ℕ) : ℝ)⁻¹)
      rw [h6] at this
      have hexp : (((6 : ℕ) : ℝ)⁻¹ : ℝ) = 1 / 6 := by norm_num
      rw [hexp] at this
      exact this
    calc N ^ (-β) * T.pl.Aflat (k + 1) ≤ 364.8 * (1 / p.psi0) := h1
      _ ≤ 364.8 * (T.pl.rho k ^ (1 / 2 : ℝ) / 27.6) := mul_le_mul_of_nonneg_left hinvψ (by norm_num)
      _ ≤ 13.22 * T.pl.rho k ^ (1 / 2 : ℝ) := by
        calc
          364.8 * (T.pl.rho k ^ (1 / 2 : ℝ) / 27.6) =
              (364.8 / 27.6) * T.pl.rho k ^ (1 / 2 : ℝ) := by ring
          _ ≤ 13.22 * T.pl.rho k ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (by norm_num) h0
      _ ≤ T.pl.rho k ^ (1 / 6 : ℝ) * T.pl.rho k ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hsix h0
      _ = T.pl.rho k ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hρkpos]; norm_num
  have hx32 : x ^ (3 / 2 : ℝ) ≤ T.pl.Aflat k := by
    have h1 : x ^ (3 / 2 : ℝ) ≤ (T.pl.rho k ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hx0 hxle (by norm_num)
    have h2 : (T.pl.rho k ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = T.pl.rho k := by cas
    rw [h2] at h1
    exact h1.trans hAk_ge
  have hlhs : N ^ (-(3 / 2 * β)) * Real.sqrt (T.pl.Aflat (k + 1)) =
      x ^ (3 / 2 : ℝ) / T.pl.Aflat (k + 1) := by
    rw [hxdef, Real.mul_rpow (Real.rpow_nonneg hNpos.le _) hAk1pos.le, ← Real.rpow_mul hNpos.le,
      show -β * (3 / 2 : ℝ) = -(3 / 2 * β) by ring, Real.sqrt_eq_rpow,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hAk1pos, Real.rpow_one]
    field_simp
  rw [hNk, hlhs]
  have hstep : x ^ (3 / 2 : ℝ) / T.pl.Aflat (k + 1) ≤ 1 / T.pl.rho (k + 1) := by
    rw [hrho1, one_div, inv_div]
    exact div_le_div_of_nonneg_right hx32 hAk1pos.le
  refine hstep.trans ?_
  have hρinv : T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ)) * T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ)) =
      1 / T.pl.rho (k + 1) := by
    rw [← Real.rpow_add hρ1pos, show (-(1 / 2 : ℝ)) + -(1 / 2) = -1 by norm_num,
        Real.rpow_neg_one, one_div]
  have h0 : 0 ≤ T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hρ1pos.le _
  calc 1 / T.pl.rho (k + 1) = T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ)) * T.pl.rho (k + 1) ^
        (-(1 / 2 : ℝ)) := hρinv.symm
    _ ≤ (52.8 * T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ))) *
        (52.8 * T.pl.rho (k + 1) ^ (-(1 / 2 : ℝ))) := by nlinarith [mul_nonneg h0 h0]
    _ ≤ T.pl.psi0 (k + 2) * T.pl.psi0 (k + 2) := mul_le_mul hψ2 hψ2 (by positivity) hψ2pos.le
    _ = T.pl.psi0 (k + 2) ^ 2 := by ring

/-- `N_m^(-3β/2) sqrt A_m ≤ C ψ₀(m + 1)²` for all `m ≥ 1`. -/
theorem Snd_scale4_ring_aux_size {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {b : RingBaseParams g}
    (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m, 1 ≤ m →
      T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)) * Real.sqrt (T.pl.Aflat m) ≤
        C * T.pl.psi0 (m + 1) ^ 2 := by
  have hpos := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).pos
  set v : ℕ → ℝ := fun m ↦ T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)) * Real.sqrt (T.pl.Aflat m) /
      T.pl.psi0 (m + 1) ^ 2 with hv
  refine ⟨max 1 (max (v 1) (v 2)), le_max_left _ _, fun m hm ↦ ?_⟩
  have hψ : 0 < T.pl.psi0 (m + 1) := (hpos m).1
  have hself : T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)) * Real.sqrt (T.pl.Aflat m) =
      v m * T.pl.psi0 (m + 1) ^ 2 := by
    simp only [hv]; field_simp
  rcases Nat.lt_or_ge m 3 with h3 | h3
  · interval_cases m
    · rw [hself]; exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
          (by positivity)
    · rw [hself]; exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
          (by positivity)
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h := Snd_scale4_ring_aux_size3 NStar Cr Cg K hK χ₀ hχ η T hT k (by omega)
    calc T.pl.N (k + 1) ^ (-(3 / 2 * (T.pl.P (k + 1)).β)) * Real.sqrt (T.pl.Aflat (k + 1)) ≤
          T.pl.psi0 (k + 2) ^ 2 := h
      _ = 1 * T.pl.psi0 (k + 1 + 1) ^ 2 := by ring_nf
      _ ≤ max 1 (max (v 1) (v 2)) * T.pl.psi0 (k + 1 + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Room in the frequencies: `N_(m-1) ≤ N_m^(β/4)` and the envelope factors fit under
`N_m^(-3β/2)`. -/
theorem Snd_scale4_ring_aux_room {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {b : RingBaseParams g}
    (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (m : ℕ) (hm : 1 ≤ m) :
    Real.exp 1 ≤ T.pl.N m ∧ 1 ≤ T.pl.N (m - 1) ∧
    T.pl.N (m - 1) ≤ Real.log (T.pl.N m) ^ Cg (T.pl.P m).β ∧
    (T.pl.P m).gauge (Cg (T.pl.P m).β) ≤ T.pl.N m ^ ((T.pl.P m).β / 4) ∧
    T.pl.N (m - 1) ≤ T.pl.N m ^ ((T.pl.P m).β / 4) ∧
    (∀ j ≤ Tower.m0β (T.pl.P m).β, envU Cg T j m ^ (Tower.m0β (T.pl.P m).β + 1) * T.pl.N m ^
      (-(13 / 8 * (T.pl.P m).β)) ≤
      T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β))) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hIm : T.pl.t m ∈ T.pl.I m := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  obtain ⟨-, -, hst, -, -⟩ := hT.older m hm (T.pl.t m) hIm m hm le_rfl
  obtain ⟨R, -, -, Kc, hH, -, -⟩ := hst
  have hG := hH.gauge
  have hβ : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  have hNm : T.pl.N m = (T.pl.P m).N := by simp [TowerData.N, show m ≠ 0 by omega]
  have hNe : Real.exp 1 ≤ T.pl.N m := by rw [hNm]; exact hG.N_ge
  have hlog1 : 1 ≤ Real.log (T.pl.N m) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hNp1 : 1 ≤ T.pl.N (m - 1) := hG.Nprev.1
  have hNpg : T.pl.N (m - 1) ≤ Real.log (T.pl.N m) ^ Cg (T.pl.P m).β := by
    have h := hG.Nprev.2
    unfold LayerParams.gauge at h
    rw [← hNm] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hlog1 (hCrle _ hβ (T.pl.P m).β_le))
  have hthr : SolutionConstruction.NthrReg Pr Cg (T.pl.P m).β ≤ T.pl.N m :=
    (hNreg _ hβ).trans (hT.thresholds m hm)
  obtain ⟨hroom, hgauge⟩ := SolutionConstruction.nthrReg_spec Pr Cg (T.pl.P m).β (T.pl.N m) hβ hthr
  have hP : (T.pl.P m).gauge (Cg (T.pl.P m).β) ≤ T.pl.N m ^ ((T.pl.P m).β / 4) := by
    unfold LayerParams.gauge; rw [← hNm]; exact hgauge
  refine ⟨hNe, hNp1, hNpg, hP, hNpg.trans hgauge, fun j hj ↦ ?_⟩
  have h := hroom (T.pl.N (m - 1)) hNp1 hNpg j hj
  unfold envU
  exact h

/-- Powers of the envelope factors up to `n + 1` are at most `U N_m^(β/8)`. -/
theorem Snd_scale4_ring_aux_unit {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {b : RingBaseParams g}
    (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (n : ℕ) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ m, 1 ≤ m → ∀ j ≤ n + 1, envU Cg T n m ^ j ≤
      U * T.pl.N m ^ ((T.pl.P m).β / 8) := by
  obtain ⟨l₀, hl₀⟩ := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).exceptional n
  set U : ℝ := 2 + ∑ m ∈ Finset.range l₀, ∑ j ∈ Finset.range (n + 2), |envU Cg T n m| ^ j with hUdef
  have hS0 : 0 ≤ ∑ m ∈ Finset.range l₀, ∑ j ∈ Finset.range (n + 2), |envU Cg T n m| ^ j :=
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun j _ ↦ pow_nonneg (abs_nonneg _) _
  have hU1 : 1 ≤ U := by rw [hUdef]; linarith
  refine ⟨U, hU1, fun m hm j hj ↦ ?_⟩
  obtain ⟨hNe, hNp1, _, -, -, hroom⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  have hβ : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  have hN1 : 1 ≤ T.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNpos : 0 < T.pl.N m := by linarith
  have hN8 : 1 ≤ T.pl.N m ^ ((T.pl.P m).β / 8) := Real.one_le_rpow hN1 (by positivity)
  have hlog0 : 0 ≤ Real.log (T.pl.N m) := Real.log_nonneg hN1
  have hun0 : 0 ≤ envU Cg T n m := by
    unfold envU
    have hK0 : 0 ≤ Layer.Kreg n (T.pl.P m).β := by unfold Layer.Kreg; positivity
    exact mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg hlog0 _)) (pow_nonneg (by linarith) 3)
  by_cases hml : l₀ ≤ m
  · have hnm : n ≤ Tower.m0β (T.pl.P m).β := hl₀ m hml
    have hr := hroom n hnm
    have hX : 0 < T.pl.N m ^ (13 / 8 * (T.pl.P m).β) := Real.rpow_pos_of_pos hNpos _
    have hpow : envU Cg T n m ^ (Tower.m0β (T.pl.P m).β + 1) ≤ T.pl.N m ^ ((T.pl.P m).β / 8) := by
      have h1 := mul_le_mul_of_nonneg_right hr hX.le
      rw [mul_assoc, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos] at h1
      have e1 : -(13 / 8 * (T.pl.P m).β) + 13 / 8 * (T.pl.P m).β = 0 := by ring
      have e2 : -(3 / 2 * (T.pl.P m).β) + 13 / 8 * (T.pl.P m).β = (T.pl.P m).β / 8 := by ring
      rw [e1, Real.rpow_zero, mul_one, e2] at h1
      exact h1
    have hjm : j ≤ Tower.m0β (T.pl.P m).β + 1 := by omega
    calc envU Cg T n m ^ j ≤ 1 + envU Cg T n m ^ (Tower.m0β (T.pl.P m).β + 1) :=
          fan_err_rows_aux_pow_le _ hun0 j _ hjm
      _ ≤ T.pl.N m ^ ((T.pl.P m).β / 8) + T.pl.N m ^ ((T.pl.P m).β / 8) := add_le_add hN8 hpow
      _ = 2 * T.pl.N m ^ ((T.pl.P m).β / 8) := by ring
      _ ≤ U * T.pl.N m ^ ((T.pl.P m).β / 8) :=
        mul_le_mul_of_nonneg_right (by rw [hUdef]; linarith) (by positivity)
  · push Not at hml
    have hmem : m ∈ Finset.range l₀ := Finset.mem_range.mpr hml
    have hjmem : j ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
    have h1 : |envU Cg T n m| ^ j ≤ ∑ j' ∈ Finset.range (n + 2), |envU Cg T n m| ^ j' :=
      Finset.single_le_sum (f := fun j' ↦ |envU Cg T n m| ^ j') (fun j' _ ↦
        pow_nonneg (abs_nonneg _) _) hjmem
    have h2 : ∑ j' ∈ Finset.range (n + 2), |envU Cg T n m| ^ j' ≤
        ∑ m' ∈ Finset.range l₀, ∑ j' ∈ Finset.range (n + 2), |envU Cg T n m'| ^ j' :=
      Finset.single_le_sum (f := fun m' ↦ ∑ j' ∈ Finset.range (n + 2), |envU Cg T n m'| ^ j')
        (fun m' _ ↦ Finset.sum_nonneg fun j' _ ↦ pow_nonneg (abs_nonneg _) _) hmem
    calc envU Cg T n m ^ j = |envU Cg T n m| ^ j := by rw [abs_of_nonneg hun0]
      _ ≤ U := by rw [hUdef]; linarith
      _ = U * 1 := (mul_one U).symm
      _ ≤ U * T.pl.N m ^ ((T.pl.P m).β / 8) := mul_le_mul_of_nonneg_left hN8 (by linarith)

/-- A composition whose outer function is flat to order `i` at the image point is flat to order
`i`. -/
private theorem fanBridge_layer_cut_aux_flat_comp {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G} {f : E → F} {s : Set E} {t : Set F}
    {x : E} {n : ℕ∞}
    (hg : ContDiffWithinAt ℝ n g t (f x)) (hf : ContDiffWithinAt ℝ n f s x) (ht : UniqueDiffOn ℝ t)
    (hs : UniqueDiffOn ℝ s)
    (hx : x ∈ s) (hst : MapsTo f s t) {i : ℕ} (hi : (i : ℕ∞) ≤ n)
    (hzero : ∀ m ≤ i, iteratedFDerivWithin ℝ m g t (f x) = 0) :
    iteratedFDerivWithin ℝ i (g ∘ f) s x = 0 := by
  rw [iteratedFDerivWithin_comp hg hf ht hs hx hst (by exact_mod_cast hi)]
  unfold FormalMultilinearSeries.taylorComp
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  ext v
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  have : ftaylorSeriesWithin ℝ g t (f x) c.length = 0 := hzero _ c.length_le
  rw [this]; rfl

/-- Shifting a family switched on at time `a` by a smooth path keeps it smooth. -/
private theorem fanBridge_layer_cut_aux_cut_shift (a b : ℝ) (hab : a < b)
    (G : ℝ → R2 → ℝ) (s : ℝ → R2)
    (hGc : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if a ≤ z.1 then G z.1 z.2 else 0) (Iic b ×ˢ univ))
    (hs : ContDiffOn ℝ ∞ s (Icc a b)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if a ≤ z.1 then G z.1 (z.2 - s z.1) else 0)
      (Iic b ×ˢ univ) := by
  set Gc : ℝ × R2 → ℝ := fun z ↦ if a ≤ z.1 then G z.1 z.2 else 0 with hGcdef
  set Fc : ℝ × R2 → ℝ := fun z ↦ if a ≤ z.1 then G z.1 (z.2 - s z.1) else 0
  have hS : UniqueDiffOn ℝ (Iic b ×ˢ (univ : Set R2)) := (uniqueDiffOn_Iic b).prod uniqueDiffOn_univ
  have hS2 : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set R2)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hsub2 : Icc a b ×ˢ (univ : Set R2) ⊆ Iic b ×ˢ univ := prod_mono Icc_subset_Iic_self le_rfl
  have hsub1 : Iio a ×ˢ (univ : Set R2) ⊆ Iic b ×ˢ univ :=
    prod_mono (fun t (ht : t < a) ↦ (le_of_lt ht).trans hab.le) le_rfl
  have hjetG : ∀ (k : ℕ) (y : R2), iteratedFDerivWithin ℝ k Gc (Iic b ×ˢ univ) (a, y) = 0 := by
    intro k y
    have hcont : ContinuousOn (iteratedFDerivWithin ℝ k Gc (Iic b ×ˢ univ)) (Iic b ×ˢ univ) :=
      hGc.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hS
    have hzero : ∀ z ∈ Iio a ×ˢ (univ : Set R2),
        iteratedFDerivWithin ℝ k Gc (Iic b ×ˢ univ) z = 0 := by
      intro z hz
      have hlt : z.1 < a := hz.1
      have hev : Gc =ᶠ[𝓝[Iic b ×ˢ univ] z] fun _ ↦ 0 := by
        have : ∀ᶠ w in 𝓝 z, w.1 < a := (continuous_fst.tendsto z).eventually (Iio_mem_nhds hlt)
        exact mem_nhdsWithin_of_mem_nhds (this.mono fun w hw ↦ by grind)
      rw [hev.iteratedFDerivWithin_eq
          (by show Gc z = 0; simp only [hGcdef, ite_eq_right (not_le.mpr hlt)]),
        iteratedFDerivWithin_fun_zero]
    have hmem : (a, y) ∈ Iic b ×ˢ (univ : Set R2) :=
      mk_mem_prod (show a ≤ b from hab.le) (mem_univ _)
    have hcw : ContinuousWithinAt (iteratedFDerivWithin ℝ k Gc (Iic b ×ˢ univ))
        (Iio a ×ˢ univ) (a, y) :=
      (hcont (a, y) hmem).mono hsub1
    have hne : (𝓝[Iio a ×ˢ (univ : Set R2)] (a, y)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_prod_eq, closure_Iio, closure_univ]
      exact ⟨self_mem_Iic, mem_univ _⟩
    have h1 : Tendsto (iteratedFDerivWithin ℝ k Gc (Iic b ×ˢ univ))
        (𝓝[Iio a ×ˢ univ] (a, y)) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (hzero z hz).symm)
    exact tendsto_nhds_unique hcw.tendsto h1
  have hGa : ∀ y, G a y = 0 := fun y ↦ by
    have h0 := congrArg (fun φ : (ℝ × R2) [×0]→L[ℝ] ℝ ↦ φ Fin.elim0) (hjetG 0 y)
    simp only [iteratedFDerivWithin_zero_apply, zero_apply] at h0
    simpa [hGcdef] using h0
  have hjetG2 : ∀ (k : ℕ) (w : R2), iteratedFDerivWithin ℝ k Gc (Icc a b ×ˢ univ) (a, w) =
      0 := fun k w ↦ by
    rw [iteratedFDerivWithin_subset hsub2 hS2 hS (hGc.of_le (by exact_mod_cast le_top))
      (mk_mem_prod ⟨le_rfl, hab.le⟩ (mem_univ _))]
    exact hjetG k w
  set Ψ : ℝ × R2 → ℝ × R2 := fun z ↦ (z.1, z.2 - s z.1)
  have hΨ : ContDiffOn ℝ ∞ Ψ (Icc a b ×ˢ univ) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.sub (hs.comp contDiffOn_fst fun z hz ↦ hz.1))
  have hΨmaps : MapsTo Ψ (Icc a b ×ˢ univ) (Icc a b ×ˢ univ) := fun z hz ↦ ⟨hz.1, mem_univ _⟩
  have hFeq : EqOn Fc (Gc ∘ Ψ) (Icc a b ×ˢ univ) := fun z _ ↦ by rfl
  have h2 : ContDiffOn ℝ ∞ Fc (Icc a b ×ˢ univ) := ((hGc.mono hsub2).comp hΨ hΨmaps).congr hFeq
  have hF0 : EqOn Fc (fun _ ↦ 0) (Iic a ×ˢ univ) := fun z hz ↦ by grind
  have h1 : ContDiffOn ℝ ∞ Fc (Iic a ×ˢ univ) := contDiffOn_const.congr hF0
  have hjet : ∀ (k : ℕ) (x : R2), iteratedFDerivWithin ℝ k Fc (Iic a ×ˢ univ) (a, x) =
      iteratedFDerivWithin ℝ k Fc (Icc a b ×ˢ univ) (a, x) := by
    intro k x
    have hxa1 : (a, x) ∈ Iic a ×ˢ (univ : Set R2) := mk_mem_prod self_mem_Iic (mem_univ _)
    have hxa2 : (a, x) ∈ Icc a b ×ˢ (univ : Set R2) := mk_mem_prod ⟨le_rfl, hab.le⟩ (mem_univ _)
    rw [iteratedFDerivWithin_congr hF0 hxa1, iteratedFDerivWithin_fun_zero,
      iteratedFDerivWithin_congr hFeq hxa2]
    symm
    refine fanBridge_layer_cut_aux_flat_comp (n := (⊤ : ℕ∞)) ((hGc.mono hsub2) _ (hΨmaps hxa2))
        (hΨ _ hxa2) hS2 hS2 hxa2 hΨmaps le_top
      (fun m _ ↦ ?_)
    exact hjetG2 m (x - s a)
  exact Kit.contDiffOn_of_matching_jets a b hab Fc h1 h2 hjet

/-- A family smooth on a half-plane times a cutoff vanishing near its edge is smooth on the whole
plane. -/
private theorem fanBridge_layer_cut_aux_cutoff (a b r ρ₂ : ℝ) (h12 : -r < ρ₂) (V : ℝ × R2 → ℝ)
    (hV : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if a ≤ z.1 then V z else 0)
      (Iic b ×ˢ Ring3D.halfPlane r))
    (χ : R2 → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ x : R2, x 1 ≤ ρ₂ → χ x = 0) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if a ≤ z.1 then χ z.2 * V z else 0) (Iic b ×ˢ univ) := by
  apply contDiffOn_of_locally_contDiffOn
  intro z _
  by_cases hz2 : -r < z.2 1
  · refine ⟨univ ×ˢ Ring3D.halfPlane r, isOpen_univ.prod (isOpen_lt continuous_const (by fun_prop)),
      mk_mem_prod (mem_univ _) (by exact hz2), ?_⟩
    have hsub : (Iic b ×ˢ (univ : Set R2)) ∩ univ ×ˢ Ring3D.halfPlane r ⊆
        Iic b ×ˢ Ring3D.halfPlane r := by
      grind
    have hχS : ContDiffOn ℝ ∞ (fun w : ℝ × R2 ↦ χ w.2) ((Iic b ×ˢ (univ : Set R2)) ∩
        univ ×ˢ Ring3D.halfPlane r) :=
      hχ.comp_contDiffOn contDiffOn_snd
    refine (hχS.mul (hV.mono hsub)).congr fun w _ ↦ ?_
    change (if a ≤ w.1 then χ w.2 * V w else 0) = χ w.2 * (if a ≤ w.1 then V w else 0)
    split_ifs <;> simp
  · push Not at hz2
    refine ⟨univ ×ˢ {x : R2 | x 1 < ρ₂},
        isOpen_univ.prod (isOpen_lt (by fun_prop) continuous_const),
      mk_mem_prod (mem_univ _) (by change z.2 1 < ρ₂; linarith), ?_⟩
    refine (contDiffOn_const (c := (0 : ℝ))).congr fun w hw ↦ ?_
    obtain ⟨-, -, hw2⟩ := hw
    show (if a ≤ w.1 then χ w.2 * V w else 0) = (0 : ℝ)
    rw [hχ0 _ (le_of_lt hw2)]; split_ifs <;> simp

/-- The vorticity and velocity of layer `l`, switched on at its entry time, are jointly smooth in
time and space up to `t_(k₂)`, the velocity on the half-plane at distance more than `r₀ / 4` from
the axis. -/
theorem fanBridge_layer_cut (NStar Cr Cg : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNcutR : ∀ β : ℝ, 0 < β →
      Classical.choose (Layer.layer_cut_jointSmooth_ring g K hK Pr β (Cr β) χ₀ hχ) ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (l : ℕ) (hl : 1 ≤ l) (k₂ : ℕ) (hk₂ : 2 ≤ k₂) (hlk : l ≤ k₂) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn l ≤ z.1 then T.pl.θL l z.1 z.2 else 0)
      (Iic (T.pl.t k₂) ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn l ≤ z.1 then T.pl.omL l z.1 z.2 else 0)
      (Iic (T.pl.t k₂) ×ˢ univ) ∧
    ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      if T.pl.tIn l ≤ z.1 then T.pl.uL l z.1 z.2 c else 0)
      (Iic (T.pl.t k₂) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
  have hRl := (hT.state l hl).1
  have hRk := (hT.state (k₂ + 1) (by omega)).1
  have hKle : T.pl.t k₂ ≤ T.pl.t (k₂ + 1) :=
    hRk.t_mono.monotoneOn (show k₂ ∈ {i | i ≤ k₂ + 1} by simp) (show k₂ + 1 ∈
      {i | i ≤ k₂ + 1} by simp) (by omega)
  have hI : T.pl.t (k₂ + 1) ∈ T.pl.I k₂ := ⟨hKle, le_rfl⟩
  have hsubK : Iic (T.pl.t k₂) ×ˢ (univ : Set R2) ⊆ Iic (T.pl.t (k₂ + 1)) ×ˢ univ :=
    prod_mono (Iic_subset_Iic.mpr hKle) le_rfl
  have hsubKV : Iic (T.pl.t k₂) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ⊆
      Iic (T.pl.t (k₂ + 1)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) :=
    prod_mono (Iic_subset_Iic.mpr hKle) le_rfl
  have htIn : T.pl.tIn l < T.pl.t (k₂ + 1) := by
    change T.pl.t (l - 1) < T.pl.t (k₂ + 1)
    exact hRk.t_mono (show l - 1 ∈ {i | i ≤ k₂ + 1} by simp; omega) (show k₂ + 1 ∈
        {i | i ≤ k₂ + 1} by simp) (by omega)
  have htIn0 : 0 ≤ T.pl.tIn l := by
    change 0 ≤ T.pl.t (l - 1)
    rw [← hRl.t_zero]; exact hRl.t_mono.monotoneOn (by simp) (by simp) (by omega)
  obtain ⟨hIL, -, hst, -, -⟩ := hT.older k₂ (by omega) (T.pl.t (k₂ + 1)) hI l hl hlk
  obtain ⟨Rb, hRbkin, hA2, Ks, hH2, -, -⟩ := hst
  obtain ⟨hD, hrun⟩ := hT.run k₂ (by omega)
  have hreal := hrun.kin_realised l hl (by omega)
  change T.RealisedAtRing K χ₀ l (T.pl.t (k₂ + 1)) at hreal
  obtain ⟨R, hRkin, hθ, hω, hu, -⟩ := hreal
  have hc := Tower.layerR_congr_of_isKinOnRing K T l (T.pl.t (k₂ + 1)) (T.pl.N (l - 1)) χ₀ R
      Rb hRkin hRbkin
  obtain ⟨hfG, hfO⟩ := hΘ.flat k₂ l hl hlk Rb hRbkin
  obtain ⟨hβpos, hβle, -⟩ := hRl.beta_dyadic l l hl le_rfl le_rfl
  have hNl : T.pl.N l = (T.pl.P l).N := by simp [Tower.TowerData.N]; omega
  have hNc :
      Classical.choose (Layer.layer_cut_jointSmooth_ring g K hK Pr (T.pl.P l).β
        (Cr (T.pl.P l).β) χ₀ hχ)
      ≤ (T.pl.P l).N := ((hNcutR _ hβpos).trans (hT.thresholds l hl)).trans (le_of_eq hNl)
  obtain ⟨hGc, hOc, hVc, -⟩ := Classical.choose_spec
    (Layer.layer_cut_jointSmooth_ring g K hK Pr (T.pl.P l).β (Cr (T.pl.P l).β) χ₀ hχ)
      (T.pl.P l) rfl hNc Rb Ks
    (T.pl.N (l - 1)) hH2 hA2 hfG hfO
  have hxc : ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k₂ + 1))) := hRk.xc_smooth
  have hnodeC : ContDiffOn ℝ ∞ (T.node l) (Icc (T.pl.tIn l) (T.pl.t (k₂ + 1))) := by
    refine hH2.wf.smoothxc.congr fun τ hτ ↦ ?_
    have hτ' : T.pl.tIn l ≤ τ ∧ τ ≤ T.pl.t (k₂ + 1) := hτ
    change T.node l τ = T.node l (max (min τ (T.pl.t (k₂ + 1))) (T.pl.tIn l)) +
        (τ - max (min τ (T.pl.t (k₂ + 1))) (T.pl.tIn l)) •
      derivWithin (T.node l) (Icc (T.pl.tIn l) (T.pl.t (k₂ + 1)))
        (max (min τ (T.pl.t (k₂ + 1))) (T.pl.tIn l))
    rw [min_eq_left hτ'.2, max_eq_left hτ'.1]; simp
  have hs : ContDiffOn ℝ ∞ (T.nodeRel l) (Icc (T.pl.tIn l) (T.pl.t (k₂ + 1))) := by
    change ContDiffOn ℝ ∞ (fun t ↦ T.node l t - T.xc t) _
    exact hnodeC.sub (hxc.mono (Icc_subset_Icc_left htIn0))
  have hΓ := fanBridge_layer_cut_aux_cut_shift (T.pl.tIn l) (T.pl.t (k₂ + 1)) htIn
    (Layer.gamLayer Pr (T.pl.P l) Rb (T.pl.N (l - 1))) (T.nodeRel l) hGc hs
  have hΩ := fanBridge_layer_cut_aux_cut_shift (T.pl.tIn l) (T.pl.t (k₂ + 1)) htIn
    (Layer.omegaLayerR Pr (T.pl.P l) Rb (T.pl.N (l - 1)) χ₀) (T.nodeRel l) hOc hs
  refine ⟨(hΓ.congr fun z hz ↦ ?_).mono hsubK, (hΩ.congr fun z hz ↦ ?_).mono hsubK, fun c ↦ ?_⟩
  · show (if T.pl.tIn l ≤ z.1 then T.pl.θL l z.1 z.2 else 0) =
      (if T.pl.tIn l ≤ z.1 then
        Layer.gamLayer Pr (T.pl.P l) Rb (T.pl.N (l - 1)) z.1 (z.2 - T.nodeRel l z.1) else 0)
    split_ifs with h
    · rw [hθ z.1 ⟨h, hz.1⟩ z.2, (hc z.1 ⟨h, hz.1⟩ _).1]
    · rfl
  · show (if T.pl.tIn l ≤ z.1 then T.pl.omL l z.1 z.2 else 0) =
      (if T.pl.tIn l ≤ z.1 then
        Layer.omegaLayerR Pr (T.pl.P l) Rb (T.pl.N (l - 1)) χ₀ z.1 (z.2 - T.nodeRel l z.1) else 0)
    split_ifs with h
    · rw [hω z.1 ⟨h, hz.1⟩ z.2, (hc z.1 ⟨h, hz.1⟩ _).2.1]
    · rfl
  · have hr₀ := g.r₀_pos
    have hNpos : 0 < T.pl.N l := by rw [hNl]; exact Real.exp_pos _
    have hdist : ∀ u ∈ Icc (T.pl.tIn l) (T.pl.t (k₂ + 1)), ‖T.nodeRel l u‖ ≤ g.r₀ / 16 := by
      intro u hu
      have hd := hIL.Lnode.dist u hu
      have hNR := (hNring _ hβpos hβle).trans ((hT.thresholds l hl).trans (le_of_eq hNl))
      rw [← hNl] at hNR
      obtain ⟨-, hAbs⟩ := Tower.nstarRing_spec thr4 Cg Kc (T.pl.P l).β (T.pl.N l) hβpos hβle
          (hCg _ hβpos) hNR
      have h9 := hAbs.abs9_dtot
      have h14 := hAbs.abs14
      have hP : T.gaugeL Cg l = Tower.gaugeP (Cg (T.pl.P l).β) (T.pl.N l) := by
        simp [Tower.TowerData.gaugeL, Layer.LayerParams.gauge, Tower.gaugeP, hNl]
      have hbL : T.betaL l = (T.pl.P l).β := rfl
      rw [hP, hbL] at hd
      have hlog1β : 0 ≤ Real.log (1 / (T.pl.P l).β) :=
        Real.log_nonneg (by rw [le_div_iff₀ hβpos]; linarith)
      have hlogN : (6400 : ℝ) ≤ Real.log (T.pl.N l) := by
        have h1 : 80 ≤ (T.pl.P l).β * Real.log (T.pl.N l) := by linarith
        by_contra hneg
        push Not at hneg
        have : (T.pl.P l).β * Real.log (T.pl.N l) < 1 / 80 * 6400 := by
          rcases lt_or_ge (Real.log (T.pl.N l)) 0 with _ | _
          · nlinarith
          · nlinarith
        linarith
      have hN16 : (16 : ℝ) ≤ T.pl.N l := by
        have := Real.add_one_le_exp (Real.log (T.pl.N l))
        rw [Real.exp_log hNpos] at this; linarith
      have hsplit : T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) =
          (T.pl.N l)⁻¹ * T.pl.N l ^ (-1 + 2 * (T.pl.P l).β) := by
        rw [show (-2 + 2 * (T.pl.P l).β) = -1 + (-1 + 2 * (T.pl.P l).β) by ring,
            Real.rpow_add hNpos, Real.rpow_neg_one]
      have hinv : (T.pl.N l)⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) hN16
      calc ‖T.nodeRel l u‖ ≤ T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * Tower.gaugeP (Cg (T.pl.P l).β)
            (T.pl.N l) := hd
        _ = (T.pl.N l)⁻¹ * (T.pl.N l ^ (-1 + 2 * (T.pl.P l).β) *
            Tower.gaugeP (Cg (T.pl.P l).β) (T.pl.N l)) := by
          grind
        _ ≤ (T.pl.N l)⁻¹ * g.r₀ :=
          mul_le_mul_of_nonneg_left (h9.trans (le_of_eq hKc.1)) (inv_nonneg.mpr hNpos.le)
        _ ≤ 16⁻¹ * g.r₀ := mul_le_mul_of_nonneg_right hinv hr₀.le
        _ = g.r₀ / 16 := by ring
    obtain ⟨χ, hχdef⟩ : ∃ χ : R2 → ℝ, χ = fun x ↦
        Real.smoothTransition ((x 1 + 27 * g.r₀ / 32) / (g.r₀ / 32)) := ⟨_, rfl⟩
    have hχs : ContDiff ℝ ∞ χ := by
      rw [hχdef]
      exact Real.smoothTransition.contDiff.comp
        ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff).add
          contDiff_const).div_const _)
    have hχ1 : ∀ x : R2, -(13 * g.r₀ / 16) ≤ x 1 → χ x = 1 := fun x hx ↦ by
      rw [hχdef]
      exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith)
    have hχ0 : ∀ x : R2, x 1 ≤ -(27 * g.r₀ / 32) → χ x = 0 := fun x hx ↦ by
      rw [hχdef]
      exact Real.smoothTransition.zero_of_nonpos (by rw [div_le_iff₀ (by positivity)]; linarith)
    have hVloc := fanBridge_layer_cut_aux_cutoff (T.pl.tIn l) (T.pl.t (k₂ + 1)) (7 * g.r₀ / 8)
        (-(27 * g.r₀ / 32)) (by linarith)
      (fun z : ℝ × R2 ↦ Layer.vLayer K Pr (T.pl.P l) Rb (T.pl.N (l - 1)) χ₀ z.1 z.2 c)
        (hVc c) χ hχs hχ0
    have hVglue := fanBridge_layer_cut_aux_cut_shift (T.pl.tIn l) (T.pl.t (k₂ + 1)) htIn
      (fun t x ↦ χ x * Layer.vLayer K Pr (T.pl.P l) Rb (T.pl.N (l - 1)) χ₀ t x c)
        (T.nodeRel l) hVloc hs
    refine ((hVglue.mono (prod_mono le_rfl (subset_univ _))).congr fun z hz ↦ ?_).mono hsubKV
    obtain ⟨hz1, hz2⟩ := hz
    have hz2' : -(3 * g.r₀ / 4) < z.2 1 := hz2
    change (if T.pl.tIn l ≤ z.1 then T.pl.uL l z.1 z.2 c else 0) =
      (if T.pl.tIn l ≤ z.1 then
        χ (z.2 - T.nodeRel l z.1) * Layer.vLayer K Pr (T.pl.P l) Rb (T.pl.N (l - 1)) χ₀ z.1
            (z.2 - T.nodeRel l z.1) c else 0)
    split_ifs with h
    · have hd := hdist z.1 ⟨h, hz1⟩
      have hcomp : -(13 * g.r₀ / 16) ≤ (z.2 - T.nodeRel l z.1) 1 := by
        have h1 : |(T.nodeRel l z.1) 1| ≤ ‖T.nodeRel l z.1‖ := by
          have := PiLp.norm_apply_le (T.nodeRel l z.1) 1
          rwa [Real.norm_eq_abs] at this
        rw [PiLp.sub_apply]
        linarith [(abs_le.mp (h1.trans hd)).2]
      rw [hχ1 _ hcomp, one_mul, hu z.1 ⟨h, hz1⟩ z.2, (hc z.1 ⟨h, hz1⟩ _).2.2.1]
    · rfl

/-- The stage times of the ring tower are monotone. -/
theorem fanBridge_bg_coeff_smooth_s_cyl_8_aux_mono (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    Monotone T.pl.t := by
  intro a b hab
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  · exact ((hT.state (b + 1) (by omega)).1.t_mono
      (show a ≤ b + 1 by omega) (show b ≤ b + 1 by omega) h).le

/-- Every `ψ₀` of the ring tower is at most `1/100`. -/
theorem fanBridge_psi0_le_one (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (m : ℕ) : T.pl.psi0 (m + 1) ≤ 1 / 100 := by
  have h := (Tower.schedule_sizes_ring (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cg (m + 1)
    (hT.state (m + 1) (by omega))).1 (m + 1) (by omega) le_rfl
  linarith

end SolutionConstruction
end Ring
end EulerBlowup
