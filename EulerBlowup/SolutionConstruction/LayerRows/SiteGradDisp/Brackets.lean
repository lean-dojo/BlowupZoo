/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanErrors.StructGauge
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth

public import EulerBlowup.SolutionConstruction.LayerRows.SiteGradDisp.DisplacedSite

/-!
# Envelopes and bracket bounds for the fan bridge

The envelope bounds `θ_park ≤ N^β` and `ν θ_park ≤ sqrt κc N^β`
(`fanBridge_E_rows_s_unq_4_aux_envelopes`) and the domination of the lower layers by layer `l - 1`
(`fanBridge_E_rows_s_unq_4_aux_uniformize`) convert the displacement, older-layer and base terms
into the fan currency `ψ₀ varpiS` (`fanBridge_E_rows_s_unq_4_aux_currencyS5`,
`fanBridge_E_rows_s_unq_4_aux_currencyZU6`, `fanBridge_E_rows_s_unq_4_aux_currencyBaseD4`). The
bracket bounds then put the velocity gradient terms below `Cfin ψ₀ varpiS` and the swirl gradient
terms below `Cfin ψ₀² A_grad` (`fanBridge_E_rows_s_unq_4_aux_bracketBoundA25`,
`fanBridge_E_rows_s_unq_4_aux_bracketBoundAG25`).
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
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- `envU i ≤ envU l N_i^β` for `i ≤ l`. -/
private theorem fanBridge_E_rows_s_unq_4_aux_envU_older (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n i l : ℕ) (hi : 1 ≤ i) (hil : i ≤ l) :
    envU Cg T n i ≤ envU Cg T n l * T.pl.N i ^ (T.pl.P i).β := by
  have hl : 1 ≤ l := hi.trans hil
  obtain ⟨hβl0, hli, hβi1, -, -, -, hKreg, -⟩ :=
    junkRatio_eventually_ring_aux_beta NStar Cr Cg T hT i l hi hil
  obtain ⟨hR1, hRi, hEil, -, -, -⟩ :=
    timeReg_bgTimeData_ring_s_tr_1_aux_E NStar Cr Cg T hT n i l hi hil
  obtain ⟨hNei, -, -, hgi, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle i hi
  obtain ⟨hNel, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle l hl
  have hNmono := fanBridge_E_rows_s_unq_4_aux_Nmono NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle
  set Ni : ℝ := T.pl.N i
  set Nl : ℝ := T.pl.N l
  have hNi1 : 1 ≤ Ni := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNei
  have hNl1 : 1 ≤ Nl := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNel
  have hNipos : 0 < Ni := by linarith
  have hNlpos : 0 < Nl := by linarith
  have hLi1 : 1 ≤ Real.log Ni := by rw [Real.le_log_iff_exp_le hNipos]; exact hNei
  have hLl1 : 1 ≤ Real.log Nl := by rw [Real.le_log_iff_exp_le hNlpos]; exact hNel
  have hLipos : 0 < Real.log Ni := by linarith
  have hLil : Real.log Ni ≤ Real.log Nl := Real.log_le_log hNipos (hNmono i l hil)
  set Ei : ℝ := SolutionConstruction.EregS7 Pr Cg n (T.pl.P i).β
  set El : ℝ := SolutionConstruction.EregS7 Pr Cg n (T.pl.P l).β
  set ci : ℝ := Cg (T.pl.P i).β
  set cl : ℝ := Cg (T.pl.P l).β
  have hcl0 : 0 < cl := hcg _ hβl0
  have hEi0 : 0 ≤ Ei - 4 * ci := by linarith
  have hgi' : Real.log Ni ^ ci ≤ Ni ^ ((T.pl.P i).β / 4) := by
    have hNm : T.pl.N i = (T.pl.P i).N := by simp [TowerData.N, show i ≠ 0 by omega]
    have h := hgi; unfold LayerParams.gauge at h; rw [← hNm] at h; exact h
  have hg4 : Real.log Ni ^ (4 * ci) ≤ Ni ^ (T.pl.P i).β := by
    rw [show 4 * ci = ci * ((4 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_mul hLipos.le, Real.rpow_natCast]
    calc (Real.log Ni ^ ci) ^ 4 ≤
          (Ni ^ ((T.pl.P i).β / 4)) ^ 4 := pow_le_pow_left₀ (Real.rpow_nonneg hLipos.le _) hgi' 4
      _ = Ni ^ (T.pl.P i).β := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNipos.le]; ring_nf
  have hpoly : Real.log Ni ^ Ei ≤ Real.log Nl ^ El * Ni ^ (T.pl.P i).β := by
    have e1 : Real.log Ni ^ Ei = Real.log Ni ^ (Ei - 4 * ci) * Real.log Ni ^ (4 * ci) := by
      rw [← Real.rpow_add hLipos]; ring_nf
    rw [e1]
    have h1 : Real.log Ni ^ (Ei - 4 * ci) ≤ Real.log Nl ^ El :=
      calc Real.log Ni ^ (Ei - 4 * ci) ≤
            Real.log Nl ^ (Ei - 4 * ci) := Real.rpow_le_rpow hLipos.le hLil hEi0
        _ ≤ Real.log Nl ^ (El - 4 * cl) := Real.rpow_le_rpow_of_exponent_le hLl1 hEil
        _ ≤ Real.log Nl ^ El := Real.rpow_le_rpow_of_exponent_le hLl1 (by linarith)
    exact mul_le_mul h1 hg4 (Real.rpow_nonneg hLipos.le _) (Real.rpow_nonneg (by linarith) _)
  have hK' := hKreg n
  have hN3 : T.pl.N (i - 1) ^ 3 ≤ T.pl.N (l - 1) ^ 3 := by
    have h0 : 0 ≤ T.pl.N (i - 1) := by
      have := hNmono 0 (i - 1) (Nat.zero_le _)
      have h00 : 0 ≤ T.pl.N 0 := by
        have := hNmono 0 i (Nat.zero_le _); unfold TowerData.N; simp only [↓reduceIte, ge_iff_le];
            exact T.pl.base.N0_pos.le
      linarith
    exact pow_le_pow_left₀ h0 (hNmono (i - 1) (l - 1) (by omega)) 3
  have hKreg0 : 0 ≤ Layer.Kreg n (T.pl.P l).β := by unfold Layer.Kreg; positivity
  unfold envU
  calc Layer.Kreg n (T.pl.P i).β * Real.log Ni ^ Ei * T.pl.N (i - 1) ^ 3
      ≤ Layer.Kreg n (T.pl.P l).β * (Real.log Nl ^ El * Ni ^ (T.pl.P i).β) *
        T.pl.N (l - 1) ^ 3 := by
        exact mul_le_mul (mul_le_mul hK' hpoly (Real.rpow_nonneg hLipos.le _) hKreg0) hN3
            (pow_nonneg (by
          have := hNmono 0 (i - 1) (Nat.zero_le _)
          have h00 : 0 ≤ T.pl.N 0 := by
            unfold TowerData.N; simp only [↓reduceIte]; exact T.pl.base.N0_pos.le
          linarith) 3) (by positivity)
    _ = Layer.Kreg n (T.pl.P l).β * Real.log Nl ^ El * T.pl.N (l - 1) ^ 3 * Ni ^
        (T.pl.P i).β := by ring

/-- Envelope bounds: `θ_park ≤ N^β` and `ν θ_park ≤ sqrt κc N^β`. -/
private theorem fanBridge_E_rows_s_unq_4_aux_envelopes (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (k i : ℕ) (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    0 ≤ (T.pl.P i).thetaPark ∧ (T.pl.P i).thetaPark ≤ 1 * T.pl.N i ^ (T.pl.P i).β ∧
    0 ≤ T.pl.nu i * (T.pl.P i).thetaPark ∧ T.pl.nu i * (T.pl.P i).thetaPark ≤
      Real.sqrt κc * T.pl.N i ^ (T.pl.P i).β := by
  have hκ := hT.kpos
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨hNei, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle i hi1
  have hNm : (T.pl.P i).N = T.pl.N i := by simp [TowerData.N, show i ≠ 0 by omega]
  have hNi1 : 1 ≤ T.pl.N i := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNei
  have hNipos : 0 < T.pl.N i := by linarith
  have hIk : T.pl.t k ∈ T.pl.I k := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self k)).le⟩
  obtain ⟨-, -, -, hA4, -, -, -, -⟩ :=
    fanBridge_dict NStar Cr Cg K hK χ₀ hχ η T hT hCrle hcore k hk i hi1 hik _ hIk
  have hθ : (T.pl.P i).thetaPark = T.pl.N i ^ (-1 + (T.pl.P i).β) := by
    unfold LayerParams.thetaPark; rw [hNm]
  have hθ0 : 0 ≤ (T.pl.P i).thetaPark := by rw [hθ]; exact Real.rpow_nonneg hNipos.le _
  have hθle : (T.pl.P i).thetaPark ≤ T.pl.N i ^ (T.pl.P i).β := by
    rw [hθ]; exact Real.rpow_le_rpow_of_exponent_le hNi1 (by linarith)
  have hν0 : 0 ≤ T.pl.nu i := by
    unfold TowerData.nu; exact mul_nonneg hNipos.le (Real.sqrt_nonneg _)
  refine ⟨hθ0, by rw [one_mul]; exact hθle, mul_nonneg hν0 hθ0, ?_⟩
  unfold TowerData.nu
  rw [hθ]
  have h1 : Real.sqrt (κc / T.pl.Aflat4 i) ≤ Real.sqrt κc :=
    Real.sqrt_le_sqrt (div_le_self hκ.le hA4)
  have h2 : T.pl.N i * T.pl.N i ^ (-1 + (T.pl.P i).β) = T.pl.N i ^ (T.pl.P i).β := by
    have h := Real.rpow_add hNipos 1 (-1 + (T.pl.P i).β)
    rw [Real.rpow_one] at h
    rw [← h]; congr 1; ring
  calc T.pl.N i * Real.sqrt (κc / T.pl.Aflat4 i) * T.pl.N i ^ (-1 + (T.pl.P i).β)
      = Real.sqrt (κc / T.pl.Aflat4 i) * (T.pl.N i * T.pl.N i ^ (-1 + (T.pl.P i).β)) := by ring
    _ ≤ Real.sqrt κc * T.pl.N i ^ (T.pl.P i).β := by
        rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNipos.le _)

/-- `ψ₀ varpiS ≤ CG ψ₀² A_grad` when `A_grad ≥ A_flat / 2`. -/
private theorem fanBridge_E_rows_s_unq_4_aux_currencyG_conv (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ l (a' : ℝ), T.pl.Aflat l / 2 ≤ T.pl.Agrad l a' →
      T.pl.psi0 (l + 1) * T.pl.varpiS l ≤ CG * (T.pl.psi0 (l + 1) ^ 2 * T.pl.Agrad l a') := by
  have hκ := hT.kpos
  obtain ⟨_, _, hpos, ⟨Cσ, hσ⟩, -, -, -, -, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hCσ : 0 < Cσ := by
    have h := (hσ 0).1
    have hp : 0 < T.pl.sigmaFlat 0 * T.pl.psi0 1 := mul_pos (hpos 0).2.2 (hpos 0).1
    by_contra hc; push Not at hc
    have : Cσ * T.pl.varpiS 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (hpos 0).2.1.le
    linarith
  refine ⟨Cσ * Real.sqrt κc * 2, by positivity, fun l a' hA ↦ ?_⟩
  have hAf := SolutionConstruction.fan_err_rows_aux_Aflat_ge NStar T.pl hT.toCore l
  have hψ := (hpos l).1
  have h1 := (hσ l).2
  have hσle : T.pl.sigmaFlat l ≤ Real.sqrt κc * T.pl.Aflat l := by
    unfold TowerData.sigmaFlat
    rw [Real.sqrt_mul hκ.le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have hA1 : 1 ≤ Real.sqrt (T.pl.Aflat l) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hAf
    calc Real.sqrt (T.pl.Aflat l) = Real.sqrt (T.pl.Aflat l) * 1 := (mul_one _).symm
      _ ≤ Real.sqrt (T.pl.Aflat l) * Real.sqrt (T.pl.Aflat l) :=
        mul_le_mul_of_nonneg_left hA1 (Real.sqrt_nonneg _)
      _ = T.pl.Aflat l := Real.mul_self_sqrt (by linarith)
  calc T.pl.psi0 (l + 1) * T.pl.varpiS l ≤
        T.pl.psi0 (l + 1) * (Cσ * (T.pl.sigmaFlat l * T.pl.psi0 (l + 1))) :=
        mul_le_mul_of_nonneg_left h1 hψ.le
    _ = Cσ * T.pl.psi0 (l + 1) ^ 2 * T.pl.sigmaFlat l := by ring
    _ ≤ Cσ * T.pl.psi0 (l + 1) ^ 2 * (Real.sqrt κc * T.pl.Aflat l) :=
      mul_le_mul_of_nonneg_left hσle (by positivity)
    _ ≤ Cσ * T.pl.psi0 (l + 1) ^ 2 * (Real.sqrt κc * (2 * T.pl.Agrad l a')) := by cas
    _ = Cσ * Real.sqrt κc * 2 * (T.pl.psi0 (l + 1) ^ 2 * T.pl.Agrad l a') := by ring

/-- The sum of the lower rate constants is the junk ratio times `N_(l-1)^(1/5)`. -/
private theorem fanBridge_E_rows_s_unq_4_aux_junkSum (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (n l : ℕ) (hl : 1 ≤ l) (j : ℕ) (hj : j < n + Layer.kmaxβ (T.pl.P l).β + 2) :
    ∑ i ∈ Finset.Ico 1 l, CfR Cr K hK χ₀ hχ T i j * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i j ≤
      JunkRatioR Cr K hK χ₀ hχ T n l * T.pl.N (l - 1) ^ (1 / 5 : ℝ) := by
  obtain ⟨-, hN1m, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle l hl
  have hNp : 0 < T.pl.N (l - 1) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hc : ∀ i j, 0 ≤ CfR Cr K hK χ₀ hχ T i j := fun i j ↦ by
    obtain ⟨Ccr, h0, -⟩ := Classical.choose_spec (Layer.nthrRatesRing_spec g K hK Pr (T.pl.P i).β
      (max (Cr (T.pl.P i).β) 0) (le_max_right _ _) χ₀ hχ)
    exact (h0 j).1
  have hterm : ∀ i ∈ Finset.Ico 1 l, ∀ j', 0 ≤ CfR Cr K hK χ₀ hχ T i j' * Real.log (T.pl.N i) ^
      CfR Cr K hK χ₀ hχ T i j' := by
    intro i hi j'
    have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
    obtain ⟨hNe, -, -, -, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle i hi1
    have hN1 : 1 ≤ T.pl.N i := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    exact mul_nonneg (hc i j') (Real.rpow_nonneg (Real.log_nonneg hN1) _)
  unfold JunkRatioR
  rw [div_mul_cancel₀ _ hNp.ne']
  have hcn : (1 : ℝ) ≤ ((n : ℝ) + 3) ^ n * ((n : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith))
      (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hS0 : 0 ≤ ∑ i ∈ Finset.Ico 1 l, ∑ j' ∈ Finset.range (n + Layer.kmaxβ (T.pl.P l).β + 2),
      CfR Cr K hK χ₀ hχ T i j' * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i j' :=
    Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j' _ ↦ hterm i hi j'
  calc ∑ i ∈ Finset.Ico 1 l, CfR Cr K hK χ₀ hχ T i j * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i j
      ≤ ∑ i ∈ Finset.Ico 1 l, ∑ j' ∈ Finset.range (n + Layer.kmaxβ (T.pl.P l).β + 2),
          CfR Cr K hK χ₀ hχ T i j' * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i j' :=
        Finset.sum_le_sum fun i hi ↦
          Finset.single_le_sum (fun j' _ ↦ hterm i hi j') (Finset.mem_range.2 hj)
    _ ≤ ((n : ℝ) + 3) ^ n * ((n : ℝ) + 1) * ∑ i ∈ Finset.Ico 1 l,
        ∑ j' ∈ Finset.range (n + Layer.kmaxβ (T.pl.P l).β + 2),
          CfR Cr K hK χ₀ hχ T i j' * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i j' :=
            le_mul_of_one_le_left hS0 hcn

/-- The lower layers' frequencies and envelopes are dominated by those of layer `l - 1`. -/
private theorem fanBridge_E_rows_s_unq_4_aux_uniformize (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (n k l i : ℕ) (hk : 1 ≤ k) (hlk : l ≤ k + 1) (hi1 : 1 ≤ i) (hil : i < l) (Kc : ℝ)
    (hKc : 0 ≤ Kc) :
    (∀ L : ℝ, L ≤ Kc * envU Cg T n i →
      max L 1 ≤ max 1 Kc * max 1 (envU Cg T n l) * T.pl.N (l - 1) ^ (81 / 80 : ℝ)) ∧
    1 ≤ T.pl.N i ∧ T.pl.N i ≤ T.pl.N (l - 1) ∧
    (∀ x : ℝ, 0 ≤ x → T.pl.N i ^ x ≤ T.pl.N (l - 1) ^ x) ∧
    (T.pl.P i).thetaPark ≤ 1 * T.pl.N (l - 1) ^ (1 / 80 : ℝ) ∧
    T.pl.nu i * (T.pl.P i).thetaPark ≤ Real.sqrt κc * T.pl.N (l - 1) ^ (1 / 80 : ℝ) := by
  have hl1 : 1 ≤ l := by omega
  have hik : i ≤ k := by omega
  have hNmono := fanBridge_E_rows_s_unq_4_aux_Nmono NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle
  obtain ⟨hNei, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle i hi1
  have hNi1 : 1 ≤ T.pl.N i := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNei
  have hNipos : 0 < T.pl.N i := by linarith
  have hNiNp : T.pl.N i ≤ T.pl.N (l - 1) := hNmono i (l - 1) (by omega)
  have hβile : (T.pl.P i).β ≤ 1 / 80 := (T.pl.P i).β_le
  have hNiβ : T.pl.N i ^ (T.pl.P i).β ≤ T.pl.N (l - 1) ^ (1 / 80 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hNi1 hβile).trans
      (Real.rpow_le_rpow hNipos.le hNiNp (by norm_num))
  obtain ⟨-, hθ, -, hνθ⟩ :=
    fanBridge_E_rows_s_unq_4_aux_envelopes NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle
        hcore k i hk hi1 hik
  have henvi := fanBridge_E_rows_s_unq_4_aux_envU_older NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle
      hΘ.cg n i l hi1 hil.le
  have hNp1 : 1 ≤ T.pl.N (l - 1) := hNi1.trans hNiNp
  have hZ1 : 1 ≤ max 1 Kc * max 1 (envU Cg T n l) * T.pl.N (l - 1) ^ (81 / 80 : ℝ) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
      (Real.one_le_rpow hNp1 (by norm_num))
  refine ⟨fun L hL ↦ ?_, hNi1, hNiNp, fun x hx ↦ Real.rpow_le_rpow hNipos.le hNiNp hx,
    hθ.trans (mul_le_mul_of_nonneg_left hNiβ zero_le_one),
      hνθ.trans (mul_le_mul_of_nonneg_left hNiβ (Real.sqrt_nonneg _))⟩
  refine max_le ?_ hZ1
  have hN81 : T.pl.N i ^ (T.pl.P i).β ≤ T.pl.N (l - 1) ^ (81 / 80 : ℝ) :=
    hNiβ.trans (Real.rpow_le_rpow_of_exponent_le hNp1 (by norm_num))
  have hNiβ0 : 0 ≤ T.pl.N i ^ (T.pl.P i).β := Real.rpow_nonneg hNipos.le _
  rcases le_total 0 (envU Cg T n l) with h | h
  · calc L ≤ Kc * envU Cg T n i := hL
      _ ≤ Kc * (envU Cg T n l * T.pl.N i ^ (T.pl.P i).β) := mul_le_mul_of_nonneg_left henvi hKc
      _ ≤ max 1 Kc * (max 1 (envU Cg T n l) * T.pl.N (l - 1) ^ (81 / 80 : ℝ)) :=
          mul_le_mul (le_max_right _ _)
            (mul_le_mul (le_max_right _ _) hN81 hNiβ0 (le_trans zero_le_one (le_max_left _ _)))
            (by positivity) (le_trans zero_le_one (le_max_left _ _))
      _ = max 1 Kc * max 1 (envU Cg T n l) * T.pl.N (l - 1) ^ (81 / 80 : ℝ) := by ring
  · have h2 : envU Cg T n i ≤ 0 := henvi.trans (mul_nonpos_of_nonpos_of_nonneg h hNiβ0)
    exact (hL.trans (mul_nonpos_of_nonneg_of_nonpos hKc h2)).trans (zero_le_one.trans hZ1)

/-- Conversion of a displacement term into the fan currency `ψ₀ varpiS`. -/
private theorem fanBridge_E_rows_s_unq_4_aux_currencyS5 {N β ψ₀ ϖ gL eU Z Kc Cs c₀ δ Cδ : ℝ}
    {p m0 n' : ℕ}
    (hN : 1 ≤ N) (hβ : 0 < β) (hβ1 : β ≤ 1 / 80) (hψ : 0 < ψ₀) (hCs : 0 ≤ Cs)
    (hfloor : N ^ (-(3 / 2 * β)) ≤ Cs * ψ₀ ^ 2)
    (hg0 : 0 ≤ gL) (hg : gL ≤ N ^ (β / 4)) (heU1 : 1 ≤ eU)
    (heU : eU ^ (m0 + 1) * N ^ (-(13 / 8 * β)) ≤ N ^ (-(3 / 2 * β)))
    (hZ0 : 0 ≤ Z) (hZ : Z ≤ N ^ (1 : ℝ)) (hKc : 1 ≤ Kc) (hc₀ : 0 < c₀) (hc₀ϖ : c₀ * ψ₀ ≤ ϖ)
    (hCδ : 0 ≤ Cδ) (hδ : δ ≤ Cδ * N ^ (-(5 / 4 : ℝ)) * gL ^ 2)
    (hp : p ≤ n' + 1) (hn' : n' ≤ m0) :
    δ * (Kc * eU) ^ p * Z ≤ Cδ * (Kc ^ (n' + 1) * Cs / c₀) * ψ₀ * ϖ := by
  have hN0 : 0 < N := by linarith
  have hrp : ∀ e : ℝ, 0 < N ^ e := fun e ↦ Real.rpow_pos_of_pos hN0 e
  have heUpow : eU ^ (m0 + 1) ≤ N ^ (β / 8) := by
    have h1 : eU ^ (m0 + 1) * N ^ (-(13 / 8 * β)) * N ^ (13 / 8 * β) ≤
        N ^ (-(3 / 2 * β)) * N ^ (13 / 8 * β) :=
      mul_le_mul_of_nonneg_right heU (hrp _).le
    rw [mul_assoc, ← Real.rpow_add hN0, ← Real.rpow_add hN0] at h1
    have e1 : -(13 / 8 * β) + 13 / 8 * β = 0 := by ring
    have e2 : -(3 / 2 * β) + 13 / 8 * β = β / 8 := by ring
    rw [e1, Real.rpow_zero, mul_one, e2] at h1
    exact h1
  have heUp : eU ^ p ≤ N ^ (β / 8) := (pow_le_pow_right₀ heU1 (hp.trans (by omega))).trans heUpow
  have hKcp : Kc ^ p ≤ Kc ^ (n' + 1) := pow_le_pow_right₀ hKc hp
  have hgL2 : gL ^ 2 ≤ N ^ (β / 2) := by
    calc gL ^ 2 ≤ (N ^ (β / 4)) ^ 2 := pow_le_pow_left₀ hg0 hg 2
      _ = N ^ (β / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; ring_nf
  have hL : δ * (Kc * eU) ^ p * Z ≤ Cδ * Kc ^ (n' + 1) * N ^ (-(5 / 4 : ℝ) + 5 / 8 * β + 1) := by
    rw [mul_pow]
    calc δ * (Kc ^ p * eU ^ p) * Z
        ≤ (Cδ * N ^ (-(5 / 4 : ℝ)) * gL ^ 2) * (Kc ^ (n' + 1) * N ^ (β / 8)) * N ^
          (1 : ℝ) := by gcongr
      _ ≤ (Cδ * N ^ (-(5 / 4 : ℝ)) * N ^ (β / 2)) * (Kc ^ (n' + 1) * N ^ (β / 8)) * N ^
          (1 : ℝ) := by gcongr
      _ = Cδ * Kc ^ (n' + 1) * (N ^ (-(5 / 4 : ℝ)) * N ^ (β / 2) * N ^ (β / 8) * N ^ (1 : ℝ)) := by
        ring
      _ = Cδ * Kc ^ (n' + 1) * N ^ (-(5 / 4 : ℝ) + 5 / 8 * β + 1) := by
          rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; ring_nf
  have hR : Cδ * Kc ^ (n' + 1) * N ^ (-(3 / 2 * β)) ≤ Cδ * (Kc ^ (n' + 1) * Cs / c₀) * ψ₀ * ϖ := by
    have h1 : Cδ * Kc ^ (n' + 1) * N ^ (-(3 / 2 * β)) ≤ Cδ * Kc ^ (n' + 1) * (Cs * ψ₀ ^ 2) :=
      mul_le_mul_of_nonneg_left hfloor (by positivity)
    have h2 : Cδ * Kc ^ (n' + 1) * (Cs * ψ₀ ^ 2) =
        Cδ * (Kc ^ (n' + 1) * Cs / c₀) * ψ₀ * (c₀ * ψ₀) := by
      grind
    have h3 : Cδ * (Kc ^ (n' + 1) * Cs / c₀) * ψ₀ * (c₀ * ψ₀) ≤
        Cδ * (Kc ^ (n' + 1) * Cs / c₀) * ψ₀ * ϖ := by
      have h0 : 0 ≤ Cδ * (Kc ^ (n' + 1) * Cs / c₀) * ψ₀ := by positivity
      exact mul_le_mul_of_nonneg_left hc₀ϖ h0
    linarith
  have hexp : N ^ (-(5 / 4 : ℝ) + 5 / 8 * β + 1) ≤ N ^ (-(3 / 2 * β)) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  calc δ * (Kc * eU) ^ p * Z ≤ Cδ * Kc ^ (n' + 1) * N ^ (-(5 / 4 : ℝ) + 5 / 8 * β + 1) := hL
    _ ≤ Cδ * Kc ^ (n' + 1) * N ^ (-(3 / 2 * β)) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ _ := hR

/-- Conversion of the older-layer terms into the fan currency. -/
private theorem fanBridge_E_rows_s_unq_4_aux_currencyZU6 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (n : ℕ) (Kc0 Cδ CΘ : ℝ) (hCδ : 0 ≤ Cδ) (hCΘ : 0 ≤ CΘ) :
    ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k + 1 → n ≤ Tower.m0β (T.pl.P l).β →
      ∀ (L : ℝ), 0 ≤ L → L ≤ max 1 Kc0 * max 1 (envU Cg T n l) * T.pl.N (l - 1) ^ (81 / 80 : ℝ) →
      ∀ p ≤ n + 1, ∀ (x : ℝ), 0 ≤ x → x ≤ 8 * n + 48 → ∀ (Θe : ℝ), 0 ≤ Θe →
      Θe ≤ CΘ * T.pl.N (l - 1) ^ (1 / 80 : ℝ) →
      ∀ (δ : ℝ), 0 ≤ δ → δ ≤ Cδ * T.pl.N l ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2 →
        δ *
            ((1 + JunkRatioR Cr K hK χ₀ hχ T n l) * T.pl.N (l - 1) ^ (1 / 5 : ℝ)) *
            (L ^ p * Θe * T.pl.N (l - 1) ^ x) ≤
          Cst * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) := by
  have hκ := hT.kpos
  obtain ⟨hψmono, hϖmono, hpos, ⟨Cσ, hσ⟩, -, -, -, _, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  obtain ⟨J, hJ1, hJ⟩ := fanBridge_E_rows_s_unq_4_aux_junkBound NStar Cr Cg K hK χ₀ hχ
      η hΘ.regR T hT n
  have hϖ0 := fanBridge_E_rows_s_unq_4_aux_varpi0 NStar Cr Cg K hK χ₀ hχ η T hT
  have hCσ : 0 < Cσ := by
    have h := (hσ 0).1
    have hp : 0 < T.pl.sigmaFlat 0 * T.pl.psi0 1 := mul_pos (hpos 0).2.2 (hpos 0).1
    by_contra hc; push Not at hc
    have : Cσ * T.pl.varpiS 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (hpos 0).2.1.le
    linarith
  set c₀ : ℝ := Real.sqrt κc / Cσ with hc₀
  have hc₀pos : 0 < c₀ := by rw [hc₀]; exact div_pos (Real.sqrt_pos.2 hκ) hCσ
  set Kc : ℝ := max 1 Kc0 with hKc
  have hKc1 : 1 ≤ Kc := le_max_left _ _
  have hJ0 : 0 ≤ 1 + J := by linarith
  refine ⟨((1 + J) * CΘ) * (Cδ * (Kc ^ (n + 1) * Cs / c₀)), by positivity, ?_⟩
  intro k _ l hl1 _ hnm0 L hL0 hL p hp x hx0 hx Θe hΘe0 hΘe δ hδ0 hδ
  obtain ⟨hNe, hN1m, -, hgauge, hprev, habs⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle l hl1
  set N : ℝ := T.pl.N l
  set β : ℝ := (T.pl.P l).β
  have hβ : 0 < β := (T.pl.P l).β_pos
  have hβle : β ≤ 1 / 80 := (T.pl.P l).β_le
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNpos : 0 < N := by linarith
  set Np : ℝ := T.pl.N (l - 1)
  have hNppos : 0 < Np := by linarith
  have hψ : 0 < T.pl.psi0 (l + 1) := (hpos l).1
  have hAf := SolutionConstruction.fan_err_rows_aux_Aflat_ge NStar T.pl hT.toCore l
  have hfloor : N ^ (-(3 / 2 * β)) ≤ Cs * T.pl.psi0 (l + 1) ^ 2 := by
    have h := hsize l hl1
    have h1 : 1 ≤ Real.sqrt (T.pl.Aflat l) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hAf
    calc N ^ (-(3 / 2 * β)) = N ^ (-(3 / 2 * β)) * 1 := (mul_one _).symm
      _ ≤ N ^ (-(3 / 2 * β)) * Real.sqrt (T.pl.Aflat l) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hNpos.le _)
      _ ≤ Cs * T.pl.psi0 (l + 1) ^ 2 := h
  have hgL : T.gaugeL Cg l ≤ N ^ (β / 4) := hgauge
  have hgL0 : 0 ≤ T.gaugeL Cg l := by
    change 0 ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β)
    unfold LayerParams.gauge
    exact Real.rpow_nonneg (Real.log_nonneg (by
      have hNm : T.pl.N l = (T.pl.P l).N := by simp [TowerData.N, show l ≠ 0 by omega]
      rw [← hNm]; exact hN1)) _
  set eU : ℝ := max 1 (envU Cg T n l) with heU
  have heU1 : 1 ≤ eU := le_max_left _ _
  have habs' : eU ^ (Tower.m0β β + 1) * N ^ (-(13 / 8 * β)) ≤ N ^ (-(3 / 2 * β)) := by
    rcases le_total 1 (envU Cg T n l) with h1 | h1
    · rw [heU, max_eq_right h1]; exact habs n hnm0
    · rw [heU, max_eq_left h1, one_pow, one_mul]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hLK : L ≤ Kc * eU * Np ^ (81 / 80 : ℝ) := by rw [hKc]; exact hL
  have hLp : L ^ p ≤ (Kc * eU) ^ p * (Np ^ (81 / 80 : ℝ)) ^ p := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hL0 hLK p
  set S : ℝ := 1 / 5 + (p : ℝ) * (81 / 80) + 1 / 80 + x with hS
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  set Z : ℝ := Np ^ S with hZ
  have hZ0 : 0 ≤ Z := Real.rpow_nonneg hNppos.le _
  have hpn : (p : ℝ) ≤ n + 1 := by exact_mod_cast hp
  have hnβ : (n : ℝ) * β ≤ 1 / 8 := by
    have h1 : (n : ℝ) ≤ (Tower.m0β β : ℝ) := by exact_mod_cast hnm0
    have h2 : (Tower.m0β β : ℝ) ≤ 1 / (8 * β) := by
      unfold Tower.m0β
      have h3 : ((Nat.floor (1 / (8 * β)) - 10 : ℕ) : ℝ) ≤ (Nat.floor (1 / (8 * β)) : ℝ) := by
        exact_mod_cast Nat.sub_le _ _
      exact h3.trans (Nat.floor_le (by positivity))
    have h4 : (n : ℝ) * β ≤ 1 / (8 * β) * β := mul_le_mul_of_nonneg_right (h1.trans h2) hβ.le
    have h5 : 1 / (8 * β) * β = 1 / 8 := by field_simp
    linarith
  have hpβ : (p : ℝ) * β ≤ 1 / 8 + 1 / 80 := by
    have h1 : (p : ℝ) * β ≤ ((n : ℝ) + 1) * β := mul_le_mul_of_nonneg_right hpn hβ.le
    linarith
  have hexpS : β / 4 * S ≤ 1 := by
    have hx' : β / 4 * x ≤ β / 4 * (8 * (n : ℝ) + 48) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    calc β / 4 * S = β / 20 + (p : ℝ) * β * (81 / 320) + β / 320 + β / 4 * x := by rw [hS]; ring
      _ ≤ β / 20 + (p : ℝ) * β * (81 / 320) + β / 320 + β / 4 * (8 * (n : ℝ) + 48) := by linarith
      _ = β / 20 + β / 320 + 12 * β + (p : ℝ) * β * (81 / 320) + (n : ℝ) * β * 2 := by ring
      _ ≤ (1 / 80) / 20 + (1 / 80) / 320 + 12 * (1 / 80) + (1 / 8 + 1 / 80) * (81 / 320) +
          (1 / 8) * 2 := by
          linarith
      _ ≤ 1 := by norm_num
  have hZle : Z ≤ N ^ (1 : ℝ) := by
    calc Z = Np ^ S := rfl
      _ ≤ (N ^ (β / 4)) ^ S := Real.rpow_le_rpow hNppos.le hprev hS0
      _ = N ^ (β / 4 * S) := by rw [← Real.rpow_mul hNpos.le]
      _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hexpS
  set r : ℕ := min l k
  have hrl : r ≤ l := min_le_left _ _
  have hϖr1 : 1 ≤ T.pl.varpiS r := hϖ0.trans (hϖmono 0 r (Nat.zero_le _))
  have hAr := SolutionConstruction.fan_err_rows_aux_Aflat_ge NStar T.pl hT.toCore r
  have hσr : Real.sqrt κc ≤ T.pl.sigmaFlat r := by
    unfold TowerData.sigmaFlat
    calc Real.sqrt κc = Real.sqrt (κc * 1) := by rw [mul_one]
      _ ≤ Real.sqrt (κc * T.pl.Aflat r) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hAr hκ.le)
  have hc₀ϖ : c₀ * T.pl.psi0 (l + 1) ≤ T.pl.varpiS r := by
    have h1 : T.pl.psi0 (l + 1) ≤ T.pl.psi0 (r + 1) := hψmono r l hrl
    have h2 := (hσ r).1
    rw [hc₀, div_mul_eq_mul_div, div_le_iff₀ hCσ]
    calc Real.sqrt κc * T.pl.psi0 (l + 1) ≤ T.pl.sigmaFlat r * T.pl.psi0 (r + 1) :=
          mul_le_mul hσr h1 hψ.le (Real.sqrt_nonneg _ |>.trans hσr)
      _ ≤ Cσ * T.pl.varpiS r := h2
      _ = T.pl.varpiS r * Cσ := mul_comm _ _
  have habsS := fanBridge_E_rows_s_unq_4_aux_currencyS5 (p := p) (m0 := Tower.m0β β)
      (n' := n) hN1 hβ hβle hψ (zero_le_one.trans hCs1) hfloor
    hgL0 hgL heU1 habs' hZ0 hZle hKc1 hc₀pos hc₀ϖ hCδ hδ hp hnm0
  have hψmin : T.pl.psi0 (l + 1) ≤ T.pl.psi0 (min l k + 1) := hψmono (min l k) l (min_le_left _ _)
  have hJl := hJ l
  have hblock : ((1 + JunkRatioR Cr K hK χ₀ hχ T n l) * Np ^ (1 / 5 : ℝ)) *
      (L ^ p * Θe * Np ^ x) ≤ ((1 + J) * CΘ) * ((Kc * eU) ^ p * Z) := by
    have hν0 : 0 ≤ Θe := hΘe0
    have h1 : L ^ p * Θe * Np ^ x ≤
        ((Kc * eU) ^ p * (Np ^ (81 / 80 : ℝ)) ^ p) * (CΘ * Np ^ (1 / 80 : ℝ)) * Np ^ x :=
      mul_le_mul_of_nonneg_right (mul_le_mul hLp hΘe hν0 (by positivity))
        (Real.rpow_nonneg hNppos.le _)
    have h2 : (Np ^ (81 / 80 : ℝ)) ^ p * Np ^ (1 / 80 : ℝ) ≤
        Np ^ ((p : ℝ) * (81 / 80)) * Np ^ (1 / 80 : ℝ) := by
      rw [mul_comm (p : ℝ), Real.rpow_mul hNppos.le, Real.rpow_natCast]
    have h3 : Np ^ (1 / 5 : ℝ) *
        ((Np ^ ((p : ℝ) * (81 / 80)) * Np ^ (1 / 80 : ℝ)) * Np ^ x) = Z := by
      rw [hZ, hS, ← Real.rpow_add hNppos, ← Real.rpow_add hNppos,
          ← Real.rpow_add hNppos]; congr 1; ring
    calc ((1 + JunkRatioR Cr K hK χ₀ hχ T n l) * Np ^ (1 / 5 : ℝ)) * (L ^ p * Θe * Np ^ x)
        ≤ ((1 + J) * Np ^ (1 / 5 : ℝ)) *
          (((Kc * eU) ^ p * (Np ^ (81 / 80 : ℝ)) ^ p) * (CΘ * Np ^ (1 / 80 : ℝ)) * Np ^ x) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [hJl.2])
            (Real.rpow_nonneg hNppos.le _)) h1
            (by positivity) (mul_nonneg hJ0 (Real.rpow_nonneg hNppos.le _))
      _ = ((1 + J) * CΘ) * ((Kc * eU) ^ p *
          (Np ^ (1 / 5 : ℝ) * (((Np ^ (81 / 80 : ℝ)) ^ p * Np ^ (1 / 80 : ℝ)) * Np ^ x))) := by
          ring
      _ ≤ ((1 + J) * CΘ) * ((Kc * eU) ^ p *
          (Np ^ (1 / 5 : ℝ) * ((Np ^ ((p : ℝ) * (81 / 80)) * Np ^ (1 / 80 : ℝ)) * Np ^ x))) := by
          gcongr
      _ = ((1 + J) * CΘ) * ((Kc * eU) ^ p * Z) := by rw [h3]
  calc δ * ((1 + JunkRatioR Cr K hK χ₀ hχ T n l) * Np ^ (1 / 5 : ℝ)) * (L ^ p * Θe * Np ^ x)
      = δ * (((1 + JunkRatioR Cr K hK χ₀ hχ T n l) * Np ^ (1 / 5 : ℝ)) *
        (L ^ p * Θe * Np ^ x)) := by ring
    _ ≤ δ * (((1 + J) * CΘ) * ((Kc * eU) ^ p * Z)) := mul_le_mul_of_nonneg_left hblock hδ0
    _ = ((1 + J) * CΘ) * (δ * (Kc * eU) ^ p * Z) := by ring
    _ ≤ ((1 + J) * CΘ) * (Cδ * (Kc ^ (n + 1) * Cs / c₀) * T.pl.psi0 (l + 1) * T.pl.varpiS r) :=
        mul_le_mul_of_nonneg_left habsS (by positivity)
    _ ≤ ((1 + J) * CΘ) * (Cδ * (Kc ^ (n + 1) * Cs / c₀) * T.pl.psi0 (min l k + 1) *
        T.pl.varpiS (min l k)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := (hpos (min l k)).2.1.le
        gcongr
    _ = ((1 + J) * CΘ) * (Cδ * (Kc ^ (n + 1) * Cs / c₀)) * T.pl.psi0 (min l k + 1) *
        T.pl.varpiS (min l k) := by ring

/-- Conversion of the base displacement term into the fan currency. -/
private theorem fanBridge_E_rows_s_unq_4_aux_currencyBaseD4 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (Cb Cδ : ℝ) (hCb : 0 ≤ Cb) (hCδ : 0 ≤ Cδ) :
    ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ k l, 1 ≤ l →
      ∀ (δ : ℝ), δ ≤ Cδ * T.pl.N l ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2 →
      Cb * δ ≤ Cst * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) := by
  have hκ := hT.kpos
  obtain ⟨hψmono, hϖmono, hpos, ⟨Cσ, hσ⟩, -, -, -, _, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  have hϖ0 := fanBridge_E_rows_s_unq_4_aux_varpi0 NStar Cr Cg K hK χ₀ hχ η T hT
  have hCσ : 0 < Cσ := by
    have h := (hσ 0).1
    have hp : 0 < T.pl.sigmaFlat 0 * T.pl.psi0 1 := mul_pos (hpos 0).2.2 (hpos 0).1
    by_contra hc; push Not at hc
    have : Cσ * T.pl.varpiS 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (hpos 0).2.1.le
    linarith
  set c₀ : ℝ := Real.sqrt κc / Cσ with hc₀
  have hc₀pos : 0 < c₀ := by rw [hc₀]; exact div_pos (Real.sqrt_pos.2 hκ) hCσ
  refine ⟨Cb * (Cδ * (Cs / c₀)), by positivity, ?_⟩
  intro k l hl1 δ hδ
  obtain ⟨hNe, _, -, hgauge, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle l hl1
  set N : ℝ := T.pl.N l
  set β : ℝ := (T.pl.P l).β
  have hβ : 0 < β := (T.pl.P l).β_pos
  have hβle : β ≤ 1 / 80 := (T.pl.P l).β_le
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNpos : 0 < N := by linarith
  have hψ : 0 < T.pl.psi0 (l + 1) := (hpos l).1
  have hAf := SolutionConstruction.fan_err_rows_aux_Aflat_ge NStar T.pl hT.toCore l
  have hfloor : N ^ (-(3 / 2 * β)) ≤ Cs * T.pl.psi0 (l + 1) ^ 2 := by
    have h := hsize l hl1
    have h1 : 1 ≤ Real.sqrt (T.pl.Aflat l) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hAf
    calc N ^ (-(3 / 2 * β)) = N ^ (-(3 / 2 * β)) * 1 := (mul_one _).symm
      _ ≤ N ^ (-(3 / 2 * β)) * Real.sqrt (T.pl.Aflat l) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hNpos.le _)
      _ ≤ Cs * T.pl.psi0 (l + 1) ^ 2 := h
  have hgL0 : 0 ≤ T.gaugeL Cg l := by
    change 0 ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β)
    unfold LayerParams.gauge
    exact Real.rpow_nonneg (Real.log_nonneg (by
      have hNm : T.pl.N l = (T.pl.P l).N := by simp [TowerData.N, show l ≠ 0 by omega]
      rw [← hNm]; exact hN1)) _
  have habs1 : (1 : ℝ) ^ (Tower.m0β β + 1) * N ^ (-(13 / 8 * β)) ≤ N ^ (-(3 / 2 * β)) := by
    rw [one_pow, one_mul]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  set r : ℕ := min l k
  have hrl : r ≤ l := min_le_left _ _
  have hϖr1 : 1 ≤ T.pl.varpiS r := hϖ0.trans (hϖmono 0 r (Nat.zero_le _))
  have hAr := SolutionConstruction.fan_err_rows_aux_Aflat_ge NStar T.pl hT.toCore r
  have hσr : Real.sqrt κc ≤ T.pl.sigmaFlat r := by
    unfold TowerData.sigmaFlat
    calc Real.sqrt κc = Real.sqrt (κc * 1) := by rw [mul_one]
      _ ≤ Real.sqrt (κc * T.pl.Aflat r) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hAr hκ.le)
  have hc₀ϖ : c₀ * T.pl.psi0 (l + 1) ≤ T.pl.varpiS r := by
    have h1 : T.pl.psi0 (l + 1) ≤ T.pl.psi0 (r + 1) := hψmono r l hrl
    have h2 := (hσ r).1
    rw [hc₀, div_mul_eq_mul_div, div_le_iff₀ hCσ]
    calc Real.sqrt κc * T.pl.psi0 (l + 1) ≤ T.pl.sigmaFlat r * T.pl.psi0 (r + 1) :=
          mul_le_mul hσr h1 hψ.le (Real.sqrt_nonneg _ |>.trans hσr)
      _ ≤ Cσ * T.pl.varpiS r := h2
      _ = T.pl.varpiS r * Cσ := mul_comm _ _
  have habsS := fanBridge_E_rows_s_unq_4_aux_currencyS5 (p := 0) (m0 := Tower.m0β β)
      (n' := 0) (Z := 1)
      (Kc := 1) (eU := 1) hN1 hβ hβle hψ (zero_le_one.trans hCs1) hfloor
    hgL0 hgauge le_rfl habs1 zero_le_one (Real.one_le_rpow hN1 zero_le_one) le_rfl hc₀pos hc₀ϖ hCδ
      hδ (by omega) (Nat.zero_le _)
  simp only [pow_zero, mul_one, one_pow, one_mul] at habsS
  have hψmin : T.pl.psi0 (l + 1) ≤ T.pl.psi0 (min l k + 1) := hψmono (min l k) l (min_le_left _ _)
  calc Cb * δ ≤ Cb * (Cδ * (Cs / c₀) * T.pl.psi0 (l + 1) * T.pl.varpiS r) :=
        mul_le_mul_of_nonneg_left habsS hCb
    _ ≤ Cb * (Cδ * (Cs / c₀) * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k)) := by
        apply mul_le_mul_of_nonneg_left _ hCb
        have := (hpos (min l k)).2.1.le
        gcongr
    _ = Cb * (Cδ * (Cs / c₀)) * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) := by ring

/-- `N^(-2+2β) P ≤ N^(-5/4) P²`. -/
theorem fanBridge_E_rows_s_unq_4_aux_delta0_small (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (l : ℕ) (hl : 1 ≤ l) :
    0 ≤ T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * T.gaugeL Cg l ∧
    T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * T.gaugeL Cg l ≤
      1 * T.pl.N l ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2 := by
  obtain ⟨hNe, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle l hl
  have hN1 : 1 ≤ T.pl.N l := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNm : T.pl.N l = (T.pl.P l).N := by simp [TowerData.N, show l ≠ 0 by omega]
  have hlog1 : 1 ≤ Real.log (T.pl.N l) := by rw [Real.le_log_iff_exp_le (by linarith)]; exact hNe
  have hg1 : 1 ≤ T.gaugeL Cg l := by
    change 1 ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β); unfold LayerParams.gauge; rw [← hNm]
    exact Real.one_le_rpow hlog1 (hΘ.cg _ (T.pl.P l).β_pos).le
  have hg0 : 0 ≤ T.gaugeL Cg l := zero_le_one.trans hg1
  have hβle := (T.pl.P l).β_le
  refine ⟨mul_nonneg (Real.rpow_nonneg (by linarith) _) hg0, ?_⟩
  rw [one_mul, sq]
  calc T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * T.gaugeL Cg l =
        T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * (T.gaugeL Cg l * 1) := by ring
    _ ≤ T.pl.N l ^ (-(5 / 4 : ℝ)) * (T.gaugeL Cg l * T.gaugeL Cg l) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
          (mul_le_mul_of_nonneg_left hg1 hg0) (by positivity)
          (Real.rpow_nonneg (by linarith) _)

/-- The node offset rows are absorbed into `δ₁ Ufan`. -/
theorem fanBridge_E_rows_s_unq_4_aux_dispShiftN2 (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (n : ℕ) (Csr : ℝ) (hCsr : 0 ≤ Csr) :
    ∃ D₁ : ℝ, 0 ≤ D₁ ∧ ∃ δ₁ : ℕ → ℝ, (∀ l, 0 ≤ δ₁ l ∧ δ₁ l ≤ D₁) ∧
      (∀ l, 1 ≤ l → n ≤ Tower.m0β (T.pl.P l).β →
        δ₁ l ≤ D₁ * T.pl.N l ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2) ∧
      ∀ k, 1 ≤ k → ∀ l, l ≤ k + 1 → ∀ lam, lam ≤ k → ∀ a, 1 ≤ a → a ≤ n + 1 →
        Csr * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-(7 / 4 : ℝ)) *
          T.gaugeL Cg (max l 1)) *
            T.pl.Ufan l (max l k) (a - 1) ≤ δ₁ l * T.pl.Ufan lam k a := by
  have hκ := hT.kpos
  obtain ⟨_, hϖmono, hpos, ⟨Cσ, hσ⟩, -, ⟨CU, hU⟩, hcur_eq, hown, hshift, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  set CM := Classical.choose (SolutionConstruction.fan_sched NStar T.pl hT.toCore).U_mono
  have hCM : ∀ l' l k i, l' ≤ l → l ≤ k → T.pl.Ufan l' k i ≤ CM * T.pl.Ufan l k i :=
    Classical.choose_spec (SolutionConstruction.fan_sched NStar T.pl hT.toCore).U_mono
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  have hϖ0 := fanBridge_E_rows_s_unq_4_aux_varpi0 NStar Cr Cg K hK χ₀ hχ η T hT
  have hψ1 : ∀ m, T.pl.psi0 (m + 1) ≤ 1 := fun m ↦
    (fanBridge_psi0_le_one NStar Cr Cg K hK χ₀ hχ η T hT m).trans (by norm_num)
  have hCσ : 0 < Cσ := by
    have h := (hσ 0).1
    have hp : 0 < T.pl.sigmaFlat 0 * T.pl.psi0 1 := mul_pos (hpos 0).2.2 (hpos 0).1
    by_contra hc; push Not at hc
    have : Cσ * T.pl.varpiS 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (hpos 0).2.1.le
    linarith
  obtain ⟨l₀, hl₀⟩ := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).exceptional n
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, ∀ m, S m = T.pl.sigmaFlat m * T.pl.N m ^ (-(7 / 4 : ℝ)) *
      T.gaugeL Cg m :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ, ∀ m, W m = ∑ a' ∈ Finset.range (n + 1), T.pl.varpiS m ^ a' :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℕ → ℝ, ∀ l, δ₁ l =
      Csr * S (max l 1) * (|CM| + (T.pl.psi0 (max l 1 + 1))⁻¹ + W (max l 1)) :=
    ⟨_, fun _ ↦ rfl⟩
  have hfacts : ∀ m, 1 ≤ m → 1 ≤ T.pl.N m ∧ 0 ≤ T.gaugeL Cg m ∧ 1 ≤ T.gaugeL Cg m ∧
      0 ≤ S m ∧ 0 ≤ W m := by
    intro m hm
    obtain ⟨hNe, -, -, -, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle m hm
    have hN1 : 1 ≤ T.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hNm : T.pl.N m = (T.pl.P m).N := by simp [TowerData.N, show m ≠ 0 by omega]
    have hlog1 : 1 ≤ Real.log (T.pl.N m) := by rw [Real.le_log_iff_exp_le (by linarith)]; exact hNe
    have hg1 : 1 ≤ T.gaugeL Cg m := by
      change 1 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β); unfold LayerParams.gauge; rw [← hNm]
      exact Real.one_le_rpow hlog1 (hΘ.cg _ (T.pl.P m).β_pos).le
    have hg0 : 0 ≤ T.gaugeL Cg m := zero_le_one.trans hg1
    refine ⟨hN1, hg0, hg1, ?_,
        by rw [hW]; exact Finset.sum_nonneg fun a' _ ↦ pow_nonneg (hpos m).2.1.le _⟩
    rw [hS]
    exact mul_nonneg (mul_nonneg (hpos m).2.2.le (Real.rpow_nonneg (by linarith) _)) hg0
  have hδ₁0 : ∀ l, 0 ≤ δ₁ l := by
    intro l
    have hm1 : 1 ≤ max l 1 := le_max_right _ _
    obtain ⟨-, -, -, hS0, hW0⟩ := hfacts (max l 1) hm1
    rw [hδ₁]
    exact mul_nonneg (mul_nonneg hCsr hS0)
        (add_nonneg (add_nonneg (abs_nonneg _) (inv_pos.2 (hpos _).1).le) hW0)
  set D' : ℝ := Csr * (Real.sqrt κc * Cs) *
      ((|CM| + Real.sqrt Cs) + ((n : ℝ) + 1) * (max 1 (Cσ * Real.sqrt κc * Cs)) ^ n) with hD'
  have hD'0 : 0 ≤ D' := by positivity
  have hstr : ∀ l, 1 ≤ l → n ≤ Tower.m0β (T.pl.P l).β →
      δ₁ l ≤ D' * T.pl.N l ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2 := by
    intro l hl hnm0
    have hm : max l 1 = l := max_eq_left hl
    obtain ⟨hN1, hg0, hg1, _, hW0⟩ := hfacts l hl
    obtain ⟨hNe, -, -, hgauge, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle l hl
    set N : ℝ := T.pl.N l
    set β : ℝ := (T.pl.P l).β
    have hβ : 0 < β := (T.pl.P l).β_pos
    have hβle : β ≤ 1 / 80 := (T.pl.P l).β_le
    have hNpos : 0 < N := by linarith
    have hrp0 : ∀ e : ℝ, 0 ≤ N ^ e := fun e ↦ Real.rpow_nonneg hNpos.le e
    have hψ : 0 < T.pl.psi0 (l + 1) := (hpos l).1
    have hAf := SolutionConstruction.fan_err_rows_aux_Aflat_ge NStar T.pl hT.toCore l
    have hsA : Real.sqrt (T.pl.Aflat l) ≤ Cs * N ^ (3 / 2 * β) := by
      have hs := hsize l hl
      have e1 : Real.sqrt (T.pl.Aflat l) =
          N ^ (3 / 2 * β) * (N ^ (-(3 / 2 * β)) * Real.sqrt (T.pl.Aflat l)) := by
        rw [← mul_assoc, ← Real.rpow_add hNpos]; simp
      have hψ2 : Cs * T.pl.psi0 (l + 1) ^ 2 ≤ Cs := by
        have : T.pl.psi0 (l + 1) ^ 2 ≤ 1 := by
          rw [sq]; exact (mul_le_of_le_one_left hψ.le (hψ1 l)).trans (hψ1 l)
        exact mul_le_of_le_one_right (zero_le_one.trans hCs1) this
      rw [e1]; nlinarith [mul_le_mul_of_nonneg_left (hs.trans hψ2) (hrp0 (3 / 2 * β)),
          hrp0 (3 / 2 * β)]
    have hσeq : T.pl.sigmaFlat l = Real.sqrt κc * Real.sqrt (T.pl.Aflat l) := by
      unfold TowerData.sigmaFlat; rw [Real.sqrt_mul hκ.le]
    have hσle : T.pl.sigmaFlat l ≤ Real.sqrt κc * Cs * N ^ (3 / 2 * β) := by
      rw [hσeq, mul_assoc]; exact mul_le_mul_of_nonneg_left hsA (Real.sqrt_nonneg _)
    have hfloor : N ^ (-(3 / 2 * β)) ≤ Cs * T.pl.psi0 (l + 1) ^ 2 := by
      have h := hsize l hl
      have h1 : 1 ≤ Real.sqrt (T.pl.Aflat l) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hAf
      calc N ^ (-(3 / 2 * β)) = N ^ (-(3 / 2 * β)) * 1 := (mul_one _).symm
        _ ≤ N ^ (-(3 / 2 * β)) * Real.sqrt (T.pl.Aflat l) := mul_le_mul_of_nonneg_left h1 (hrp0 _)
        _ ≤ Cs * T.pl.psi0 (l + 1) ^ 2 := h
    have hinv : (T.pl.psi0 (l + 1))⁻¹ ≤ Real.sqrt Cs * N ^ (3 / 4 * β) := by
      have hN2 : (N ^ (3 / 4 * β)) ^ 2 = N ^ (3 / 2 * β) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; ring_nf
      have hsq : 1 ≤ (T.pl.psi0 (l + 1) * (Real.sqrt Cs * N ^ (3 / 4 * β))) ^ 2 := by
        have e : (T.pl.psi0 (l + 1) * (Real.sqrt Cs * N ^ (3 / 4 * β))) ^ 2 =
            (Cs * T.pl.psi0 (l + 1) ^ 2) * N ^ (3 / 2 * β) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (zero_le_one.trans hCs1), hN2]; ring
        rw [e]
        have h2 : N ^ (-(3 / 2 * β)) * N ^ (3 / 2 * β) = 1 := by rw [← Real.rpow_add hNpos]; simp
        calc (1 : ℝ) = N ^ (-(3 / 2 * β)) * N ^ (3 / 2 * β) := h2.symm
          _ ≤ (Cs * T.pl.psi0 (l + 1) ^ 2) * N ^ (3 / 2 * β) :=
            mul_le_mul_of_nonneg_right hfloor (hrp0 _)
      have hy0 : 0 ≤ T.pl.psi0 (l + 1) * (Real.sqrt Cs * N ^ (3 / 4 * β)) := by positivity
      have hy1 : 1 ≤ T.pl.psi0 (l + 1) * (Real.sqrt Cs * N ^ (3 / 4 * β)) := by
        by_contra h; push Not at h
        have : (T.pl.psi0 (l + 1) * (Real.sqrt Cs * N ^ (3 / 4 * β))) ^ 2 < 1 := by
          rw [sq]; exact (mul_le_of_le_one_right hy0 h.le).trans_lt h
        linarith
      rw [inv_le_iff_one_le_mul₀ hψ]; linarith [hy1]
    have hX : |CM| + (T.pl.psi0 (l + 1))⁻¹ ≤ (|CM| + Real.sqrt Cs) * N ^ (3 / 4 * β) := by
      have hN34 : 1 ≤ N ^ (3 / 4 * β) := Real.one_le_rpow hN1 (by positivity)
      have h1 : |CM| ≤ |CM| * N ^ (3 / 4 * β) := le_mul_of_one_le_right (abs_nonneg _) hN34
      nlinarith [hinv, h1]
    have hnβ : (n : ℝ) * β ≤ 1 / 8 := by
      have h2 : (Tower.m0β β : ℝ) ≤ 1 / (8 * β) := by
        unfold Tower.m0β
        have h3 : ((Nat.floor (1 / (8 * β)) - 10 : ℕ) : ℝ) ≤ (Nat.floor (1 / (8 * β)) : ℝ) := by
          exact_mod_cast Nat.sub_le _ _
        exact h3.trans (Nat.floor_le (by positivity))
      have h4 : (n : ℝ) ≤ 1 / (8 * β) :=
        (show (n : ℝ) ≤ (Tower.m0β β : ℝ) by exact_mod_cast hnm0).trans h2
      have h5 : 1 / (8 * β) * β = 1 / 8 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right h4 hβ.le]
    set cϖ : ℝ := max 1 (Cσ * Real.sqrt κc * Cs) with hcϖ
    have hcϖ1 : 1 ≤ cϖ := le_max_left _ _
    have hϖle : T.pl.varpiS l ≤ cϖ * N ^ (3 / 2 * β) := by
      have h1 := (hσ l).2
      calc T.pl.varpiS l ≤ Cσ * (T.pl.sigmaFlat l * T.pl.psi0 (l + 1)) := h1
        _ ≤ Cσ * (T.pl.sigmaFlat l * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hψ1 l) (hpos l).2.2.le) hCσ.le
        _ ≤ Cσ * (Real.sqrt κc * Cs * N ^ (3 / 2 * β)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hσle hCσ.le
        _ = (Cσ * Real.sqrt κc * Cs) * N ^ (3 / 2 * β) := by ring
        _ ≤ cϖ * N ^ (3 / 2 * β) := mul_le_mul_of_nonneg_right (le_max_right _ _) (hrp0 _)
    have hmaxϖ : max 1 (T.pl.varpiS l) ≤ cϖ * N ^ (3 / 2 * β) :=
      max_le (one_le_mul_of_one_le_of_one_le hcϖ1 (Real.one_le_rpow hN1 (by positivity))) hϖle
    have hWle : W l ≤ ((n : ℝ) + 1) * (cϖ ^ n * N ^ (3 / 16 : ℝ)) := by
      have hpow : (max 1 (T.pl.varpiS l)) ^ n ≤ cϖ ^ n * N ^ (3 / 16 : ℝ) := by
        calc (max 1 (T.pl.varpiS l)) ^ n ≤
              (cϖ * N ^ (3 / 2 * β)) ^ n := pow_le_pow_left₀ (by positivity) hmaxϖ n
          _ = cϖ ^ n * N ^ (3 / 2 * β * n) := by
            rw [mul_pow, ← Real.rpow_natCast (N ^ (3 / 2 * β)), ← Real.rpow_mul hNpos.le]
          _ ≤ cϖ ^ n * N ^ (3 / 16 : ℝ) := by
              have h316 : 3 / 2 * β * (n : ℝ) ≤ 3 / 16 := by nlinarith [hnβ]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 h316)
                  (by positivity)
      have hterm : ∀ a' ∈ Finset.range (n + 1), T.pl.varpiS l ^ a' ≤ cϖ ^ n * N ^ (3 / 16 : ℝ) := by
        intro a' ha'
        have ha'n : a' ≤ n := by have := Finset.mem_range.1 ha'; omega
        calc T.pl.varpiS l ^ a' ≤ (max 1 (T.pl.varpiS l)) ^ a' := pow_le_pow_left₀ (hpos l).2.1.le
              (le_max_right _ _) a'
          _ ≤ (max 1 (T.pl.varpiS l)) ^ n := pow_le_pow_right₀ (le_max_left _ _) ha'n
          _ ≤ cϖ ^ n * N ^ (3 / 16 : ℝ) := hpow
      calc W l = ∑ a' ∈ Finset.range (n + 1), T.pl.varpiS l ^ a' := hW l
        _ ≤ ∑ _ ∈ Finset.range (n + 1), cϖ ^ n * N ^ (3 / 16 : ℝ) := Finset.sum_le_sum hterm
        _ = ((n : ℝ) + 1) * (cϖ ^ n * N ^ (3 / 16 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hN34 : N ^ (3 / 4 * β) ≤ N ^ (3 / 16 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hbr : |CM| + (T.pl.psi0 (l + 1))⁻¹ + W l ≤
        ((|CM| + Real.sqrt Cs) + ((n : ℝ) + 1) * cϖ ^ n) * N ^ (3 / 16 : ℝ) := by
      have h1 : (|CM| + Real.sqrt Cs) * N ^ (3 / 4 * β) ≤
          (|CM| + Real.sqrt Cs) * N ^ (3 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_left hN34 (by positivity)
      have e : ((|CM| + Real.sqrt Cs) + ((n : ℝ) + 1) * cϖ ^ n) * N ^ (3 / 16 : ℝ) =
          (|CM| + Real.sqrt Cs) * N ^ (3 / 16 : ℝ) +
            ((n : ℝ) + 1) * (cϖ ^ n * N ^ (3 / 16 : ℝ)) := by ring
      rw [e]; linarith [hX.trans h1, hWle]
    have hSle : S l ≤ (Real.sqrt κc * Cs) * (N ^ (3 / 2 * β) * N ^ (-(7 / 4 : ℝ))) *
        T.gaugeL Cg l := by
      rw [hS]
      calc T.pl.sigmaFlat l * N ^ (-(7 / 4 : ℝ)) * T.gaugeL Cg l
          ≤ (Real.sqrt κc * Cs * N ^ (3 / 2 * β)) * N ^ (-(7 / 4 : ℝ)) * T.gaugeL Cg l :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσle (hrp0 _)) hg0
        _ = _ := by ring
    have hexp : N ^ (3 / 2 * β) * N ^ (-(7 / 4 : ℝ)) * N ^ (3 / 16 : ℝ) ≤ N ^ (-(5 / 4 : ℝ)) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hbr0 : 0 ≤ |CM| + (T.pl.psi0 (l + 1))⁻¹ + W l :=
      add_nonneg (add_nonneg (abs_nonneg _) (inv_pos.2 hψ).le) hW0
    calc δ₁ l = Csr * S l * (|CM| + (T.pl.psi0 (l + 1))⁻¹ + W l) := by rw [hδ₁, hm]
      _ ≤ Csr * ((Real.sqrt κc * Cs) * (N ^ (3 / 2 * β) * N ^ (-(7 / 4 : ℝ))) * T.gaugeL Cg l) *
            (((|CM| + Real.sqrt Cs) + ((n : ℝ) + 1) * cϖ ^ n) * N ^ (3 / 16 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hSle hCsr) hbr hbr0 (by positivity)
      _ = D' * (N ^ (3 / 2 * β) * N ^ (-(7 / 4 : ℝ)) * N ^ (3 / 16 : ℝ)) * (T.gaugeL Cg l * 1) := by
        rw [hD', hcϖ]; ring
      _ ≤ D' * N ^ (-(5 / 4 : ℝ)) * (T.gaugeL Cg l * T.gaugeL Cg l) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp hD'0) (mul_le_mul_of_nonneg_left hg1 hg0)
            (by positivity) (by positivity)
      _ = D' * N ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2 := by rw [sq]
  set D₁ : ℝ := D' + |δ₁ 0| + ∑ l ∈ Finset.range l₀, |δ₁ l| with hD₁
  have hsum0 : 0 ≤ ∑ l ∈ Finset.range l₀, |δ₁ l| := Finset.sum_nonneg fun l _ ↦ abs_nonneg _
  have hD₁D' : D' ≤ D₁ := by rw [hD₁]; linarith [abs_nonneg (δ₁ 0)]
  have hD₁0 : 0 ≤ D₁ := hD'0.trans hD₁D'
  refine ⟨D₁, hD₁0, δ₁, fun l ↦ ⟨hδ₁0 l, ?_⟩, fun l hl hnm0 ↦ (hstr l hl hnm0).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD₁D' (Real.rpow_nonneg (by linarith [(hfacts l hl).1]) _))
      (sq_nonneg _)), ?_⟩
  · rcases Nat.eq_zero_or_pos l with h0 | hl
    · subst h0; rw [hD₁]; linarith [le_abs_self (δ₁ 0)]
    by_cases hll : l₀ ≤ l
    · have hnm0 : n ≤ Tower.m0β (T.pl.P l).β := hl₀ l hll
      obtain ⟨hN1, hg0, -, -, -⟩ := hfacts l hl
      obtain ⟨-, -, -, hgauge, -, -⟩ :=
        Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle l hl
      have hNpos : 0 < T.pl.N l := by linarith
      have hsmall : T.pl.N l ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2 ≤ 1 := by
        have hg2 : T.gaugeL Cg l ^ 2 ≤ T.pl.N l ^ ((T.pl.P l).β / 2) := by
          calc T.gaugeL Cg l ^ 2 ≤ (T.pl.N l ^ ((T.pl.P l).β / 4)) ^
                2 := pow_le_pow_left₀ hg0 hgauge 2
            _ = T.pl.N l ^ ((T.pl.P l).β / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; ring_nf
        calc T.pl.N l ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2 ≤
              T.pl.N l ^ (-(5 / 4 : ℝ)) * T.pl.N l ^ ((T.pl.P l).β / 2) :=
              mul_le_mul_of_nonneg_left hg2 (Real.rpow_nonneg hNpos.le _)
          _ = T.pl.N l ^ (-(5 / 4 : ℝ) + (T.pl.P l).β / 2) := by rw [← Real.rpow_add hNpos]
          _ ≤ T.pl.N l ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [(T.pl.P l).β_le])
          _ = 1 := Real.rpow_zero _
      calc δ₁ l ≤ D' * T.pl.N l ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2 := hstr l hl hnm0
        _ = D' * (T.pl.N l ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2) := by ring
        _ ≤ D' * 1 := mul_le_mul_of_nonneg_left hsmall hD'0
        _ ≤ D₁ := by rw [mul_one]; exact hD₁D'
    · push Not at hll
      have hmem : l ∈ Finset.range l₀ := Finset.mem_range.2 hll
      have h1 : |δ₁ l| ≤ ∑ l' ∈ Finset.range l₀, |δ₁ l'| :=
        Finset.single_le_sum (f := fun l' ↦ |δ₁ l'|) (fun l' _ ↦ abs_nonneg _) hmem
      rw [hD₁]; linarith [le_abs_self (δ₁ l), abs_nonneg (δ₁ 0)]
  · intro k hk l hlk lam hlam a ha han
    have hm1 : 1 ≤ max l 1 := le_max_right _ _
    obtain ⟨-, -, -, hS0, hW0⟩ := hfacts (max l 1) hm1
    have hψm : 0 < T.pl.psi0 (max l 1 + 1) := (hpos (max l 1)).1
    have hUpos : ∀ l' i, l' ≤ k → 0 < T.pl.Ufan l' k i := fun l' i hl' ↦ (hU l' k hl').pos i
    have hUlam0 : 0 ≤ T.pl.Ufan lam k a := (hUpos lam a hlam).le
    have hUlam1 : 1 ≤ T.pl.Ufan lam k a := by
      have h2 := hown lam k a hlam lam (Finset.mem_Icc.2 ⟨le_rfl, hlam⟩)
      have h3 : 1 ≤ T.pl.varpiS lam ^ a := one_le_pow₀ (hϖ0.trans (hϖmono 0 lam (Nat.zero_le _)))
      exact h3.trans (le_of_mul_le_mul_left h2 (hpos lam).1)
    rw [← hS (max l 1), hδ₁ l]
    rcases Nat.lt_or_ge k l with hkl | hkl
    · have hml : max l 1 = l := max_eq_left (by omega)
      have hmax : max l k = l := max_eq_left (by omega)
      rw [hmax]
      have hUl : T.pl.Ufan l l (a - 1) = T.pl.varpiS l ^ (a - 1) := by
        have e := hcur_eq l l (a - 1) le_rfl
        rw [Finset.Icc_self, Finset.sum_singleton] at e
        exact mul_left_cancel₀ (hpos l).1.ne' e
      have hWl : T.pl.varpiS l ^ (a - 1) ≤ W l := by
        rw [hW]
        exact Finset.single_le_sum (f := fun a' ↦ T.pl.varpiS l ^ a') (fun a' _ ↦
            pow_nonneg (hpos l).2.1.le _)
          (Finset.mem_range.2 (by omega))
      rw [hUl, hml]
      have hS0' : 0 ≤ S l := by rw [← hml]; exact hS0
      have hX0' : 0 ≤ |CM| + (T.pl.psi0 (l + 1))⁻¹ :=
        add_nonneg (abs_nonneg _) (inv_pos.2 (hpos l).1).le
      calc Csr * S l * T.pl.varpiS l ^ (a - 1) ≤ Csr * S l * (|CM| + (T.pl.psi0 (l + 1))⁻¹ + W l) :=
            mul_le_mul_of_nonneg_left (by linarith [hWl]) (mul_nonneg hCsr hS0')
        _ = Csr * S l * (|CM| + (T.pl.psi0 (l + 1))⁻¹ + W l) * 1 := (mul_one _).symm
        _ ≤ Csr * S l * (|CM| + (T.pl.psi0 (l + 1))⁻¹ + W l) * T.pl.Ufan lam k a :=
            mul_le_mul_of_nonneg_left hUlam1
              (mul_nonneg (mul_nonneg hCsr hS0') (add_nonneg hX0' (by rw [← hml]; exact hW0)))
    · have hmax : max l k = k := max_eq_right hkl
      rw [hmax]
      have hstep : T.pl.Ufan l k (a - 1) ≤ T.pl.Ufan l k a := by
        have h := hshift 0 l k (a - 1) (Nat.zero_le _) hkl
        rw [show a - 1 + 1 = a by omega] at h
        calc T.pl.Ufan l k (a - 1) = 1 * T.pl.Ufan l k (a - 1) := (one_mul _).symm
          _ ≤ T.pl.varpiS 0 * T.pl.Ufan l k (a - 1) :=
            mul_le_mul_of_nonneg_right hϖ0 (hUpos l _ hkl).le
          _ ≤ T.pl.Ufan l k a := h
      have hkey : T.pl.Ufan l k a ≤ (|CM| + (T.pl.psi0 (max l 1 + 1))⁻¹) * T.pl.Ufan lam k a := by
        rcases le_or_gt l lam with hll | hll
        · have h1 : T.pl.Ufan l k a ≤ CM * T.pl.Ufan lam k a := hCM l lam k a hll hlam
          calc T.pl.Ufan l k a ≤ |CM| * T.pl.Ufan lam k a := h1.trans (mul_le_mul_of_nonneg_right
              (le_abs_self _) hUlam0)
            _ ≤ (|CM| + (T.pl.psi0 (max l 1 + 1))⁻¹) * T.pl.Ufan lam k a :=
                mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (inv_pos.2 hψm).le) hUlam0
        · have hl1 : 1 ≤ l := by omega
          have hml' : max l 1 = l := max_eq_left hl1
          have e1 := hcur_eq l k a hkl
          have e2 := hcur_eq lam k a hlam
          have hsub : ∑ m' ∈ Finset.Icc l k, T.pl.psi0 (m' + 1) * T.pl.varpiS m' ^ a ≤
              ∑ m' ∈ Finset.Icc lam k, T.pl.psi0 (m' + 1) * T.pl.varpiS m' ^ a :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hll.le)
              (fun m' _ _ ↦ (mul_pos (hpos m').1 (pow_pos (hpos m').2.1 a)).le)
          rw [← e1, ← e2] at hsub
          have h3 : T.pl.psi0 (lam + 1) * T.pl.Ufan lam k a ≤ T.pl.Ufan lam k a := by
            calc T.pl.psi0 (lam + 1) * T.pl.Ufan lam k a ≤
                  1 * T.pl.Ufan lam k a := mul_le_mul_of_nonneg_right (hψ1 lam) hUlam0
              _ = _ := one_mul _
          have hψl : 0 < T.pl.psi0 (l + 1) := (hpos l).1
          have h4 : T.pl.Ufan l k a ≤ (T.pl.psi0 (l + 1))⁻¹ * T.pl.Ufan lam k a := by
            rw [← div_eq_inv_mul, le_div_iff₀ hψl]
            calc T.pl.Ufan l k a * T.pl.psi0 (l + 1) =
                  T.pl.psi0 (l + 1) * T.pl.Ufan l k a := mul_comm _ _
              _ ≤ T.pl.Ufan lam k a := hsub.trans h3
          rw [hml']
          calc T.pl.Ufan l k a ≤ (T.pl.psi0 (l + 1))⁻¹ * T.pl.Ufan lam k a := h4
            _ ≤ (|CM| + (T.pl.psi0 (l + 1))⁻¹) * T.pl.Ufan lam k a :=
                mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg CM)) hUlam0
      calc Csr * S (max l 1) * T.pl.Ufan l k (a - 1) ≤
            Csr * S (max l 1) * T.pl.Ufan l k a := mul_le_mul_of_nonneg_left hstep
            (mul_nonneg hCsr hS0)
        _ ≤ Csr * S (max l 1) * ((|CM| + (T.pl.psi0 (max l 1 + 1))⁻¹) * T.pl.Ufan lam k a) :=
          mul_le_mul_of_nonneg_left hkey (mul_nonneg hCsr hS0)
        _ ≤ Csr * S (max l 1) *
            ((|CM| + (T.pl.psi0 (max l 1 + 1))⁻¹ + W (max l 1)) * T.pl.Ufan lam k a) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hW0) hUlam0) (mul_nonneg hCsr hS0)
        _ = Csr * S (max l 1) * (|CM| + (T.pl.psi0 (max l 1 + 1))⁻¹ + W (max l 1)) *
            T.pl.Ufan lam k a := by ring

set_option maxHeartbeats 800000 in
-- 270138 heartbeats: 13 `linarith`, 4 `nlinarith`; 276-line proof, 25-line statement
/-- The bracket bound of the velocity gradient terms is at most `Cfin ψ₀ varpiS`. -/
private theorem fanBridge_E_rows_s_unq_4_aux_bracketBoundA25 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (n : ℕ) (Kc : ℝ) (hKc : 1 ≤ Kc) (Lf : ℕ → ℝ) (Ab : ℕ → ℕ → ℝ)
    (hLf : ∀ i, 1 ≤ i → Lf i ≤ Kc * envU Cg T n i)
    (Env : ℕ → ℝ) (CΘ : ℝ) (hCΘ : 0 ≤ CΘ)
    (hEnv : ∀ k l i, 1 ≤ k → l ≤ k + 1 → 1 ≤ i → i < l → Env i ≤ CΘ * T.pl.N (l - 1) ^ (1 / 80 : ℝ))
    (hAb : ∀ i, 1 ≤ i → ∀ k', Ab i k' =
      (∑ p ∈ Finset.range (n + 2), CfR Cr K hK χ₀ hχ T i (p + k') *
      Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i (p + k')) * Env i * T.pl.N i ^
        ((n + 1 + k' : ℕ) : ℝ))
    (hAb0 : ∀ k k', Ab 0 k = Ab 0 k') (hAbnn : ∀ i k, 0 ≤ Ab i k) (C₁ CU : ℝ) (hC₁ : 0 ≤ C₁)
    (δf : ℕ → ℝ) (Cδ : ℝ) (hCδ : 0 ≤ Cδ) (hδf0 : ∀ l, 1 ≤ l → 0 ≤ δf l)
    (hδfN : ∀ l, 1 ≤ l → n ≤ Tower.m0β (T.pl.P l).β →
      δf l ≤ Cδ * T.pl.N l ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2) :
    ∃ Cfin : ℝ, 0 ≤ Cfin ∧ ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k + 1 → ∀ m ≤ n + 1,
      C₁ * (max 1 CU) ^ m * δf l *
        ((∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') +
          ∑ i ∈ Finset.Ico 1 l, (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * (max (Lf i) 1) ^ m) ≤
      Cfin * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) := by
  obtain ⟨_, _, hpos, -, -, -, -, -, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨Cs, _, _⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  have hCδ0 : 0 ≤ Cδ := hCδ
  obtain ⟨CZ, hCZ0, hZ⟩ := fanBridge_E_rows_s_unq_4_aux_currencyZU6 NStar Cr Cg K hK χ₀ hχ η T hT hΘ
      hCrle n Kc Cδ CΘ
    hCδ0 hCΘ
  obtain ⟨CB, hCB0, hB⟩ := fanBridge_E_rows_s_unq_4_aux_currencyBaseD4 NStar Cr Cg K hK χ₀ hχ
      η T hT hΘ hCrle
    ((2 * n + 5 : ℕ) * Ab 0 0) Cδ (mul_nonneg (Nat.cast_nonneg _) (hAbnn 0 0)) hCδ0
  obtain ⟨l₀, hl₀⟩ := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).exceptional n
  set LHS : ℕ → ℕ → ℝ := fun l m ↦ C₁ * (max 1 CU) ^ m * δf l *
    ((∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') + ∑ i ∈ Finset.Ico 1 l,
      (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * (max (Lf i) 1) ^ m) with hLHS
  have hgL0 : ∀ l, 1 ≤ l → 0 ≤ T.gaugeL Cg l ∧ 1 ≤ T.gaugeL Cg l ∧ 1 ≤ T.pl.N l := by
    intro l hl
    obtain ⟨hNe, -, -, -, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle l hl
    have hN1 : 1 ≤ T.pl.N l := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hNm : T.pl.N l = (T.pl.P l).N := by simp [TowerData.N, show l ≠ 0 by omega]
    have hlog1 : 1 ≤ Real.log (T.pl.N l) := by rw [Real.le_log_iff_exp_le (by linarith)]; exact hNe
    have hg1 : 1 ≤ T.gaugeL Cg l := by
      change 1 ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β)
      unfold LayerParams.gauge; rw [← hNm]
      exact Real.one_le_rpow hlog1 (hΘ.cg _ (T.pl.P l).β_pos).le
    exact ⟨zero_le_one.trans hg1, hg1, hN1⟩
  have hbr0 : ∀ l m, 0 ≤ (∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') +
      ∑ i ∈ Finset.Ico 1 l, (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * (max (Lf i) 1) ^ m :=
        fun l m ↦
    add_nonneg (Finset.sum_nonneg fun k' _ ↦ hAbnn 0 k')
      (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Finset.sum_nonneg fun k' _ ↦ hAbnn i k') (pow_nonneg (by positivity) _))
  set Cexc : ℝ := ∑ l ∈ Finset.Ico 1 l₀, ∑ m ∈ Finset.range (n + 2),
    (|LHS l m / (T.pl.psi0 (l + 1) * T.pl.varpiS l)| +
      |LHS l m / (T.pl.psi0 l * T.pl.varpiS (l - 1))|) with hCexc
  have hCexc0 : 0 ≤ Cexc := Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun m _ ↦
      add_nonneg (abs_nonneg _) (abs_nonneg _)
  set Cstr : ℝ := C₁ * (max 1 CU) ^ (n + 1) *
      (CB + ((2 * n + 5 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * CZ) with hCstr
  have hCstr0 : 0 ≤ Cstr := by positivity
  refine ⟨Cstr + Cexc, add_nonneg hCstr0 hCexc0, ?_⟩
  intro k hk l hl1 hlk m hm
  change LHS l m ≤ (Cstr + Cexc) * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k)
  have ht0 : 0 < T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) := mul_pos (hpos _).1 (hpos _).2.1
  by_cases hll : l₀ ≤ l
  · have hnm0 : n ≤ Tower.m0β (T.pl.P l).β := hl₀ l hll
    obtain ⟨hNe, hN1m, -, hgauge, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle l hl1
    obtain ⟨_, _, hN1⟩ := hgL0 l hl1
    set N : ℝ := T.pl.N l
    set β : ℝ := (T.pl.P l).β
    set Np : ℝ := T.pl.N (l - 1)
    have hβ : 0 < β := (T.pl.P l).β_pos
    have hβle : β ≤ 1 / 80 := (T.pl.P l).β_le
    have hNppos : 0 < Np := by linarith
    set δl : ℝ := δf l with hδl
    have hδl0 : 0 ≤ δl := hδf0 l hl1
    have hδle : δl ≤ Cδ * N ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2 := hδfN l hl1 hnm0
    have hB0 : ∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k' = ((2 * n + 5 : ℕ) : ℝ) * Ab 0 0 := by
      rw [Finset.sum_congr rfl fun k' _ ↦ hAb0 k' 0, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
    have hbase : δl * ∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k' ≤
        CB * (T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k)) := by
      rw [hB0, mul_comm]
      have h := hB k l hl1 δl hδle
      linarith
    set Zl : ℝ := max 1 Kc * max 1 (envU Cg T n l) * Np ^ (81 / 80 : ℝ) with hZl
    have hZl1 : 1 ≤ Zl :=
      one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
      (Real.one_le_rpow hN1m (by norm_num))
    have hZl0 : 0 ≤ Zl := zero_le_one.trans hZl1
    set Θ : ℝ := CΘ * Np ^ (1 / 80 : ℝ) with hΘ'
    have hΘ0 : 0 ≤ Θ := by positivity
    set U : ℕ → ℝ := fun k' ↦ Zl ^ m * Θ * Np ^ ((n + 1 + k' : ℕ) : ℝ) with hU
    have hU0 : ∀ k', 0 ≤ U k' := fun k' ↦ by positivity
    set c : ℕ → ℕ → ℝ := fun i j ↦
        CfR Cr K hK χ₀ hχ T i j * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i j
    have hcn : ∀ i ∈ Finset.Ico 1 l, ∀ j, 0 ≤ c i j := by
      intro i hi j
      have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
      obtain ⟨-, hNi1, -⟩ :=
        (fanBridge_E_rows_s_unq_4_aux_uniformize NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hcore n
            k l i hk hlk hi1
        (Finset.mem_Ico.1 hi).2 Kc (zero_le_one.trans hKc))
      have h0 : 0 ≤ CfR Cr K hK χ₀ hχ T i j := by
        obtain ⟨Ccr, h0, -⟩ :=
          Classical.choose_spec (Layer.nthrRatesRing_spec g K hK Pr (T.pl.P i).β
          (max (Cr (T.pl.P i).β) 0) (le_max_right _ _) χ₀ hχ)
        exact (h0 j).1
      exact mul_nonneg h0 (Real.rpow_nonneg (Real.log_nonneg hNi1) _)
    have hA : ∀ i ∈ Finset.Ico 1 l, (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') *
        (max (Lf i) 1) ^ m ≤
        ∑ k' ∈ Finset.range (2 * n + 5), ∑ p ∈ Finset.range (n + 2), c i (p + k') * U k' := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
      have hil : i < l := (Finset.mem_Ico.1 hi).2
      obtain ⟨hΛ, hNi1, _, hNix, -, -⟩ :=
        fanBridge_E_rows_s_unq_4_aux_uniformize NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hcore
        n k l i hk hlk hi1 hil Kc (zero_le_one.trans hKc)
      have hνθ : Env i ≤ Θ := hEnv k l i hk hlk hi1 hil
      have hΛi : max (Lf i) 1 ≤ Zl := hΛ (Lf i) (hLf i hi1)
      have hΛ0 : 0 ≤ max (Lf i) 1 := le_trans zero_le_one (le_max_right _ _)
      have hX : ∀ k', Env i * T.pl.N i ^ ((n + 1 + k' : ℕ) : ℝ) * (max (Lf i) 1) ^ m ≤ U k' := by
        intro k'
        calc Env i * T.pl.N i ^ ((n + 1 + k' : ℕ) : ℝ) * (max (Lf i) 1) ^ m
            ≤ Θ * Np ^ ((n + 1 + k' : ℕ) : ℝ) * Zl ^ m :=
              mul_le_mul (mul_le_mul hνθ (hNix _ (by positivity))
                (Real.rpow_nonneg (by linarith) _) hΘ0)
                (pow_le_pow_left₀ hΛ0 hΛi m) (pow_nonneg hΛ0 _) (by positivity)
          _ = U k' := by rw [hU]; ring
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k' _ ↦ ?_
      rw [hAb i hi1 k', Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      calc c i (p + k') * Env i * T.pl.N i ^ ((n + 1 + k' : ℕ) : ℝ) * (max (Lf i) 1) ^ m
          = c i (p + k') * (Env i * T.pl.N i ^ ((n + 1 + k' : ℕ) : ℝ) * (max (Lf i) 1) ^ m) := by
            ring
        _ ≤ c i (p + k') * U k' := mul_le_mul_of_nonneg_left (hX k') (hcn i hi _)
    have hkmax : ∀ k' ∈ Finset.range (2 * n + 5), ∀ p ∈ Finset.range (n + 2), p + k' <
        n + Layer.kmaxβ (T.pl.P l).β + 2 := by
      intro k' hk' p hp'
      have hk4 := Finset.mem_range.1 hk'; have hp2 := Finset.mem_range.1 hp'
      obtain ⟨-, -, -, -, -, -, -, hkm⟩ :=
        junkRatio_eventually_ring_aux_beta NStar Cr Cg T hT l l hl1 le_rfl
      have hm0 : (T.pl.P l).m0 = Tower.m0β (T.pl.P l).β := rfl
      have : n ≤ (T.pl.P l).m0 := by rw [hm0]; exact hnm0
      have h2 : 2 ≤ ((T.pl.P l).M + 1) * (2 * (T.pl.P l).M + 2) := by nlinarith
      have hmM : (T.pl.P l).m0 ≤ (T.pl.P l).M := by
        have h1 : ((T.pl.P l).m0 : ℝ) ≤ 1 / (8 * (T.pl.P l).β) := by
          unfold Layer.LayerParams.m0
          calc ((Nat.floor (1 / (8 * (T.pl.P l).β)) - 10 : ℕ) : ℝ) ≤
                (Nat.floor (1 / (8 * (T.pl.P l).β)) : ℝ) := by
                norm_num
            _ ≤ 1 / (8 * (T.pl.P l).β) := Nat.floor_le (by positivity)
        have h2' : 1 / (8 * (T.pl.P l).β) ≤ 1 / (T.pl.P l).β ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have h3 : 1 / (T.pl.P l).β ^ 2 ≤ ((T.pl.P l).M : ℝ) := by
          unfold Layer.LayerParams.M; exact Nat.le_ceil _
        exact_mod_cast (h1.trans (h2'.trans h3))
      have h3 : 2 * n + 2 ≤ ((T.pl.P l).M + 1) * (2 * (T.pl.P l).M + 2) := by nlinarith
      omega
    have hBsum : ∑ i ∈ Finset.Ico 1 l, (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') *
        (max (Lf i) 1) ^ m ≤
        ∑ k' ∈ Finset.range (2 * n + 5), ∑ _ ∈ Finset.range (n + 2),
          (JunkRatioR Cr K hK χ₀ hχ T n l * Np ^ (1 / 5 : ℝ)) * U k' := by
      calc ∑ i ∈ Finset.Ico 1 l, (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * (max (Lf i) 1) ^ m
          ≤ ∑ i ∈ Finset.Ico 1 l, ∑ k' ∈ Finset.range (2 * n + 5), ∑ p ∈ Finset.range (n + 2),
            c i (p + k') * U k' :=
            Finset.sum_le_sum hA
        _ = ∑ k' ∈ Finset.range (2 * n + 5), ∑ p ∈ Finset.range (n + 2),
            (∑ i ∈ Finset.Ico 1 l, c i (p + k')) * U k' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k' _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_mul]
        _ ≤ _ := by
            refine Finset.sum_le_sum fun k' hk' ↦ Finset.sum_le_sum fun p hp' ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (fanBridge_E_rows_s_unq_4_aux_junkSum NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle n l hl1
                (p + k') (hkmax k' hk' p hp')) (hU0 k')
    obtain ⟨Jb, -, hJb⟩ := fanBridge_E_rows_s_unq_4_aux_junkBound NStar Cr Cg K hK χ₀ hχ
        η hΘ.regR T hT n
    have hC : ∀ k' ∈ Finset.range (2 * n + 5),
        δl * ((JunkRatioR Cr K hK χ₀ hχ T n l * Np ^ (1 / 5 : ℝ)) * U k') ≤
        CZ * (T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k)) := by
      intro k' hk'
      have hk4 := Finset.mem_range.1 hk'
      have hx : ((n + 1 + k' : ℕ) : ℝ) ≤ 8 * n + 48 := by
        push_cast; linarith [show (k' : ℝ) ≤ 2 * n + 4 by exact_mod_cast (by omega)]
      have hz := hZ k hk l hl1 hlk hnm0 Zl hZl0 (by rw [hZl]) m hm ((n + 1 + k' : ℕ) : ℝ)
          (by positivity) hx Θ hΘ0 (by rw [hΘ']) δl hδl0 hδle
      obtain ⟨_, -⟩ := hJb l
      have hJle : JunkRatioR Cr K hK χ₀ hχ T n l * Np ^ (1 / 5 : ℝ) ≤
          (1 + JunkRatioR Cr K hK χ₀ hχ T n l) * Np ^ (1 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hNppos.le _)
      calc δl * ((JunkRatioR Cr K hK χ₀ hχ T n l * Np ^ (1 / 5 : ℝ)) * U k')
          ≤ δl * (((1 + JunkRatioR Cr K hK χ₀ hχ T n l) * Np ^ (1 / 5 : ℝ)) * U k') :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJle (hU0 k')) hδl0
        _ = δl * ((1 + JunkRatioR Cr K hK χ₀ hχ T n l) * Np ^ (1 / 5 : ℝ)) *
            (Zl ^ m * Θ * Np ^ ((n + 1 + k' : ℕ) : ℝ)) := by
            linarith
        _ ≤ CZ * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) := hz
        _ = CZ * (T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k)) := by ring
    have holder : δl * ∑ i ∈ Finset.Ico 1 l, (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') *
        (max (Lf i) 1) ^ m ≤
        ((2 * n + 5 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * CZ *
          (T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k)) := by
      calc δl * ∑ i ∈ Finset.Ico 1 l, (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') *
            (max (Lf i) 1) ^ m
          ≤ δl * ∑ k' ∈ Finset.range (2 * n + 5), ∑ _ ∈ Finset.range (n + 2),
            (JunkRatioR Cr K hK χ₀ hχ T n l * Np ^ (1 / 5 : ℝ)) * U k' :=
            mul_le_mul_of_nonneg_left hBsum hδl0
        _ = ∑ k' ∈ Finset.range (2 * n + 5), ∑ _ ∈ Finset.range (n + 2),
            δl * ((JunkRatioR Cr K hK χ₀ hχ T n l * Np ^ (1 / 5 : ℝ)) * U k') := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k' _ ↦ ?_; rw [Finset.mul_sum]
        _ ≤ ∑ _ ∈ Finset.range (2 * n + 5), ∑ _ ∈ Finset.range (n + 2),
            CZ * (T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k)) :=
            Finset.sum_le_sum fun k' hk' ↦ Finset.sum_le_sum fun p _ ↦ hC k' hk'
        _ = ((2 * n + 5 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * CZ *
            (T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k)) := by
            cas
    have hmax1 : 1 ≤ max 1 CU := le_max_left _ _
    have hpowm : (max 1 CU) ^ m ≤ (max 1 CU) ^ (n + 1) := pow_le_pow_right₀ hmax1 hm
    have hsum : δl * ((∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') + ∑ i ∈ Finset.Ico 1 l,
        (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * (max (Lf i) 1) ^ m) ≤
        (CB + ((2 * n + 5 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * CZ) *
          (T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k)) := by
      linarith
    calc LHS l m = C₁ * (max 1 CU) ^ m * (δl * ((∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') +
          ∑ i ∈ Finset.Ico 1 l, (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * (max (Lf i) 1) ^
            m)) := by rw [hLHS, hδl]; ring
      _ ≤ C₁ * (max 1 CU) ^ (n + 1) *
          ((CB + ((2 * n + 5 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * CZ) *
            (T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpowm hC₁) hsum (mul_nonneg hδl0 (hbr0 l m))
            (by positivity)
      _ = Cstr * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) := by rw [hCstr]; ring
      _ ≤ (Cstr + Cexc) * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) := by
          have := ht0; nlinarith [hCexc0]
  · push Not at hll
    have hlmem : l ∈ Finset.Ico 1 l₀ := Finset.mem_Ico.2 ⟨hl1, hll⟩
    have hmmem : m ∈ Finset.range (n + 2) := Finset.mem_range.2 (by omega)
    have hterm : |LHS l m / (T.pl.psi0 (l + 1) * T.pl.varpiS l)| +
        |LHS l m / (T.pl.psi0 l * T.pl.varpiS (l - 1))| ≤ Cexc := by
      have h1 : |LHS l m / (T.pl.psi0 (l + 1) * T.pl.varpiS l)| +
          |LHS l m / (T.pl.psi0 l * T.pl.varpiS (l - 1))| ≤
          ∑ m' ∈ Finset.range (n + 2),
            (|LHS l m' / (T.pl.psi0 (l + 1) * T.pl.varpiS l)| +
              |LHS l m' / (T.pl.psi0 l * T.pl.varpiS (l - 1))|) :=
        Finset.single_le_sum (f := fun m' ↦ |LHS l m' / (T.pl.psi0 (l + 1) * T.pl.varpiS l)| +
          |LHS l m' / (T.pl.psi0 l * T.pl.varpiS (l - 1))|)
          (fun m' _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) hmmem
      refine h1.trans ?_
      rw [hCexc]
      exact Finset.single_le_sum (f := fun l' ↦ ∑ m' ∈ Finset.range (n + 2),
          (|LHS l' m' / (T.pl.psi0 (l' + 1) * T.pl.varpiS l')| +
            |LHS l' m' / (T.pl.psi0 l' * T.pl.varpiS (l' - 1))|))
        (fun l' _ ↦ Finset.sum_nonneg fun m' _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) hlmem
    rcases Nat.lt_or_ge k l with hkl | hkl
    · have hl : l = k + 1 := by omega
      have hmin : min l k = k := by omega
      have ht : T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) =
          T.pl.psi0 l * T.pl.varpiS (l - 1) := by
        cas
      have htpos : 0 < T.pl.psi0 l * T.pl.varpiS (l - 1) := by rw [← ht]; exact ht0
      have e : LHS l m = (LHS l m / (T.pl.psi0 l * T.pl.varpiS (l - 1))) *
          (T.pl.psi0 l * T.pl.varpiS (l - 1)) :=
        (div_mul_cancel₀ (LHS l m) htpos.ne').symm
      calc LHS l m = (LHS l m / (T.pl.psi0 l * T.pl.varpiS (l - 1))) *
            (T.pl.psi0 l * T.pl.varpiS (l - 1)) := e
        _ ≤ Cexc * (T.pl.psi0 l * T.pl.varpiS (l - 1)) :=
            mul_le_mul_of_nonneg_right
              ((le_abs_self _).trans
                (by linarith [abs_nonneg (LHS l m / (T.pl.psi0 (l + 1) * T.pl.varpiS l))])) htpos.le
        _ ≤ (Cstr + Cexc) * (T.pl.psi0 l * T.pl.varpiS (l - 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) htpos.le
        _ = (Cstr + Cexc) * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) := by rw [mul_assoc, ht]
    · have hmin : min l k = l := min_eq_left hkl
      have ht : T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) =
          T.pl.psi0 (l + 1) * T.pl.varpiS l := by rw [hmin]
      have htpos : 0 < T.pl.psi0 (l + 1) * T.pl.varpiS l := by rw [← ht]; exact ht0
      have e : LHS l m = (LHS l m / (T.pl.psi0 (l + 1) * T.pl.varpiS l)) *
          (T.pl.psi0 (l + 1) * T.pl.varpiS l) :=
        (div_mul_cancel₀ (LHS l m) htpos.ne').symm
      calc LHS l m = (LHS l m / (T.pl.psi0 (l + 1) * T.pl.varpiS l)) *
            (T.pl.psi0 (l + 1) * T.pl.varpiS l) := e
        _ ≤ Cexc * (T.pl.psi0 (l + 1) * T.pl.varpiS l) :=
            mul_le_mul_of_nonneg_right
              ((le_abs_self _).trans
                (by linarith [abs_nonneg (LHS l m / (T.pl.psi0 l * T.pl.varpiS (l - 1)))])) htpos.le
        _ ≤ (Cstr + Cexc) * (T.pl.psi0 (l + 1) * T.pl.varpiS l) :=
          mul_le_mul_of_nonneg_right (by linarith) htpos.le
        _ = (Cstr + Cexc) * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) := by rw [mul_assoc, ht]

/-- The same bracket bound in its second form. -/
theorem fanBridge_E_rows_s_unq_4_aux_bracketBoundAE25 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (n : ℕ) (Kc : ℝ) (hKc : 1 ≤ Kc) (Lf : ℕ → ℝ) (Ab : ℕ → ℕ → ℝ)
    (hLf : ∀ i, 1 ≤ i → Lf i ≤ Kc * envU Cg T n i)
    (hAb : ∀ i, 1 ≤ i → ∀ k', Ab i k' =
      (∑ p ∈ Finset.range (n + 2), CfR Cr K hK χ₀ hχ T i (p + k') *
      Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i (p + k')) * (T.pl.nu i * (T.pl.P i).thetaPark) *
        T.pl.N i ^ ((n + 1 + k' : ℕ) : ℝ))
    (hAb0 : ∀ k k', Ab 0 k = Ab 0 k') (hAbnn : ∀ i k, 0 ≤ Ab i k) (C₁ CU : ℝ) (hC₁ : 0 ≤ C₁)
    (δf : ℕ → ℝ) (Cδ : ℝ) (hCδ : 0 ≤ Cδ) (hδf0 : ∀ l, 1 ≤ l → 0 ≤ δf l)
    (hδfN : ∀ l, 1 ≤ l → n ≤ Tower.m0β (T.pl.P l).β →
      δf l ≤ Cδ * T.pl.N l ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2) :
    ∃ Cfin : ℝ, 0 ≤ Cfin ∧ ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k + 1 → ∀ m ≤ n + 1,
      C₁ * (max 1 CU) ^ m * δf l *
        ((∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') +
          ∑ i ∈ Finset.Ico 1 l, (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * (max (Lf i) 1) ^ m) ≤
      Cfin * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k) := by
  have hEnv : ∀ k l i, 1 ≤ k → l ≤ k + 1 → 1 ≤ i → i < l → T.pl.nu i * (T.pl.P i).thetaPark ≤
      Real.sqrt κc * T.pl.N (l - 1) ^ (1 / 80 : ℝ) :=
    fun k l i hk hlk hi hil ↦
      (fanBridge_E_rows_s_unq_4_aux_uniformize NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hcore n k l
        i hk hlk hi hil
      Kc (zero_le_one.trans hKc)).2.2.2.2.2
  exact fanBridge_E_rows_s_unq_4_aux_bracketBoundA25 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hcore n
      Kc hKc Lf Ab hLf
    (fun i ↦ T.pl.nu i * (T.pl.P i).thetaPark) (Real.sqrt κc) (Real.sqrt_nonneg _) hEnv hAb hAb0
      hAbnn C₁ CU hC₁
    δf Cδ hCδ hδf0 hδfN

/-- The bracket bound of the swirl gradient terms is at most `Cfin ψ₀² A_grad`. -/
theorem fanBridge_E_rows_s_unq_4_aux_bracketBoundAG25 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (n : ℕ) (Kc : ℝ) (hKc : 1 ≤ Kc) (Lf : ℕ → ℝ) (Ab : ℕ → ℕ → ℝ)
    (hLf : ∀ i, 1 ≤ i → Lf i ≤ Kc * envU Cg T n i)
    (hAb : ∀ i, 1 ≤ i → ∀ k', Ab i k' =
      (∑ p ∈ Finset.range (n + 2), CfR Cr K hK χ₀ hχ T i (p + k') *
      Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i (p + k')) * (T.pl.P i).thetaPark * T.pl.N i ^
        ((n + 1 + k' : ℕ) : ℝ))
    (hAb0 : ∀ k k', Ab 0 k = Ab 0 k') (hAbnn : ∀ i k, 0 ≤ Ab i k) (C₁ Kw D AΓ : ℝ) (hC₁ : 0 ≤ C₁)
    (hAΓ : 0 ≤ AΓ) (δf : ℕ → ℝ) (Cδ : ℝ) (hCδ : 0 ≤ Cδ) (hδf0 : ∀ l, 1 ≤ l → 0 ≤ δf l)
    (hδfN : ∀ l, 1 ≤ l → n ≤ Tower.m0β (T.pl.P l).β →
      δf l ≤ Cδ * T.pl.N l ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2) :
    ∃ Cfin : ℝ, 0 ≤ Cfin ∧ ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k → ∀ m ≤ n + 1, ∀ a' : ℝ,
      T.pl.Aflat l / 2 ≤ T.pl.Agrad l a' →
      (max 1 Kw) ^ m * (max 1 D) ^ (2 * m) * δf l *
        (AΓ + C₁ * ((∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') +
          ∑ i ∈ Finset.Ico 1 l, (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * (max (Lf i) 1) ^ m)) ≤
      Cfin * (T.pl.psi0 (l + 1) ^ 2 * T.pl.Agrad l a') := by
  obtain ⟨-, -, _, -, -, -, -, -, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hEnv : ∀ k l i, 1 ≤ k → l ≤ k + 1 → 1 ≤ i → i < l → (T.pl.P i).thetaPark ≤
      1 * T.pl.N (l - 1) ^ (1 / 80 : ℝ) :=
    fun k l i hk hlk hi hil ↦
      (fanBridge_E_rows_s_unq_4_aux_uniformize NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hcore n k l
        i hk hlk hi hil
      Kc (zero_le_one.trans hKc)).2.2.2.2.1
  obtain ⟨Cb, hCb0, hBr⟩ :=
    fanBridge_E_rows_s_unq_4_aux_bracketBoundA25 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hcore n
        Kc hKc Lf Ab hLf
    (fun i ↦ (T.pl.P i).thetaPark) 1 zero_le_one hEnv hAb hAb0 hAbnn C₁ Kw hC₁ δf Cδ hCδ hδf0 hδfN
  have hLf' : ∀ i : ℕ, 1 ≤ i → (fun _ : ℕ ↦ (0 : ℝ)) i ≤ Kc * envU Cg T n i := by
    intro i hi
    obtain ⟨hNei, -, -, -, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle i hi
    have hN1 : 1 ≤ T.pl.N i := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNei
    have hun0 : 0 ≤ envU Cg T n i := by
      unfold envU
      have hK0 : 0 ≤ Layer.Kreg n (T.pl.P i).β := by unfold Layer.Kreg; positivity
      obtain ⟨-, hNp1, -, -, -, -⟩ :=
        Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle i hi
      exact mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg (Real.log_nonneg hN1) _))
          (pow_nonneg (by linarith) 3)
    exact mul_nonneg (zero_le_one.trans hKc) hun0
  obtain ⟨Ca, hCa0, hAr⟩ :=
    fanBridge_E_rows_s_unq_4_aux_bracketBoundA25 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hcore n Kc
        hKc (fun _ ↦ 0)
    (fun i _ ↦ if i = 0 then (1 : ℝ) else 0) hLf' (fun _ ↦ 0) 0 le_rfl
    (fun k l i _ _ _ _ ↦ by rw [zero_mul])
    (fun i hi k' ↦ by grind)
    (fun _ _ ↦ rfl) (fun i _ ↦ by split_ifs <;> norm_num) AΓ Kw hAΓ δf Cδ hCδ hδf0 hδfN
  obtain ⟨CG, hCG0, hG⟩ := fanBridge_E_rows_s_unq_4_aux_currencyG_conv NStar Cr Cg K hK χ₀ hχ η T hT
  refine ⟨(max 1 D) ^ (2 * (n + 1)) * (Ca + Cb) * CG, by positivity, ?_⟩
  intro k hk l hl1 hlk m hm a' hA
  have hlk' : l ≤ k + 1 := by omega
  have hmin : min l k = l := min_eq_left hlk
  have hδ0 : 0 ≤ δf l := hδf0 l hl1
  have hpiece2 : C₁ * (max 1 Kw) ^ m * δf l * ((∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') +
      ∑ i ∈ Finset.Ico 1 l, (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * (max (Lf i) 1) ^ m) ≤
        Cb * (T.pl.psi0 (l + 1) * T.pl.varpiS l) := by
    grind
  have hpiece1 : (max 1 Kw) ^ m * δf l * AΓ ≤ Ca * (T.pl.psi0 (l + 1) * T.pl.varpiS l) := by
    have h := hAr k hk l hl1 hlk' m hm
    rw [hmin] at h
    have hbr : (∑ k' ∈ Finset.range (2 * n + 5), (fun i _ ↦ if i = 0 then (1 : ℝ) else 0) 0 k') +
        ∑ i ∈ Finset.Ico 1 l, (∑ k' ∈ Finset.range (2 * n + 5),
          (fun i _ ↦ if i = 0 then (1 : ℝ) else 0) i k') *
          (max ((fun _ : ℕ ↦ (0 : ℝ)) i) 1) ^ m = (2 * n + 5 : ℕ) := by norm_num
    rw [hbr] at h
    have hn4 : (1 : ℝ) ≤ ((2 * n + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 5)
    calc (max 1 Kw) ^ m * δf l * AΓ = AΓ * (max 1 Kw) ^ m * δf l * 1 := by ring
      _ ≤ AΓ * (max 1 Kw) ^ m * δf l * ((2 * n + 5 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hn4 (by positivity)
      _ ≤ Ca * T.pl.psi0 (l + 1) * T.pl.varpiS l := h
      _ = Ca * (T.pl.psi0 (l + 1) * T.pl.varpiS l) := by ring
  have hbr0 : 0 ≤ (∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') +
      ∑ i ∈ Finset.Ico 1 l, (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * (max (Lf i) 1) ^ m :=
    add_nonneg (Finset.sum_nonneg fun k' _ ↦ hAbnn 0 k')
      (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Finset.sum_nonneg fun k' _ ↦ hAbnn i k') (pow_nonneg (by positivity) _))
  have hD1 : 1 ≤ max 1 D := le_max_left _ _
  have hDm : (max 1 D) ^ (2 * m) ≤ (max 1 D) ^ (2 * (n + 1)) := pow_le_pow_right₀ hD1 (by omega)
  have hconv := hG l a' hA
  calc (max 1 Kw) ^ m * (max 1 D) ^ (2 * m) * δf l * (AΓ +
      C₁ * ((∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') +
          ∑ i ∈ Finset.Ico 1 l, (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * (max (Lf i) 1) ^ m))
      = (max 1 D) ^ (2 * m) * ((max 1 Kw) ^ m * δf l * AΓ + C₁ * (max 1 Kw) ^ m * δf l *
          ((∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') + ∑ i ∈ Finset.Ico 1 l,
            (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * (max (Lf i) 1) ^ m)) := by ring
    _ ≤ (max 1 D) ^ (2 * (n + 1)) * (Ca * (T.pl.psi0 (l + 1) * T.pl.varpiS l) +
        Cb * (T.pl.psi0 (l + 1) * T.pl.varpiS l)) := by
        apply mul_le_mul hDm (add_le_add hpiece1 hpiece2) (by positivity) (by positivity)
    _ = (max 1 D) ^ (2 * (n + 1)) * (Ca + Cb) * (T.pl.psi0 (l + 1) * T.pl.varpiS l) := by ring
    _ ≤ (max 1 D) ^ (2 * (n + 1)) * (Ca + Cb) * (CG * (T.pl.psi0 (l + 1) ^ 2 * T.pl.Agrad l a')) :=
        mul_le_mul_of_nonneg_left hconv (by positivity)
    _ = (max 1 D) ^ (2 * (n + 1)) * (Ca + Cb) * CG *
        (T.pl.psi0 (l + 1) ^ 2 * T.pl.Agrad l a') := by ring

end SolutionConstruction
end Ring
end EulerBlowup
