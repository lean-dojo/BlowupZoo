/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanErrors.StructGauge
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth

public import EulerBlowup.SolutionConstruction.FanRing.ErrVBase
import CAS.CEGA
import EulerBlowup.SolutionConstruction.FanRing.Identity.ClosedForm

/-!
# The error rows of the fan

The error rows of the fan (`fan_err_rows_ring`): every time derivative of the site velocity
gradient error of a layer is bounded by the fan weights, after converting the layer error sizes
(`fan_err_rows_ring_s_for_2_aux_conv`). Along a fan step the time derivatives of the true strain
of each stage obey the same kind of bound (`fan_step_strue_ring`).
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

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {K : (R2 → ℝ) → R2 → R2}
    {b : Tower.RingBaseParams g}

/-- Conversion of the layer error sizes: the powers `N_m^(-3β/2)` and `N_m^(-7β/2)` times
`ν |Theta|` are bounded by multiples of `ψ₀ varpiS`, `ψ₀²` and `ψ₀³ varpiS`. -/
private theorem fan_err_rows_ring_s_for_2_aux_conv (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k, 1 ≤ k → ∀ m, 1 ≤ m → m ≤ k → ∀ t' ∈ T.pl.I k,
      T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)) * (T.pl.nu m * |T.pl.Theta m t'|) ≤
        D * (T.pl.psi0 (m + 1) * T.pl.varpiS m) ∧
      T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)) ≤ D * T.pl.psi0 (m + 1) ^ 2 ∧
      T.pl.N m ^ (-((3 / 2 + 2) * (T.pl.P m).β)) * (T.pl.nu m * |T.pl.Theta m t'|) ≤
        D * (T.pl.psi0 (m + 1) ^ 3 * T.pl.varpiS m) := by
  have hκ := hT.kpos
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨C₁, hC₁⟩ := hFS.sigma_psi
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  set B : ℝ := max 1 C₁
  have hB1 : 1 ≤ B := le_max_left _ _
  set D : ℝ := 16 * Cs ^ 2 * B with hDdef
  have hD0 : 0 ≤ D := by rw [hDdef]; positivity
  have hCsD : Cs ≤ D := by rw [hDdef]; nlinarith
  have h16D : 16 * Cs * B ≤ D := by rw [hDdef]; nlinarith
  refine ⟨D, hD0, fun k hk m hm1 hmk t' ht' ↦ ?_⟩
  obtain ⟨hAflat, _, _, hAf4, hνΘ, _, hNpg, hNe⟩ :=
    fanBridge_dict NStar Cr Cg K hK χ₀ hχ η T hT hCrle hcore k hk m hm1 hmk t' ht'
  set N : ℝ := T.pl.N m
  set β : ℝ := (T.pl.P m).β
  have hβ : 0 < β := (T.pl.P m).β_pos
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNpos : 0 < N := by linarith
  have hψ : 0 < T.pl.psi0 (m + 1) := (hFS.pos m).1
  have hϖ : 0 < T.pl.varpiS m := (hFS.pos m).2
  have hAge1 : 1 ≤ T.pl.Aflat m :=
    SolutionConstruction.fan_err_rows_aux_Aflat_ge NStar T.pl hT.toCore m
  have hsqA1 : 1 ≤ Real.sqrt (T.pl.Aflat m) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hAge1
  have hsz : N ^ (-(3 / 2 * β)) * Real.sqrt (T.pl.Aflat m) ≤ Cs * T.pl.psi0 (m + 1) ^ 2 :=
    hsize m hm1
  have hX0 : 0 ≤ N ^ (-(3 / 2 * β)) := Real.rpow_nonneg hNpos.le _
  have h2 : N ^ (-(3 / 2 * β)) ≤ Cs * T.pl.psi0 (m + 1) ^ 2 := by
    calc N ^ (-(3 / 2 * β)) = N ^ (-(3 / 2 * β)) * 1 := (mul_one _).symm
      _ ≤ N ^ (-(3 / 2 * β)) * Real.sqrt (T.pl.Aflat m) := mul_le_mul_of_nonneg_left hsqA1 hX0
      _ ≤ Cs * T.pl.psi0 (m + 1) ^ 2 := hsz
  have hσ : T.pl.sigmaFlat m = Real.sqrt κc * Real.sqrt (T.pl.Aflat m) := by
    unfold TowerData.sigmaFlat; exact Real.sqrt_mul hκ.le _
  have hw : T.pl.psi0 (m + 1) * T.pl.sigmaFlat m ≤ B * T.pl.varpiS m := by
    calc T.pl.psi0 (m + 1) * T.pl.sigmaFlat m = T.pl.sigmaFlat m * T.pl.psi0 (m + 1) := mul_comm _ _
      _ ≤ C₁ * T.pl.varpiS m := (hC₁ m).1
      _ ≤ B * T.pl.varpiS m := mul_le_mul_of_nonneg_right (le_max_right _ _) hϖ.le
  have h1 : N ^ (-(3 / 2 * β)) * (T.pl.nu m * |T.pl.Theta m t'|) ≤
      16 * Cs * B * (T.pl.psi0 (m + 1) * T.pl.varpiS m) := by
    have hs2 : Real.sqrt 2 ≤ 2 := by norm_num
    calc N ^ (-(3 / 2 * β)) * (T.pl.nu m * |T.pl.Theta m t'|)
        ≤ N ^ (-(3 / 2 * β)) * (8 * Real.sqrt 2 * Real.sqrt κc * T.pl.Aflat m) :=
          mul_le_mul_of_nonneg_left hνΘ hX0
      _ = 8 * Real.sqrt 2 * Real.sqrt κc * Real.sqrt (T.pl.Aflat m) *
          (N ^ (-(3 / 2 * β)) * Real.sqrt (T.pl.Aflat m)) := by
          grind
      _ ≤ 8 * 2 * Real.sqrt κc * Real.sqrt (T.pl.Aflat m) * (Cs * T.pl.psi0 (m + 1) ^ 2) :=
          mul_le_mul (by gcongr) hsz (mul_nonneg hX0 (Real.sqrt_nonneg _)) (by positivity)
      _ = 16 * Cs * T.pl.psi0 (m + 1) *
          (T.pl.psi0 (m + 1) * (Real.sqrt κc * Real.sqrt (T.pl.Aflat m))) := by ring
      _ = 16 * Cs * T.pl.psi0 (m + 1) * (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) := by rw [hσ]
      _ ≤ 16 * Cs * T.pl.psi0 (m + 1) * (B * T.pl.varpiS m) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = 16 * Cs * B * (T.pl.psi0 (m + 1) * T.pl.varpiS m) := by ring
  have hcur0 : 0 ≤ T.pl.psi0 (m + 1) * T.pl.varpiS m := mul_nonneg hψ.le hϖ.le
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right h16D hcur0),
      h2.trans (mul_le_mul_of_nonneg_right hCsD (pow_nonneg hψ.le 2)), ?_⟩
  have hsplit : N ^ (-((3 / 2 + 2) * β)) = N ^ (-(2 * β)) * N ^ (-(3 / 2 * β)) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have h2b : N ^ (-(2 * β)) ≤ Cs * T.pl.psi0 (m + 1) ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)).trans h2
  calc N ^ (-((3 / 2 + 2) * β)) * (T.pl.nu m * |T.pl.Theta m t'|)
      = N ^ (-(2 * β)) * (N ^ (-(3 / 2 * β)) * (T.pl.nu m * |T.pl.Theta m t'|)) := by
        rw [hsplit, mul_assoc]
    _ ≤ (Cs * T.pl.psi0 (m + 1) ^ 2) * (16 * Cs * B * (T.pl.psi0 (m + 1) * T.pl.varpiS m)) :=
        mul_le_mul h2b h1 (mul_nonneg hX0
          (mul_nonneg (by unfold TowerData.nu; positivity) (abs_nonneg _))) (by positivity)
    _ = D * (T.pl.psi0 (m + 1) ^ 3 * T.pl.varpiS m) := by rw [hDdef]; ring

/-- The error rows of the fan: every time derivative of the site velocity gradient errors, the swirl
gradient errors and the related layer errors is bounded by the fan weights `Ufan`. -/
theorem fan_err_rows_ring (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (n : ℕ)
    (hsiteRows : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k n) :
    ∃ C : ℝ, ∀ i ≤ n + 1, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' ≤ k → n ≤ (T.pl.P l').m0 →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar → T.pl.manStart (l' + 1) ≤ t' →
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
            Layer.shearCLM (T.pl.xi l' s))
          (Ici 0) t'‖ ≤
            C * T.pl.psi0 (l' + 1) * T.pl.varpiS l' * T.pl.Ufan l' k i ∧
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s) (Ici 0) t'‖ ≤
            C * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Agrad l' t' * T.pl.Ufan l' k i ∧
        |iteratedDerivWithin i
            (fun s ↦ inner ℝ (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)
              ((Reg.siteD T.pl l' s) (perp (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)))) (Ici 0) t'| ≤
            C * T.pl.psi0 (l' + 1) ^ 3 * T.pl.varpiS l' * T.pl.Ufan l' k i := by
  obtain ⟨C, hC0, hsr⟩ := hsiteRows
  obtain ⟨D, _, hconv⟩ := fan_err_rows_ring_s_for_2_aux_conv NStar Cr Cg K hK χ₀ hχ η
      T hT hCrle hcore
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  refine ⟨C * D, fun i hi k hk l' hl'1 hl'k hguard t' ht' htT hman ↦ ?_⟩
  have hS := hsr k hk
  have htI : t' ∈ T.pl.I k := ⟨ht'.1, ht'.2.le⟩
  obtain ⟨c1, c2, c3⟩ := hconv k hk l' hl'1 hl'k t' htI
  have hU : 0 < T.pl.Ufan l' k i := hFS.U_pos l' k i hl'k
  have hA : 0 ≤ T.pl.Agrad l' t' := by unfold TowerData.Agrad; positivity
  refine ⟨?_, ?_, ?_⟩
  · calc ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
            Layer.shearCLM (T.pl.xi l' s))
          (Ici 0) t'‖
        ≤ C * (T.pl.N l' ^ (-(3 / 2 * (T.pl.P l').β)) * (T.pl.nu l' * |T.pl.Theta l' t'|)) *
          T.pl.Ufan l' k i :=
          hS.siteD i hi l' hl'1 hl'k hguard t' ht' htT hman
      _ ≤ C * (D * (T.pl.psi0 (l' + 1) * T.pl.varpiS l')) * T.pl.Ufan l' k i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c1 hC0) hU.le
      _ = C * D * T.pl.psi0 (l' + 1) * T.pl.varpiS l' * T.pl.Ufan l' k i := by ring
  · calc ‖iteratedDerivWithin i (fun s ↦
          Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s) (Ici 0) t'‖
        ≤ C * (T.pl.N l' ^ (-(3 / 2 * (T.pl.P l').β)) * T.pl.Agrad l' t') * T.pl.Ufan l' k i :=
          hS.siteG i hi l' hl'1 hl'k hguard t' ht' htT hman
      _ ≤ C * (D * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Agrad l' t') * T.pl.Ufan l' k i :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c2 hA) hC0) hU.le
      _ = C * D * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Agrad l' t' * T.pl.Ufan l' k i := by ring
  · calc |iteratedDerivWithin i
            (fun s ↦ inner ℝ (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)
              ((Reg.siteD T.pl l' s) (perp (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)))) (Ici 0) t'|
        ≤ C * (T.pl.N l' ^ (-((3 / 2 + 2) * (T.pl.P l').β)) * (T.pl.nu l' * |T.pl.Theta l' t'|)) *
          T.pl.Ufan l' k i :=
          hS.cross i hi l' hl'1 hl'k hguard t' ht' htT hman
      _ ≤ C * (D * (T.pl.psi0 (l' + 1) ^ 3 * T.pl.varpiS l')) * T.pl.Ufan l' k i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c3 hC0) hU.le
      _ = C * D * T.pl.psi0 (l' + 1) ^ 3 * T.pl.varpiS l' * T.pl.Ufan l' k i := by ring

set_option maxHeartbeats 800000 in
-- 252469 heartbeats: 5 `nlinarith`, 14 `linarith`, 10 `omega`; 210-line proof, 33-line statement
/-- Along a fan step, the `(a+1)`-th time derivative of the true strain of each stage is bounded. -/
theorem fan_step_strue_ring (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (a : ℕ) (hfan : FanBoundsR T a)
    (hconj : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
        ContDiffOn ℝ ∞ (T.conjFactor l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd Mc (fun i ↦ T.pl.Ufan lam k i) (a + 1) (T.conjFactor l') (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) (a + 1)
          (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b'))
    (hEpl' : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam → l' ≤ k → (l' = k → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
          Layer.shearCLM (T.pl.xi l' s)) (Icc a' b') ∧
        ∀ i j : Fin 2, Kit.Weight.Bdd (C * T.pl.psi0 (l' + 1) * T.pl.varpiS l')
          (fun i ↦ T.pl.Ufan lam k i) (a + 1)
          (fun s ↦
            inner ℝ (e i) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
              Layer.shearCLM (T.pl.xi l' s)) (e j))) (Icc a' b'))
    (htilt' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i) :
    ∃ C : ℝ, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin (a + 1) (T.pl.Strue k) (Ici 0) t'| ≤ C := by
  classical
  obtain ⟨_, _, hpos, ⟨Cσ, hσ⟩, _, ⟨CU, hU⟩, hcur_eq, hterm, _, -, -, hlast⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨Csum, hsumC0⟩ := hlast (a + 1)
  obtain ⟨thr4, Kc, _, _⟩ := hΘ.nring
  obtain ⟨C1, h1⟩ := htilt'
  obtain ⟨CE, _, hE⟩ := hEpl'
  obtain ⟨Mc, hMc0, hMc⟩ := hconj
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hCU : 0 < CU := (hU 0 0 le_rfl).K_pos
  set P : ℝ := |C1| with hP
  set cbar : ℝ := 16 * 4 ^ (a + 1) * CU ^ 2 *
      ((2 * P + 1) ^ 4 * ((2 ^ (a + 1) * CU * (4 * P ^ 2 + 1) + 1) ^ (a + 1)) ^ 2)
    with hcbar
  have hP0 : 0 ≤ P := abs_nonneg _
  have hcbar0 : 0 ≤ cbar := by rw [hcbar]; positivity
  have hCσ0 : 0 ≤ Cσ := by
    have h := (hσ 0).1
    have : 0 < T.pl.sigmaFlat 0 * T.pl.psi0 (0 + 1) := mul_pos (hpos 0).2.2 (hpos 0).1
    nlinarith [(hpos 0).2.1]
  refine ⟨cbar * (Mc * P ^ 2 * Cσ + |CE|) * Csum, ?_⟩
  intro k hk t' ht'
  have htk0 : 0 < T.pl.t k := by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  have htk1 : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  have htkk : T.pl.t k < T.pl.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  obtain ⟨a₀, ha₀, hsm, hSsm⟩ := hfan.smooth k hk
  set a₁ : ℝ := max a₀ (T.pl.t k / 2)
  have ha₁0 : 0 ≤ a₁ := le_trans (by linarith) (le_max_right _ _)
  have ha₁k : a₁ < T.pl.t k := max_lt ha₀ (by linarith)
  have hsub₁ : Icc a₁ (T.pl.t (k + 1)) ⊆ Icc a₀ (T.pl.t (k + 1)) :=
    Icc_subset_Icc (le_max_left _ _) le_rfl
  refine fan_kit_aux_glue (f := T.pl.Strue k)
      (i := a + 1) ha₁0 ha₁k htkk (hSsm.mono hsub₁) ?_ t' ht'
  intro a' b' hka hab hbk x hx
  have hJ : ∀ y ∈ Icc a' b', y ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) ∧ y < T.pl.Tstar ∧
      y ∈ Ico (T.pl.t k) (T.pl.t (k + 1)) ∧ 0 ≤ y :=
    fun y hy ↦ ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, by linarith [hy.2],
      ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      by linarith [hy.1]⟩
  set a₂ : ℝ := (T.pl.t k + a') / 2 with ha₂
  have ha₂k : T.pl.t k < a₂ := by rw [ha₂]; linarith
  have ha₂a : a₂ < a' := by rw [ha₂]; linarith
  have ha₂0 : 0 ≤ a₂ := by linarith
  have hsub₂ : Icc a₂ (T.pl.t (k + 1)) ⊆ Icc a₀ (T.pl.t (k + 1)) :=
    Icc_subset_Icc (by linarith) le_rfl
  have hsubJ : Icc a' b' ⊆ Icc a₂ (T.pl.t (k + 1)) := Icc_subset_Icc ha₂a.le hbk.le
  have hne : ∀ l', l' ≤ k + 1 → ∀ y ∈ Icc a' b', T.pl.xiN l' y ≠ 0 := by
    intro l' hl' y hy
    rcases Nat.eq_zero_or_pos l' with h0 | hl1
    · subst h0; intro h
      have hn := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl y).1
      rw [h, norm_zero] at hn; exact zero_ne_one hn
    · exact (fanBridge_site_readers NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode k).1 l' hl1 hl' y
        ⟨(hSF.t_strictMono.monotone (show l' - 1 ≤ k by omega)).trans
          (hJ y hy).1.1.le, (hJ y hy).1.2.le⟩
  set G : ℕ → ℝ → ℝ := fun l' u ↦
      inner ℝ (unitVec (T.pl.xiN k u))
      ((Reg.siteD T.pl l' u) (perp (unitVec (T.pl.xiN k u)))) with hG
  have hEq : EqOn (T.pl.Strue k) (fun u ↦ -∑ l' ∈ Finset.range k, G l' u) (Icc a' b') := by
    intro u hu
    obtain ⟨-, -, -, -, hD, -⟩ :=
      fan_ident_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk u (hJ u hu).1 (hJ u hu).2.1
    have hxk0 : T.pl.xiN k u ≠ 0 := hne k (by omega) u hu
    have hS : T.pl.Strue k u = -inner ℝ (unitVec (T.pl.xiN k u))
        ((T.pl.Dlt k u - deriv T.pl.ψ u • (Jop : R2 →L[ℝ] R2))
          (perp (unitVec (T.pl.xiN k u)))) := by
      have hn : ‖T.pl.xiN k u‖ ≠ 0 := norm_ne_zero_iff.2 hxk0
      unfold Tower.TowerData.Strue unitVec
      rw [one_div, Tower.frame2D_facts_aux_perp_smul, map_smul, inner_smul_left, inner_smul_right,
        sub_apply, smul_apply, TowerEstimates.classM_rates_J_aux]
      simp only [conj_trivial]
      field_simp
    simp only [hG]
    rw [hS, sub_apply, smul_apply, inner_sub_right, inner_smul_right,
      hD k (by omega), fan_kit_aux_Jframe _ (hne k (by omega) u hu)]
    ring
  rw [iteratedDerivWithin_congr hEq hx]
  have hψle : ∀ l', l' ≤ k → T.pl.psi0 (l' + 1) ≤ 1 := by
    intro l' _
    exact (fanBridge_psi0_le_one NStar Cr Cg K hK χ₀ hχ η T hT l').trans (by norm_num)
  have hterm_bd : ∀ l' ∈ Finset.range k,
      ContDiffOn ℝ ∞ (G l') (Icc a' b') ∧
      Kit.Weight.Bdd (cbar * (Mc * P ^ 2 * Cσ + |CE|) * (T.pl.varpiS l' * T.pl.psi0 (l' + 1)))
        (fun i ↦ T.pl.Ufan l' k i) (a + 1) (G l') (Icc a' b') := by
    intro l' hl'r
    have hl'k : l' < k := Finset.mem_range.1 hl'r
    have hl' : l' ≤ k := hl'k.le
    have hψ : 0 < T.pl.psi0 (l' + 1) := (hpos l').1
    have hϖ : 0 < T.pl.varpiS l' := (hpos l').2.1
    have hσp : 0 < T.pl.sigmaFlat l' := (hpos l').2.2
    have hψ1 : T.pl.psi0 (l' + 1) ≤ 1 := hψle l' hl'
    have hUK : Kit.Weight.SubMult CU (fun i ↦ T.pl.Ufan l' k i) := hU l' k hl'
    have hU0 : 1 ≤ T.pl.Ufan l' k 0 := by
      have h := hterm l' k 0 hl' l' (Finset.mem_Icc.2 ⟨le_rfl, hl'⟩)
      rw [pow_zero, mul_one] at h
      exact le_of_mul_le_mul_left (by linarith) hψ
    obtain ⟨hτC', _, -, -⟩ := hsm l' hl'
    obtain ⟨hτCk, -, -, -⟩ := hsm k le_rfl
    have ha'k : T.pl.t k < a' := (hJ a' ⟨le_rfl, hab.le⟩).1.1
    have hb'k : b' < T.pl.t (k + 1) := (hJ b' ⟨hab.le, le_rfl⟩).1.2
    have hEa := hE k hk l' hl' a' b' ha'k hab hb'k l' le_rfl hl' (fun h ↦ absurd h (by omega))
    have hEC := hEa.1
    have hτ'B : Kit.Weight.Bdd (P * T.pl.psi0 (l' + 1)) (fun i ↦ T.pl.Ufan l' k i) (a + 1)
        (T.pl.tauTilt l') (Icc a' b') := by
      refine fan_kit_aux_read (hτC'.mono hsub₂) ha₂0 ha₂a hab hbk fun i hi y hy ↦ ?_
      refine (h1 i hi k hk l' hl' y (hJ y hy).2.2.1).trans ?_
      rw [← hcur_eq l' k i hl', hP]
      have : C1 * (T.pl.psi0 (l' + 1) * T.pl.Ufan l' k i) ≤
          |C1| * (T.pl.psi0 (l' + 1) * T.pl.Ufan l' k i) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hψ.le (hUK.pos i).le)
      linarith
    have hτkB : Kit.Weight.Bdd (P * T.pl.psi0 (l' + 1)) (fun i ↦ T.pl.Ufan l' k i) (a + 1)
        (T.pl.tauTilt k) (Icc a' b') := by
      refine fan_kit_aux_read (hτCk.mono hsub₂) ha₂0 ha₂a hab hbk fun i hi y hy ↦ ?_
      refine (h1 i hi k hk k le_rfl y (hJ y hy).2.2.1).trans ?_
      rw [Finset.Icc_self, Finset.sum_singleton, hP]
      have hm := hterm l' k i hl' k (Finset.mem_Icc.2 ⟨hl', le_rfl⟩)
      have : C1 * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ i) ≤
          |C1| * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ i) :=
        mul_le_mul_of_nonneg_right (le_abs_self _)
          (mul_nonneg (hpos k).1.le (pow_nonneg (hpos k).2.1.le i))
      nlinarith [abs_nonneg C1]
    have hcj := hMc k hk l' hl' a' b' ha'k hab hb'k l' le_rfl
    have hΩtC : ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') := hcj.2.1
    have hΩB : Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan l' k i) (a + 1)
        (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') := hcj.2.2.2
    have hEB : ∀ i j : Fin 2, Kit.Weight.Bdd (|CE| * T.pl.psi0 (l' + 1) * T.pl.varpiS l')
        (fun i ↦ T.pl.Ufan l' k i) (a + 1)
        (fun s ↦
          inner ℝ (e i) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
            Layer.shearCLM (T.pl.xi l' s)) (e j)))
        (Icc a' b') := by
      intro i j m hm y hy
      refine ((hEa.2 i j) m hm y hy).trans ?_
      have h0 : 0 ≤ T.pl.psi0 (l' + 1) * T.pl.varpiS l' * T.pl.Ufan l' k m := by
        have := (hUK.pos m).le; positivity
      nlinarith [le_abs_self CE]
    have hrows :=
      (fan_entry_rows T.pl (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Reg.siteD T.pl l')
          k l' hab (a + 1)
      hUK hU0 (by positivity : 0 ≤ P * T.pl.psi0 (l' + 1))
      (by positivity : 0 ≤ Mc * T.pl.sigmaFlat l')
        (by positivity : 0 ≤ |CE| * T.pl.psi0 (l' + 1) * T.pl.varpiS l')
      (hne k (by omega)) (hne l' (by omega)) (hτCk.mono (hsubJ.trans hsub₂))
        (hτC'.mono (hsubJ.trans hsub₂))
      hΩtC hEC hτkB hτ'B hΩB hEB).1
    refine ⟨?_, ?_⟩
    · have hsite :=
        ((fanBridge_site_readers NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode k).2.1 l' hl' a₂
        ((hSF.t_strictMono.monotone hl').trans ha₂k.le)).mono hsubJ
      have hv : ContDiff ℝ ∞ (fun τ : ℝ ↦ ((-Real.sin τ) • e 0 + Real.cos τ • e 1 : R2)) :=
        (Real.contDiff_sin.neg.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)
      have hw : ContDiff ℝ ∞ (fun τ : ℝ ↦ ((-Real.cos τ) • e 0 + (-Real.sin τ) • e 1 : R2)) :=
        (Real.contDiff_cos.neg.smul contDiff_const).add (Real.contDiff_sin.neg.smul contDiff_const)
      have hτJ := hτCk.mono (hsubJ.trans hsub₂)
      have hsm' : ContDiffOn ℝ ∞ (fun u ↦
          inner ℝ ((-Real.sin (T.pl.tauTilt k u)) • e 0 + Real.cos (T.pl.tauTilt k u) • e 1 : R2)
          ((Reg.siteD T.pl l' u) ((-Real.cos (T.pl.tauTilt k u)) • e 0 +
            (-Real.sin (T.pl.tauTilt k u)) • e 1))) (Icc a' b') :=
        (hv.comp_contDiffOn hτJ).inner ℝ (hsite.clm_apply (hw.comp_contDiffOn hτJ))
      refine hsm'.congr fun u hu ↦ ?_
      simp only [hG]
      have hu1 := (fan_frame T.pl k l' u (hne k (by omega) u hu) (hne l' (by omega) u hu) 0).1
      have hp : perp (unitVec (T.pl.xiN k u)) = (-Real.cos (T.pl.tauTilt k u)) • e 0 +
          (-Real.sin (T.pl.tauTilt k u)) • e 1 := by
        rw [hu1]; ext i; fin_cases i <;> simp [perp, e]
      rw [hp, hu1]
    · have hPl : P * T.pl.psi0 (l' + 1) ≤ P := mul_le_of_le_one_right hP0 hψ1
      have hPl0 : 0 ≤ P * T.pl.psi0 (l' + 1) := by positivity
      have hc : 16 * 4 ^ (a + 1) * CU ^ 2 * ((2 * (P * T.pl.psi0 (l' + 1)) + 1) ^ 4 *
          ((2 ^ (a + 1) * CU * (4 * (P * T.pl.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ (a + 1)) ^
            2) ≤ cbar := by
        rw [hcbar]
        have h4 : 4 * (P * T.pl.psi0 (l' + 1)) ^ 2 + 1 ≤ 4 * P ^ 2 + 1 := by
          nlinarith [pow_le_pow_left₀ hPl0 hPl 2]
        gcongr
      have hsz : Mc * T.pl.sigmaFlat l' * (P * T.pl.psi0 (l' + 1)) ^ 2 + |CE| * T.pl.psi0 (l' + 1) *
          T.pl.varpiS l' ≤
          (Mc * P ^ 2 * Cσ + |CE|) * (T.pl.varpiS l' * T.pl.psi0 (l' + 1)) := by
        have hs1 := (hσ l').1
        have e1 : Mc * T.pl.sigmaFlat l' * (P * T.pl.psi0 (l' + 1)) ^ 2 =
            Mc * P ^ 2 * (T.pl.sigmaFlat l' * T.pl.psi0 (l' + 1)) * T.pl.psi0 (l' + 1) := by ring
        rw [e1]
        have h2 : Mc * P ^ 2 * (T.pl.sigmaFlat l' * T.pl.psi0 (l' + 1)) * T.pl.psi0 (l' + 1) ≤
            Mc * P ^ 2 * (Cσ * T.pl.varpiS l') * T.pl.psi0 (l' + 1) := by gcongr
        nlinarith [h2]
      refine (hrows.mono le_rfl ?_ hUK)
      calc 16 * 4 ^ (a + 1) * CU ^ 2 * ((2 * (P * T.pl.psi0 (l' + 1)) + 1) ^ 4 *
            ((2 ^ (a + 1) * CU * (4 * (P * T.pl.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ (a + 1)) ^ 2) *
            (Mc * T.pl.sigmaFlat l' * (P * T.pl.psi0 (l' + 1)) ^ 2 +
              |CE| * T.pl.psi0 (l' + 1) * T.pl.varpiS l')
          ≤ cbar * ((Mc * P ^ 2 * Cσ + |CE|) * (T.pl.varpiS l' * T.pl.psi0 (l' + 1))) :=
            mul_le_mul hc hsz (by positivity) hcbar0
        _ = cbar * (Mc * P ^ 2 * Cσ + |CE|) * (T.pl.varpiS l' * T.pl.psi0 (l' + 1)) := by ring
  have hsum := fan_kit_aux_sum_gen (n := a + 1) hab (Finset.range k) G
    (fun l' ↦ cbar * (Mc * P ^ 2 * Cσ + |CE|) * (T.pl.varpiS l' * T.pl.psi0 (l' + 1)))
      (fun l' i ↦ T.pl.Ufan l' k i)
    (fun l' hl' ↦ (hterm_bd l' hl').1) (fun l' hl' ↦ (hterm_bd l' hl').2) (a + 1) le_rfl x hx
  rw [iteratedDerivWithin_fun_neg, abs_neg]
  refine hsum.trans ?_
  have e1 : ∑ l' ∈ Finset.range k,
      cbar * (Mc * P ^ 2 * Cσ + |CE|) * (T.pl.varpiS l' * T.pl.psi0 (l' + 1)) *
      T.pl.Ufan l' k (a + 1) =
      cbar * (Mc * P ^ 2 * Cσ + |CE|) * ∑ l' ∈ Finset.range k,
        T.pl.varpiS l' * (T.pl.psi0 (l' + 1) * T.pl.Ufan l' k (a + 1)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l' _ ↦ by ring
  rw [e1]
  exact mul_le_mul_of_nonneg_left (hsumC0 k) (by positivity)

end SolutionConstruction
end Ring
end EulerBlowup
