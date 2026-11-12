/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.SolutionConstruction.LayerRows.FanBridgeRows.LayerGradients
import EulerBlowup.SolutionConstruction.LayerRows.JunkRatio.SegmentRows

public import EulerBlowup.SolutionConstruction.TimeRegularity.NodeRelA.LayerInputs
public import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness

/-!
# Derivative bounds of the relative node position, first part

Helpers for `nodeRel_deriv_bound`: the tail, Young and geometric estimates for the time
derivatives of the relative position of the nodes. They bound the growing node size, the older
layer constants (`nodeRel_deriv_bound_s_asm_6_aux_F4`), the contributions of young layers
(`nodeRel_deriv_bound_s_asm_6_aux_F3_young`) and the node row sums from a layer on
(`nodeRel_deriv_bound_s_asm_6_aux_F3T`), written with `Snd` and `SndGrow`. The eventual lower bound
on `m0` and the layer inputs are in
`EulerBlowup.SolutionConstruction.TimeRegularity.NodeRelA.LayerInputs`.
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

/-- The growing node size, also times `N_m` and times `N_(m-1)²`, is bounded uniformly in `m`. -/
private theorem nodeRel_deriv_bound_s_asm_6_aux_F6G2 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hone : ∀ n, 1 ≤ T.pl.N n) (hsq : ∀ m, 1 ≤ m → T.pl.N m ^ 2 ≤ T.pl.N (m + 1))
    (hN01 : T.pl.N 0 ^ 2 ≤ T.pl.N 1)
    (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m)) (n : ℕ) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ m, 1 ≤ m →
      Rnd Cg T n m * T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 ≤ S ∧
      T.pl.N m * (Rnd Cg T n m * T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2) ≤ S ∧
      T.pl.N (m - 1) ^ 2 * (Rnd Cg T n m * T.pl.N m ^
        (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2) ≤ S ∧
      1 ≤ envU Cg T n m := by
  obtain ⟨Cσ, hCσ, hσ⟩ := sigmaFlat_le_pow NStar Cr Cg K hK χ₀ hχ η T hT hΘ
  obtain ⟨lstar, hm0⟩ := m0_eventually_ge NStar Cr Cg T hT n
  have hβ : ∀ m, 0 < (T.pl.P m).β ∧ (T.pl.P m).β ≤ 1 / 80 :=
    fun m ↦ ⟨(T.pl.P m).β_pos, (T.pl.P m).β_le⟩
  have hNpos : ∀ n, 0 < T.pl.N n := fun n ↦ zero_lt_one.trans_le (hone n)
  have henv0 : ∀ n l, 0 ≤ envU Cg T n l := fun n l ↦
    node_deriv_bound_s_asm_6_aux_envU_nonneg Cg T n l (hone l) (zero_le_one.trans (hone _))
  have hσ0 : ∀ m, 0 ≤ T.pl.sigmaFlat m := fun m ↦ Real.sqrt_nonneg _
  set Cψ : ℝ := max 1 (T.pl.psi0 1)
  have hψ : ∀ m, 1 ≤ m → 0 ≤ T.pl.psi0 (m + 1) ∧ T.pl.psi0 (m + 1) ≤ Cψ :=
    psi0_succ_le_max_ring NStar Cr Cg T hT
  have hCψ1 : 1 ≤ Cψ := le_max_left _ _
  have hRnd0 : ∀ m, 1 ≤ m → 0 ≤ Rnd Cg T n m := fun m hm ↦ by
    unfold Rnd; exact add_nonneg (henv0 _ _) (mul_nonneg (hψ m hm).1 (hσ0 m))
  have hNm : ∀ m, 1 ≤ m → T.pl.N m = (T.pl.P m).N := fun m hm ↦ by
    simp [TowerData.N, show m ≠ 0 by omega]
  have hgL0 : ∀ m, 1 ≤ m → 0 ≤ T.gaugeL Cg m := fun m hm ↦ by
    unfold TowerData.gaugeL LayerParams.gauge; rw [← hNm m hm]
    exact Real.rpow_nonneg (Real.log_nonneg (hone m)) _
  set SX : ℕ → ℝ := fun m ↦
      Rnd Cg T n m * T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2
  have hSnd0 : ∀ m, 1 ≤ m → 0 ≤ SX m := fun m hm ↦
    mul_nonneg (mul_nonneg (hRnd0 m hm) (Real.rpow_nonneg (hNpos m).le _))
      (pow_nonneg (hgL0 m hm) 2)
  have henv1 : ∀ m, 1 ≤ m → 1 ≤ envU Cg T n m := fun m hm ↦
    timeReg_layer_nodeVel_ring_aux_one_le_envU NStar Cr Cg T hT hΘ.cg n m hm
  have hroom : ∀ m, 1 ≤ m → lstar ≤ m →
      envU Cg T n m ≤ T.pl.N m ^ ((T.pl.P m).β / 8) ∧
      T.gaugeL Cg m ≤ T.pl.N m ^ ((T.pl.P m).β / 4) := fun m hm hms ↦
    envU_gaugeL_le_rpow_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.cg hΘ.crle hone hlog1 n
      m hm (hm0 m hms)
  have hN2le : ∀ m, 1 ≤ m → T.pl.N (m - 1) ^ 2 ≤ T.pl.N m := by grind
  have htail : ∀ m, 1 ≤ m → lstar ≤ m → SX m ≤ 1 + Cψ * Cσ ∧ T.pl.N m * SX m ≤ 1 + Cψ * Cσ ∧
      T.pl.N (m - 1) ^ 2 * SX m ≤ 1 + Cψ * Cσ := by
    intro m hm hms
    obtain ⟨hU, hG⟩ := hroom m hm hms
    obtain ⟨hβ0, hβ1⟩ := hβ m
    set N := T.pl.N m
    set β := (T.pl.P m).β
    have hN1 : 1 ≤ N := hone m
    have hNp : 0 < N := hNpos m
    have hσm : T.pl.sigmaFlat m ≤ Cσ * N ^ β := hσ m hm
    have hb8 : N ^ (β / 8) ≤ N ^ β := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hsum : Rnd Cg T n m ≤ (1 + Cψ * Cσ) * N ^ β := by
      unfold Rnd
      have h1 : envU Cg T n m ≤ N ^ β := hU.trans hb8
      have h2 : T.pl.psi0 (m + 1) * T.pl.sigmaFlat m ≤ Cψ * Cσ * N ^ β := by
        calc T.pl.psi0 (m + 1) * T.pl.sigmaFlat m ≤
              Cψ * (Cσ * N ^ β) := mul_le_mul (hψ m hm).2 hσm (hσ0 m) (by linarith)
          _ = Cψ * Cσ * N ^ β := by ring
      linarith
    have hG2 : T.gaugeL Cg m ^ 2 ≤ N ^ (β / 2) := by
      have h0 := hgL0 m hm
      calc T.gaugeL Cg m ^ 2 ≤ (N ^ (β / 4)) ^ 2 := pow_le_pow_left₀ h0 hG 2
        _ = N ^ (β / 2) := by rw [sq, ← Real.rpow_add hNp]; congr 1; ring
    have hexp : N ^ β * N ^ (-2 + 11 / 4 * β) * N ^ (β / 2) * N = N ^ (-1 + 17 / 4 * β) := by
      rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]
      conv_lhs => rw [show (N : ℝ) = N ^ (1 : ℝ) from (Real.rpow_one N).symm]
      rw [← Real.rpow_mul hNp.le, ← Real.rpow_add hNp]; congr 1; ring
    have hle1 : N ^ (-1 + 17 / 4 * β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    have hcoreN : N * SX m ≤ 1 + Cψ * Cσ := by
      change N * (Rnd Cg T n m * N ^ (-2 + 11 / 4 * β) * T.gaugeL Cg m ^ 2) ≤ 1 + Cψ * Cσ
      calc N * (Rnd Cg T n m * N ^ (-2 + 11 / 4 * β) * T.gaugeL Cg m ^ 2)
          ≤ N * ((1 + Cψ * Cσ) * N ^ β * N ^ (-2 + 11 / 4 * β) * N ^ (β / 2)) := by
            apply mul_le_mul_of_nonneg_left _ hNp.le
            exact mul_le_mul (mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hNp.le _)) hG2
                (pow_nonneg (hgL0 m hm) 2) (by positivity)
        _ = (1 + Cψ * Cσ) * (N ^ β * N ^ (-2 + 11 / 4 * β) * N ^ (β / 2) * N) := by ring
        _ = (1 + Cψ * Cσ) * N ^ (-1 + 17 / 4 * β) := by rw [hexp]
        _ ≤ (1 + Cψ * Cσ) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = 1 + Cψ * Cσ := mul_one _
    have hS0 := hSnd0 m hm
    have hcore2 : T.pl.N (m - 1) ^ 2 * SX m ≤ 1 + Cψ * Cσ :=
      (mul_le_mul_of_nonneg_right (hN2le m hm) hS0).trans hcoreN
    refine ⟨?_, hcoreN, hcore2⟩
    calc SX m = 1 * SX m := (one_mul _).symm
      _ ≤ N * SX m := mul_le_mul_of_nonneg_right hN1 hS0
      _ ≤ 1 + Cψ * Cσ := hcoreN
  set H : ℝ := ∑ m ∈ Finset.Ico 1 lstar, (SX m + T.pl.N m * SX m + T.pl.N (m - 1) ^ 2 * SX m)
  have hterm0 : ∀ m ∈ Finset.Ico 1 lstar, 0 ≤ SX m + T.pl.N m * SX m + T.pl.N (m - 1) ^ 2 * SX m :=
    fun m hm' ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm').1
    have h0 := hSnd0 m hm1
    exact add_nonneg (add_nonneg h0 (mul_nonneg (hNpos m).le h0))
        (mul_nonneg (pow_nonneg (hNpos _).le 2) h0)
  have hH0 : 0 ≤ H := Finset.sum_nonneg hterm0
  have hheadle : ∀ m, 1 ≤ m → m < lstar → SX m + T.pl.N m * SX m + T.pl.N (m - 1) ^ 2 * SX m ≤
      H := fun m hm hms ↦
    Finset.single_le_sum (f := fun m ↦ SX m + T.pl.N m * SX m + T.pl.N (m - 1) ^ 2 * SX m) hterm0
      (Finset.mem_Ico.mpr ⟨hm, hms⟩)
  refine ⟨1 + Cψ * Cσ + H, by nlinarith, fun m hm ↦ ?_⟩
  have h0 := hSnd0 m hm
  have h1 := mul_nonneg (hNpos m).le h0
  have h2 := mul_nonneg (pow_nonneg (hNpos (m - 1)).le 2) h0
  have hCC : 0 ≤ Cψ * Cσ := mul_nonneg (by linarith) (by linarith)
  change SX m ≤ 1 + Cψ * Cσ + H ∧ T.pl.N m * SX m ≤ 1 + Cψ * Cσ + H ∧ T.pl.N (m - 1) ^ 2 * SX m ≤
      1 + Cψ * Cσ + H ∧ 1 ≤ envU Cg T n m
  by_cases hms : lstar ≤ m
  · obtain ⟨a1, a2, a3⟩ := htail m hm hms
    exact ⟨by linarith, by linarith, by linarith, henv1 m hm⟩
  · push Not at hms
    have hh := hheadle m hm hms
    exact ⟨by linarith, by linarith, by linarith, henv1 m hm⟩

/-- On a regular run the relative node position stays within `9 r₀ / 64`. -/
theorem nodeRel_deriv_bound_s_asm_6_aux_F7' (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) {pde : Tower.PDEIface g κc Pr}
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    {k : ℕ} {t₁ : ℝ} (hreg : T.RunRegular k t₁) (m : ℕ) (hm : m ≤ k + 1)
    (u : ℝ) (hu : u ∈ Icc (T.pl.tIn m) t₁) (huT : u ∈ Ico 0 T.pl.Tstar) :
    ‖T.nodeRel m u‖ ≤ 9 / 64 * g.r₀ := by
  have hnode : ‖T.node m u‖ ≤ g.R₀ / 2 := hreg.nodesOK m hm u hu
  have hxc : ‖T.xc u‖ ≤ b.ell0 / 4 :=
    (fanBridge_E_rows_s_asm_6_aux_xcOK NStar Cr Cg K hK χ₀ hχ T hT hΘ u huT).1
  have hell := b.ell0_le
  have hR := g.R₀_le
  calc ‖T.nodeRel m u‖ = ‖T.node m u - T.xc u‖ := rfl
    _ ≤ ‖T.node m u‖ + ‖T.xc u‖ := norm_sub_le _ _
    _ ≤ 9 / 64 * g.r₀ := by linarith

/-- The older layer constants `CfR (log N)^CfR ν θ_park N` sum to at most `D envU_(j+1)(m)`. -/
private theorem nodeRel_deriv_bound_s_asm_6_aux_F4 (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hone : ∀ n, 1 ≤ T.pl.N n) (hNmono : ∀ l m, l ≤ m → T.pl.N l ≤ T.pl.N m)
    (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m)) (hκ : 0 ≤ κc)
    (hAf : ∀ l, 1 ≤ l → 1 ≤ T.pl.Aflat4 l) (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m, 1 ≤ m → ∀ n', n' ≤ 2 * j + 4 →
      ∑ l ∈ Finset.Ico 1 m, CfR Cr K hK χ₀ hχ T l n' * Real.log (T.pl.N l) ^
        CfR Cr K hK χ₀ hχ T l n' *
        T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l ≤ D * envU Cg T (j + 1) m := by
  set n : ℕ := 2 * j + 4
  obtain ⟨m₂, hJ⟩ := junkRatio_eventually_ring NStar Cr Cg K hK χ₀ hχ η hΘ.regR T hT n
  have hNpos : ∀ l, 0 < T.pl.N l := fun l ↦ zero_lt_one.trans_le (hone l)
  have hNm : ∀ m, 1 ≤ m → T.pl.N m = (T.pl.P m).N := fun m hm ↦ by
    simp [TowerData.N, show m ≠ 0 by omega]
  have hCf0 : ∀ l j', 0 ≤ CfR Cr K hK χ₀ hχ T l j' := fun l j' ↦ by
    obtain ⟨Ccr, h0, -⟩ := Classical.choose_spec (Layer.nthrRatesRing_spec g K hK Pr (T.pl.P l).β
      (max (Cr (T.pl.P l).β) 0) (le_max_right _ _) χ₀ hχ)
    exact (h0 j').1
  have hA0 : ∀ l j', 0 ≤ CfR Cr K hK χ₀ hχ T l j' * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l
      j' := fun l j' ↦
    mul_nonneg (hCf0 l j') (Real.rpow_nonneg (Real.log_nonneg (hone l)) _)
  have hνθ : ∀ l, 1 ≤ l → 0 ≤ T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l ∧
      T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l ≤ Real.sqrt κc * T.pl.N l ^ (1 + 1 / 80 : ℝ) := by
    intro l hl
    have hN1 := hone l; have hNp := hNpos l
    have hs : Real.sqrt (κc / T.pl.Aflat4 l) ≤ Real.sqrt κc := by
      refine Real.sqrt_le_sqrt ?_
      exact div_le_self hκ (hAf l hl)
    have hs0 : 0 ≤ Real.sqrt (κc / T.pl.Aflat4 l) := Real.sqrt_nonneg _
    have hθ : (T.pl.P l).thetaPark = T.pl.N l ^ (-1 + (T.pl.P l).β) := by
      unfold LayerParams.thetaPark; rw [hNm l hl]
    have hθle : T.pl.N l ^ (-1 + (T.pl.P l).β) ≤ T.pl.N l ^ (-1 + 1 / 80 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [(T.pl.P l).β_le])
    have hnu : T.pl.nu l = T.pl.N l * Real.sqrt (κc / T.pl.Aflat4 l) := rfl
    have hprod : T.pl.N l * T.pl.N l ^ (-1 + 1 / 80 : ℝ) * T.pl.N l =
        T.pl.N l ^ (1 + 1 / 80 : ℝ) := by
      have h1 : T.pl.N l = T.pl.N l ^ (1 : ℝ) := (Real.rpow_one _).symm
      conv_lhs => rw [h1]
      rw [← Real.rpow_mul hNp.le, ← Real.rpow_add hNp, ← Real.rpow_add hNp]; congr 1; ring
    refine ⟨?_, ?_⟩
    · rw [hnu, hθ]; exact mul_nonneg
          (mul_nonneg (mul_nonneg hNp.le hs0) (Real.rpow_nonneg hNp.le _)) hNp.le
    · rw [hnu, hθ]
      calc T.pl.N l * Real.sqrt (κc / T.pl.Aflat4 l) * T.pl.N l ^ (-1 + (T.pl.P l).β) * T.pl.N l
          ≤ T.pl.N l * Real.sqrt κc * T.pl.N l ^ (-1 + 1 / 80 : ℝ) * T.pl.N l := by
            apply mul_le_mul_of_nonneg_right _ hNp.le
            exact mul_le_mul (mul_le_mul_of_nonneg_left hs hNp.le) hθle (Real.rpow_nonneg hNp.le _)
              (mul_nonneg hNp.le (Real.sqrt_nonneg _))
        _ = Real.sqrt κc * (T.pl.N l * T.pl.N l ^ (-1 + 1 / 80 : ℝ) * T.pl.N l) := by ring
        _ = Real.sqrt κc * T.pl.N l ^ (1 + 1 / 80 : ℝ) := by rw [hprod]
  have henv : ∀ m, 1 ≤ m → T.pl.N (m - 1) ^ 3 ≤ envU Cg T (j + 1) m ∧ 1 ≤ envU Cg T (j + 1) m := by
    intro m hm
    have hK1 : 1 ≤ Layer.Kreg (j + 1) (T.pl.P m).β := by
      unfold Layer.Kreg
      refine one_le_pow₀ ?_
      have h1 := Nat.cast_nonneg (α := ℝ) (Layer.kmaxβ (T.pl.P m).β)
      linarith
    have hL1 : 1 ≤ Real.log (T.pl.N m) ^ SolutionConstruction.EregS7 Pr Cg (j + 1) (T.pl.P m).β :=
      Real.one_le_rpow (hlog1 m hm)
        (nodeRel_deriv_bound_s_asm_6_aux_F2_E0 (Pr := Pr) Cg hΘ.cg (j + 1) _ (T.pl.P m).β_pos)
    have hN3 : 1 ≤ T.pl.N (m - 1) ^ 3 := one_le_pow₀ (hone _)
    have h : T.pl.N (m - 1) ^ 3 ≤ envU Cg T (j + 1) m := by
      unfold envU
      calc T.pl.N (m - 1) ^ 3 = 1 * 1 * T.pl.N (m - 1) ^ 3 := by ring
        _ ≤ Layer.Kreg (j + 1) (T.pl.P m).β * Real.log (T.pl.N m) ^
            SolutionConstruction.EregS7 Pr Cg (j + 1)
            (T.pl.P m).β * T.pl.N (m - 1) ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul hK1 hL1 zero_le_one (by linarith)) (by linarith)
    exact ⟨h, hN3.trans h⟩
  set A : ℕ → ℕ → ℝ := fun m n' ↦ ∑ l ∈ Finset.Ico 1 m,
      CfR Cr K hK χ₀ hχ T l n' * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l n' *
        T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l with hAdef
  have hA0' : ∀ m n', 0 ≤ A m n' := fun m n' ↦ Finset.sum_nonneg fun l hl ↦ by
    have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
    have := (hνθ l hl1).1
    have e : CfR Cr K hK χ₀ hχ T l n' * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l n' * T.pl.nu l *
        (T.pl.P l).thetaPark * T.pl.N l
        = (CfR Cr K hK χ₀ hχ T l n' * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l n') *
          (T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l) := by ring
    rw [e]; exact mul_nonneg (hA0 l n') this
  have htail : ∀ m, 1 ≤ m → m₂ ≤ m → ∀ n', n' ≤ n →
      A m n' ≤ Real.sqrt κc * envU Cg T (j + 1) m := by
    intro m hm hm2 n' hn'
    have hJm := hJ m hm2
    have hNp := hNpos (m - 1); have hN1 := hone (m - 1)
    have hcoef : (1 : ℝ) ≤ ((n : ℝ) + 3) ^ n * ((n : ℝ) + 1) := by
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 3) ^ n :=
        one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
      nlinarith
    set SS := ∑ l ∈ Finset.Ico 1 m, ∑ j' ∈ Finset.range (n + Layer.kmaxβ (T.pl.P m).β + 2),
      CfR Cr K hK χ₀ hχ T l j' * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l j' with hSS
    have hSS0 : 0 ≤ SS := Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j' _ ↦ hA0 l j'
    have hSSle : SS ≤ T.pl.N (m - 1) ^ (1 / 5 : ℝ) := by
      have hq : 0 < T.pl.N (m - 1) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hNp _
      have h1 : ((n : ℝ) + 3) ^ n * ((n : ℝ) + 1) * SS / T.pl.N (m - 1) ^ (1 / 5 : ℝ) ≤ 1 := by
        have := hJm; unfold JunkRatioR at this; rw [hSS]; exact this
      rw [div_le_iff₀ hq, one_mul] at h1
      nlinarith
    have hsingle : ∑ l ∈ Finset.Ico 1 m, CfR Cr K hK χ₀ hχ T l n' * Real.log (T.pl.N l) ^
        CfR Cr K hK χ₀ hχ T l n' ≤ SS := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      exact Finset.single_le_sum (f := fun j' ↦
          CfR Cr K hK χ₀ hχ T l j' * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l j')
        (fun j' _ ↦ hA0 l j') (Finset.mem_range.mpr (by omega))
    have hQ : ∀ l ∈ Finset.Ico 1 m, T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l ≤
        Real.sqrt κc * T.pl.N (m - 1) ^ (1 + 1 / 80 : ℝ) := by
      intro l hl
      obtain ⟨hl1, hlm⟩ := Finset.mem_Ico.mp hl
      refine (hνθ l hl1).2.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      exact Real.rpow_le_rpow (hNpos l).le (hNmono l (m - 1) (by omega)) (by norm_num)
    have hstep : A m n' ≤ SS * (Real.sqrt κc * T.pl.N (m - 1) ^ (1 + 1 / 80 : ℝ)) := by
      rw [hAdef]
      calc ∑ l ∈ Finset.Ico 1 m, CfR Cr K hK χ₀ hχ T l n' * Real.log (T.pl.N l) ^
            CfR Cr K hK χ₀ hχ T l n' *
              T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l
          ≤ ∑ l ∈ Finset.Ico 1 m, CfR Cr K hK χ₀ hχ T l n' * Real.log (T.pl.N l) ^
            CfR Cr K hK χ₀ hχ T l n' *
              (Real.sqrt κc * T.pl.N (m - 1) ^ (1 + 1 / 80 : ℝ)) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            have e : CfR Cr K hK χ₀ hχ T l n' * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l n' *
                T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l
                = (CfR Cr K hK χ₀ hχ T l n' * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l n') *
                  (T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l) := by ring
            rw [e]; exact mul_le_mul_of_nonneg_left (hQ l hl) (hA0 l n')
        _ = (∑ l ∈ Finset.Ico 1 m, CfR Cr K hK χ₀ hχ T l n' * Real.log (T.pl.N l) ^
            CfR Cr K hK χ₀ hχ T l n') *
              (Real.sqrt κc * T.pl.N (m - 1) ^ (1 + 1 / 80 : ℝ)) := by rw [Finset.sum_mul]
        _ ≤ SS * (Real.sqrt κc * T.pl.N (m - 1) ^ (1 + 1 / 80 : ℝ)) :=
            mul_le_mul_of_nonneg_right hsingle
              (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hNp.le _))
    have hpow : T.pl.N (m - 1) ^ (1 / 5 : ℝ) * T.pl.N (m - 1) ^ (1 + 1 / 80 : ℝ) ≤
        T.pl.N (m - 1) ^ 3 := by
      rw [← Real.rpow_add hNp]
      calc T.pl.N (m - 1) ^ ((1 / 5 : ℝ) + (1 + 1 / 80)) ≤ T.pl.N (m - 1) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = T.pl.N (m - 1) ^ 3 := by exact_mod_cast Real.rpow_natCast (T.pl.N (m - 1)) 3
    have hsq0 : 0 ≤ Real.sqrt κc := Real.sqrt_nonneg _
    calc A m n' ≤ SS * (Real.sqrt κc * T.pl.N (m - 1) ^ (1 + 1 / 80 : ℝ)) := hstep
      _ ≤ T.pl.N (m - 1) ^ (1 / 5 : ℝ) * (Real.sqrt κc * T.pl.N (m - 1) ^ (1 + 1 / 80 : ℝ)) :=
          mul_le_mul_of_nonneg_right hSSle (mul_nonneg hsq0 (Real.rpow_nonneg hNp.le _))
      _ = Real.sqrt κc * (T.pl.N (m - 1) ^ (1 / 5 : ℝ) * T.pl.N (m - 1) ^ (1 + 1 / 80 : ℝ)) := by
        ring
      _ ≤ Real.sqrt κc * T.pl.N (m - 1) ^ 3 := mul_le_mul_of_nonneg_left hpow hsq0
      _ ≤ Real.sqrt κc * envU Cg T (j + 1) m := mul_le_mul_of_nonneg_left (henv m hm).1 hsq0
  set H : ℝ := ∑ m ∈ Finset.range m₂, ∑ n' ∈ Finset.range (n + 1), A m n'
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n' _ ↦ hA0' m n'
  refine ⟨Real.sqrt κc + H, add_nonneg (Real.sqrt_nonneg _) hH0, fun m hm n' hn' ↦ ?_⟩
  change A m n' ≤ (Real.sqrt κc + H) * envU Cg T (j + 1) m
  have he1 := (henv m hm).2
  by_cases hm2 : m₂ ≤ m
  · have := htail m hm hm2 n' (by omega)
    nlinarith [hH0, he1, Real.sqrt_nonneg κc]
  · push Not at hm2
    have hmem : A m n' ≤ H := by
      have h1 : A m n' ≤ ∑ n'' ∈ Finset.range (n + 1), A m n'' :=
        Finset.single_le_sum (f := fun n'' ↦ A m n'') (fun n'' _ ↦ hA0' m n'')
          (Finset.mem_range.mpr (by omega))
      exact h1.trans (Finset.single_le_sum (f := fun m' ↦ ∑ n'' ∈ Finset.range (n + 1), A m' n'')
        (fun m' _ ↦ Finset.sum_nonneg fun n'' _ ↦ hA0' m' n'') (Finset.mem_range.mpr hm2))
    nlinarith [hH0, he1, Real.sqrt_nonneg κc, mul_nonneg hH0 (sub_nonneg.2 he1)]

/-- `nodeRel_deriv_bound_s_asm_6_aux_F4` summed over the orders `n' ≤ 2j + 4`. -/
theorem nodeRel_deriv_bound_s_asm_6_aux_F4sum (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hone : ∀ n, 1 ≤ T.pl.N n) (hNmono : ∀ l m, l ≤ m → T.pl.N l ≤ T.pl.N m)
    (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m)) (hκ : 0 ≤ κc)
    (hAf : ∀ l, 1 ≤ l → 1 ≤ T.pl.Aflat4 l) (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m, 1 ≤ m →
      ∑ l ∈ Finset.Ico 1 m, (∑ n' ∈ Finset.range (2 * j + 5),
          CfR Cr K hK χ₀ hχ T l n' * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l n') *
        (T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l) ≤ D * envU Cg T (j + 1) m := by
  obtain ⟨D, hD0, hD⟩ := nodeRel_deriv_bound_s_asm_6_aux_F4 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hone
      hNmono hlog1 hκ hAf j
  refine ⟨(2 * j + 5 : ℕ) * D, by positivity, fun m hm ↦ ?_⟩
  have hrew : ∑ l ∈ Finset.Ico 1 m, (∑ n' ∈ Finset.range (2 * j + 5),
          CfR Cr K hK χ₀ hχ T l n' * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l n') * (T.pl.nu l *
            (T.pl.P l).thetaPark * T.pl.N l)
      = ∑ n' ∈ Finset.range (2 * j + 5), ∑ l ∈ Finset.Ico 1 m,
          CfR Cr K hK χ₀ hχ T l n' * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l n' * T.pl.nu l *
            (T.pl.P l).thetaPark * T.pl.N l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n' _ ↦ ?_
    ring
  rw [hrew]
  calc ∑ n' ∈ Finset.range (2 * j + 5), ∑ l ∈ Finset.Ico 1 m,
          CfR Cr K hK χ₀ hχ T l n' * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l n' * T.pl.nu l *
            (T.pl.P l).thetaPark * T.pl.N l
      ≤ ∑ _ ∈ Finset.range (2 * j + 5), D * envU Cg T (j + 1) m :=
        Finset.sum_le_sum fun n' hn' ↦ hD m hm n' (by have := Finset.mem_range.mp hn'; omega)
    _ = (2 * j + 5 : ℕ) * D * envU Cg T (j + 1) m := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ = ((2 * j + 5 : ℕ) * D) * envU Cg T (j + 1) m := by ring

/-- `L_l N_l ≤ CL Rnd_(j+1)(m)` for older layers `l < m`. -/
theorem nodeRel_deriv_bound_s_asm_6_aux_F2' (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hone : ∀ n, 1 ≤ T.pl.N n) (hNmono : ∀ l m, l ≤ m → T.pl.N l ≤ T.pl.N m)
    (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m)) (j : ℕ)
    (Kc : ℝ) (hKc : 0 ≤ Kc) (L : ℕ → ℝ) (hL : ∀ l, 1 ≤ l → L l ≤ Kc * envU Cg T j l) :
    ∃ CL : ℝ, 1 ≤ CL ∧ ∀ m l : ℕ, 1 ≤ l → l < m → L l * T.pl.N l ≤ CL * Rnd Cg T (j + 1) m := by
  obtain ⟨Kr, _, hKr⟩ := nodeRel_deriv_bound_s_asm_6_aux_F2 NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg
      hΘ.cg hΘ.crle hone hNmono hlog1 j
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  refine ⟨max 1 (Kc * Kr), le_max_left _ _, fun m l hl hlm ↦ ?_⟩
  have hN0 : 0 ≤ T.pl.N l := zero_le_one.trans (hone l)
  have hRnd : envU Cg T (j + 1) m ≤ Rnd Cg T (j + 1) m := by
    unfold Rnd
    have : 0 ≤ T.pl.psi0 (m + 1) * T.pl.sigmaFlat m :=
      mul_nonneg (hFS.pos m).1.le (Real.sqrt_nonneg _)
    linarith
  have henv0 : 0 ≤ envU Cg T (j + 1) m := by
    unfold envU
    have hK : 0 ≤ Layer.Kreg (j + 1) (T.pl.P m).β := by unfold Layer.Kreg; positivity
    exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (Real.log_nonneg (hone m)) _))
        (pow_nonneg (zero_le_one.trans (hone _)) 3)
  calc L l * T.pl.N l ≤ Kc * envU Cg T j l * T.pl.N l := mul_le_mul_of_nonneg_right (hL l hl) hN0
    _ = Kc * (envU Cg T j l * T.pl.N l) := by ring
    _ ≤ Kc * (Kr * envU Cg T (j + 1) m) := mul_le_mul_of_nonneg_left (hKr l m hl hlm) hKc
    _ = (Kc * Kr) * envU Cg T (j + 1) m := by ring
    _ ≤ max 1 (Kc * Kr) * Rnd Cg T (j + 1) m :=
      mul_le_mul (le_max_right _ _) hRnd henv0 (by positivity)

/-- `EregS7` increases with the order. -/
private theorem nodeRel_deriv_bound_s_asm_6_aux_EregS7_mono (Cg : ℝ → ℝ) (n : ℕ) (β : ℝ) :
    SolutionConstruction.EregS7 Pr Cg n β ≤ SolutionConstruction.EregS7 Pr Cg (n + 1) β := by
  have hCf0 : ∀ β' i, 0 ≤ Layer.CfAt Pr Cg β' i := fun β' i ↦ by
    unfold Layer.CfAt; exact (Classical.choose_spec (Layer.nthrRates_spec Pr β' (Cg β'))).1 i
  have hCB0 : ∀ i, 0 ≤ 2 * SolutionConstruction.CBAt Pr i := fun i ↦ by
    have : 1 ≤ SolutionConstruction.CBAt Pr i := by
      unfold SolutionConstruction.CBAt; exact (Classical.choose_spec (base_time_rows Pr)).1 i
    linarith
  have hCH0 : ∀ k, 0 ≤ SolutionConstruction.CHAt Pr k := fun k ↦ by
    unfold SolutionConstruction.CHAt; exact Finset.sum_nonneg fun c _ ↦ ENNReal.toReal_nonneg
  have hCx0 : ∀ β' i, 0 ≤ 2 *
      (SolutionConstruction.CxAt Cg β' i + SolutionConstruction.CbKinAt Cg β' i) := fun β' i ↦ by
    have h := (Classical.choose_spec (Classical.choose_spec (Layer.nthrRates_kin β' (Cg β')))).1 i
    unfold SolutionConstruction.CxAt SolutionConstruction.CbKinAt; linarith [h.1, h.2]
  have e : ∀ n : ℕ, SolutionConstruction.EregS7 Pr Cg n β = (4 * Cg β + 8 / β + 8) +
      ((n : ℝ) + (Layer.kmaxβ β : ℝ) + 3) ^ 2 +
      (∑ β' ∈ Layer.halvingChain β, ∑ i ∈ Finset.range (n + Layer.kmaxβ β + 2),
        Layer.CfAt Pr Cg β' i) +
      (∑ i ∈ Finset.range (n + Layer.kmaxβ β + 2), 2 * SolutionConstruction.CBAt Pr i) +
      (∑ i ∈ Finset.range (n + Layer.kmaxβ β + 3), SolutionConstruction.CHAt Pr i) +
        SolutionConstruction.RchiAt Pr +
      (∑ β' ∈ Layer.halvingChain β, ∑ i ∈ Finset.range (n + 3),
        2 * (SolutionConstruction.CxAt Cg β' i + SolutionConstruction.CbKinAt Cg β' i)) := by
    intro n; unfold SolutionConstruction.EregS7 Layer.Ereg; ring
  rw [e n, e (n + 1)]
  have h1 : ((n : ℝ) + (Layer.kmaxβ β : ℝ) + 3) ^ 2 ≤
      (((n + 1 : ℕ) : ℝ) + (Layer.kmaxβ β : ℝ) + 3) ^ 2 := by
    grind
  have h2 : ∑ β' ∈ Layer.halvingChain β, ∑ i ∈ Finset.range (n + Layer.kmaxβ β + 2),
      Layer.CfAt Pr Cg β' i ≤
      ∑ β' ∈ Layer.halvingChain β, ∑ i ∈ Finset.range (n + 1 + Layer.kmaxβ β + 2),
        Layer.CfAt Pr Cg β' i :=
    Finset.sum_le_sum fun β' _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ ↦ hCf0 β' i)
  have h3 : ∑ i ∈ Finset.range (n + Layer.kmaxβ β + 2), 2 * SolutionConstruction.CBAt Pr i ≤
      ∑ i ∈ Finset.range (n + 1 + Layer.kmaxβ β + 2), 2 * SolutionConstruction.CBAt Pr i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ ↦ hCB0 i)
  have h4 : ∑ i ∈ Finset.range (n + Layer.kmaxβ β + 3), SolutionConstruction.CHAt Pr i ≤
      ∑ i ∈ Finset.range (n + 1 + Layer.kmaxβ β + 3), SolutionConstruction.CHAt Pr i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ ↦ hCH0 i)
  have h5 : ∑ β' ∈ Layer.halvingChain β, ∑ i ∈ Finset.range (n + 3),
      2 * (SolutionConstruction.CxAt Cg β' i + SolutionConstruction.CbKinAt Cg β' i) ≤
      ∑ β' ∈ Layer.halvingChain β, ∑ i ∈ Finset.range (n + 1 + 3),
        2 * (SolutionConstruction.CxAt Cg β' i + SolutionConstruction.CbKinAt Cg β' i) :=
    Finset.sum_le_sum fun β' _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ ↦ hCx0 β' i)
  linarith

/-- `envU` increases with the order. -/
theorem nodeRel_deriv_bound_s_asm_6_aux_envU_mono_succ (Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hone : ∀ n, 1 ≤ T.pl.N n) (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m))
    (j l : ℕ) (hl : 1 ≤ l) :
    envU Cg T j l ≤ envU Cg T (j + 1) l := by
  unfold envU
  have hK0 : 0 ≤ Layer.Kreg j (T.pl.P l).β := by unfold Layer.Kreg; positivity
  have hK : Layer.Kreg j (T.pl.P l).β ≤ Layer.Kreg (j + 1) (T.pl.P l).β := by
    unfold Layer.Kreg
    apply pow_le_pow_left₀
        (by have := Nat.cast_nonneg (α := ℝ) (Layer.kmaxβ (T.pl.P l).β); have := Nat.cast_nonneg
             (α := ℝ) j; linarith)
    push_cast; linarith
  have hL : Real.log (T.pl.N l) ^ SolutionConstruction.EregS7 Pr Cg j (T.pl.P l).β ≤
      Real.log (T.pl.N l) ^ SolutionConstruction.EregS7 Pr Cg (j + 1) (T.pl.P l).β :=
    Real.rpow_le_rpow_of_exponent_le (hlog1 l hl)
      (nodeRel_deriv_bound_s_asm_6_aux_EregS7_mono (Pr := Pr) Cg j _)
  have hL0 : 0 ≤ Real.log (T.pl.N l) ^ SolutionConstruction.EregS7 Pr Cg j (T.pl.P l).β :=
    Real.rpow_nonneg (Real.log_nonneg (hone l)) _
  have hN3 : 0 ≤ T.pl.N (l - 1) ^ 3 := pow_nonneg (zero_le_one.trans (hone _)) 3
  exact mul_le_mul_of_nonneg_right (mul_le_mul hK hL hL0 (hK0.trans hK)) hN3

/-- A sequence halving from `m₁` on sums to at most twice its first term. -/
private theorem nodeRel_deriv_bound_s_asm_6_aux_F3_geom (bseq : ℕ → ℝ) (m₁ : ℕ)
    (hb0 : ∀ l, m₁ ≤ l → 0 ≤ bseq l)
    (hstep : ∀ l, m₁ ≤ l → bseq (l + 1) ≤ bseq l / 2) :
    ∀ K : ℕ, ∑ l ∈ Finset.Icc m₁ K, bseq l ≤ 2 * bseq m₁ := by
  have hP : ∀ K, m₁ ≤ K → ∑ l ∈ Finset.Icc m₁ K, bseq l ≤ 2 * bseq m₁ - bseq K := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => rw [Finset.Icc_self, Finset.sum_singleton]; linarith
    | succ K hK ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have := hstep K hK
      linarith
  intro K
  by_cases hK : m₁ ≤ K
  · have := hP K hK; linarith [hb0 K hK]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; linarith [hb0 m₁ le_rfl]

/-- `i β ≤ 0.15` for `i ≤ m0β β + 2`. -/
private theorem nodeRel_deriv_bound_s_asm_6_aux_F3_cap (β : ℝ) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 80) (i : ℕ)
    (hi : i ≤ Tower.m0β β + 2) :
    (i : ℝ) * β ≤ 0.15 := by
  have h1 : (Tower.m0β β : ℝ) ≤ 1 / (8 * β) := by
    unfold Tower.m0β
    have hf : ((Nat.floor (1 / (8 * β)) - 10 : ℕ) : ℝ) ≤ (Nat.floor (1 / (8 * β)) : ℝ) := by
      exact_mod_cast Nat.sub_le _ _
    exact hf.trans (Nat.floor_le (by positivity))
  have h2 : (i : ℝ) ≤ 1 / (8 * β) + 2 := by
    have : (i : ℝ) ≤ (Tower.m0β β : ℝ) + 2 := by exact_mod_cast hi
    linarith
  calc (i : ℝ) * β ≤ (1 / (8 * β) + 2) * β := mul_le_mul_of_nonneg_right h2 hβ0.le
    _ = 1 / 8 + 2 * β := by field_simp
    _ ≤ 0.15 := by linarith

/-- Young layers: `(Ls + E)^i Lv ≤ Cst N^(-3/2)` for all large layers and `iβ ≤ 0.15`. -/
private theorem nodeRel_deriv_bound_s_asm_6_aux_F3_young (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hone : ∀ n, 1 ≤ T.pl.N n) (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m)) (j I : ℕ)
    (Ls E Lv : ℕ → ℝ) (Kc KE Kv : ℝ) (hKc : 1 ≤ Kc) (hKE : 0 ≤ KE) (hKv : 0 ≤ Kv)
    (hLs : ∀ l, 1 ≤ l → 0 ≤ Ls l ∧ Ls l ≤ Kc * Rnd Cg T j l)
    (hE : ∀ l, 1 ≤ l → 0 ≤ E l ∧ (2 ≤ l → E l ≤ KE * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l)))
    (hLv : ∀ l, 1 ≤ l → 0 ≤ Lv l ∧
      Lv l ≤ Kv * (T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 7 / 4 * (T.pl.P l).β) * T.gaugeL Cg l)) :
    ∃ Cst : ℝ, 0 ≤ Cst ∧ ∃ Lst : ℕ, 2 ≤ Lst ∧ ∀ l, Lst ≤ l → ∀ i : ℕ, i ≤ I →
    (i : ℝ) * (T.pl.P l).β ≤ 0.15 →
      (Ls l + E l) ^ i * Lv l ≤ Cst * T.pl.N l ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨Cσ, hCσ, hσ⟩ := sigmaFlat_le_pow NStar Cr Cg K hK χ₀ hχ η T hT hΘ
  obtain ⟨lstar, hm0⟩ := m0_eventually_ge NStar Cr Cg T hT j
  set Cψ : ℝ := max 1 (T.pl.psi0 1)
  have hψ : ∀ m, 1 ≤ m → 0 ≤ T.pl.psi0 (m + 1) ∧ T.pl.psi0 (m + 1) ≤ Cψ :=
    psi0_succ_le_max_ring NStar Cr Cg T hT
  have hCψ1 : 1 ≤ Cψ := le_max_left _ _
  have hNpos : ∀ l, 0 < T.pl.N l := fun l ↦ zero_lt_one.trans_le (hone l)
  have hNm : ∀ m, 1 ≤ m → T.pl.N m = (T.pl.P m).N := fun m hm ↦ by
    simp [TowerData.N, show m ≠ 0 by omega]
  have hσ0 : ∀ l, 0 ≤ T.pl.sigmaFlat l := fun l ↦ Real.sqrt_nonneg _
  have henv0 : ∀ n l, 0 ≤ envU Cg T n l := fun n l ↦
    node_deriv_bound_s_asm_6_aux_envU_nonneg Cg T n l (hone l) (zero_le_one.trans (hone _))
  have hroom : ∀ l, 1 ≤ l → lstar ≤ l →
      envU Cg T j l ≤ T.pl.N l ^ ((T.pl.P l).β / 8) ∧
      T.gaugeL Cg l ≤ T.pl.N l ^ ((T.pl.P l).β / 4) := fun l hl hls ↦
    envU_gaugeL_le_rpow_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.cg hΘ.crle hone hlog1 j
      l hl (hm0 l hls)
  set A : ℝ := (Kc + KE) * (1 + Cψ * Cσ) with hA
  have hA1 : 1 ≤ A := by
    have : 1 ≤ 1 + Cψ * Cσ := by nlinarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (Kc + KE) * (1 + Cψ * Cσ) := mul_le_mul (by linarith) this zero_le_one (by linarith)
  refine ⟨A ^ I * (Kv * Cσ), by positivity, max lstar 2, le_max_right _ _, ?_⟩
  intro l hl i hiI hcap
  have hl1 : 1 ≤ l := le_trans (by norm_num) ((le_max_right lstar 2).trans hl)
  have hl2 : 2 ≤ l := (le_max_right lstar 2).trans hl
  obtain ⟨hU, hG⟩ := hroom l hl1 ((le_max_left _ _).trans hl)
  set N := T.pl.N l
  set β := (T.pl.P l).β
  have hN1 : 1 ≤ N := hone l
  have hNp : 0 < N := hNpos l
  have hβ0 : 0 < β := (T.pl.P l).β_pos
  have hβ1 : β ≤ 1 / 80 := (T.pl.P l).β_le
  have hRnd : Rnd Cg T j l ≤ (1 + Cψ * Cσ) * N ^ β := by
    unfold Rnd
    have h1 : envU Cg T j l ≤ N ^ β := hU.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
    have h2 : T.pl.psi0 (l + 1) * T.pl.sigmaFlat l ≤ Cψ * Cσ * N ^ β := by
      calc T.pl.psi0 (l + 1) * T.pl.sigmaFlat l ≤ Cψ * (Cσ * N ^ β) :=
            mul_le_mul (hψ l hl1).2 (hσ l hl1) (hσ0 l) (by linarith)
        _ = Cψ * Cσ * N ^ β := by ring
    linarith
  have hLE : Ls l + E l ≤ A * N ^ β := by
    have h1 := (hLs l hl1).2
    have h2 := (hE l hl1).2 hl2
    have h3 : T.pl.psi0 (l + 1) * T.pl.sigmaFlat l ≤ Rnd Cg T j l := by
      unfold Rnd; linarith [henv0 j l]
    calc Ls l + E l ≤ Kc * Rnd Cg T j l + KE * Rnd Cg T j l := add_le_add h1 (h2.trans
        (mul_le_mul_of_nonneg_left h3 hKE))
      _ = (Kc + KE) * Rnd Cg T j l := by ring
      _ ≤ (Kc + KE) * ((1 + Cψ * Cσ) * N ^ β) := mul_le_mul_of_nonneg_left hRnd (by linarith)
      _ = A * N ^ β := by rw [hA]; ring
  have hLE0 : 0 ≤ Ls l + E l := add_nonneg (hLs l hl1).1 (hE l hl1).1
  have hpowLE : (Ls l + E l) ^ i ≤ A ^ I * N ^ (0.15 : ℝ) := by
    have h1 : (Ls l + E l) ^ i ≤ (A * N ^ β) ^ i := pow_le_pow_left₀ hLE0 hLE i
    have h2 : (A * N ^ β) ^ i = A ^ i * N ^ (β * i) := by rw [mul_pow, Real.rpow_mul_natCast hNp.le]
    have h3 : A ^ i ≤ A ^ I := pow_le_pow_right₀ hA1 hiI
    have h4 : N ^ (β * i) ≤ N ^ (0.15 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by rw [mul_comm]; exact hcap)
    rw [h2] at h1
    exact h1.trans (mul_le_mul h3 h4 (Real.rpow_nonneg hNp.le _) (by positivity))
  have hLvb : Lv l ≤ Kv * Cσ * N ^ (-2 + 3 * β) := by
    have h1 := (hLv l hl1).2
    have hprod : N ^ β * N ^ (-2 + 7 / 4 * β) * N ^ (β / 4) = N ^ (-2 + 3 * β) := by
      rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]; congr 1; ring
    have hβL : T.gaugeL Cg l ≤ N ^ (β / 4) := hG
    calc Lv l ≤ Kv * (T.pl.sigmaFlat l * N ^ (-2 + 7 / 4 * β) * T.gaugeL Cg l) := h1
      _ ≤ Kv * (Cσ * N ^ β * N ^ (-2 + 7 / 4 * β) * N ^ (β / 4)) := by
          apply mul_le_mul_of_nonneg_left _ hKv
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hσ l hl1) (Real.rpow_nonneg hNp.le _)) hβL
            (by unfold TowerData.gaugeL LayerParams.gauge; rw [← hNm l hl1]; exact Real.rpow_nonneg
                 (Real.log_nonneg hN1) _)
            (by positivity)
      _ = Kv * Cσ * (N ^ β * N ^ (-2 + 7 / 4 * β) * N ^ (β / 4)) := by ring
      _ = Kv * Cσ * N ^ (-2 + 3 * β) := by rw [hprod]
  have hcomb : N ^ (0.15 : ℝ) * N ^ (-2 + 3 * β) ≤ N ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add hNp]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hLv0 : 0 ≤ Lv l := (hLv l hl1).1
  calc (Ls l + E l) ^ i * Lv l ≤ (A ^ I * N ^ (0.15 : ℝ)) * (Kv * Cσ * N ^ (-2 + 3 * β)) :=
        mul_le_mul hpowLE hLvb hLv0 (by positivity)
    _ = A ^ I * (Kv * Cσ) * (N ^ (0.15 : ℝ) * N ^ (-2 + 3 * β)) := by ring
    _ ≤ A ^ I * (Kv * Cσ) * N ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hcomb (by positivity)

/-- Young layers before `t_l`: `LsG^p LvG ≤ Cst N^(-3/2)` for all large layers and
`pβ ≤ 0.1625`. -/
private theorem nodeRel_deriv_bound_s_asm_6_aux_F3_youngG (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hone : ∀ n, 1 ≤ T.pl.N n) (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m)) (j P : ℕ)
    (LsG LvG : ℕ → ℝ) (Kc Kv : ℝ) (hKc : 1 ≤ Kc) (hKv : 0 ≤ Kv)
    (hLsG : ∀ l, 1 ≤ l → 0 ≤ LsG l ∧
      LsG l ≤ Kc * (Rnd Cg T j l * T.pl.N l ^ (3 / 4 * (T.pl.P l).β)))
    (hLvG : ∀ l, 1 ≤ l → 0 ≤ LvG l ∧
      LvG l ≤ Kv * (T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * T.gaugeL Cg l ^ 2)) :
    ∃ Cst : ℝ, 0 ≤ Cst ∧ ∃ Lst : ℕ, 2 ≤ Lst ∧ ∀ l, Lst ≤ l → ∀ p : ℕ, p ≤ P →
    (p : ℝ) * (T.pl.P l).β ≤ 0.1625 →
      LsG l ^ p * LvG l ≤ Cst * T.pl.N l ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨Cσ, hCσ, hσ⟩ := sigmaFlat_le_pow NStar Cr Cg K hK χ₀ hχ η T hT hΘ
  obtain ⟨lstar, hm0⟩ := m0_eventually_ge NStar Cr Cg T hT j
  set Cψ : ℝ := max 1 (T.pl.psi0 1)
  have hψ : ∀ m, 1 ≤ m → 0 ≤ T.pl.psi0 (m + 1) ∧ T.pl.psi0 (m + 1) ≤ Cψ :=
    psi0_succ_le_max_ring NStar Cr Cg T hT
  have hCψ1 : 1 ≤ Cψ := le_max_left _ _
  have hNpos : ∀ l, 0 < T.pl.N l := fun l ↦ zero_lt_one.trans_le (hone l)
  have hNm : ∀ m, 1 ≤ m → T.pl.N m = (T.pl.P m).N := fun m hm ↦ by
    simp [TowerData.N, show m ≠ 0 by omega]
  have hσ0 : ∀ l, 0 ≤ T.pl.sigmaFlat l := fun l ↦ Real.sqrt_nonneg _
  have hroom : ∀ l, 1 ≤ l → lstar ≤ l →
      envU Cg T j l ≤ T.pl.N l ^ ((T.pl.P l).β / 8) ∧
      T.gaugeL Cg l ≤ T.pl.N l ^ ((T.pl.P l).β / 4) := fun l hl hls ↦
    envU_gaugeL_le_rpow_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.cg hΘ.crle hone hlog1 j
      l hl (hm0 l hls)
  set A : ℝ := Kc * (1 + Cψ * Cσ) with hA
  have hA1 : 1 ≤ A := by
    have : 1 ≤ 1 + Cψ * Cσ := by nlinarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Kc * (1 + Cψ * Cσ) := mul_le_mul hKc this zero_le_one (by linarith)
  refine ⟨A ^ P * Kv, by positivity, max lstar 2, le_max_right _ _, ?_⟩
  intro l hl p hpP hcap
  have hl1 : 1 ≤ l := le_trans (by norm_num) ((le_max_right lstar 2).trans hl)
  obtain ⟨hU, hG⟩ := hroom l hl1 ((le_max_left _ _).trans hl)
  set N := T.pl.N l
  set β := (T.pl.P l).β
  have hN1 : 1 ≤ N := hone l
  have hNp : 0 < N := hNpos l
  have hβ0 : 0 < β := (T.pl.P l).β_pos
  have hβ1 : β ≤ 1 / 80 := (T.pl.P l).β_le
  have hRnd : Rnd Cg T j l ≤ (1 + Cψ * Cσ) * N ^ β := by
    unfold Rnd
    have h1 : envU Cg T j l ≤ N ^ β := hU.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
    have h2 : T.pl.psi0 (l + 1) * T.pl.sigmaFlat l ≤ Cψ * Cσ * N ^ β := by
      calc T.pl.psi0 (l + 1) * T.pl.sigmaFlat l ≤ Cψ * (Cσ * N ^ β) :=
            mul_le_mul (hψ l hl1).2 (hσ l hl1) (hσ0 l) (by linarith)
        _ = Cψ * Cσ * N ^ β := by ring
    linarith
  have hLsGb : LsG l ≤ A * N ^ (7 / 4 * β) := by
    have h1 := (hLsG l hl1).2
    have he : N ^ β * N ^ (3 / 4 * β) = N ^ (7 / 4 * β) := by
      rw [← Real.rpow_add hNp]; congr 1; ring
    calc LsG l ≤ Kc * (Rnd Cg T j l * N ^ (3 / 4 * β)) := h1
      _ ≤ Kc * ((1 + Cψ * Cσ) * N ^ β * N ^ (3 / 4 * β)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRnd (Real.rpow_nonneg hNp.le _))
            (by linarith)
      _ = A * (N ^ β * N ^ (3 / 4 * β)) := by rw [hA]; ring
      _ = A * N ^ (7 / 4 * β) := by rw [he]
  have hLsG0 : 0 ≤ LsG l := (hLsG l hl1).1
  have hpowG : LsG l ^ p ≤ A ^ P * N ^ (0.29 : ℝ) := by
    have h1 : LsG l ^ p ≤ (A * N ^ (7 / 4 * β)) ^ p := pow_le_pow_left₀ hLsG0 hLsGb p
    have h2 : (A * N ^ (7 / 4 * β)) ^ p = A ^ p * N ^ (7 / 4 * β * p) := by
      rw [mul_pow, Real.rpow_mul_natCast hNp.le]
    have h3 : A ^ p ≤ A ^ P := pow_le_pow_right₀ hA1 hpP
    have h4 : N ^ (7 / 4 * β * p) ≤ N ^ (0.29 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith [hcap, hβ0])
    rw [h2] at h1
    exact h1.trans (mul_le_mul h3 h4 (Real.rpow_nonneg hNp.le _) (by positivity))
  have hg0 : 0 ≤ T.gaugeL Cg l := by
    unfold TowerData.gaugeL LayerParams.gauge; rw [← hNm l hl1]; exact Real.rpow_nonneg
        (Real.log_nonneg hN1) _
  have hG2 : T.gaugeL Cg l ^ 2 ≤ N ^ (β / 2) := by
    calc T.gaugeL Cg l ^ 2 ≤ (N ^ (β / 4)) ^ 2 := pow_le_pow_left₀ hg0 hG 2
      _ = N ^ (β / 2) := by rw [sq, ← Real.rpow_add hNp]; congr 1; ring
  have hLvGb : LvG l ≤ Kv * N ^ (-2 + 5 / 2 * β) := by
    have h1 := (hLvG l hl1).2
    have he : N ^ (-2 + 2 * β) * N ^ (β / 2) = N ^ (-2 + 5 / 2 * β) := by
      rw [← Real.rpow_add hNp]; congr 1; ring
    calc LvG l ≤ Kv * (N ^ (-2 + 2 * β) * T.gaugeL Cg l ^ 2) := h1
      _ ≤ Kv * (N ^ (-2 + 2 * β) * N ^ (β / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG2 (Real.rpow_nonneg hNp.le _)) hKv
      _ = Kv * N ^ (-2 + 5 / 2 * β) := by rw [he]
  have hcomb : N ^ (0.29 : ℝ) * N ^ (-2 + 5 / 2 * β) ≤ N ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add hNp]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  calc LsG l ^ p * LvG l ≤ (A ^ P * N ^ (0.29 : ℝ)) * (Kv * N ^ (-2 + 5 / 2 * β)) :=
        mul_le_mul hpowG hLvGb (hLvG l hl1).1 (by positivity)
    _ = A ^ P * Kv * (N ^ (0.29 : ℝ) * N ^ (-2 + 5 / 2 * β)) := by ring
    _ ≤ A ^ P * Kv * N ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hcomb (by positivity)

/-- The younger layers `l > m` contribute at most `D₁ N_m^(-2)` to the node row sums. -/
private theorem nodeRel_deriv_bound_s_asm_6_aux_F3_tail2 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hone : ∀ n, 1 ≤ T.pl.N n) (hsq : ∀ m, 1 ≤ m → T.pl.N m ^ 2 ≤ T.pl.N (m + 1))
    (hNmono : ∀ l m, l ≤ m → T.pl.N l ≤ T.pl.N m)
    (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m)) (j I : ℕ)
    (Ls E LvP LsG LvG : ℕ → ℝ) (Kc KE Kv : ℝ) (hKc : 1 ≤ Kc) (hKE : 0 ≤ KE) (hKv : 0 ≤ Kv)
    (hLs : ∀ l, 1 ≤ l → 0 ≤ Ls l ∧ Ls l ≤ Kc * Rnd Cg T j l)
    (hE : ∀ l, 1 ≤ l → 0 ≤ E l ∧ (2 ≤ l → E l ≤ KE * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l)))
    (hLvP : ∀ l, 1 ≤ l → 0 ≤ LvP l ∧
      LvP l ≤ Kv * (T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 7 / 4 * (T.pl.P l).β) * T.gaugeL Cg l))
    (hLsG : ∀ l, 1 ≤ l → 0 ≤ LsG l ∧
      LsG l ≤ Kc * (Rnd Cg T j l * T.pl.N l ^ (3 / 4 * (T.pl.P l).β)))
    (hLvG : ∀ l, 1 ≤ l → 0 ≤ LvG l ∧
      LvG l ≤ Kv * (T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * T.gaugeL Cg l ^ 2)) :
    ∃ D₁ : ℝ, 0 ≤ D₁ ∧ ∀ m, 1 ≤ m → ∀ i : ℕ, i ≤ Tower.m0β (T.pl.P m).β + 2 → i ≤ I → ∀ K',
      ∑ l ∈ Finset.Icc (m + 1) K', ((Ls l + E l) ^ i * LvP l + LsG l ^ (i + 1) * LvG l) ≤
        D₁ * T.pl.N m ^ (-(2 : ℝ)) := by
  obtain ⟨C1, hC10, L1, hL12, hy1⟩ :=
    nodeRel_deriv_bound_s_asm_6_aux_F3_young NStar Cr Cg K hK χ₀ hχ η T hT hΘ hone hlog1 j I
    Ls E LvP Kc KE Kv hKc hKE hKv hLs hE hLvP
  obtain ⟨C2, hC20, L2, _, hy2⟩ :=
    nodeRel_deriv_bound_s_asm_6_aux_F3_youngG NStar Cr Cg K hK χ₀ hχ η T hT hΘ hone hlog1 j (I + 1)
    LsG LvG Kc Kv hKc hKv hLsG hLvG
  have hNpos : ∀ l, 0 < T.pl.N l := fun l ↦ zero_lt_one.trans_le (hone l)
  set Lst := max L1 L2
  set a : ℕ → ℕ → ℝ := fun l i ↦ (Ls l + E l) ^ i * LvP l + LsG l ^ (i + 1) * LvG l
  have ha0 : ∀ l i, 1 ≤ l → 0 ≤ a l i := fun l i hl ↦
    add_nonneg (mul_nonneg (pow_nonneg (add_nonneg (hLs l hl).1 (hE l hl).1) _) (hLvP l hl).1)
      (mul_nonneg (pow_nonneg (hLsG l hl).1 _) (hLvG l hl).1)
  have hβle : ∀ m l, 1 ≤ m → m ≤ l → (T.pl.P l).β ≤ (T.pl.P m).β := by
    intro m l hm hml
    have hl1 : 1 ≤ l := hm.trans hml
    obtain ⟨-, -, h, hh⟩ := (hT.state l hl1).1.beta_dyadic m l hm hml le_rfl
    have h2 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
    have hβl := (T.pl.P l).β_pos
    have h3 : (T.pl.P l).β * 1 ≤ (T.pl.P l).β * 2 ^ h := mul_le_mul_of_nonneg_left h2 hβl.le
    rw [hh]; linarith
  have hyoung : ∀ m, 1 ≤ m → ∀ i : ℕ, i ≤ Tower.m0β (T.pl.P m).β + 2 → i ≤ I →
      ∀ l, Lst ≤ l → m ≤ l →
      a l i ≤ (C1 + C2) * T.pl.N l ^ (-(3 / 2 : ℝ)) := by
    intro m hm i hicap hiI l hlL hml
    have hβm0 := (T.pl.P m).β_pos; have hβm1 := (T.pl.P m).β_le
    have hcap1 : (i : ℝ) * (T.pl.P l).β ≤ 0.15 :=
      (mul_le_mul_of_nonneg_left (hβle m l hm hml) (Nat.cast_nonneg _)).trans
        (nodeRel_deriv_bound_s_asm_6_aux_F3_cap (T.pl.P m).β hβm0 hβm1 i hicap)
    have hcap2 : ((i + 1 : ℕ) : ℝ) * (T.pl.P l).β ≤ 0.1625 := by
      have hβl1 := (T.pl.P l).β_le
      push_cast
      linarith only [hcap1, hβl1]
    have h1 := hy1 l ((le_max_left _ _).trans hlL) i hiI hcap1
    have h2 := hy2 l ((le_max_right _ _).trans hlL) (i + 1) (by omega) hcap2
    calc a l i = (Ls l + E l) ^ i * LvP l + LsG l ^ (i + 1) * LvG l := rfl
      _ ≤ C1 * T.pl.N l ^ (-(3 / 2 : ℝ)) + C2 * T.pl.N l ^ (-(3 / 2 : ℝ)) := add_le_add h1 h2
      _ = (C1 + C2) * T.pl.N l ^ (-(3 / 2 : ℝ)) := by ring
  have hgeom : ∀ m, 1 ≤ m → ∀ K', ∑ l ∈ Finset.Icc (m + 1) K', T.pl.N l ^ (-(3 / 2 : ℝ)) ≤
      2 * T.pl.N (m + 1) ^ (-(3 / 2 : ℝ)) := by
    intro m hm
    refine nodeRel_deriv_bound_s_asm_6_aux_F3_geom (fun l ↦ T.pl.N l ^ (-(3 / 2 : ℝ))) (m + 1)
      (fun l _ ↦ Real.rpow_nonneg (hNpos l).le _) (fun l hl ↦ ?_)
    have hNl := hNpos l; have hN1 := hone l
    have hNe : (2 : ℝ) ≤ T.pl.N l := by
      have h := Real.add_one_le_exp (Real.log (T.pl.N l))
      rw [Real.exp_log hNl] at h; linarith [hlog1 l (by omega)]
    have h1 : T.pl.N (l + 1) ^ (-(3 / 2 : ℝ)) ≤ (T.pl.N l ^ 2) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (hsq l (by omega)) (by norm_num)
    have h2 : (T.pl.N l ^ 2) ^ (-(3 / 2 : ℝ)) =
        T.pl.N l ^ (-(3 / 2 : ℝ)) * T.pl.N l ^ (-(3 / 2 : ℝ)) := by
      rw [show (T.pl.N l ^ 2 : ℝ) = T.pl.N l * T.pl.N l by ring, Real.mul_rpow hNl.le hNl.le]
    have h3 : T.pl.N l ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg hNl.le, ← one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      calc (2 : ℝ) ≤ T.pl.N l := hNe
        _ = T.pl.N l ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ T.pl.N l ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have h0 : 0 ≤ T.pl.N l ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hNl.le _
    calc T.pl.N (l + 1) ^ (-(3 / 2 : ℝ)) ≤
          T.pl.N l ^ (-(3 / 2 : ℝ)) * T.pl.N l ^ (-(3 / 2 : ℝ)) := by rw [← h2]; exact h1
      _ ≤ T.pl.N l ^ (-(3 / 2 : ℝ)) * (1 / 2) := mul_le_mul_of_nonneg_left h3 h0
      _ = T.pl.N l ^ (-(3 / 2 : ℝ)) / 2 := by ring
  have hN32 : ∀ m, 1 ≤ m → T.pl.N (m + 1) ^ (-(3 / 2 : ℝ)) ≤ T.pl.N m ^ (-(2 : ℝ)) := by
    intro m hm
    have hNp := hNpos m; have hN1 := hone m
    have h1 : T.pl.N (m + 1) ^ (-(3 / 2 : ℝ)) ≤ (T.pl.N m ^ 2) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (hsq m hm) (by norm_num)
    have h2 : (T.pl.N m ^ 2) ^ (-(3 / 2 : ℝ)) = T.pl.N m ^ (-(3 : ℝ)) := by cas
    have h3 : T.pl.N m ^ (-(3 : ℝ)) ≤ T.pl.N m ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    rw [h2] at h1; exact h1.trans h3
  set H : ℝ := ∑ l ∈ Finset.Ico 1 Lst, ∑ i ∈ Finset.range (I + 1), a l i
  have hHterm : ∀ l ∈ Finset.Ico 1 Lst, 0 ≤ ∑ i ∈ Finset.range (I + 1), a l i := fun l hl ↦
    Finset.sum_nonneg fun i _ ↦ ha0 l i (Finset.mem_Ico.mp hl).1
  have hH0 : 0 ≤ H := Finset.sum_nonneg hHterm
  have hHle : ∀ l i, 1 ≤ l → l < Lst → i ≤ I → a l i ≤ H := by
    intro l i hl hlL hi
    have h1 : a l i ≤ ∑ i' ∈ Finset.range (I + 1), a l i' :=
      Finset.single_le_sum (f := fun i' ↦ a l i') (fun i' _ ↦ ha0 l i' hl)
        (Finset.mem_range.mpr (by omega))
    exact h1.trans (Finset.single_le_sum (f := fun l' ↦ ∑ i' ∈ Finset.range (I + 1), a l' i') hHterm
        (Finset.mem_Ico.mpr ⟨hl, hlL⟩))
  set s₀ : ℝ := T.pl.N Lst ^ (-(2 : ℝ))
  have hs₀pos : 0 < s₀ := Real.rpow_pos_of_pos (hNpos Lst) _
  have hs₀le : ∀ m, m ≤ Lst → s₀ ≤ T.pl.N m ^ (-(2 : ℝ)) := fun m hmL ↦
    Real.rpow_le_rpow_of_nonpos (hNpos m) (hNmono m Lst hmL) (by norm_num)
  refine ⟨H * (Lst : ℝ) / s₀ + 2 * (C1 + C2), by positivity, ?_⟩
  intro m hm i hicap hiI K'
  set S := T.pl.N m ^ (-(2 : ℝ))
  have hS0 : 0 ≤ S := Real.rpow_nonneg (hNpos m).le _
  change ∑ l ∈ Finset.Icc (m + 1) K', a l i ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (m + 1) K') (fun l ↦ l < Lst)]
  have hhead : ∑ l ∈ (Finset.Icc (m + 1) K').filter (fun l ↦ l < Lst), a l i ≤
      H * (Lst : ℝ) / s₀ * S := by
    by_cases hmL : m < Lst
    · have hsS : s₀ ≤ S := hs₀le m hmL.le
      have hcard : (((Finset.Icc (m + 1) K').filter (fun l ↦ l < Lst)).card : ℝ) ≤ (Lst : ℝ) := by
        have : (Finset.Icc (m + 1) K').filter (fun l ↦ l < Lst) ⊆ Finset.range Lst := by
          intro l hl
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hl).2
        exact_mod_cast (Finset.card_le_card this).trans (Finset.card_range Lst).le
      have h1 : ∑ l ∈ (Finset.Icc (m + 1) K').filter (fun l ↦ l < Lst), a l i ≤
          ∑ _ ∈ (Finset.Icc (m + 1) K').filter (fun l ↦ l < Lst), H := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hl
        exact hHle l i (by omega) hl.2 hiI
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : (((Finset.Icc (m + 1) K').filter (fun l ↦ l < Lst)).card : ℝ) * H ≤ (Lst : ℝ) * H :=
        mul_le_mul_of_nonneg_right hcard hH0
      have h3 : (Lst : ℝ) * H ≤ H * (Lst : ℝ) / s₀ * S := by
        have : H * (Lst : ℝ) / s₀ * S ≥ H * (Lst : ℝ) / s₀ * s₀ :=
          mul_le_mul_of_nonneg_left hsS (by positivity)
        rw [div_mul_cancel₀ _ hs₀pos.ne'] at this; linarith
      linarith
    · push Not at hmL
      have hempty : (Finset.Icc (m + 1) K').filter (fun l ↦ l < Lst) = ∅ := by
        ext l; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty,
            iff_false, not_and, not_lt]
        intro h; omega
      rw [hempty, Finset.sum_empty]; positivity
  have htail : ∑ l ∈ (Finset.Icc (m + 1) K').filter (fun l ↦ ¬ l < Lst), a l i ≤
      2 * (C1 + C2) * S := by
    have hC0 : 0 ≤ C1 + C2 := add_nonneg hC10 hC20
    have h1 : ∑ l ∈ (Finset.Icc (m + 1) K').filter (fun l ↦ ¬ l < Lst), a l i ≤
        ∑ l ∈ (Finset.Icc (m + 1) K').filter (fun l ↦ ¬ l < Lst),
          (C1 + C2) * T.pl.N l ^ (-(3 / 2 : ℝ)) := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Icc, not_lt] at hl
      exact hyoung m hm i hicap hiI l hl.2 (by omega)
    have h2 : ∑ l ∈ (Finset.Icc (m + 1) K').filter (fun l ↦ ¬ l < Lst),
        (C1 + C2) * T.pl.N l ^ (-(3 / 2 : ℝ)) ≤
        ∑ l ∈ Finset.Icc (m + 1) K', (C1 + C2) * T.pl.N l ^ (-(3 / 2 : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun l _ _ ↦ mul_nonneg hC0 (Real.rpow_nonneg (hNpos l).le _))
    have h3 : ∑ l ∈ Finset.Icc (m + 1) K', (C1 + C2) * T.pl.N l ^ (-(3 / 2 : ℝ)) ≤
        (C1 + C2) * (2 * S) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((hgeom m hm K').trans (by linarith [hN32 m hm])) hC0
    linarith
  calc _ ≤ H * (Lst : ℝ) / s₀ * S + 2 * (C1 + C2) * S := add_le_add hhead htail
    _ = (H * (Lst : ℝ) / s₀ + 2 * (C1 + C2)) * S := by ring

/-- The node row sums from layer `m` on are at most `D` times the pinned size times
`Rnd_(j+1)(m)^i`. -/
private theorem nodeRel_deriv_bound_s_asm_6_aux_F3P2 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hone : ∀ n, 1 ≤ T.pl.N n) (hsq : ∀ m, 1 ≤ m → T.pl.N m ^ 2 ≤ T.pl.N (m + 1))
    (hNmono : ∀ l m, l ≤ m → T.pl.N l ≤ T.pl.N m)
    (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m)) (j I : ℕ)
    (Ls E LvP LsG LvG : ℕ → ℝ) (Kc KE Kv : ℝ) (hKc : 1 ≤ Kc) (hKE : 0 ≤ KE) (hKv : 0 ≤ Kv)
    (hLs : ∀ l, 1 ≤ l → 0 ≤ Ls l ∧ Ls l ≤ Kc * Rnd Cg T j l)
    (hE : ∀ l, 1 ≤ l → 0 ≤ E l ∧ (2 ≤ l → E l ≤ KE * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l)))
    (hLvP : ∀ l, 1 ≤ l → 0 ≤ LvP l ∧
      LvP l ≤ Kv * (T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 7 / 4 * (T.pl.P l).β) * T.gaugeL Cg l))
    (hLsG : ∀ l, 1 ≤ l → 0 ≤ LsG l ∧
      LsG l ≤ Kc * (Rnd Cg T j l * T.pl.N l ^ (3 / 4 * (T.pl.P l).β)))
    (hLvG : ∀ l, 1 ≤ l → 0 ≤ LvG l ∧
      LvG l ≤ Kv * (T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * T.gaugeL Cg l ^ 2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m, 1 ≤ m → ∀ i : ℕ, i ≤ Tower.m0β (T.pl.P m).β + 2 → i ≤ I → ∀ K', m ≤ K' →
      (Ls m + E m) ^ i * LvP m + ∑ l ∈ Finset.Icc (m + 1) K',
        ((Ls l + E l) ^ i * LvP l + LsG l ^ (i + 1) * LvG l) ≤
        D * (envU Cg T (j + 1) m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m +
          T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m) *
            Rnd Cg T (j + 1) m ^ i := by
  obtain ⟨D₁, hD₁0, htail⟩ :=
    nodeRel_deriv_bound_s_asm_6_aux_F3_tail2 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hone hsq
        hNmono hlog1 j I
    Ls E LvP LsG LvG Kc KE Kv hKc hKE hKv hLs hE hLvP hLsG hLvG
  set SXf : ℕ → ℝ := fun m ↦
      (envU Cg T (j + 1) m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m +
        T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m)
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hNpos : ∀ l, 0 < T.pl.N l := fun l ↦ zero_lt_one.trans_le (hone l)
  have hNm : ∀ m, 1 ≤ m → T.pl.N m = (T.pl.P m).N := fun m hm ↦ by
    simp [TowerData.N, show m ≠ 0 by omega]
  have hσ0 : ∀ l, 0 ≤ T.pl.sigmaFlat l := fun l ↦ Real.sqrt_nonneg _
  have hψ0 : ∀ l, 0 ≤ T.pl.psi0 (l + 1) := fun l ↦ (hFS.pos l).1.le
  have henv0 : ∀ n l, 0 ≤ envU Cg T n l := fun n l ↦
    node_deriv_bound_s_asm_6_aux_envU_nonneg Cg T n l (hone l) (zero_le_one.trans (hone _))
  have hgL1 : ∀ m, 1 ≤ m → 1 ≤ T.gaugeL Cg m := fun m hm ↦ by
    unfold TowerData.gaugeL LayerParams.gauge; rw [← hNm m hm]
    exact Real.one_le_rpow (hlog1 m hm) (hΘ.cg _ (T.pl.P m).β_pos).le
  have henv1 : ∀ m, 1 ≤ m → 1 ≤ envU Cg T (j + 1) m := fun m hm ↦
    timeReg_layer_nodeVel_ring_aux_one_le_envU NStar Cr Cg T hT hΘ.cg (j + 1) m hm
  have hRnd1 : ∀ m, 1 ≤ m → 1 ≤ Rnd Cg T (j + 1) m := fun m hm ↦ by
    unfold Rnd; have := mul_nonneg (hψ0 m) (hσ0 m); linarith [henv1 m hm]
  have hSndlb : ∀ m, 1 ≤ m → T.pl.N m ^ (-(2 : ℝ)) ≤ SXf m := by
    intro m hm
    change T.pl.N m ^ (-(2 : ℝ)) ≤ envU Cg T (j + 1) m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) *
        T.gaugeL Cg m +
      T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m
    have hNp := hNpos m; have hN1 := hone m
    have h2 : T.pl.N m ^ (-(2 : ℝ)) ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by have := (T.pl.P m).β_pos; linarith)
    have hsec : 0 ≤ T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m :=
      mul_nonneg (mul_nonneg (hσ0 m) (Real.rpow_nonneg hNp.le _)) (zero_le_one.trans (hgL1 m hm))
    calc T.pl.N m ^ (-(2 : ℝ)) = 1 * T.pl.N m ^ (-(2 : ℝ)) * 1 + 0 := by ring
      _ ≤ envU Cg T (j + 1) m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m +
          T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m :=
          add_le_add
            (mul_le_mul (mul_le_mul (henv1 m hm) h2 (Real.rpow_nonneg hNp.le _) (henv0 _ _))
              (hgL1 m hm) zero_le_one
            (mul_nonneg (henv0 _ _) (Real.rpow_nonneg hNp.le _))) hsec
  have hSnd0 : ∀ m, 1 ≤ m → 0 ≤ SXf m :=
    fun m hm ↦ (Real.rpow_nonneg (hNpos m).le _).trans (hSndlb m hm)
  have hKK : 0 ≤ Kc + KE := by linarith
  have hdiag : ∀ m, 2 ≤ m → ∀ i, i ≤ I → (Ls m + E m) ^ i * LvP m ≤
      (Kc + KE) ^ I * Kv * (SXf m * Rnd Cg T (j + 1) m ^ i) := by
    intro m hm2 i hiI
    have hm : 1 ≤ m := by omega
    have hNp := hNpos m; have hN1 := hone m
    have hRmono : Rnd Cg T j m ≤ Rnd Cg T (j + 1) m := by
      unfold Rnd; linarith [nodeRel_deriv_bound_s_asm_6_aux_envU_mono_succ (Pr := Pr)
          Cg T hone hlog1 j m hm]
    have hLE : Ls m + E m ≤ (Kc + KE) * Rnd Cg T (j + 1) m := by
      have h3 : T.pl.psi0 (m + 1) * T.pl.sigmaFlat m ≤ Rnd Cg T j m := by
        unfold Rnd; linarith [henv0 j m]
      calc Ls m + E m ≤ Kc * Rnd Cg T j m + KE * Rnd Cg T j m :=
            add_le_add (hLs m hm).2 (((hE m hm).2 hm2).trans (mul_le_mul_of_nonneg_left h3 hKE))
        _ = (Kc + KE) * Rnd Cg T j m := by ring
        _ ≤ (Kc + KE) * Rnd Cg T (j + 1) m := mul_le_mul_of_nonneg_left hRmono (by linarith)
    have hLE0 : 0 ≤ Ls m + E m := add_nonneg (hLs m hm).1 (hE m hm).1
    have hpow : (Ls m + E m) ^ i ≤ (Kc + KE) ^ I * Rnd Cg T (j + 1) m ^ i := by
      calc (Ls m + E m) ^ i ≤ ((Kc + KE) * Rnd Cg T (j + 1) m) ^ i := pow_le_pow_left₀ hLE0 hLE i
        _ = (Kc + KE) ^ i * Rnd Cg T (j + 1) m ^ i := mul_pow _ _ _
        _ ≤ (Kc + KE) ^ I * Rnd Cg T (j + 1) m ^ i :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hiI)
              (pow_nonneg (zero_le_one.trans (hRnd1 m hm)) _)
    have hLvS : LvP m ≤ Kv * SXf m := by
      refine (hLvP m hm).2.trans (mul_le_mul_of_nonneg_left ?_ hKv)
      change _ ≤ envU Cg T (j + 1) m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m +
        T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m
      have h1 : 0 ≤ envU Cg T (j + 1) m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m :=
        mul_nonneg (mul_nonneg (henv0 _ _) (Real.rpow_nonneg hNp.le _))
          (zero_le_one.trans (hgL1 m hm))
      linarith
    calc (Ls m + E m) ^ i * LvP m
        ≤ ((Kc + KE) ^ I * Rnd Cg T (j + 1) m ^ i) * (Kv * SXf m) :=
          mul_le_mul hpow hLvS (hLvP m hm).1
            (mul_nonneg (pow_nonneg hKK _) (pow_nonneg (zero_le_one.trans (hRnd1 m hm)) _))
      _ = (Kc + KE) ^ I * Kv * (SXf m * Rnd Cg T (j + 1) m ^ i) := by ring
  set HP : ℝ := ∑ i ∈ Finset.range (I + 1), (Ls 1 + E 1) ^ i * LvP 1
  have hHP0 : 0 ≤ HP := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (pow_nonneg (add_nonneg (hLs 1 le_rfl).1 (hE 1 le_rfl).1) _) (hLvP 1 le_rfl).1
  set s₁ : ℝ := T.pl.N 1 ^ (-(2 : ℝ))
  have hs₁pos : 0 < s₁ := Real.rpow_pos_of_pos (hNpos 1) _
  refine ⟨(Kc + KE) ^ I * Kv + HP / s₁ + D₁,
      add_nonneg (add_nonneg (mul_nonneg (pow_nonneg hKK _) hKv) (by positivity)) hD₁0, ?_⟩
  intro m hm i hicap hiI K' hK'
  set S := SXf m with hSdef
  set Rn := Rnd Cg T (j + 1) m with hRdef
  have hS0 : 0 ≤ S := hSnd0 m hm
  have hR1 : 1 ≤ Rn := hRnd1 m hm
  have hRi1 : 1 ≤ Rn ^ i := one_le_pow₀ hR1
  have hSR : S ≤ S * Rn ^ i := by nlinarith
  have hSlb : T.pl.N m ^ (-(2 : ℝ)) ≤ S := hSndlb m hm
  change (Ls m + E m) ^ i * LvP m + ∑ l ∈ Finset.Icc (m + 1) K',
      ((Ls l + E l) ^ i * LvP l + LsG l ^ (i + 1) * LvG l) ≤
    ((Kc + KE) ^ I * Kv + HP / s₁ + D₁) * S * Rn ^ i
  have hD1 : (Ls m + E m) ^ i * LvP m ≤ ((Kc + KE) ^ I * Kv + HP / s₁) * (S * Rn ^ i) := by
    rcases Nat.lt_or_ge m 2 with hm1 | hm2
    · have hm1' : m = 1 := by omega
      subst hm1'
      have h1 : (Ls 1 + E 1) ^ i * LvP 1 ≤ HP :=
        Finset.single_le_sum (f := fun i' ↦ (Ls 1 + E 1) ^ i' * LvP 1)
          (fun i' _ ↦
            mul_nonneg (pow_nonneg (add_nonneg (hLs 1 le_rfl).1 (hE 1 le_rfl).1) _)
            (hLvP 1 le_rfl).1)
          (Finset.mem_range.mpr (by omega))
      have h2 : HP ≤ HP / s₁ * (S * Rn ^ i) := by
        have : HP / s₁ * (S * Rn ^ i) ≥ HP / s₁ * s₁ :=
          mul_le_mul_of_nonneg_left (hSlb.trans hSR) (div_nonneg hHP0 hs₁pos.le)
        rw [div_mul_cancel₀ HP hs₁pos.ne'] at this; linarith
      have h3 : 0 ≤ (Kc + KE) ^ I * Kv * (S * Rn ^ i) :=
        mul_nonneg (mul_nonneg (pow_nonneg hKK _) hKv) (mul_nonneg hS0 (by positivity))
      nlinarith
    · have h1 := hdiag m hm2 i hiI
      have h3 : 0 ≤ HP / s₁ * (S * Rn ^ i) := by positivity
      nlinarith
  have hT2 : ∑ l ∈ Finset.Icc (m + 1) K', ((Ls l + E l) ^ i * LvP l + LsG l ^ (i + 1) * LvG l) ≤
      D₁ * (S * Rn ^ i) :=
    (htail m hm i hicap hiI K').trans (mul_le_mul_of_nonneg_left (hSlb.trans hSR) hD₁0)
  calc _ ≤ ((Kc + KE) ^ I * Kv + HP / s₁) * (S * Rn ^ i) + D₁ * (S * Rn ^ i) := add_le_add hD1 hT2
    _ = ((Kc + KE) ^ I * Kv + HP / s₁ + D₁) * S * Rn ^ i := by ring

/-- The node row sums from layer `m` on are at most `D` times the pinned plus the growing sizes. -/
private theorem nodeRel_deriv_bound_s_asm_6_aux_F3T (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hone : ∀ n, 1 ≤ T.pl.N n) (hsq : ∀ m, 1 ≤ m → T.pl.N m ^ 2 ≤ T.pl.N (m + 1))
    (hNmono : ∀ l m, l ≤ m → T.pl.N l ≤ T.pl.N m)
    (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m)) (j I : ℕ)
    (Ls E LvP LsG LvG : ℕ → ℝ) (Kc KE Kv : ℝ) (hKc : 1 ≤ Kc) (hKE : 0 ≤ KE) (hKv : 0 ≤ Kv)
    (hLs : ∀ l, 1 ≤ l → 0 ≤ Ls l ∧ Ls l ≤ Kc * Rnd Cg T j l)
    (hE : ∀ l, 1 ≤ l → 0 ≤ E l ∧ (2 ≤ l → E l ≤ KE * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l)))
    (hLvP : ∀ l, 1 ≤ l → 0 ≤ LvP l ∧
      LvP l ≤ Kv * (T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 7 / 4 * (T.pl.P l).β) * T.gaugeL Cg l))
    (hLsG : ∀ l, 1 ≤ l → 0 ≤ LsG l ∧
      LsG l ≤ Kc * (Rnd Cg T j l * T.pl.N l ^ (3 / 4 * (T.pl.P l).β)))
    (hLvG : ∀ l, 1 ≤ l → 0 ≤ LvG l ∧
      LvG l ≤ Kv * (T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * T.gaugeL Cg l ^ 2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m, 1 ≤ m → ∀ i : ℕ, i ≤ Tower.m0β (T.pl.P m).β + 2 → i ≤ I → ∀ K',
      ∑ l ∈ Finset.Icc m K', ((Ls l + E l) ^ i * LvP l + LsG l ^ (i + 1) * LvG l) ≤
        D * ((envU Cg T (j + 1) m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m +
              T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m) *
                Rnd Cg T (j + 1) m ^ i +
            (Rnd Cg T (j + 1) m * T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2) *
              (Rnd Cg T (j + 1) m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β)) ^ i) := by
  obtain ⟨DP, hDP0, hP⟩ := nodeRel_deriv_bound_s_asm_6_aux_F3P2 NStar Cr Cg K hK χ₀ hχ η T hT hΘ
      hone hsq hNmono hlog1 j I
    Ls E LvP LsG LvG Kc KE Kv hKc hKE hKv hLs hE hLvP hLsG hLvG
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hNpos : ∀ l, 0 < T.pl.N l := fun l ↦ zero_lt_one.trans_le (hone l)
  have hNm : ∀ m, 1 ≤ m → T.pl.N m = (T.pl.P m).N := fun m hm ↦ by
    simp [TowerData.N, show m ≠ 0 by omega]
  have hσ0 : ∀ l, 0 ≤ T.pl.sigmaFlat l := fun l ↦ Real.sqrt_nonneg _
  have hψ0 : ∀ l, 0 ≤ T.pl.psi0 (l + 1) := fun l ↦ (hFS.pos l).1.le
  have henv0 : ∀ n l, 0 ≤ envU Cg T n l := fun n l ↦
    node_deriv_bound_s_asm_6_aux_envU_nonneg Cg T n l (hone l) (zero_le_one.trans (hone _))
  have hgL1 : ∀ m, 1 ≤ m → 1 ≤ T.gaugeL Cg m := fun m hm ↦ by
    unfold TowerData.gaugeL LayerParams.gauge; rw [← hNm m hm]
    exact Real.one_le_rpow (hlog1 m hm) (hΘ.cg _ (T.pl.P m).β_pos).le
  have hRnd0 : ∀ n m, 1 ≤ m → 0 ≤ Rnd Cg T n m := fun n m _ ↦ by
    unfold Rnd; exact add_nonneg (henv0 n m) (mul_nonneg (hψ0 m) (hσ0 m))
  have hRmono : ∀ m, 1 ≤ m → Rnd Cg T j m ≤ Rnd Cg T (j + 1) m := fun m hm ↦ by
    unfold Rnd; linarith [nodeRel_deriv_bound_s_asm_6_aux_envU_mono_succ (Pr := Pr)
        Cg T hone hlog1 j m hm]
  have hK0 : 0 ≤ Kc := by linarith
  refine ⟨DP + Kc ^ (I + 1) * Kv, add_nonneg hDP0 (by positivity), ?_⟩
  intro m hm i hicap hiI K'
  set SP := envU Cg T (j + 1) m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m +
    T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m
  set Rn := Rnd Cg T (j + 1) m
  set SG := Rnd Cg T (j + 1) m * T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) *
      T.gaugeL Cg m ^ 2 with hSG
  set RG := Rnd Cg T (j + 1) m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) with hRG
  have hNp := hNpos m
  have hSP0 : 0 ≤ SP :=
    add_nonneg (mul_nonneg (mul_nonneg (henv0 _ _) (Real.rpow_nonneg hNp.le _))
        (zero_le_one.trans (hgL1 m hm)))
    (mul_nonneg (mul_nonneg (hσ0 m) (Real.rpow_nonneg hNp.le _)) (zero_le_one.trans (hgL1 m hm)))
  have hRn0 : 0 ≤ Rn := hRnd0 _ m hm
  have hSG0 : 0 ≤ SG := mul_nonneg (mul_nonneg hRn0 (Real.rpow_nonneg hNp.le _))
      (pow_nonneg (zero_le_one.trans (hgL1 m hm)) 2)
  have hRG0 : 0 ≤ RG := mul_nonneg hRn0 (Real.rpow_nonneg hNp.le _)
  by_cases hK : m ≤ K'
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩),
      show (Finset.Icc m K').erase m = Finset.Icc (m + 1) K' from by
        ext l; simp only [Finset.mem_erase, Finset.mem_Icc]; omega]
    have h1 := hP m hm i hicap hiI K' hK
    have hgrow : LsG m ^ (i + 1) * LvG m ≤ Kc ^ (I + 1) * Kv * (SG * RG ^ i) := by
      have hLs0 := (hLsG m hm).1
      have hRGj : Rnd Cg T j m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) ≤ RG :=
        mul_le_mul_of_nonneg_right (hRmono m hm) (Real.rpow_nonneg hNp.le _)
      have hL : LsG m ≤ Kc * RG := (hLsG m hm).2.trans (mul_le_mul_of_nonneg_left hRGj hK0)
      have hpow : LsG m ^ (i + 1) ≤ Kc ^ (I + 1) * RG ^ (i + 1) := by
        calc LsG m ^ (i + 1) ≤ (Kc * RG) ^ (i + 1) := pow_le_pow_left₀ hLs0 hL _
          _ = Kc ^ (i + 1) * RG ^ (i + 1) := mul_pow _ _ _
          _ ≤ Kc ^ (I + 1) * RG ^ (i + 1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hKc (by omega)) (pow_nonneg hRG0 _)
      have hV : LvG m ≤ Kv * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2) :=
        (hLvG m hm).2
      have hkey : RG ^ (i + 1) * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2) =
          SG * RG ^ i := by
        have he : T.pl.N m ^ (3 / 4 * (T.pl.P m).β) * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) =
            T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) := by
          rw [← Real.rpow_add hNp]; congr 1; ring
        rw [pow_succ, hRG, hSG, ← he]; ring
      calc LsG m ^ (i + 1) * LvG m ≤
            (Kc ^ (I + 1) * RG ^ (i + 1)) *
            (Kv * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2)) :=
            mul_le_mul hpow hV (hLvG m hm).1 (by positivity)
        _ = Kc ^ (I + 1) * Kv * (RG ^ (i + 1) *
            (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2)) := by ring
        _ = Kc ^ (I + 1) * Kv * (SG * RG ^ i) := by rw [hkey]
    have hA0 : 0 ≤ SP * Rn ^ i := mul_nonneg hSP0 (pow_nonneg hRn0 _)
    have hB0 : 0 ≤ SG * RG ^ i := mul_nonneg hSG0 (pow_nonneg hRG0 _)
    have hsum : (Ls m + E m) ^ i * LvP m + LsG m ^ (i + 1) * LvG m +
        ∑ l ∈ Finset.Icc (m + 1) K', ((Ls l + E l) ^ i * LvP l + LsG l ^ (i + 1) * LvG l) ≤
        DP * (SP * Rn ^ i) + Kc ^ (I + 1) * Kv * (SG * RG ^ i) := by linarith
    calc (Ls m + E m) ^ i * LvP m + LsG m ^ (i + 1) * LvG m +
          ∑ l ∈ Finset.Icc (m + 1) K', ((Ls l + E l) ^ i * LvP l + LsG l ^ (i + 1) * LvG l)
        ≤ DP * (SP * Rn ^ i) + Kc ^ (I + 1) * Kv * (SG * RG ^ i) := hsum
      _ ≤ (DP + Kc ^ (I + 1) * Kv) * (SP * Rn ^ i + SG * RG ^ i) := by
        nlinarith [mul_nonneg hDP0 hB0,
            mul_nonneg (by positivity : (0 : ℝ) ≤ Kc ^ (I + 1) * Kv) hA0]
  · push Not at hK
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg (add_nonneg hDP0 (by positivity))
        (add_nonneg (mul_nonneg hSP0 (pow_nonneg hRn0 _)) (mul_nonneg hSG0 (pow_nonneg hRG0 _)))

/-- `Rnd_j(l) ≤ C8 Rnd_(j+1)(m)` for older layers `l < m`. -/
theorem nodeRel_deriv_bound_s_asm_6_aux_F8 (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hone : ∀ n, 1 ≤ T.pl.N n) (hNmono : ∀ l m, l ≤ m → T.pl.N l ≤ T.pl.N m)
    (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m)) (j : ℕ) :
    ∃ C8 : ℝ, 1 ≤ C8 ∧ ∀ m l : ℕ, 1 ≤ l → l < m → Rnd Cg T j l ≤ C8 * Rnd Cg T (j + 1) m := by
  obtain ⟨Kr, _, hKr⟩ := nodeRel_deriv_bound_s_asm_6_aux_F2 NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg
      hΘ.cg hΘ.crle hone hNmono hlog1 j
  obtain ⟨Cσ, hCσ, hσ⟩ := sigmaFlat_le_pow NStar Cr Cg K hK χ₀ hχ η T hT hΘ
  set Cψ : ℝ := max 1 (T.pl.psi0 1)
  have hψ : ∀ m, 1 ≤ m → 0 ≤ T.pl.psi0 (m + 1) ∧ T.pl.psi0 (m + 1) ≤ Cψ :=
    psi0_succ_le_max_ring NStar Cr Cg T hT
  have hNpos : ∀ l, 0 < T.pl.N l := fun l ↦ zero_lt_one.trans_le (hone l)
  have henv0 : ∀ n l, 0 ≤ envU Cg T n l := fun n l ↦
    node_deriv_bound_s_asm_6_aux_envU_nonneg Cg T n l (hone l) (zero_le_one.trans (hone _))
  have henv3 : ∀ m, 1 ≤ m → T.pl.N (m - 1) ^ 3 ≤ envU Cg T (j + 1) m := by
    intro m hm
    unfold envU
    have hK1 : 1 ≤ Layer.Kreg (j + 1) (T.pl.P m).β := by
      unfold Layer.Kreg
      refine one_le_pow₀ ?_
      have h1 := Nat.cast_nonneg (α := ℝ) (Layer.kmaxβ (T.pl.P m).β)
      have h2 := Nat.cast_nonneg (α := ℝ) (j + 1)
      linarith
    have hL1 : 1 ≤ Real.log (T.pl.N m) ^ SolutionConstruction.EregS7 Pr Cg (j + 1) (T.pl.P m).β :=
      Real.one_le_rpow (hlog1 m hm)
        (nodeRel_deriv_bound_s_asm_6_aux_F2_E0 (Pr := Pr) Cg hΘ.cg (j + 1) _ (T.pl.P m).β_pos)
    have hN3 : 0 ≤ T.pl.N (m - 1) ^ 3 := pow_nonneg (hNpos _).le 3
    calc T.pl.N (m - 1) ^ 3 = 1 * 1 * T.pl.N (m - 1) ^ 3 := by ring
      _ ≤ Layer.Kreg (j + 1) (T.pl.P m).β * Real.log (T.pl.N m) ^
          SolutionConstruction.EregS7 Pr Cg (j + 1)
          (T.pl.P m).β * T.pl.N (m - 1) ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hK1 hL1 zero_le_one (by linarith)) hN3
  refine ⟨max 1 (Kr + Cψ * Cσ), le_max_left _ _, fun m l hl hlm ↦ ?_⟩
  have hm : 1 ≤ m := by omega
  have hN1 := hone l
  have h1 : envU Cg T j l ≤ Kr * envU Cg T (j + 1) m := by
    have h := hKr l m hl hlm
    have h0 := henv0 j l
    calc envU Cg T j l = envU Cg T j l * 1 := (mul_one _).symm
      _ ≤ envU Cg T j l * T.pl.N l := mul_le_mul_of_nonneg_left hN1 h0
      _ ≤ Kr * envU Cg T (j + 1) m := h
  have h2 : T.pl.psi0 (l + 1) * T.pl.sigmaFlat l ≤ Cψ * Cσ * envU Cg T (j + 1) m := by
    have hs : T.pl.sigmaFlat l ≤ Cσ * T.pl.N l := by
      refine (hσ l hl).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      calc T.pl.N l ^ (T.pl.P l).β ≤
            T.pl.N l ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [(T.pl.P l).β_le])
        _ = T.pl.N l := Real.rpow_one _
    have hNl : T.pl.N l ≤ T.pl.N (m - 1) ^ 3 := by
      have h3 : T.pl.N l ≤ T.pl.N (m - 1) := hNmono l (m - 1) (by omega)
      have h4 : T.pl.N (m - 1) ≤ T.pl.N (m - 1) ^ 3 := by
        have := hone (m - 1)
        calc T.pl.N (m - 1) = T.pl.N (m - 1) ^ 1 := (pow_one _).symm
          _ ≤ T.pl.N (m - 1) ^ 3 := pow_le_pow_right₀ this (by norm_num)
      exact h3.trans h4
    calc T.pl.psi0 (l + 1) * T.pl.sigmaFlat l ≤ Cψ * (Cσ * T.pl.N l) :=
          mul_le_mul (hψ l hl).2 hs (Real.sqrt_nonneg _)
            (by linarith [le_max_left (1 : ℝ) (T.pl.psi0 1)])
      _ ≤ Cψ * (Cσ * T.pl.N (m - 1) ^ 3) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNl (by linarith))
              (by linarith [le_max_left (1 : ℝ) (T.pl.psi0 1)])
      _ ≤ Cψ * (Cσ * envU Cg T (j + 1) m) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (henv3 m hm) (by linarith))
              (by linarith [le_max_left (1 : ℝ) (T.pl.psi0 1)])
      _ = Cψ * Cσ * envU Cg T (j + 1) m := by ring
  have hσm0 : 0 ≤ T.pl.sigmaFlat m := Real.sqrt_nonneg _
  have hψσ0 : 0 ≤ T.pl.psi0 (m + 1) * T.pl.sigmaFlat m := mul_nonneg (hψ m hm).1 hσm0
  have he0 := henv0 (j + 1) m
  unfold Rnd
  calc envU Cg T j l + T.pl.psi0 (l + 1) * T.pl.sigmaFlat l ≤ Kr * envU Cg T (j + 1) m +
        Cψ * Cσ * envU Cg T (j + 1) m := add_le_add h1 h2
    _ = (Kr + Cψ * Cσ) * envU Cg T (j + 1) m := by ring
    _ ≤ max 1 (Kr + Cψ * Cσ) * (envU Cg T (j + 1) m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) :=
        mul_le_mul (le_max_right _ _) (by linarith) he0 (by positivity)

/-- `varpiS k ≤ Cϖ ψ₀(k + 2) σ_flat (k + 1)`. -/
theorem nodeRel_deriv_bound_s_asm_6_aux_varpiBound (NStar Cr Cg : ℝ → ℝ)
    {pde : Tower.PDEIface g κc Pr} {Kop : (R2 → ℝ) → R2 → R2}
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde Kop NStar Cr Cg b T) :
    ∃ Cϖ : ℝ, 0 ≤ Cϖ ∧ ∀ k, 1 ≤ k →
    T.pl.varpiS k ≤ Cϖ * (T.pl.psi0 (k + 2) * T.pl.sigmaFlat (k + 1)) := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨C₁, hC₁⟩ := hFS.sigma_psi
  obtain ⟨q, hq0, hq1, hlad⟩ := hFS.varpi_ladder
  refine ⟨max 1 C₁, by positivity, fun k _ ↦ ?_⟩
  have hσ0 : 0 ≤ T.pl.sigmaFlat (k + 1) := Real.sqrt_nonneg _
  have hψ0 : 0 ≤ T.pl.psi0 (k + 2) := (hFS.pos (k + 1)).1.le
  have hstep : T.pl.varpiS k ≤ T.pl.varpiS (k + 1) :=
    (hlad k).trans (by nlinarith [(hFS.pos (k + 1)).2])
  calc T.pl.varpiS k ≤ T.pl.varpiS (k + 1) := hstep
    _ ≤ C₁ * T.pl.sigmaFlat (k + 1) * T.pl.psi0 (k + 1 + 1) := (hC₁ (k + 1)).2
    _ = C₁ * (T.pl.psi0 (k + 2) * T.pl.sigmaFlat (k + 1)) := by ring
    _ ≤ max 1 C₁ * (T.pl.psi0 (k + 2) * T.pl.sigmaFlat (k + 1)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hψ0 hσ0)

/-- Comparisons between `Rnd` and `Rnd N^(3β/4)`, with monotonicity in the order. -/
private theorem nodeRel_deriv_bound_s_asm_6_aux_RndGrow_facts (NStar Cr Cg : ℝ → ℝ)
    {pde : Tower.PDEIface g κc Pr} {Kop : (R2 → ℝ) → R2 → R2}
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde Kop NStar Cr Cg b T)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (hone : ∀ n, 1 ≤ T.pl.N n) (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m))
    (j m : ℕ) (hm : 1 ≤ m) :
    Rnd Cg T j m ≤ Rnd Cg T j m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) ∧
    1 ≤ Rnd Cg T j m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) ∧
    Rnd Cg T j m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) ≤
      Rnd Cg T (j + 1) m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) ∧
    Rnd Cg T j m * T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 ≤
      Rnd Cg T (j + 1) m * T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hNp : 0 < T.pl.N m := zero_lt_one.trans_le (hone m)
  have hβ := (T.pl.P m).β_pos
  have hψσ : 0 ≤ T.pl.psi0 (m + 1) * T.pl.sigmaFlat m :=
    mul_nonneg (hFS.pos m).1.le (Real.sqrt_nonneg _)
  have henv1 : 1 ≤ envU Cg T j m := by
    unfold envU
    have hK1 : 1 ≤ Layer.Kreg j (T.pl.P m).β := by
      unfold Layer.Kreg
      refine one_le_pow₀ ?_
      linarith
    have hL1 : 1 ≤ Real.log (T.pl.N m) ^ SolutionConstruction.EregS7 Pr Cg j (T.pl.P m).β :=
      Real.one_le_rpow (hlog1 m hm) (nodeRel_deriv_bound_s_asm_6_aux_F2_E0 (Pr := Pr) Cg hCg j _ hβ)
    have hN3 : 1 ≤ T.pl.N (m - 1) ^ 3 := one_le_pow₀ (hone _)
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Layer.Kreg j (T.pl.P m).β * Real.log (T.pl.N m) ^ SolutionConstruction.EregS7 Pr Cg
          j (T.pl.P m).β *
          T.pl.N (m - 1) ^ 3 :=
          mul_le_mul (mul_le_mul hK1 hL1 zero_le_one (by linarith)) hN3 zero_le_one (by nlinarith)
  have hR1 : 1 ≤ Rnd Cg T j m := by unfold Rnd; linarith
  have hq1 : 1 ≤ T.pl.N m ^ (3 / 4 * (T.pl.P m).β) := Real.one_le_rpow (hone m) (by positivity)
  have hmono : Rnd Cg T j m ≤ Rnd Cg T (j + 1) m := by
    unfold Rnd; linarith [nodeRel_deriv_bound_s_asm_6_aux_envU_mono_succ (Pr := Pr)
        Cg T hone hlog1 j m hm]
  refine ⟨by nlinarith, by nlinarith, mul_le_mul_of_nonneg_right hmono (by linarith), ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg hNp.le _))
      (pow_nonneg (by
    have hNm : T.pl.N m = (T.pl.P m).N := by simp [TowerData.N, show m ≠ 0 by omega]
    unfold TowerData.gaugeL LayerParams.gauge; rw [← hNm]; exact Real.rpow_nonneg
        (Real.log_nonneg (hone m)) _) 2)

/-- `nodeRel_deriv_bound_s_asm_6_aux_F6P` written with `Snd`. -/
theorem nodeRel_deriv_bound_s_asm_6_aux_F6 (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hone : ∀ n, 1 ≤ T.pl.N n) (hsq : ∀ m, 1 ≤ m → T.pl.N m ^ 2 ≤ T.pl.N (m + 1))
    (hN01 : T.pl.N 0 ^ 2 ≤ T.pl.N 1)
    (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m)) (n : ℕ) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ m, 1 ≤ m →
      Snd Cg T n m ≤ S ∧ T.pl.N m * Snd Cg T n m ≤ S ∧ T.pl.N (m - 1) ^ 2 * Snd Cg T n m ≤ S ∧
      1 ≤ envU Cg T n m := by
  obtain ⟨S, hS1, hS⟩ := nodeRel_deriv_bound_s_asm_6_aux_F6P NStar Cr Cg K hK χ₀ hχ η T hT hΘ hone
      hsq hN01 hlog1 n
  exact ⟨S, hS1, fun m hm ↦ by unfold Snd; exact hS m hm⟩

/-- `nodeRel_deriv_bound_s_asm_6_aux_F6G2` written with `SndGrow`. -/
theorem nodeRel_deriv_bound_s_asm_6_aux_F6G (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hone : ∀ n, 1 ≤ T.pl.N n) (hsq : ∀ m, 1 ≤ m → T.pl.N m ^ 2 ≤ T.pl.N (m + 1))
    (hN01 : T.pl.N 0 ^ 2 ≤ T.pl.N 1)
    (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m)) (n : ℕ) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ m, 1 ≤ m →
      SndGrow Cg T n m ≤ S ∧ T.pl.N m * SndGrow Cg T n m ≤ S ∧
      T.pl.N (m - 1) ^ 2 * SndGrow Cg T n m ≤ S ∧ 1 ≤ envU Cg T n m := by
  obtain ⟨S, hS1, hS⟩ := nodeRel_deriv_bound_s_asm_6_aux_F6G2 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hone
      hsq hN01 hlog1 n
  exact ⟨S, hS1, fun m hm ↦ by unfold SndGrow; exact hS m hm⟩

/-- `nodeRel_deriv_bound_s_asm_6_aux_F3P2` written with `Snd`, `LvPin` and `RndGrow`. -/
theorem nodeRel_deriv_bound_s_asm_6_aux_F3Pw (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hone : ∀ n, 1 ≤ T.pl.N n) (hsq : ∀ m, 1 ≤ m → T.pl.N m ^ 2 ≤ T.pl.N (m + 1))
    (hNmono : ∀ l m, l ≤ m → T.pl.N l ≤ T.pl.N m)
    (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m)) (j I : ℕ)
    (Ls E LvP LsG LvG : ℕ → ℝ) (Kc KE Kv : ℝ) (hKc : 1 ≤ Kc) (hKE : 0 ≤ KE) (hKv : 0 ≤ Kv)
    (hLs : ∀ l, 1 ≤ l → 0 ≤ Ls l ∧ Ls l ≤ Kc * Rnd Cg T j l)
    (hE : ∀ l, 1 ≤ l → 0 ≤ E l ∧ (2 ≤ l → E l ≤ KE * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l)))
    (hLvP : ∀ l, 1 ≤ l → 0 ≤ LvP l ∧ LvP l ≤ Kv * LvPin Cg T l)
    (hLsG : ∀ l, 1 ≤ l → 0 ≤ LsG l ∧ LsG l ≤ Kc * RndGrow Cg T j l)
    (hLvG : ∀ l, 1 ≤ l → 0 ≤ LvG l ∧ LvG l ≤ Kv * LvGrow Cg T l) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m, 1 ≤ m → ∀ i : ℕ, i ≤ Tower.m0β (T.pl.P m).β + 2 → i ≤ I → ∀ K', m ≤ K' →
      (Ls m + E m) ^ i * LvP m + ∑ l ∈ Finset.Icc (m + 1) K',
        ((Ls l + E l) ^ i * LvP l + LsG l ^ (i + 1) * LvG l) ≤
        D * Snd Cg T (j + 1) m * Rnd Cg T (j + 1) m ^ i := by
  obtain ⟨D, hD0, hD⟩ := nodeRel_deriv_bound_s_asm_6_aux_F3P2 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hone
      hsq hNmono hlog1 j I
    Ls E LvP LsG LvG Kc KE Kv hKc hKE hKv hLs hE
    (fun l hl ↦ by have h := hLvP l hl; unfold LvPin at h; exact h)
    (fun l hl ↦ by have h := hLsG l hl; unfold RndGrow at h; exact h)
    (fun l hl ↦ by have h := hLvG l hl; unfold LvGrow at h; exact h)
  exact ⟨D, hD0, fun m hm i hi hiI K' hK' ↦ by unfold Snd; exact hD m hm i hi hiI K' hK'⟩

/-- `nodeRel_deriv_bound_s_asm_6_aux_F3T` written with `Snd`, `SndGrow` and `RndGrow`. -/
theorem nodeRel_deriv_bound_s_asm_6_aux_F3Tw (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hone : ∀ n, 1 ≤ T.pl.N n) (hsq : ∀ m, 1 ≤ m → T.pl.N m ^ 2 ≤ T.pl.N (m + 1))
    (hNmono : ∀ l m, l ≤ m → T.pl.N l ≤ T.pl.N m)
    (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m)) (j I : ℕ)
    (Ls E LvP LsG LvG : ℕ → ℝ) (Kc KE Kv : ℝ) (hKc : 1 ≤ Kc) (hKE : 0 ≤ KE) (hKv : 0 ≤ Kv)
    (hLs : ∀ l, 1 ≤ l → 0 ≤ Ls l ∧ Ls l ≤ Kc * Rnd Cg T j l)
    (hE : ∀ l, 1 ≤ l → 0 ≤ E l ∧ (2 ≤ l → E l ≤ KE * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l)))
    (hLvP : ∀ l, 1 ≤ l → 0 ≤ LvP l ∧ LvP l ≤ Kv * LvPin Cg T l)
    (hLsG : ∀ l, 1 ≤ l → 0 ≤ LsG l ∧ LsG l ≤ Kc * RndGrow Cg T j l)
    (hLvG : ∀ l, 1 ≤ l → 0 ≤ LvG l ∧ LvG l ≤ Kv * LvGrow Cg T l) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m, 1 ≤ m → ∀ i : ℕ, i ≤ Tower.m0β (T.pl.P m).β + 2 → i ≤ I → ∀ K',
      ∑ l ∈ Finset.Icc m K', ((Ls l + E l) ^ i * LvP l + LsG l ^ (i + 1) * LvG l) ≤
        D * (Snd Cg T (j + 1) m * Rnd Cg T (j + 1) m ^ i + SndGrow Cg T (j + 1) m *
          RndGrow Cg T (j + 1) m ^ i) := by
  obtain ⟨D, hD0, hD⟩ := nodeRel_deriv_bound_s_asm_6_aux_F3T NStar Cr Cg K hK χ₀ hχ η T hT hΘ hone
      hsq hNmono hlog1 j I
    Ls E LvP LsG LvG Kc KE Kv hKc hKE hKv hLs hE
    (fun l hl ↦ by have h := hLvP l hl; unfold LvPin at h; exact h)
    (fun l hl ↦ by have h := hLsG l hl; unfold RndGrow at h; exact h)
    (fun l hl ↦ by have h := hLvG l hl; unfold LvGrow at h; exact h)
  exact ⟨D, hD0, fun m hm i hi hiI K' ↦ by unfold Snd SndGrow RndGrow; exact hD m hm i hi hiI K'⟩

/-- `Rnd ≤ RndGrow`, `1 ≤ RndGrow`, and `RndGrow`, `SndGrow` increase with the order. -/
theorem nodeRel_deriv_bound_s_asm_6_aux_RndGrow_le (NStar Cr Cg : ℝ → ℝ)
    {pde : Tower.PDEIface g κc Pr} {Kop : (R2 → ℝ) → R2 → R2}
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde Kop NStar Cr Cg b T)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (hone : ∀ n, 1 ≤ T.pl.N n) (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m))
    (j m : ℕ) (hm : 1 ≤ m) :
    Rnd Cg T j m ≤ RndGrow Cg T j m ∧ 1 ≤ RndGrow Cg T j m ∧
    RndGrow Cg T j m ≤ RndGrow Cg T (j + 1) m ∧
    SndGrow Cg T j m ≤ SndGrow Cg T (j + 1) m := by
  unfold RndGrow SndGrow
  exact nodeRel_deriv_bound_s_asm_6_aux_RndGrow_facts NStar Cr Cg T hT hCg hone hlog1 j m hm

end SolutionConstruction
end Ring
end EulerBlowup
