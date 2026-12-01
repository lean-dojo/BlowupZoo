/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanErrors.StructGauge
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes

public import EulerBlowup.SolutionConstruction.LayerRows.FanRows
import CAS.CEGA

/-!
# Sums over the older layers for the site rows

Helpers for `siteRows_of_nodeRows_ring`: the power sums over the older layers are dominated by the
newest frequency and absorbed by `N_m^(-2+4β) P`
(`siteRows_of_nodeRows_ring_s_cyl_6_auxv_olderPowAbsorb`), and the flat rates sum to at most twice
the last one (`siteRows_of_nodeRows_ring_s_cyl_6_auxv_sigmaSum`). We also define the sequence of
constants of the bootstrapped site rows (`siteRows_of_nodeRows_ring_s_cyl_6_auxv_Bseq`), compare the
slow rates with `sigmaFlat`, and bound the site gradient sums by `α varpiS l`.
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

/-- `1 ≤ max(1, 1/ϖ₀)^(n+1) U` when `ϖ^i ≤ U` with `ϖ ≥ ϖ₀`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_c0'' (i n : ℕ) (hi : i ≤ n + 1) (ϖ₀ ϖ U : ℝ)
    (hϖ₀ : 0 < ϖ₀) (hmono : ϖ₀ ≤ ϖ)
    (hUi : ϖ ^ i ≤ U) :
    1 ≤ (max 1 ϖ₀⁻¹) ^ (n + 1) * U := by
  have hϖ0 : 0 ≤ ϖ := hϖ₀.le.trans hmono
  have h1 : 1 ≤ (max 1 ϖ₀⁻¹) * ϖ := by
    calc (1 : ℝ) = ϖ₀⁻¹ * ϖ₀ := by field_simp
      _ ≤ (max 1 ϖ₀⁻¹) * ϖ := mul_le_mul (le_max_right _ _) hmono hϖ₀.le
          (le_trans zero_le_one (le_max_left _ _))
  have h2 : 1 ≤ ((max 1 ϖ₀⁻¹) * ϖ) ^ i := one_le_pow₀ h1
  rw [mul_pow] at h2
  have h3 : (max 1 ϖ₀⁻¹) ^ i ≤ (max 1 ϖ₀⁻¹) ^ (n + 1) := pow_le_pow_right₀ (le_max_left _ _) hi
  calc (1 : ℝ) ≤ (max 1 ϖ₀⁻¹) ^ i * ϖ ^ i := h2
    _ ≤ (max 1 ϖ₀⁻¹) ^ (n + 1) * U := mul_le_mul h3 hUi (pow_nonneg hϖ0 i) (by positivity)

/-- `Ufan 1 ≤ (ψ₀(1) / ψ₀(2)) Ufan 0`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_Ufan1_le_base (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) (a : ℕ) :
    T.pl.Ufan 1 k a ≤ (T.pl.psi0 1 / T.pl.psi0 2) * T.pl.Ufan 0 k a ∧
    0 < T.pl.psi0 1 / T.pl.psi0 2 := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hψ1 : 0 < T.pl.psi0 1 := (hFS.pos 0).1
  have hψ2 : 0 < T.pl.psi0 2 := (hFS.pos 1).1
  refine ⟨?_, div_pos hψ1 hψ2⟩
  have hcur0 : ∀ m, 0 ≤ T.pl.psi0 (m + 1) * T.pl.varpiS m ^ a := fun m ↦
    mul_nonneg (hFS.pos m).1.le (pow_nonneg (hFS.pos m).2.le _)
  have hsub : ∑ m ∈ Finset.Icc 1 k, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ a ≤
      ∑ m ∈ Finset.Icc 0 k, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
      fun m _ _ ↦ hcur0 m
  unfold TowerData.Ufan
  rw [show (1 : ℕ) + 1 = 2 from rfl, show (0 : ℕ) + 1 = 1 from rfl, div_mul_div_comm,
      mul_comm (T.pl.psi0 1), ← div_mul_div_comm,
    div_self hψ1.ne', mul_one]
  exact div_le_div_of_nonneg_right hsub hψ2.le

/-- `∑_{i<m} N_i^c ≤ 2 N_m^(cβ/4)`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_olderPowSum (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (c : ℝ) (hc : 1 ≤ c) :
    ∀ m, 1 ≤ m → ∑ i ∈ Finset.Ico 1 m, T.pl.N i ^ c ≤ 2 * T.pl.N m ^ (c * ((T.pl.P m).β / 4)) := by
  have hroom := fun m hm ↦ Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  have hNe : ∀ m, 1 ≤ m → Real.exp 1 ≤ T.pl.N m := fun m hm ↦ (hroom m hm).1
  have hN1 : ∀ m, 1 ≤ m → 1 ≤ T.pl.N m :=
    fun m hm ↦ le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) (hNe m hm)
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; simp only [zero_add, Std.le_refl, Finset.Ico_eq_empty_of_le, Finset.sum_empty,
          Nat.ofNat_pos, mul_nonneg_iff_of_pos_left]
      exact Real.rpow_nonneg (by linarith [hN1 1 le_rfl]) _
    have hprev : T.pl.N m ≤ T.pl.N (m + 1) ^ ((T.pl.P (m + 1)).β / 4) := by grind
    have hNm0 : 0 < T.pl.N m := by linarith [hN1 m hpos]
    have hNm1 := hN1 m hpos
    have hβm := (T.pl.P m).β_le
    have hβm0 := (T.pl.P m).β_pos
    rw [Finset.sum_Ico_succ_top (by omega)]
    have h1 : 2 * T.pl.N m ^ (c * ((T.pl.P m).β / 4)) ≤ T.pl.N m ^ c := by
      have hsplit : T.pl.N m ^ c = T.pl.N m ^ (c * (1 - (T.pl.P m).β / 4)) * T.pl.N m ^
          (c * ((T.pl.P m).β / 4)) := by
        rw [← Real.rpow_add hNm0]; ring_nf
      rw [hsplit]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hNm0.le _)
      have hexp : (99 / 100 : ℝ) ≤ c * (1 - (T.pl.P m).β / 4) := by nlinarith
      calc (2 : ℝ) ≤ Real.exp 1 ^ (99 / 100 : ℝ) := by cega
        _ ≤ T.pl.N m ^ (99 / 100 : ℝ) :=
          Real.rpow_le_rpow (Real.exp_pos 1).le (hNe m hpos) (by norm_num)
        _ ≤ T.pl.N m ^ (c * (1 - (T.pl.P m).β / 4)) := Real.rpow_le_rpow_of_exponent_le hNm1 hexp
    have h2 : T.pl.N m ^ c ≤ T.pl.N (m + 1) ^ (c * ((T.pl.P (m + 1)).β / 4)) := by
      calc T.pl.N m ^ c ≤ (T.pl.N (m + 1) ^ ((T.pl.P (m + 1)).β / 4)) ^ c := Real.rpow_le_rpow
            hNm0.le hprev (by linarith)
        _ = T.pl.N (m + 1) ^ (c * ((T.pl.P (m + 1)).β / 4)) := by
            rw [← Real.rpow_mul (by linarith [hN1 (m + 1) (by omega)])]; ring_nf
    calc ∑ i ∈ Finset.Ico 1 m, T.pl.N i ^ c + T.pl.N m ^ c ≤
          2 * T.pl.N m ^ (c * ((T.pl.P m).β / 4)) + T.pl.N m ^ c :=
          add_le_add (ih hpos) le_rfl
      _ ≤ T.pl.N m ^ c + T.pl.N m ^ c := add_le_add h1 le_rfl
      _ = 2 * T.pl.N m ^ c := by ring
      _ ≤ 2 * T.pl.N (m + 1) ^ (c * ((T.pl.P (m + 1)).β / 4)) := by linarith [h2]

/-- The older power sum times `N_m^(-2+4β) P` is at most `2 N_m^(-1)`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_olderPowAbsorb (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (n : ℕ) (c : ℝ) (hc : c ≤ 8 * ((n : ℝ) + 1)) (m : ℕ) (hm : 1 ≤ m)
    (hguard : n ≤ Tower.m0β (T.pl.P m).β) :
    2 * T.pl.N m ^ (c * ((T.pl.P m).β / 4)) *
      (T.pl.N m ^ (-2 + 4 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β)) ≤
      2 * T.pl.N m ^ (-(1 : ℝ)) := by
  obtain ⟨hNe, -, -, hP, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  set N : ℝ := T.pl.N m
  set β : ℝ := (T.pl.P m).β
  have hβ : 0 < β := (T.pl.P m).β_pos
  have hβle : β ≤ 1 / 80 := (T.pl.P m).β_le
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < N := by linarith
  have hm0 := timeReg_layer_ampRows_ring_s_cyl_6_aux_m0β_mul β hβ
  have hnR : (n : ℝ) ≤ (Tower.m0β β : ℝ) := by exact_mod_cast hguard
  have hexp : c * (β / 4) + (-2 + 4 * β) + β / 4 ≤ -(1 : ℝ) := by nlinarith
  have hX : N ^ (c * (β / 4)) * (N ^ (-2 + 4 * β) * (T.pl.P m).gauge (Cg β)) ≤ N ^ (-(1 : ℝ)) := by
    calc N ^ (c * (β / 4)) * (N ^ (-2 + 4 * β) * (T.pl.P m).gauge (Cg β))
        ≤ N ^ (c * (β / 4)) * (N ^ (-2 + 4 * β) * N ^ (β / 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP (Real.rpow_nonneg hN0.le _))
            (Real.rpow_nonneg hN0.le _)
      _ = N ^ (c * (β / 4) + (-2 + 4 * β) + β / 4) := by
        rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
      _ ≤ N ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 hexp
  linarith [hX]

/-- `X N^(-2+4β) P ≤ X N^(-1)`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_constAbsorb (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (n : ℕ) (m : ℕ) (hm : 1 ≤ m) (hguard : n ≤ Tower.m0β (T.pl.P m).β) (X : ℝ) (hX : 0 ≤ X) :
    X * (T.pl.N m ^ (-2 + 4 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β)) ≤
      X * T.pl.N m ^ (-(1 : ℝ)) := by
  have h := siteRows_of_nodeRows_ring_s_cyl_6_auxv_olderPowAbsorb NStar Cr Cg K hK χ₀ hχ η T hT
      hNreg hCrle n 0
    (by positivity) m hm hguard
  have hN0 : 0 < T.pl.N m := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl m
  rw [zero_mul, Real.rpow_zero, mul_one] at h
  have h' : T.pl.N m ^ (-2 + 4 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β) ≤
      T.pl.N m ^ (-(1 : ℝ)) := by linarith
  exact mul_le_mul_of_nonneg_left h' hX

/-- `∑_{i<l} σ_flat i ≤ 2 σ_flat (l - 1)`. -/
private theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_sigmaSum (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) (hk : 1 ≤ k) (l : ℕ) (hl : 1 ≤ l) (hlk : l ≤ k + 1) :
    ∑ i ∈ Finset.Ico 1 l, T.pl.sigmaFlat i ≤ 2 * T.pl.sigmaFlat (l - 1) := by
  have hκ := hT.kpos
  have hSR : T.StateRed Cg k := (hT.state k hk).1
  have hstep : ∀ i, 1 ≤ i + 1 → i + 1 ≤ k → 2 * T.pl.sigmaFlat i ≤ T.pl.sigmaFlat (i + 1) := by
    intro i _ hik
    have hA0 : 0 < T.pl.Aflat i := hSR.Aflat_pos i (by omega)
    have hρ : (1e10 : ℝ) ≤ T.pl.rho (i + 1) := hSR.S7_rho (i + 1) (by omega) hik
    unfold TowerData.rho at hρ
    rw [show i + 1 - 1 = i from rfl, le_div_iff₀ hA0] at hρ
    unfold TowerData.sigmaFlat
    have hpos : 0 < 2 * Real.sqrt (κc * T.pl.Aflat i) :=
      mul_pos two_pos (Real.sqrt_pos.2 (mul_pos hκ hA0))
    refine (Real.le_sqrt' hpos).2 ?_
    rw [mul_pow, Real.sq_sqrt (mul_pos hκ hA0).le]
    nlinarith [hκ.le]
  have hσ0 : ∀ i, 0 ≤ T.pl.sigmaFlat i := fun i ↦ Real.sqrt_nonneg _
  induction l with
  | zero => omega
  | succ l ih =>
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; simp; linarith [hσ0 0]
    rw [Finset.sum_Ico_succ_top (by omega), show l + 1 - 1 = l from rfl]
    have ih' := ih hpos (by omega)
    have hs := hstep (l - 1) (by omega) (by omega)
    rw [show l - 1 + 1 = l by omega] at hs
    linarith

/-- The sequence of constants `C j` for the bootstrapped site rows. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_Bseq (n : ℕ)
    (ϖ δ0 Vb W a b h α βc M Hc wI : ℝ) (A : ℝ → ℝ)
    (hϖ : 0 < ϖ) (hδ0 : 0 ≤ δ0) (hVb : 0 ≤ Vb) (hW : 0 ≤ W)
    (hα : a ≤ α * ϖ) (hβc : b ≤ βc * ϖ) (hwI : ϖ⁻¹ ≤ wI) (hα0 : 0 ≤ α) (hβc0 : 0 ≤ βc) (hM0 : 0 ≤ M)
    (hHc0 : 0 ≤ Hc)
    (hA : ∀ δ, 0 ≤ δ → A δ ≤ a + b * (1 + 2 * δ * W) ^ n + h * (1 + 2 * δ * W) ^ n * δ)
    (hM : (δ0 + Vb / ϖ) * W ≤ M) (hHc : h * (δ0 + Vb / ϖ) ≤ Hc) :
    ∃ C : ℕ → ℝ, C 0 = 1 ∧
      (∀ j, C (j + 1) = (α + βc * (1 + 2 * C j * M) ^ n +
        wI * Hc * C j * (1 + 2 * C j * M) ^ n) * C j + 1) ∧
      (∀ j, 1 ≤ C j) ∧
      δ0 ≤ C 0 * (δ0 + Vb / ϖ) ∧
      (∀ j, (A (C j * (δ0 + Vb / ϖ)) * (C j * (δ0 + Vb / ϖ)) + Vb) / ϖ ≤ C (j + 1) * (δ0 + Vb / ϖ) ∧
            δ0 ≤ C (j + 1) * (δ0 + Vb / ϖ)) ∧
      (∀ j, A (C j * (δ0 + Vb / ϖ)) * (C j * (δ0 + Vb / ϖ)) + Vb ≤ C (j + 1) * (ϖ * δ0 + Vb)) := by
  set E : ℝ := δ0 + Vb / ϖ with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; positivity
  have hδE : δ0 ≤ E := by rw [hEdef]; linarith [div_nonneg hVb hϖ.le]
  have hwI0 : 0 ≤ wI := le_trans (inv_nonneg.2 hϖ.le) hwI
  let Φ : ℝ → ℝ := fun c ↦ α + βc * (1 + 2 * c * M) ^ n + wI * Hc * c * (1 + 2 * c * M) ^ n
  let C : ℕ → ℝ := fun j ↦ Nat.rec (1 : ℝ) (fun _ c ↦ Φ c * c + 1) j
  have hC0 : C 0 = 1 := rfl
  have hCs : ∀ j, C (j + 1) = Φ (C j) * C j + 1 := fun j ↦ rfl
  have hΦ0 : ∀ c, 0 ≤ c → 0 ≤ Φ c := fun c hc ↦ by positivity
  have hC1 : ∀ j, 1 ≤ C j := by
    intro j; induction j with
    | zero => simp [hC0]
    | succ j ih => rw [hCs]; nlinarith [hΦ0 (C j) (by linarith)]
  have hCpos : ∀ j, 0 ≤ C j := fun j ↦ zero_le_one.trans (hC1 j)
  refine ⟨C, hC0, fun j ↦ hCs j, hC1, by rw [hC0, one_mul]; exact hδE, ?_, ?_⟩
  · intro j
    have hδ : 0 ≤ C j * E := mul_nonneg (hCpos j) hE0
    have hgain : A (C j * E) ≤ ϖ * Φ (C j) := by
      have h1 := hA (C j * E) hδ
      have hEW : (C j * E) * W ≤ C j * M := by
        calc (C j * E) * W = C j * (E * W) := by ring
          _ ≤ C j * M := mul_le_mul_of_nonneg_left hM (hCpos j)
      have hbase : 1 + 2 * (C j * E) * W ≤ 1 + 2 * C j * M := by nlinarith
      have hb0 : 0 ≤ 1 + 2 * (C j * E) * W := by positivity
      have hpow : (1 + 2 * (C j * E) * W) ^ n ≤ (1 + 2 * C j * M) ^ n :=
        pow_le_pow_left₀ hb0 hbase n
      have hϖwI : 1 ≤ ϖ * wI := by
        have := mul_le_mul_of_nonneg_left hwI hϖ.le; rwa [mul_inv_cancel₀ hϖ.ne'] at this
      have hterm3 : h * (1 + 2 * (C j * E) * W) ^ n * (C j * E) ≤
          ϖ * (wI * Hc * C j * (1 + 2 * C j * M) ^ n) := by
        calc h * (1 + 2 * (C j * E) * W) ^ n * (C j * E) =
              (h * E) * C j * (1 + 2 * (C j * E) * W) ^ n := by ring
          _ ≤ Hc * C j * (1 + 2 * C j * M) ^ n := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right hHc (hCpos j)) hpow (pow_nonneg hb0 n)
                  (mul_nonneg hHc0 (hCpos j))
          _ = 1 * (Hc * C j * (1 + 2 * C j * M) ^ n) := (one_mul _).symm
          _ ≤ (ϖ * wI) * (Hc * C j * (1 + 2 * C j * M) ^ n) :=
              mul_le_mul_of_nonneg_right hϖwI
                (mul_nonneg (mul_nonneg hHc0 (hCpos j)) (pow_nonneg (by nlinarith [hCpos j]) n))
          _ = ϖ * (wI * Hc * C j * (1 + 2 * C j * M) ^ n) := by ring
      have hterm2 : b * (1 + 2 * (C j * E) * W) ^ n ≤ ϖ * (βc * (1 + 2 * C j * M) ^ n) := by
        calc b * (1 + 2 * (C j * E) * W) ^ n ≤
              (βc * ϖ) * (1 + 2 * C j * M) ^ n := mul_le_mul hβc hpow (pow_nonneg hb0 n)
              (mul_nonneg hβc0 hϖ.le)
          _ = ϖ * (βc * (1 + 2 * C j * M) ^ n) := by ring
      have hterm1 : a ≤ ϖ * α := by linarith
      calc A (C j * E) ≤ a + b * (1 + 2 * (C j * E) * W) ^ n + h * (1 + 2 * (C j * E) * W) ^ n *
            (C j * E) := h1
        _ ≤ ϖ * α + ϖ * (βc * (1 + 2 * C j * M) ^ n) +
            ϖ * (wI * Hc * C j * (1 + 2 * C j * M) ^ n) :=
            add_le_add (add_le_add hterm1 hterm2) hterm3
        _ = ϖ * Φ (C j) := by ring
    have hstep : A (C j * E) * (C j * E) + Vb ≤ ϖ * (C (j + 1) * E) := by
      rw [hCs]
      calc A (C j * E) * (C j * E) + Vb ≤ (ϖ * Φ (C j)) * (C j * E) + Vb := by nlinarith
        _ = ϖ * (Φ (C j) * C j * E + Vb / ϖ) := by cas
        _ ≤ ϖ * ((Φ (C j) * C j + 1) * E) := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hϖ, mul_comm]; linarith [hstep]
    · calc δ0 ≤ 1 * E := by rw [one_mul]; exact hδE
        _ ≤ C (j + 1) * E := mul_le_mul_of_nonneg_right (hC1 (j + 1)) hE0
  · intro j
    have hδ : 0 ≤ C j * E := mul_nonneg (hCpos j) hE0
    have hgain : A (C j * E) ≤ ϖ * Φ (C j) := by
      have h1 := hA (C j * E) hδ
      have hEW : (C j * E) * W ≤ C j * M := by
        calc (C j * E) * W = C j * (E * W) := by ring
          _ ≤ C j * M := mul_le_mul_of_nonneg_left hM (hCpos j)
      have hbase : 1 + 2 * (C j * E) * W ≤ 1 + 2 * C j * M := by nlinarith
      have hb0 : 0 ≤ 1 + 2 * (C j * E) * W := by positivity
      have hpow : (1 + 2 * (C j * E) * W) ^ n ≤ (1 + 2 * C j * M) ^ n :=
        pow_le_pow_left₀ hb0 hbase n
      have hϖwI : 1 ≤ ϖ * wI := by
        have := mul_le_mul_of_nonneg_left hwI hϖ.le; rwa [mul_inv_cancel₀ hϖ.ne'] at this
      have hterm3 : h * (1 + 2 * (C j * E) * W) ^ n * (C j * E) ≤
          ϖ * (wI * Hc * C j * (1 + 2 * C j * M) ^ n) := by
        calc h * (1 + 2 * (C j * E) * W) ^ n * (C j * E) =
              (h * E) * C j * (1 + 2 * (C j * E) * W) ^ n := by ring
          _ ≤ Hc * C j * (1 + 2 * C j * M) ^ n := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right hHc (hCpos j)) hpow (pow_nonneg hb0 n)
                  (mul_nonneg hHc0 (hCpos j))
          _ = 1 * (Hc * C j * (1 + 2 * C j * M) ^ n) := (one_mul _).symm
          _ ≤ (ϖ * wI) * (Hc * C j * (1 + 2 * C j * M) ^ n) :=
              mul_le_mul_of_nonneg_right hϖwI
                (mul_nonneg (mul_nonneg hHc0 (hCpos j)) (pow_nonneg (by nlinarith [hCpos j]) n))
          _ = ϖ * (wI * Hc * C j * (1 + 2 * C j * M) ^ n) := by ring
      have hterm2 : b * (1 + 2 * (C j * E) * W) ^ n ≤ ϖ * (βc * (1 + 2 * C j * M) ^ n) := by
        calc b * (1 + 2 * (C j * E) * W) ^ n ≤
              (βc * ϖ) * (1 + 2 * C j * M) ^ n := mul_le_mul hβc hpow (pow_nonneg hb0 n)
              (mul_nonneg hβc0 hϖ.le)
          _ = ϖ * (βc * (1 + 2 * C j * M) ^ n) := by ring
      have hterm1 : a ≤ ϖ * α := by linarith
      calc A (C j * E) ≤ a + b * (1 + 2 * (C j * E) * W) ^ n + h * (1 + 2 * (C j * E) * W) ^ n *
            (C j * E) := h1
        _ ≤ ϖ * α + ϖ * (βc * (1 + 2 * C j * M) ^ n) +
            ϖ * (wI * Hc * C j * (1 + 2 * C j * M) ^ n) :=
            add_le_add (add_le_add hterm1 hterm2) hterm3
        _ = ϖ * Φ (C j) := by ring
    rw [hCs]
    have hEϖ : ϖ * E = ϖ * δ0 + Vb := by rw [hEdef]; field_simp
    calc A (C j * E) * (C j * E) + Vb ≤ (ϖ * Φ (C j)) * (C j * E) + Vb := by
          exact add_le_add (mul_le_mul_of_nonneg_right hgain hδ) le_rfl
      _ = Φ (C j) * C j * (ϖ * E) + Vb := by ring
      _ ≤ (Φ (C j) * C j + 1) * (ϖ * E) := by nlinarith
      _ = (Φ (C j) * C j + 1) * (ϖ * δ0 + Vb) := by rw [hEϖ]

/-- `varpiS i ≤ B σ_flat i` and `ψ₀ varpiS i ≤ B σ_flat i`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_varpi_le_sigma (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i, T.pl.varpiS i ≤ B * T.pl.sigmaFlat i ∧ T.pl.psi0 (i + 1) * T.pl.varpiS i ≤
      B * T.pl.sigmaFlat i := by
  have hκ := hT.kpos
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨C₁, hC₁⟩ := hFS.sigma_psi
  refine ⟨max 1 C₁, le_max_left _ _, fun i ↦ ?_⟩
  have hψ : 0 < T.pl.psi0 (i + 1) := (hFS.pos i).1
  have hϖ : 0 < T.pl.varpiS i := (hFS.pos i).2
  have hσ0 : 0 ≤ T.pl.sigmaFlat i := Real.sqrt_nonneg _
  have hψle1 : T.pl.psi0 (i + 1) ≤ 1 := by
    have h := (Tower.schedule_sizes_ring _ T Cg (i + 1) (hT.state (i + 1) (by omega))).1 (i + 1)
        (by omega) le_rfl
    linarith [h.2.1]
  have h1 : T.pl.varpiS i ≤ max 1 C₁ * T.pl.sigmaFlat i := by
    calc T.pl.varpiS i ≤ C₁ * T.pl.sigmaFlat i * T.pl.psi0 (i + 1) := (hC₁ i).2
      _ ≤ max 1 C₁ * T.pl.sigmaFlat i * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hσ0) hψle1 hψ.le (by positivity)
      _ = max 1 C₁ * T.pl.sigmaFlat i := mul_one _
  refine ⟨h1, ?_⟩
  calc T.pl.psi0 (i + 1) * T.pl.varpiS i ≤
        1 * T.pl.varpiS i := mul_le_mul_of_nonneg_right hψle1 hϖ.le
    _ = T.pl.varpiS i := one_mul _
    _ ≤ max 1 C₁ * T.pl.sigmaFlat i := h1

/-- `|Ω₀| ≤ 2.7 σ_flat 1` and `σ_flat 0 ≤ σ_flat 1`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_aux_Om0_le (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) (hk : 1 ≤ k) (u : ℝ) (hu : u ∈ T.pl.I k) :
    |T.pl.Om0 u| ≤ 2.7 * T.pl.sigmaFlat 1 ∧ T.pl.sigmaFlat 0 ≤ T.pl.sigmaFlat 1 := by
  have hκ := hT.kpos
  have hSRk : T.StateRed Cg k := (hT.state k hk).1
  obtain ⟨hWB, hWc, -, -, -⟩ := hT.cond k hk u hu
  have hW : T.pl.WindowsBcore 0 (T.pl.tIn 0) u := by
    rcases Nat.lt_or_ge 1 k with h2 | h2
    · exact (hWB 0 (by omega)).toWindowsBcore
    · exact hWc 0 (by omega)
  have ht1k : T.pl.t 1 ≤ T.pl.t k := hSRk.t_mono.monotoneOn (by simpa using hk) (by simp) hk
  have ht01 : T.pl.t 0 ≤ T.pl.t 1 := hSRk.t_mono.monotoneOn (by simp) (by simpa using hk) (by omega)
  have ht1u : T.pl.t 1 ≤ u := ht1k.trans hu.1
  have htin0 : T.pl.tIn 0 ≤ T.pl.t 1 := by
    change T.pl.t (0 - 1) ≤ T.pl.t 1
    simpa using ht01
  have huI : u ∈ Icc (T.pl.tIn 0) u := ⟨htin0.trans ht1u, le_rfl⟩
  have hclock := hW.clock u huI (by simpa using ht1u)
  have hgrad := (hW.grad (T.pl.t 1) ⟨htin0, ht1u⟩ (by simpa using ht01)).2
  have hA0 : 0 < T.pl.Aflat 0 := hSRk.Aflat_pos 0 (Nat.zero_le _)
  have hA1 : 0 < T.pl.Aflat 1 := hSRk.Aflat_pos 1 hk
  have hρ : (1e10 : ℝ) ≤ T.pl.rho 1 := hSRk.S7_rho 1 le_rfl hk
  have hA01 : T.pl.Aflat 0 ≤ T.pl.Aflat 1 := by
    unfold TowerData.rho at hρ
    rw [show (1 : ℕ) - 1 = 0 from rfl, le_div_iff₀ hA0] at hρ
    nlinarith
  have hσ01 : T.pl.sigmaFlat 0 ≤ T.pl.sigmaFlat 1 := by
    unfold TowerData.sigmaFlat; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hA01 hκ.le)
  have hAg : T.pl.Agrad 0 (T.pl.t 1) ≤ Real.exp 0.123 * T.pl.Aflat 0 := by
    rw [div_le_iff₀ hA0] at hgrad; linarith
  have hS2 : T.pl.sigmaS2 0 ≤ Real.exp 0.0615 * T.pl.sigmaFlat 0 := by
    unfold TowerData.sigmaS2 TowerData.sigmaFlat
    change Real.sqrt (κc * T.pl.Agrad 0 (T.pl.t 1)) ≤
        Real.exp 0.0615 * Real.sqrt (κc * T.pl.Aflat 0)
    have he : Real.exp 0.123 = Real.exp 0.0615 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.sqrt (κc * T.pl.Agrad 0 (T.pl.t 1)) ≤
          Real.sqrt (κc * (Real.exp 0.123 * T.pl.Aflat 0)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hAg hκ.le)
      _ = Real.sqrt (Real.exp 0.0615 ^ 2 * (κc * T.pl.Aflat 0)) := by rw [he]; ring_nf
      _ = Real.exp 0.0615 * Real.sqrt (κc * T.pl.Aflat 0) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
  have hS2pos : 0 < T.pl.sigmaS2 0 := by
    unfold TowerData.sigmaS2
    have hAg0 : 0 < T.pl.Agrad 0 (T.pl.t 1) := by
      have h := (hW.grad (T.pl.t 1) ⟨htin0, ht1u⟩ (by simpa using ht01)).1
      have := lt_of_lt_of_le (Real.exp_pos _) h
      exact (div_pos_iff_of_pos_right hA0).mp this
    exact Real.sqrt_pos.2 (mul_pos hκ hAg0)
  have hOm : T.pl.Om0 u = T.pl.clock 0 u * T.pl.sigmaS2 0 := by
    unfold TowerData.clock TowerData.Omega; rw [ite_eq_left rfl]; field_simp
  have he : Real.exp (0.0615 : ℝ) ≤ 1.064 := by cega
  refine ⟨?_, hσ01⟩
  rw [hOm, abs_mul, abs_of_pos hS2pos]
  have hc : |T.pl.clock 0 u| ≤ 2.467 := by
    rw [abs_le]; constructor <;> linarith [hclock.1, hclock.2]
  have hσ00 : 0 ≤ T.pl.sigmaFlat 0 := Real.sqrt_nonneg _
  calc |T.pl.clock 0 u| * T.pl.sigmaS2 0 ≤ 2.467 * (Real.exp 0.0615 * T.pl.sigmaFlat 0) :=
        mul_le_mul hc hS2 hS2pos.le (by norm_num)
    _ ≤ 2.467 * (1.064 * T.pl.sigmaFlat 1) := by nlinarith
    _ ≤ 2.7 * T.pl.sigmaFlat 1 := by nlinarith [hσ00.trans hσ01]

/-- Conversion of `Ls^i X13` into the target `X32` with explicit constants. -/
private theorem siteRows_of_nodeRows_ring_s_cyl_6_aux_conv' (i n M : ℕ)
    (hi : i ≤ n + 1) (hnM : n ≤ M)
    (Ls K un w B ϖ U c₀ X13 X32 : ℝ) (hLs0 : 0 ≤ Ls) (hK : 1 ≤ K) (hun0 : 0 ≤ un)
    (hw0 : 0 ≤ w) (hB1 : 1 ≤ B)
    (hϖ0 : 0 ≤ ϖ) (hX13 : 0 ≤ X13) (hX32 : X13 ≤ X32)
    (hLs : Ls ≤ K * (un + w)) (hroom : un ^ (M + 1) * X13 ≤ X32) (hw : w ≤ B * ϖ) (hUi : ϖ ^ i ≤ U)
    (hc₀U : 1 ≤ c₀ * U) :
    Ls ^ i * X13 ≤ (2 * K) ^ (n + 1) * (2 * c₀ + B ^ (n + 1)) * U * X32 := by
  have h2K1 : 1 ≤ 2 * K := by linarith
  have h32 : 0 ≤ X32 := hX13.trans hX32
  have hLsi : Ls ^ i ≤ (2 * K) ^ i * (un ^ i + w ^ i) := by
    calc Ls ^ i ≤ (K * (un + w)) ^ i := pow_le_pow_left₀ hLs0 hLs i
      _ = K ^ i * (un + w) ^ i := mul_pow _ _ _
      _ ≤ K ^ i * (2 ^ i * (un ^ i + w ^ i)) :=
          mul_le_mul_of_nonneg_left (fan_err_rows_aux_add_pow un w hun0 hw0 i)
            (pow_nonneg (by linarith) i)
      _ = (2 * K) ^ i * (un ^ i + w ^ i) := by rw [mul_pow]; ring
  have huni : un ^ i * X13 ≤ 2 * X32 := by
    have h := fan_err_rows_aux_pow_le un hun0 i M (by omega)
    calc un ^ i * X13 ≤ (1 + un ^ (M + 1)) * X13 := mul_le_mul_of_nonneg_right h hX13
      _ = X13 + un ^ (M + 1) * X13 := by ring
      _ ≤ X32 + X32 := add_le_add hX32 hroom
      _ = 2 * X32 := by ring
  have hwi : w ^ i ≤ B ^ i * ϖ ^ i := by rw [← mul_pow]; exact pow_le_pow_left₀ hw0 hw i
  have h2Ki : (2 * K) ^ i ≤ (2 * K) ^ (n + 1) := pow_le_pow_right₀ h2K1 hi
  have hBi : B ^ i ≤ B ^ (n + 1) := pow_le_pow_right₀ hB1 hi
  have hA0 : 0 ≤ (2 * K) ^ i := pow_nonneg (by linarith) i
  calc Ls ^ i * X13 ≤ (2 * K) ^ i * (un ^ i + w ^ i) * X13 := mul_le_mul_of_nonneg_right hLsi hX13
    _ = (2 * K) ^ i * (un ^ i * X13 + w ^ i * X13) := by ring
    _ ≤ (2 * K) ^ i * (2 * X32 + (B ^ i * ϖ ^ i) * X32) :=
        mul_le_mul_of_nonneg_left (add_le_add huni (mul_le_mul hwi hX32 hX13 (by positivity))) hA0
    _ = (2 * K) ^ i * (2 * 1 + B ^ i * ϖ ^ i) * X32 := by ring
    _ ≤ (2 * K) ^ (n + 1) * (2 * (c₀ * U) + B ^ (n + 1) * U) * X32 := by
        apply mul_le_mul_of_nonneg_right _ h32
        apply mul_le_mul h2Ki _ (by positivity) (pow_nonneg (by linarith) _)
        have h2 : B ^ i * ϖ ^ i ≤ B ^ (n + 1) * U :=
          mul_le_mul hBi hUi (pow_nonneg hϖ0 i) (pow_nonneg (le_trans zero_le_one hB1) _)
        linarith
    _ = (2 * K) ^ (n + 1) * (2 * c₀ + B ^ (n + 1)) * U * X32 := by ring

/-- `Ls^i N^(-13β/8) ≤ Cconv N^(-3β/2) Ufan` along the tower. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_aux_convT (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (n : ℕ) (Kc : ℝ) (hKc : 1 ≤ Kc) :
    ∃ Cconv : ℝ, 0 ≤ Cconv ∧ ∀ k, 1 ≤ k → ∀ m, 1 ≤ m → m ≤ k →
    n ≤ Tower.m0β (T.pl.P m).β → ∀ i ≤ n + 1,
      ∀ Ls : ℝ, 0 ≤ Ls → Ls ≤ Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) →
        Ls ^ i * T.pl.N m ^ (-(13 / 8 * (T.pl.P m).β)) ≤
          Cconv * T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)) * T.pl.Ufan m k i := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨C₁, hC₁⟩ := hFS.sigma_psi
  obtain ⟨q, hq0, hq1, hlad⟩ := hFS.varpi_ladder
  have hϖ0 : 0 < T.pl.varpiS 0 := (hFS.pos 0).2
  have hϖmono : ∀ m, T.pl.varpiS 0 ≤ T.pl.varpiS m := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have h := hlad m
      nlinarith
  set B : ℝ := max 1 C₁
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBC : C₁ ≤ B := le_max_right _ _
  set c₀ : ℝ := (max 1 (T.pl.varpiS 0)⁻¹) ^ (n + 1) with hc₀def
  refine ⟨(2 * Kc) ^ (n + 1) * (2 * c₀ + B ^ (n + 1)), by positivity, ?_⟩
  intro k _ m hm1 hmk hguard i hi Ls hLs0 hLs
  obtain ⟨-, hNp1, hNpg, -, -, hroom⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm1
  set β : ℝ := (T.pl.P m).β
  set N : ℝ := T.pl.N m with hNdef
  have hNpos : 0 < N := by rw [hNdef]; exact TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl m
  have hN1 : 1 ≤ N := by
    obtain ⟨hNe, -⟩ := Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm1
    exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hX13 : 0 ≤ N ^ (-(13 / 8 * β)) := Real.rpow_nonneg hNpos.le _
  have hX32 : N ^ (-(13 / 8 * β)) ≤ N ^ (-(3 / 2 * β)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith [(T.pl.P m).β_pos])
  have hψpos : 0 < T.pl.psi0 (m + 1) := (hFS.pos m).1
  have hϖpos : 0 < T.pl.varpiS m := (hFS.pos m).2
  have hun0 : 0 ≤ envU Cg T n m := by
    unfold envU
    have hKreg0 : 0 ≤ Layer.Kreg n (T.pl.P m).β := by unfold Layer.Kreg; positivity
    have hlog0 : 0 ≤ Real.log (T.pl.N m) := Real.log_nonneg (by rw [← hNdef]; exact hN1)
    exact mul_nonneg (mul_nonneg hKreg0 (Real.rpow_nonneg hlog0 _)) (pow_nonneg (by linarith) 3)
  have hw0 : 0 ≤ T.pl.psi0 (m + 1) * T.pl.sigmaFlat m := mul_nonneg hψpos.le (Real.sqrt_nonneg _)
  have hw : T.pl.psi0 (m + 1) * T.pl.sigmaFlat m ≤ B * T.pl.varpiS m := by
    have h := (hC₁ m).1
    calc T.pl.psi0 (m + 1) * T.pl.sigmaFlat m = T.pl.sigmaFlat m * T.pl.psi0 (m + 1) := mul_comm _ _
      _ ≤ C₁ * T.pl.varpiS m := h
      _ ≤ B * T.pl.varpiS m := mul_le_mul_of_nonneg_right hBC hϖpos.le
  have hUi : T.pl.varpiS m ^ i ≤ T.pl.Ufan m k i := hFS.U_own m k i hmk
  have hc₀U : 1 ≤ c₀ * T.pl.Ufan m k i :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_c0'' i n hi (T.pl.varpiS 0) (T.pl.varpiS m) _
      hϖ0 (hϖmono m) hUi
  have h := siteRows_of_nodeRows_ring_s_cyl_6_aux_conv' i n (Tower.m0β β) hi hguard Ls Kc
      (envU Cg T n m)
    (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) B (T.pl.varpiS m) (T.pl.Ufan m k i) c₀ _ _ hLs0 hKc hun0
      hw0 hB1 hϖpos.le
    hX13 hX32 hLs (hroom n hguard) hw hUi hc₀U
  rw [hc₀def] at h ⊢
  linarith [h]

/-- The stirrer velocity vanishes at the centre. -/
theorem nodeRelN_deriv_bound_s_cyl_7_aux_vSt0 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hxc : ∀ t ∈ Ico 0 T.pl.Tstar, ‖T.xc t‖ ≤ g.r₀ / 2) :
    ∀ s ∈ Ico 0 T.pl.Tstar, T.vSt s (T.xc s) = 0 := by
  intro s hs
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨n, hnlt⟩ : ∃ n, s < T.pl.t (n + 1) := by
    obtain ⟨j, hj⟩ := (hSF.t_tendsto.eventually (lt_mem_nhds hs.2)).exists
    exact ⟨j, lt_of_lt_of_le hj (hSF.t_strictMono.monotone (Nat.le_succ j))⟩
  obtain ⟨h12, hrun⟩ := hT.run (n + 1) (by omega)
  have hst : T.SteerAlongRun η (T.pl.t (n + 1 + 1)) := hrun.steering
  obtain ⟨hη, hs2⟩ := hst
  have hmono : T.pl.t (n + 1) ≤ T.pl.t (n + 1 + 1) := hSF.t_strictMono.monotone (by omega)
  obtain ⟨hvv, -, -⟩ := hs2 s ⟨hs.1, hnlt.le.trans hmono⟩
  rw [hvv]
  exact (ReducedSystem.vSt_eq_rotation_near_node g η hη T.xc T.pl.ψ s (hxc s hs)).2.1

/-- The slow rates are positive and at least `varpiS 0`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_clockFloor (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    0 < T.pl.varpiS 0 ∧ ∀ l, T.pl.varpiS 0 ≤ T.pl.varpiS l ∧ 0 < T.pl.varpiS l ∧ (T.pl.varpiS l)⁻¹ ≤
      (T.pl.varpiS 0)⁻¹ ∧
      ∀ bc : ℝ, 0 ≤ bc → bc ≤ (bc / T.pl.varpiS 0) * T.pl.varpiS l := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨q, hq0, hq1, hlad⟩ := hFS.varpi_ladder
  have hϖ0 : 0 < T.pl.varpiS 0 := (hFS.pos 0).2
  have hstep : ∀ j, T.pl.varpiS j ≤ T.pl.varpiS (j + 1) :=
    fun j ↦ (hlad j).trans (by nlinarith [(hFS.pos (j + 1)).2])
  have hmono : ∀ j, T.pl.varpiS 0 ≤ T.pl.varpiS j := fun j ↦ by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (hstep j)
  refine ⟨hϖ0, fun l ↦ ⟨hmono l, (hFS.pos l).2, inv_anti₀ hϖ0 (hmono l), fun bc hbc ↦ ?_⟩⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hϖ0]
  exact mul_le_mul_of_nonneg_left (hmono l) hbc

/-- The site gradient sums are at most `α varpiS l`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_alpha (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (n : ℕ) (Kw CG CG0 : ℝ) (hKw : 0 ≤ Kw) (hCG : 0 ≤ CG) (hCG0 : 0 ≤ CG0) :
    ∃ α : ℝ, 0 ≤ α ∧ ∀ k, 1 ≤ k → ∀ l, l ≤ k + 1 → ∀ Gb : ℕ → ℝ,
      (∀ i, 1 ≤ i → i < l → Gb i ≤ CG * T.pl.sigmaFlat i) →
      (1 ≤ l → Gb 0 ≤ CG0 * T.pl.sigmaFlat 1) →
      ∑ i ∈ Finset.range l, 2 * (2 ^ n * Kw * Gb i) ≤ α * T.pl.varpiS l := by
  have hκ := hT.kpos
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨C₁, hC₁⟩ := hFS.sigma_psi
  set B : ℝ := max 1 C₁
  have hB1 : 1 ≤ B := le_max_left _ _
  have hψ2 : 0 < T.pl.psi0 2 := (hFS.pos 1).1
  have hψ3 : 0 < T.pl.psi0 3 := (hFS.pos 2).1
  set R : ℝ := B / T.pl.psi0 2 + B / T.pl.psi0 3 + B / 52.8 with hRdef
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  refine ⟨2 * (2 ^ n * Kw) * (CG0 + 2 * CG) * R, by positivity, ?_⟩
  intro k hk l hlk Gb hGb hGb0
  have hSRk : T.StateRed Cg k := (hT.state k hk).1
  have hσ0 : ∀ i, 0 ≤ T.pl.sigmaFlat i := fun i ↦ Real.sqrt_nonneg _
  have hϖpos : ∀ i, 0 < T.pl.varpiS i := fun i ↦ (hFS.pos i).2
  have hϖlo : ∀ i, T.pl.sigmaFlat i * T.pl.psi0 (i + 1) ≤ B * T.pl.varpiS i := fun i ↦
    (hC₁ i).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hϖpos i).le)
  have hstep : ∀ i, i + 1 ≤ k → T.pl.sigmaFlat i ≤ T.pl.sigmaFlat (i + 1) := by
    intro i hik
    have hA0 : 0 < T.pl.Aflat i := hSRk.Aflat_pos i (by omega)
    have hρ : (1e10 : ℝ) ≤ T.pl.rho (i + 1) := hSRk.S7_rho (i + 1) (by omega) hik
    unfold TowerData.rho at hρ
    rw [show i + 1 - 1 = i from rfl, le_div_iff₀ hA0] at hρ
    unfold TowerData.sigmaFlat
    exact Real.sqrt_le_sqrt (by nlinarith [hκ.le])
  have hmono : ∀ i j, i ≤ j → j ≤ k → T.pl.sigmaFlat i ≤ T.pl.sigmaFlat j := by
    intro i j hij hjk
    induction j with
    | zero => simp only [nonpos_iff_eq_zero] at hij; subst hij; exact le_rfl
    | succ j ih =>
      rcases Nat.lt_or_ge i (j + 1) with h | h
      · exact (ih (by omega) (by omega)).trans (hstep j hjk)
      · have : i = j + 1 := by omega
        subst this; exact le_rfl
  rcases Nat.lt_or_ge l 1 with hl0 | hl1
  · have : l = 0 := by omega
    subst this; simp only [Finset.range_zero, Finset.sum_empty, ge_iff_le]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hR0) (hϖpos 0).le
  have hratio1 : T.pl.sigmaFlat 1 ≤ R * T.pl.varpiS l ∧ T.pl.sigmaFlat (l - 1) ≤
      R * T.pl.varpiS l := by
    have hRB2 : B / T.pl.psi0 2 ≤ R := by
      rw [hRdef]; have := div_nonneg (zero_le_one.trans hB1) hψ3.le;
          nlinarith [div_nonneg (zero_le_one.trans hB1) (show (0 : ℝ) ≤ 52.8 by norm_num)]
    have hRB3 : B / T.pl.psi0 3 ≤ R := by
      rw [hRdef]; have := div_nonneg (zero_le_one.trans hB1) hψ2.le;
          nlinarith [div_nonneg (zero_le_one.trans hB1) (show (0 : ℝ) ≤ 52.8 by norm_num)]
    have hRB5 : B / 52.8 ≤ R := by
      rw [hRdef]; have := div_nonneg (zero_le_one.trans hB1) hψ2.le; have := div_nonneg
          (zero_le_one.trans hB1) hψ3.le; linarith
    rcases Nat.lt_or_ge l 3 with hl3 | hl3
    · interval_cases l
      · have h01 : T.pl.sigmaFlat 0 ≤ T.pl.sigmaFlat 1 := hstep 0 hk
        have h1 : T.pl.sigmaFlat 1 ≤ B / T.pl.psi0 2 * T.pl.varpiS 1 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hψ2]; exact hϖlo 1
        have h1' := h1.trans (mul_le_mul_of_nonneg_right hRB2 (hϖpos 1).le)
        exact ⟨h1', by simpa using h01.trans h1'⟩
      · have hSR2 : T.StateRed Cg 2 := (hT.state 2 (by omega)).1
        have h12 : T.pl.sigmaFlat 1 ≤ T.pl.sigmaFlat 2 := by
          have hA0 : 0 < T.pl.Aflat 1 := hSR2.Aflat_pos 1 (by omega)
          have hρ : (1e10 : ℝ) ≤ T.pl.rho 2 := hSR2.S7_rho 2 (by omega) le_rfl
          unfold TowerData.rho at hρ
          rw [show (2 : ℕ) - 1 = 1 from rfl, le_div_iff₀ hA0] at hρ
          unfold TowerData.sigmaFlat
          exact Real.sqrt_le_sqrt (by nlinarith [hκ.le])
        have h2 : T.pl.sigmaFlat 2 ≤ B / T.pl.psi0 3 * T.pl.varpiS 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hψ3]; exact hϖlo 2
        have h1' := (h12.trans h2).trans (mul_le_mul_of_nonneg_right hRB3 (hϖpos 2).le)
        exact ⟨h1', by simpa using h1'⟩
    · have hSRl : T.StateRed Cg l := (hT.state l (by omega)).1
      have hAl : 0 < T.pl.Aflat l := hSRl.Aflat_pos l le_rfl
      have hAl1 : 0 < T.pl.Aflat (l - 1) := hSRl.Aflat_pos (l - 1) (by omega)
      obtain ⟨-, h528, -⟩ := Snd_scale4_ring_aux_size3b NStar Cr Cg K hK χ₀ hχ η T hT
          (l - 1) (by omega)
      rw [show l - 1 + 1 = l by omega, show l - 1 + 2 = l + 1 by omega] at h528
      have hσeq : T.pl.sigmaFlat (l - 1) = T.pl.sigmaFlat l * T.pl.rho l ^ (-(1 / 2 : ℝ)) := by
        unfold TowerData.sigmaFlat TowerData.rho
        rw [Real.rpow_neg (div_pos hAl hAl1).le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv,
            ← Real.sqrt_mul (by positivity)]
        congr 1; field_simp
      have hρhalf : T.pl.rho l ^ (-(1 / 2 : ℝ)) ≤ T.pl.psi0 (l + 1) / 52.8 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 52.8), mul_comm]
        exact h528
      have hmain : T.pl.sigmaFlat (l - 1) ≤ B / 52.8 * T.pl.varpiS l := by
        rw [hσeq]
        calc T.pl.sigmaFlat l * T.pl.rho l ^ (-(1 / 2 : ℝ)) ≤
              T.pl.sigmaFlat l * (T.pl.psi0 (l + 1) / 52.8) :=
              mul_le_mul_of_nonneg_left hρhalf (hσ0 l)
          _ = (T.pl.sigmaFlat l * T.pl.psi0 (l + 1)) / 52.8 := by ring
          _ ≤ (B * T.pl.varpiS l) / 52.8 := div_le_div_of_nonneg_right (hϖlo l) (by norm_num)
          _ = B / 52.8 * T.pl.varpiS l := by ring
      have hmain' := hmain.trans (mul_le_mul_of_nonneg_right hRB5 (hϖpos l).le)
      have h1l : T.pl.sigmaFlat 1 ≤ T.pl.sigmaFlat (l - 1) := hmono 1 (l - 1) (by omega) (by omega)
      exact ⟨h1l.trans hmain', hmain'⟩
  obtain ⟨hσ1R, hσlR⟩ := hratio1
  have hsplit : ∑ i ∈ Finset.range l, 2 * (2 ^ n * Kw * Gb i) = 2 * (2 ^ n * Kw * Gb 0) +
      ∑ i ∈ Finset.Ico 1 l, 2 * (2 ^ n * Kw * Gb i) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < l by omega)]
  have hsum1 : ∑ i ∈ Finset.Ico 1 l, 2 * (2 ^ n * Kw * Gb i) ≤
      2 * (2 ^ n * Kw) * CG * (2 * T.pl.sigmaFlat (l - 1)) := by
    have hS := siteRows_of_nodeRows_ring_s_cyl_6_auxv_sigmaSum NStar Cr Cg K hK χ₀ hχ η T
        hT k hk l hl1 hlk
    calc ∑ i ∈ Finset.Ico 1 l, 2 * (2 ^ n * Kw * Gb i) ≤ ∑ i ∈ Finset.Ico 1 l,
          2 * (2 ^ n * Kw) * CG * T.pl.sigmaFlat i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          obtain ⟨hi1, hil⟩ := Finset.mem_Ico.mp hi
          have := hGb i hi1 hil
          calc 2 * (2 ^ n * Kw * Gb i) = 2 * (2 ^ n * Kw) * Gb i := by ring
            _ ≤ 2 * (2 ^ n * Kw) * (CG * T.pl.sigmaFlat i) :=
              mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by ring
      _ = 2 * (2 ^ n * Kw) * CG * ∑ i ∈ Finset.Ico 1 l, T.pl.sigmaFlat i := by rw [Finset.mul_sum]
      _ ≤ 2 * (2 ^ n * Kw) * CG * (2 * T.pl.sigmaFlat (l - 1)) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
  have h0 : 2 * (2 ^ n * Kw * Gb 0) ≤ 2 * (2 ^ n * Kw) * CG0 * T.pl.sigmaFlat 1 := by
    have := hGb0 hl1
    calc 2 * (2 ^ n * Kw * Gb 0) = 2 * (2 ^ n * Kw) * Gb 0 := by ring
      _ ≤ 2 * (2 ^ n * Kw) * (CG0 * T.pl.sigmaFlat 1) :=
        mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  rw [hsplit]
  calc 2 * (2 ^ n * Kw * Gb 0) + ∑ i ∈ Finset.Ico 1 l, 2 * (2 ^ n * Kw * Gb i)
      ≤ 2 * (2 ^ n * Kw) * CG0 * T.pl.sigmaFlat 1 + 2 * (2 ^ n * Kw) * CG *
        (2 * T.pl.sigmaFlat (l - 1)) := add_le_add h0 hsum1
    _ ≤ 2 * (2 ^ n * Kw) * CG0 * (R * T.pl.varpiS l) + 2 * (2 ^ n * Kw) * CG *
        (2 * (R * T.pl.varpiS l)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hσ1R (by positivity)
        · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * (2 ^ n * Kw) * (CG0 + 2 * CG) * R * T.pl.varpiS l := by ring

/-- At a positive site, `σ N ^ (-2 + 17 / 8 β) P` is at most `σ N ^ (-7 / 4) P`. -/
theorem sigmaFlat_mul_rpow_mul_gauge_le_seven_fourths (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (l : ℕ) (hl : 1 ≤ l) :
    T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * (T.pl.P l).β) *
      (T.pl.P l).gauge (Cg (T.pl.P l).β) ≤
      T.pl.sigmaFlat l * T.pl.N l ^ (-(7 / 4 : ℝ)) * (T.pl.P l).gauge (Cg (T.pl.P l).β) := by
  obtain ⟨hNe, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle l hl
  have hN1 : 1 ≤ T.pl.N l := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNleq : T.pl.N l = (T.pl.P l).N := by simp [TowerData.N, show l ≠ 0 by omega]
  have hP0 : 0 ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β) := by
    unfold LayerParams.gauge; rw [← hNleq]; exact Real.rpow_nonneg (Real.log_nonneg hN1) _
  have hβle : (T.pl.P l).β ≤ 1 / 80 := (T.pl.P l).β_le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (Real.sqrt_nonneg _)) hP0

end SolutionConstruction
end Ring
end EulerBlowup
