/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit
import EulerBlowup.Layer.Recipe.RowsO3O11.Advection
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness
import EulerBlowup.SolutionConstruction.FanRing.ErrVBase.ConjFactor
import EulerBlowup.SolutionConstruction.FanRing.Exceptional.FanKit
import EulerBlowup.StageStep.NextStage.StateNext.Child

public import EulerBlowup.SolutionConstruction.TimeRegularity.SteerRows.SteerField
public import EulerBlowup.SolutionConstruction.FanRing.LogA.Riccati

/-!
# Rows of `sk`

The function `sk` is at most `1/2` on each stage and has weighted bound `CS ψ₀ varpiS`
(`sk_rows_ring`). The proof bounds its entry `-Jc n₁/(ρ + n₁) - ec ρ p/(ρ + n₁)²` by `3δ` and
takes the weighted bounds of the entry from those of its factors. The power bounds and the rows of
the steering field `steerG` are in
`EulerBlowup.SolutionConstruction.TimeRegularity.SteerRows.SteerField`.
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

/-- Finitely many constants are at most `F w^i` for all `w ≥ w₀`. -/
private theorem sk_rows_ring_aux_constW (B : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i) (w₀ : ℝ)
    (hw₀ : 0 < w₀) (n : ℕ) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ w : ℝ, w₀ ≤ w → ∀ i ≤ n, B i ≤ F * w ^ i := by
  refine ⟨∑ i ∈ Finset.range (n + 1), B i / w₀ ^ i,
    Finset.sum_nonneg fun i _ ↦ div_nonneg (hB i) (pow_nonneg hw₀.le i), fun w hw i hi ↦ ?_⟩
  have hw0 : 0 ≤ w := hw₀.le.trans hw
  have hBi := hB i
  have h1 : B i = B i / w₀ ^ i * w₀ ^ i := by field_simp
  have h2 : B i / w₀ ^ i * w₀ ^ i ≤ B i / w₀ ^ i * w ^ i :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw₀.le hw i) (by positivity)
  have h3 : B i / w₀ ^ i ≤ ∑ i' ∈ Finset.range (n + 1), B i' / w₀ ^ i' :=
    Finset.single_le_sum (f := fun i' ↦ B i' / w₀ ^ i') (fun i' _ ↦
      div_nonneg (hB i') (pow_nonneg hw₀.le i'))
      (Finset.mem_range.2 (by omega))
  calc B i = B i / w₀ ^ i * w₀ ^ i := h1
    _ ≤ B i / w₀ ^ i * w ^ i := h2
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (pow_nonneg hw0 i)

/-- Rows `B i ≤ F W i` give the weighted bound `F`. -/
private theorem sk_rows_ring_aux_bddOf {f : ℝ → ℝ} {s : Set ℝ} {n : ℕ} (B W : ℕ → ℝ) (F : ℝ)
    (hrow : ∀ i ≤ n, ∀ x ∈ s, |iteratedDerivWithin i f s x| ≤ B i) (hBW : ∀ i ≤ n, B i ≤ F * W i) :
    Kit.Weight.Bdd F W n f s := fun i hi x hx ↦ (hrow i hi x hx).trans (hBW i hi)

/-- A constant `c` has weighted bound `|c|` when `W 0 ≥ 1`. -/
private theorem sk_rows_ring_aux_bddConst {W : ℕ → ℝ} (hW0 : 1 ≤ W 0) (hWpos : ∀ i, 0 ≤ W i)
    (n : ℕ) (c a b : ℝ) :
    Kit.Weight.Bdd |c| W n (fun _ ↦ c) (Icc a b) := by
  intro i hi x _
  rcases Nat.eq_zero_or_pos i with hi0 | hip
  · subst hi0
    rw [iteratedDerivWithin_zero]
    exact le_mul_of_one_le_right (abs_nonneg c) hW0
  · rw [iteratedDerivWithin_const, ite_eq_right (by omega), abs_zero]
    exact mul_nonneg (abs_nonneg c) (hWpos i)

/-- Weighted bound of the entry `α n₁ q + β ρ q² p` from the bounds of its factors. -/
private theorem sk_rows_ring_aux_entryBdd {K S Cρ R : ℝ} {W : ℕ → ℝ} {n : ℕ} {a b : ℝ} (hab : a < b)
    (hW : Kit.Weight.SubMult K W)
    {n₁ p ρ q : ℝ → ℝ} (hn₁C : ContDiffOn ℝ ∞ n₁ (Icc a b)) (hpC : ContDiffOn ℝ ∞ p (Icc a b))
    (hρC : ContDiffOn ℝ ∞ ρ (Icc a b)) (hqC : ContDiffOn ℝ ∞ q (Icc a b))
    (hn₁ : Kit.Weight.Bdd S W n n₁ (Icc a b)) (hp : Kit.Weight.Bdd S W n p (Icc a b))
    (hρ : Kit.Weight.Bdd Cρ W n ρ (Icc a b)) (hq : Kit.Weight.Bdd R W n q (Icc a b))
    (α β : ℝ) (hα : |α| ≤ 1) (hβ : |β| ≤ 1) :
    ContDiffOn ℝ ∞ (fun s ↦ α * (n₁ s * q s) + β * (ρ s * q s * q s * p s)) (Icc a b) ∧
    Kit.Weight.Bdd ((2 ^ n * K * R + 2 ^ n * K * (2 ^ n * K * (2 ^ n * K * Cρ * R) * R)) * S) W n
      (fun s ↦ α * (n₁ s * q s) + β * (ρ s * q s * q s * p s)) (Icc a b) := by
  have hKpos := hW.K_pos
  have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab.le⟩
  have hS0 : 0 ≤ S := hn₁.nonneg hW hne
  have hR0 : 0 ≤ R := hq.nonneg hW hne
  have hCρ0 : 0 ≤ Cρ := hρ.nonneg hW hne
  have e1 : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc a b) → ContDiffOn ℝ n f (Icc a b) :=
    fun h ↦ h.of_le (by exact_mod_cast le_top)
  have h1 := Kit.Weight.Bdd.mul hab hW (e1 hn₁C) (e1 hqC) hn₁ hq
  have h2 := Kit.Weight.Bdd.mul hab hW (e1 hρC) (e1 hqC) hρ hq
  have h3 := Kit.Weight.Bdd.mul hab hW (e1 (hρC.mul hqC)) (e1 hqC) h2 hq
  have h4 := Kit.Weight.Bdd.mul hab hW (e1 ((hρC.mul hqC).mul hqC)) (e1 hpC) h3 hp
  have h1' := Kit.Weight.Bdd.const_mul hab α (e1 (hn₁C.mul hqC)) h1
  have h4' := Kit.Weight.Bdd.const_mul hab β (e1 (((hρC.mul hqC).mul hqC).mul hpC)) h4
  have hsum := Kit.Weight.Bdd.add hab (e1 ((hn₁C.mul hqC).const_smul α))
      (e1 ((((hρC.mul hqC).mul hqC).mul hpC).const_smul β)) h1' h4'
  refine ⟨(((hn₁C.mul hqC).const_smul α).add ((((hρC.mul hqC).mul hqC).mul hpC).const_smul β)).congr
      fun s _ ↦ by
      rfl, ?_⟩
  have hsum' : Kit.Weight.Bdd (|α| * (2 ^ n * K * S * R) +
      |β| * (2 ^ n * K * (2 ^ n * K * (2 ^ n * K * Cρ * R) * R) * S)) W n
      (fun s ↦ α * (n₁ s * q s) + β * (ρ s * q s * q s * p s)) (Icc a b) := by omega
  refine hsum'.mono le_rfl ?_ hW
  have hA : 0 ≤ 2 ^ n * K * S * R := by positivity
  have hB : 0 ≤ 2 ^ n * K * (2 ^ n * K * (2 ^ n * K * Cρ * R) * R) * S := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hα hA, mul_le_mul_of_nonneg_right hβ hB]

/-- The node scales of layer `k` are at most `c ψ₀ varpiS` and `c ψ₀ varpiS²`. -/
private theorem sk_rows_ring_aux_currency (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ k, 1 ≤ k →
      T.pl.N k ^ (-2 + 2 * (T.pl.P k).β) * T.gaugeL Cg k ≤ c * (T.pl.psi0 (k + 1) * T.pl.varpiS k) ∧
      T.pl.sigmaFlat k * T.pl.N k ^ (-2 + 17 / 8 * (T.pl.P k).β) * T.gaugeL Cg k ≤
        c * (T.pl.psi0 (k + 1) * T.pl.varpiS k) * T.pl.varpiS k := by
  obtain ⟨A, hA0, hA⟩ := fanBridge_conjFactor_rows_s_tr_4_aux_absorbShift NStar Cr Cg K hK χ₀ hχ η T
      hT hΘ.nreg hΘ.crle
  obtain ⟨-, hϖmono, hpos, -, -, -, -, -, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hκ := hT.kpos
  have hs₀ : 0 < T.pl.sigmaFlat 0 := (hpos 0).2.2
  have hw₀ : 0 < T.pl.varpiS 0 := (hpos 0).2.1
  refine ⟨A / (T.pl.sigmaFlat 0 * T.pl.varpiS 0) + A / T.pl.varpiS 0 ^ 2,
      by positivity, fun k hk ↦ ?_⟩
  obtain ⟨hNe, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle k hk
  have hβ : 0 < (T.pl.P k).β := (T.pl.P k).β_pos
  have hN1 : 1 ≤ T.pl.N k := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNpos : 0 < T.pl.N k := by linarith
  have hP0 : 0 ≤ T.gaugeL Cg k := by
    change 0 ≤ (T.pl.P k).gauge (Cg (T.pl.P k).β)
    unfold LayerParams.gauge
    exact Real.rpow_nonneg (Real.log_nonneg (by
      have hNm : T.pl.N k = (T.pl.P k).N := by simp [TowerData.N, show k ≠ 0 by omega]
      rw [← hNm]; exact hN1)) _
  have hψpos : 0 < T.pl.psi0 (k + 1) := (hpos k).1
  have hψ1 : T.pl.psi0 (k + 1) ≤ 1 :=
    (fanBridge_psi0_le_one NStar Cr Cg K hK χ₀ hχ η T hT k).trans (by norm_num)
  have hϖw : T.pl.varpiS 0 ≤ T.pl.varpiS k := hϖmono 0 k (Nat.zero_le _)
  have hϖpos : 0 < T.pl.varpiS k := (hpos k).2.1
  have hσs : T.pl.sigmaFlat 0 ≤ T.pl.sigmaFlat k := by
    have hAk := staircase_facts_ring_geom_aux NStar Cr Cg T hT k
    have hA0pos := (staircase_facts_ring NStar Cr Cg T hT).A_pos 0
    have h1 : T.pl.Aflat 0 ≤ T.pl.Aflat k :=
      le_trans (le_mul_of_one_le_left hA0pos.le (one_le_pow₀ (by norm_num))) hAk
    unfold TowerData.sigmaFlat
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1 hκ.le)
  have hσpos : 0 < T.pl.sigmaFlat k := (hpos k).2.2
  have hE1 := hA k hk
  have hψ2 : T.pl.psi0 (k + 1) ^ 2 ≤ T.pl.psi0 (k + 1) := by nlinarith
  have hE1' : T.pl.sigmaFlat k * T.pl.N k ^ (-2 + 17 / 8 * (T.pl.P k).β) * T.gaugeL Cg k ≤
      A * T.pl.psi0 (k + 1) :=
    hE1.trans (mul_le_mul_of_nonneg_left hψ2 hA0)
  have hc2 : A / T.pl.varpiS 0 ^ 2 ≤ A / (T.pl.sigmaFlat 0 * T.pl.varpiS 0) +
      A / T.pl.varpiS 0 ^ 2 :=
    le_add_of_nonneg_left (by positivity)
  have hc1 : A / (T.pl.sigmaFlat 0 * T.pl.varpiS 0) ≤ A / (T.pl.sigmaFlat 0 * T.pl.varpiS 0) +
      A / T.pl.varpiS 0 ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  constructor
  · have hexp : T.pl.N k ^ (-2 + 2 * (T.pl.P k).β) ≤ T.pl.N k ^ (-2 + 17 / 8 * (T.pl.P k).β) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h2 : T.pl.sigmaFlat 0 * (T.pl.N k ^ (-2 + 2 * (T.pl.P k).β) * T.gaugeL Cg k) ≤
        A * T.pl.psi0 (k + 1) := by
      calc T.pl.sigmaFlat 0 * (T.pl.N k ^ (-2 + 2 * (T.pl.P k).β) * T.gaugeL Cg k)
          ≤ T.pl.sigmaFlat k * (T.pl.N k ^ (-2 + 17 / 8 * (T.pl.P k).β) * T.gaugeL Cg k) :=
            mul_le_mul hσs (mul_le_mul_of_nonneg_right hexp hP0)
              (mul_nonneg (Real.rpow_nonneg hNpos.le _) hP0) hσpos.le
        _ = T.pl.sigmaFlat k * T.pl.N k ^ (-2 + 17 / 8 * (T.pl.P k).β) * T.gaugeL Cg k := by ring
        _ ≤ A * T.pl.psi0 (k + 1) := hE1'
    have h3 : T.pl.N k ^ (-2 + 2 * (T.pl.P k).β) * T.gaugeL Cg k ≤
        A / (T.pl.sigmaFlat 0 * T.pl.varpiS 0) * (T.pl.psi0 (k + 1) * T.pl.varpiS 0) := by
      rw [show A / (T.pl.sigmaFlat 0 * T.pl.varpiS 0) * (T.pl.psi0 (k + 1) * T.pl.varpiS 0) =
        A * T.pl.psi0 (k + 1) / T.pl.sigmaFlat 0 by field_simp]
      rw [le_div_iff₀ hs₀]
      linarith
    calc T.pl.N k ^ (-2 + 2 * (T.pl.P k).β) * T.gaugeL Cg k
        ≤ A / (T.pl.sigmaFlat 0 * T.pl.varpiS 0) * (T.pl.psi0 (k + 1) * T.pl.varpiS 0) := h3
      _ ≤ A / (T.pl.sigmaFlat 0 * T.pl.varpiS 0) * (T.pl.psi0 (k + 1) * T.pl.varpiS k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hϖw hψpos.le) (by positivity)
      _ ≤ (A / (T.pl.sigmaFlat 0 * T.pl.varpiS 0) + A / T.pl.varpiS 0 ^ 2) *
          (T.pl.psi0 (k + 1) * T.pl.varpiS k) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
  · have h2 : A * T.pl.psi0 (k + 1) = A / T.pl.varpiS 0 ^ 2 * T.pl.psi0 (k + 1) *
        T.pl.varpiS 0 ^ 2 := by
      cas
    have h3 : A / T.pl.varpiS 0 ^ 2 * T.pl.psi0 (k + 1) * T.pl.varpiS 0 ^ 2 ≤
        A / T.pl.varpiS 0 ^ 2 * T.pl.psi0 (k + 1) * T.pl.varpiS k ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw₀.le hϖw 2) (by positivity)
    have h4 : 0 ≤ T.pl.psi0 (k + 1) * T.pl.varpiS k ^ 2 := by positivity
    calc T.pl.sigmaFlat k * T.pl.N k ^ (-2 + 17 / 8 * (T.pl.P k).β) * T.gaugeL Cg k ≤
          A * T.pl.psi0 (k + 1) := hE1'
      _ = _ := h2
      _ ≤ _ := h3
      _ = A / T.pl.varpiS 0 ^ 2 * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ 2) := by ring
      _ ≤ (A / (T.pl.sigmaFlat 0 * T.pl.varpiS 0) + A / T.pl.varpiS 0 ^ 2) *
          (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ 2) :=
          mul_le_mul_of_nonneg_right hc2 h4
      _ = (A / (T.pl.sigmaFlat 0 * T.pl.varpiS 0) + A / T.pl.varpiS 0 ^ 2) *
          (T.pl.psi0 (k + 1) * T.pl.varpiS k) *
            T.pl.varpiS k := by ring

/-- The tilt time, the centre and the relative node position are smooth on stage `k`. -/
private theorem sk_rows_ring_aux_stage (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) {n : ℕ} (hfan : FanBoundsR T n)
    (k : ℕ) (hk : 1 ≤ k) :
    T.pl.t (k + 1) < T.pl.Tstar ∧ 0 < T.pl.t k ∧ T.pl.tIn k < T.pl.t k ∧ 0 ≤ T.pl.tIn k ∧
    (∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), ‖T.xc u‖ ≤ g.r₀ / 2) ∧
    (∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), ‖T.nodeRel k u‖ ≤
      T.pl.N k ^ (-2 + 2 * (T.pl.P k).β) * T.gaugeL Cg k) ∧
    T.pl.N k ^ (-2 + 2 * (T.pl.P k).β) * T.gaugeL Cg k ≤ 1e-6 ∧
    (∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), T.pl.xiN k u ≠ 0) ∧
    ContDiffOn ℝ ∞ (T.pl.tauTilt k) (Icc (T.pl.t k) (T.pl.t (k + 1))) ∧
    ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))) ∧
    ContDiffOn ℝ ∞ (T.nodeRel k) (Icc (T.pl.tIn k) (T.pl.t (k + 1))) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have htlt : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  have htk0 : 0 < T.pl.t k := by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  have htIn : T.pl.tIn k < T.pl.t k := by
    change T.pl.t (k - 1) < T.pl.t k; exact hSF.t_strictMono (by omega)
  have htIn0 : 0 ≤ T.pl.tIn k := by
    change 0 ≤ T.pl.t (k - 1); rw [← hSF.t_zero]; exact hSF.t_strictMono.monotone (by omega)
  have hxcC : ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))) :=
    hΘ.xc.mono fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 htlt⟩
  have hsite : ∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), ‖T.xc u‖ ≤ g.r₀ / 2 := by
    intro u hu
    have hu0 : 0 ≤ u := htk0.le.trans hu.1
    have huT : u < T.pl.Tstar := lt_of_le_of_lt hu.2 htlt
    have hsm : ContDiffOn ℝ 1 T.xc (Icc 0 u) :=
      (hΘ.xc.mono (fun s hs ↦ ⟨And.left hs, lt_of_le_of_lt (And.right hs) huT⟩)).of_le (by norm_num)
    have h1 := (Tower.site_within_dTot T u hu0 hT.base.xc_zero hsm).1
    have h2 := hT.dtot k u hu
    have h3 := hΘ.core0
    have h4 := b.ell0_le; have h5 := g.R₀_le; have h6 := g.r₀_pos
    linarith
  have hIk1 : T.pl.t (k + 1) ∈ T.pl.I (k + 1) :=
    ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  obtain ⟨hIL, -, -, -, -⟩ := hT.older (k + 1) (by omega) (T.pl.t (k + 1)) hIk1 k hk (by omega)
  have hdist : ∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), ‖T.nodeRel k u‖ ≤
      T.pl.N k ^ (-2 + 2 * (T.pl.P k).β) * T.gaugeL Cg k :=
    fun u hu ↦ hIL.Lnode.dist u ⟨htIn.le.trans hu.1, hu.2⟩
  have hβ : 0 < (T.pl.P k).β := (T.pl.P k).β_pos
  have hβle : (T.pl.P k).β ≤ 1 / 80 := (T.pl.P k).β_le
  obtain ⟨thr4, Kc, _, hNring⟩ := hΘ.nring
  have hNR := (hNring _ hβ hβle).trans (hT.thresholds k hk)
  obtain ⟨-, hAbs⟩ := Tower.nstarRing_spec thr4 Cg Kc (T.pl.P k).β (T.pl.N k) hβ hβle
      (hΘ.cg _ hβ) hNR
  have hNk : T.pl.N k = (T.pl.P k).N := by simp [TowerData.N, show k ≠ 0 by omega]
  have hP : T.gaugeL Cg k = Tower.gaugeP (Cg (T.pl.P k).β) (T.pl.N k) := by
    simp [Tower.TowerData.gaugeL, Layer.LayerParams.gauge, Tower.gaugeP, hNk]
  obtain ⟨hNe, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle k hk
  have hN1 : 1 ≤ T.pl.N k := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hP0 : 0 ≤ T.gaugeL Cg k := by
    change 0 ≤ (T.pl.P k).gauge (Cg (T.pl.P k).β)
    unfold LayerParams.gauge
    exact Real.rpow_nonneg (Real.log_nonneg (by rw [← hNk]; exact hN1)) _
  have hsmall : T.pl.N k ^ (-2 + 2 * (T.pl.P k).β) * T.gaugeL Cg k ≤ 1e-6 := by
    have h := hAbs.abs5R_drift.2.2.2
    rw [← hP] at h
    have hexp : T.pl.N k ^ (-2 + 2 * (T.pl.P k).β) ≤ T.pl.N k ^ (-(T.pl.P k).β) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    exact (mul_le_mul_of_nonneg_right hexp hP0).trans h
  have hne : ∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), T.pl.xiN k u ≠ 0 := fun u hu ↦
    fan_read1_ring_s_for_2_aux_xi_ne NStar Cr Cg K hK χ₀ hχ η T hT k k hk (by omega) u
      ⟨htIn.le.trans hu.1, hu.2⟩
  obtain ⟨a₀, ha₀, hsm, -⟩ := hfan.smooth k hk
  have hτC : ContDiffOn ℝ ∞ (T.pl.tauTilt k) (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
    (hsm k le_rfl).1.mono (Icc_subset_Icc ha₀.le le_rfl)
  have hnodeC : ContDiffOn ℝ ∞ (T.node k) (Icc (T.pl.tIn k) (T.pl.t (k + 1))) :=
    (hΘ.node k).mono fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 htlt⟩
  have hrelC : ContDiffOn ℝ ∞ (T.nodeRel k) (Icc (T.pl.tIn k) (T.pl.t (k + 1))) := by
    change ContDiffOn ℝ ∞ (fun t ↦ T.node k t - T.xc t) _
    exact hnodeC.sub (hxcC.mono (Icc_subset_Icc_left htIn0))
  exact ⟨htlt, htk0, htIn, htIn0, hsite, hdist, hsmall, hne, hτC, hxcC, hrelC⟩

/-- `(perp v) 0 = -v 1`. -/
private theorem sk_rows_ring_aux_perp0 (v : R2) : (perp v) 0 = -(v 1) := by
  simp [perp, e]

/-- The entries of `perp` and the coordinates of the basis vectors are at most `1`. -/
private theorem sk_rows_ring_aux_Jbound (i j : Fin 2) : |inner ℝ (e i) (perp (e j))| ≤ 1 ∧
    |(e j : R2) 1| ≤ 1 := by
  have hpi : inner ℝ (e i) (perp (e j)) = (perp (e j)) i := by
    simp [e, EuclideanSpace.inner_single_left]
  rw [hpi]
  fin_cases i <;> fin_cases j <;> simp [perp, e]

/-- The entry `-Jc n₁/(ρ + n₁) - ec ρ p/(ρ + n₁)²` is at most `3δ`. -/
private theorem sk_rows_ring_aux_entrySmall (ρ n₁ p Jc ec δ : ℝ) (hf : 1 ≤ ρ + n₁) (hρ : 0 ≤ ρ)
    (hn : |n₁| ≤ δ) (hp : |p| ≤ δ)
    (hJ : |Jc| ≤ 1) (he : |ec| ≤ 1) (hδ1 : δ ≤ 1) :
    |(-Jc) * (n₁ * (ρ + n₁)⁻¹) + (-ec) * (ρ * (ρ + n₁)⁻¹ * (ρ + n₁)⁻¹ * p)| ≤ 3 * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hn
  have hfpos : 0 < ρ + n₁ := by linarith
  have hq0 : 0 ≤ (ρ + n₁)⁻¹ := inv_nonneg.2 hfpos.le
  have hq1 : (ρ + n₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hf
  have h1 : |(-Jc) * (n₁ * (ρ + n₁)⁻¹)| ≤ δ := by
    rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hq0]
    calc |Jc| * (|n₁| * (ρ + n₁)⁻¹) ≤ 1 * (δ * 1) :=
          mul_le_mul hJ (mul_le_mul hn hq1 hq0 hδ) (mul_nonneg (abs_nonneg _) hq0) zero_le_one
      _ = δ := by ring
  have hρq : ρ * (ρ + n₁)⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hfpos]
    have := neg_abs_le n₁
    linarith
  have h2 : |(-ec) * (ρ * (ρ + n₁)⁻¹ * (ρ + n₁)⁻¹ * p)| ≤ 2 * δ := by
    rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg hρ]
    have h3 : ρ * (ρ + n₁)⁻¹ * (ρ + n₁)⁻¹ ≤ 2 * 1 :=
      mul_le_mul hρq hq1 hq0 (by norm_num)
    have h4 : 0 ≤ ρ * (ρ + n₁)⁻¹ * (ρ + n₁)⁻¹ := by positivity
    calc |ec| * (ρ * (ρ + n₁)⁻¹ * (ρ + n₁)⁻¹ * |p|) ≤ 1 * (2 * 1 * δ) :=
          mul_le_mul he (mul_le_mul h3 hp (abs_nonneg _) (by norm_num))
            (mul_nonneg h4 (abs_nonneg _)) zero_le_one
      _ = 2 * δ := by ring
  calc _ ≤ |(-Jc) * (n₁ * (ρ + n₁)⁻¹)| +
        |(-ec) * (ρ * (ρ + n₁)⁻¹ * (ρ + n₁)⁻¹ * p)| := abs_add_le _ _
    _ ≤ δ + 2 * δ := add_le_add h1 h2
    _ = 3 * δ := by ring

/-- The function `sk` is at most `1/2` on stage `k` and has weighted bound `CS ψ₀ varpiS` for the
weights `varpiS^m`. -/
theorem sk_rows_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ) (hfan : FanBoundsR T (j + 1))
    (X : ℕ → ℝ) (hX0 : ∀ i, 0 ≤ X i)
    (hxcRows : ∀ j' ≤ j + 1, ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X j')
    (hsiteRows : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k j) :
    ∃ CS : ℝ, 0 ≤ CS ∧ ∀ k, 1 ≤ k → ContDiffOn ℝ ∞ (sk η T k) (Icc (T.pl.t k) (T.pl.t (k + 1))) ∧
      (∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), |sk η T k u| ≤ 1 / 2) ∧
      ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
        Kit.Weight.Bdd (CS * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun m ↦ T.pl.varpiS k ^ m) (j + 1)
          (sk η T k) (Icc a' b') := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hcur := SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨-, hϖmono, hpos, -, hW1, -, hcur_eq, -, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hnodeS : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))) :=
    fun k i _ ↦
    (hΘ.node i).mono fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 (hSF.t_lt (k + 1))⟩
  obtain ⟨M, hM1, hkit⟩ := fan_kit_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnodeS (j + 1) hfan hcur
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  obtain ⟨c, hc0, hcurN⟩ := sk_rows_ring_aux_currency NStar Cr Cg K hK χ₀ hχ η T hT hΘ
  obtain ⟨C, hC0, hsR⟩ := hsiteRows
  obtain ⟨Ξ, hΞ⟩ := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).xi_sum 1
  have hw₀ : 0 < T.pl.varpiS 0 := (hpos 0).2.1
  have hr₀ := g.r₀_pos
  have hr4 := g.four_le_r₀
  obtain ⟨Fx, hFx0, hFx⟩ := sk_rows_ring_aux_constW (fun i ↦ X i + g.r₀ / 2)
    (fun i ↦ by have := hX0 i; positivity) _ hw₀ (j + 1)
  obtain ⟨R, hR0, hR⟩ :=
    SolutionConstruction.fan_weight_inv 1 (|g.r₀| + Fx + c * (1 + C) * Ξ) (g.r₀ / 4)
      (by positivity) (j + 1)
  refine ⟨16 * 4 ^ (j + 1) * (1 : ℝ) ^ 2 *
      ((2 * M + 1) ^ 4 * ((2 ^ (j + 1) * (1 : ℝ) * (4 * M ^ 2 + 1) + 1) ^ (j + 1)) ^ 2) *
    ((2 ^ (j + 1) * (1 : ℝ) * R + 2 ^ (j + 1) * (1 : ℝ) *
      (2 ^ (j + 1) * (1 : ℝ) * (2 ^ (j + 1) * (1 : ℝ) * (|g.r₀| + Fx) * R) * R)) *
      (c * (1 + C))), by positivity, fun k hk ↦ ?_⟩
  obtain ⟨htlt, htk0, htIn, _, hsite, hdist, hsmall, hne, hτC, hxcC, hrelC⟩ :=
    sk_rows_ring_aux_stage NStar Cr Cg K hK χ₀ hχ η T hT hΘ hfan k hk
  have hη : ReducedSystem.SteerCutoff η := (hT.run k hk).2.steering.1
  have hR1 := g.one_le_R₀
  have hψ : 0 < T.pl.psi0 (k + 1) := (hpos k).1
  have hϖ : 0 < T.pl.varpiS k := (hpos k).2.1
  have hψ1 : T.pl.psi0 (k + 1) ≤ 1 :=
    (fanBridge_psi0_le_one NStar Cr Cg K hK χ₀ hχ η T hT k).trans (by norm_num)
  have hnn : ∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), ‖T.nodeRel k u‖ ≤ 1 / 1000000 := fun u hu ↦
    (hdist u hu).trans (hsmall.trans (by norm_num))
  have hnR : ∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), ‖T.nodeRel k u‖ < g.R₀ / 2 := fun u hu ↦ by
    have := hnn u hu; linarith
  have hρdef : ∀ u, g.rc T.xc u = g.r₀ + T.xc u 1 := fun u ↦ steerG_rows_ring_aux_rad g (T.xc u)
  have hfge : ∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), g.r₀ / 4 ≤ g.rc T.xc u + T.nodeRel k u 1 := by
    intro u hu
    rw [hρdef]
    have h1 : |T.xc u 1| ≤ g.r₀ / 2 := (abs_apply_le_norm (T.xc u) 1).trans (hsite u hu)
    have h2 : |T.nodeRel k u 1| ≤ 1 / 1000000 := (abs_apply_le_norm _ 1).trans (hnn u hu)
    have h3 := neg_abs_le (T.xc u 1)
    have h4 := neg_abs_le (T.nodeRel k u 1)
    linarith
  have hρ0 : ∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), 0 ≤ g.rc T.xc u := by
    intro u hu
    rw [hρdef]
    have h1 : |T.xc u 1| ≤ g.r₀ / 2 := (abs_apply_le_norm (T.xc u) 1).trans (hsite u hu)
    have h3 := neg_abs_le (T.xc u 1)
    linarith
  have hEeq : ∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), ∀ i i' : Fin 2,
      inner ℝ (e i) ((steerG η T k u) (e i')) =
        (-(inner ℝ (e i) (perp (e i')))) * (T.nodeRel k u 1 * (g.rc T.xc u + T.nodeRel k u 1)⁻¹) +
          (-((e i' : R2) 1)) * (g.rc T.xc u * (g.rc T.xc u + T.nodeRel k u 1)⁻¹ *
            (g.rc T.xc u + T.nodeRel k u 1)⁻¹ *
            (perp (T.nodeRel k u)) i) := by
    intro u hu i i'
    obtain ⟨hfpos, hE⟩ := steerG_rows_ring_aux_entry η hη T k u (hsite u hu) (hnR u hu) i i'
    rw [hE]
    have hf0 : g.rc T.xc u + T.nodeRel k u 1 ≠ 0 := hfpos.ne'
    field_simp
    ring
  have hEsmall : ∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), ∀ i i' : Fin 2,
      |inner ℝ (e i) ((steerG η T k u) (e i'))| ≤ 3 * (1 / 1000000) := by
    intro u hu i i'
    rw [hEeq u hu i i']
    have hf1 : 1 ≤ g.rc T.xc u + T.nodeRel k u 1 := le_trans (by linarith) (hfge u hu)
    obtain ⟨hJ, hec⟩ := sk_rows_ring_aux_Jbound i i'
    exact sk_rows_ring_aux_entrySmall _ _ _ _ _ _ hf1 (hρ0 u hu)
      ((abs_apply_le_norm _ 1).trans (hnn u hu))
        ((Layer.row_O3_s_unq_1_aux_perp _ i).trans (hnn u hu)) hJ hec (by norm_num)
  have hSsub0 : Icc (T.pl.t k) (T.pl.t (k + 1)) ⊆ Icc 0 (T.pl.t (k + 1)) :=
    Icc_subset_Icc_left htk0.le
  have hSsubIn : Icc (T.pl.t k) (T.pl.t (k + 1)) ⊆ Icc (T.pl.tIn k) (T.pl.t (k + 1)) :=
    Icc_subset_Icc_left htIn.le
  have hxc1S : ContDiffOn ℝ ∞ (fun u ↦ T.xc u 1) (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hxcC.mono hSsub0)
  have hρS : ContDiffOn ℝ ∞ (fun u ↦ g.rc T.xc u) (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
    (contDiffOn_const.add hxc1S).congr fun u _ ↦ hρdef u
  have hncS : ∀ cc : Fin 2,
      ContDiffOn ℝ ∞ (fun u ↦ T.nodeRel k u cc) (Icc (T.pl.t k) (T.pl.t (k + 1))) := fun cc ↦
    (EuclideanSpace.proj (cc : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hrelC.mono hSsubIn)
  have hpS : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun u ↦ (perp (T.nodeRel k u)) i)
      (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
    intro i
    fin_cases i
    · exact ((hncS 1).neg).congr fun u _ ↦ by simp [sk_rows_ring_aux_perp0]
    · exact (hncS 0).congr fun u _ ↦ by simp [base_nodeline_offset_le_aux_perp_apply1]
  have hfS : ContDiffOn ℝ ∞ (fun u ↦ g.rc T.xc u + T.nodeRel k u 1)
      (Icc (T.pl.t k) (T.pl.t (k + 1))) := hρS.add (hncS 1)
  have hfne : ∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), g.rc T.xc u + T.nodeRel k u 1 ≠
      0 := fun u hu ↦ by
    have := hfge u hu; have := g.r₀_pos; apply ne_of_gt; linarith
  have hqS : ContDiffOn ℝ ∞ (fun u ↦ (g.rc T.xc u + T.nodeRel k u 1)⁻¹)
      (Icc (T.pl.t k) (T.pl.t (k + 1))) := hfS.inv hfne
  have hES : ∀ i i' : Fin 2, ContDiffOn ℝ ∞ (fun u ↦ inner ℝ (e i) ((steerG η T k u) (e i')))
      (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
    intro i i'
    refine (((contDiffOn_const.mul ((hncS 1).mul hqS)).add
      (contDiffOn_const.mul (((hρS.mul hqS).mul hqS).mul (hpS i))))).congr fun u hu ↦ hEeq u hu i i'
  have hsk_eq : ∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), sk η T k u =
      -((inner ℝ (e 0) ((steerG η T k u) (e 1)) - inner ℝ (e 1) ((steerG η T k u) (e 0))) / 2 +
        (inner ℝ (e 0) ((steerG η T k u) (e 0)) - inner ℝ (e 1) ((steerG η T k u) (e 1))) / 2 *
          Real.sin (2 * T.pl.tauTilt k u) -
        (inner ℝ (e 0) ((steerG η T k u) (e 1)) + inner ℝ (e 1) ((steerG η T k u) (e 0))) / 2 *
          Real.cos (2 * T.pl.tauTilt k u)) := by
    intro u hu
    have h :=
      (SolutionConstruction.fan_frame T.pl k k u (hne u hu) (hne u hu) (steerG η T k u)).2.2.2.1
    change -inner ℝ (unitVec (T.pl.xiN k u)) ((steerG η T k u) (perp (unitVec (T.pl.xiN k u)))) = _
    rw [h]
  have hsinS : ContDiffOn ℝ ∞ (fun u ↦ Real.sin (2 * T.pl.tauTilt k u))
      (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
    Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.mul hτC)
  have hcosS : ContDiffOn ℝ ∞ (fun u ↦ Real.cos (2 * T.pl.tauTilt k u))
      (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
    Real.contDiff_cos.comp_contDiffOn (contDiffOn_const.mul hτC)
  refine ⟨?_, ?_, ?_⟩
  · exact ((((((hES 0 1).sub (hES 1 0)).div_const 2).add
        ((((hES 0 0).sub (hES 1 1)).div_const 2).mul hsinS)).sub
      ((((hES 0 1).add (hES 1 0)).div_const 2).mul hcosS)).neg).congr fun u hu ↦ hsk_eq u hu
  · intro u hu
    rw [hsk_eq u hu, abs_neg]
    have hE := hEsmall u hu
    have hA : |(inner ℝ (e 0) ((steerG η T k u) (e 1)) - inner ℝ (e 1) ((steerG η T k u) (e 0))) /
        2| ≤ 3 * (1 / 1000000) := by
      rw [abs_div, abs_two]; have :=
        abs_sub (inner ℝ (e 0) ((steerG η T k u) (e 1))) (inner ℝ (e 1) ((steerG η T k u) (e 0)))
      linarith [hE 0 1, hE 1 0]
    have hB : |(inner ℝ (e 0) ((steerG η T k u) (e 0)) - inner ℝ (e 1) ((steerG η T k u) (e 1))) /
        2| ≤ 3 * (1 / 1000000) := by
      rw [abs_div, abs_two]; have :=
        abs_sub (inner ℝ (e 0) ((steerG η T k u) (e 0))) (inner ℝ (e 1) ((steerG η T k u) (e 1)))
      linarith [hE 0 0, hE 1 1]
    have hC' : |(inner ℝ (e 0) ((steerG η T k u) (e 1)) + inner ℝ (e 1) ((steerG η T k u) (e 0))) /
        2| ≤ 3 * (1 / 1000000) := by
      rw [abs_div, abs_two]; have :=
        abs_add_le (inner ℝ (e 0) ((steerG η T k u) (e 1))) (inner ℝ (e 1) ((steerG η T k u) (e 0)))
      linarith [hE 0 1, hE 1 0]
    have hB' :=
      (abs_mul _ _).le.trans ((mul_le_mul hB (Real.abs_sin_le_one (2 * T.pl.tauTilt k u))
          (abs_nonneg _) (by norm_num)))
    have hC'' :=
      (abs_mul _ _).le.trans ((mul_le_mul hC' (Real.abs_cos_le_one (2 * T.pl.tauTilt k u))
          (abs_nonneg _) (by norm_num)))
    refine le_trans (abs_sub _ _) ?_
    refine le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_
    linarith
  · intro a' b' hka hab hbk
    have hJS : Icc a' b' ⊆ Icc (T.pl.t k) (T.pl.t (k + 1)) := Icc_subset_Icc hka.le hbk.le
    have hWk : Kit.Weight.SubMult 1 (fun m ↦ T.pl.varpiS k ^ m) := hW1 k
    have hW0 : (1 : ℝ) ≤ (fun m ↦ T.pl.varpiS k ^ m) 0 := by simp
    have hWpos : ∀ i, 0 ≤ (fun m ↦ T.pl.varpiS k ^ m) i := fun i ↦ pow_nonneg hϖ.le i
    have hUkk : ∀ m, T.pl.Ufan k k m = T.pl.varpiS k ^ m := fun m ↦ by
      have h := hcur_eq k k m le_rfl
      rw [Finset.Icc_self, Finset.sum_singleton] at h
      exact mul_left_cancel₀ hψ.ne' h
    have hϖw : T.pl.varpiS 0 ≤ T.pl.varpiS k := hϖmono 0 k (Nat.zero_le _)
    have hψϖΞ : T.pl.psi0 (k + 1) * T.pl.varpiS k ≤ Ξ := by
      have h1 : T.pl.psi0 (k + 1) * T.pl.varpiS k ^ 1 ≤ ∑ m ∈ Finset.range (k + 1),
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ 1 :=
        Finset.single_le_sum (f := fun m ↦ T.pl.psi0 (m + 1) * T.pl.varpiS m ^ 1)
          (fun m _ ↦ mul_nonneg (hpos m).1.le (pow_nonneg (hpos m).2.1.le 1))
            (Finset.mem_range.2 (Nat.lt_succ_self k))
      rw [pow_one] at h1
      exact h1.trans (hΞ (k + 1))
    obtain ⟨hcur0, hcur1⟩ := hcurN k hk
    have hnrow : ∀ i, 1 ≤ i → i ≤ j + 1 →
        ∀ x ∈ Icc a' b', ‖iteratedDerivWithin i (T.nodeRel k) (Ici (T.pl.tIn k)) x‖ ≤
        C * (T.pl.sigmaFlat k * T.pl.N k ^ (-2 + 17 / 8 * (T.pl.P k).β) * T.gaugeL Cg k) *
          T.pl.varpiS k ^ (i - 1) := by
      intro i hi1 hij x hx
      have hxI : x ∈ Ico (T.pl.t k) (T.pl.t (k + 1)) := ⟨hka.le.trans hx.1, lt_of_le_of_lt hx.2 hbk⟩
      have hxT : x < T.pl.Tstar := hxI.2.trans htlt
      have h := ((hsR k hk).nodeRel k (by omega) x hxI hxT (htIn.le.trans hxI.1)).2.1
          le_rfl i hi1 hij
        (fun h ↦ absurd h (by omega))
      rw [max_eq_left hk, max_self, hUkk] at h
      exact h
    have hncomp : ∀ cc : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ T.nodeRel k s cc) (Icc a' b') ∧
        Kit.Weight.Bdd (c * (1 + C) * (T.pl.psi0 (k + 1) * T.pl.varpiS k))
          (fun m ↦ T.pl.varpiS k ^ m) (j + 1)
          (fun s ↦ T.nodeRel k s cc) (Icc a' b') := by
      intro cc
      obtain ⟨hC', hB⟩ := sk_rows_ring_aux_transfer (T.nodeRel k) (T.pl.tIn k) a' b'
          (T.pl.t (k + 1)) (htIn.trans hka) hab hbk
        hrelC (fun i ↦ if i = 0 then T.pl.N k ^ (-2 + 2 * (T.pl.P k).β) * T.gaugeL Cg k else
          C * (T.pl.sigmaFlat k * T.pl.N k ^ (-2 + 17 / 8 * (T.pl.P k).β) * T.gaugeL Cg k) *
              T.pl.varpiS k ^ (i - 1)) (j + 1)
        (fun x hx ↦ by simpa using hdist x (hJS hx)) (fun i hi1 hij x hx ↦ by
          rw [ite_eq_right (by omega)]; exact hnrow i hi1 hij x hx) cc
      refine ⟨hC', sk_rows_ring_aux_bddOf _ _ _ hB fun i hi ↦ ?_⟩
      rcases Nat.eq_zero_or_pos i with hi0 | hip
      · subst hi0
        rw [ite_eq_left rfl, pow_zero, mul_one]
        calc T.pl.N k ^ (-2 + 2 * (T.pl.P k).β) * T.gaugeL Cg k ≤
              c * (T.pl.psi0 (k + 1) * T.pl.varpiS k) := hcur0
          _ ≤ c * (1 + C) * (T.pl.psi0 (k + 1) * T.pl.varpiS k) := by
              have h5 : 0 ≤ c * C * (T.pl.psi0 (k + 1) * T.pl.varpiS k) := by positivity
              linarith [show c * (1 + C) * (T.pl.psi0 (k + 1) * T.pl.varpiS k) =
                c * (T.pl.psi0 (k + 1) * T.pl.varpiS k) +
                  c * C * (T.pl.psi0 (k + 1) * T.pl.varpiS k) by ring]
      · rw [ite_eq_right (by omega)]
        have hpw : T.pl.varpiS k * T.pl.varpiS k ^ (i - 1) = T.pl.varpiS k ^ i := by
          rw [← pow_succ']; congr 1; omega
        calc C * (T.pl.sigmaFlat k * T.pl.N k ^ (-2 + 17 / 8 * (T.pl.P k).β) * T.gaugeL Cg k) *
              T.pl.varpiS k ^ (i - 1)
            ≤ C * (c * (T.pl.psi0 (k + 1) * T.pl.varpiS k) * T.pl.varpiS k) *
              T.pl.varpiS k ^ (i - 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcur1 hC0) (pow_nonneg hϖ.le _)
          _ = C * c * (T.pl.psi0 (k + 1) * T.pl.varpiS k) *
              (T.pl.varpiS k * T.pl.varpiS k ^ (i - 1)) := by ring
          _ = C * c * (T.pl.psi0 (k + 1) * T.pl.varpiS k) * T.pl.varpiS k ^ i := by rw [hpw]
          _ ≤ c * (1 + C) * (T.pl.psi0 (k + 1) * T.pl.varpiS k) * T.pl.varpiS k ^ i := by
              have h5 : 0 ≤ c * ((T.pl.psi0 (k + 1) * T.pl.varpiS k) * T.pl.varpiS k ^ i) := by
                positivity
              linarith [show c * (1 + C) * (T.pl.psi0 (k + 1) * T.pl.varpiS k) * T.pl.varpiS k ^ i =
                C * c * (T.pl.psi0 (k + 1) * T.pl.varpiS k) * T.pl.varpiS k ^ i +
                  c * ((T.pl.psi0 (k + 1) * T.pl.varpiS k) * T.pl.varpiS k ^ i) by ring]
    have hxcomp : ContDiffOn ℝ ∞ (fun s ↦ T.xc s 1) (Icc a' b') ∧
        Kit.Weight.Bdd Fx (fun m ↦ T.pl.varpiS k ^ m) (j + 1) (fun s ↦ T.xc s 1) (Icc a' b') := by
      obtain ⟨hC', hB⟩ := sk_rows_ring_aux_transfer T.xc 0 a' b' (T.pl.t (k + 1))
          (htk0.trans hka) hab hbk hxcC
        (fun i ↦ X i + g.r₀ / 2) (j + 1)
        (fun x hx ↦ by
          have := hsite x (hJS hx); have := hX0 0; change ‖T.xc x‖ ≤ X 0 + g.r₀ / 2; linarith)
        (fun i _ hij x hx ↦ by
          have h := hxcRows i hij x ⟨(htk0.trans hka).le.trans hx.1,
              (lt_of_le_of_lt hx.2 hbk).trans htlt⟩
          change _ ≤ X i + g.r₀ / 2; linarith) 1
      exact ⟨hC', sk_rows_ring_aux_bddOf _ _ _ hB fun i hi ↦ hFx _ hϖw i hi⟩
    have hρB : Kit.Weight.Bdd (|g.r₀| + Fx) (fun m ↦ T.pl.varpiS k ^ m) (j + 1)
        (fun s ↦ g.rc T.xc s) (Icc a' b') := by
      have h := Kit.Weight.Bdd.add hab (contDiffOn_const)
          (hxcomp.1.of_le (by exact_mod_cast le_top))
        (sk_rows_ring_aux_bddConst hW0 hWpos (j + 1) g.r₀ a' b') hxcomp.2
      intro m hm x hx
      have heq : Set.EqOn (fun s ↦ g.rc T.xc s) (fun s ↦ g.r₀ + T.xc s 1) (Icc a' b') :=
        fun s _ ↦ hρdef s
      rw [iteratedDerivWithin_congr heq hx]
      exact h m hm x hx
    have hfB : Kit.Weight.Bdd (|g.r₀| + Fx + c * (1 + C) * Ξ) (fun m ↦ T.pl.varpiS k ^ m) (j + 1)
        (fun s ↦ g.rc T.xc s + T.nodeRel k s 1) (Icc a' b') := by
      have h := Kit.Weight.Bdd.add hab ((hρS.mono hJS).of_le (by exact_mod_cast le_top))
        ((hncomp 1).1.of_le (by exact_mod_cast le_top)) hρB (hncomp 1).2
      refine h.mono le_rfl ?_ hWk
      have : c * (1 + C) * (T.pl.psi0 (k + 1) * T.pl.varpiS k) ≤ c * (1 + C) * Ξ :=
        mul_le_mul_of_nonneg_left hψϖΞ (by positivity)
      linarith
    have hqB : Kit.Weight.Bdd R (fun m ↦ T.pl.varpiS k ^ m) (j + 1) (fun s ↦
        (g.rc T.xc s + T.nodeRel k s 1)⁻¹) (Icc a' b') :=
      hR _ hWk hW0 a' b' hab _ (hfS.mono hJS) (fun x hx ↦ by
        rw [abs_of_pos (lt_of_lt_of_le (by positivity) (hfge x (hJS hx)))]; exact hfge
            x (hJS hx)) hfB
    have hpB : ∀ i : Fin 2, Kit.Weight.Bdd (c * (1 + C) * (T.pl.psi0 (k + 1) * T.pl.varpiS k))
        (fun m ↦ T.pl.varpiS k ^ m) (j + 1)
        (fun s ↦ (perp (T.nodeRel k s)) i) (Icc a' b') := by
      intro i
      fin_cases i
      · change Kit.Weight.Bdd _ _ _ (fun s ↦ (perp (T.nodeRel k s)) 0) _
        have h :=
          Kit.Weight.Bdd.const_mul hab (-1)
              ((hncomp 1).1.of_le (by exact_mod_cast le_top)) (hncomp 1).2
        rw [abs_neg, abs_one, one_mul] at h
        intro m hm x hx
        have heq : Set.EqOn (fun s ↦ (perp (T.nodeRel k s)) 0) (fun s ↦
            -1 * T.nodeRel k s 1) (Icc a' b') :=
          fun s _ ↦ by
            change (perp (T.nodeRel k s)) 0 = -1 * T.nodeRel k s 1
            rw [sk_rows_ring_aux_perp0]
            ring
        rw [iteratedDerivWithin_congr heq hx]
        exact h m hm x hx
      · change Kit.Weight.Bdd _ _ _ (fun s ↦ (perp (T.nodeRel k s)) 1) _
        intro m hm x hx
        have heq : Set.EqOn (fun s ↦ (perp (T.nodeRel k s)) 1)
            (fun s ↦ T.nodeRel k s 0) (Icc a' b') :=
          fun s _ ↦ by
            change (perp (T.nodeRel k s)) 1 =
                T.nodeRel k s 0; rw [base_nodeline_offset_le_aux_perp_apply1]
        rw [iteratedDerivWithin_congr heq hx]
        exact (hncomp 0).2 m hm x hx
    have hEB : ∀ i i' : Fin 2, Kit.Weight.Bdd
        ((2 ^ (j + 1) * (1 : ℝ) * R + 2 ^ (j + 1) * (1 : ℝ) *
          (2 ^ (j + 1) * (1 : ℝ) * (2 ^ (j + 1) * (1 : ℝ) * (|g.r₀| + Fx) * R) * R)) *
          (c * (1 + C) * (T.pl.psi0 (k + 1) * T.pl.varpiS k))) (fun m ↦ T.pl.varpiS k ^ m) (j + 1)
        (fun s ↦ inner ℝ (e i) ((steerG η T k s) (e i'))) (Icc a' b') := by
      intro i i'
      obtain ⟨hJ, hec⟩ := sk_rows_ring_aux_Jbound i i'
      have h :=
        (sk_rows_ring_aux_entryBdd hab hWk ((hncS 1).mono hJS) ((hpS i).mono hJS)
            (hρS.mono hJS) (hqS.mono hJS)
        (hncomp 1).2 (hpB i) hρB hqB (-(inner ℝ (e i) (perp (e i')))) (-((e i' : R2) 1))
        (by rw [abs_neg]; exact hJ) (by rw [abs_neg]; exact hec)).2
      intro m hm x hx
      have heq : Set.EqOn (fun s ↦ inner ℝ (e i) ((steerG η T k s) (e i')))
          (fun s ↦ (-(inner ℝ (e i) (perp (e i')))) *
            (T.nodeRel k s 1 * (g.rc T.xc s + T.nodeRel k s 1)⁻¹) +
            (-((e i' : R2) 1)) * (g.rc T.xc s * (g.rc T.xc s + T.nodeRel k s 1)⁻¹ *
              (g.rc T.xc s + T.nodeRel k s 1)⁻¹ *
              (perp (T.nodeRel k s)) i)) (Icc a' b') := fun s hs ↦ hEeq s (hJS hs) i i'
      rw [iteratedDerivWithin_congr heq hx]
      exact h m hm x hx
    obtain ⟨-, -, -, -, hτold, -, -, -, -⟩ := hkit k hk k le_rfl a' b' hka hab hbk
    have hτB : Kit.Weight.Bdd M (fun m ↦ T.pl.varpiS k ^ m) (j + 1) (T.pl.tauTilt k)
        (Icc a' b') := by
      intro m hm x hx
      have h := hτold k le_rfl m hm x hx
      simp only [hUkk] at h
      change _ ≤ M * T.pl.varpiS k ^ m
      have h1 : 0 ≤ T.pl.varpiS k ^ m := pow_nonneg hϖ.le m
      have h2 : M * T.pl.psi0 (k + 1) * T.pl.varpiS k ^ m ≤ M * 1 * T.pl.varpiS k ^ m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ1 hM0) h1
      linarith
    have he₀ :
        0 ≤ (2 ^ (j + 1) * (1 : ℝ) * R + 2 ^ (j + 1) * (1 : ℝ) *
          (2 ^ (j + 1) * (1 : ℝ) * (2 ^ (j + 1) * (1 : ℝ) * (|g.r₀| + Fx) * R) * R)) *
          (c * (1 + C) * (T.pl.psi0 (k + 1) * T.pl.varpiS k)) := by positivity
    have hMt := fan_step_ring_s_rc_2_aux_Mterm T k (fun s ↦ steerG η T k s) hab (j + 1)
        hWk hW0 hM0 he₀
      (fun y hy ↦ hne y (hJS hy)) (hτC.mono hJS) hτB (fun i i' ↦ (hES i i').mono hJS) hEB
    have hskf : sk η T k = fun u ↦
        (-1) * inner ℝ (unitVec (T.pl.xiN k u))
        ((steerG η T k u) (perp (unitVec (T.pl.xiN k u)))) := by
      funext u; simp only [sk, neg_mul, one_mul]
    have hfin :=
      Kit.Weight.Bdd.const_mul hab (-1) (hMt.2.1.of_le (by exact_mod_cast le_top)) hMt.2.2.2
    rw [hskf]
    refine hfin.mono le_rfl (le_of_eq ?_) hWk
    rw [abs_neg, abs_one]
    ring

end SolutionConstruction
end Ring
end EulerBlowup
