/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import EulerBlowup.Layer.Recipe.RowsG5O12
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows
import EulerBlowup.Layer.TimeRates.PresRows

public import EulerBlowup.Layer.TimeRates.RowsO5O12O13.Stretching

/-!
# Time rows O12 and O13

The time versions of rows O12 and O13 of the source table (`trow_O12`, `trow_O13`): the time
derivatives of the quadratic vorticity source and of the quadratic stretching source of a piece
satisfy the vorticity time row. Row O5 is in
`EulerBlowup.Layer.TimeRates.RowsO5O12O13.Stretching`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE
variable {g : RingGeom}

/-- Arithmetic of row O12 into the vorticity time row right side. -/
private theorem trow_O12_aux_arith
    (ν N Lg E SE lamm lamn lammn Lr Lb ir Cq gsum Ahat ρ₀ cg cr Cg' C l N1 σ Kc : ℝ)
    (eq n : ℕ)
    (hN : 0 < N) (hLg : 1 ≤ Lg) (hν0 : 0 ≤ ν) (hE : 0 ≤ E) (hSE : 0 ≤ SE)
    (hlammn : 0 ≤ lammn) (hLr : 0 ≤ Lr)
    (hLb : 0 ≤ Lb) (hir : 0 ≤ ir) (hCq : 0 ≤ Cq) (hρ₀ : 0 ≤ ρ₀) (hcg : 0 ≤ cg)
    (hcr : 0 ≤ cr) (hl : 1 ≤ l) (hN1 : 0 ≤ N1) (hσ : 0 ≤ σ) (hlamm : 0 ≤ lamm) (hlamn : 0 ≤ lamn)
    (hνN : ν / N ≤ σ) (hgs : gsum ^ eq ≤ cg ^ eq * Lg ^ (2 * Cg' * eq))
    (hρ : ρ₀ ^ n ≤ cr ^ n * Lg ^ (3 * Cg' * n)) (hSEle : SE ≤ ir * (64 * N1))
    (hlam : lamm * lamn ≤ lammn)
    (hKc : Kc = 2 * Cq * (Lb + 1) ^ 3 * ((n : ℝ) + 1) ^ 2 * Lb * Ahat ^ 2)
    (hC1 : Kc * cg ^ eq * cr ^ n * 64 * ir ≤ C) (hC2 : 2 * Cg' * eq + 3 * Cg' * n + 2 * Ahat ≤ C)
    (hC0 : 0 ≤ C) :
    Cq * gsum ^ eq * ((Lb + 1) ^ 3 / N * lamm) *
        (2 * ((n : ℝ) + 1) ^ 2 * ((ν * Ahat * Lg ^ Ahat * E) * (ν * Lb * Ahat * Lg ^ Ahat * SE) *
          ρ₀ ^ n * Lr ^ n * lamn)) ≤
      ν * l * (C * Lg ^ C * σ * Lr ^ n * E * lammn * N1) := by
  have hLgpos : 0 < Lg := by linarith
  have hrp : ∀ x : ℝ, 0 ≤ Lg ^ x := fun x ↦ Real.rpow_nonneg hLgpos.le x
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have e1 : Cq * gsum ^ eq * ((Lb + 1) ^ 3 / N * lamm) *
        (2 * ((n : ℝ) + 1) ^ 2 * ((ν * Ahat * Lg ^ Ahat * E) * (ν * Lb * Ahat * Lg ^ Ahat * SE) *
          ρ₀ ^ n * Lr ^ n * lamn)) =
      ν *
        (Kc *
          (gsum ^ eq *
            (ρ₀ ^ n *
              ((ν / N) * (SE * ((lamm * lamn) * (Lg ^ Ahat * Lg ^ Ahat * (Lr ^ n * E)))))))) := by
    grind
  rw [e1]
  have step :
      ν *
      (Kc *
        (gsum ^ eq *
          (ρ₀ ^ n * ((ν / N) * (SE * ((lamm * lamn) * (Lg ^ Ahat * Lg ^ Ahat * (Lr ^ n * E)))))))) ≤
      ν * (Kc * ((cg ^ eq * Lg ^ (2 * Cg' * eq)) * ((cr ^ n * Lg ^ (3 * Cg' * n)) *
        (σ * ((ir * (64 * N1)) * (lammn * (Lg ^ Ahat * Lg ^ Ahat * (Lr ^ n * E)))))))) := by
    have := hrp Ahat; have := hrp (2 * Cg' * eq); have := hrp (3 * Cg' * n)
    have : 0 ≤ ν / N := div_nonneg hν0 hN.le
    gcongr
  refine step.trans ?_
  have hLg_tot : Lg ^ (2 * Cg' * eq) * Lg ^ (3 * Cg' * n) * (Lg ^ Ahat * Lg ^ Ahat) ≤ Lg ^ C := by
    rw [← Real.rpow_add hLgpos, ← Real.rpow_add hLgpos, ← Real.rpow_add hLgpos]
    exact Real.rpow_le_rpow_of_exponent_le hLg (by linarith)
  calc ν * (Kc * ((cg ^ eq * Lg ^ (2 * Cg' * eq)) * ((cr ^ n * Lg ^ (3 * Cg' * n)) *
        (σ * ((ir * (64 * N1)) * (lammn * (Lg ^ Ahat * Lg ^ Ahat * (Lr ^ n * E))))))))
      = ν * 1 * ((Kc * cg ^ eq * cr ^ n * 64 * ir) *
          (Lg ^ (2 * Cg' * eq) * Lg ^ (3 * Cg' * n) * (Lg ^ Ahat * Lg ^ Ahat)) * σ * Lr ^ n * E *
            lammn * N1) := by
        linarith
    _ ≤ ν * l * (C * Lg ^ C * σ * Lr ^ n * E * lammn * N1) := by gcongr

/-- Arithmetic of row O13 into the vorticity time row right side. -/
private theorem trow_O13_s_rc_2_aux_arith
    (ν N Lg E SE lamm lamn lammn Lr Lb ir Cq gsum Ahat ρ₀ cg cr
    Cg' C l N1 σ Kc KW : ℝ)
    (eq n : ℕ)
    (hN : 0 < N) (hLg : 1 ≤ Lg) (hν0 : 0 ≤ ν) (hE : 0 ≤ E) (hSE : 0 ≤ SE)
    (hlammn : 0 ≤ lammn) (hLr : 0 ≤ Lr)
    (hLb : 0 ≤ Lb) (hir : 0 ≤ ir) (hCq : 0 ≤ Cq) (hρ₀ : 0 ≤ ρ₀) (hcg : 0 ≤ cg)
    (hcr : 0 ≤ cr) (hl : 1 ≤ l) (hN1 : 0 ≤ N1) (hσ : 0 ≤ σ) (hlamm : 0 ≤ lamm) (hlamn : 0 ≤ lamn)
    (hKW : 0 ≤ KW)
    (hνN : ν / N ≤ σ) (hgs : gsum ^ eq ≤ cg ^ eq * Lg ^ (2 * Cg' * eq))
    (hρ : ρ₀ ^ n ≤ cr ^ n * Lg ^ (3 * Cg' * n)) (hSEle : SE ≤ ir * (64 * N1))
    (hlam : lamm * lamn ≤ lammn)
    (hKc : Kc = 2 * Cq * (Lb + 1) ^ 3 * ((n : ℝ) + 1) ^ 2 * Lb * Ahat ^ 2)
    (hC1 : Kc * KW * cg ^ eq * cr ^ n * 64 * ir ≤ C)
    (hC2 : 2 * Cg' * eq + 3 * Cg' * n + 2 * Ahat ≤ C) (hC0 : 0 ≤ C) :
    Cq * gsum ^ eq * ((Lb + 1) ^ 3 / N * lamm) * KW *
        (2 * ((n : ℝ) + 1) ^ 2 * ((ν * Ahat * Lg ^ Ahat * E) * (ν * Lb * Ahat * Lg ^ Ahat * SE) *
          ρ₀ ^ n * Lr ^ n * lamn)) ≤
      ν * l * (C * Lg ^ C * σ * Lr ^ n * E * lammn * N1) := by
  have h := trow_O12_aux_arith ν N Lg E SE lamm lamn lammn Lr Lb ir (Cq * KW) gsum Ahat ρ₀ cg
      cr Cg' C l N1 σ
    (Kc * KW) eq n hN hLg hν0 hE hSE hlammn hLr hLb hir (mul_nonneg hCq hKW) hρ₀ hcg hcr hl hN1
    hσ hlamm hlamn hνN hgs hρ hSEle hlam (by rw [hKc]; ring) hC1 hC2 hC0
  calc _ = Cq * KW * gsum ^ eq * ((Lb + 1) ^ 3 / N * lamm) *
        (2 * ((n : ℝ) + 1) ^ 2 * ((ν * Ahat * Lg ^ Ahat * E) * (ν * Lb * Ahat * Lg ^ Ahat * SE) *
          ρ₀ ^ n * Lr ^ n * lamn)) := by
        linarith
    _ ≤ _ := h

/-- Rows O12 and O13 at time `t`: the source factor times `KW ≥ 0` times the two-family
convolutions is at most `ν l C (log N) ^ C σ (L + b σ) ^ n envScale j λ ^ (m + n) N ^ (-1 + β)`. -/
private theorem quad_phaseConv2_le_trowRhs {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (p : Layer.LayerParams)
    (R : NodeRecipeKin κ p.M B)
    (K : Layer.S4Const) (Nprev Cg : ℝ) (hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg)
    (hA : AmpBound p R)
    (m n j l eqM : ℕ) (Lb : ℕ) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ)
    (L bbar cα Ahat CqM C Kc KW cg cr : ℝ)
    (W : ℕ → ℕ → ℝ → ℝ)
    (hW : W = fun i' n' t ↦ Ahat * Real.log p.N ^ Ahat * (L + bbar * B.sigma κ) ^ n' *
      max (envScale p R i' t) 0 * Layer.lamPow p n')
    (hW0 : ∀ i' n' t, 0 ≤ W i' n' t)
    (hNpos : 0 < p.N) (hN1 : 1 ≤ p.N) (hlog : 1 ≤ Real.log p.N) (hLgpos : 0 < Real.log p.N)
    (hgpos : 0 < p.gauge Cg)
    (hg1 : 1 ≤ p.gauge Cg) (hgabs : p.gauge Cg ≤ Real.log p.N ^ |Cg|)
    (hrp : ∀ x : ℝ, 0 ≤ Real.log p.N ^ x)
    (hP1 : 1 ≤ K.P) (hL1 : 1 ≤ L) (hLLr : L ≤ L + bbar * B.sigma κ)
    (hLr0 : 0 ≤ L + bbar * B.sigma κ)
    (hLr1 : 1 ≤ L + bbar * B.sigma κ) (hσ0 : 0 ≤ B.sigma κ) (hνpos : 0 < B.nu κ p.N)
    (hνσ : B.nu κ p.N / p.N ≤ B.sigma κ)
    (hth : 0 < p.thetaSeed) (henv : ∀ (i' : ℕ), ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i' t)
    (hlam0 : ∀ m', 0 ≤ Layer.lamPow p m')
    (hlam : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → Layer.lamPow p m₁ ≤ Layer.lamPow p m₂)
    (hlamadd : ∀ m₁ m₂ : ℕ, Layer.lamPow p m₁ * Layer.lamPow p m₂ ≤ Layer.lamPow p (m₁ + m₂))
    (hγ1 : 1 ≤ p.gammaStar) (hCX : 0 < K.CX) (hcα1 : 1 ≤ cα) (hrowG1 : 1 ≤ Layer.rowG cα (n + 1))
    (hCqM0 : 0 ≤ CqM) (hAhat0 : 0 ≤ Ahat) (hcg : cg = 3 + 2 * cα) (hcg0 : 0 ≤ cg)
    (hcr : cr = 2 * Layer.rowG cα (n + 1)) (hcr0 : 0 ≤ cr)
    (hKc : Kc = 2 * CqM * ((Lb : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) ^ 2 * Lb * Ahat ^ 2)
    (hKW0 : 0 ≤ KW) (hC0 : 0 ≤ C) (hC1 : Kc * KW * cg ^ eqM * cr ^ n * 64 * j ≤ C)
    (hC2 : 2 * |Cg| * eqM + 3 * |Cg| * n + 2 * Ahat ≤ C)
    (hl1 : (1 : ℝ) ≤ l) :
    CqM * (p.gammaStar + K.CX + cα * (1 + |p.gauge Cg ^ 2|) + 1) ^ eqM *
          (((Lb : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ m) * KW *
        (Layer.phaseConv2 (fun n' t ↦ B.nu κ p.N * W j n' t)
            (fun n' t ↦ ∑ i' ∈ Finset.range j, B.nu κ p.N * Lb * W (i' + 1) n' t)
            (K.P * (Layer.rowG cα (n + 1) * (L + K.P ^ 2))) n t +
          Layer.phaseConv2 (fun n' t ↦ ∑ i' ∈ Finset.range (j - 1), B.nu κ p.N * W (i' + 1) n' t)
            (fun n' t ↦ B.nu κ p.N * Lb * W j n' t)
              (K.P * (Layer.rowG cα (n + 1) * (L + K.P ^ 2))) n t) ≤
      B.nu κ p.N * l * (C * Real.log p.N ^ C * B.sigma κ * (L + bbar * B.sigma κ) ^ n *
        envScale p R j t *
        Layer.lamPow p (m + n) * p.N ^ (-1 + p.β)) := by
  obtain ⟨SE, hSE⟩ : ∃ SE : ℝ, SE = ∑ i' ∈ Finset.range j, max (envScale p R (i' + 1) t) 0 :=
    ⟨_, rfl⟩
  obtain ⟨SE', hSE'⟩ : ∃ SE' : ℝ, SE' = ∑ i' ∈ Finset.range (j - 1),
      max (envScale p R (i' + 1) t) 0 := ⟨_, rfl⟩
  have hSE0 : 0 ≤ SE := by rw [hSE]; exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hSE'0 : 0 ≤ SE' := by rw [hSE']; exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hSE'le : SE' ≤ SE := by
    rw [hSE, hSE']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ ↦ le_max_right _ _)
  obtain ⟨a1, ha1⟩ : ∃ a1 : ℝ, a1 = B.nu κ p.N * Ahat * Real.log p.N ^ Ahat * envScale p R j t :=
    ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a2 : ℝ, a2 = B.nu κ p.N * Lb * Ahat * Real.log p.N ^ Ahat * SE := ⟨_, rfl⟩
  have ha10 : 0 ≤ a1 := by have := hrp Ahat; have := henv j t ht; rw [ha1]; positivity
  have ha20 : 0 ≤ a2 := by have := hrp Ahat; rw [ha2]; positivity
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀ : ℝ, ρ₀ = 2 * Layer.rowG cα (n + 1) * p.gauge Cg ^ 3 := ⟨_, rfl⟩
  have hρ0 : 0 ≤ K.P * (Layer.rowG cα (n + 1) * (L + K.P ^ 2)) := by positivity
  obtain ⟨hρle, hρ₀1, hgsumG⟩ :=
    Layer.timeRows_rowOm_quad_auxGauge (p.gauge Cg) K.P L (L + bbar * B.sigma κ) p.gammaStar K.CX cα
    (Layer.rowG cα (n + 1)) hg1 hP1 hG.P hL1 hLLr hG.gammaStar hG.CX hcα1 hrowG1
  rw [← hρ₀] at hρle hρ₀1
  have hpc1 := Layer.timeRows_rowOm_quad_auxPc2 (fun n' t ↦ B.nu κ p.N * W j n' t)
    (fun n' t ↦ ∑ i' ∈ Finset.range j, B.nu κ p.N * Lb * W (i' + 1) n' t)
      (K.P * (Layer.rowG cα (n + 1) * (L + K.P ^ 2))) ρ₀
    (L + bbar * B.sigma κ) a1 a2 (Layer.lamPow p) n t hρ0 hρle hρ₀1 hLr1 ha10 ha20
      hlam0 hlam hlamadd
    (fun n' ↦ Finset.sum_nonneg fun i' _ ↦ by have := hW0 (i' + 1) n' t; positivity)
    (fun n' _ ↦ le_of_eq (by simp only [hW, ha1, max_eq_left (henv j t ht)]; ring))
    (fun n' _ ↦ le_of_eq (by
      simp only [hW, ha2, hSE, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i' _ ↦ by ring))
  have hpc2 := Layer.timeRows_rowOm_quad_auxPc2 (fun n' t ↦ ∑ i' ∈ Finset.range (j - 1),
      B.nu κ p.N * W (i' + 1) n' t)
    (fun n' t ↦ B.nu κ p.N * Lb * W j n' t) (K.P * (Layer.rowG cα (n + 1) * (L + K.P ^ 2))) ρ₀
      (L + bbar * B.sigma κ)
    (B.nu κ p.N * Ahat * Real.log p.N ^ Ahat * SE') (B.nu κ p.N * Lb * Ahat * Real.log p.N ^
      Ahat * envScale p R j t)
    (Layer.lamPow p) n t hρ0 hρle hρ₀1 hLr1 (by have := hrp Ahat; positivity)
    (by have := hrp Ahat; have := henv j t ht; positivity) hlam0 hlam hlamadd
    (fun n' ↦ by have := hW0 j n' t; positivity)
    (fun n' _ ↦ le_of_eq (by
      simp only [hW, hSE', Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i' _ ↦ by ring))
    (fun n' _ ↦ le_of_eq (by simp only [hW, max_eq_left (henv j t ht)]; ring))
  have hprod : (B.nu κ p.N * Ahat * Real.log p.N ^ Ahat * SE') *
      (B.nu κ p.N * Lb * Ahat * Real.log p.N ^ Ahat * envScale p R j t) ≤ a1 * a2 := by
    have := hrp Ahat; have := henv j t ht
    rw [ha1, ha2]
    calc (B.nu κ p.N * Ahat * Real.log p.N ^ Ahat * SE') * (B.nu κ p.N * Lb * Ahat * Real.log p.N ^
        Ahat * envScale p R j t)
        = (B.nu κ p.N * Ahat * Real.log p.N ^ Ahat * envScale p R j t) *
            (B.nu κ p.N * Lb * Ahat * Real.log p.N ^ Ahat * SE') := by ring
      _ ≤ (B.nu κ p.N * Ahat * Real.log p.N ^ Ahat * envScale p R j t) *
            (B.nu κ p.N * Lb * Ahat * Real.log p.N ^ Ahat * SE) := by gcongr
  have hsum : Layer.phaseConv2 (fun n' t ↦ B.nu κ p.N * W j n' t)
        (fun n' t ↦ ∑ i' ∈ Finset.range j, B.nu κ p.N * Lb * W (i' + 1) n' t)
        (K.P * (Layer.rowG cα (n + 1) * (L + K.P ^ 2))) n t +
      Layer.phaseConv2 (fun n' t ↦ ∑ i' ∈ Finset.range (j - 1), B.nu κ p.N * W (i' + 1) n' t)
        (fun n' t ↦ B.nu κ p.N * Lb * W j n' t)
          (K.P * (Layer.rowG cα (n + 1) * (L + K.P ^ 2))) n t ≤
      2 * ((n : ℝ) + 1) ^ 2 * (a1 * a2 * ρ₀ ^ n * (L + bbar * B.sigma κ) ^
        n * Layer.lamPow p n) := by
    have h3 : ((n : ℝ) + 1) ^ 2 * ((B.nu κ p.N * Ahat * Real.log p.N ^ Ahat * SE') *
        (B.nu κ p.N * Lb * Ahat * Real.log p.N ^ Ahat * envScale p R j t) * ρ₀ ^ n *
          (L + bbar * B.sigma κ) ^ n *
          Layer.lamPow p n) ≤ ((n : ℝ) + 1) ^ 2 * (a1 * a2 * ρ₀ ^ n * (L + bbar * B.sigma κ) ^ n *
            Layer.lamPow p n) := by
      have := hlam0 n; have : 0 ≤ ρ₀ := by linarith
      gcongr
    linarith
  have hgsum0 : 0 ≤ p.gammaStar + K.CX + cα * (1 + |p.gauge Cg ^ 2|) + 1 := by positivity
  have hΦ0 : 0 ≤ CqM * (p.gammaStar + K.CX + cα * (1 + |p.gauge Cg ^ 2|) + 1) ^ eqM *
      (((Lb : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ m) * KW := by positivity
  refine (mul_le_mul_of_nonneg_left hsum hΦ0).trans ?_
  have hEi : ∀ i', 1 ≤ i' → envScale p R i' t ≤ 64 * p.N ^ (-1 + p.β) := by
    intro i' hi'
    have h1 : p.N ^ (-(p.β * ((i' : ℝ) - 1))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1
      (neg_nonpos.2 (mul_nonneg p.β_pos.le (sub_nonneg.2 (by exact_mod_cast hi'))))
    have hθp : 0 ≤ p.thetaPark := p.thetaPark_pos.le
    unfold envScale
    calc R.growth t * p.thetaSeed * p.N ^ (-(p.β * ((i' : ℝ) - 1)))
        ≤ R.growth t * p.thetaSeed := mul_le_of_le_one_right (mul_nonneg (hA t ht).1 hth.le) h1
      _ ≤ 64 * p.thetaPark := (hA t ht).2.trans (by linarith)
      _ = 64 * p.N ^ (-1 + p.β) := rfl
  have hSEle : SE ≤ (j : ℝ) * (64 * p.N ^ (-1 + p.β)) := by
    have h := Finset.sum_le_card_nsmul (Finset.range j) _ _ fun i' _ ↦
      (max_eq_left (henv _ t ht)).trans_le (hEi (i' + 1) (by omega))
    rwa [Finset.card_range, nsmul_eq_mul, ← hSE] at h
  have hgsum : p.gammaStar + K.CX + cα * (1 + |p.gauge Cg ^ 2|) + 1 ≤
      cg * (Real.log p.N ^ |Cg|) ^ 2 := by
    rw [hcg]
    have hg2 : 1 ≤ (Real.log p.N ^ |Cg|) ^ 2 := one_le_pow₀ (hg1.trans hgabs)
    have h1 : p.gammaStar + K.CX + cα * (1 + |p.gauge Cg ^ 2|) ≤
        (2 + 2 * cα) * (Real.log p.N ^ |Cg|) ^ 2 :=
      hgsumG.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgpos.le hgabs 2) (by linarith))
    linarith
  have hgs : (p.gammaStar + K.CX + cα * (1 + |p.gauge Cg ^ 2|) + 1) ^ eqM ≤
      cg ^ eqM * Real.log p.N ^ (2 * |Cg| * eqM) := by
    calc (p.gammaStar + K.CX + cα * (1 + |p.gauge Cg ^ 2|) + 1) ^ eqM ≤
          (cg * (Real.log p.N ^ |Cg|) ^ 2) ^ eqM :=
          pow_le_pow_left₀ hgsum0 hgsum _
      _ = cg ^ eqM * Real.log p.N ^ (2 * |Cg| * eqM) := by
          rw [mul_pow, ← Real.rpow_mul_natCast hLgpos.le, ← Real.rpow_mul_natCast hLgpos.le]
          congr 2; push_cast; ring
  have hρ₀b : ρ₀ ^ n ≤ cr ^ n * Real.log p.N ^ (3 * |Cg| * n) := by
    calc ρ₀ ^ n = cr ^ n * (p.gauge Cg ^ 3) ^ n := by rw [hρ₀, hcr, mul_pow]
      _ ≤ cr ^ n * ((Real.log p.N ^ |Cg|) ^ 3) ^ n :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hgpos.le hgabs 3) n)
            (pow_nonneg hcr0 n)
      _ = cr ^ n * Real.log p.N ^ (3 * |Cg| * n) := by
          rw [← Real.rpow_mul_natCast hLgpos.le, ← Real.rpow_mul_natCast hLgpos.le]
          congr 2; push_cast; ring
  have hlamE : (p.N ^ (2 * p.β)) ^ m = Layer.lamPow p m := by
    unfold Layer.lamPow
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  rw [hlamE]
  have harith := trow_O13_s_rc_2_aux_arith (B.nu κ p.N) p.N (Real.log p.N) (envScale p R j t) SE
    (Layer.lamPow p m) (Layer.lamPow p n) (Layer.lamPow p (m + n)) (L + bbar * B.sigma κ) Lb j CqM
    (p.gammaStar + K.CX + cα * (1 + |p.gauge Cg ^ 2|) + 1) Ahat ρ₀ cg cr |Cg| C l
    (p.N ^ (-1 + p.β)) (B.sigma κ) Kc KW eqM n hNpos hlog hνpos.le (henv j t ht) hSE0 (hlam0 _)
    hLr0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hCqM0 (by linarith) hcg0 hcr0 hl1
    (Real.rpow_nonneg hNpos.le _) hσ0 (hlam0 m) (hlam0 n) hKW0 hνσ hgs hρ₀b hSEle (hlamadd m n)
    hKc hC1 hC2 hC0
  refine le_trans (le_of_eq ?_) harith
  rw [ha1, ha2]

/-- Envelope time rows of the vorticity envelopes of the pieces up to `j` with sizes `ν l' W`. -/
private theorem trow_O12_aux_Eomega (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (p : Layer.LayerParams) (hβ : p.β = β)
    {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ)
    (hH : RecipeHyp p R K Nprev Cg) (C₀ L bbar Ahat : ℝ) (j n m M₀ : ℕ) (hMeq : p.M = M₀)
    (hAhat : Ahat = ((m + 2 * M₀ + 2 + 1 : ℕ) : ℝ) * |C₀|) (W : ℕ → ℕ → ℝ → ℝ)
    (hW : W = fun i' n' t ↦ Ahat * Real.log p.N ^ Ahat * (L + bbar * B.sigma κ) ^ n' *
      max (envScale p R i' t) 0 * Layer.lamPow p n')
    (hEnv : EnvTimeBoundUpToR p R (pieces Pr p R Nprev) (fun _ ↦ C₀) (L + bbar * B.sigma κ)
      j n (m + 2 * p.M + 3))
    (hrp : ∀ x : ℝ, 0 ≤ Real.log p.N ^ x) (hlog : 1 ≤ Real.log p.N)
    (henv : ∀ (i' : ℕ), ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i' t) (hνpos : 0 < B.nu κ p.N)
    (hLr0 : 0 ≤ L + bbar * B.sigma κ) (hlam0 : ∀ m', 0 ≤ Layer.lamPow p m')
    (hbr : ∀ (Z : ℕ → Layer.Pres2) (Cp : ℕ → ℝ) (Lr : ℝ) (i jtop imax : ℕ), 1 ≤ i →
      (∀ n, 0 ≤ Cp n) → 0 ≤ Lr →
      (∀ (l : ℕ) (q : Fin 2), Layer.EnvSmooth (Icc B.tIn B.τ) ((Z i).th.g l q) ∧
        Layer.EnvSmooth (Icc B.tIn B.τ) ((Z i).om.g l q)) →
      ∀ (ρ' : ℝ), ρ' < p.gammaStar * p.ell →
      (∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc B.tIn B.τ,
        tsupport ((Z i).th.g l q t) ⊆ Metric.closedBall 0 ρ' ∧
          tsupport ((Z i).om.g l q t) ⊆ Metric.closedBall 0 ρ') →
      (∀ n ≤ jtop, ∀ k ≤ imax, ∀ t ∈ Icc B.tIn B.τ, EnvTimeBoundAtR p R Z Cp Lr i n k t) →
      ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
        Layer.EnvTimeRows (Icc B.tIn B.τ) ((Z i).th.g l q) (p.gammaStar * p.ell)
          (fun n t ↦ (∑ k ∈ Finset.range (imax + 1), Cp (n + k)) *
            Real.log p.N ^ (∑ k ∈ Finset.range (imax + 1), Cp (n + k)) * Lr ^ n *
              envScale p R i t * Layer.lamPow p n)
          (p.N ^ (2 * p.β)) (p.N * l) jtop imax ∧
        Layer.EnvTimeRows (Icc B.tIn B.τ) ((Z i).om.g l q) (p.gammaStar * p.ell)
          (fun n t ↦ B.nu κ p.N * l * ((∑ k ∈ Finset.range (imax + 1), Cp (n + k)) *
            Real.log p.N ^ (∑ k ∈ Finset.range (imax + 1), Cp (n + k)) * Lr ^ n * envScale p R i t *
              Layer.lamPow p n))
          (p.N ^ (2 * p.β)) (p.N * l) jtop imax) :
    ∀ i', 1 ≤ i' → i' ≤ j → ∀ l' : ℕ, 1 ≤ l' → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i').om.g l' q) (p.gammaStar * p.ell)
        (fun n' t ↦ B.nu κ p.N * l' * W i' n' t) (p.N ^ (2 * p.β)) (p.N * l') n
          (m + 2 * p.M + 2) := by
  obtain ⟨ρ', hρ', hseed⟩ := seedSupp_closedBall_ring Pr p R K Nprev Cg hH
  have hsuppP := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH
  have hmonoC : ∀ (i' n' k' : ℕ), ∀ t ∈ Icc B.tIn B.τ,
      EnvTimeBoundAtR p R (pieces Pr p R Nprev) (fun _ ↦ C₀) (L + bbar * B.sigma κ) i' n' k' t →
      EnvTimeBoundAtR p R (pieces Pr p R Nprev) (fun _ ↦ |C₀|) (L + bbar * B.sigma κ)
        i' n' k' t := by
    intro i' n' k' t ht h l' q
    obtain ⟨h1, h2⟩ := h l' q
    have hkey : C₀ * Real.log p.N ^ C₀ ≤ |C₀| * Real.log p.N ^ |C₀| :=
      mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)) (hrp _)
        (abs_nonneg _)
    have hmul : C₀ * Real.log p.N ^ C₀ * (L + bbar * B.sigma κ) ^ n' * envScale p R i' t *
        Layer.lamPow p (k' + n') ≤
        |C₀| * Real.log p.N ^ |C₀| * (L + bbar * B.sigma κ) ^ n' * envScale p R i' t *
            Layer.lamPow p (k' + n') := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hkey (pow_nonneg hLr0 n')) (henv i' t ht)) (hlam0 (k' + n'))
      simpa [mul_assoc] using this
    exact ⟨h1.trans (ENNReal.ofReal_le_ofReal hmul),
      h2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hmul (mul_nonneg hνpos.le (Nat.cast_nonneg _))))⟩
  intro i' hi'1 hi'i l' hl' q
  have hB : ∀ n' ≤ n, ∀ k' ≤ m + 2 * p.M + 2, ∀ t ∈ Icc B.tIn B.τ,
      EnvTimeBoundAtR p R (pieces Pr p R Nprev) (fun _ ↦ |C₀|) (L + bbar * B.sigma κ) i' n' k' t :=
    fun n' hn' k' hk' t ht ↦ hmonoC i' n' k' t ht (hEnv i' hi'1 hi'i n' hn' k' (by omega) t ht)
  have hsm : ∀ (l : ℕ) (q : Fin 2),
      Layer.EnvSmooth (Icc B.tIn B.τ) ((pieces Pr p R Nprev i').th.g l q) ∧
      Layer.EnvSmooth (Icc B.tIn B.τ) ((pieces Pr p R Nprev i').om.g l q) := fun l q ↦
    ⟨(piece_jointSmooth_ring Pr β Cg p hβ R K Nprev hH i' hi'1 l q).1,
      (piece_jointSmooth_ring Pr β Cg p hβ R K Nprev hH i' hi'1 l q).2.1⟩
  have hsp : ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc B.tIn B.τ,
      tsupport ((pieces Pr p R Nprev i').th.g l q t) ⊆ Metric.closedBall 0 ρ' ∧
        tsupport ((pieces Pr p R Nprev i').om.g l q t) ⊆ Metric.closedBall 0 ρ' := fun l q t ht ↦
    ⟨((hsuppP t ht).1 i' hi'1 l q).1.trans (hseed t ht),
      ((hsuppP t ht).1 i' hi'1 l q).2.1.trans (hseed t ht)⟩
  have h := (hbr (pieces Pr p R Nprev) (fun _ ↦ |C₀|) (L + bbar * B.sigma κ) i' n
    (m + 2 * p.M + 2) hi'1 (fun _ ↦ abs_nonneg _) hLr0 hsm ρ' hρ' hsp hB l' hl' q).2
  refine Layer.timeRows_rowOm_quad_auxTmono h (fun n' _ t ht ↦ le_of_eq ?_) le_rfl
  simp only [hW, Finset.sum_const, Finset.card_range, max_eq_left (henv i' t ht)]
  rw [hAhat, ← hMeq]
  push_cast
  ring_nf

/-- The weights `λ ^ m = N ^ (2 β m)` are nonnegative, monotone in `m` and submultiplicative. -/
private theorem lamPow_nonneg_mono_mul (p : Layer.LayerParams) (hN1 : 1 ≤ p.N) :
    (∀ m', 0 ≤ Layer.lamPow p m') ∧
      (∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → Layer.lamPow p m₁ ≤ Layer.lamPow p m₂) ∧
      ∀ m₁ m₂ : ℕ, Layer.lamPow p m₁ * Layer.lamPow p m₂ ≤ Layer.lamPow p (m₁ + m₂) := by
  have hNpos : 0 < p.N := by linarith
  refine ⟨fun m' ↦ by unfold Layer.lamPow; positivity, fun m₁ m₂ h ↦ ?_, fun m₁ m₂ ↦ ?_⟩
  · unfold Layer.lamPow
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    have : (m₁ : ℝ) ≤ m₂ := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_left this (by have := p.β_pos; positivity)
  · unfold Layer.lamPow
    rw [← Real.rpow_add hNpos]
    refine le_of_eq ?_
    congr 1; push_cast; ring

/-- `ν / N ≤ σ` for the scales `ν = N √(κ / A)` and `σ = √(κ A)` of a background with `1 ≤ A`. -/
private theorem nu_div_le_sigma {κ : ℝ} (B : NodeBackground g) {N : ℝ} (hN : 0 < N) (hκ : 0 < κ)
    (hA : 1 ≤ B.Aflat) : B.nu κ N / N ≤ B.sigma κ := by
  have e : N * Real.sqrt (κ / B.Aflat) / N = Real.sqrt (κ / B.Aflat) := by field_simp
  rw [show B.nu κ N = N * Real.sqrt (κ / B.Aflat) from rfl, e,
    show B.sigma κ = Real.sqrt (κ * B.Aflat) from rfl]
  exact Real.sqrt_le_sqrt ((div_le_self hκ.le hA).trans (le_mul_of_one_le_right hκ.le hA))

/-- The centre derivatives are bounded by `(c (L + P²)) ^ n'` from the background time data. -/
private theorem norm_iteratedDerivWithin_xc_le {κ : ℝ} {p : Layer.LayerParams}
    {B : NodeBackground g} {K : Layer.S4Const} {n : ℕ} {L c : ℝ}
    (hBT : BgTimeDataRing κ p B K n L) (hPL : K.P ≤ L) (hL0 : 0 ≤ L) (hc : 1 ≤ c) (n' : ℕ)
    (h1 : 1 ≤ n') (h2 : n' ≤ n) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    ‖iteratedDerivWithin n' B.xc (Icc B.tIn B.τ) t‖ ≤ 1 * (c * (L + K.P ^ 2)) ^ n' := by
  have hΘL : L ≤ c * (L + K.P ^ 2) :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (le_mul_of_one_le_left (by positivity) hc)
  have h := hBT.dtXc (n' - 1) (by omega) t ht
  rw [Nat.sub_add_cancel h1] at h
  calc ‖iteratedDerivWithin n' B.xc (Icc B.tIn B.τ) t‖ ≤ K.P * L ^ (n' - 1) := h
    _ ≤ L * L ^ (n' - 1) := mul_le_mul_of_nonneg_right hPL (pow_nonneg hL0 _)
    _ = L ^ n' := by rw [← pow_succ', Nat.sub_add_cancel h1]
    _ ≤ (c * (L + K.P ^ 2)) ^ n' := pow_le_pow_left₀ hL0 hΘL _
    _ = 1 * (c * (L + K.P ^ 2)) ^ n' := (one_mul _).symm

/-- Time row O12: given time-dependent envelope bounds on the pieces up to `j` at order
`m + 2 M + 3`, the `n`-th time derivative of the quadratic vorticity source of piece `j` satisfies
the vorticity time row with exponent `-1 + 3β`. -/
theorem trow_O12 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m n j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → Nprev ≤ L → n ≤ jt →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      j ≤ p.M →
      EnvTimeBoundUpToR p R (pieces Pr p R Nprev) (fun _ ↦ C₀) (L + bbar * B.sigma κ) j n
        (m + 2 * p.M + 3) →
      TimeRowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C
        (L + bbar * B.sigma κ) j n m .O12 (-1 + 3 * p.β) := by
  by_cases hβ0 : 0 < β
  swap
  · refine ⟨0, fun m n j _ C₀ ↦ ⟨0, fun p hβ ↦ absurd (hβ ▸ p.β_pos) hβ0⟩⟩
  obtain ⟨cα, hcα1, Nα, hNα⟩ := timeRows_phaseFactors_ring g β Cg
  obtain ⟨Nb, hbr⟩ := envTimeRows_of_envTimeBound_ring g β Cg
  obtain ⟨Nμ, hNμ⟩ := Layer.polylog_absorb 1 |Cg| (2 * β) (by positivity)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  refine ⟨max Nα (max Nb Nμ), fun m n j hj C₀ ↦ ?_⟩
  obtain ⟨Lb, hLb⟩ : ∃ Lb : ℕ, Lb = 2 ^ j := ⟨_, rfl⟩
  choose Cq hCq0 eq hq using fun Mt ↦ timeRows_quad_pres_ring g n m Mt Lb
  obtain ⟨Ahat, hAhat⟩ : ∃ Ahat : ℝ, Ahat = ((m + 2 * M₀ + 2 + 1 : ℕ) : ℝ) * |C₀| := ⟨_, rfl⟩
  have hAhat0 : 0 ≤ Ahat := by rw [hAhat]; positivity
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 2 * Cq M₀ * ((Lb : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) ^ 2 * Lb *
      Ahat ^ 2 := ⟨_, rfl⟩
  obtain ⟨cg, hcg⟩ : ∃ cg : ℝ, cg = 3 + 2 * cα := ⟨_, rfl⟩
  obtain ⟨cr, hcr⟩ : ∃ cr : ℝ, cr = 2 * Layer.rowG cα (n + 1) := ⟨_, rfl⟩
  have hcg0 : 0 ≤ cg := by rw [hcg]; linarith
  have hrowG1 : 1 ≤ Layer.rowG cα (n + 1) := by unfold Layer.rowG; exact one_le_pow₀ hcα1
  have hcr0 : 0 ≤ cr := by rw [hcr]; linarith
  have hKc0 : 0 ≤ Kc := by rw [hKc]; have := hCq0 M₀; positivity
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ,
      C = Kc * cg ^ (eq M₀) * cr ^ n * 64 * j +
        (2 * |Cg| * (eq M₀) + 3 * |Cg| * n + 2 * Ahat) + 1 := ⟨_, rfl⟩
  have hCpos1 : 0 ≤ Kc * cg ^ (eq M₀) * cr ^ n * 64 * j := by positivity
  have hCpos2 : 0 ≤ 2 * |Cg| * (eq M₀) + 3 * |Cg| * n + 2 * Ahat := by positivity
  have hC0 : 0 ≤ C := by rw [hCdef]; positivity
  have hC1 : Kc * cg ^ (eq M₀) * cr ^ n * 64 * j ≤ C := by rw [hCdef]; linarith
  have hC2 : 2 * |Cg| * (eq M₀) + 3 * |Cg| * n + 2 * Ahat ≤ C := by rw [hCdef]; linarith
  refine ⟨C, ?_⟩
  intro p hβ hN κ B R K Nprev hH hA jt L hBT hNL hnj bbar hbbar hrows hjM hEnv
  have hNα' : Nα ≤ p.N := le_trans (le_max_left _ _) hN
  have hNb' : Nb ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNμ' : Nμ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hG := hH.gauge
  obtain ⟨hNpos, hlog, hgpos, hg1⟩ := Layer.gauge_basic_bounds p hG
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold Layer.LayerParams.M; rw [hβ]
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hP1 : 1 ≤ K.P := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := by linarith
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hLr1 : 1 ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar hσ0; linarith
  have hLr0 : 0 ≤ L + bbar * B.sigma κ := by linarith
  have hLLr : L ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar hσ0; linarith
  obtain ⟨hk0, hk1, hk2⟩ := hG.kappa
  obtain ⟨hA1, hA2⟩ := hG.Aflat
  have hν : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  have hνpos : 0 < B.nu κ p.N := by cas
  have hνσ : B.nu κ p.N / p.N ≤ B.sigma κ := nu_div_le_sigma B hNpos hk0 hA1
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : ∀ (i' : ℕ), ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i' t := fun i' t ht ↦ by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hLgpos : 0 < Real.log p.N := by linarith
  have hrp : ∀ x : ℝ, 0 ≤ Real.log p.N ^ x := fun x ↦ Real.rpow_nonneg hLgpos.le x
  have hgauge : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hgabs : p.gauge Cg ≤ Real.log p.N ^ |Cg| := by
    rw [hgauge]; exact Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
  obtain ⟨hlam0, hlam, hlamadd⟩ := lamPow_nonneg_mono_mul p hN1
  have hsrc : Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O12 =
      Def46r.FtO_quad B R p.N (pieceFam Pr p R Nprev j) j := rfl
  unfold TimeRowHoldsOmega
  intro l s
  rw [hsrc]
  unfold trowRhsOm
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    have hz : (Def46r.FtO_quad B R p.N (pieceFam Pr p R Nprev j) j).g 0 s = fun _ _ ↦ (0 : ℝ) := by
      rfl
    rw [hz]
    exact ⟨contDiffOn_const, fun t _ ↦ Layer.timeRows_neg_Ppos_aux_zero _ _ _ _ _⟩
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hlpos
  set Z := pieceFam Pr p R Nprev j with hZdef
  have hcoef : (Def46r.FtO_quad B R p.N Z j).g l s = (Def46r.quadO B R p.N Z j).g l s := by
    funext t x
    change (if l = 0 then (0 : ℝ) else (Def46r.quadO B R p.N Z j).g l s t x) = _
    rw [ite_eq_right hlpos.ne']
  rw [hcoef]
  have hPh : ∀ t ∈ Icc B.tIn B.τ,
      PhaseRegimeRing g (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) :=
    fun t ht ↦ hH.phase t ht
  have hℓ1 : p.gammaStar * p.ell ≤ 1 :=
    (hPh B.tIn (left_mem_Icc.2 hab.le)).ℓ'_le.trans (min_le_left _ _)
  have hBTn : BgTimeDataRing κ p B K n L := bgTimeDataRing_mono hBT hnj
  have hPT' := hNα p hβ hNα' R K Nprev hH hA n L hBTn (p.gauge Cg ^ 2)
      (Xt_le_gauge_ring g Cg p R K Nprev hH) hL1
  have hPT : Layer.PhaseTimeRows (Icc B.tIn B.τ) R.X (2 * (p.gammaStar * p.ell)) n
      (cα * (1 + |p.gauge Cg ^ 2|)) K.P
      (Layer.rowG cα (n + 1) * (L + K.P ^ 2)) :=
    ⟨hPT'.1, hPT'.2.1, hPT'.2.2.1, hPT'.2.2.2.1, fun n' h1 h2 ↦
      hPT'.2.2.2.2 n' h1 (h2.trans (Nat.le_succ n))⟩
  have hNμp : Real.log p.N ^ |Cg| ≤ p.N ^ (2 * p.β) := by
    simpa only [one_mul, hβ] using hNμ p.N hNμ'
  have hμ : K.P ≤ p.N ^ (2 * p.β) := hG.P.trans (hgabs.trans hNμp)
  have hr0 : g.r₀⁻¹ ≤ p.N ^ (2 * p.β) := hH.r0_gauge.2.trans (hgabs.trans hNμp)
  have hok : ∀ t ∈ Icc B.tIn B.τ, g.NodeOK (B.xc t) := fun t ht ↦ hwf.node_ok t ht
  have hxcr := norm_iteratedDerivWithin_xc_le hBTn hPL hL0 hrowG1
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ → ℝ → ℝ, W = fun i' n' t ↦
      Ahat * Real.log p.N ^ Ahat * (L + bbar * B.sigma κ) ^ n' * max (envScale p R i' t) 0 *
        Layer.lamPow p n' := ⟨_, rfl⟩
  have hW0 : ∀ i' n' t, 0 ≤ W i' n' t := fun i' n' t ↦ by
    have := hrp Ahat; have := hlam0 n'; have : 0 ≤ max (envScale p R i' t) 0 := le_max_right _ _
    rw [hW]; positivity
  have hEω := trow_O12_aux_Eomega g Pr β Cg p hβ R K Nprev hH C₀ L bbar Ahat j n m M₀ hMeq hAhat W
      hW hEnv hrp hlog
    henv hνpos hLr0 hlam0 (hbr p hβ hNb' R K Nprev hH hA)
  have hcore := trow_O12_aux_core Pr p R K Nprev n m j hj hab (Cq p.M) (hCq0 p.M) (eq p.M)
      Lb hLb (hq p.M)
    hPh hPT hok hBT.smoothXc le_rfl hxcr hN1 hμ hr0 hνpos.le W hW0 hEω l s
  refine ⟨hcore.1, fun t ht ↦ ?_⟩
  refine (hcore.2 n le_rfl t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp : Layer.lamPow p (m + 1 + n) * p.N ^ (-1 + p.β) =
      Layer.lamPow p (m + n) * p.N ^ (-1 + 3 * p.β) := by
    unfold Layer.lamPow
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1; push_cast; ring
  refine le_of_eq_of_le (by ring) ((quad_phaseConv2_le_trowRhs p R K Nprev Cg hG hA (m + 1) n j l
    (eq p.M) Lb t ht L bbar cα Ahat (Cq p.M) C Kc 1 cg cr W hW hW0 hNpos hN1 hlog hLgpos hgpos hg1
    hgabs hrp hP1 hL1 hLLr hLr0 hLr1 hσ0 hνpos hνσ hth henv hlam0 hlam hlamadd (hPh t ht).one_le_γ
    (hPh t ht).CX_pos hcα1 hrowG1 (hCq0 p.M) hAhat0 hcg hcg0 hcr hcr0 (by rw [hKc, hMeq])
    zero_le_one hC0 (by rw [mul_one, hMeq]; exact hC1) (by rw [hMeq]; exact hC2) hl1).trans_eq ?_)
  linear_combination B.nu κ p.N * l * (C * Real.log p.N ^ C * B.sigma κ *
    (L + bbar * B.sigma κ) ^ n * envScale p R j t) * hexp

/-- A finite sum of functions supported in `T` is supported in `T`. -/
private theorem trow_O13_s_rc_2_aux_tsuppSum (u : ℕ → R2 → ℝ) (T : Set R2) :
    ∀ M : ℕ, (∀ i < M, tsupport (u i) ⊆ T) →
    tsupport (fun x ↦ ∑ i ∈ Finset.range M, u i x) ⊆ T := by
  intro M
  induction M with
  | zero =>
      intro _
      have : (fun x : R2 ↦ ∑ i ∈ Finset.range 0, u i x) = fun _ ↦ 0 := by funext _; simp
      rw [this]; intro x hx; exfalso; simp [tsupport] at hx
  | succ M ih =>
      intro h
      have e : (fun x : R2 ↦ ∑ i ∈ Finset.range (M + 1), u i x) =
          (fun x ↦ ∑ i ∈ Finset.range M, u i x) + u M := by
        funext x; simp [Finset.sum_range_succ]
      rw [e]
      exact (tsupport_add _ _).trans
          (Set.union_subset (ih fun i hi ↦ h i (by omega)) (h M (by omega)))

/-- Envelope time rows of a product `w g` with a smooth factor `w` whose time rows are `Ka La ^ n`.
-/
private theorem trow_O13_s_rc_2_aux_TEsmul {a b : ℝ} (hab : a < b) {g w : ℝ → R2 → ℝ}
    {ℓ' lam Nl Ka La : ℝ}
    {G : ℕ → ℝ → ℝ} {jm imax : ℕ}
    (hg : Layer.EnvTimeRows (Icc a b) g ℓ' G lam Nl jm imax) (hw : Layer.EnvSmooth (Icc a b) w)
    (hKa : 0 ≤ Ka) (hLa : 1 ≤ La)
    (hwb : ∀ n' ≤ jm, ∀ t ∈ Icc a b, ∀ v : List (Fin 2), v.length ≤ imax →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n' (fun s ↦ w s x) (Icc a b) t) y| ≤
          Ka * La ^ n')
    (hGmono : ∀ n ≤ jm, ∀ i ≤ n, ∀ t ∈ Icc a b, La ^ i * G (n - i) t ≤ G n t) :
    Layer.EnvTimeRows (Icc a b) (fun s x ↦ w s x * g s x) ℓ'
      (fun n t ↦ (2 ^ imax * 2 ^ jm * ((jm : ℝ) + 1) * Ka) * G n t) lam Nl jm imax := by
  obtain ⟨hgs, hlam1, hlamNl, hlamℓ, hG0, hsupp, hrows⟩ := Layer.timeRows_parA_aux_grows hab hg
  have hlam0 : 0 ≤ lam := by linarith
  have hℓ : 0 < ℓ' := by nlinarith
  have hUq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hws : Layer.EnvSmooth (Icc a b) (fun s x ↦ w s x * g s x) := hw.mul hgs
  refine ⟨hws, fun n hn t ht ↦ ?_⟩
  have hLeib : (fun x ↦ iteratedDerivWithin n (fun s ↦ w s x * g s x) (Icc a b) t) =
      fun x ↦ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ w s x) (Icc a b) t * iteratedDerivWithin (n - i)
          (fun s ↦ g s x) (Icc a b) t) := by
    funext x
    have hfx : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ w s x) (Icc a b) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab w hw x) t ht).of_le (by exact_mod_cast le_top)
    have hgx : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ g s x) (Icc a b) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab g hgs x) t ht).of_le (by exact_mod_cast le_top)
    have hmul := iteratedDerivWithin_mul ht hUq hfx hgx
    have hfg : (fun s ↦ w s x * g s x) = (fun s ↦ w s x) * (fun s ↦ g s x) := rfl
    rw [hfg, hmul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsup : tsupport (fun x ↦ iteratedDerivWithin n (fun s ↦ w s x * g s x) (Icc a b) t) ⊆
      Metric.ball (0 : R2) ℓ' := by
    rw [hLeib]
    refine trow_O13_s_rc_2_aux_tsuppSum _ _ (n + 1) fun i hi ↦ ?_
    have e : (fun x ↦ (n.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ w s x) (Icc a b) t * iteratedDerivWithin (n - i)
          (fun s ↦ g s x) (Icc a b) t)) =
        fun x ↦ ((n.choose i : ℝ) * iteratedDerivWithin i (fun s ↦ w s x) (Icc a b) t) *
          iteratedDerivWithin (n - i) (fun s ↦ g s x) (Icc a b) t := by funext x; ring
    rw [e]
    exact (tsupport_mul_subset_right (f := fun x ↦
        (n.choose i : ℝ) * iteratedDerivWithin i (fun s ↦ w s x) (Icc a b) t)
      (g := fun x ↦ iteratedDerivWithin (n - i) (fun s ↦ g s x) (Icc a b) t)).trans (hsupp (n - i)
        (by omega) t ht)
  have hball : ∀ v : List (Fin 2), v.length ≤ imax → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin n (fun s ↦ w s x * g s x) (Icc a b) t) y| ≤
        2 ^ v.length * (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (Ka * La ^ i) * G (n - i) t) * lam ^ v.length :=
    Layer.timeRows_quad_pres_aux_leib2 hab Metric.isOpen_ball w g hw hgs n imax
          (fun i ↦ Ka * La ^ i)
          (fun i ↦ G i t) lam
      t ht
      (fun n' hn' v hv y hy ↦ (hwb n' (hn'.trans hn) t ht v hv y hy).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlam1)))
      (fun n' hn' v hv y _ ↦ hrows n' (hn'.trans hn) t ht v hv y)
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (Ka * La ^ i) * G (n - i) t :=
    Finset.sum_nonneg fun i _ ↦ by
      have := hG0 (n - i) (by omega) t ht; positivity
  have hST := Layer.timeRows_quad_pres_aux_chooseSum n (fun i ↦ Ka * La ^ i)
      (fun i ↦ G (n - i) t) (Ka * G n t)
    (fun i hi ↦ ⟨by have := hG0 (n - i) (by omega) t ht; positivity, by
      have h1 := hGmono n hn i hi t ht
      calc Ka * La ^ i * G (n - i) t = Ka * (La ^ i * G (n - i) t) := by ring
        _ ≤ Ka * G n t := mul_le_mul_of_nonneg_left h1 hKa⟩)
  have hGn := hG0 n hn t ht
  set Gn : ℝ := (2 ^ imax * 2 ^ jm * ((jm : ℝ) + 1) * Ka) * G n t with hGn'
  have hGn0 : 0 ≤ Gn := by positivity
  refine ⟨Layer.timeRows_mul_fun_aux_xsmooth hab _ hws n t ht, hsup, hGn0, hlam1, hlamNl,
      hlamℓ, fun i hi ↦ ?_⟩
  refine Analysis.cnorm_le_of_forall_le fun v hv y ↦ ?_
  have hball' : ∀ v : List (Fin 2), v.length ≤ i → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦ w s x * g s x) (Icc a b) t)
          y| ≤ Gn * lam ^ i := by
    intro v' hv' y' hy'
    have h2v' : (2 : ℝ) ^ v'.length ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) (hv'.trans hi)
    have hlv' : lam ^ v'.length ≤ lam ^ i := pow_le_pow_right₀ hlam1 hv'
    refine (hball v' (hv'.trans hi) y' hy').trans ?_
    calc 2 ^ v'.length * (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (Ka * La ^ i) * G (n - i) t) * lam ^ v'.length
        ≤ 2 ^ imax * (2 ^ n * ((n : ℝ) + 1) * (Ka * G n t)) * lam ^ i :=
          mul_le_mul (mul_le_mul h2v' hST hS0 (by positivity)) hlv' (pow_nonneg hlam0 _)
            (by positivity)
      _ ≤ 2 ^ imax * (2 ^ jm * ((jm : ℝ) + 1) * (Ka * G n t)) * lam ^ i := by
          gcongr
          · norm_num
      _ = Gn * lam ^ i := by rw [hGn']; ring
  exact Layer.timeRows_structure_aux_glob (by positivity) hℓ
      (hsup.trans Metric.ball_subset_closedBall) hball' v hv y

/-- Core bound of row O13 through the two-family convolutions of the envelope rows. -/
private theorem trow_O13_s_rc_2_aux_core (Pr : Layer.Profiles) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (p : Layer.LayerParams)
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ) (jm m j : ℕ) (hj : 1 ≤ j)
    (hab : B.tIn < B.τ)
    (Cq : ℝ) (hCq0 : 0 ≤ Cq) (eq : ℕ) (Lb : ℕ) (hLb : Lb = 2 ^ j)
    (hq : ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, g.NodeOK (xc t)) →
      ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (Xt : ℝ → R2 → ℝ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing g (Xt t) p.M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) Xt (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (P Q : Analysis.Pres) (G1 G2 : ℕ → ℝ → ℝ) (lam : ℝ),
      (∀ i t, 0 ≤ G1 i t) → (∀ i t, 0 ≤ G2 i t) → μ ≤ lam → g.r₀⁻¹ ≤ lam → P.L ≤ Lb → Q.L ≤ Lb →
      (∀ (s : Fin 2) (t : ℝ), P.g 0 s t = fun _ ↦ 0) →
      (∀ (s : Fin 2) (t : ℝ), Q.g 0 s t = fun _ ↦ 0) →
      (∀ l : ℕ, 1 ≤ l → l ≤ P.L → ∀ s : Fin 2,
          Layer.EnvTimeRows (Icc a b) (P.g l s) ℓ' (fun i t ↦ G1 i t * l) lam (N * l) jm
            (m + 2 * p.M + 2)) →
      (∀ l : ℕ, 1 ≤ l → l ≤ Q.L → ∀ s : Fin 2,
          Layer.EnvTimeRows (Icc a b) (Q.g l s) ℓ' G2 lam (N * l) jm (m + 2 * p.M + 2)) →
      ∀ (l : ℕ) (s : Fin 2),
        Layer.EnvSmooth (Icc a b) ((Analysis.Pres.mul (vMpres g xc p.M Xt N P 1) Q).g l s) ∧
        ∀ n ≤ jm, ∀ t ∈ Icc a b,
          Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s' ↦
            (Analysis.Pres.mul (vMpres g xc p.M Xt N P 1) Q).g l s s' x) (Icc a b) t) ≤
            ENNReal.ofReal (Cq * (γ + CX + Ξ₀ + Ξc) ^ eq *
              (Layer.phaseConv2 G1 G2 (μ * Θ) n t * ((Lb : ℝ) + 1) ^ 3 / N * lam ^ m)))
    {ℓ' lam Ξ₀ μ Θ Ξc : ℝ} (hPh : ∀ t ∈ Icc B.tIn B.τ,
      PhaseRegimeRing g (R.X t) p.M p.gammaStar K.CX ℓ')
    (hPT : Layer.PhaseTimeRows (Icc B.tIn B.τ) R.X (2 * ℓ') jm Ξ₀ μ Θ)
    (hok : ∀ t ∈ Icc B.tIn B.τ, g.NodeOK (B.xc t))
    (hxc : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ)) (hΞc : 1 ≤ Ξc)
    (hxcr : ∀ n, 1 ≤ n → n ≤ jm → ∀ t ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin n B.xc (Icc B.tIn B.τ) t‖ ≤ Ξc * Θ ^ n)
    (hN1 : 1 ≤ p.N) (hμ : μ ≤ lam) (hr0 : g.r₀⁻¹ ≤ lam)
    (hν0 : 0 ≤ B.nu κ p.N)
    (aW : ℝ → R2 → ℝ) (haW : Layer.EnvSmooth (Icc B.tIn B.τ) aW) (Ka La : ℝ)
    (hKa : 0 ≤ Ka) (hLa : 1 ≤ La)
    (haWb : ∀ n' ≤ jm, ∀ t ∈ Icc B.tIn B.τ, ∀ v : List (Fin 2), v.length ≤ m + 2 * p.M + 2 →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n' (fun s ↦ aW s x) (Icc B.tIn B.τ) t)
          y| ≤ Ka * La ^ n')
    (W : ℕ → ℕ → ℝ → ℝ) (hW0 : ∀ i n t, 0 ≤ W i n t)
    (hWmono : ∀ i, ∀ n ≤ jm, ∀ i' ≤ n, ∀ t ∈ Icc B.tIn B.τ, La ^ i' * W i (n - i') t ≤ W i n t)
    (hEω : ∀ i, 1 ≤ i → i ≤ j → ∀ l' : ℕ, 1 ≤ l' → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i).om.g l' q) ℓ' (fun n t ↦
          B.nu κ p.N * l' * W i n t) lam
        (p.N * l') jm (m + 2 * p.M + 2))
    (l : ℕ) (s : Fin 2) :
    Layer.EnvSmooth (Icc B.tIn B.τ) ((Analysis.Pres.add
        (Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1)
          (Analysis.Pres.smulFun aW (Layer.omToTrig (sumTo (pieceFam Pr p R Nprev j) j).om)))
        (Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N
          (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om 1)
          (Analysis.Pres.smulFun aW (Layer.omToTrig (pieceFam Pr p R Nprev j j).om)))).g l s) ∧
    ∀ n ≤ jm, ∀ t ∈ Icc B.tIn B.τ,
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s' ↦ (Analysis.Pres.add
        (Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1)
          (Analysis.Pres.smulFun aW (Layer.omToTrig (sumTo (pieceFam Pr p R Nprev j) j).om)))
        (Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N
          (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om 1)
          (Analysis.Pres.smulFun aW (Layer.omToTrig (pieceFam Pr p R Nprev j j).om)))).g l s
            s' x) (Icc
            B.tIn B.τ) t) ≤
        ENNReal.ofReal (Cq * (p.gammaStar + K.CX + Ξ₀ + Ξc) ^ eq *
          (((Lb : ℝ) + 1) ^ 3 / p.N * lam ^ m) *
          (2 ^ (m + 2 * p.M + 2) * 2 ^ jm * ((jm : ℝ) + 1) * Ka) *
          (Layer.phaseConv2 (fun n t ↦ B.nu κ p.N * W j n t)
              (fun n t ↦ ∑ i ∈ Finset.range j, B.nu κ p.N * Lb * W (i + 1) n t) (μ * Θ) n t +
           Layer.phaseConv2 (fun n t ↦ ∑ i ∈ Finset.range (j - 1), B.nu κ p.N * W (i + 1) n t)
              (fun n t ↦ B.nu κ p.N * Lb * W j n t) (μ * Θ) n t)) := by
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  set Z := pieceFam Pr p R Nprev j
  have hZj : Z j = piece Pr p R Nprev j := (pjw_s_pot_6_auxdStable Pr p R Nprev j j).1 le_rfl
  have hZi : ∀ i, i ≤ j → Z i = piece Pr p R Nprev i :=
    fun i hi ↦ (pjw_s_pot_6_auxdStable Pr p R Nprev j i).1 hi
  have hZz : ∀ i, j < i → Z i = Layer.Pres2.zero :=
    fun i hi ↦ (pjw_s_pot_6_auxdStable Pr p R Nprev j i).2 hi
  set ν := B.nu κ p.N
  set KW : ℝ := 2 ^ (m + 2 * p.M + 2) * 2 ^ jm * ((jm : ℝ) + 1) * Ka with hKW
  have hKW0 : 0 ≤ KW := by positivity
  set T1 := Layer.omToTrig (sumTo Z j).om
  set T2 := Layer.omToTrig (Z j).om
  set D1 := Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N (Z j).om 1) (Analysis.Pres.smulFun aW T1)
  set D2 := Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N (sumTo Z (j - 1)).om 1)
      (Analysis.Pres.smulFun aW T2)
  have hquad : (Analysis.Pres.add D1 D2).g l s = fun t x ↦ D1.coef l s t x + D2.coef l s t x := rfl
  have hRef : ∀ l' : ℕ, 1 ≤ l' →
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev j).om.g l' 0) ℓ'
      (fun n t ↦ ν * l' * W j n t) lam (p.N * l') jm (m + 2 * p.M + 2) :=
        fun l' hl' ↦ hEω j hj le_rfl l' hl' 0
  have hbandsF : ∀ i, (Z (i + 1)).th.L ≤ 2 ^ (i + 1) ∧ (Z (i + 1)).om.L ≤ 2 ^ (i + 1) := by
    intro i
    by_cases hi : i + 1 ≤ j
    · rw [hZi (i + 1) hi]
      obtain ⟨h1, h2, -⟩ := piece_bands_ring Pr p R Nprev (i + 1) (by omega)
      exact ⟨h1, h2⟩
    · rw [hZz (i + 1) (by omega)]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hLP1 : (Z j).om.L ≤ Lb := by rw [hZj, hLb]; exact (piece_bands_ring Pr p R Nprev j hj).2.1
  have hLS : ∀ n, n ≤ j → (sumTo Z n).om.L ≤ Lb := by
    intro n hn
    exact (Layer.piece_bands_auxLsum hbandsF n).2.trans
        (by rw [hLb]; exact Nat.pow_le_pow_right (by norm_num) hn)
  have hB0piece : ∀ i (q : Fin 2) (t : ℝ), (Z (i + 1)).om.g 0 q t = fun _ ↦ 0 := by
    intro i q t
    by_cases hi : i + 1 ≤ j
    · rw [hZi (i + 1) hi]; exact (piece_bands_ring Pr p R Nprev (i + 1) (by omega)).2.2.2.2.2.1 q t
    · rw [hZz (i + 1) (by omega)]; rfl
  have hB0j : ∀ (q : Fin 2) (t : ℝ), (Z j).om.g 0 q t = fun _ ↦ 0 := by
    intro q t; rw [hZj]; exact (piece_bands_ring Pr p R Nprev j hj).2.2.2.2.2.1 q t
  have hB0S : ∀ n (q : Fin 2) (t : ℝ), (sumTo Z n).om.g 0 q t = fun _ ↦ 0 :=
    fun n q t ↦ Layer.pres2_sum_om_harmonic_zero (fun i ↦ Z (i + 1)) t
      (fun i s ↦ hB0piece i s t) n q
  have hB0T : ∀ (S : Analysis.Pres), (∀ (q : Fin 2) (t : ℝ), S.g 0 q t = fun _ ↦ 0) →
      ∀ (q : Fin 2) (t : ℝ), (Analysis.Pres.smulFun aW (Layer.omToTrig S)).g 0 q t = fun _ ↦ 0 := by
    intro S h q t
    funext x
    change aW t x * (Layer.omToTrig S).g 0 q t x = 0
    by_cases hq0 : q = 0
    · simp [Layer.omToTrig, hq0, congrFun (h 1 t) x]
    · simp [Layer.omToTrig, hq0, congrFun (h 0 t) x]
  have hEF : ∀ i (l' : ℕ), 1 ≤ l' → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((Z (i + 1)).om.g l' q) ℓ' (fun n t ↦
        ν * l' * W (i + 1) n t)
        lam (p.N * l') jm
        (m + 2 * p.M + 2) := by
    intro i l' hl' q
    by_cases hi : i + 1 ≤ j
    · rw [hZi (i + 1) hi]; exact hEω (i + 1) (by omega) hi l' hl' q
    · rw [hZz (i + 1) (by omega)]
      exact Layer.timeRows_rowOm_quad_auxTmono (Layer.timeRows_rowOm_quad_auxTzero (hRef l' hl'))
        (fun n _ t _ ↦ by have := hW0 (i + 1) n t; positivity) le_rfl
  have hsm : ∀ (S : Analysis.Pres) (l' : ℕ) (q : Fin 2) (G : ℕ → ℝ → ℝ),
      Layer.EnvTimeRows (Icc B.tIn B.τ) (S.g l' q) ℓ' G lam (p.N * l') jm (m + 2 * p.M + 2) →
      (∀ n ≤ jm, ∀ i' ≤ n, ∀ t ∈ Icc B.tIn B.τ, La ^ i' * G (n - i') t ≤ G n t) →
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((Analysis.Pres.smulFun aW S).g l' q) ℓ'
        (fun n t ↦ KW * G n t)
        lam (p.N * l') jm
        (m + 2 * p.M + 2) := by
    intro S l' q G h hmono
    have h1 := trow_O13_s_rc_2_aux_TEsmul hab h haW hKa hLa haWb hmono
    exact Layer.timeRows_rowOm_quad_auxTmono h1 (fun n _ t _ ↦ le_of_eq (by rw [hKW])) le_rfl
  have hP1 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (Z j).om.L → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((Z j).om.g l' q) ℓ' (fun n t ↦ ν * W j n t * l')
        lam (p.N * l') jm
        (m + 2 * p.M + 2) := by
    intro l' hl' _ q
    rw [hZj]
    exact Layer.timeRows_rowOm_quad_auxTmono (hEω j hj le_rfl l' hl' q)
        (fun n _ t _ ↦ le_of_eq (by ring)) le_rfl
  have hQ1 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (Analysis.Pres.smulFun aW T1).L → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((Analysis.Pres.smulFun aW T1).g l' q) ℓ'
        (fun n t ↦ KW * ∑ i ∈ Finset.range j, ν * Lb * W (i + 1) n t) lam (p.N * l') jm
          (m + 2 * p.M + 2) := by
    intro l' hl' hl'L q
    have hl'Lb : (l' : ℝ) ≤ Lb := by exact_mod_cast (le_trans hl'L (hLS j le_rfl))
    refine hsm T1 l' q _ (Layer.timeRows_rowOm_quad_auxTomTrig _ l' (fun q' ↦ ?_) q)
        (fun n hn i' hi' t ht ↦ ?_)
    · have hsum := Layer.timeRows_rowOm_quad_auxTsum hab (fun i ↦ Z (i + 1)) l' q'
          (fun i ↦ fun n t ↦
          ν * l' * W (i + 1) n t)
        (hRef l' hl') (fun i ↦ hEF i l' hl' q') j
      refine Layer.timeRows_rowOm_quad_auxTmono hsum (fun n _ t _ ↦
          Finset.sum_le_sum fun i _ ↦ ?_) le_rfl
      have := hW0 (i + 1) n t
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl'Lb hν0) this
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ (mul_left_comm _ _ _).trans_le
        (mul_le_mul_of_nonneg_left (hWmono (i + 1) n hn i' hi' t ht) (by positivity))
  have hP2 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (sumTo Z (j - 1)).om.L → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((sumTo Z (j - 1)).om.g l' q) ℓ'
        (fun n t ↦ (∑ i ∈ Finset.range (j - 1), ν * W (i + 1) n t) * l') lam (p.N * l') jm
          (m + 2 * p.M + 2) := by
    intro l' hl' _ q
    have hsum := Layer.timeRows_rowOm_quad_auxTsum hab (fun i ↦ Z (i + 1)) l' q (fun i ↦ fun n t ↦
        ν * l' * W (i + 1) n t)
      (hRef l' hl') (fun i ↦ hEF i l' hl' q) (j - 1)
    refine Layer.timeRows_rowOm_quad_auxTmono hsum (fun n _ t _ ↦ le_of_eq ?_) le_rfl
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hQ2 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (Analysis.Pres.smulFun aW T2).L → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((Analysis.Pres.smulFun aW T2).g l' q) ℓ' (fun n t ↦
        KW * (ν * Lb * W j n t)) lam
        (p.N * l') jm (m + 2 * p.M + 2) := by
    intro l' hl' hl'L q
    have hl'Lb : (l' : ℝ) ≤ Lb := by exact_mod_cast (le_trans hl'L hLP1)
    refine hsm T2 l' q _ (Layer.timeRows_rowOm_quad_auxTomTrig _ l' (fun q' ↦ ?_) q)
        (fun n hn i' hi' t ht ↦ ?_)
    · rw [hZj]
      refine Layer.timeRows_rowOm_quad_auxTmono (hEω j hj le_rfl l' hl' q')
          (fun n _ t _ ↦ ?_) le_rfl
      have := hW0 j n t
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl'Lb hν0) this
    · exact (mul_left_comm _ _ _).trans_le
        (mul_le_mul_of_nonneg_left (hWmono j n hn i' hi' t ht) (by positivity))
  have hG1 : ∀ n t, 0 ≤ ν * W j n t := fun n t ↦ mul_nonneg hν0 (hW0 j n t)
  have hG2s : ∀ n t, 0 ≤ ∑ i ∈ Finset.range j, ν * Lb * W (i + 1) n t :=
    fun n t ↦ Finset.sum_nonneg fun i _ ↦ by have := hW0 (i + 1) n t; positivity
  have hG2 : ∀ n t, 0 ≤ KW * ∑ i ∈ Finset.range j, ν * Lb * W (i + 1) n t :=
    fun n t ↦ mul_nonneg hKW0 (hG2s n t)
  have hG1' : ∀ n t, 0 ≤ ∑ i ∈ Finset.range (j - 1), ν * W (i + 1) n t :=
    fun n t ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg hν0 (hW0 (i + 1) n t)
  have hG2's : ∀ n t, 0 ≤ ν * Lb * W j n t := fun n t ↦ by have := hW0 j n t; positivity
  have hG2' : ∀ n t, 0 ≤ KW * (ν * Lb * W j n t) := fun n t ↦ mul_nonneg hKW0 (hG2's n t)
  obtain ⟨hs1, hb1⟩ := hq hab B.xc hok hxc R.X p.gammaStar K.CX ℓ' Ξ₀ μ Θ Ξc hPh hPT hΞc hxcr
      p.N hN1 (Z j).om
    (Analysis.Pres.smulFun aW T1) _ _ lam hG1 hG2 hμ hr0 hLP1 (hLS j le_rfl) hB0j
      (hB0T _ (hB0S j)) hP1 hQ1 l s
  obtain ⟨hs2, hb2⟩ := hq hab B.xc hok hxc R.X p.gammaStar K.CX ℓ' Ξ₀ μ Θ Ξc hPh hPT
      hΞc hxcr p.N hN1
    (sumTo Z (j - 1)).om (Analysis.Pres.smulFun aW T2) _ _ lam hG1' hG2' hμ hr0
      (hLS (j - 1) (by omega)) hLP1
    (hB0S (j - 1)) (hB0T _ hB0j) hP2 hQ2 l s
  have hc1 := Layer.timeRows_rowOm_quad_auxTcoefRow D1 l s hs1
  have hc2 := Layer.timeRows_rowOm_quad_auxTcoefRow D2 l s hs2
  rw [hquad]
  refine ⟨hc1.1.add hc2.1, fun n hn t ht ↦ ?_⟩
  set Φ : ℝ := Cq * (p.gammaStar + K.CX + Ξ₀ + Ξc) ^ eq *
      (((Lb : ℝ) + 1) ^ 3 / p.N * lam ^ m) with hΦ
  set pc1 := Layer.phaseConv2 (fun n t ↦ ν * W j n t) (fun n t ↦ ∑ i ∈ Finset.range j,
      ν * Lb * W (i + 1) n t) (μ * Θ) n t
    with hpc1
  set pc2 := Layer.phaseConv2 (fun n t ↦ ∑ i ∈ Finset.range (j - 1), ν * W (i + 1) n t)
      (fun n t ↦ ν * Lb * W j n t)
    (μ * Θ) n t with hpc2
  have hγ1 : 1 ≤ p.gammaStar := (hPh t ht).one_le_γ
  have hCX := (hPh t ht).CX_pos
  have hΞ₀ : 1 ≤ Ξ₀ := hPT.2.1
  have hμΘ0 : 0 ≤ μ * Θ := by have := hPT.2.2.1; have := hPT.2.2.2.1; nlinarith
  have hlam0 : 0 ≤ lam := by linarith [hPT.2.2.1]
  have hpc1_0 : 0 ≤ pc1 := by
    simp only [hpc1, Layer.phaseConv2]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun i' _ ↦
      mul_nonneg (mul_nonneg (hG1 _ _) (hG2s _ _)) (pow_nonneg hμΘ0 _)
  have hpc2_0 : 0 ≤ pc2 := by
    simp only [hpc2, Layer.phaseConv2]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun i' _ ↦
      mul_nonneg (mul_nonneg (hG1' _ _) (hG2's _ _)) (pow_nonneg hμΘ0 _)
  have hsc1 : Layer.phaseConv2 (fun n t ↦ ν * W j n t) (fun n t ↦ KW * ∑ i ∈ Finset.range j,
      ν * Lb * W (i + 1) n t) (μ * Θ) n t =
      KW * pc1 := by
    simp only [hpc1, Layer.phaseConv2]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i' _ ↦ by ring
  have hsc2 : Layer.phaseConv2 (fun n t ↦ ∑ i ∈ Finset.range (j - 1), ν * W (i + 1) n t) (fun n t ↦
      KW * (ν * Lb * W j n t)) (μ * Θ) n t =
      KW * pc2 := by
    simp only [hpc2, Layer.phaseConv2]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i' _ ↦ by ring
  have h1 := hc1.2 n m t (Φ * KW * pc1) (by positivity) ((hb1 n hn t ht).trans (le_of_eq (by
    rw [hsc1]; congr 1; simp only [hΦ]; ring)))
  have h2 := hc2.2 n m t (Φ * KW * pc2) (by positivity) ((hb2 n hn t ht).trans (le_of_eq (by
    rw [hsc2]; congr 1; simp only [hΦ]; ring)))
  have e :
      (fun x ↦ iteratedDerivWithin n (fun s' ↦
        D1.coef l s s' x + D2.coef l s s' x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin n (fun s' ↦ D1.coef l s s' x) (Icc B.tIn B.τ) t +
        iteratedDerivWithin n (fun s' ↦ D2.coef l s s' x) (Icc B.tIn B.τ) t := by
    funext x
    exact iteratedDerivWithin_fun_add ht hU
      (((Layer.timeRows_mul_fun_aux_tslice hab _ hc1.1 x) t ht).of_le (by exact_mod_cast le_top))
      (((Layer.timeRows_mul_fun_aux_tslice hab _ hc2.1 x) t ht).of_le (by exact_mod_cast le_top))
  rw [e]
  calc Analysis.cnorm m (fun x ↦
      iteratedDerivWithin n (fun s' ↦ D1.coef l s s' x) (Icc B.tIn B.τ) t +
          iteratedDerivWithin n (fun s' ↦ D2.coef l s s' x) (Icc B.tIn B.τ) t)
      ≤ Analysis.cnorm m (fun x ↦
        iteratedDerivWithin n (fun s' ↦ D1.coef l s s' x) (Icc B.tIn B.τ) t) +
        Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
          (fun s' ↦ D2.coef l s s' x) (Icc B.tIn B.τ) t) :=
        Analysis.cnorm_add_le ((Layer.timeRows_mul_fun_aux_xsmooth hab _ hc1.1 n t ht).of_le
          (by exact_mod_cast le_top))
          ((Layer.timeRows_mul_fun_aux_xsmooth hab _ hc2.1 n t ht).of_le (by exact_mod_cast le_top))
    _ ≤ ENNReal.ofReal (Φ * KW * pc1) + ENNReal.ofReal (Φ * KW * pc2) := add_le_add h1 h2
    _ = ENNReal.ofReal (Φ * KW * (pc1 + pc2)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-- Time row O13: given time-dependent envelope bounds on the pieces up to `j` at order
`m + 2 M + 3`, the `n`-th time derivative of the quadratic stretching source of piece `j` satisfies
the vorticity time row with exponent `-1 + β`. -/
theorem trow_O13 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m n j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → Nprev ≤ L → n ≤ jt →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      j ≤ p.M →
      EnvTimeBoundUpToR p R (pieces Pr p R Nprev) (fun _ ↦ C₀) (L + bbar * B.sigma κ) j n
        (m + 2 * p.M + 3) →
      TimeRowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C
        (L + bbar * B.sigma κ) j n m .O13 (-1 + p.β) := by
  by_cases hβ0 : 0 < β
  swap
  · refine ⟨0, fun m n j _ C₀ ↦ ⟨0, fun p hβ ↦ absurd (hβ ▸ p.β_pos) hβ0⟩⟩
  obtain ⟨cα, hcα1, Nα, hNα⟩ := timeRows_phaseFactors_ring g β Cg
  obtain ⟨Nb, hbr⟩ := envTimeRows_of_envTimeBound_ring g β Cg
  obtain ⟨Nμ, hNμ⟩ := Layer.polylog_absorb 1 |Cg| (2 * β) (by positivity)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  refine ⟨max Nα (max Nb Nμ), fun m n j hj C₀ ↦ ?_⟩
  obtain ⟨Lb, hLb⟩ : ∃ Lb : ℕ, Lb = 2 ^ j := ⟨_, rfl⟩
  choose Cq hCq0 eq hq using fun Mt ↦ timeRows_stretch_pres_ring g n m Mt Lb
  choose Cw hCw0 hPMw using fun Mt ↦ timeRows_PMweights_ring g n (m + 2 * Mt + 2) Mt
  obtain ⟨Ahat, hAhat⟩ : ∃ Ahat : ℝ, Ahat = ((m + 2 * M₀ + 2 + 1 : ℕ) : ℝ) * |C₀| := ⟨_, rfl⟩
  have hAhat0 : 0 ≤ Ahat := by rw [hAhat]; positivity
  obtain ⟨KW, hKW⟩ : ∃ KW : ℝ, KW = 2 ^ (m + 2 * M₀ + 2) * 2 ^ n * ((n : ℝ) + 1) * Cw M₀ := ⟨_, rfl⟩
  have hKW0 : 0 ≤ KW := by rw [hKW]; have := hCw0 M₀; positivity
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 2 * Cq M₀ * ((Lb : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) ^ 2 * Lb *
      Ahat ^ 2 := ⟨_, rfl⟩
  obtain ⟨cg, hcg⟩ : ∃ cg : ℝ, cg = 3 + 2 * cα := ⟨_, rfl⟩
  obtain ⟨cr, hcr⟩ : ∃ cr : ℝ, cr = 2 * Layer.rowG cα (n + 1) := ⟨_, rfl⟩
  have hcg0 : 0 ≤ cg := by rw [hcg]; linarith
  have hrowG1 : 1 ≤ Layer.rowG cα (n + 1) := by unfold Layer.rowG; exact one_le_pow₀ hcα1
  have hcr0 : 0 ≤ cr := by rw [hcr]; linarith
  have hKc0 : 0 ≤ Kc := by rw [hKc]; have := hCq0 M₀; positivity
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ,
      C = Kc * KW * cg ^ (eq M₀) * cr ^ n * 64 * j +
        (2 * |Cg| * (eq M₀) + 3 * |Cg| * n + 2 * Ahat) + 1 := ⟨_, rfl⟩
  have hCpos1 : 0 ≤ Kc * KW * cg ^ (eq M₀) * cr ^ n * 64 * j := by positivity
  have hCpos2 : 0 ≤ 2 * |Cg| * (eq M₀) + 3 * |Cg| * n + 2 * Ahat := by positivity
  have hC0 : 0 ≤ C := by rw [hCdef]; positivity
  have hC1 : Kc * KW * cg ^ (eq M₀) * cr ^ n * 64 * j ≤ C := by rw [hCdef]; linarith
  have hC2 : 2 * |Cg| * (eq M₀) + 3 * |Cg| * n + 2 * Ahat ≤ C := by rw [hCdef]; linarith
  refine ⟨C, ?_⟩
  intro p hβ hN κ B R K Nprev hH hA jt L hBT _ hnj bbar hbbar _ _ hEnv
  have hNα' : Nα ≤ p.N := le_trans (le_max_left _ _) hN
  have hNb' : Nb ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNμ' : Nμ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hG := hH.gauge
  obtain ⟨hNpos, hlog, hgpos, hg1⟩ := Layer.gauge_basic_bounds p hG
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold Layer.LayerParams.M; rw [hβ]
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hP1 : 1 ≤ K.P := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := by linarith
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hLr1 : 1 ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar hσ0; linarith
  have hLr0 : 0 ≤ L + bbar * B.sigma κ := by linarith
  have hLLr : L ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar hσ0; linarith
  obtain ⟨hk0, _, _⟩ := hG.kappa
  obtain ⟨hA1, _⟩ := hG.Aflat
  have hν : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  have hνpos : 0 < B.nu κ p.N := by cas
  have hνσ : B.nu κ p.N / p.N ≤ B.sigma κ := nu_div_le_sigma B hNpos hk0 hA1
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : ∀ (i' : ℕ), ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i' t := fun i' t ht ↦ by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hLgpos : 0 < Real.log p.N := by linarith
  have hrp : ∀ x : ℝ, 0 ≤ Real.log p.N ^ x := fun x ↦ Real.rpow_nonneg hLgpos.le x
  have hgauge : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hgabs : p.gauge Cg ≤ Real.log p.N ^ |Cg| := by
    rw [hgauge]; exact Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
  obtain ⟨hlam0, hlam, hlamadd⟩ := lamPow_nonneg_mono_mul p hN1
  have hsrc : Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O13 =
      Def46r.FtO_stretchQuad B R p.N (pieceFam Pr p R Nprev j) j := rfl
  unfold TimeRowHoldsOmega
  intro l s
  rw [hsrc]
  unfold trowRhsOm
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    have hz : (Def46r.FtO_stretchQuad B R p.N (pieceFam Pr p R Nprev j) j).g 0 s =
        fun _ _ ↦ (0 : ℝ) := by
      rfl
    rw [hz]
    exact ⟨contDiffOn_const, fun t _ ↦ Layer.timeRows_neg_Ppos_aux_zero _ _ _ _ _⟩
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hlpos
  set Z := pieceFam Pr p R Nprev j
  set aW : ℝ → R2 → ℝ := fun t x ↦ -1 * B.PMinvR p.M t x + 0 * B.PMinvR p.M t x with haW
  have hcoef : (Def46r.FtO_stretchQuad B R p.N Z j).g l s =
      (Analysis.Pres.add
        (Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N (Z j).om 1)
          (Analysis.Pres.smulFun aW (Layer.omToTrig (sumTo Z j).om)))
        (Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N (sumTo Z (j - 1)).om 1)
          (Analysis.Pres.smulFun aW (Layer.omToTrig (Z j).om)))).g l s := by
    funext t x
    change (if l = 0 then (0 : ℝ) else -B.PMinvR p.M t x *
        ((Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N (Z j).om 1)
          (Layer.omToTrig (sumTo Z j).om)).coef l s t x +
         (Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N (sumTo Z (j - 1)).om 1)
           (Layer.omToTrig (Z j).om)).coef l s t x)) =
      (Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N (Z j).om 1)
          (Analysis.Pres.smulFun aW (Layer.omToTrig (sumTo Z j).om))).coef l s t x +
        (Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N (sumTo Z (j - 1)).om 1)
          (Analysis.Pres.smulFun aW (Layer.omToTrig (Z j).om))).coef l s t x
    rw [ite_eq_right hlpos.ne', row_O13_aux_mulSmulCoef, row_O13_aux_mulSmulCoef]
    simp only [haW]
    ring
  rw [hcoef]
  have hPh : ∀ t ∈ Icc B.tIn B.τ,
      PhaseRegimeRing g (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) :=
    fun t ht ↦ hH.phase t ht
  have hℓ1 : p.gammaStar * p.ell ≤ 1 :=
    (hPh B.tIn (left_mem_Icc.2 hab.le)).ℓ'_le.trans (min_le_left _ _)
  have hBTn : BgTimeDataRing κ p B K n L := bgTimeDataRing_mono hBT hnj
  have hPT' := hNα p hβ hNα' R K Nprev hH hA n L hBTn (p.gauge Cg ^ 2)
      (Xt_le_gauge_ring g Cg p R K Nprev hH) hL1
  have hPT : Layer.PhaseTimeRows (Icc B.tIn B.τ) R.X (2 * (p.gammaStar * p.ell)) n
      (cα * (1 + |p.gauge Cg ^ 2|)) K.P
      (Layer.rowG cα (n + 1) * (L + K.P ^ 2)) :=
    ⟨hPT'.1, hPT'.2.1, hPT'.2.2.1, hPT'.2.2.2.1, fun n' h1 h2 ↦
      hPT'.2.2.2.2 n' h1 (h2.trans (Nat.le_succ n))⟩
  have hNμp : Real.log p.N ^ |Cg| ≤ p.N ^ (2 * p.β) := by
    simpa only [one_mul, hβ] using hNμ p.N hNμ'
  have hμ : K.P ≤ p.N ^ (2 * p.β) := hG.P.trans (hgabs.trans hNμp)
  have hr0 : g.r₀⁻¹ ≤ p.N ^ (2 * p.β) := hH.r0_gauge.2.trans (hgabs.trans hNμp)
  have hok : ∀ t ∈ Icc B.tIn B.τ, g.NodeOK (B.xc t) := fun t ht ↦ hwf.node_ok t ht
  have hxcr := norm_iteratedDerivWithin_xc_le hBTn hPL hL0 hrowG1
  obtain ⟨⟨hPMs, -, -⟩, -, hPMr⟩ := hPMw p.M p K L hwf hBTn hL1 hPL
  have hWl := fun n' t (ht : t ∈ Icc B.tIn B.τ) ↦
      Layer.timeRows_quad_pres_aux_lin2 hab (S := Metric.ball (0 : R2) 2)
    (fun s x ↦ B.PMinvR p.M s x) (fun s x ↦ B.PMinvR p.M s x) hPMs hPMs (-1) 0 n' (m + 2 * p.M + 2)
    (Cw p.M * L ^ n') (Cw p.M * L ^ n') 1 t ht
  have haWs : Layer.EnvSmooth (Icc B.tIn B.τ) aW :=
    (hWl 0 B.tIn (left_mem_Icc.2 hab.le) (fun w hw y hy ↦ by
        rw [one_pow, mul_one]; exact (hPMr 0 (Nat.zero_le _) B.tIn
            (left_mem_Icc.2 hab.le) w hw y hy).1)
      (fun w hw y hy ↦ by
        rw [one_pow, mul_one]; exact (hPMr 0 (Nat.zero_le _) B.tIn
            (left_mem_Icc.2 hab.le) w hw y hy).1)).1
  have haWb : ∀ n' ≤ n, ∀ t ∈ Icc B.tIn B.τ, ∀ v : List (Fin 2), v.length ≤ m + 2 * p.M + 2 →
      ∀ y ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n' (fun s ↦ aW s x) (Icc B.tIn B.τ) t)
          y| ≤ Cw p.M * L ^ n' := by
    intro n' hn' t ht v hv y hy
    have hy2 : y ∈ Metric.ball (0 : R2) 2 := Metric.ball_subset_ball (by linarith only [hℓ1]) hy
    have h :=
      (hWl n' t ht (fun w hw y hy ↦ by rw [one_pow, mul_one]; exact (hPMr n' hn' t ht w hw y hy).1)
      (fun w hw y hy ↦ by rw [one_pow, mul_one]; exact (hPMr n' hn' t ht w hw y hy).1)).2 v hv y hy2
    rw [one_pow, mul_one, abs_neg, abs_one, abs_zero, one_mul, zero_mul, add_zero] at h
    exact h
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ → ℝ → ℝ, W = fun i' n' t ↦
      Ahat * Real.log p.N ^ Ahat * (L + bbar * B.sigma κ) ^ n' * max (envScale p R i' t) 0 *
        Layer.lamPow p n' := ⟨_, rfl⟩
  have hW0 : ∀ i' n' t, 0 ≤ W i' n' t := fun i' n' t ↦ by
    have := hrp Ahat; have := hlam0 n'; have : 0 ≤ max (envScale p R i' t) 0 := le_max_right _ _
    rw [hW]; positivity
  have hWmono : ∀ i', ∀ n' ≤ n, ∀ i'' ≤ n', ∀ t ∈ Icc B.tIn B.τ, L ^ i'' * W i' (n' - i'') t ≤
      W i' n' t := by
    intro i' n' _ i'' hi'' t _
    have h1 : L ^ i'' * (L + bbar * B.sigma κ) ^ (n' - i'') ≤ (L + bbar * B.sigma κ) ^ n' :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL0 hLLr _) (pow_nonneg hLr0 _)).trans_eq
        (by rw [← pow_add, Nat.add_sub_cancel' hi''])
    have h3 : 0 ≤ Ahat * Real.log p.N ^ Ahat * max (envScale p R i' t) 0 := by positivity
    simp only [hW]
    linarith [mul_le_mul_of_nonneg_left
      (mul_le_mul h1 (hlam _ _ (Nat.sub_le n' i'')) (hlam0 _) (pow_nonneg hLr0 _)) h3]
  have hEω := trow_O12_aux_Eomega g Pr β Cg p hβ R K Nprev hH C₀ L bbar Ahat j n m M₀ hMeq hAhat W
    hW hEnv hrp hlog henv hνpos hLr0 hlam0 (hbr p hβ hNb' R K Nprev hH hA)
  have hcore := trow_O13_s_rc_2_aux_core Pr p R K Nprev n m j hj hab (Cq p.M) (hCq0 p.M) (eq p.M)
      Lb hLb (hq p.M)
    hPh hPT hok hBT.smoothXc le_rfl hxcr hN1 hμ hr0 hνpos.le aW haWs (Cw p.M) L (hCw0 p.M) hL1 haWb
      W hW0 hWmono hEω l s
  refine ⟨hcore.1, fun t ht ↦ ?_⟩
  refine (hcore.2 n le_rfl t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  have hCqe : Cq p.M = Cq M₀ ∧ eq p.M = eq M₀ := by rw [hMeq]; exact ⟨rfl, rfl⟩
  have hKWe : 2 ^ (m + 2 * p.M + 2) * 2 ^ n * ((n : ℝ) + 1) * Cw p.M = KW := by rw [hKW, hMeq]
  rw [hCqe.1, hCqe.2, hKWe]
  exact quad_phaseConv2_le_trowRhs p R K Nprev Cg hG hA m n j l (eq M₀) Lb t ht L bbar cα Ahat
    (Cq M₀) C Kc KW cg cr W hW hW0 hNpos hN1 hlog hLgpos hgpos hg1 hgabs hrp hP1 hL1 hLLr hLr0 hLr1
    hσ0 hνpos hνσ hth henv hlam0 hlam hlamadd (hPh t ht).one_le_γ (hPh t ht).CX_pos hcα1 hrowG1
    (hCq0 M₀) hAhat0 hcg hcg0 hcr hcr0 hKc hKW0 hC0 hC1 hC2 hl1

end Layer
end Ring
end EulerBlowup
