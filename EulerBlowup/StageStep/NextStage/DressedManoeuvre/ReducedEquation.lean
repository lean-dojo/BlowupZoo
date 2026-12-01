/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.Landing.Prefix
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import Mathlib.Analysis.Calculus.Deriv.Prod

import EulerBlowup.StageStep.NextStage.ManoeuvreLaws
public import EulerBlowup.StageStep.NextStage.RunDressed
import CAS.CEGA

/-!
# The dressed reduced equation on the manoeuvre

During the manoeuvre the child coordinate follows a linear law with `C¹` coefficients
(`manR_sweep`), with the error term of the parent strain bounded by the field residuals
(`realisedBox_of_dressedManoeuvreRing_aux_bound`, `manR_sweep_aux_bound`). Hence in slow time the
child coordinate solves the dressed reduced equation `SolvesDressedRs` on a prefix of the
manoeuvre, with a `C¹` dressing (`reduced_dressed_prefixR`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- Error term of the parent strain in the dressed equation: with the field residuals at most `δM`,
the lever cross row, a conjugation factor within `10⁻¹¹` of 1 and `|Omega k| ≤ 3.3 sigmaFlat k`, the
normalised strain difference times `childC k u` is at most
`(1 + 2·10⁻⁷) (5·10⁻¹¹ or 6·10⁻¹²) + 3.4·10⁻¹¹`, the first constant for `k = 1`. -/
theorem realisedBox_of_dressedManoeuvreRing_aux_bound (T' : TowerData g κc Pr)
    (k : ℕ) (hκ : 0 < κc)
    (eps : ℕ → ℝ) (u δM : ℝ)
    (A₀ A₁ : R2 →L[ℝ] R2)
    (hψ₀ : 0 < T'.pl.psi0 (k + 1)) (hψ100 : T'.pl.psi0 (k + 1) ≤ 1 / 100)
    (hAms : 0 < T'.pl.Agrad k (T'.pl.manStart (k + 1))) (hϖpos : 0 < T'.pl.varpiS k)
    (hΩms : T'.pl.Omega k (T'.pl.manStart (k + 1)) = 0)
    (hwu : T'.pl.xiN k u ≠ 0) (hDu : inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u) ≠ 0)
    (hCu : T'.pl.childC k u = T'.pl.psi0 (k + 1) *
      (inner ℝ (T'.pl.xiN (k + 1) u) (T'.pl.xiN k u) /
        inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u)))
    (hcap : |T'.pl.childC k u| ≤ 7) (hxi0 : ∀ i, i ≤ k → T'.pl.xi i u ≠ 0)
    (hlin : 2 * eps k * T'.pl.sigmaFlat k +
        (∑ i ∈ Finset.range k, (|T'.pl.Omega i u| *
            |2 * inner ℝ (Tower.unitVec (T'.pl.xi i u)) (Tower.unitVec (T'.pl.xi k u)) *
              inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp (Tower.unitVec (T'.pl.xi k u)))| +
          2 * eps i * T'.pl.sigmaFlat i))
      ≤ (if k = 1 then 3.0e-4 else 3.5e-12) * T'.pl.varpiS k)
    (hadd : T'.pl.psi0 (k + 1) * (eps k * T'.pl.sigmaFlat k +
        ∑ i ∈ Finset.range k, (|T'.pl.Omega i u| + 2 * eps i * T'.pl.sigmaFlat i)) +
      49 * (eps k * T'.pl.sigmaFlat k * T'.pl.N k ^ (-(1 / 2 : ℝ))) / T'.pl.psi0 (k + 1)
      ≤ (if k = 1 then 5e-11 else 6e-12) * T'.pl.varpiS k)
    (hjets : ∀ i, i ≤ k → SiteJetBoundsRing T' eps i u)
    (hEsn : ‖A₁ - A₀ - fderiv ℝ (T'.pl.uL k u) 0‖ ≤ δM)
    (hEkn : ‖A₀ - T'.pl.Dlt k u‖ ≤ δM)
    (hcr0 : T'.pl.LeverCross eps k u) (hconjB : |T'.conjFactor k u - 1| ≤ 1e-11)
    (hΩk : |T'.pl.Omega k u| ≤ 3.3 * T'.pl.sigmaFlat k)
    (hσflat : T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k ≤ (1 + 1e-6) * T'.pl.varpiS k)
    (hδMϖ : δM ≤ 1e-14 * T'.pl.psi0 (k + 1) * T'.pl.varpiS k) :
    |-((inner ℝ (T'.pl.xiN k u) ((A₁ - A₀) (T'.pl.xiN k u)) -
          inner ℝ (perp (T'.pl.xiN k u)) ((A₁ - A₀) (perp (T'.pl.xiN k u)))) +
        (inner ℝ (T'.pl.xiN k u) (A₀ (T'.pl.xiN k u)) -
          inner ℝ (perp (T'.pl.xiN k u)) (A₀ (perp (T'.pl.xiN k u))))) /
        (‖T'.pl.xiN k u‖ ^ 2 * T'.pl.varpiS k)| ≤
                (1 + 2e-7) * (if k = 1 then 3.0e-4 else 3.5e-12) + 4e-16 ∧
    |T'.pl.psi0 (k + 1) *
          (((-(inner ℝ (T'.pl.xiN (k + 1) u) (A₁ (T'.pl.xiN k u))) -
                inner ℝ (A₀ (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u)) *
              inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u) -
            inner ℝ (T'.pl.xiN (k + 1) u) (T'.pl.xiN k u) *
              (inner ℝ (T'.pl.xiN (k + 1) u) (A₁ (perp (T'.pl.xiN k u))) -
                inner ℝ (A₀ (perp (T'.pl.xiN (k + 1) u))) (T'.pl.xiN k u))) /
            inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u) ^ 2) / T'.pl.varpiS k -
        (T'.pl.Omega k u - T'.pl.Omega k (T'.pl.manStart (k + 1))) /
          Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) -
        -((inner ℝ (T'.pl.xiN k u) ((A₁ - A₀) (T'.pl.xiN k u)) -
              inner ℝ (perp (T'.pl.xiN k u)) ((A₁ - A₀) (perp (T'.pl.xiN k u)))) +
            (inner ℝ (T'.pl.xiN k u) (A₀ (T'.pl.xiN k u)) -
              inner ℝ (perp (T'.pl.xiN k u)) (A₀ (perp (T'.pl.xiN k u))))) /
            (‖T'.pl.xiN k u‖ ^ 2 * T'.pl.varpiS k) * T'.pl.childC k u| ≤
      (1 + 2e-7) * (if k = 1 then 5e-11 else 6e-12) + 3.4e-11 := by
  set ξf : R2 := T'.pl.xiN (k + 1) u
  set wfu : R2 := T'.pl.xiN k u
  set Nf : ℝ := inner ℝ ξf wfu
  set Df : ℝ := inner ℝ (perp ξf) wfu
  set ψ₀ : ℝ := T'.pl.psi0 (k + 1)
  set σ : ℝ := Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1)))
  set T25 : ℝ := (inner ℝ wfu ((A₁ - A₀) wfu) - inner ℝ (perp wfu) ((A₁ - A₀) (perp wfu))) +
      (inner ℝ wfu (A₀ wfu) - inner ℝ (perp wfu) (A₀ (perp wfu))) with hT25
  have hσpos : 0 < σ := Real.sqrt_pos.2 (mul_pos hκ hAms)
  have hϖ : T'.pl.varpiS k = ψ₀ * σ := rfl
  have hRu : ‖wfu‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hwu)
  have hϖ0 : T'.pl.varpiS k ≠ 0 := hϖpos.ne'
  have hψ0 : ψ₀ ≠ 0 := hψ₀.ne'
  have hσ0 : σ ≠ 0 := hσpos.ne'
  have hδM0 : 0 ≤ δM := (norm_nonneg _).trans hEsn
  have hJk : SiteJetBoundsRing T' eps k u := hjets k le_rfl
  have hNk : 0 < T'.pl.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl k
  have hûeq : Tower.unitVec (T'.pl.xi k u) = Tower.unitVec wfu :=
    TowerEstimates.TowerData.logAgrad_hasDeriv_aux_unitVec_smul _ hNk _
  have hxis : (‖T'.pl.xi k u‖)⁻¹ • T'.pl.xi k u = Tower.unitVec wfu := by
    rw [← hûeq]; unfold Tower.unitVec; rw [one_div]
  obtain ⟨-, hû1, hûû, hpp1, hûp, hpû, hp1⟩ := Tower.reduced_dressed_prefix_aux_eps23_frame wfu hwu
  set û : R2 := Tower.unitVec wfu
  set Gu : R2 →L[ℝ] R2 := fderiv ℝ (T'.pl.uL k u) 0
  set Es : R2 →L[ℝ] R2 := A₁ - A₀ - Gu with hEs_def
  have hEsn' : ‖Es‖ ≤ δM := hEsn
  have hsplit : A₁ - A₀ = Gu + Es := by rw [hEs_def]; abel
  set P' : R2 →L[ℝ] R2 := ContinuousLinearMap.smulRight (innerSL ℝ û) (perp û)
  set cΩ : ℝ := T'.conjFactor k u * T'.pl.Omega k u with hcΩ
  set E : R2 →L[ℝ] R2 := Gu - cΩ • P' with hE
  have hEn : ‖E‖ ≤ eps k * T'.pl.sigmaFlat k := by
    have h := hJk.vel; rw [hxis] at h; exact h
  have hGdec : Gu = E + cΩ • P' := by rw [hE]; abel
  have hP'a : ∀ x, P' x = inner ℝ û x • perp û := Tower.reduced_dressed_prefix_aux_eps23_P û
  have hG11 : inner ℝ û (Gu û) - inner ℝ (perp û) (Gu (perp û)) =
      inner ℝ û (E û) - inner ℝ (perp û) (E (perp û)) := by
    rw [hGdec]
    simp only [add_apply, smul_apply, hP'a, inner_add_right,
      inner_smul_right, hûû, hûp, one_smul, zero_smul, smul_zero, inner_zero_right]
    ring
  have hG21 : inner ℝ (perp û) (Gu û) = cΩ + inner ℝ (perp û) (E û) := by
    rw [hGdec]
    simp only [add_apply, smul_apply, hP'a, inner_add_right,
      inner_smul_right, hûû, one_smul, hpp1]
    ring
  have hcr : |inner ℝ û (Gu (perp û))| ≤ eps k * T'.pl.sigmaFlat k * T'.pl.N k ^
      (-(1 / 2 : ℝ)) := by
    have h := hcr0
    unfold Tower.TowerData.LeverCross at h
    rw [hxis] at h
    exact h
  have hjets' : ∀ i < k, SiteJetBoundsRing T' (eps) i u := fun i hi ↦ hjets i hi.le
  set DMr : R2 →L[ℝ] R2 := Tower.classMGradient (deriv T'.pl.ψ u) (fun i ↦
      T'.conjFactor i u * T'.pl.Omega i u)
    (fun i ↦ Tower.unitVec (T'.pl.xi i u)) k with hDMr
  set Er : R2 →L[ℝ] R2 := T'.pl.Dlt k u - DMr with hEr_def
  have hErn : ‖Er‖ ≤ ∑ i ∈ Finset.range k, eps i * T'.pl.sigmaFlat i :=
    chainR_drive_window_aux_site T' eps k u hjets'
  set Ek : R2 →L[ℝ] R2 := A₀ - T'.pl.Dlt k u with hEk_def
  have hEkn' : ‖Ek‖ ≤ δM := hEkn
  have hA0dec : A₀ = DMr + (Er + Ek) := by rw [hEr_def, hEk_def]; abel
  set Erk : R2 →L[ℝ] R2 := Er + Ek
  have hErkn : ‖Erk‖ ≤ (∑ i ∈ Finset.range k, eps i * T'.pl.sigmaFlat i) + δM :=
    (norm_add_le _ _).trans (add_le_add hErn hEkn')
  have hJop : ∀ x : R2, Tower.Jop x = perp x := TowerEstimates.classM_rates_J_aux
  have hsw : ∀ y : R2, inner ℝ û (perp y) = -inner ℝ y (perp û) := fun y ↦ by
    rw [real_inner_comm, Layer.inner_perp_left]
  have hsw2 : ∀ y : R2, inner ℝ (perp û) (perp y) = inner ℝ y û := fun y ↦ by
    rw [Tower.reduced_dressed_prefix_aux_eps23_pp, real_inner_comm]
  have hDMa : ∀ x y : R2, inner ℝ x (DMr y) = deriv T'.pl.ψ u * inner ℝ x (perp y) +
      ∑ i ∈ Finset.range k, (T'.conjFactor i u * T'.pl.Omega i u) *
        (inner ℝ (Tower.unitVec (T'.pl.xi i u)) y *
          inner ℝ x (perp (Tower.unitVec (T'.pl.xi i u)))) := by
    intro x y
    simp only [hDMr, Tower.classMGradient, add_apply,
      smul_apply, sum_apply, Tower.reduced_dressed_prefix_aux_eps23_P, hJop,
      inner_add_right, inner_smul_right, inner_sum]
  have hDM11 : inner ℝ û (DMr û) - inner ℝ (perp û) (DMr (perp û)) =
      ∑ i ∈ Finset.range k, -((T'.conjFactor i u * T'.pl.Omega i u) *
        (2 * inner ℝ (Tower.unitVec (T'.pl.xi i u)) û *
        inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp û))) := by
    rw [hDMa, hDMa, Layer.perp_perp]
    simp only [inner_neg_right, hûp, hpû, hsw, hsw2, neg_zero, mul_zero, zero_add]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (perp û) (Tower.unitVec (T'.pl.xi i u))]
    ring
  have hDM12 : inner ℝ û (DMr (perp û)) + inner ℝ (perp û) (DMr û) =
      ∑ i ∈ Finset.range k, (T'.conjFactor i u * T'.pl.Omega i u) *
        (inner ℝ (Tower.unitVec (T'.pl.xi i u)) û ^ 2 -
        inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp û) ^ 2) := by
    rw [hDMa, hDMa, Layer.perp_perp]
    simp only [inner_neg_right, hûû, hpp1, hsw, hsw2]
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    have h0 : deriv T'.pl.ψ u * -1 + deriv T'.pl.ψ u * 1 = 0 := by ring
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (perp û) (Tower.unitVec (T'.pl.xi i u))]
    ring
  have hent : ∀ (M : R2 →L[ℝ] R2) (x y : R2), ‖x‖ = 1 → ‖y‖ = 1 → |inner ℝ x (M y)| ≤ ‖M‖ :=
    fun M x y hx hy ↦ Tower.reduced_dressed_prefix_aux_eps23_entry M x y hx hy
  have hvi : ∀ i ∈ Finset.range k, inner ℝ (Tower.unitVec (T'.pl.xi i u)) û ^ 2 +
      inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp û) ^ 2 = 1 := by
    intro i hi
    have hv1 : ‖Tower.unitVec (T'.pl.xi i u)‖ = 1 :=
      Tower.frame2D_facts_aux_unit_norm _ (hxi0 i (Finset.mem_range.1 hi).le)
    have hex := Tower.frame2D_facts_aux_expand û (Tower.unitVec (T'.pl.xi i u)) hû1
    have hns := Tower.frame2D_facts_aux_normsq_expand û hû1
        (inner ℝ û (Tower.unitVec (T'.pl.xi i u)))
      (inner ℝ (perp û) (Tower.unitVec (T'.pl.xi i u)))
    rw [← hex, hv1] at hns
    rw [real_inner_comm (Tower.unitVec (T'.pl.xi i u)) û,
        real_inner_comm (Tower.unitVec (T'.pl.xi i u)) (perp û), one_pow] at hns
    linarith
  have he7 : Real.exp 1e-7 ≤ 1 + 2e-7 := by cega
  have hcΩi : ∀ i ∈ Finset.range k, |T'.conjFactor i u * T'.pl.Omega i u| ≤
      (1 + 2e-7) * |T'.pl.Omega i u| := by
    intro i hi
    have hc := (hjets' i (Finset.mem_range.1 hi)).conj
    have hcpos : 0 < T'.conjFactor i u := lt_of_lt_of_le (Real.exp_pos _) hc.1
    rw [abs_mul, abs_of_pos hcpos]
    exact mul_le_mul_of_nonneg_right (hc.2.trans he7) (abs_nonneg _)
  obtain ⟨hs1, hs2, hs3, hs4⟩ := Tower.reduced_dressed_prefix_aux_eps23_scale (A₁ - A₀) wfu hwu
  obtain ⟨ha1, ha2, ha3, ha4⟩ := Tower.reduced_dressed_prefix_aux_eps23_scale A₀ wfu hwu
  have hT25u : T25 = ‖wfu‖ ^ 2 * ((inner ℝ û (E û) - inner ℝ (perp û) (E (perp û))) +
      (inner ℝ û (Es û) - inner ℝ (perp û) (Es (perp û))) +
      (∑ i ∈ Finset.range k, -((T'.conjFactor i u * T'.pl.Omega i u) *
        (2 * inner ℝ (Tower.unitVec (T'.pl.xi i u)) û *
        inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp û))) +
       (inner ℝ û (Erk û) - inner ℝ (perp û) (Erk (perp û))))) := by
    rw [hT25, hs1, hs2, ha1, ha2, hsplit, hA0dec]
    simp only [add_apply, inner_add_right]
    rw [← hG11, ← hDM11]
    ring
  have hRpos : (0 : ℝ) < ‖wfu‖ ^ 2 := by positivity
  have e1 := hent E û û hû1 hû1
  have e2 := hent E (perp û) (perp û) hp1 hp1
  have e3 := hent Erk û û hû1 hû1
  have e4 := hent Erk (perp û) (perp û) hp1 hp1
  have e5 := hent E (perp û) û hp1 hû1
  have e6 := hent Erk û (perp û) hû1 hp1
  have e7 := hent Erk (perp û) û hp1 hû1
  have e8 := hent Es û û hû1 hû1
  have e9 := hent Es (perp û) (perp û) hp1 hp1
  have e10 := hent Es (perp û) û hp1 hû1
  have e11 := hent Es û (perp û) hû1 hp1
  have hεσnn : ∀ i ∈ Finset.range k, 0 ≤ eps i * T'.pl.sigmaFlat i := by
    intro i hi
    have h := (hjets' i (Finset.mem_range.1 hi)).vel
    exact (norm_nonneg _).trans h
  have hεσk : 0 ≤ eps k * T'.pl.sigmaFlat k := (norm_nonneg _).trans hEn
  have hsum1 : |∑ i ∈ Finset.range k,
      -((T'.conjFactor i u * T'.pl.Omega i u) * (2 * inner ℝ (Tower.unitVec (T'.pl.xi i u)) û *
      inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp û)))| ≤
      (1 + 2e-7) * ∑ i ∈ Finset.range k,
        |T'.pl.Omega i u| * |2 * inner ℝ (Tower.unitVec (T'.pl.xi i u)) û *
        inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp û)| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [abs_neg, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcΩi i hi) (abs_nonneg _)
  have hsum2 : |∑ i ∈ Finset.range k, (T'.conjFactor i u * T'.pl.Omega i u) *
      (inner ℝ (Tower.unitVec (T'.pl.xi i u)) û ^ 2 -
      inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp û) ^ 2)| ≤ (1 + 2e-7) * ∑ i ∈ Finset.range k,
        |T'.pl.Omega i u| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [abs_mul]
    have h1 := hvi i hi
    have h2 : |inner ℝ (Tower.unitVec (T'.pl.xi i u)) û ^ 2 -
        inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp û) ^ 2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [sq_nonneg (inner ℝ (Tower.unitVec (T'.pl.xi i u)) û),
        sq_nonneg (inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp û))]
    calc |T'.conjFactor i u * T'.pl.Omega i u| * |_| ≤ ((1 + 2e-7) * |T'.pl.Omega i u|) * 1 :=
          mul_le_mul (hcΩi i hi) h2 (abs_nonneg _) (by positivity)
      _ = (1 + 2e-7) * |T'.pl.Omega i u| := mul_one _
  set Λv : ℝ := -T25 / (‖wfu‖ ^ 2 * T'.pl.varpiS k) with hΛv
  set rawv : ℝ := ((-(inner ℝ ξf (A₁ wfu)) - inner ℝ (A₀ ξf) wfu) * Df
    - Nf * (inner ℝ ξf (A₁ (perp wfu)) - inner ℝ (A₀ (perp ξf)) wfu)) / Df ^ 2 with hrawv
  set ηv : ℝ := ψ₀ * rawv / T'.pl.varpiS k -
      (T'.pl.Omega k u - T'.pl.Omega k (T'.pl.manStart (k + 1))) / σ -
    Λv * T'.pl.childC k u with hηv
  change |Λv| ≤ _ ∧ |ηv| ≤ _
  have hlinL : ∑ i ∈ Finset.range k,
      |T'.pl.Omega i u| * |2 * inner ℝ (Tower.unitVec (T'.pl.xi i u)) û *
        inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp û)| =
      ∑ i ∈ Finset.range k, (|T'.pl.Omega i u| *
          |2 * inner ℝ (Tower.unitVec (T'.pl.xi i u)) (Tower.unitVec (T'.pl.xi k u)) *
            inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp (Tower.unitVec (T'.pl.xi k u)))|) := by cas
  have hlinsplit : ∑ i ∈ Finset.range k, (|T'.pl.Omega i u| *
          |2 * inner ℝ (Tower.unitVec (T'.pl.xi i u)) (Tower.unitVec (T'.pl.xi k u)) *
            inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp (Tower.unitVec (T'.pl.xi k u)))| +
        2 * eps i * T'.pl.sigmaFlat i) =
      (∑ i ∈ Finset.range k, (|T'.pl.Omega i u| *
          |2 * inner ℝ (Tower.unitVec (T'.pl.xi i u)) (Tower.unitVec (T'.pl.xi k u)) *
            inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp (Tower.unitVec (T'.pl.xi k u)))|)) +
        ∑ i ∈ Finset.range k, 2 * eps i * T'.pl.sigmaFlat i := Finset.sum_add_distrib
  have hS2eq : ∑ i ∈ Finset.range k, 2 * eps i * T'.pl.sigmaFlat i =
      2 * ∑ i ∈ Finset.range k, eps i * T'.pl.sigmaFlat i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hΛu : |Λv| * T'.pl.varpiS k ≤ (1 + 2e-7) * (2 * eps k * T'.pl.sigmaFlat k +
      ∑ i ∈ Finset.range k, (|T'.pl.Omega i u| *
          |2 * inner ℝ (Tower.unitVec (T'.pl.xi i u)) (Tower.unitVec (T'.pl.xi k u)) *
            inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp (Tower.unitVec (T'.pl.xi k u)))| +
        2 * eps i * T'.pl.sigmaFlat i)) + 4 * δM := by
    have hval : |Λv| * T'.pl.varpiS k = |(inner ℝ û (E û) - inner ℝ (perp û) (E (perp û))) +
        (inner ℝ û (Es û) - inner ℝ (perp û) (Es (perp û))) +
        (∑ i ∈ Finset.range k, -((T'.conjFactor i u * T'.pl.Omega i u) *
          (2 * inner ℝ (Tower.unitVec (T'.pl.xi i u)) û *
          inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp û))) +
         (inner ℝ û (Erk û) - inner ℝ (perp û) (Erk (perp û))))| := by
      rw [hΛv, hT25u, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos hϖpos, abs_of_pos hRpos,
        mul_div_mul_left _ _ hRu, div_mul_cancel₀ _ hϖ0]
    rw [hval]
    have t1 := abs_add_le ((inner ℝ û (E û) - inner ℝ (perp û) (E (perp û))) +
        (inner ℝ û (Es û) - inner ℝ (perp û) (Es (perp û))))
      ((∑ i ∈ Finset.range k, -((T'.conjFactor i u * T'.pl.Omega i u) *
        (2 * inner ℝ (Tower.unitVec (T'.pl.xi i u)) û *
          inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp û)))) +
        (inner ℝ û (Erk û) - inner ℝ (perp û) (Erk (perp û))))
    have t1' := abs_add_le (inner ℝ û (E û) - inner ℝ (perp û) (E (perp û)))
        (inner ℝ û (Es û) - inner ℝ (perp û) (Es (perp û)))
    have t2 := abs_add_le (∑ i ∈ Finset.range k, -((T'.conjFactor i u * T'.pl.Omega i u) *
        (2 * inner ℝ (Tower.unitVec (T'.pl.xi i u)) û *
          inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp û))))
      (inner ℝ û (Erk û) - inner ℝ (perp û) (Erk (perp û)))
    have t3 := abs_sub (inner ℝ û (E û)) (inner ℝ (perp û) (E (perp û)))
    have t4 := abs_sub (inner ℝ û (Erk û)) (inner ℝ (perp û) (Erk (perp û)))
    have t5 := abs_sub (inner ℝ û (Es û)) (inner ℝ (perp û) (Es (perp û)))
    have hS2 : 0 ≤ ∑ i ∈ Finset.range k, eps i * T'.pl.sigmaFlat i := Finset.sum_nonneg hεσnn
    rw [hlinsplit, hS2eq]
    rw [hlinL] at hsum1
    linarith [hsum1, hErkn, hEn, hEsn', e1, e2, e3, e4, e8, e9, hεσk, hS2, t1, t1', t2, t3, t4, t5]
  have hCu' : T'.pl.childC k u = ψ₀ * (Nf / Df) := by rw [hCu]
  have hrawu := Tower.reduced_dressed_prefix_aux_sweep_alg ξf wfu A₀ A₁ hDu
  have hηu : ηv * T'.pl.varpiS k =
      ψ₀ * ((cΩ - T'.pl.Omega k u) + (inner ℝ (perp û) (E û) + inner ℝ (perp û) (Es û)) +
      (inner ℝ û (A₀ (perp û)) + inner ℝ (perp û) (A₀ û))) -
      T'.pl.childC k u ^ 2 * inner ℝ û ((A₁ - A₀) (perp û)) / ψ₀ := by
    have hη : ηv = ψ₀ * rawv / T'.pl.varpiS k -
        (T'.pl.Omega k u - T'.pl.Omega k (T'.pl.manStart (k + 1))) / σ -
      (-(T25) / (‖wfu‖ ^ 2 * T'.pl.varpiS k)) * T'.pl.childC k u := by rw [hηv, hΛv]
    have hT : T25 = (inner ℝ wfu ((A₁ - A₀) wfu) - inner ℝ (perp wfu) ((A₁ - A₀) (perp wfu)))
      + (inner ℝ wfu (A₀ wfu) - inner ℝ (perp wfu) (A₀ (perp wfu))) := by rw [hT25]
    have hr' : rawv = ((-(inner ℝ ξf (A₁ wfu)) - inner ℝ (A₀ ξf) wfu) * Df
      - Nf * (inner ℝ ξf (A₁ (perp wfu)) - inner ℝ (A₀ (perp ξf)) wfu)) / Df ^ 2 := by rw [hrawv]
    have hG21' : inner ℝ (perp û) ((A₁ - A₀) û) =
        cΩ + (inner ℝ (perp û) (E û) + inner ℝ (perp û) (Es û)) := by
      rw [hsplit, add_apply, inner_add_right, hG21]; ring
    rw [hη, hT, hr', hrawu, hCu', hΩms, hs1, hs2, hs3, hs4, ha1, ha2, ha3, ha4, hG21', hϖ]
    rw [show inner ℝ ξf wfu = Nf from rfl, show inner ℝ (perp ξf) wfu = Df from rfl,
        show Tower.unitVec wfu = û from rfl]
    field_simp
    ring
  have hC2 : T'.pl.childC k u ^ 2 ≤ 49 := by cega
  have hT4 : |inner ℝ û (A₀ (perp û)) + inner ℝ (perp û) (A₀ û)| ≤
      (1 + 2e-7) * (∑ i ∈ Finset.range k, |T'.pl.Omega i u|) +
        ((∑ i ∈ Finset.range k, 2 * eps i * T'.pl.sigmaFlat i) + 2 * δM) := by
    rw [hA0dec]
    simp only [add_apply, inner_add_right]
    rw [show inner ℝ û (DMr (perp û)) + inner ℝ û (Erk (perp û)) +
        (inner ℝ (perp û) (DMr û) + inner ℝ (perp û) (Erk û)) =
        (inner ℝ û (DMr (perp û)) + inner ℝ (perp û) (DMr û)) +
          (inner ℝ û (Erk (perp û)) + inner ℝ (perp û) (Erk û)) by ring,
      hDM12]
    have hEpart : |inner ℝ û (Erk (perp û)) + inner ℝ (perp û) (Erk û)| ≤
        (∑ i ∈ Finset.range k, 2 * eps i * T'.pl.sigmaFlat i) + 2 * δM := by
      refine (abs_add_le _ _).trans ?_
      rw [hS2eq]
      linarith [e6, e7, hErkn]
    exact (abs_add_le _ _).trans (add_le_add hsum2 hEpart)
  have hck : |cΩ - T'.pl.Omega k u| ≤ 1e-11 * (3.3 * T'.pl.sigmaFlat k) := by
    have h1 : cΩ - T'.pl.Omega k u = (T'.conjFactor k u - 1) * T'.pl.Omega k u := by rw [hcΩ]; ring
    rw [h1, abs_mul]
    exact mul_le_mul hconjB hΩk (abs_nonneg _) (by norm_num)
  have hηb : |ηv| * T'.pl.varpiS k ≤ (1 + 2e-7) * (ψ₀ * (eps k * T'.pl.sigmaFlat k +
      ∑ i ∈ Finset.range k, (|T'.pl.Omega i u| + 2 * eps i * T'.pl.sigmaFlat i)) +
      49 * (eps k * T'.pl.sigmaFlat k * T'.pl.N k ^ (-(1 / 2 : ℝ))) / ψ₀) +
      (ψ₀ * (3 * δM) + ψ₀ * (1e-11 * (3.3 * T'.pl.sigmaFlat k)) + 49 * δM / ψ₀) := by
    rw [← abs_of_pos hϖpos, ← abs_mul, hηu]
    have hX : |T'.pl.childC k u ^ 2 * inner ℝ û ((A₁ - A₀) (perp û)) / ψ₀| ≤
        49 * (eps k * T'.pl.sigmaFlat k * T'.pl.N k ^ (-(1 / 2 : ℝ))) / ψ₀ + 49 * δM / ψ₀ := by
      rw [abs_div, abs_mul, abs_of_pos hψ₀, abs_of_nonneg (sq_nonneg _), ← add_div]
      refine div_le_div_of_nonneg_right ?_ hψ₀.le
      have hGE : |inner ℝ û ((A₁ - A₀) (perp û))| ≤
          eps k * T'.pl.sigmaFlat k * T'.pl.N k ^ (-(1 / 2 : ℝ)) + δM := by
        rw [hsplit, add_apply, inner_add_right]
        exact (abs_add_le _ _).trans (add_le_add hcr (e11.trans hEsn'))
      calc T'.pl.childC k u ^ 2 * |inner ℝ û ((A₁ - A₀) (perp û))|
          ≤ 49 * (eps k * T'.pl.sigmaFlat k * T'.pl.N k ^ (-(1 / 2 : ℝ)) + δM) :=
            mul_le_mul hC2 hGE (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    have hY : |ψ₀ * ((cΩ - T'.pl.Omega k u) + (inner ℝ (perp û) (E û) + inner ℝ (perp û) (Es û)) +
        (inner ℝ û (A₀ (perp û)) + inner ℝ (perp û) (A₀ û)))| ≤
        ψ₀ * (1e-11 * (3.3 * T'.pl.sigmaFlat k) + (eps k * T'.pl.sigmaFlat k + δM) +
          ((1 + 2e-7) * (∑ i ∈ Finset.range k, |T'.pl.Omega i u|) +
            ((∑ i ∈ Finset.range k, 2 * eps i * T'.pl.sigmaFlat i) + 2 * δM))) := by
      rw [abs_mul, abs_of_pos hψ₀]
      refine mul_le_mul_of_nonneg_left ?_ hψ₀.le
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hck ?_)) hT4)
      exact (abs_add_le _ _).trans (add_le_add (e5.trans hEn) (e10.trans hEsn'))
    have t1 :=
      abs_sub (ψ₀ * ((cΩ - T'.pl.Omega k u) + (inner ℝ (perp û) (E û) + inner ℝ (perp û) (Es û)) +
        (inner ℝ û (A₀ (perp û)) + inner ℝ (perp û) (A₀ û))))
      (T'.pl.childC k u ^ 2 * inner ℝ û ((A₁ - A₀) (perp û)) / ψ₀)
    have hsplitsum : ∑ i ∈ Finset.range k, (|T'.pl.Omega i u| + 2 * eps i * T'.pl.sigmaFlat i) =
        (∑ i ∈ Finset.range k, |T'.pl.Omega i u|) + ∑ i ∈ Finset.range k,
          2 * eps i * T'.pl.sigmaFlat i :=
      Finset.sum_add_distrib
    rw [hsplitsum]
    have hS2 : 0 ≤ ∑ i ∈ Finset.range k, 2 * eps i * T'.pl.sigmaFlat i :=
      Finset.sum_nonneg fun i hi ↦ by linarith [hεσnn i hi]
    have hK0 : 0 ≤ 49 * (eps k * T'.pl.sigmaFlat k * T'.pl.N k ^ (-(1 / 2 : ℝ))) / ψ₀ := by
      positivity
    have hp1 : 0 ≤ ψ₀ * (eps k * T'.pl.sigmaFlat k) := mul_nonneg hψ₀.le hεσk
    have hp2 : 0 ≤ ψ₀ * ∑ i ∈ Finset.range k, 2 * eps i * T'.pl.sigmaFlat i := mul_nonneg hψ₀.le hS2
    linarith [hX, hY, t1, hp1, hp2, hK0]
  have hΛfin : |Λv| ≤ (1 + 2e-7) * (if k = 1 then 3.0e-4 else 3.5e-12) + 4e-16 := by
    have h1 : |Λv| * T'.pl.varpiS k ≤ ((1 + 2e-7) * (if k = 1 then 3.0e-4 else 3.5e-12) + 4e-16) *
        T'.pl.varpiS k := by
      have hψϖ : ψ₀ * T'.pl.varpiS k ≤ 1 / 100 * T'.pl.varpiS k :=
        mul_le_mul_of_nonneg_right hψ100 hϖpos.le
      have h4 : 4 * δM ≤ 4e-16 * T'.pl.varpiS k := by linarith
      have h5 := mul_le_mul_of_nonneg_left hlin (show (0 : ℝ) ≤ 1 + 2e-7 by norm_num)
      linarith [hΛu, h4, h5]
    exact le_of_mul_le_mul_right h1 hϖpos
  have hηfin : |ηv| ≤ (1 + 2e-7) * (if k = 1 then 5e-11 else 6e-12) + 3.4e-11 := by
    have h1 : |ηv| * T'.pl.varpiS k ≤ ((1 + 2e-7) * (if k = 1 then 5e-11 else 6e-12) + 3.4e-11) *
        T'.pl.varpiS k := by
      have h2 : ψ₀ * (3 * δM) + ψ₀ * (1e-11 * (3.3 * T'.pl.sigmaFlat k)) + 49 * δM / ψ₀ ≤
          3.4e-11 * T'.pl.varpiS k := by
        have h3 : 49 * δM / ψ₀ ≤ 49e-14 * T'.pl.varpiS k := by
          rw [div_le_iff₀ hψ₀]; linarith
        have hψϖ : ψ₀ * T'.pl.varpiS k ≤ 1 / 100 * T'.pl.varpiS k :=
          mul_le_mul_of_nonneg_right hψ100 hϖpos.le
        have h4a : ψ₀ * δM ≤ 1 / 100 * δM := mul_le_mul_of_nonneg_right hψ100 hδM0
        linarith
      have h6 := mul_le_mul_of_nonneg_left hadd (show (0 : ℝ) ≤ 1 + 2e-7 by norm_num)
      linarith [hηb, h2, h6]
    exact le_of_mul_le_mul_right h1 hϖpos
  exact ⟨hΛfin, hηfin⟩

/-- The same error bound for the derivative field of the parent node background. -/
private theorem manR_sweep_aux_bound (T' : TowerData g κc Pr) (k : ℕ) (hκ : 0 < κc)
    (eps : ℕ → ℝ) (u δM : ℝ)
    (hψ₀ : 0 < T'.pl.psi0 (k + 1)) (hψ100 : T'.pl.psi0 (k + 1) ≤ 1 / 100)
    (hAms : 0 < T'.pl.Agrad k (T'.pl.manStart (k + 1))) (hϖpos : 0 < T'.pl.varpiS k)
    (hΩms : T'.pl.Omega k (T'.pl.manStart (k + 1)) = 0)
    (hwu : T'.pl.xiN k u ≠ 0) (hDu : inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u) ≠ 0)
    (hCu : T'.pl.childC k u = T'.pl.psi0 (k + 1) *
      (inner ℝ (T'.pl.xiN (k + 1) u) (T'.pl.xiN k u) /
        inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u)))
    (hcap : |T'.pl.childC k u| ≤ 7) (hxi0 : ∀ i, i ≤ k → T'.pl.xi i u ≠ 0)
    (hlin : 2 * eps k * T'.pl.sigmaFlat k +
        (∑ i ∈ Finset.range k, (|T'.pl.Omega i u| *
            |2 * inner ℝ (Tower.unitVec (T'.pl.xi i u)) (Tower.unitVec (T'.pl.xi k u)) *
              inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp (Tower.unitVec (T'.pl.xi k u)))| +
          2 * eps i * T'.pl.sigmaFlat i))
      ≤ (if k = 1 then 3.0e-4 else 3.5e-12) * T'.pl.varpiS k)
    (hadd : T'.pl.psi0 (k + 1) * (eps k * T'.pl.sigmaFlat k +
        ∑ i ∈ Finset.range k, (|T'.pl.Omega i u| + 2 * eps i * T'.pl.sigmaFlat i)) +
      49 * (eps k * T'.pl.sigmaFlat k * T'.pl.N k ^ (-(1 / 2 : ℝ))) / T'.pl.psi0 (k + 1)
      ≤ (if k = 1 then 5e-11 else 6e-12) * T'.pl.varpiS k)
    (hjets : ∀ i, i ≤ k → SiteJetBoundsRing T' eps i u)
    (hEsn : ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u - fderiv ℝ (T'.pl.uL k u) 0‖ ≤ δM)
    (hEkn : ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ δM)
    (hcr0 : T'.pl.LeverCross eps k u) (hconjB : |T'.conjFactor k u - 1| ≤ 1e-11)
    (hΩk : |T'.pl.Omega k u| ≤ 3.3 * T'.pl.sigmaFlat k)
    (hσflat : T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k ≤ (1 + 1e-6) * T'.pl.varpiS k)
    (hδMϖ : δM ≤ 1e-14 * T'.pl.psi0 (k + 1) * T'.pl.varpiS k) :
    |-((inner ℝ (T'.pl.xiN k u) (((T'.nbg (k + 1) u).D u - (T'.nbg k u).D u) (T'.pl.xiN k u)) -
          inner ℝ (perp (T'.pl.xiN k u))
                (((T'.nbg (k + 1) u).D u - (T'.nbg k u).D u) (perp (T'.pl.xiN k u)))) +
        (inner ℝ (T'.pl.xiN k u) ((T'.nbg k u).D u (T'.pl.xiN k u)) -
          inner ℝ (perp (T'.pl.xiN k u)) ((T'.nbg k u).D u (perp (T'.pl.xiN k u))))) /
        (‖T'.pl.xiN k u‖ ^ 2 * T'.pl.varpiS k)| ≤
                (1 + 2e-7) * (if k = 1 then 3.0e-4 else 3.5e-12) + 4e-16 ∧
    |T'.pl.psi0 (k + 1) *
          (((-(inner ℝ (T'.pl.xiN (k + 1) u) ((T'.nbg (k + 1) u).D u (T'.pl.xiN k u))) -
                inner ℝ ((T'.nbg k u).D u (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u)) *
              inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u) -
            inner ℝ (T'.pl.xiN (k + 1) u) (T'.pl.xiN k u) *
              (inner ℝ (T'.pl.xiN (k + 1) u) ((T'.nbg (k + 1) u).D u (perp (T'.pl.xiN k u))) -
                inner ℝ ((T'.nbg k u).D u (perp (T'.pl.xiN (k + 1) u))) (T'.pl.xiN k u))) /
            inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u) ^ 2) / T'.pl.varpiS k -
        (T'.pl.Omega k u - T'.pl.Omega k (T'.pl.manStart (k + 1))) /
          Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) -
        -((inner ℝ (T'.pl.xiN k u) (((T'.nbg (k + 1) u).D u - (T'.nbg k u).D u) (T'.pl.xiN k u)) -
              inner ℝ (perp (T'.pl.xiN k u))
                (((T'.nbg (k + 1) u).D u - (T'.nbg k u).D u) (perp (T'.pl.xiN k u)))) +
            (inner ℝ (T'.pl.xiN k u) ((T'.nbg k u).D u (T'.pl.xiN k u)) -
              inner ℝ (perp (T'.pl.xiN k u)) ((T'.nbg k u).D u (perp (T'.pl.xiN k u))))) /
            (‖T'.pl.xiN k u‖ ^ 2 * T'.pl.varpiS k) * T'.pl.childC k u| ≤
      (1 + 2e-7) * (if k = 1 then 5e-11 else 6e-12) + 3.4e-11 :=
  realisedBox_of_dressedManoeuvreRing_aux_bound T' k hκ eps u δM ((T'.nbg k u).D u)
        ((T'.nbg (k + 1) u).D u) hψ₀
    hψ100 hAms hϖpos hΩms hwu hDu hCu hcap hxi0 hlin hadd hjets hEsn hEkn hcr0 hconjB
        hΩk hσflat hδMϖ

/-- The linear law of the child coordinate during the manoeuvre: up to `U` there are `C¹` functions
`Λf`, `ηf` with
`childC' / varpiS - (Omega k - Omega k (manStart)) / √(κc Agrad k (manStart)) = Λf childC + ηf`,
where `|Λf| ≤ 3.1·10⁻⁴` and `|ηf| ≤ 9·10⁻¹¹` for `k = 1`, and `|Λf| ≤ 3.9·10⁻¹²` for `k ≥ 2`. -/
theorem manR_sweep
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁) (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁) (htk : T.pl.t k < ts)
    (helapsed : T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k ts ≤ sv + c.D + 1 / 20)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (hcar : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s)
    (hgrow : ∀ s ∈ Ioc (T.pl.t k) ts, (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k s)
    (hms : T'.pl.manStart (k + 1) ≤ ts)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k)
    (hexc : ∀ t' ∈ Icc (T.pl.t k) ts, (t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0) ∧
      (T'.pl.manStart (k + 1) ≤ t' → |T'.pl.tauTilt k t'| < Real.pi / 2))
    (δE δM : ℝ)
    (hδM : T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1)) ≤ δM ∧
      δM ≤ δE ∧ δM ≤ 1e-14 * T'.pl.psi0 (k + 1) * T'.pl.varpiS k ∧ δM ≤ 1e-12 * T'.pl.psi0 (k + 1))
    (hEsep : ∀ u ∈ Ioc (T.pl.t k) ts, ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u -
      fderiv ℝ (T'.pl.uL k u) 0‖ ≤ δM)
    (hEk : ∀ u ∈ Ioc (T.pl.t k) ts, ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ δM)
    (hhessΓ : ∀ m', m' = k ∨ m' = k + 1 → ∀ u ∈ Ioc (T.pl.t k) ts,
      ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m' u),
      DifferentiableAt ℝ (T'.GamFlat m' u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat m' u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m' u)) x‖ ≤ T'.gaugeL Cn m')
    (hκC : ∀ u ∈ Icc (T.pl.t k) ts, |(T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) - 1| ≤ 1e-6 ∧
      |(T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u) - 1| ≤ 1e-6)
    (hcross : ∀ s ∈ Ioc (T.pl.t k) ts, T'.pl.LeverCross (T'.epsJRing Cε) k s)
    (hthrConj : 8 * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k +
        T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) * g.r₀⁻¹ ≤ 1e-11)
    (U : ℝ) (hU : U ∈ Icc (T'.pl.manStart (k + 1)) ts)
    (hcapU : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, |T'.pl.childC k u| ≤ 7)
    (hlevU : ∀ u ∈ Icc (T.pl.t k) U, 0 < inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u))
    (hkhatU : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, 1 / 2 ≤ T'.pl.khat k u) :
    T'.pl.Omega k (T'.pl.manStart (k + 1)) = 0 ∧
    ∃ Λf ηf : ℝ → ℝ, ContDiffOn ℝ 1 Λf (Icc (T'.pl.manStart (k + 1)) U) ∧
          ContDiffOn ℝ 1 ηf (Icc (T'.pl.manStart (k + 1)) U) ∧
      (∀ u ∈ Ioo (T'.pl.manStart (k + 1)) U, DifferentiableAt ℝ (T'.pl.childC k) u ∧
        deriv (T'.pl.childC k) u / T'.pl.varpiS k -
            (T'.pl.Omega k u - T'.pl.Omega k (T'.pl.manStart (k + 1))) /
              Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) =
          Λf u * T'.pl.childC k u + ηf u) ∧
      (∀ u ∈ Icc (T'.pl.manStart (k + 1)) U,
        (k = 1 → |Λf u| ≤ 3.1e-4 ∧ |ηf u| ≤ 9e-11) ∧
          (2 ≤ k → |Λf u| ≤ 3.9e-12 ∧ |ηf u| ≤ 9e-11)) := by
  obtain ⟨hκ, hk, htk', htms, hink, hinc, -, -, -, -, -, -, -, -, -, hxik, -, -, hAms, hψ₀, hψ1,
      hϖpos, htrk, htrc, hconjB, -, hΩms,
      -, -, -, _, hΩC, hξkC, hξcC, hDkC, hDcC, -, -, -, -, -, -, -, -, -, hCCU⟩ :=
    manR_laws K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext hD c T' t₁ hrun
      hB' hreg ts hts htk hrec hcar hgrow hms hexc δE δM hδM hhessΓ hκC hthrConj
  obtain ⟨hbud, -, -, -, -⟩ :=
    manR_budget K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext hD c T' t₁
      hrun hB' hreg ts hts htk helapsed hov
      hrec hcar hgrow hms haman hexc U hU hcapU hlevU hkhatU
  refine ⟨hΩms, ?_⟩
  have hmsU : T'.pl.manStart (k + 1) ≤ U := hU.1
  have hUts : U ≤ ts := hU.2
  have hσpos : 0 < Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) :=
    Real.sqrt_pos.2 (mul_pos hκ hAms)
  have hϖ : T'.pl.varpiS k =
      T'.pl.psi0 (k + 1) * Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) := rfl
  have hJsub : Icc (T.pl.t k) U ⊆ Icc (T.pl.t k) ts := Icc_subset_Icc le_rfl hUts
  have hIccsub : Icc (T'.pl.manStart (k + 1)) U ⊆ Icc (T.pl.t k) U := Icc_subset_Icc htms.le le_rfl
  have hIccsubS : Icc (T'.pl.manStart (k + 1)) U ⊆ Icc (T.pl.t k) ts := hIccsub.trans hJsub
  have hden : ∀ u ∈ Icc (T.pl.t k) U,
      inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u) ≠ 0 := by
    intro u hu
    have hl := hlevU u hu
    have hw : T'.pl.xiN k u ≠ 0 := by
      intro h0; rw [h0, inner_zero_right] at hl; exact lt_irrefl _ hl
    rw [inner_smul_right]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hw)) hl.ne'
  have hCC : ContDiffOn ℝ 1 (T'.pl.childC k) (Icc (T.pl.t k) U) :=
    hCCU U ⟨htms.le.trans hmsU, hUts⟩ hlevU
  have hperpC : ContDiff ℝ 1 (perp : R2 → R2) := by
    have : (perp : R2 → R2) = fun v ↦ (-(v 1)) • e 0 + (v 0) • e 1 := rfl
    rw [this]
    have h1 : ContDiff ℝ 1 (fun v : R2 ↦ v 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
    have h0 : ContDiff ℝ 1 (fun v : R2 ↦ v 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
    exact (h1.neg.smul contDiff_const).add (h0.smul contDiff_const)
  set ξf : ℝ → R2 := T'.pl.xiN (k + 1)
  set wf : ℝ → R2 := T'.pl.xiN k
  set A₀ : ℝ → (R2 →L[ℝ] R2) := fun u ↦ (T'.nbg k u).D u
  set A₁ : ℝ → (R2 →L[ℝ] R2) := fun u ↦ (T'.nbg (k + 1) u).D u
  set Nf : ℝ → ℝ := fun u ↦ inner ℝ (ξf u) (wf u)
  set Df : ℝ → ℝ := fun u ↦ inner ℝ (perp (ξf u)) (wf u)
  set raw : ℝ → ℝ := fun u ↦
    ((-(inner ℝ (ξf u) (A₁ u (wf u))) - inner ℝ (A₀ u (ξf u)) (wf u)) * Df u
      - Nf u * (inner ℝ (ξf u) (A₁ u (perp (wf u))) - inner ℝ (A₀ u (perp (ξf u))) (wf u))) /
        Df u ^ 2
  set T25 : ℝ → ℝ := fun u ↦
    (inner ℝ (wf u) ((A₁ u - A₀ u) (wf u)) - inner ℝ (perp (wf u)) ((A₁ u - A₀ u) (perp (wf u))))
      + (inner ℝ (wf u) (A₀ u (wf u)) - inner ℝ (perp (wf u)) (A₀ u (perp (wf u))))
  set ψ₀ : ℝ := T'.pl.psi0 (k + 1)
  set σ : ℝ := Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1)))
  set Λf : ℝ → ℝ := fun u ↦ -(T25 u) / (‖wf u‖ ^ 2 * T'.pl.varpiS k)
  set ηf : ℝ → ℝ := fun u ↦
    ψ₀ * raw u / T'.pl.varpiS k - (T'.pl.Omega k u - T'.pl.Omega k (T'.pl.manStart (k + 1))) / σ -
      Λf u * T'.pl.childC k u with hηf
  have hw0 : ∀ u ∈ Icc (T.pl.t k) U, wf u ≠ 0 :=
    fun u hu ↦ hxik u ⟨hink.trans hu.1, hu.2.trans (hUts.trans hts.2)⟩
  have hD0 : ∀ u ∈ Icc (T.pl.t k) U, Df u ≠ 0 := fun u hu ↦ (hlevU u hu).ne'
  have hCeq : ∀ s ∈ Icc (T'.pl.tIn k) t₁, T'.pl.childC k s = ψ₀ * (Nf s / Df s) := by
    intro s hs
    have hr : (‖wf s‖)⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (hxik s hs))
    change T'.pl.psi0 (k + 1) * inner ℝ (T'.pl.xiN (k + 1) s)
        ((‖T'.pl.xiN k s‖)⁻¹ • T'.pl.xiN k s) /
        inner ℝ (perp (T'.pl.xiN (k + 1) s)) ((‖T'.pl.xiN k s‖)⁻¹ • T'.pl.xiN k s) = _
    rw [inner_smul_right, inner_smul_right, mul_div_assoc, mul_div_mul_left _ _ hr]
  have hξC' : ContDiffOn ℝ 1 ξf (Icc (T.pl.t k) U) := hξcC.mono hJsub
  have hwC' : ContDiffOn ℝ 1 wf (Icc (T.pl.t k) U) := hξkC.mono hJsub
  have hDkC' : ContDiffOn ℝ 1 A₀ (Icc (T.pl.t k) U) := hDkC.mono hJsub
  have hDcC' : ContDiffOn ℝ 1 A₁ (Icc (T.pl.t k) U) := hDcC.mono hJsub
  have hpξ : ContDiffOn ℝ 1 (fun u ↦ perp (ξf u)) (Icc (T.pl.t k) U) := hperpC.comp_contDiffOn hξC'
  have hpw : ContDiffOn ℝ 1 (fun u ↦ perp (wf u)) (Icc (T.pl.t k) U) := hperpC.comp_contDiffOn hwC'
  have hNC : ContDiffOn ℝ 1 Nf (Icc (T.pl.t k) U) := hξC'.inner ℝ hwC'
  have hDC : ContDiffOn ℝ 1 Df (Icc (T.pl.t k) U) := hpξ.inner ℝ hwC'
  have hrawC : ContDiffOn ℝ 1 raw (Icc (T.pl.t k) U) := by
    have h1 := hξC'.inner ℝ (hDcC'.clm_apply hwC')
    have h2 := (hDkC'.clm_apply hξC').inner ℝ hwC'
    have h3 := hξC'.inner ℝ (hDcC'.clm_apply hpw)
    have h4 := (hDkC'.clm_apply hpξ).inner ℝ hwC'
    exact (((h1.neg.sub h2).mul hDC).sub (hNC.mul (h3.sub h4))).div (hDC.pow 2) fun u hu ↦
        pow_ne_zero 2 (hD0 u hu)
  have hT25C : ContDiffOn ℝ 1 T25 (Icc (T.pl.t k) U) := by
    have hG := hDcC'.sub hDkC'
    have h5 := hwC'.inner ℝ (hG.clm_apply hwC')
    have h6 := hpw.inner ℝ (hG.clm_apply hpw)
    have h7 := hwC'.inner ℝ (hDkC'.clm_apply hwC')
    have h8 := hpw.inner ℝ (hDkC'.clm_apply hpw)
    exact (h5.sub h6).add (h7.sub h8)
  have hΛ' : ContDiffOn ℝ 1 Λf (Icc (T.pl.t k) U) := by
    refine hT25C.neg.div ((hwC'.norm_sq ℝ).mul contDiffOn_const) ?_
    intro u hu
    exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (hw0 u hu))) hϖpos.ne'
  have hΛC : ContDiffOn ℝ 1 Λf (Icc (T'.pl.manStart (k + 1)) U) := hΛ'.mono hIccsub
  have hηC : ContDiffOn ℝ 1 ηf (Icc (T'.pl.manStart (k + 1)) U) :=
    ((((contDiffOn_const.mul hrawC).div_const _).sub
      (((hΩC.mono hJsub).sub contDiffOn_const).div_const _)).sub
      (hΛ'.mul hCC)).mono hIccsub
  have hid : ∀ u ∈ Ioo (T'.pl.manStart (k + 1)) U, HasDerivAt (T'.pl.childC k) (ψ₀ * raw u) u := by
    intro u hu
    have huk : u ∈ Ioo (T.pl.t k) t₁ := ⟨htms.trans hu.1, lt_of_lt_of_le hu.2 (hUts.trans hts.2)⟩
    have huc : Icc (T'.pl.tIn (k + 1)) t₁ ∈ nhds u := by rw [hinc]; exact Icc_mem_nhds huk.1 huk.2
    have hukn : Icc (T'.pl.tIn k) t₁ ∈ nhds u := Icc_mem_nhds (lt_of_le_of_lt hink huk.1) huk.2
    have hξ' : HasDerivAt ξf (-(ContinuousLinearMap.adjoint (A₁ u) (ξf u))) u :=
      (htrc u (by rw [hinc]; exact ⟨huk.1.le, huk.2.le⟩)).hasDerivAt huc
    have hw' : HasDerivAt wf (-(ContinuousLinearMap.adjoint (A₀ u) (wf u))) u :=
      (htrk u ⟨hink.trans huk.1.le, huk.2.le⟩).hasDerivAt hukn
    have hc := Tower.reduced_dressed_prefix_aux_sweep_c hξ' hw' (hD0 u ⟨huk.1.le, hu.2.le⟩)
    have hev : T'.pl.childC k =ᶠ[nhds u] fun s ↦
        ψ₀ * (inner ℝ (ξf s) (wf s) / inner ℝ (perp (ξf s)) (wf s)) := by
      filter_upwards [hukn] with s hs
      exact hCeq s hs
    exact (hc.const_mul ψ₀).congr_of_eventuallyEq hev
  refine ⟨Λf, ηf, hΛC, hηC, fun u hu ↦ ⟨(hid u hu).differentiableAt, ?_⟩, ?_⟩
  · rw [(hid u hu).deriv, hηf]
    simp only []
    ring
  · intro u hu
    have huJ : u ∈ Icc (T.pl.t k) U := hIccsub hu
    have huS : u ∈ Icc (T.pl.t k) ts := hIccsubS hu
    have huIoc : u ∈ Ioc (T.pl.t k) ts := ⟨lt_of_lt_of_le htms hu.1, hu.2.trans hUts⟩
    obtain ⟨hcap, hxi0, hlin, hadd⟩ := hbud u hu
    obtain ⟨hcondu, -, hjets⟩ := hrec u huS
    have hwu : wf u ≠ 0 := hw0 u huJ
    have hDu : Df u ≠ 0 := hD0 u huJ
    have hCu : T'.pl.childC k u = ψ₀ * (Nf u / Df u) :=
      hCeq u ⟨hink.trans huJ.1, huJ.2.trans (hUts.trans hts.2)⟩
    have hΩk : |T'.pl.Omega k u| ≤ 3.3 * T'.pl.sigmaFlat k :=
      (hcondu.2.2.1 k hk le_rfl).1.Omega_le u ⟨hink.trans huJ.1, le_rfl⟩ (by rw [htk']; exact huJ.1)
    have hσflat : T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k ≤ (1 + 1e-6) * T'.pl.varpiS k := by
      obtain ⟨hcondms, -, -⟩ := hrec (T'.pl.manStart (k + 1)) ⟨htms.le, hms⟩
      have hAw := (hcondms.2.2.2.2.1 (T'.pl.manStart (k + 1)) ⟨htms.le, le_rfl⟩).1
      have hAf : 0 < T'.pl.Aflat k := by
        by_contra hle
        push Not at hle
        have hAg : 0 ≤ T'.pl.Agrad k (T'.pl.manStart (k + 1)) := by
          unfold Tower.TowerData.Agrad; positivity
        have hq : T'.pl.Agrad k (T'.pl.manStart (k + 1)) / T'.pl.Aflat k ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos hAg hle
        linarith [Real.exp_pos (-(1e-6 : ℝ))]
      have hA1 : Real.exp (-(1e-6 : ℝ)) * T'.pl.Aflat k ≤
          T'.pl.Agrad k (T'.pl.manStart (k + 1)) := by
        rw [le_div_iff₀ hAf] at hAw; exact hAw
      have he6 : (1 : ℝ) ≤ (1 + 1e-6) ^ 2 * Real.exp (-(1e-6 : ℝ)) := by cega
      have hκA : κc * T'.pl.Aflat k ≤
          (1 + 1e-6) ^ 2 * (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) := by
        have h0 : 0 ≤ κc * T'.pl.Aflat k := (mul_pos hκ hAf).le
        calc κc * T'.pl.Aflat k ≤ κc * T'.pl.Aflat k * ((1 + 1e-6) ^ 2 * Real.exp (-(1e-6 : ℝ))) :=
              le_mul_of_one_le_right h0 he6
          _ = (1 + 1e-6) ^ 2 * (κc * (Real.exp (-(1e-6 : ℝ)) * T'.pl.Aflat k)) := by ring
          _ ≤ (1 + 1e-6) ^ 2 * (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA1 hκ.le) (by positivity)
      have hσ2 : (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ^ 2 ≤
          ((1 + 1e-6) * T'.pl.varpiS k) ^ 2 := by
        rw [hϖ, mul_pow, mul_pow, mul_pow]
        unfold Tower.TowerData.sigmaFlat
        rw [Real.sq_sqrt (mul_pos hκ hAf).le, Real.sq_sqrt (mul_pos hκ hAms).le]
        have hψ2 : 0 ≤ T'.pl.psi0 (k + 1) ^ 2 := sq_nonneg _
        calc T'.pl.psi0 (k + 1) ^ 2 * (κc * T'.pl.Aflat k)
            ≤ T'.pl.psi0 (k + 1) ^ 2 *
              ((1 + 1e-6) ^ 2 * (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1)))) :=
              mul_le_mul_of_nonneg_left hκA hψ2
          _ = _ := by ring
      have hnn1 : 0 ≤ T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k := by
        unfold Tower.TowerData.sigmaFlat; exact mul_nonneg hψ₀.le (Real.sqrt_nonneg _)
      have hnn2 : 0 ≤ (1 + 1e-6) * T'.pl.varpiS k := by positivity
      exact (pow_le_pow_iff_left₀ hnn1 hnn2 two_ne_zero).1 hσ2
    obtain ⟨hΛfin, hηfin⟩ := manR_sweep_aux_bound T' k hκ (T'.epsJRing Cε) u δM hψ₀ hψ1 hAms hϖpos
        hΩms hwu hDu hCu hcap hxi0
      hlin hadd hjets (hEsep u huIoc) (hEk u huIoc) (hcross u huIoc) (hconjB u huS) hΩk
        hσflat hδM.2.2.1
    have hΛeq :
        Λf u =
        -((inner ℝ (wf u) ((A₁ u - A₀ u) (wf u)) -
          inner ℝ (perp (wf u)) ((A₁ u - A₀ u) (perp (wf u)))) +
        (inner ℝ (wf u) (A₀ u (wf u)) - inner ℝ (perp (wf u)) (A₀ u (perp (wf u))))) / (‖wf u‖ ^ 2 *
          T'.pl.varpiS k) := rfl
    constructor
    · intro hk1
      rw [ite_eq_left hk1] at hΛfin hηfin
      constructor
      · rw [hΛeq]; linarith
      · linarith
    · intro hk2
      have hk1 : ¬ k = 1 := by omega
      rw [ite_eq_right hk1] at hΛfin hηfin
      constructor
      · rw [hΛeq]; linarith
      · linarith

/-- Core of `reduced_dressed_prefixR`: in slow time the child coordinate `zOf k` solves the dressed
reduced equation with a `C¹` dressing in the realised box, whose second coefficient `1 + ε₂` is the
normalised feed of the child background. -/
private theorem reduced_dressed_prefixR_aux_core (T' : TowerData g κc Pr) (hκ : 0 < κc) (U : ℝ)
    (hU : T'.pl.manStart (k + 1) ≤ U)
    (hAms : 0 < T'.pl.Agrad k (T'.pl.manStart (k + 1))) (hψ₀ : 0 < T'.pl.psi0 (k + 1))
    (hA4c : 0 < T'.pl.Aflat4 (k + 1))
    (hxik : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, T'.pl.xiN k u ≠ 0)
    (hφ : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, -(Real.pi / 2) < T'.pl.phiAng k u)
    (hlevel : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, 0 <
      inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u))
    (hAC : ContDiffOn ℝ 1 (T'.pl.Agrad k) (Icc (T'.pl.manStart (k + 1)) U))
    (hΩC : ContDiffOn ℝ 1 (T'.pl.Omega k) (Icc (T'.pl.manStart (k + 1)) U))
    (hξkC : ContDiffOn ℝ 1 (T'.pl.xiN k) (Icc (T'.pl.manStart (k + 1)) U))
    (hξcC : ContDiffOn ℝ 1 (T'.pl.xiN (k + 1)) (Icc (T'.pl.manStart (k + 1)) U))
    (hGC : ContDiffOn ℝ 1 (fun u ↦ (T'.nbg (k + 1) u).G u) (Icc (T'.pl.manStart (k + 1)) U))
    (hCC : ContDiffOn ℝ 1 (T'.pl.childC k) (Icc (T'.pl.manStart (k + 1)) U))
    (hgrC : ContDiffOn ℝ 1 (T'.pl.growth (k + 1)) (Icc (T'.pl.manStart (k + 1)) U))
    (hwhC : ContDiffOn ℝ 1 (T'.pl.whatD (k + 1)) (Icc (T'.pl.manStart (k + 1)) U))
    (hκkC : ContDiffOn ℝ 1 (fun u ↦ (T'.nbg k u).kappaC u) (Icc (T'.pl.manStart (k + 1)) U))
    (hκcC : ContDiffOn ℝ 1 (fun u ↦ (T'.nbg (k + 1) u).kappaC u) (Icc (T'.pl.manStart (k + 1)) U))
    (hcjkC : ContDiffOn ℝ 1 (T'.conjFactor k) (Icc (T'.pl.manStart (k + 1)) U))
    (hcjcC : ContDiffOn ℝ 1 (T'.conjFactor (k + 1)) (Icc (T'.pl.manStart (k + 1)) U))
    (hcjpos : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, 0 < T'.conjFactor k u ∧
      0 < T'.conjFactor (k + 1) u)
    (hlever : ∀ u ∈ Ioo (T'.pl.manStart (k + 1)) U, HasDerivAt (T'.pl.Omega k)
      (κc * T'.pl.Agrad k u * Real.sin (T'.pl.tauTilt k u) *
        ((T'.nbg k u).kappaC u / (κc * T'.conjFactor k u))) u)
    (hchild : ∀ u ∈ Ioo (T'.pl.manStart (k + 1)) U,
      HasDerivAt (T'.pl.growth (k + 1)) (Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) *
        T'.conjFactor (k + 1) u *
        (-(inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((T'.nbg (k + 1) u).G u)) /
          (‖T'.pl.xiN (k + 1) u‖ ^ 2 * T'.pl.Aflat4 (k + 1))) *
        T'.pl.whatD (k + 1) u) u ∧
      HasDerivAt (T'.pl.whatD (k + 1)) (Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) *
        ((T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u)) * (T'.pl.xiN (k + 1) u) 0 *
        T'.pl.growth (k + 1) u) u)
    (Λf ηf : ℝ → ℝ) (hΛC : ContDiffOn ℝ 1 Λf (Icc (T'.pl.manStart (k + 1)) U))
    (hηC : ContDiffOn ℝ 1 ηf (Icc (T'.pl.manStart (k + 1)) U))
    (hsweepI : ∀ u ∈ Ioo (T'.pl.manStart (k + 1)) U, DifferentiableAt ℝ (T'.pl.childC k) u ∧
      deriv (T'.pl.childC k) u / T'.pl.varpiS k -
          (T'.pl.Omega k u - T'.pl.Omega k (T'.pl.manStart (k + 1))) /
            Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) =
        Λf u * T'.pl.childC k u + ηf u)
    (est1 box1 estΛ boxΛ estη boxη : ℝ) (hμ1 : est1 < box1) (hμΛ : estΛ < boxΛ) (hμη : estη < boxη)
    (hsweepB : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, |Λf u| ≤ estΛ ∧ |ηf u| ≤ estη)
    (heps : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U,
      |(T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) *
            (T'.pl.Agrad k u / T'.pl.Agrad k (T'.pl.manStart (k + 1))) - 1| ≤ est1 ∧
      |Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) * T'.conjFactor (k + 1) u *
            (-(inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((T'.nbg (k + 1) u).G u)) /
              (‖T'.pl.xiN (k + 1) u‖ ^ 2 * T'.pl.Aflat4 (k + 1))) *
            feedDen (T'.pl.psi0 (k + 1)) (T'.pl.childC k u) /
              (T'.pl.psi0 (k + 1) * T'.pl.levelScale k * T'.pl.varpiS k) - 1| ≤ est1 ∧
      |T'.pl.psi0 (k + 1) * T'.pl.levelScale k * Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) *
            ((T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u)) *
            T'.pl.khat k u / T'.pl.varpiS k - 1| ≤ est1) :
    ∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (∀ s, |d.ε₁ s| ≤ box1) ∧ (∀ s, |d.ε₂ s| ≤ box1) ∧
          (∀ s, |d.ε₃ s| ≤ box1) ∧
      (∀ s, |d.Λ s| ≤ boxΛ) ∧ (∀ s, |d.ηadd s| ≤ boxη) ∧
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun s ↦
          T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1))
        (T'.pl.zOf k) 0 (T'.pl.slow k U) ∧
      (∀ s ∈ Ioc 0 (T'.pl.slow k U), 1 + d.ε₂ s =
      Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) * T'.conjFactor (k + 1) (T'.pl.ofSlow k s) *
        (-(inner ℝ (perp (T'.pl.xiN (k + 1) (T'.pl.ofSlow k s)))
          ((T'.nbg (k + 1) (T'.pl.ofSlow k s)).G (T'.pl.ofSlow k s))) /
          (‖T'.pl.xiN (k + 1) (T'.pl.ofSlow k s)‖ ^ 2 * T'.pl.Aflat4 (k + 1))) *
        feedDen (T'.pl.psi0 (k + 1)) (T'.pl.childC k (T'.pl.ofSlow k s)) /
          (T'.pl.psi0 (k + 1) * T'.pl.levelScale k * T'.pl.varpiS k)) := by
  set ms := T'.pl.manStart (k + 1)
  set ψ₀ := T'.pl.psi0 (k + 1)
  set σ := Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1)))
  have hσpos : 0 < σ := Real.sqrt_pos.2 (mul_pos hκ hAms)
  have hσ2 : σ ^ 2 = κc * T'.pl.Agrad k ms := Real.sq_sqrt (mul_pos hκ hAms).le
  have hϖ : T'.pl.varpiS k = ψ₀ * σ := rfl
  have hϖpos : 0 < T'.pl.varpiS k := by rw [hϖ]; exact mul_pos hψ₀ hσpos
  have hψ0 : ψ₀ ≠ 0 := hψ₀.ne'
  set S := T'.pl.slow k U
  have hSeq : S = T'.pl.varpiS k * (U - ms) := rfl
  have hofs : ∀ s, T'.pl.ofSlow k s = ms + s / T'.pl.varpiS k := fun s ↦ rfl
  obtain ⟨he1ms, -, -⟩ := heps ms ⟨le_rfl, hU⟩
  obtain ⟨hΛms, hηms⟩ := hsweepB ms ⟨le_rfl, hU⟩
  have hbox1nn : 0 ≤ box1 := by grind
  have hboxΛnn : 0 ≤ boxΛ := by linarith [abs_nonneg (Λf ms)]
  have hboxηnn : 0 ≤ boxη := by linarith [abs_nonneg (ηf ms)]
  rcases eq_or_lt_of_le hU with hdeg | hlt
  · have hS00 : S = 0 := by rw [hSeq, ← hdeg]; simp
    refine ⟨ReducedSystem.Dressing.trivial,
        ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const, contDiff_const⟩,
      fun s ↦ by simpa [ReducedSystem.Dressing.trivial] using hbox1nn, fun s ↦ by
        simpa [ReducedSystem.Dressing.trivial] using hbox1nn,
      fun s ↦ by simpa [ReducedSystem.Dressing.trivial] using hbox1nn, fun s ↦ by
        simpa [ReducedSystem.Dressing.trivial] using hboxΛnn,
      fun s ↦ by simpa [ReducedSystem.Dressing.trivial] using hboxηnn, ⟨?_, ?_⟩, ?_⟩
    · rw [hS00, Icc_self]; exact continuousOn_singleton _ _
    · intro s hs; rw [hS00] at hs; exact absurd hs.1 (not_lt.2 hs.2.le)
    · intro s hs; rw [hS00] at hs; exact absurd hs.1 (not_lt.2 hs.2)
  have hSpos : 0 < S := by rw [hSeq]; exact mul_pos hϖpos (by linarith)
  have ht_mem : ∀ s ∈ Icc 0 S, T'.pl.ofSlow k s ∈ Icc ms U := by
    intro s hs
    rw [hofs]
    constructor
    · have : 0 ≤ s / T'.pl.varpiS k := div_nonneg hs.1 hϖpos.le
      linarith
    · have : s / T'.pl.varpiS k ≤
          U - ms := by rw [div_le_iff₀ hϖpos]; rw [hSeq] at hs; linarith [hs.2]
      linarith
  have ht_mem' : ∀ s ∈ Ioo 0 S, T'.pl.ofSlow k s ∈ Ioo ms U := by
    intro s hs
    rw [hofs]
    constructor
    · have : 0 < s / T'.pl.varpiS k := div_pos hs.1 hϖpos
      linarith
    · have : s / T'.pl.varpiS k <
          U - ms := by rw [div_lt_iff₀ hϖpos]; rw [hSeq] at hs; linarith [hs.2]
      linarith
  have hder_of : ∀ s, HasDerivAt (T'.pl.ofSlow k) (T'.pl.varpiS k)⁻¹ s := by
    intro s
    have h := ((hasDerivAt_id s).div_const (T'.pl.varpiS k)).const_add ms
    simp only [one_div] at h
    exact h
  have hmaps : MapsTo (T'.pl.ofSlow k) (Icc 0 S) (Icc ms U) := fun s hs ↦ ht_mem s hs
  have hofC : ContDiff ℝ 1 (T'.pl.ofSlow k) := by
    have : T'.pl.ofSlow k = fun s ↦ ms + s / T'.pl.varpiS k := funext hofs
    rw [this]; exact contDiff_const.add (contDiff_id.div_const _)
  have hlampos : 0 < T'.pl.levelScale k := by
    unfold Tower.TowerData.levelScale
    refine div_pos hσpos (mul_pos (Real.sqrt_pos.2 (mul_pos hκ hA4c)) ?_)
    have hl := hlevel ms ⟨le_rfl, hU⟩
    have hw : T'.pl.xiN k ms ≠ 0 := by
      intro h0; rw [h0, inner_zero_right] at hl; exact lt_irrefl _ hl
    rw [inner_smul_right]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 hw)) hl
  set lam : ℝ := T'.pl.levelScale k
  have hμ1' : 0 < box1 - est1 := by linarith
  have hμΛ' : 0 < boxΛ - estΛ := by linarith
  have hμη' : 0 < boxη - estη := by linarith
  set σc : ℝ := Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) with hσc
  set aT : ℝ → ℝ := fun u ↦ -(inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((T'.nbg (k + 1) u).G u)) /
    (‖T'.pl.xiN (k + 1) u‖ ^ 2 * T'.pl.Aflat4 (k + 1)) with haT
  set DT : ℝ → ℝ := fun u ↦
      inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u) with hDT
  set f1 : ℝ → ℝ := fun s ↦
      ((T'.nbg k (T'.pl.ofSlow k s)).kappaC (T'.pl.ofSlow k s) /
        (κc * T'.conjFactor k (T'.pl.ofSlow k s))) *
      (T'.pl.Agrad k (T'.pl.ofSlow k s) / T'.pl.Agrad k ms) - 1 with hf1
  set f2 : ℝ → ℝ := fun s ↦ σc * T'.conjFactor (k + 1) (T'.pl.ofSlow k s) * aT (T'.pl.ofSlow k s) *
    feedDen ψ₀ (T'.pl.childC k (T'.pl.ofSlow k s)) / (ψ₀ * lam * T'.pl.varpiS k) - 1 with hf2
  set f3 : ℝ → ℝ := fun s ↦
      ψ₀ * lam * σc * ((T'.nbg (k + 1) (T'.pl.ofSlow k s)).kappaC (T'.pl.ofSlow k s) /
        (κc * T'.conjFactor (k + 1) (T'.pl.ofSlow k s))) * DT (T'.pl.ofSlow k s) /
      T'.pl.varpiS k - 1
    with hf3
  set f4 : ℝ → ℝ := fun s ↦ Λf (T'.pl.ofSlow k s) with hf4
  set f5 : ℝ → ℝ := fun s ↦ ηf (T'.pl.ofSlow k s) with hf5
  have hE1 : ∀ s ∈ Icc 0 S, |f1 s| ≤ est1 := fun s hs ↦ (heps _ (ht_mem s hs)).1
  have hE23 : ∀ s ∈ Icc 0 S, |f2 s| ≤ est1 ∧ |f3 s| ≤ est1 := fun s hs ↦ (heps _ (ht_mem s hs)).2
  have hE45 : ∀ s ∈ Icc 0 S, |f4 s| ≤ estΛ ∧ |f5 s| ≤ estη := fun s hs ↦ hsweepB _ (ht_mem s hs)
  have hξk0 : ∀ u ∈ Icc ms U, T'.pl.xiN k u ≠ 0 := hxik
  have hξc0 : ∀ u ∈ Icc ms U, T'.pl.xiN (k + 1) u ≠ 0 := by
    intro u hu h0
    have hl := hlevel u hu
    rw [h0] at hl
    simp [perp] at hl
  have hDpos : ∀ u ∈ Icc ms U, 0 < DT u := by
    intro u hu
    have hl := hlevel u hu
    simp only [hDT, inner_smul_right]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hξk0 u hu))) hl
  have hofD : ContDiffOn ℝ 1 (T'.pl.ofSlow k) (Icc 0 S) := hofC.contDiffOn
  have hperpC : ContDiff ℝ 1 (perp : R2 → R2) := by
    have : (perp : R2 → R2) = fun v ↦ (-(v 1)) • e 0 + (v 0) • e 1 := rfl
    rw [this]
    have h1 : ContDiff ℝ 1 (fun v : R2 ↦ v 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
    have h0 : ContDiff ℝ 1 (fun v : R2 ↦ v 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
    exact (h1.neg.smul contDiff_const).add (h0.smul contDiff_const)
  have hξkS := hξkC.comp hofD hmaps
  have hξcS := hξcC.comp hofD hmaps
  have hGS := hGC.comp hofD hmaps
  have hCS := hCC.comp hofD hmaps
  have hcj0 : ∀ s ∈ Icc 0 S, T'.conjFactor k (T'.pl.ofSlow k s) ≠ 0 ∧
      T'.conjFactor (k + 1) (T'.pl.ofSlow k s) ≠ 0 :=
    fun s hs ↦ ⟨(hcjpos _ (ht_mem s hs)).1.ne', (hcjpos _ (ht_mem s hs)).2.ne'⟩
  have hFkS : ContDiffOn ℝ 1 (fun s ↦
      ((T'.nbg k (T'.pl.ofSlow k s)).kappaC (T'.pl.ofSlow k s) /
        (κc * T'.conjFactor k (T'.pl.ofSlow k s)))) (Icc 0 S) :=
    (hκkC.comp hofD hmaps).div (contDiffOn_const.mul (hcjkC.comp hofD hmaps)) fun s hs ↦
      mul_ne_zero hκ.ne' (hcj0 s hs).1
  have hFcS : ContDiffOn ℝ 1 (fun s ↦
      ((T'.nbg (k + 1) (T'.pl.ofSlow k s)).kappaC (T'.pl.ofSlow k s) /
        (κc * T'.conjFactor (k + 1) (T'.pl.ofSlow k s)))) (Icc 0 S) :=
    (hκcC.comp hofD hmaps).div (contDiffOn_const.mul (hcjcC.comp hofD hmaps)) fun s hs ↦
      mul_ne_zero hκ.ne' (hcj0 s hs).2
  have hEcS : ContDiffOn ℝ 1 (fun s ↦ T'.conjFactor (k + 1) (T'.pl.ofSlow k s)) (Icc 0 S) :=
    hcjcC.comp hofD hmaps
  have hf1C : ContDiffOn ℝ 1 f1 (Icc 0 S) :=
    (hFkS.mul ((hAC.comp hofD hmaps).div_const _)).sub contDiffOn_const
  have haTS : ContDiffOn ℝ 1 (fun s ↦ aT (T'.pl.ofSlow k s)) (Icc 0 S) := by
    simp only [haT]
    refine ((hperpC.comp_contDiffOn hξcS).inner ℝ hGS).neg.div
        ((hξcS.norm_sq ℝ).mul contDiffOn_const) ?_
    intro s hs
    exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (hξc0 _ (ht_mem s hs)))) hA4c.ne'
  have hf2C : ContDiffOn ℝ 1 f2 (Icc 0 S) := by
    have hfd : ContDiffOn ℝ 1 (fun s ↦ feedDen ψ₀ (T'.pl.childC k (T'.pl.ofSlow k s)))
        (Icc 0 S) := by
      change ContDiffOn ℝ 1 (fun s ↦ ψ₀ ^ 2 + (T'.pl.childC k (T'.pl.ofSlow k s)) ^ 2) (Icc 0 S)
      exact contDiffOn_const.add (hCS.pow 2)
    exact ((((contDiffOn_const.mul hEcS).mul haTS).mul hfd).div_const _).sub contDiffOn_const
  have hDTS : ContDiffOn ℝ 1 (fun s ↦ DT (T'.pl.ofSlow k s)) (Icc 0 S) := by
    simp only [hDT]
    refine (hperpC.comp_contDiffOn hξcS).inner ℝ (((hξkS.norm ℝ ?_).inv ?_).smul hξkS)
    · intro s hs; exact hξk0 _ (ht_mem s hs)
    · intro s hs; exact norm_ne_zero_iff.2 (hξk0 _ (ht_mem s hs))
  have hf3C : ContDiffOn ℝ 1 f3 (Icc 0 S) :=
    ((((contDiffOn_const.mul hFcS).mul hDTS)).div_const _).sub contDiffOn_const
  have hf4C : ContDiffOn ℝ 1 f4 (Icc 0 S) := hΛC.comp hofD hmaps
  have hf5C : ContDiffOn ℝ 1 f5 (Icc 0 S) := hηC.comp hofD hmaps
  obtain ⟨g1, hg1C, hg1E, hg1L, hg1R⟩ := Tower.contDiff_one_extend_Icc hSpos hf1C hμ1'
  obtain ⟨g2, hg2C, hg2E, hg2L, hg2R⟩ := Tower.contDiff_one_extend_Icc hSpos hf2C hμ1'
  obtain ⟨g3, hg3C, hg3E, hg3L, hg3R⟩ := Tower.contDiff_one_extend_Icc hSpos hf3C hμ1'
  obtain ⟨g4, hg4C, hg4E, hg4L, hg4R⟩ := Tower.contDiff_one_extend_Icc hSpos hf4C hμΛ'
  obtain ⟨g5, hg5C, hg5E, hg5L, hg5R⟩ := Tower.contDiff_one_extend_Icc hSpos hf5C hμη'
  have hbox : ∀ (f g : ℝ → ℝ) (est box : ℝ), est ≤ box → (∀ s ∈ Icc 0 S, |f s| ≤ est) →
      EqOn g f (Icc 0 S) →
      (∀ s, s ≤ 0 → |g s - f 0| ≤ box - est) → (∀ s, S ≤ s → |g s - f S| ≤ box - est) →
      ∀ s, |g s| ≤ box := by
    intro f g est box hle hf hE hL hR s
    have h0 := hf 0 ⟨le_rfl, hSpos.le⟩
    have hS1 := hf S ⟨hSpos.le, le_rfl⟩
    rcases lt_or_ge s 0 with h | h
    · have := hL s h.le
      calc |g s| = |(g s - f 0) + f 0| := by ring_nf
        _ ≤ |g s - f 0| + |f 0| := abs_add_le _ _
        _ ≤ (box - est) + est := add_le_add this h0
        _ = box := by ring
    · rcases le_or_gt s S with h' | h'
      · rw [hE ⟨h, h'⟩]; exact (hf s ⟨h, h'⟩).trans hle
      · have := hR s h'.le
        calc |g s| = |(g s - f S) + f S| := by ring_nf
          _ ≤ |g s - f S| + |f S| := abs_add_le _ _
          _ ≤ (box - est) + est := add_le_add this hS1
          _ = box := by ring
  have hB1 := hbox f1 g1 est1 box1 hμ1.le hE1 hg1E hg1L hg1R
  have hB2 := hbox f2 g2 est1 box1 hμ1.le (fun s hs ↦ (hE23 s hs).1) hg2E hg2L hg2R
  have hB3 := hbox f3 g3 est1 box1 hμ1.le (fun s hs ↦ (hE23 s hs).2) hg3E hg3L hg3R
  have hB4 := hbox f4 g4 estΛ boxΛ hμΛ.le (fun s hs ↦ (hE45 s hs).1) hg4E hg4L hg4R
  have hB5 := hbox f5 g5 estη boxη hμη.le (fun s hs ↦ (hE45 s hs).2) hg5E hg5L hg5R
  refine ⟨⟨g1, g2, g3, g4, g5⟩, ⟨hg1C, hg2C, hg3C, hg4C, hg5C⟩, hB1, hB2, hB3, hB4, hB5,
      ⟨?_, fun s hs ↦ ?_⟩, fun s hs ↦ ?hid⟩
  case hid =>
    change 1 + g2 s = _
    rw [hg2E ⟨hs.1.le, hs.2⟩, hf2]
    ring
  · rw [continuousOn_pi]
    intro i
    fin_cases i
    · change ContinuousOn (fun s ↦ T'.pl.childC k (T'.pl.ofSlow k s)) (Icc 0 S)
      exact hCS.continuousOn
    · change ContinuousOn (fun s ↦
          (T'.pl.Omega k (T'.pl.ofSlow k s) - T'.pl.Omega k ms) / σ) (Icc 0 S)
      exact ((hΩC.comp hofD hmaps).continuousOn.sub continuousOn_const).div_const σ
    · change ContinuousOn (fun s ↦ T'.pl.growth (k + 1) (T'.pl.ofSlow k s)) (Icc 0 S)
      exact (hgrC.comp hofD hmaps).continuousOn
    · change ContinuousOn (fun s ↦ ψ₀ * lam * T'.pl.whatD (k + 1) (T'.pl.ofSlow k s)) (Icc 0 S)
      exact continuousOn_const.mul (hwhC.comp hofD hmaps).continuousOn
  · have hsI : s ∈ Icc 0 S := ⟨hs.1.le, hs.2.le⟩
    have huI : T'.pl.ofSlow k s ∈ Ioo ms U := ht_mem' s hs
    have huIcc : T'.pl.ofSlow k s ∈ Icc ms U := ⟨huI.1.le, huI.2.le⟩
    obtain ⟨hCd, hsplit⟩ := hsweepI _ huI
    have hΩd := hlever _ huI
    obtain ⟨hgrd, hwhd⟩ := hchild _ huI
    have hD0 : DT (T'.pl.ofSlow k s) ≠ 0 := (hDpos _ huIcc).ne'
    have hfd0 : feedDen ψ₀ (T'.pl.childC k (T'.pl.ofSlow k s)) ≠ 0 := by unfold feedDen; positivity
    have hAms0 : T'.pl.Agrad k ms ≠ 0 := hAms.ne'
    have hϖ0 : T'.pl.varpiS k ≠ 0 := hϖpos.ne'
    have hκ0 : κc ≠ 0 := hκ.ne'
    obtain ⟨hcjk0, hcjc0⟩ := hcj0 s hsI
    have hq : BoussinesqBlowup.torque ψ₀ (T'.pl.tauTilt k (T'.pl.ofSlow k s) / ψ₀)
        (T'.pl.childC k (T'.pl.ofSlow k s)) *
        DT (T'.pl.ofSlow k s) = (T'.pl.xiN (k + 1) (T'.pl.ofSlow k s)) 0 :=
      Tower.reduced_dressed_prefix_aux_torque ψ₀ hψ0 (T'.pl.xiN (k + 1) (T'.pl.ofSlow k s))
        (T'.pl.xiN k (T'.pl.ofSlow k s))
        (hξk0 _ huIcc) (hφ _ huIcc) hD0
    have e1 : g1 s = ((T'.nbg k (T'.pl.ofSlow k s)).kappaC (T'.pl.ofSlow k s) /
        (κc * T'.conjFactor k (T'.pl.ofSlow k s))) *
        (T'.pl.Agrad k (T'.pl.ofSlow k s) / T'.pl.Agrad k ms) - 1 := by
      rw [hg1E hsI, hf1]
    have e2 : g2 s = σc * T'.conjFactor (k + 1) (T'.pl.ofSlow k s) * aT (T'.pl.ofSlow k s) *
        feedDen ψ₀ (T'.pl.childC k (T'.pl.ofSlow k s)) / (ψ₀ * lam * T'.pl.varpiS k) - 1 := by
      rw [hg2E hsI, hf2]
    have e3 : g3 s = ψ₀ * lam * σc *
        ((T'.nbg (k + 1) (T'.pl.ofSlow k s)).kappaC (T'.pl.ofSlow k s) /
          (κc * T'.conjFactor (k + 1) (T'.pl.ofSlow k s))) * DT (T'.pl.ofSlow k s) /
        T'.pl.varpiS k - 1 := by
      rw [hg3E hsI, hf3]
    have hlam0 : lam ≠ 0 := hlampos.ne'
    have e4 : g4 s = Λf (T'.pl.ofSlow k s) := by rw [hg4E hsI, hf4]
    have e5 : g5 s = ηf (T'.pl.ofSlow k s) := by rw [hg5E hsI, hf5]
    have hderu : HasDerivAt (T'.pl.ofSlow k) (T'.pl.varpiS k)⁻¹ s := hder_of s
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt (fun x ↦ T'.pl.childC k (T'.pl.ofSlow k x))
        ((T'.pl.Omega k (T'.pl.ofSlow k s) - T'.pl.Omega k ms) / σ +
          (g4 s * T'.pl.childC k (T'.pl.ofSlow k s) + g5 s)) s
      have h := hCd.hasDerivAt.comp s hderu
      refine h.congr_deriv ?_
      rw [e4, e5]
      rw [div_eq_mul_inv] at hsplit
      linarith
    · change HasDerivAt (fun x ↦ (T'.pl.Omega k (T'.pl.ofSlow k x) - T'.pl.Omega k ms) / σ)
        ((1 + g1 s) * (Real.sin (ψ₀ * (T'.pl.tauTilt k (T'.pl.ofSlow k s) / ψ₀)) / ψ₀)) s
      have h := ((hΩd.comp s hderu).sub_const (T'.pl.Omega k ms)).div_const σ
      refine h.congr_deriv ?_
      rw [e1, hϖ]
      have hc : ψ₀ * (T'.pl.tauTilt k (T'.pl.ofSlow k s) / ψ₀) =
          T'.pl.tauTilt k (T'.pl.ofSlow k s) := by field_simp
      rw [hc]
      have hA : T'.pl.Agrad k ms = σ ^ 2 / κc := by rw [hσ2]; field_simp
      rw [hA]
      field_simp
      ring
    · change HasDerivAt (fun x ↦ T'.pl.growth (k + 1) (T'.pl.ofSlow k x))
        ((1 + g2 s) * (ψ₀ * lam * T'.pl.whatD (k + 1) (T'.pl.ofSlow k s) /
          feedDen ψ₀ (T'.pl.childC k (T'.pl.ofSlow k s)))) s
      have h := hgrd.comp s hderu
      refine h.congr_deriv ?_
      rw [e2]
      simp only [haT, hσc]
      field_simp
      ring
    · change HasDerivAt (fun x ↦ ψ₀ * lam * T'.pl.whatD (k + 1) (T'.pl.ofSlow k x))
        ((1 + g3 s) * (BoussinesqBlowup.torque ψ₀ (T'.pl.tauTilt k (T'.pl.ofSlow k s) / ψ₀)
          (T'.pl.childC k (T'.pl.ofSlow k s)) *
          T'.pl.growth (k + 1) (T'.pl.ofSlow k s))) s
      have h := (hwhd.comp s hderu).const_mul (ψ₀ * lam)
      refine h.congr_deriv ?_
      rw [e3]
      have hq' : (T'.pl.xiN (k + 1) (T'.pl.ofSlow k s)) 0 =
          BoussinesqBlowup.torque ψ₀ (T'.pl.tauTilt k (T'.pl.ofSlow k s) / ψ₀)
            (T'.pl.childC k (T'.pl.ofSlow k s)) * DT (T'.pl.ofSlow k s) :=
        hq.symm
      rw [hq']
      simp only [hσc]
      field_simp
      ring

/-- The dressed reduced equation on a prefix of the manoeuvre: up to the slow time of `U`, the child
coordinate solves `SolvesDressedRs` with a `C¹` dressing in the big box for `k = 1` and the small
box for `k ≥ 2`, and `1 + ε₂` is the normalised feed of the child background. -/
theorem reduced_dressed_prefixR
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁) (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁) (htk : T.pl.t k < ts)
    (helapsed : T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k ts ≤ sv + c.D + 1 / 20)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (hcar : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s)
    (hgrow : ∀ s ∈ Ioc (T.pl.t k) ts, (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k s)
    (hms : T'.pl.manStart (k + 1) ≤ ts)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k)
    (hexc : ∀ t' ∈ Icc (T.pl.t k) ts, (t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0) ∧
      (T'.pl.manStart (k + 1) ≤ t' → |T'.pl.tauTilt k t'| < Real.pi / 2))
    (δE δM : ℝ)
    (hδM : T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1)) ≤ δM ∧
      δM ≤ δE ∧ δM ≤ 1e-14 * T'.pl.psi0 (k + 1) * T'.pl.varpiS k ∧ δM ≤ 1e-12 * T'.pl.psi0 (k + 1))
    (hEsep : ∀ u ∈ Ioc (T.pl.t k) ts, ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u -
      fderiv ℝ (T'.pl.uL k u) 0‖ ≤ δM)
    (hEk : ∀ u ∈ Ioc (T.pl.t k) ts, ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ δM)
    (hhessΓ : ∀ m', m' = k ∨ m' = k + 1 → ∀ u ∈ Ioc (T.pl.t k) ts,
      ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m' u),
      DifferentiableAt ℝ (T'.GamFlat m' u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat m' u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m' u)) x‖ ≤ T'.gaugeL Cn m')
    (hκC : ∀ u ∈ Icc (T.pl.t k) ts, |(T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) - 1| ≤ 1e-6 ∧
      |(T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u) - 1| ≤ 1e-6)
    (hcross : ∀ s ∈ Ioc (T.pl.t k) ts, T'.pl.LeverCross (T'.epsJRing Cε) k s)
    (hthrConj : 8 * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k +
        T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) * g.r₀⁻¹ ≤ 1e-11)
    (U : ℝ) (hU : U ∈ Icc (T'.pl.manStart (k + 1)) ts)
    (hcapU : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, |T'.pl.childC k u| ≤ 7)
    (hlevU : ∀ u ∈ Icc (T.pl.t k) U, 0 < inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u))
    (hkhatU : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, 1 / 2 ≤ T'.pl.khat k u)
    (hkhat0 : 0.993 ≤ T'.pl.khat k (T'.pl.manStart (k + 1)) ∧
          T'.pl.khat k (T'.pl.manStart (k + 1)) ≤ 1.0001) :
    ∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 1 → d.InRealizedBigBox) ∧
          (2 ≤ k → d.InRealizedSmallBox) ∧
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun s ↦
          T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1))
        (T'.pl.zOf k) 0 (T'.pl.slow k U) ∧
      (∀ s ∈ Ioc 0 (T'.pl.slow k U), 1 + d.ε₂ s =
      Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) * T'.conjFactor (k + 1) (T'.pl.ofSlow k s) *
        (-(inner ℝ (perp (T'.pl.xiN (k + 1) (T'.pl.ofSlow k s)))
          ((T'.nbg (k + 1) (T'.pl.ofSlow k s)).G (T'.pl.ofSlow k s))) /
          (‖T'.pl.xiN (k + 1) (T'.pl.ofSlow k s)‖ ^ 2 * T'.pl.Aflat4 (k + 1))) *
        feedDen (T'.pl.psi0 (k + 1)) (T'.pl.childC k (T'.pl.ofSlow k s)) /
          (T'.pl.psi0 (k + 1) * T'.pl.levelScale k * T'.pl.varpiS k)) := by
  obtain ⟨hκ, hk, _, htms, hink, -, -, -, -, -, hA4c, -, -, -, -, hxik, -, hφ, hAms, hψ₀, -, _, -,
      -, -, -, _, hlever, -, hchild,
      hAC, hΩC, hξkC, hξcC, -, -, hgrC, hwhC, hcjkC, hcjcC, hcjpos, hκkC, hκcC, -, hGC, hCCU⟩ :=
    manR_laws K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext hD c T' t₁ hrun
      hB' hreg ts hts htk hrec hcar hgrow hms hexc δE δM hδM hhessΓ hκC hthrConj
  obtain ⟨-, Λf, ηf, hΛC, hηC, hsweepI, hsweepB⟩ :=
    manR_sweep K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext hD c T' t₁ hrun
      hB' hreg ts hts htk helapsed hov hrec hcar hgrow hms haman hexc δE δM hδM hEsep hEk hhessΓ hκC
      hcross hthrConj U hU hcapU hlevU hkhatU
  have heps := manR_eps K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext hD c
      T' t₁ hrun hB' hreg ts hts htk helapsed hov hrec hcar hgrow hms haman hexc δE δM hδM hEsep hEk
      hhessΓ hκC hcross hthrConj U hU hcapU hlevU hkhatU hkhat0
  have hmsU : T'.pl.manStart (k + 1) ≤ U := hU.1
  have hsub : Icc (T'.pl.manStart (k + 1)) U ⊆ Icc (T.pl.t k) ts := Icc_subset_Icc htms.le hU.2
  have hsubo : Ioo (T'.pl.manStart (k + 1)) U ⊆ Ioo (T.pl.t k) ts := Ioo_subset_Ioo htms.le hU.2
  have hsubk : Icc (T'.pl.manStart (k + 1)) U ⊆ Icc (T'.pl.tIn k) t₁ :=
    Icc_subset_Icc (hink.trans htms.le) (hU.2.trans hts.2)
  have hCC : ContDiffOn ℝ 1 (T'.pl.childC k) (Icc (T'.pl.manStart (k + 1)) U) :=
    (hCCU U ⟨htms.le.trans hU.1, hU.2⟩ hlevU).mono (Icc_subset_Icc htms.le le_rfl)
  set est1 : ℝ := if k = 1 then 1.41e-3 else 7.4e-4 with hest1
  set box1 : ℝ := if k = 1 then 0.0015 else 0.0008 with hbox1
  set estΛ : ℝ := if k = 1 then 3.1e-4 else 3.9e-12 with hestΛ
  set boxΛ : ℝ := if k = 1 then 0.00032 else 4e-12 with hboxΛ
  have hμ1 : est1 < box1 := by rw [hbox1, hest1]; split_ifs <;> norm_num
  have hμΛ : estΛ < boxΛ := by rw [hboxΛ, hestΛ]; split_ifs <;> norm_num
  have hμη : (9e-11 : ℝ) < 1e-10 := by norm_num
  have hsweepB' : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, |Λf u| ≤ estΛ ∧ |ηf u| ≤ 9e-11 := by
    intro u hu
    obtain ⟨h1, h2⟩ := hsweepB u hu
    rw [hestΛ]; split_ifs with hk1
    · exact h1 hk1
    · obtain ⟨a, b⟩ := h2 (by omega); exact ⟨a, b⟩
  have heps' : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U,
      |(T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) *
            (T'.pl.Agrad k u / T'.pl.Agrad k (T'.pl.manStart (k + 1))) - 1| ≤ est1 ∧
      |Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) * T'.conjFactor (k + 1) u *
            (-(inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((T'.nbg (k + 1) u).G u)) /
              (‖T'.pl.xiN (k + 1) u‖ ^ 2 * T'.pl.Aflat4 (k + 1))) *
            feedDen (T'.pl.psi0 (k + 1)) (T'.pl.childC k u) /
              (T'.pl.psi0 (k + 1) * T'.pl.levelScale k * T'.pl.varpiS k) - 1| ≤ est1 ∧
      |T'.pl.psi0 (k + 1) * T'.pl.levelScale k * Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) *
            ((T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u)) *
            T'.pl.khat k u / T'.pl.varpiS k - 1| ≤ est1 := by
    intro u hu
    obtain ⟨-, -, -, h⟩ := heps u hu
    rw [hest1]; split_ifs with hk1
    · exact h.1 hk1
    · exact h.2 (by omega)
  obtain ⟨d, hdC, hB1, hB2, hB3, hB4, hB5, hsol, hid⟩ :=
    reduced_dressed_prefixR_aux_core k T' hκ U hmsU hAms hψ₀ hA4c (fun u hu ↦ hxik u (hsubk hu))
      (fun u hu ↦ hφ u (hsub hu))
      (fun u hu ↦ hlevU u ⟨htms.le.trans hu.1, hu.2⟩) (hAC.mono hsub) (hΩC.mono hsub)
        (hξkC.mono hsub) (hξcC.mono hsub)
      (hGC.mono hsub) hCC (hgrC.mono hsub) (hwhC.mono hsub) (hκkC.mono hsub) (hκcC.mono hsub)
        (hcjkC.mono hsub) (hcjcC.mono hsub)
      (fun u hu ↦ hcjpos u (hsub hu))
      (fun u hu ↦ hlever u (hsubo hu)) (fun u hu ↦ hchild u (hsubo hu)) Λf ηf hΛC hηC hsweepI
      est1 box1 estΛ boxΛ 9e-11 1e-10 hμ1 hμΛ hμη hsweepB' heps'
  refine ⟨d, hdC, fun hk1 ↦ ?_, fun hk2 ↦ ?_, hsol, hid⟩
  · have hb1 : box1 = 0.0015 := by rw [hbox1, ite_eq_left hk1]
    have hbΛ : boxΛ = 0.00032 := by rw [hboxΛ, ite_eq_left hk1]
    exact ⟨fun s ↦ hb1 ▸ hB1 s, fun s ↦ hb1 ▸ hB2 s, fun s ↦ hb1 ▸ hB3 s, fun s ↦
        hbΛ ▸ hB4 s, fun s ↦ hB5 s⟩
  · have hk1 : ¬ k = 1 := by omega
    have hb1 : box1 = 0.0008 := by rw [hbox1, ite_eq_right hk1]
    have hbΛ : boxΛ = 4e-12 := by rw [hboxΛ, ite_eq_right hk1]
    exact ⟨fun s ↦ hb1 ▸ hB1 s, fun s ↦ hb1 ▸ hB2 s, fun s ↦ hb1 ▸ hB3 s, fun s ↦
        hbΛ ▸ hB4 s, fun s ↦ hB5 s⟩

end Chain
end Tower
end EulerBlowup.Ring
