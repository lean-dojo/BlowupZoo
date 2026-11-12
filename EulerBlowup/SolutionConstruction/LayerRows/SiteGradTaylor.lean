/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.Layer.TimeRates.Shear.NodeShear.CrossTerm
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit.WeightedBounds
import EulerBlowup.SolutionConstruction.LayerRows.JunkRatio.SegmentRows
import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import EulerBlowup.SolutionConstruction.LayerRows.SiteGradTaylor.TaylorRemainder

/-!
# The cross and displacement bounds for the site gradient

We prove the cross bound for the displacement of a site, the rows of the cross strain
`⟨ξ̂, D ξ̂^⊥⟩` (`time_rates_site_grad_disp_ring_s_asm_5_aux_crossDisp`), and the core of
`time_rates_site_grad_disp_ring` (`time_rates_site_grad_disp_ring_s_asm_4_aux_main`), with the
absorption and chaining of the displacement tail. We also prove the weighted rows of the steering
displacement differences (`siteRows_of_nodeRows_ring_s_pot_3_aux_steerDisp`). The Taylor
remainders and the entry bounds are in
`EulerBlowup.SolutionConstruction.LayerRows.SiteGradTaylor.TaylorRemainder`.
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
variable {g : RingGeom} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- Leibniz bound for a bilinear expression `B(f, g)`. -/
private theorem time_rates_site_grad_disp_ring_s_asm_5_aux_profConv {E F G : Type*}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {a b : ℝ} (hab : a < b)
    (B : E →L[ℝ] F →L[ℝ] G)
    (hB : ‖B‖ ≤ 1) {f : ℝ → E} {g : ℝ → F} (hf : ContDiffOn ℝ ∞ f (Icc a b))
    (hg : ContDiffOn ℝ ∞ g (Icc a b))
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) {A cg S : ℕ → ℝ} {L₁ X Y : ℝ} (h0A : ∀ k, 0 ≤ A k)
    (h0g : ∀ k, 0 ≤ cg k)
    (hS0 : ∀ k, 0 ≤ S k) (hS : ∀ m ≤ n, S m * L₁ ^ (n - m) ≤ S n) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hfb : ∀ k ≤ n, ‖iteratedDerivWithin k f (Icc a b) t‖ ≤ A k * S k * X)
    (hgb : ∀ k ≤ n, ‖iteratedDerivWithin k g (Icc a b) t‖ ≤ cg k * L₁ ^ k * Y) :
    ‖iteratedDerivWithin n (fun s ↦ B (f s) (g s)) (Icc a b) t‖ ≤
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * A k * cg (n - k)) * S n * (X * Y) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one (N := ((n : ℕ) : ℕ∞ω))
    (hf.of_le (by exact_mod_cast le_top)) (hg.of_le (by exact_mod_cast le_top)) hU ht
      (n := n) le_rfl hB
  refine h.trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  have h1 := hfb k hk'
  have h2 := hgb (n - k) (Nat.sub_le n k)
  have h3 := hS k hk'
  calc (n.choose k : ℝ) * ‖iteratedDerivWithin k f (Icc a b) t‖ * ‖iteratedDerivWithin
        (n - k) g (Icc a b) t‖
      ≤ (n.choose k : ℝ) * (A k * S k * X) * (cg (n - k) * L₁ ^ (n - k) * Y) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (h0A k) (hS0 k)) hX))
    _ = (n.choose k : ℝ) * A k * cg (n - k) * (S k * L₁ ^ (n - k)) * (X * Y) := by ring
    _ ≤ (n.choose k : ℝ) * A k * cg (n - k) * S n * (X * Y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h0A k)) (h0g _))) (mul_nonneg hX hY)

/-- Monotonicity of the weighted Leibniz sums in the order. -/
private theorem time_rates_site_grad_disp_ring_s_asm_5_aux_profS_mono {L₁ : ℝ}
    (hL₁ : 0 ≤ L₁) {Dk : ℕ → ℝ}
    (hDk : ∀ k, 0 ≤ Dk k) {m n : ℕ} (hmn : m ≤ n) :
    (∑ k ∈ Finset.range (m + 1), L₁ ^ (m - k) * Dk k) * L₁ ^ (n - m) ≤ ∑ k ∈ Finset.range (n + 1),
      L₁ ^ (n - k) * Dk k := by
  rw [Finset.sum_mul]
  have h1 : ∑ k ∈ Finset.range (m + 1), L₁ ^ (m - k) * Dk k * L₁ ^ (n - m) =
      ∑ k ∈ Finset.range (m + 1), L₁ ^ (n - k) * Dk k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have : L₁ ^ (m - k) * L₁ ^ (n - m) = L₁ ^ (n - k) := by rw [← pow_add]; congr 1; omega
    rw [mul_right_comm, this]
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ ↦
      mul_nonneg (pow_nonneg hL₁ _) (hDk k)

/-- Rows of the cross strain `⟨ξ̂, D ξ̂^⊥⟩` from rows of `D`. -/
private theorem time_rates_site_grad_disp_ring_s_asm_5_aux_crossDisp (c : ℝ) (hc : 2 ≤ c) (j' : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧
    ∀ {a b : ℝ}, a < b → ∀ {L₁ : ℝ}, 0 ≤ L₁ → ∀ (ξ : ℝ → R2), ContDiffOn ℝ ∞ ξ (Icc a b) →
    (∀ s ∈ Icc a b, ξ s ≠ 0) →
    ∀ (jm : ℕ), j' ≤ jm → (∀ j ≤ jm, ∀ s ∈ Icc a b, ‖iteratedDerivWithin j ξ (Icc a b) s‖ ≤
      Layer.rowG c j * L₁ ^ j * ‖ξ s‖) →
    ∀ (D : ℝ → (R2 →L[ℝ] R2)), ContDiffOn ℝ ∞ D (Icc a b) → ∀ (Dk : ℕ → ℝ), (∀ k, 0 ≤ Dk k) →
    ∀ t ∈ Icc a b, (∀ k ≤ j', ‖iteratedDerivWithin k D (Icc a b) t‖ ≤ Dk k) →
      |iteratedDerivWithin j' (fun s ↦
          inner ℝ (‖ξ s‖⁻¹ • ξ s) ((D s) (Layer.perp (‖ξ s‖⁻¹ • ξ s)))) (Icc a b) t| ≤
        E * ∑ k ∈ Finset.range (j' + 1), L₁ ^ (j' - k) * Dk k := by
  classical
  have hrow0 : ∀ j, 0 ≤ Layer.rowG c j := fun j ↦ by unfold Layer.rowG; positivity
  set cQ : ℕ → ℝ := fun n ↦ Layer.rowG c n * (18 * c ^ 12) ^ n with hcQ
  have hcQ0 : ∀ n, 0 ≤ cQ n := fun n ↦ mul_nonneg (hrow0 n) (by positivity)
  set E₁ : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * 1 * Layer.rowG c (n - k)
  have hE₁0 : ∀ n, 0 ≤ E₁ n := fun n ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) zero_le_one) (hrow0 _)
  set E₂ : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * E₁ k * Layer.rowG c (n - k)
  have hE₂0 : ∀ n, 0 ≤ E₂ n := fun n ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hE₁0 k)) (hrow0 _)
  set E : ℝ := ∑ k ∈ Finset.range (j' + 1), (j'.choose k : ℝ) * E₂ k * cQ (j' - k)
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hE₂0 k)) (hcQ0 _)
  refine ⟨E, hE0, ?_⟩
  intro a b hab L₁ hL₁ ξ hξs hξ0 jm hj' hξrows D hDs Dk hDk0 t ht hDk
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  set ξt : R2 := ξ t with hξt
  have hnξ : 0 < ‖ξt‖ := norm_pos_iff.2 (hξ0 t ht)
  set S : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range (m + 1), L₁ ^ (m - k) * Dk k
  have hS0 : ∀ m, 0 ≤ S m := fun m ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (pow_nonneg hL₁ _) (hDk0 k)
  have hSm : ∀ n m, m ≤ n → S m * L₁ ^ (n - m) ≤ S n :=
    fun n m hmn ↦ time_rates_site_grad_disp_ring_s_asm_5_aux_profS_mono hL₁ hDk0 hmn
  have hDb : ∀ k ≤ j', ‖iteratedDerivWithin k D (Icc a b) t‖ ≤ 1 * S k * 1 := by
    intro k hk
    rw [one_mul, mul_one]
    refine (hDk k hk).trans ?_
    have := Finset.single_le_sum (f := fun i ↦ L₁ ^ (k - i) * Dk i) (fun i _ ↦
        mul_nonneg (pow_nonneg hL₁ _) (hDk0 i))
      (Finset.mem_range.2 (Nat.lt_succ_self k))
    simpa using this
  obtain ⟨⟨hqs, hqb⟩, -, -⟩ := Layer.xiShear_timeRows hab hc (jm := jm) hL₁ ξ hξs hξ0 hξrows
  set qf : ℝ → ℝ := fun s ↦ (‖ξ s‖ ^ 2)⁻¹ with hqf
  have hqb' : ∀ n ≤ j', ‖iteratedDerivWithin n qf (Icc a b) t‖ ≤ cQ n * L₁ ^ n * (‖ξt‖ ^ 2)⁻¹ := by
    intro n hn
    rw [Real.norm_eq_abs]
    refine (hqb n (hn.trans hj') t ht).trans (le_of_eq ?_)
    simp only [hcQ, hξt]; rw [mul_pow]; ring
  obtain ⟨Lp, hLp⟩ := timeRows_props_aux_perpL
  set Jf : ℝ → R2 := fun s ↦ Lp (ξ s) with hJf
  have hJs : ContDiffOn ℝ ∞ Jf (Icc a b) := Lp.contDiff.comp_contDiffOn hξs
  have hJb : ∀ k ≤ j', ‖iteratedDerivWithin k Jf (Icc a b) t‖ ≤ Layer.rowG c k * L₁ ^ k * ‖ξt‖ := by
    intro k hk
    simp only [hJf]
    rw [timeRows_Xt_aux_clm Lp ((hξs t ht).of_le (hle k)) hU ht, hLp, frame2D_facts_aux_norm_perp]
    exact hξrows k (hk.trans hj') t ht
  have hξb : ∀ k ≤ j', ‖iteratedDerivWithin k ξ (Icc a b) t‖ ≤ Layer.rowG c k * L₁ ^ k * ‖ξt‖ :=
    fun k hk ↦
    hξrows k (hk.trans hj') t ht
  have hidn : ‖ContinuousLinearMap.id ℝ (R2 →L[ℝ] R2)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  set Af : ℝ → R2 := fun s ↦ (ContinuousLinearMap.id ℝ (R2 →L[ℝ] R2)) (D s) (Jf s) with hAf
  have hAs : ContDiffOn ℝ ∞ Af (Icc a b) := hDs.clm_apply hJs
  have hAb : ∀ m ≤ j', ‖iteratedDerivWithin m Af (Icc a b) t‖ ≤ E₁ m * S m * (1 * ‖ξt‖) :=
    fun m hm ↦
    time_rates_site_grad_disp_ring_s_asm_5_aux_profConv hab (ContinuousLinearMap.id ℝ (R2 →L[ℝ] R2))
      hidn hDs hJs m ht (fun _ ↦ zero_le_one) hrow0 hS0
      (fun k hk ↦ hSm m k hk) zero_le_one (norm_nonneg _) (fun k hk ↦ hDb k (hk.trans hm))
        (fun k hk ↦ hJb k (hk.trans hm))
  set Bi : R2 →L[ℝ] R2 →L[ℝ] ℝ := innerSL ℝ (E := R2) with hBi
  have hBin : ‖Bi.flip‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_flip]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, hBi, innerSL_apply_norm]
  set Pf : ℝ → ℝ := fun s ↦ Bi.flip (Af s) (ξ s) with hPf
  have hPs : ContDiffOn ℝ ∞ Pf (Icc a b) := (Bi.flip.contDiff.comp_contDiffOn hAs).clm_apply hξs
  have hPb : ∀ n ≤ j', ‖iteratedDerivWithin n Pf (Icc a b) t‖ ≤ E₂ n * S n * ((1 * ‖ξt‖) * ‖ξt‖) :=
    fun n hn ↦
    time_rates_site_grad_disp_ring_s_asm_5_aux_profConv hab Bi.flip hBin hAs hξs n ht hE₁0 hrow0 hS0
      (fun k hk ↦ hSm n k hk) (by positivity) (norm_nonneg _)
      (fun k hk ↦ hAb k (hk.trans hn)) (fun k hk ↦ hξb k (hk.trans hn))
  have hmuln : ‖(ContinuousLinearMap.mul ℝ ℝ).flip‖ ≤ 1 := by norm_num
  have hqb'' : ∀ n ≤ j', ‖iteratedDerivWithin n qf (Icc a b) t‖ ≤
      cQ n * L₁ ^ n * (‖ξt‖ ^ 2)⁻¹ := hqb'
  have hGb : ‖iteratedDerivWithin j' (fun s ↦
      (ContinuousLinearMap.mul ℝ ℝ).flip (Pf s) (qf s)) (Icc a b) t‖ ≤
      E * S j' * (((1 * ‖ξt‖) * ‖ξt‖) * (‖ξt‖ ^ 2)⁻¹) :=
    time_rates_site_grad_disp_ring_s_asm_5_aux_profConv hab (ContinuousLinearMap.mul ℝ ℝ).flip hmuln
      hPs hqs j' ht hE₂0 hcQ0 hS0 (fun k hk ↦ hSm j' k hk)
      (by positivity) (by positivity) hPb hqb''
  have hfun : (fun s ↦ inner ℝ (‖ξ s‖⁻¹ • ξ s) ((D s) (Layer.perp (‖ξ s‖⁻¹ • ξ s)))) =
      fun s ↦ (ContinuousLinearMap.mul ℝ ℝ).flip (Pf s) (qf s) := by
    funext s
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', hqf, hPf, hBi, hAf,
        hJf, ContinuousLinearMap.id_apply, hLp]
    rw [frame2D_facts_aux_perp_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
        ← mul_assoc, ← mul_inv, ← sq]
    congr 1
  rw [hfun, ← Real.norm_eq_abs]
  refine hGb.trans (le_of_eq ?_)
  have hcan : ((1 * ‖ξt‖) * ‖ξt‖) * (‖ξt‖ ^ 2)⁻¹ = 1 := by field_simp
  rw [hcan, mul_one]

set_option maxHeartbeats 800000 in
-- 333831 heartbeats: 18 `positivity`, 16 `linarith`, 14 `simp`; 358-line proof, 39-line statement
/-- Core of `time_rates_site_grad_disp_ring`: the displaced site gradient rows and the cross strain
rows. -/
theorem time_rates_site_grad_disp_ring_s_asm_4_aux_main (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (h : Layer.StructuredShearTimeRowsRing g Kop Pr χ₀) (β Cg Cg' : ℝ) (hCg : 0 ≤ Cg)
    (hCg' : 0 ≤ Cg') :
    ∃ Nthr : ℝ,
      ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (d : ℝ → R2) (δ Kw : ℝ) (W : ℕ → ℝ), ContDiffOn ℝ ∞ d (Icc t₁ B.τ) → 0 ≤ δ → δ ≤ g.R₀ / 8 →
      δ ≤ min (1 / 8) (g.R₀ / 16) →
      (∀ s ∈ Icc t₁ B.τ, ‖d s‖ ≤ δ) →
      ∀ (δ₁ : ℝ), 0 ≤ δ₁ → δ ≤ δ₁ →
      (∀ a ≤ i + 1, ∀ s ∈ Icc t₁ B.τ, ‖iteratedDerivWithin a d (Icc t₁ B.τ) s‖ ≤ δ₁ * W a) →
      Kit.Weight.SubMult Kw W → 1 ≤ Kw → (∀ a, 0 ≤ W a) → 1 ≤ W 0 →
      ∀ (Cδ : ℝ), 0 ≤ Cδ → δ₁ ≤ Cδ * p.N ^ (-(2 : ℝ) + 4 * p.β) * p.gauge Cg' →
      ∀ (M : ℝ), 1 ≤ M → (∀ a ≤ i + 1, δ₁ * W a ≤ M) →
      ∀ (Cθ : ℝ), 1 ≤ Cθ → (∀ a ≤ i + 1, (L + bbar * B.sigma κ) ^ a ≤ Cθ * W a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) (d s) +
            R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed s • Layer.shearCLM (R.xi p.N s))
              (Icc t₁ B.τ) t‖ ≤
          (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(13 / 8 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) +
          (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) *
            (δ₁ * p.N ^ ((1 : ℝ) + 9 / 8 * p.β)) * (B.nu κ p.N * p.thetaPark) * W j' ∧
        |iteratedDerivWithin j' (fun s ↦ inner ℝ (‖R.xi p.N s‖⁻¹ • R.xi p.N s)
            ((fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) (d s))
              (Layer.perp (‖R.xi p.N s‖⁻¹ • R.xi p.N s)))) (Icc t₁ B.τ) t| ≤
          (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(29 / 8 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) +
          (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ ^ 2 * Kw ^ (4 * i + 19) *
            (δ₁ * p.N ^ ((1 : ℝ) + 9 / 8 * p.β)) * (B.nu κ p.N * p.thetaPark) * W j' := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  obtain ⟨Cs, hCs0, Ns, hSS⟩ := h β Cg hCg
  set CsS : ℝ := ∑ n ∈ Finset.range (m0β + 2), (Cs n + 1) with hCsS
  have hCsS1 : ∀ n ≤ m0β + 1, Cs n ≤ CsS ∧ 1 ≤ CsS := fun n hn ↦ by
    have h1 : Cs n + 1 ≤ CsS := by
      rw [hCsS]
      exact Finset.single_le_sum (f := fun n ↦ Cs n + 1) (fun k _ ↦ by have := hCs0 k; positivity)
        (Finset.mem_range.2 (by omega))
    exact ⟨by linarith, by linarith [hCs0 n]⟩
  obtain ⟨Nab, hNab⟩ := Layer.polylog_absorb CsS CsS (β / 8) (by positivity)
  obtain ⟨Cd1, hCd1, N1, hM1⟩ :=
    time_rates_site_grad_disp_ring_s_asm_4_aux_entryBound g Kop hK Pr χ₀ hχ h β Cg Cg' hCg hCg'
  obtain ⟨cA, hcA1, NA, hSA⟩ := Layer.nodeRows_piece_ring_s_pot_0_aux_siteAmps g Pr β Cg
  obtain ⟨Nj, hJ⟩ := Layer.layer_jointSmooth_ring g Kop hK Pr β Cg χ₀ hχ
  set c' : ℝ := max cA 2
  have hc'2 : 2 ≤ c' := le_max_right _ _
  have hcc' : cA ≤ c' := le_max_left _ _
  choose Ecr hEcr0 hcross using fun j' : ℕ ↦
      time_rates_site_grad_disp_ring_s_asm_5_aux_crossDisp c' hc'2 j'
  set EcS : ℝ := ∑ n ∈ Finset.range (m0β + 2), Ecr n
  have hEcS : ∀ n ≤ m0β + 1, Ecr n ≤ EcS := fun n hn ↦
    Finset.single_le_sum (f := Ecr) (fun k _ ↦ hEcr0 k) (Finset.mem_range.2 (by omega))
  have hEcS0 : 0 ≤ EcS := Finset.sum_nonneg fun k _ ↦ hEcr0 k
  obtain ⟨Ncr, hNcr⟩ := Layer.polylog_absorb (4 * EcS * ((m0β : ℝ) + 2) + 1) (c' * ((m0β : ℝ) + 1))
      (β / 2) (by linarith)
  obtain ⟨Ncd, hNcd⟩ := Layer.polylog_absorb (4 * Cd1 + Cd1 + 1) 0 (β / 8) (by positivity)
  refine ⟨max (max (max Ns Nab) (max N1 NA)) (max (max Nj Ncd) (max Ncr (Real.exp 1))), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBg hi hNL t₁ bbar ht₁ ht₁τ hamp d δ Kw W hd hδ0 hδR hδρ
      hdsup δ₁ hδ₁0 hδδ₁ hdrows
    hW hKw hW0 hW1 Cδ hCδ hδN M hM hδW Cθ hCθ hΘW j' hj' t ht
  simp only [max_le_iff] at hpN
  obtain ⟨⟨⟨hNs, hNab'⟩, hN1, hNA⟩, ⟨hNj, hNcd'⟩, hNcr', hNe⟩ := hpN
  have hG := hH.gauge
  have hm0 : p.m0 = m0β := by simp [Layer.LayerParams.m0, hm0β, hpβ]
  have hj'm : j' ≤ m0β + 1 := by omega
  set J := Icc B.tIn B.τ
  set J' := Icc t₁ B.τ
  have hNprev1 : 1 ≤ Nprev := hG.Nprev.1
  have ht₁0 : B.tIn ≤ t₁ := by have := inv_pos.2 (lt_of_lt_of_le one_pos hNprev1); linarith
  have hJ'J : J' ⊆ J := Icc_subset_Icc ht₁0 le_rfl
  have hU' : UniqueDiffOn ℝ J' := uniqueDiffOn_Icc ht₁τ
  have hL1 : 1 ≤ L := hNprev1.trans hNL
  have hPL : K.P ≤ L := hBg.planar.P_le
  set N := p.N
  have hNpos : 0 < N := Real.exp_pos _
  have hN1' : 1 ≤ N := (Real.one_le_exp zero_le_one).trans hG.N_ge
  have hlog1 : 1 ≤ Real.log N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log N := zero_le_one.trans hlog1
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar0 : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
  have hnu : 0 ≤ B.nu κ N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hθP0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hGT0 : 0 ≤ R.growth t * p.thetaSeed :=
    mul_nonneg (hA t (hJ'J ht)).1 (Real.rpow_pos_of_pos hNpos _).le
  have hνθ : 0 ≤ B.nu κ N * p.thetaPark := mul_nonneg hnu hθP0
  set Θ : ℝ := L + bbar * B.sigma κ
  have hLΘ : L ≤ Θ := le_add_of_nonneg_right (mul_nonneg hbbar0 hσ0)
  obtain ⟨hnodeD, hnodeX⟩ :=
    hSS p hpβ hNs R K Nprev hH hA i L hBg hi hNL t₁ bbar ht₁ ht₁τ hamp j' hj' t ht
  have habs : Cs j' * Real.log N ^ Cs j' ≤ N ^ (β / 8) := by
    obtain ⟨hCs, hCsS1'⟩ := hCsS1 j' hj'm
    have h1 : Cs j' * Real.log N ^ Cs j' ≤ CsS * Real.log N ^ CsS :=
      mul_le_mul hCs (Real.rpow_le_rpow_of_exponent_le hlog1 hCs)
        (Real.rpow_nonneg hlog0 _) (by linarith)
    exact h1.trans (hNab N hNab')
  have hN78 : N ^ (β / 8) * N ^ (-(7 / 4 * p.β)) = N ^ (-(13 / 8 * p.β)) := by
    rw [← Real.rpow_add hNpos, hpβ]; ring_nf
  have hN158 : N ^ (β / 8) * N ^ (-(15 / 4 * p.β)) = N ^ (-(29 / 8 * p.β)) := by
    rw [← Real.rpow_add hNpos, hpβ]; ring_nf
  have hnodeD' : ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) 0 +
        R.Omega N (Layer.ramp Pr B Nprev) p.thetaSeed s • Layer.shearCLM (R.xi N s)) J' t‖ ≤
      Θ ^ j' * N ^ (-(13 / 8 * p.β)) * (B.nu κ N * (R.growth t * p.thetaSeed)) := by
    refine hnodeD.trans ?_
    rw [← hN78]
    have h0 : 0 ≤ Θ ^ j' * N ^ (-(7 / 4 * p.β)) * (B.nu κ N * (R.growth t * p.thetaSeed)) := by
      positivity
    calc Cs j' * Real.log N ^ Cs j' * Θ ^ j' * N ^ (-(7 / 4 * p.β)) * (B.nu κ N *
        (R.growth t * p.thetaSeed))
        = (Cs j' * Real.log N ^ Cs j') *
          (Θ ^ j' * N ^ (-(7 / 4 * p.β)) * (B.nu κ N * (R.growth t * p.thetaSeed))) := by ring
      _ ≤ N ^ (β / 8) * (Θ ^ j' * N ^ (-(7 / 4 * p.β)) * (B.nu κ N * (R.growth t * p.thetaSeed))) :=
          mul_le_mul_of_nonneg_right habs h0
      _ = _ := by ring
  have hnodeX' : |iteratedDerivWithin j' (fun s ↦ inner ℝ (‖R.xi N s‖⁻¹ • R.xi N s)
        ((fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) 0)
          (Layer.perp (‖R.xi N s‖⁻¹ • R.xi N s)))) J' t| ≤
      Θ ^ j' * N ^ (-(29 / 8 * p.β)) * (B.nu κ N * (R.growth t * p.thetaSeed)) := by
    refine hnodeX.trans ?_
    rw [← hN158]
    have h0 : 0 ≤ Θ ^ j' * N ^ (-(15 / 4 * p.β)) * (B.nu κ N * (R.growth t * p.thetaSeed)) := by
      positivity
    calc Cs j' * Real.log N ^ Cs j' * Θ ^ j' * N ^ (-(15 / 4 * p.β)) * (B.nu κ N *
        (R.growth t * p.thetaSeed))
        = (Cs j' * Real.log N ^ Cs j') *
          (Θ ^ j' * N ^ (-(15 / 4 * p.β)) * (B.nu κ N * (R.growth t * p.thetaSeed))) := by ring
      _ ≤ N ^ (β / 8) * (Θ ^ j' * N ^ (-(15 / 4 * p.β)) *
          (B.nu κ N * (R.growth t * p.thetaSeed))) :=
          mul_le_mul_of_nonneg_right habs h0
      _ = _ := by ring
  have hE := hM1 p hpβ hN1 R K Nprev hH hA i L hBg hi hNL t₁ bbar ht₁ ht₁τ hamp d δ Kw W hd hδ0 hδR
      hδρ hdsup δ₁ hδ₁0 hδδ₁ hdrows
    hW hKw hW0 hW1 Cδ hCδ hδN M hM hδW Cθ hCθ hΘW
  set X : ℝ := B.nu κ N * p.thetaPark with hX
  set DISP : ℕ → ℝ := fun k ↦ Cd1 * (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^
      (4 * i + 18) * (δ₁ * N ^ ((1 : ℝ) + p.β / 2)) * X * W k
    with hDISP
  have hDISP0 : ∀ k, 0 ≤ DISP k := fun k ↦ by have := hW0 k; simp only [hDISP]; positivity
  set gE : Fin 2 → Fin 2 → ℝ → ℝ := fun c c' s ↦
    pd c (fun x ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s x c') (d s) -
      pd c (fun x ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s x c') 0 with hgE
  have hgs : ∀ c c', ContDiffOn ℝ ∞ (gE c c') J' := fun c c' ↦ (hE c c').1.1.sub (hE c c').1.2
  have hgb : ∀ c c', ∀ k ≤ j', |iteratedDerivWithin k (gE c c') J' t| ≤ DISP k :=
    fun c c' k hk ↦ (hE c c').2 k (by omega) t ht
  obtain ⟨-, -, hJv, -⟩ := hJ p hpβ hNj R K Nprev hH hA
  have hUopen : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    unfold Ring3D.halfPlane
    exact isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have hinU : ∀ x : R2, ‖x‖ ≤ 1 / 8 → x ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro x hx
    have h1 : |x 1| ≤ ‖x‖ := abs_apply_le_norm x 1
    have h3 := g.R₀_le; have h4 := g.one_le_R₀
    change -(3 * g.r₀ / 4) < x 1
    have := neg_abs_le (x 1)
    linarith
  have hdiffV : ∀ s ∈ J', ∀ x : R2, ‖x‖ ≤ 1 / 8 →
      DifferentiableAt ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) x := by
    intro s hs x hx
    rw [differentiableAt_euclidean]
    intro c'
    have hg0 : ContDiffOn ℝ ∞ (fun y : R2 ↦ ((s, y) : ℝ × R2)) (Ring3D.halfPlane (3 * g.r₀ / 4)) :=
      contDiffOn_const.prodMk contDiffOn_id
    have hsl0 := (hJv c').comp hg0 (fun y hy ↦ Set.mk_mem_prod (hJ'J hs) hy)
    have hsl : ContDiffOn ℝ ∞ (fun y ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s y c')
        (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
      fun_prop
    exact (hsl.contDiffAt (hUopen.mem_nhds (hinU x hx))).differentiableAt (by simp)
  have hd8 : ∀ s ∈ J', ‖d s‖ ≤ 1 / 8 := fun s hs ↦ (hdsup s hs).trans (hδρ.trans (min_le_left _ _))
  set Dd : ℝ → (R2 →L[ℝ] R2) := fun s ↦
    fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) (d s) -
      fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) 0 with hDd
  have hDentry : ∀ s ∈ J', ∀ c c' : Fin 2, (Dd s (e c)) c' = gE c c' s := by
    intro s hs c c'
    simp only [hDd, hgE, sub_apply, PiLp.sub_apply]
    rw [fderiv_e_apply_eq_pd (hdiffV s hs (d s) (hd8 s hs)),
      fderiv_e_apply_eq_pd (hdiffV s hs 0 (by simp))]
  have hDs : ContDiffOn ℝ ∞ Dd J' :=
    time_rates_site_grad_disp_ring_s_asm_4_aux_clm_smooth fun c c' ↦ (hgs c c').congr fun s hs ↦
      hDentry s hs c c'
  have hDrows : ∀ k ≤ j', ‖iteratedDerivWithin k Dd J' t‖ ≤ 4 * DISP k := by
    intro k hk
    refine (time_rates_site_grad_disp_ring_s_asm_4_aux_clm_rows ht₁τ hDs k ht).trans ?_
    have hent : ∀ c c' : Fin 2,
        |iteratedDerivWithin k (fun s ↦ (Dd s (e c)) c') J' t| ≤ DISP k := by
      intro c c'
      rw [iteratedDerivWithin_congr (fun s hs ↦ hDentry s hs c c') ht]
      exact hgb c c' k hk
    simp only [Fin.sum_univ_two]
    linarith [hent 0 0, hent 0 1, hent 1 0, hent 1 1]
  set F0 : ℝ → (R2 →L[ℝ] R2) := fun s ↦ fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) 0 with hF0
  have hF0entry : ∀ s ∈ J', ∀ c c' : Fin 2,
      (F0 s (e c)) c' = pd c (fun x ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s x c') 0 := fun s hs c c' ↦
    fderiv_e_apply_eq_pd (hdiffV s hs 0 (by simp)) c c'
  have hF0s : ContDiffOn ℝ ∞ F0 J' :=
    time_rates_site_grad_disp_ring_s_asm_4_aux_clm_smooth fun c c' ↦ (hE c c').1.2.congr fun s hs ↦
      hF0entry s hs c c'
  obtain ⟨⟨hξs, hRs⟩, hrowsA⟩ := hSA p hpβ hNA R K Nprev hH hA i L hBg hPL t₁ bbar ht₁ ht₁τ hamp
  have hξ0 : ∀ s ∈ J', R.xi N s ≠ 0 := fun s hs ↦
    Layer.structuredShearTimeRows_ring_s_asm_3_aux_xi_ne R K hH s (hJ'J hs)
  set L₁ : ℝ := Real.log N ^ c' * L with hL₁
  have hLg1 : 1 ≤ Real.log N ^ c' := Real.one_le_rpow hlog1 (by linarith)
  have hL₁0 : 0 ≤ L₁ := by rw [hL₁]; positivity
  have hrow0 : ∀ j, 0 ≤ Layer.rowG c' j := fun j ↦ by unfold Layer.rowG; positivity
  have hrow1 : ∀ j, 1 ≤ Layer.rowG c' j := fun j ↦ by
    unfold Layer.rowG; exact one_le_pow₀ (by linarith)
  have hξrows : ∀ j ≤ i + 1, ∀ s ∈ J',
      ‖iteratedDerivWithin j (fun s ↦ R.xi N s) J' s‖ ≤ Layer.rowG c' j * L₁ ^ j * ‖R.xi N s‖ := by
    intro j hj s hs
    have hm := timeRows_solOp_aux_rowG_mono hcA1 hcc' j
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      rw [pow_zero, mul_one, iteratedDerivWithin_zero]
      exact le_mul_of_one_le_left (norm_nonneg _) (hrow1 0)
    · refine ((hrowsA j hj s hs).1).trans ?_
      have hpow : Real.log N ^ cA * L ^ j ≤ L₁ ^ j := by
        rw [hL₁, mul_pow]
        refine mul_le_mul ?_ le_rfl (pow_nonneg (zero_le_one.trans hL1) _)
            (pow_nonneg (zero_le_one.trans hLg1) _)
        calc Real.log N ^ cA ≤ Real.log N ^ c' := Real.rpow_le_rpow_of_exponent_le hlog1 hcc'
          _ ≤ (Real.log N ^ c') ^ j := le_self_pow₀ hLg1 (by omega)
      calc Layer.rowG cA j * Real.log N ^ cA * L ^ j * ‖R.xi N s‖
          = Layer.rowG cA j * (Real.log N ^ cA * L ^ j) * ‖R.xi N s‖ := by ring
        _ ≤ Layer.rowG c' j * L₁ ^ j * ‖R.xi N s‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul hm hpow (by positivity) (hrow0 j))
              (norm_nonneg _)
  obtain ⟨-, -, hS⟩ := Layer.xiShear_timeRows ht₁τ hc'2 (jm := i + 1) hL₁0
      (fun s ↦ R.xi N s) hξs hξ0 hξrows
  have hΩs := Layer.structuredShearTimeRows_ring_s_asm_3_aux_Omega_smooth Pr R Nprev hRs
  have hNodes : ContDiffOn ℝ ∞ (fun s ↦
      F0 s + R.Omega N (Layer.ramp Pr B Nprev) p.thetaSeed s • Layer.shearCLM (R.xi N s)) J' :=
    hF0s.add (hΩs.smul hS.1)
  have hP0 : 0 ≤ (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) * δ₁ * X *
      W j' := by have := hW0 j'; positivity
  have hCdN : 4 * Cd1 + Cd1 + 1 ≤ N ^ (β / 8) := by
    have h := hNcd N hNcd'
    rwa [Real.rpow_zero, mul_one] at h
  have hN58 : N ^ ((1 : ℝ) + p.β / 2) * N ^ (β / 8) ≤ N ^ ((1 : ℝ) + 9 / 8 * p.β) := by
    rw [← Real.rpow_add hNpos, hpβ]
    exact Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
  have hN98 : N ^ ((1 : ℝ) + p.β) * N ^ (β / 8) = N ^ ((1 : ℝ) + 9 / 8 * p.β) := by
    rw [← Real.rpow_add hNpos, hpβ]; ring_nf
  have hDfin : 4 * DISP j' ≤ (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) *
      (δ₁ * N ^ ((1 : ℝ) + 9 / 8 * p.β)) * (B.nu κ N * p.thetaPark) * W j' := by
    simp only [hDISP, hX]
    have h1 : 4 * Cd1 ≤ N ^ (β / 8) := by linarith [hCdN]
    have hP0' : 0 ≤ (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) * δ₁ *
        (B.nu κ N * p.thetaPark) * W j' := by
      linarith
    calc 4 * (Cd1 * (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) *
        (δ₁ * N ^ ((1 : ℝ) + p.β / 2)) * (B.nu κ N * p.thetaPark) * W j')
        = (4 * Cd1) * N ^ ((1 : ℝ) + p.β / 2) *
          ((1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) * δ₁ *
            (B.nu κ N * p.thetaPark) * W j') := by ring
      _ ≤ (N ^ (β / 8) * N ^ ((1 : ℝ) + p.β / 2)) *
          ((1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) * δ₁ *
            (B.nu κ N * p.thetaPark) * W j') :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)) hP0'
      _ ≤ N ^ ((1 : ℝ) + 9 / 8 * p.β) *
          ((1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) * δ₁ *
            (B.nu κ N * p.thetaPark) * W j') :=
          mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact hN58) hP0'
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · have hsplit : (fun s ↦ fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) (d s) +
        R.Omega N (Layer.ramp Pr B Nprev) p.thetaSeed s • Layer.shearCLM (R.xi N s)) =
        (fun s ↦ F0 s + R.Omega N (Layer.ramp Pr B Nprev) p.thetaSeed s •
          Layer.shearCLM (R.xi N s)) +
          Dd := by
      funext s; simp only [hF0, hDd, Pi.add_apply]; abel
    rw [hsplit, iteratedDerivWithin_add ht hU' ((hNodes t ht).of_le (by exact_mod_cast le_top))
      ((hDs t ht).of_le (by exact_mod_cast le_top))]
    refine (norm_add_le _ _).trans (add_le_add hnodeD' ((hDrows j' le_rfl).trans hDfin))
  · obtain ⟨Lp, hLp⟩ := timeRows_props_aux_perpL
    set ξh : ℝ → R2 := fun s ↦ ‖R.xi N s‖⁻¹ • R.xi N s with hξh
    have hnrm : ContDiffOn ℝ ∞ (fun s ↦ ‖R.xi N s‖) J' := hξs.norm ℝ fun s hs ↦ hξ0 s hs
    have hξhs : ContDiffOn ℝ ∞ ξh J' :=
      (hnrm.inv fun s hs ↦ (norm_pos_iff.2 (hξ0 s hs)).ne').smul hξs
    have hperp : ContDiffOn ℝ ∞ (fun s ↦ Layer.perp (ξh s)) J' := by
      have : (fun s ↦ Layer.perp (ξh s)) = fun s ↦ Lp (ξh s) := funext fun s ↦ (hLp _).symm
      rw [this]; exact Lp.contDiff.comp_contDiffOn hξhs
    have hcn : ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (ξh s) ((F0 s) (Layer.perp (ξh s)))) J' :=
      hξhs.inner ℝ (hF0s.clm_apply hperp)
    have hcd : ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (ξh s) ((Dd s) (Layer.perp (ξh s)))) J' :=
      hξhs.inner ℝ (hDs.clm_apply hperp)
    have hsplit : (fun s ↦ inner ℝ (‖R.xi N s‖⁻¹ • R.xi N s)
          ((fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) (d s))
            (Layer.perp (‖R.xi N s‖⁻¹ • R.xi N s)))) =
        (fun s ↦ inner ℝ (ξh s) ((F0 s) (Layer.perp (ξh s)))) + fun s ↦
          inner ℝ (ξh s) ((Dd s) (Layer.perp (ξh s))) := by
      funext s
      simp only [hξh, hF0, hDd, Pi.add_apply, sub_apply, ← inner_add_right]
      congr 1; abel
    rw [hsplit, iteratedDerivWithin_add ht hU' ((hcn t ht).of_le (by exact_mod_cast le_top))
      ((hcd t ht).of_le (by exact_mod_cast le_top))]
    refine (abs_add_le _ _).trans (add_le_add hnodeX' ?_)
    have hX4 : ∀ k, 0 ≤ 4 * DISP k := fun k ↦ by have := hDISP0 k; positivity
    have hcr := hcross j' ht₁τ hL₁0 (fun s ↦ R.xi N s) hξs hξ0 (i + 1) hj' hξrows Dd hDs
        (fun k ↦ 4 * DISP k) hX4 t ht
      (fun k hk ↦ hDrows k hk)
    refine hcr.trans ?_
    set P0 : ℝ := Cd1 * (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) *
        (δ₁ * N ^ ((1 : ℝ) + p.β / 2)) * X with hP0
    have hP00 : 0 ≤ P0 := by simp only [hP0]; positivity
    have hterm : ∀ k ∈ Finset.range (j' + 1), L₁ ^ (j' - k) * (4 * DISP k) ≤
        4 * Real.log N ^ (c' * ((m0β : ℝ) + 1)) * Cθ * Kw * P0 * W j' := by
      intro k hk
      have hkj : k ≤ j' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hDk : DISP k = P0 * W k := by simp only [hDISP, hP0]
      have hL1pow : L₁ ^ (j' - k) ≤ Real.log N ^ (c' * ((m0β : ℝ) + 1)) * (Cθ * W (j' - k)) := by
        rw [hL₁, mul_pow]
        have h1 : (Real.log N ^ c') ^ (j' - k) ≤ Real.log N ^ (c' * ((m0β : ℝ) + 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
          refine Real.rpow_le_rpow_of_exponent_le hlog1 (mul_le_mul_of_nonneg_left ?_ (by linarith))
          have : ((j' - k : ℕ) : ℝ) ≤ j' := by exact_mod_cast Nat.sub_le j' k
          have : (j' : ℝ) ≤ m0β + 1 := by exact_mod_cast hj'm
          linarith
        have h2 : L ^ (j' - k) ≤ Cθ * W (j' - k) :=
          (pow_le_pow_left₀ (zero_le_one.trans hL1) hLΘ _).trans (hΘW (j' - k) (by omega))
        exact mul_le_mul h1 h2 (pow_nonneg (zero_le_one.trans hL1) _) (Real.rpow_nonneg hlog0 _)
      have hWW : W (j' - k) * W k ≤ Kw * W j' := by
        have := hW.mul_le (j' - k) k
        rwa [Nat.sub_add_cancel hkj] at this
      have hWk0 := hW0 k; have hWj0 := hW0 (j' - k)
      calc L₁ ^ (j' - k) * (4 * DISP k) = 4 * (L₁ ^ (j' - k)) * (P0 * W k) := by rw [hDk]; ring
        _ ≤ 4 * (Real.log N ^ (c' * ((m0β : ℝ) + 1)) * (Cθ * W (j' - k))) * (P0 * W k) := by
            have : 0 ≤ P0 * W k := mul_nonneg hP00 hWk0
            nlinarith only [hL1pow, this]
        _ = 4 * Real.log N ^ (c' * ((m0β : ℝ) + 1)) * Cθ * P0 * (W (j' - k) * W k) := by ring
        _ ≤ 4 * Real.log N ^ (c' * ((m0β : ℝ) + 1)) * Cθ * P0 * (Kw * W j') := by
            have : 0 ≤ 4 * Real.log N ^ (c' * ((m0β : ℝ) + 1)) * Cθ * P0 := by positivity
            exact mul_le_mul_of_nonneg_left hWW this
        _ = _ := by ring
    have hsum : ∑ k ∈ Finset.range (j' + 1), L₁ ^ (j' - k) * (4 * DISP k) ≤
        ((m0β : ℝ) + 2) * (4 * Real.log N ^ (c' * ((m0β : ℝ) + 1)) * Cθ * Kw * P0 * W j') := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h1 : ((j' + 1 : ℕ) : ℝ) ≤ (m0β : ℝ) + 2 := by
        have : (j' : ℝ) ≤ m0β + 1 := by exact_mod_cast hj'm
        push_cast; linarith
      have : 0 ≤ 4 * Real.log N ^ (c' * ((m0β : ℝ) + 1)) * Cθ * Kw * P0 * W j' := by
        have := hW0 j'; positivity
      exact mul_le_mul_of_nonneg_right h1 this
    have habs2 : (4 * EcS * ((m0β : ℝ) + 2) + 1) * Real.log N ^ (c' * ((m0β : ℝ) + 1)) ≤
        N ^ (β / 2) := hNcr N hNcr'
    have hNsum : N ^ ((1 : ℝ) + p.β / 2) * N ^ (β / 2) = N ^ ((1 : ℝ) + p.β) := by
      rw [← Real.rpow_add hNpos, hpβ]; ring_nf
    have hEj := hEcS j' hj'm
    calc Ecr j' * ∑ k ∈ Finset.range (j' + 1), L₁ ^ (j' - k) * (4 * DISP k)
        ≤ EcS * (((m0β : ℝ) + 2) *
          (4 * Real.log N ^ (c' * ((m0β : ℝ) + 1)) * Cθ * Kw * P0 * W j')) :=
          mul_le_mul hEj hsum (Finset.sum_nonneg fun k _ ↦ by have := hX4 k; positivity) hEcS0
      _ = (4 * EcS * ((m0β : ℝ) + 2)) * Real.log N ^ (c' * ((m0β : ℝ) + 1)) *
          (Cθ * Kw * P0 * W j') := by ring
      _ ≤ (4 * EcS * ((m0β : ℝ) + 2) + 1) * Real.log N ^ (c' * ((m0β : ℝ) + 1)) *
          (Cθ * Kw * P0 * W j') := by
          have : 0 ≤ Cθ * Kw * P0 * W j' := by have := hW0 j'; positivity
          have h2 : 0 ≤ Real.log N ^ (c' * ((m0β : ℝ) + 1)) := Real.rpow_nonneg hlog0 _
          nlinarith only [this, h2]
      _ ≤ N ^ (β / 2) * (Cθ * Kw * P0 * W j') :=
        mul_le_mul_of_nonneg_right habs2 (by have := hW0 j'; positivity)
      _ = Cd1 * (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ ^ 2 * Kw ^ (4 * i + 19) *
          (δ₁ * (N ^ ((1 : ℝ) + p.β / 2) * N ^ (β / 2))) * X * W j' := by
          ring
      _ = Cd1 * N ^ ((1 : ℝ) + p.β) * ((1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ ^ 2 * Kw ^
          (4 * i + 19) * δ₁ * X * W j') := by
          rw [hNsum]; ring
      _ ≤ (N ^ (β / 8) * N ^ ((1 : ℝ) + p.β)) *
          ((1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ ^ 2 * Kw ^
            (4 * i + 19) * δ₁ * X * W j') := by
          have h0 : 0 ≤ (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ ^ 2 * Kw ^ (4 * i + 19) *
              δ₁ * X * W j' := by
            have := hW0 j'; positivity
          have h1 : Cd1 ≤ N ^ (β / 8) := by linarith [hCdN]
          exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)) h0
      _ = (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ ^ 2 * Kw ^ (4 * i + 19) *
          (δ₁ * N ^ ((1 : ℝ) + 9 / 8 * p.β)) *
            (B.nu κ N * p.thetaPark) * W j' := by
          rw [mul_comm (N ^ (β / 8)), hN98]; simp only [hX]; ring

/-- `F(s, d(s)) - F(s, 0)` is smooth. -/
theorem time_rates_site_grad_disp_ring_s_asm_5_aux_Fd_smooth {a b : ℝ} (F : ℝ → R2 → ℝ)
    (hF : Layer.EnvSmooth (Icc a b) F) (d : ℝ → R2)
    (hd : ContDiffOn ℝ ∞ d (Icc a b)) :
    ContDiffOn ℝ ∞ (fun s ↦ F s (d s) - F s 0) (Icc a b) := by
  have h1 : ContDiffOn ℝ ∞ (fun s ↦ F s (d s)) (Icc a b) :=
    hF.comp (contDiffOn_id.prodMk hd) fun s hs ↦ ⟨hs, mem_univ _⟩
  have h2 : ContDiffOn ℝ ∞ (fun s ↦ F s 0) (Icc a b) :=
    hF.comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩
  exact h1.sub h2

/-- Absorption of the logarithmic factor of the node term. -/
theorem time_rates_site_grad_disp_ring_s_asm_5_aux_nodeAbs {c C lg Nb N74 N138 Θ E : ℝ} (hc : c ≤ C)
    (hC0 : 0 ≤ C) (hlg : 1 ≤ lg)
    (habs : C * lg ^ C ≤ Nb) (hN : Nb * N74 = N138) (hΘ : 0 ≤ Θ) (hE : 0 ≤ E) (h74 : 0 ≤ N74) :
    c * lg ^ c * Θ * N74 * E ≤ Θ * N138 * E := by
  have h2 : lg ^ c ≤ lg ^ C := Real.rpow_le_rpow_of_exponent_le hlg hc
  have h3 : c * lg ^ c ≤ Nb := (mul_le_mul hc h2 (Real.rpow_nonneg (by linarith) _) hC0).trans habs
  calc c * lg ^ c * Θ * N74 * E = (c * lg ^ c) * N74 * (Θ * E) := by ring
    _ ≤ Nb * N74 * (Θ * E) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 h74) (mul_nonneg hΘ hE)
    _ = Θ * N138 * E := by rw [← hN]; ring

/-- Absorption of the constants of the displacement term. -/
theorem time_rates_site_grad_disp_ring_s_asm_5_aux_dispAbs {A B Cθ K δ₁ N1 N2 P W Cd c1 CdS : ℝ}
    (hCd : 2 * c1 * CdS = Cd)
    (hle : Cd * N1 ≤ N2) (hA : 0 ≤ A) (hB : 0 ≤ B) (hCθ : 0 ≤ Cθ) (hK : 0 ≤ K) (hδ : 0 ≤ δ₁)
    (hP : 0 ≤ P) (hW : 0 ≤ W) :
    2 * (B * (c1 * CdS * A * Cθ * K * (δ₁ * N1) * P * W)) ≤ A * B * Cθ * K * (δ₁ * N2) * P * W := by
  have hX : 0 ≤ A * B * Cθ * K * P * W * δ₁ := by positivity
  calc 2 * (B * (c1 * CdS * A * Cθ * K * (δ₁ * N1) * P * W)) =
        (A * B * Cθ * K * P * W * δ₁) * ((2 * c1 * CdS) * N1) := by ring
    _ ≤ (A * B * Cθ * K * P * W * δ₁) * N2 := by rw [hCd]; exact mul_le_mul_of_nonneg_left hle hX
    _ = _ := by ring

/-- Chaining of the displacement tail bounds. -/
theorem time_rates_site_grad_disp_ring_s_asm_5_aux_dispTail {X M1 T1 U V W Ce CeM R1 R2 : ℝ}
    (hM1 : 0 ≤ M1)
    (h1 : X ≤ M1 * (T1 + Ce * U * V * W)) (hCe : Ce ≤ CeM) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (h2 : T1 + CeM * U * V * W ≤ R1) (h3 : R1 ≤ R2) : X ≤ M1 * R2 := by
  have hmono : T1 + Ce * U * V * W ≤ T1 + CeM * U * V * W := by
    have :=
      mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCe hU) hV) hW
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left ((hmono.trans h2).trans h3) hM1)

/-- Rescaling of the displacement constants. -/
theorem time_rates_site_grad_disp_ring_s_asm_5_aux_dispScale {Cd0 CdS A c1 c2 Cθ K D P W : ℝ}
    (hCd : Cd0 ≤ CdS) (hc : c1 ≤ c2)
    (hc1 : 0 ≤ c1) (hCdS : 0 ≤ CdS) (hA : 0 ≤ A) (hCθ : 0 ≤ Cθ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hP : 0 ≤ P) (hW : 0 ≤ W) :
    Cd0 * A * (c1 * Cθ) * K * D * P * W ≤ c2 * CdS * A * Cθ * K * D * P * W := by
  have hrest : 0 ≤ A * Cθ * (K * D * P * W) := by positivity
  calc Cd0 * A * (c1 * Cθ) * K * D * P * W = (Cd0 * c1) * (A * Cθ * (K * D * P * W)) := by ring
    _ ≤ (CdS * c2) * (A * Cθ * (K * D * P * W)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hCd hc hc1 hCdS) hrest
    _ = _ := by ring

/-- Weighted rows of the steering displacement difference `g(s, x_c + y) - g(s, x_c)` on a set. -/
theorem siteRows_of_nodeRows_ring_s_pot_3_aux_steerDispOn (n : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧
    ∀ {a b : ℝ}, a < b → ∀ {Kw : ℝ} {W : ℕ → ℝ}, Kit.Weight.SubMult Kw W → 1 ≤ Kw → (∀ l, 1 ≤ W l) →
    ∀ (U : Set R2) (ρ : ℝ), IsOpen U → (0 : R2) ∈ U → 0 < ρ →
    ∀ (g : Fin 2 → ℝ → R2 → ℝ),
      (∀ c, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g c z.1 z.2) (Icc a b ×ˢ U)) →
    ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
    (∀ c c' : Fin 2, ∀ p ≤ n, ∀ k ≤ n, ∀ t ∈ Icc a b,
      Analysis.cnormOn U k (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (g c s) x) (Icc a b) t) ≤
        ENNReal.ofReal (A p k)) →
    ∀ (xc y : ℝ → R2), ContDiffOn ℝ ∞ xc (Icc a b) → ContDiffOn ℝ ∞ y (Icc a b) →
    (∀ s ∈ Icc a b, ∀ σ : ℝ, |σ| ≤ 4 → ∀ x ∈ Metric.ball (0 : R2) ρ, x + (xc s + σ • y s) ∈ U) →
    ∀ (Np : ℝ), 0 ≤ Np → (∀ l, 1 ≤ l → l ≤ n →
      ∀ s ∈ Icc a b, ‖iteratedDerivWithin l xc (Icc a b) s‖ ≤ Np) →
    ∀ (My : ℝ), 0 ≤ My → (∀ l, 1 ≤ l → l ≤ n →
      ∀ s ∈ Icc a b, ‖iteratedDerivWithin l y (Icc a b) s‖ ≤ My) →
    ∀ j ≤ n, ∀ δ : ℝ, 0 < δ → (∀ c' : Fin 2, Kit.Weight.Bdd δ W j (fun s ↦ y s c') (Icc a b)) →
      ∀ c : Fin 2, Kit.Weight.Bdd (Cr * (1 + Np + My) ^ n * Kw * (∑ p ∈ Finset.range (n + 1),
        ∑ q ∈ Finset.range (n + 1), A p q) * δ)
        W j (fun s ↦ g c s (xc s + y s) - g c s (xc s)) (Icc a b) := by
  obtain ⟨Ct, hCt0, htr⟩ := rowTransportOn_ring n 0
  refine ⟨2 * 2 ^ n * Ct, by positivity, ?_⟩
  intro a b hab Kw W hW hKw1 hW1 U ρ hU h0U hρ g hg A hA0 hrows xc y hxc hy hgeo Np hNp hxcR My hMy
      hycap j hj δ hδ hyB c
  have hsegU : ∀ s ∈ Icc a b, ∀ σ : ℝ, |σ| ≤ 4 → xc s + σ • y s ∈ U := fun s hs σ hσ ↦ by
    simpa using hgeo s hs σ hσ 0 (Metric.mem_ball_self hρ)
  set S : ℝ := ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), A p q with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hA0 p q
  have hgc := hg c
  have hread : ∀ (z : ℝ → R2), ContDiffOn ℝ ∞ z (Icc a b) → (∀ s ∈ Icc a b, z s ∈ U) →
      ContDiffOn ℝ ∞ (fun s ↦ g c s (z s)) (Icc a b) :=
    fun z hz hzU ↦ hgc.comp (contDiffOn_id.prodMk hz) (fun s hs ↦ ⟨hs, hzU s hs⟩)
  have hy1 : ContDiffOn ℝ ∞ (fun s ↦ g c s (xc s + y s)) (Icc a b) :=
    hread _ (hxc.add hy) (fun s hs ↦ by simpa using hsegU s hs 1 (by norm_num))
  have hy0 : ContDiffOn ℝ ∞ (fun s ↦ g c s (xc s)) (Icc a b) :=
    hread _ hxc (fun s hs ↦ by simpa using hsegU s hs 0 (by norm_num))
  obtain ⟨G, hGsm, hG1, hG0, hGd⟩ :=
    siteRows_of_nodeRows_ring_s_pot_3_aux_segCompBaseOn hU (g c) hgc xc y hxc hy hsegU
  intro ii hii t ht
  have hM : ∀ σ ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin ii (fun s ↦ deriv (G s) σ) (Icc a b) t| ≤
      (2 * 2 ^ n * Ct * (1 + Np + My) ^ n * Kw * S * δ) * W ii := by
    intro σ hσ
    have hσ4 : |σ| ≤ 4 := by rw [abs_of_nonneg hσ.1]; linarith [hσ.2]
    set α : ℝ → R2 := fun s ↦ xc s + σ • y s with hαdef
    have hα : ContDiffOn ℝ ∞ α (Icc a b) := hxc.add (hy.const_smul σ)
    have hαrows : ∀ l, 1 ≤ l → l ≤ n →
        ∀ s ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) s‖ ≤ Np + My := by
      intro l hl1 hln s hs
      have hUD := uniqueDiffOn_Icc hab
      have e1 : iteratedDerivWithin l α (Icc a b) s =
          iteratedDerivWithin l xc (Icc a b) s + σ • iteratedDerivWithin l y (Icc a b) s := by
        have hfun : α = xc + fun s ↦ σ • y s := by funext s'; simp [hαdef]
        rw [hfun, iteratedDerivWithin_add hs hUD
            ((hxc.contDiffWithinAt hs).of_le (by exact_mod_cast le_top))
          (((hy.const_smul σ).contDiffWithinAt hs).of_le (by exact_mod_cast le_top))]
        congr 1
        exact iteratedDerivWithin_fun_const_smul_field σ y
      rw [e1]
      refine (norm_add_le _ _).trans (add_le_add (hxcR l hl1 hln s hs) ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ.1]
      calc σ * ‖iteratedDerivWithin l y (Icc a b) s‖ ≤ 1 * ‖iteratedDerivWithin l y (Icc a b) s‖ :=
            mul_le_mul_of_nonneg_right hσ.2 (norm_nonneg _)
        _ ≤ My := by rw [one_mul]; exact hycap l hl1 hln s hs
    have hfac : ∀ c' : Fin 2, Kit.Weight.Bdd (Ct * S * (1 + Np + My) ^ n) W j
        (fun s ↦ ∂[c'] (g c s) (α s)) (Icc a b) := by
      intro c' l hl s hs
      have hpd : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∂[c'] (g c z.1) z.2) (Icc a b ×ˢ U) :=
        (Layer.contDiffOn_iteratedPartialDeriv_jets (g c) a b hab U hU h0U hgc [c']).1
      have h := htr hab (fun s x ↦ ∂[c'] (g c s) x) α U (Metric.ball (0 : R2) ρ) hU
          Metric.isOpen_ball
        (fun s hs x hx ↦ hgeo s hs σ hσ4 x hx) hpd hα A hA0
        (fun p hp k hk t ht ↦ hrows c c' p hp k (by omega) t ht)
        (Np + My) (by positivity) hαrows l (hl.trans hj) 0 le_rfl s hs
      simp only [zero_add] at h
      have hB0 : 0 ≤ Ct * (∑ p ∈ Finset.range (l + 1), ∑ q ∈ Finset.range (l + 1), A p q) *
          (1 + (Np + My)) ^ l := by
        have : 0 ≤ ∑ p ∈ Finset.range (l + 1), ∑ q ∈ Finset.range (l + 1), A p q :=
          Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hA0 p q
        positivity
      have hpt := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hB0 h [] (by simp) 0
          (Metric.mem_ball_self hρ)
      simp only [iteratedPartialDeriv_word, zero_add] at hpt
      calc |iteratedDerivWithin l (fun s ↦ ∂[c'] (g c s) (α s)) (Icc a b) s|
          ≤ Ct * (∑ p ∈ Finset.range (l + 1), ∑ q ∈ Finset.range (l + 1), A p q) *
            (1 + (Np + My)) ^ l := hpt
        _ ≤ Ct * S * (1 + Np + My) ^ n := by
            have hl' : l ≤ n := hl.trans hj
            have hsub : (∑ p ∈ Finset.range (l + 1), ∑ q ∈ Finset.range (l + 1), A p q) ≤ S :=
              calc (∑ p ∈ Finset.range (l + 1), ∑ q ∈ Finset.range (l + 1), A p q)
                  ≤ ∑ p ∈ Finset.range (l + 1), ∑ q ∈ Finset.range (n + 1), A p q :=
                    Finset.sum_le_sum fun p _ ↦
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                      (fun q _ _ ↦ hA0 p q)
                _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                    (fun p _ _ ↦ Finset.sum_nonneg fun q _ ↦ hA0 p q)
            have h2 : ((1 : ℝ) + (Np + My)) ^ l ≤ (1 + Np + My) ^ n := by
              rw [show (1 : ℝ) + (Np + My) = 1 + Np + My by ring]
              exact pow_le_pow_right₀ (by linarith) hl'
            exact mul_le_mul (mul_le_mul_of_nonneg_left hsub hCt0) h2 (pow_nonneg (by positivity) l)
                (mul_nonneg hCt0 hS0)
        _ ≤ Ct * S * (1 + Np + My) ^ n * W l := le_mul_of_one_le_right (by positivity) (hW1 l)
    have hfacS : ∀ c' : Fin 2, ContDiffOn ℝ j (fun s ↦ ∂[c'] (g c s) (α s)) (Icc a b) := by
      intro c'
      have hinf : ContDiffOn ℝ ∞ (fun s ↦ ∂[c'] (g c s) (α s)) (Icc a b) := by
        have h :=
          (Layer.contDiffOn_iteratedPartialDeriv_jets (g c) a b hab U hU h0U hgc [c']).1.comp
          (contDiffOn_id.prodMk hα) (fun s hs ↦ ⟨hs, hsegU s hs σ hσ4⟩)
        exact h.congr (fun s _ ↦ rfl)
      exact hinf.of_le (by exact_mod_cast le_top)
    have hyS : ∀ c' : Fin 2, ContDiffOn ℝ j (fun s ↦ y s c') (Icc a b) := by
      intro c'
      have hinf : ContDiffOn ℝ ∞ (fun s ↦ (EuclideanSpace.proj c' : R2 →L[ℝ] ℝ) (y s)) (Icc a b) :=
        (EuclideanSpace.proj c' : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hy
      exact (hinf.of_le (by exact_mod_cast le_top)).congr fun s _ ↦ rfl
    have hprod : ∀ c' : Fin 2, Kit.Weight.Bdd (2 ^ j * Kw * (Ct * S * (1 + Np + My) ^ n) * δ) W j
        (fun s ↦ ∂[c'] (g c s) (α s) * y s c') (Icc a b) := fun c' ↦
      Kit.Weight.Bdd.mul hab hW (hfacS c') (hyS c') (hfac c') (hyB c')
    have hsum2 := Kit.Weight.Bdd.add hab ((hfacS 0).mul (hyS 0)) ((hfacS 1).mul (hyS 1))
        (hprod 0) (hprod 1)
    have hder : Set.EqOn (fun s ↦ deriv (G s) σ)
        (fun s ↦ ∂[0] (g c s) (α s) * y s 0 + ∂[1] (g c s) (α s) * y s 1) (Icc a b) := by
      intro s hs
      change deriv (G s) σ = _
      rw [hGd s hs σ hσ]
      have hv : y s = (y s 0) • e 0 + (y s 1) • e 1 := by ext i'; fin_cases i' <;> simp [e]
      have hL := congrArg (fderiv ℝ (g c s) (xc s + σ • y s)) hv
      rw [hL, map_add, map_smul, map_smul]
      simp only [PDE.partialDeriv, smul_eq_mul, hαdef]
      have he : ∀ i', (EuclideanSpace.single i' (1 : ℝ) : R2) = e i' := fun i' ↦ rfl
      rw [he, he]; ring
    rw [iteratedDerivWithin_congr hder ht]
    refine (hsum2 ii hii t ht).trans ?_
    have hWii : 0 ≤ W ii := (hW.pos ii).le
    apply mul_le_mul_of_nonneg_right _ hWii
    have h2j : (2 : ℝ) ^ j ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hj
    have hX : 0 ≤ Kw * (Ct * S * (1 + Np + My) ^ n) * δ := by positivity
    have key := mul_le_mul_of_nonneg_right h2j hX
    have e1 : 2 ^ j * Kw * (Ct * S * (1 + Np + My) ^ n) * δ =
        2 ^ j * (Kw * (Ct * S * (1 + Np + My) ^ n) * δ) := by ring
    have e2 : 2 * 2 ^ n * Ct * (1 + Np + My) ^ n * Kw * S * δ =
        2 * (2 ^ n * (Kw * (Ct * S * (1 + Np + My) ^ n) * δ)) := by ring
    rw [e1, e2]; linarith
  have hseg := timeReg_layer_ampRows_ring_s_asm_2_auxfb_segMVT hab G hGsm ii ht _ hM
  have hfun1 : (fun s ↦ G s 1) = fun s ↦ g c s (xc s + y s) := funext hG1
  have hfun0 : (fun s ↦ G s 0) = fun s ↦ g c s (xc s) := funext hG0
  rw [hfun1, hfun0] at hseg
  rw [SolutionConstruction.fan_kit_aux_dsub ht (uniqueDiffOn_Icc hab)
      ((hy1.contDiffWithinAt ht).of_le (by exact_mod_cast (le_top : (ii : ℕ∞) ≤ ⊤)))
    ((hy0.contDiffWithinAt ht).of_le (by exact_mod_cast (le_top : (ii : ℕ∞) ≤ ⊤)))]
  simpa [hSdef] using hseg

/-- Weighted rows of the steering displacement difference `g(s, x_c + y) - g(s, x_c)`. -/
theorem siteRows_of_nodeRows_ring_s_pot_3_aux_steerDisp (n : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧
    ∀ {a b : ℝ}, a < b → ∀ {Kw : ℝ} {W : ℕ → ℝ}, Kit.Weight.SubMult Kw W → 1 ≤ Kw → (∀ l, 1 ≤ W l) →
    ∀ (g : Fin 2 → ℝ → R2 → ℝ),
      (∀ c, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g c z.1 z.2) (Icc a b ×ˢ univ)) →
    ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
    (∀ c c' : Fin 2, ∀ p ≤ n, ∀ k ≤ n, ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (g c s) x) (Icc a b) t) ≤
        ENNReal.ofReal (A p k)) →
    ∀ (xc y : ℝ → R2), ContDiffOn ℝ ∞ xc (Icc a b) → ContDiffOn ℝ ∞ y (Icc a b) →
    ∀ (Np : ℝ), 0 ≤ Np → (∀ l, 1 ≤ l → l ≤ n →
      ∀ s ∈ Icc a b, ‖iteratedDerivWithin l xc (Icc a b) s‖ ≤ Np) →
    ∀ (My : ℝ), 0 ≤ My → (∀ l, 1 ≤ l → l ≤ n →
      ∀ s ∈ Icc a b, ‖iteratedDerivWithin l y (Icc a b) s‖ ≤ My) →
    ∀ j ≤ n, ∀ δ : ℝ, 0 < δ → (∀ c' : Fin 2, Kit.Weight.Bdd δ W j (fun s ↦ y s c') (Icc a b)) →
      ∀ c : Fin 2, Kit.Weight.Bdd (Cr * (1 + Np + My) ^ n * Kw * (∑ p ∈ Finset.range (n + 1),
        ∑ q ∈ Finset.range (n + 1), A p q) * δ)
        W j (fun s ↦ g c s (xc s + y s) - g c s (xc s)) (Icc a b) := by
  obtain ⟨Cr, hCr0, h⟩ := siteRows_of_nodeRows_ring_s_pot_3_aux_steerDispOn n
  refine ⟨Cr, hCr0, ?_⟩
  intro a b hab Kw W hW hKw1 hW1 g hg A hA0 hrows xc y hxc hy Np hNp hxcR My hMy hycap
      j hj δ hδ hyB c
  exact h hab hW hKw1 hW1 univ 1 isOpen_univ (mem_univ _) one_pos g hg A hA0
    (fun c c' p hp k hk t ht ↦
      (Analysis.cnormOn_univ _ _).trans_le (hrows c c' p hp k hk t ht)) xc y hxc hy
    (fun _ _ _ _ _ _ ↦ mem_univ _) Np hNp hxcR My hMy hycap j hj δ hδ hyB c

end SolutionConstruction
end Ring
end EulerBlowup
