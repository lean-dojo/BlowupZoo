/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Strain
import BoussinesqBlowup.Layer.TimeRates.Shear.StructuredShear
import EulerBlowup.Layer.TimeRates.NodePieces.DuhamelRows

public import EulerBlowup.Layer.TimeRates.ShearDecomp.TimeRows

/-!
# Structured time rows of the shear

The structured shear rows `StructuredShearTimeRowsRing` hold for the ring layer built with a
velocity law satisfying `Ring3D.KaxiFacts` and an admissible corrector bump `χ₀`
(`structuredShearTimeRows_ring`). Their two rows bound the time derivatives of
`∇v_layer(0) + Ω shear(ξ)` and of the cross term `⟨ξ̂, ∇v_layer(0) ξ̂^⊥⟩` with explicit constants
(`structuredShearTimeRows_ring_s_asm_3_aux_siteShear`,
`structuredShearTimeRows_ring_s_asm_3_aux_leverCross`), and above the frequency threshold
`NthrSSRing` the constants are absorbed (`nthrSSRing_spec`). The node rows of the shear
decomposition are in `EulerBlowup.Layer.TimeRates.ShearDecomp.NodeRows`, and its time rows and
the definition of `StructuredShearTimeRowsRing` in
`EulerBlowup.Layer.TimeRates.ShearDecomp.TimeRows`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer
variable {g : RingGeom}

/-- The first structured shear row with explicit constants: `∇v_layer(0) + Ω shear(ξ)` has `j'`-th
time derivatives at most
`Cs j' ((log N) ^ c (L + (bbar + bbarE) σ)) ^ j' N ^ (-(7/4) β) ν growth(t) θ_seed`, where
`bbarE L ^ a` bounds the amplitude generator rows on the whole stage. -/
private theorem structuredShearTimeRows_ring_s_asm_3_aux_siteShear (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : IsCorrectorBumpN g χ₀) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ Cs : ℕ → ℝ, (∀ n, 0 ≤ Cs n) ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (bbarE : ℝ), 0 ≤ bbarE → Nprev ≤ L →
      (∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbarE * L ^ a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0 +
            R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s • Layer.shearCLM (R.xi p.N s))
              (Icc t₁ B.τ) t‖ ≤
          Cs j' * (Real.log p.N ^ c * (L + (bbar + bbarE) * B.sigma κ)) ^ j' * p.N ^
            (-(7 / 4 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  classical
  obtain ⟨c, hc1, Namp, hamp⟩ := nodeRows_piece_ring_s_pot_0_aux_siteAmps g Pr β Cg
  obtain ⟨Cs, hCs0, Nsd, hsd⟩ :=
    timeRows_shearDecomp_ring_s_asm_4_aux_main g Kop hK Pr β Cg hCg χ₀ hχ
  set c' : ℝ := max c 2
  have hc'2 : 2 ≤ c' := le_max_right _ _
  have hcc' : c ≤ c' := le_max_left _ _
  set cS : ℕ → ℝ := fun j ↦ 36 * c' ^ 12 * Layer.rowG c' j * (18 * c' ^ 12) ^ j with hcS
  have hcS0 : ∀ j, 0 ≤ cS j := fun j ↦ by simp only [hcS]; unfold Layer.rowG; positivity
  set D : ℕ → ℝ := fun n ↦ Cs n + ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * Cs k * cS (n - k) with hD
  have hD0 : ∀ n, 0 ≤ D n := fun n ↦
    add_nonneg (hCs0 n) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCs0 k)) (hcS0 _))
  refine ⟨c, hc1, D, hD0, max Namp Nsd, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBg hi hPL t₁ bbar ht₁ ht₁τ hampR bbarE hbbarE hNL
      hampE j' hj' t ht
  have hNamp : Namp ≤ p.N := (le_max_left _ _).trans hpN
  have hNsd : Nsd ≤ p.N := (le_max_right _ _).trans hpN
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hU : UniqueDiffOn ℝ (Icc t₁ B.τ) := uniqueDiffOn_Icc ht₁τ
  have hNp1 : 0 < Nprev⁻¹ := inv_pos.2 (lt_of_lt_of_le one_pos hG.Nprev.1)
  have htIn : B.tIn ≤ t₁ := by linarith
  have hsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc htIn le_rfl
  have hL1 : 1 ≤ L := K.P_one.trans hPL
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hampR 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  set Lg : ℝ := Real.log p.N ^ c with hLg
  have hLg1 : 1 ≤ Lg := Real.one_le_rpow hlog (by linarith)
  have hLg0 : 0 ≤ Lg := zero_le_one.trans hLg1
  set L₁ : ℝ := Lg * L with hL₁
  have hL₁0 : 0 ≤ L₁ := mul_nonneg hLg0 hL0
  set Rt : ℝ := L + (bbar + bbarE) * B.sigma κ with hRt
  have hLR : L ≤ Rt := by rw [hRt]; nlinarith
  have hR0 : 0 ≤ Rt := hL0.trans hLR
  set Rg : ℝ := Lg * Rt with hRg
  have hRg0 : 0 ≤ Rg := mul_nonneg hLg0 hR0
  have hRtRg : Rt ≤ Rg := by rw [hRg]; exact le_mul_of_one_le_left hR0 hLg1
  have hL₁Rg : L₁ ≤ Rg := by rw [hL₁, hRg]; exact mul_le_mul_of_nonneg_left hLR hLg0
  have hnu : 0 ≤ B.nu κ p.N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  set GT : ℝ := R.growth t * p.thetaSeed
  have hGT0 : 0 ≤ GT := mul_nonneg (hA t (hsub ht)).1 (Real.rpow_pos_of_pos hNpos _).le
  have hX0 : 0 ≤ B.nu κ p.N * GT := mul_nonneg hnu hGT0
  obtain ⟨⟨hξs, hRs⟩, hrowsA⟩ := hamp p hpβ hNamp R K Nprev hH hA i L hBg hPL t₁ bbar ht₁ ht₁τ hampR
  obtain ⟨δ, hδs, hUs, hrows⟩ :=
    hsd p hpβ hNsd R K Nprev hH hA i L hBg hi hPL t₁ bbar ht₁ ht₁τ hampR bbarE hbbarE hNL hampE
  have hξ0 : ∀ s ∈ Icc t₁ B.τ, R.xi p.N s ≠ 0 := fun s hs ↦
    structuredShearTimeRows_ring_s_asm_3_aux_xi_ne R K hH s (hsub hs)
  have hrow0 : ∀ j, 0 ≤ Layer.rowG c' j := fun j ↦ by unfold Layer.rowG; positivity
  have hrow1 : ∀ j, 1 ≤ Layer.rowG c' j := fun j ↦ by
    unfold Layer.rowG; exact one_le_pow₀ (by linarith)
  have hξrows : ∀ j ≤ i + 1, ∀ s ∈ Icc t₁ B.τ,
      ‖iteratedDerivWithin j (fun s ↦ R.xi p.N s) (Icc t₁ B.τ) s‖ ≤
        Layer.rowG c' j * L₁ ^ j * ‖R.xi p.N s‖ := by
    intro j hj s hs
    have hm := Layer.timeRows_solOp_aux_rowG_mono hc1 hcc' j
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      rw [pow_zero, mul_one, iteratedDerivWithin_zero]
      exact le_mul_of_one_le_left (norm_nonneg _) (hrow1 0)
    · refine ((hrowsA j hj s hs).1).trans ?_
      have hpow : Real.log p.N ^ c * L ^ j ≤ L₁ ^ j := by
        rw [hL₁, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hL0 _)
        have : Lg ≤ Lg ^ j := le_self_pow₀ hLg1 (by omega)
        rw [hLg] at this ⊢; exact this
      calc Layer.rowG c j * Real.log p.N ^ c * L ^ j * ‖R.xi p.N s‖
          = Layer.rowG c j * (Real.log p.N ^ c * L ^ j) * ‖R.xi p.N s‖ := by ring
        _ ≤ Layer.rowG c' j * L₁ ^ j * ‖R.xi p.N s‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul hm hpow (by positivity) (hrow0 j))
              (norm_nonneg _)
  obtain ⟨-, -, hS⟩ := Layer.xiShear_timeRows ht₁τ hc'2 (jm := i + 1) hL₁0
      (fun s ↦ R.xi p.N s) hξs hξ0 hξrows
  obtain ⟨hSs, hSb⟩ := hS
  have hSb' : ∀ k ≤ j', ‖iteratedDerivWithin k (fun s ↦ Layer.shearCLM (R.xi p.N s))
      (Icc t₁ B.τ) t‖ ≤
      cS k * L₁ ^ k * 1 := by
    intro k hk
    refine (hSb k (hk.trans hj') t ht).trans (le_of_eq ?_)
    simp only [hcS]; rw [mul_pow]; ring
  have hΩs := structuredShearTimeRows_ring_s_asm_3_aux_Omega_smooth Pr R Nprev hRs
  set Sf : ℝ → (R2 →L[ℝ] R2) := fun s ↦ Layer.shearCLM (R.xi p.N s) with hSf
  set Wf : ℝ → (R2 →L[ℝ] R2) := fun s ↦ fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0 +
    (R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s + δ s) • Layer.shearCLM (R.xi p.N s) with hWf
  set Vf : ℝ → (R2 →L[ℝ] R2) := fun s ↦ ContinuousLinearMap.lsmul ℝ ℝ (δ s) (Sf s) with hVf
  have hWs : ContDiffOn ℝ ∞ Wf (Icc t₁ B.τ) := hUs.add ((hΩs.add hδs).smul hSs)
  have hVs : ContDiffOn ℝ ∞ Vf (Icc t₁ B.τ) := by fun_prop
  have hF : (fun s ↦ fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0 +
      R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s • Layer.shearCLM (R.xi p.N s))
      = Wf - Vf := by
    funext s
    simp only [hWf, hVf, hSf, Pi.sub_apply, ContinuousLinearMap.lsmul_apply]
    rw [show (R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s + δ s) • Layer.shearCLM (R.xi p.N s) =
      R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s • Layer.shearCLM (R.xi p.N s) +
        δ s • Layer.shearCLM (R.xi p.N s) from
      add_smul (R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s) (δ s) (Layer.shearCLM (R.xi p.N s))]
    abel
  rw [hF, iteratedDerivWithin_sub ht hU ((hWs t ht).of_le (by exact_mod_cast le_top))
    ((hVs t ht).of_le (by exact_mod_cast le_top))]
  refine (norm_sub_le _ _).trans ?_
  have hW := (hrows j' hj' t ht).2
  have hV : ‖iteratedDerivWithin j' Vf (Icc t₁ B.τ) t‖ ≤
      (∑ k ∈ Finset.range (j' + 1), (j'.choose k : ℝ) * Cs k * cS (j' - k)) * Rg ^ j' *
        (p.N ^ (-(7 / 4 * p.β)) * (B.nu κ p.N * GT) * 1) := by
    refine Layer.timeRows_siteShear_aux_leib ht₁τ (ContinuousLinearMap.lsmul ℝ ℝ)
        ContinuousLinearMap.opNorm_lsmul_le hδs hSs j' ht
      hCs0 hcS0 (by positivity) zero_le_one hR0 hL₁0 hRtRg hL₁Rg ?_ hSb'
    intro k hk
    rw [Real.norm_eq_abs]
    exact ((hrows k (hk.trans hj') t ht).1).trans (le_of_eq (by ring))
  have hN15 : p.N ^ (-(15 / 4 * p.β)) ≤ p.N ^ (-(7 / 4 * p.β)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [p.β_pos])
  have hRtj : Rt ^ j' ≤ Rg ^ j' := pow_le_pow_left₀ hR0 hRtRg j'
  have hW' : ‖iteratedDerivWithin j' Wf (Icc t₁ B.τ) t‖ ≤ Cs j' * Rg ^ j' * p.N ^ (-(7 / 4 * p.β)) *
      (B.nu κ p.N * GT) := by
    refine hW.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hRtj (hCs0 _)) hN15
      (Real.rpow_nonneg hNpos.le _) (mul_nonneg (hCs0 _) (pow_nonneg hRg0 _))) hX0
  calc ‖iteratedDerivWithin j' Wf (Icc t₁ B.τ) t‖ + ‖iteratedDerivWithin j' Vf (Icc t₁ B.τ) t‖
      ≤ Cs j' * Rg ^ j' * p.N ^ (-(7 / 4 * p.β)) * (B.nu κ p.N * GT) +
        (∑ k ∈ Finset.range (j' + 1), (j'.choose k : ℝ) * Cs k * cS (j' - k)) * Rg ^ j' *
          (p.N ^ (-(7 / 4 * p.β)) * (B.nu κ p.N * GT) * 1) := add_le_add hW' hV
    _ = D j' * Rg ^ j' * p.N ^ (-(7 / 4 * p.β)) * (B.nu κ p.N * GT) := by simp only [hD]; ring

/-- The second structured shear row with explicit constants: the cross term `⟨ξ̂, ∇v_layer(0) ξ̂^⊥⟩`
has `j'`-th time derivatives at most
`Cs j' ((log N) ^ c (L + (bbar + bbarE) σ)) ^ j' N ^ (-(15/4) β) ν growth(t) θ_seed`. -/
private theorem structuredShearTimeRows_ring_s_asm_3_aux_leverCross (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : IsCorrectorBumpN g χ₀) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ Cs : ℕ → ℝ, (∀ n, 0 ≤ Cs n) ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (bbarE : ℝ), 0 ≤ bbarE → Nprev ≤ L →
      (∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbarE * L ^ a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (fun s ↦ inner ℝ (‖R.xi p.N s‖⁻¹ • R.xi p.N s)
            ((fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0)
              (Layer.perp (‖R.xi p.N s‖⁻¹ • R.xi p.N s))))
              (Icc t₁ B.τ) t| ≤
          Cs j' * (Real.log p.N ^ c * (L + (bbar + bbarE) * B.sigma κ)) ^ j' * p.N ^
            (-(15 / 4 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  classical
  obtain ⟨c, hc1, Namp, hamp⟩ := nodeRows_piece_ring_s_pot_0_aux_siteAmps g Pr β Cg
  obtain ⟨Cs, hCs0, Nsd, hsd⟩ :=
    timeRows_shearDecomp_ring_s_asm_4_aux_main g Kop hK Pr β Cg hCg χ₀ hχ
  set c' : ℝ := max c 2
  have hc'2 : 2 ≤ c' := le_max_right _ _
  have hcc' : c ≤ c' := le_max_left _ _
  have hrow0 : ∀ j, 0 ≤ Layer.rowG c' j := fun j ↦ by unfold Layer.rowG; positivity
  have hrow1 : ∀ j, 1 ≤ Layer.rowG c' j := fun j ↦ by
    unfold Layer.rowG; exact one_le_pow₀ (by linarith)
  set E₁ : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * Cs k * Layer.rowG c' (m - k)
  have hE₁0 : ∀ m, 0 ≤ E₁ m := fun m ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCs0 k)) (hrow0 _)
  set E₂ : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * Layer.rowG c' k * E₁ (n - k)
  have hE₂0 : ∀ n, 0 ≤ E₂ n := fun n ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hrow0 k)) (hE₁0 _)
  set cQ : ℕ → ℝ := fun n ↦ Layer.rowG c' n * (18 * c' ^ 12) ^ n with hcQ
  have hcQ0 : ∀ n, 0 ≤ cQ n := fun n ↦ mul_nonneg (hrow0 n) (by positivity)
  set D : ℕ → ℝ := fun j ↦ ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * cQ k * E₂ (j - k)
  have hD0 : ∀ j, 0 ≤ D j := fun j ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hcQ0 k)) (hE₂0 _)
  refine ⟨c, hc1, D, hD0, max Namp Nsd, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBg hi hPL t₁ bbar ht₁ ht₁τ hampR bbarE hbbarE hNL
      hampE j' hj' t ht
  have hNamp : Namp ≤ p.N := (le_max_left _ _).trans hpN
  have hNsd : Nsd ≤ p.N := (le_max_right _ _).trans hpN
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hU : UniqueDiffOn ℝ (Icc t₁ B.τ) := uniqueDiffOn_Icc ht₁τ
  have hNp1 : 0 < Nprev⁻¹ := inv_pos.2 (lt_of_lt_of_le one_pos hG.Nprev.1)
  have htIn : B.tIn ≤ t₁ := by linarith
  have hsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc htIn le_rfl
  have hL1 : 1 ≤ L := K.P_one.trans hPL
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hampR 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  set Lg : ℝ := Real.log p.N ^ c with hLg
  have hLg1 : 1 ≤ Lg := Real.one_le_rpow hlog (by linarith)
  have hLg0 : 0 ≤ Lg := zero_le_one.trans hLg1
  set L₁ : ℝ := Lg * L with hL₁
  have hL₁0 : 0 ≤ L₁ := mul_nonneg hLg0 hL0
  set Rt : ℝ := L + (bbar + bbarE) * B.sigma κ with hRt
  have hLR : L ≤ Rt := by rw [hRt]; nlinarith
  have hR0 : 0 ≤ Rt := hL0.trans hLR
  set Rg : ℝ := Lg * Rt with hRg
  have hRg0 : 0 ≤ Rg := mul_nonneg hLg0 hR0
  have hRtRg : Rt ≤ Rg := by rw [hRg]; exact le_mul_of_one_le_left hR0 hLg1
  have hL₁Rg : L₁ ≤ Rg := by rw [hL₁, hRg]; exact mul_le_mul_of_nonneg_left hLR hLg0
  have hnu : 0 ≤ B.nu κ p.N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  set GT : ℝ := R.growth t * p.thetaSeed
  have hGT0 : 0 ≤ GT := mul_nonneg (hA t (hsub ht)).1 (Real.rpow_pos_of_pos hNpos _).le
  set X₀ : ℝ := p.N ^ (-(15 / 4 * p.β)) * (B.nu κ p.N * GT) with hX₀
  have hX₀0 : 0 ≤ X₀ := mul_nonneg (Real.rpow_nonneg hNpos.le _) (mul_nonneg hnu hGT0)
  obtain ⟨⟨hξs, hRs⟩, hrowsA⟩ := hamp p hpβ hNamp R K Nprev hH hA i L hBg hPL t₁ bbar ht₁ ht₁τ hampR
  obtain ⟨δ, hδs, hUs, hrows⟩ :=
    hsd p hpβ hNsd R K Nprev hH hA i L hBg hi hPL t₁ bbar ht₁ ht₁τ hampR bbarE hbbarE hNL hampE
  have hξ0 : ∀ s ∈ Icc t₁ B.τ, R.xi p.N s ≠ 0 := fun s hs ↦
    structuredShearTimeRows_ring_s_asm_3_aux_xi_ne R K hH s (hsub hs)
  have hξrows : ∀ j ≤ i + 1, ∀ s ∈ Icc t₁ B.τ,
      ‖iteratedDerivWithin j (fun s ↦ R.xi p.N s) (Icc t₁ B.τ) s‖ ≤
        Layer.rowG c' j * L₁ ^ j * ‖R.xi p.N s‖ := by
    intro j hj s hs
    have hm := Layer.timeRows_solOp_aux_rowG_mono hc1 hcc' j
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      rw [pow_zero, mul_one, iteratedDerivWithin_zero]
      exact le_mul_of_one_le_left (norm_nonneg _) (hrow1 0)
    · refine ((hrowsA j hj s hs).1).trans ?_
      have hpow : Real.log p.N ^ c * L ^ j ≤ L₁ ^ j := by
        rw [hL₁, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hL0 _)
        have : Lg ≤ Lg ^ j := le_self_pow₀ hLg1 (by omega)
        rw [hLg] at this ⊢; exact this
      calc Layer.rowG c j * Real.log p.N ^ c * L ^ j * ‖R.xi p.N s‖
          = Layer.rowG c j * (Real.log p.N ^ c * L ^ j) * ‖R.xi p.N s‖ := by ring
        _ ≤ Layer.rowG c' j * L₁ ^ j * ‖R.xi p.N s‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul hm hpow (by positivity) (hrow0 j))
              (norm_nonneg _)
  obtain ⟨⟨hqs, hqb⟩, -, hS⟩ :=
    Layer.xiShear_timeRows ht₁τ hc'2 (jm := i + 1) hL₁0 (fun s ↦ R.xi p.N s) hξs hξ0 hξrows
  have hΩs := structuredShearTimeRows_ring_s_asm_3_aux_Omega_smooth Pr R Nprev hRs
  obtain ⟨Lp, hLp⟩ := Layer.timeRows_props_aux_perpL
  set ξf : ℝ → R2 := fun s ↦ R.xi p.N s with hξf
  set ξt : R2 := R.xi p.N t with hξt
  have hξt0 : ξt ≠ 0 := hξ0 t ht
  set Wf : ℝ → (R2 →L[ℝ] R2) := fun s ↦ fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0 +
    (R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s + δ s) • Layer.shearCLM (R.xi p.N s) with hWf
  have hWs : ContDiffOn ℝ ∞ Wf (Icc t₁ B.τ) := hUs.add ((hΩs.add hδs).smul hS.1)
  have hRtk : ∀ k, Rt ^ k ≤ Rg ^ k := fun k ↦ pow_le_pow_left₀ hR0 hRtRg k
  have hWb : ∀ k ≤ j', ‖iteratedDerivWithin k Wf (Icc t₁ B.τ) t‖ ≤ Cs k * Rg ^ k * X₀ := fun k hk ↦
    ((hrows k (hk.trans hj') t ht).2).trans (by
      rw [hX₀]
      have := mul_le_mul_of_nonneg_left (hRtk k) (hCs0 k)
      calc Cs k * Rt ^ k * p.N ^ (-(15 / 4 * p.β)) * (B.nu κ p.N * GT)
          = (Cs k * Rt ^ k) * (p.N ^ (-(15 / 4 * p.β)) * (B.nu κ p.N * GT)) := by ring
        _ ≤ (Cs k * Rg ^ k) * (p.N ^ (-(15 / 4 * p.β)) * (B.nu κ p.N * GT)) :=
          mul_le_mul_of_nonneg_right this hX₀0
        _ = Cs k * Rg ^ k * (p.N ^ (-(15 / 4 * p.β)) * (B.nu κ p.N * GT)) := by ring)
  set Jf : ℝ → R2 := fun s ↦ Lp (ξf s) with hJf
  have hJs : ContDiffOn ℝ ∞ Jf (Icc t₁ B.τ) := Lp.contDiff.comp_contDiffOn hξs
  have hJb : ∀ k ≤ j', ‖iteratedDerivWithin k Jf (Icc t₁ B.τ) t‖ ≤
      Layer.rowG c' k * L₁ ^ k * ‖ξt‖ := by
    intro k hk
    simp only [hJf]
    rw [Layer.timeRows_Xt_aux_clm Lp ((hξs t ht).of_le (by exact_mod_cast le_top)) hU ht, hLp,
      Tower.frame2D_facts_aux_norm_perp]
    exact hξrows k (hk.trans hj') t ht
  set Af : ℝ → R2 := fun s ↦ (ContinuousLinearMap.id ℝ (R2 →L[ℝ] R2)) (Wf s) (Jf s) with hAf
  have hAs : ContDiffOn ℝ ∞ Af (Icc t₁ B.τ) := hWs.clm_apply hJs
  have hidn : ‖ContinuousLinearMap.id ℝ (R2 →L[ℝ] R2)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hAb : ∀ m ≤ j', ‖iteratedDerivWithin m Af (Icc t₁ B.τ) t‖ ≤ E₁ m * Rg ^ m * (X₀ * ‖ξt‖) :=
    fun m hm ↦
    Layer.timeRows_siteShear_aux_leib ht₁τ (ContinuousLinearMap.id ℝ (R2 →L[ℝ] R2))
      hidn hWs hJs m ht
      hCs0 hrow0 hX₀0
      (norm_nonneg _) hRg0 hL₁0 le_rfl hL₁Rg (fun k hk ↦ hWb k (hk.trans hm))
        (fun k hk ↦ hJb k (hk.trans hm))
  set Bi : R2 →L[ℝ] R2 →L[ℝ] ℝ := innerSL ℝ (E := R2) with hBi
  have hBin : ‖Bi‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, hBi, innerSL_apply_norm]
  set Pf : ℝ → ℝ := fun s ↦ Bi (ξf s) (Af s) with hPf
  have hPs : ContDiffOn ℝ ∞ Pf (Icc t₁ B.τ) := (Bi.contDiff.comp_contDiffOn hξs).clm_apply hAs
  have hξb : ∀ k ≤ j', ‖iteratedDerivWithin k ξf (Icc t₁ B.τ) t‖ ≤
      Layer.rowG c' k * L₁ ^ k * ‖ξt‖ :=
    fun k hk ↦
    hξrows k (hk.trans hj') t ht
  have hPb : ∀ n ≤ j', ‖iteratedDerivWithin n Pf (Icc t₁ B.τ) t‖ ≤
      E₂ n * Rg ^ n * (‖ξt‖ * (X₀ * ‖ξt‖)) := fun n hn ↦
    Layer.timeRows_siteShear_aux_leib ht₁τ Bi hBin hξs hAs n ht hrow0 hE₁0 (norm_nonneg _)
      (by positivity)
      hL₁0 hRg0 hL₁Rg le_rfl (fun k hk ↦ hξb k (hk.trans hn)) (fun k hk ↦ hAb k (hk.trans hn))
  set qf : ℝ → ℝ := fun s ↦ (‖R.xi p.N s‖ ^ 2)⁻¹ with hqf
  have hqb' : ∀ n ≤ j', ‖iteratedDerivWithin n qf (Icc t₁ B.τ) t‖ ≤
      cQ n * L₁ ^ n * (‖ξt‖ ^ 2)⁻¹ := by
    intro n hn
    rw [Real.norm_eq_abs]
    refine (hqb n (hn.trans hj') t ht).trans (le_of_eq ?_)
    simp only [hcQ, hξt]; rw [mul_pow]; ring
  have hmuln : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le _ _
  have hGb : ‖iteratedDerivWithin j' (fun s ↦ ContinuousLinearMap.mul ℝ ℝ (qf s) (Pf s))
      (Icc t₁ B.τ) t‖ ≤
      D j' * Rg ^ j' * ((‖ξt‖ ^ 2)⁻¹ * (‖ξt‖ * (X₀ * ‖ξt‖))) :=
    Layer.timeRows_siteShear_aux_leib ht₁τ (ContinuousLinearMap.mul ℝ ℝ) hmuln hqs hPs
      j' ht hcQ0 hE₂0
      (by positivity)
      (by positivity) hL₁0 hRg0 hL₁Rg le_rfl hqb' hPb
  have hfun : (fun s ↦ inner ℝ (‖R.xi p.N s‖⁻¹ • R.xi p.N s)
      ((fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0) (Layer.perp (‖R.xi p.N s‖⁻¹ • R.xi p.N s)))) =
      fun s ↦ ContinuousLinearMap.mul ℝ ℝ (qf s) (Pf s) := by
    funext s
    simp only [ContinuousLinearMap.mul_apply', hqf, hPf, hBi, hAf, hJf, hξf, hWf,
        ContinuousLinearMap.id_apply, hLp]
    rw [Tower.frame2D_facts_aux_perp_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
      add_apply, smul_apply, Layer.site_cross_sharp_aux_shear, smul_zero, add_zero,
      ← mul_assoc, ← mul_inv, ← sq]
    congr 1
  rw [hfun, ← Real.norm_eq_abs]
  refine hGb.trans (le_of_eq ?_)
  have hcan : (‖ξt‖ ^ 2)⁻¹ * (‖ξt‖ * (X₀ * ‖ξt‖)) = X₀ := by
    field_simp
  rw [hcan, hX₀]; ring

/-- The structured shear rows hold for the ring layer built with a velocity law satisfying
`Ring3D.KaxiFacts` and an admissible corrector bump `χ₀`. -/
theorem structuredShearTimeRows_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
      StructuredShearTimeRowsRing g Kop Pr χ₀ := by
  classical
  intro β Cg hCg
  obtain ⟨c1, hc1, C1, hC1, N1, h1⟩ :=
    structuredShearTimeRows_ring_s_asm_3_aux_siteShear g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨c2, hc2, C2, hC2, N2, h2⟩ :=
    structuredShearTimeRows_ring_s_asm_3_aux_leverCross g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨Cx, Cb, hCxb, hCbm, Nb, hb⟩ := timeRows_kin_ring g β Cg hCg
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  have hCb1 : ∀ n, 1 ≤ Cb n := fun n ↦ (hCxb n).2
  have hCb0 : ∀ n, 0 ≤ Cb n := fun n ↦ zero_le_one.trans (hCb1 n)
  set cm : ℝ := max c1 c2
  have hcm1 : 1 ≤ cm := hc1.trans (le_max_left _ _)
  have hcm0 : 0 ≤ cm := zero_le_one.trans hcm1
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * Cb m := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; linarith [hCb1 m]
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  obtain ⟨ex, hex⟩ : ∃ ex : ℝ, ex = Cb m + |Cg| + cm := ⟨_, rfl⟩
  have hex0 : 0 ≤ ex := by rw [hex]; exact add_nonneg (add_nonneg (hCb0 m) (abs_nonneg _)) hcm0
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℕ → ℝ, Cs = fun n ↦ (C1 n + C2 n) * A ^ n + n * ex := ⟨_, rfl⟩
  have hCsn : ∀ n, Cs n = (C1 n + C2 n) * A ^ n + n * ex := fun n ↦ by rw [hCs]
  have hCs0 : ∀ n, 0 ≤ Cs n := fun n ↦ by
    rw [hCsn]
    exact add_nonneg (mul_nonneg (add_nonneg (hC1 n) (hC2 n)) (pow_nonneg hA0 n))
        (mul_nonneg (Nat.cast_nonneg _) hex0)
  refine ⟨Cs, hCs0, max (max N1 N2) Nb, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA' i L hBg hi hNL t₁ bbar ht₁ ht₁τ hampR j' hj' t ht
  have hN1' : N1 ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN
  have hN2' : N2 ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN
  have hNb' : Nb ≤ p.N := (le_max_right _ _).trans hpN
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hPL : K.P ≤ L := hBg.planar.P_le
  have hL1 : 1 ≤ L := K.P_one.trans hPL
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hampR 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hm0 : p.m0 = m := by rw [hm, Layer.LayerParams.m0, hpβ]
  have him : i ≤ m := hm0 ▸ hi
  have hgauge : p.gauge Cg ≤ Real.log p.N ^ |Cg| := by
    unfold Layer.LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
  have hg0 : 0 ≤ p.gauge Cg := by unfold Layer.LayerParams.gauge; exact Real.rpow_nonneg hlog0 _
  have hσ : B.sigma κ ≤ Real.log p.N ^ |Cg| := by
    obtain ⟨_, hkg, -⟩ := hG.kappa
    obtain ⟨hA1f, hAg⟩ := hG.Aflat
    have h1 : B.sigma κ ≤ p.gauge Cg := by
      unfold Layer.Background.sigma
      calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) :=
            Real.sqrt_le_sqrt (mul_le_mul hkg hAg (by linarith) hg0)
        _ = p.gauge Cg := Real.sqrt_mul_self hg0
    exact h1.trans hgauge
  obtain ⟨-, -, hbE⟩ := hb p hpβ hNb' R K Nprev hH hA' i L hBg
  set bbarE : ℝ := Cb i * Real.log p.N ^ Cb i * L with hbbarE
  have hbbarE0 : 0 ≤ bbarE := by have := hCb0 i; positivity
  have hampE : ∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
        bbarE * L ^ a := by
    intro a ha s hs
    refine (hbE a ha s hs).trans ?_
    rw [hbbarE, pow_succ]
    have h1 : Cb a * Real.log p.N ^ Cb a ≤ Cb i * Real.log p.N ^ Cb i :=
      mul_le_mul (hCbm a i ha) (Real.rpow_le_rpow_of_exponent_le hlog (hCbm a i ha))
        (Real.rpow_nonneg hlog0 _) (hCb0 i)
    calc Cb a * Real.log p.N ^ Cb a * (L ^ a * L) =
          (Cb a * Real.log p.N ^ Cb a) * L * L ^ a := by ring
      _ ≤ (Cb i * Real.log p.N ^ Cb i) * L * L ^ a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hL0) (pow_nonneg hL0 _)
      _ = Cb i * Real.log p.N ^ Cb i * L * L ^ a := by ring
  have hr1 := h1 p hpβ hN1' R K Nprev hH hA' i L hBg hi hPL t₁ bbar ht₁ ht₁τ hampR bbarE hbbarE0 hNL
      hampE j' hj' t ht
  have hr2 := h2 p hpβ hN2' R K Nprev hH hA' i L hBg hi hPL t₁ bbar ht₁ ht₁τ hampR bbarE hbbarE0 hNL
      hampE j' hj' t ht
  set R1 : ℝ := L + bbar * B.sigma κ with hR1
  have hR10 : 0 ≤ R1 := by positivity
  have hLR1 : L ≤ R1 := by rw [hR1]; nlinarith
  have hLe : Real.log p.N ^ Cb i ≤ Real.log p.N ^ Cb m :=
    Real.rpow_le_rpow_of_exponent_le hlog (hCbm i m him)
  set ex0 : ℝ := Cb m + |Cg| with hex0def
  have hex00 : 0 ≤ ex0 := add_nonneg (hCb0 m) (abs_nonneg _)
  have hE1 : 1 ≤ Cb m * Real.log p.N ^ ex0 :=
    one_le_mul_of_one_le_of_one_le (hCb1 m) (Real.one_le_rpow hlog hex00)
  have hpow : Real.log p.N ^ Cb m * Real.log p.N ^ |Cg| = Real.log p.N ^ ex0 := by
    rw [← Real.rpow_add (by linarith)]
  have hrate0' : L + (bbar + bbarE) * B.sigma κ ≤ (A * Real.log p.N ^ ex0) * R1 := by
    have hb1 : bbarE * B.sigma κ ≤ Cb m * Real.log p.N ^ ex0 * R1 := by
      rw [hbbarE, ← hpow]
      calc Cb i * Real.log p.N ^ Cb i * L * B.sigma κ
          ≤ Cb m * Real.log p.N ^ Cb m * R1 * Real.log p.N ^ |Cg| :=
            mul_le_mul
              (mul_le_mul (mul_le_mul (hCbm i m him) hLe (Real.rpow_nonneg hlog0 _) (hCb0 m))
                hLR1 hL0
              (mul_nonneg (hCb0 m) (Real.rpow_nonneg hlog0 _))) hσ hσ0
                (by have := hCb0 m; positivity)
        _ = Cb m * (Real.log p.N ^ Cb m * Real.log p.N ^ |Cg|) * R1 := by ring
    have hb2 : R1 ≤ Cb m * Real.log p.N ^ ex0 * R1 := le_mul_of_one_le_left hR10 hE1
    calc L + (bbar + bbarE) * B.sigma κ = R1 + bbarE * B.sigma κ := by rw [hR1]; ring
      _ ≤ Cb m * Real.log p.N ^ ex0 * R1 + Cb m * Real.log p.N ^ ex0 * R1 := add_le_add hb2 hb1
      _ = (A * Real.log p.N ^ ex0) * R1 := by rw [hA]; ring
  have hrate0 : 0 ≤ L + (bbar + bbarE) * B.sigma κ := by positivity
  have hrate : ∀ cc : ℝ, cc ≤ cm →
      Real.log p.N ^ cc * (L + (bbar + bbarE) * B.sigma κ) ≤ (A * Real.log p.N ^ ex) * R1 := by
    intro cc hcc
    have hlc : Real.log p.N ^ cc ≤ Real.log p.N ^ cm := Real.rpow_le_rpow_of_exponent_le hlog hcc
    have hexsplit : Real.log p.N ^ ex = Real.log p.N ^ cm * Real.log p.N ^ ex0 := by
      rw [← Real.rpow_add (by linarith), hex, hex0def]; ring_nf
    calc Real.log p.N ^ cc * (L + (bbar + bbarE) * B.sigma κ) ≤
          Real.log p.N ^ cm * ((A * Real.log p.N ^ ex0) * R1) :=
          mul_le_mul hlc hrate0' hrate0 (Real.rpow_nonneg hlog0 _)
      _ = (A * Real.log p.N ^ ex) * R1 := by rw [hexsplit]; ring
  have hratej : ∀ cc : ℝ, 0 ≤ cc → cc ≤ cm →
      (Real.log p.N ^ cc * (L + (bbar + bbarE) * B.sigma κ)) ^ j' ≤
        A ^ j' * Real.log p.N ^ ((j' : ℝ) * ex) * R1 ^ j' := by
    intro cc _ hcc
    have h0 : 0 ≤ Real.log p.N ^ cc * (L + (bbar + bbarE) * B.sigma κ) :=
      mul_nonneg (Real.rpow_nonneg hlog0 _) hrate0
    refine (pow_le_pow_left₀ h0 (hrate cc hcc) j').trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (Real.log p.N ^ ex), ← Real.rpow_mul hlog0]
    ring_nf
  have hT1 : 0 ≤ (C1 j' + C2 j') * A ^ j' :=
    mul_nonneg (add_nonneg (hC1 j') (hC2 j')) (pow_nonneg hA0 j')
  have hT2 : 0 ≤ (j' : ℝ) * ex := mul_nonneg (Nat.cast_nonneg _) hex0
  have hexp : Real.log p.N ^ ((j' : ℝ) * ex) ≤ Real.log p.N ^ Cs j' := by
    refine Real.rpow_le_rpow_of_exponent_le hlog ?_
    rw [hCsn]; exact le_add_of_nonneg_left hT1
  have hCj1 : C1 j' * A ^ j' ≤ Cs j' := by
    rw [hCsn]
    have : C1 j' * A ^ j' ≤ (C1 j' + C2 j') * A ^ j' :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hC2 j')) (pow_nonneg hA0 j')
    exact this.trans (le_add_of_nonneg_right hT2)
  have hCj2 : C2 j' * A ^ j' ≤ Cs j' := by
    rw [hCsn]
    have : C2 j' * A ^ j' ≤ (C1 j' + C2 j') * A ^ j' :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hC1 j')) (pow_nonneg hA0 j')
    exact this.trans (le_add_of_nonneg_right hT2)
  have hsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := by
    have hNp1 : 0 < Nprev⁻¹ := inv_pos.2 (lt_of_lt_of_le one_pos hG.Nprev.1)
    exact Icc_subset_Icc (by linarith) le_rfl
  have hX0 : 0 ≤ B.nu κ p.N * (R.growth t * p.thetaSeed) := by
    refine mul_nonneg ?_ (mul_nonneg (hA' t (hsub ht)).1 (Real.rpow_pos_of_pos hNpos _).le)
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have key : ∀ (C cc : ℝ) (a : ℝ), 0 ≤ C → 0 ≤ cc → cc ≤ cm → C * A ^ j' ≤ Cs j' →
      C * (Real.log p.N ^ cc * (L + (bbar + bbarE) * B.sigma κ)) ^ j' * p.N ^ a *
        (B.nu κ p.N * (R.growth t * p.thetaSeed)) ≤
        Cs j' * Real.log p.N ^ Cs j' * R1 ^ j' * p.N ^ a *
          (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
    intro C cc a hC hcc0 hcc hCA
    refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le _)) hX0
    calc C * (Real.log p.N ^ cc * (L + (bbar + bbarE) * B.sigma κ)) ^ j' ≤
        C * (A ^ j' * Real.log p.N ^ ((j' : ℝ) * ex) * R1 ^ j') :=
          mul_le_mul_of_nonneg_left (hratej cc hcc0 hcc) hC
      _ = (C * A ^ j') * Real.log p.N ^ ((j' : ℝ) * ex) * R1 ^ j' := by ring
      _ ≤ Cs j' * Real.log p.N ^ Cs j' * R1 ^ j' :=
          mul_le_mul_of_nonneg_right (mul_le_mul hCA hexp (Real.rpow_nonneg hlog0 _) (hCs0 _))
            (pow_nonneg hR10 _)
  exact ⟨hr1.trans (key (C1 j') c1 _ (hC1 j') (zero_le_one.trans hc1) (le_max_left _ _) hCj1),
    hr2.trans (key (C2 j') c2 _ (hC2 j') (zero_le_one.trans hc2) (le_max_right _ _) hCj2)⟩

/-- The frequency threshold of the ring structured shear rows: the maximum of the threshold they
provide, of `e`, and of the thresholds above which `N ^ (β/8)` absorbs their polylogarithmic
constants for the orders up to `m0 + 1`. -/
def NthrSSRing (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2) (Pr : Layer.Profiles) (χ₀ : R2 → ℝ)
    (h : StructuredShearTimeRowsRing g Kop Pr χ₀) (β Cg : ℝ) (hCg : 0 ≤ Cg) : ℝ :=
  max (max (Classical.choose (Classical.choose_spec (h β Cg hCg)).2) (Real.exp 1))
    (∑ n ∈ Finset.range (Nat.floor (1 / (8 * β)) - 10 + 2),
      |if hβ : 0 < β then
        Classical.choose (Layer.polylog_absorb (Classical.choose (h β Cg hCg) n)
            (Classical.choose (h β Cg hCg) n)
          (β / 8) (div_pos hβ (by norm_num)))
      else 0|)

/-- The ring structured shear rows above `NthrSSRing`, with the constants absorbed: the `j'`-th time
derivatives of `∇v_layer(0) + Ω shear(ξ)` and of the cross term are at most
`(L + bbar σ) ^ j' N ^ (-(13/8) β) ν growth(t) θ_seed` and
`(L + bbar σ) ^ j' N ^ (-(29/8) β) ν growth(t) θ_seed`. -/
theorem nthrSSRing_spec (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Layer.Profiles) (χ₀ : R2 → ℝ)
    (h : StructuredShearTimeRowsRing g Kop Pr χ₀) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∀ (p : Layer.LayerParams), p.β = β → NthrSSRing g Kop Pr χ₀ h β Cg hCg ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0 +
            R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s • Layer.shearCLM (R.xi p.N s))
              (Icc t₁ B.τ) t‖ ≤
          (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(13 / 8 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) ∧
        |iteratedDerivWithin j' (fun s ↦ inner ℝ (‖R.xi p.N s‖⁻¹ • R.xi p.N s)
            ((fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0)
              (Layer.perp (‖R.xi p.N s‖⁻¹ • R.xi p.N s))))
              (Icc t₁ B.τ) t| ≤
          (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(29 / 8 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  intro p hpβ hpN κ B R K Nprev hH hA i L hBg him hNL t₁ bbar ht₁ ht₁τ hamp j' hj' t ht
  have hS := Classical.choose_spec (h β Cg hCg)
  have hS2 := Classical.choose_spec hS.2
  have hβ : 0 < β := hpβ ▸ p.β_pos
  have hN1 : Classical.choose hS.2 ≤ p.N := by
    refine le_trans ?_ hpN
    unfold NthrSSRing
    exact (le_max_left _ (Real.exp 1)).trans (le_max_left _ _)
  obtain ⟨h1, h2⟩ := hS2 p hpβ hN1 R K Nprev hH hA i L hBg him hNL t₁ bbar ht₁ ht₁τ hamp j' hj' t ht
  have hNpos : 0 < p.N := p.N_pos
  have hm0 : p.m0 = Nat.floor (1 / (8 * β)) - 10 := by unfold Layer.LayerParams.m0; rw [hpβ]
  have hmem : j' ∈ Finset.range (Nat.floor (1 / (8 * β)) - 10 + 2) := Finset.mem_range.2 (by omega)
  have hPA := Layer.polylog_absorb (Classical.choose (h β Cg hCg) j')
      (Classical.choose (h β Cg hCg) j') (β / 8)
    (div_pos hβ (by norm_num))
  have hN0 : Classical.choose hPA ≤ p.N := by
    refine le_trans ?_ hpN
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (Finset.single_le_sum (fun n _ ↦ abs_nonneg _) hmem)
    rw [dite_eq_left hβ]
    exact le_abs_self _
  have habs : Classical.choose (h β Cg hCg) j' * Real.log p.N ^ Classical.choose (h β Cg hCg) j' ≤
      p.N ^ (β / 8) :=
    Classical.choose_spec hPA p.N hN0
  have hGa := hH.gauge
  have hL1 : 1 ≤ L := K.P_one.trans hBg.planar.P_le
  have hNinv : 0 ≤ Nprev⁻¹ := inv_nonneg.2 (zero_le_one.trans hGa.Nprev.1)
  have htIn : B.tIn ≤ t := by linarith [ht.1]
  have hgr : 0 ≤ R.growth t := (hA t ⟨htIn, ht.2⟩).1
  have hbbar : 0 ≤ bbar := by
    have h' := hamp 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h'
    exact (norm_nonneg _).trans h'
  have hσ : 0 ≤ B.sigma κ := by unfold Layer.Background.sigma; exact Real.sqrt_nonneg _
  have hν : 0 ≤ B.nu κ p.N := (Layer.piece_size_om_aux_nu p B.toBackground K Nprev Cg hGa).1
  have hΘ : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hR0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hY0 : 0 ≤ B.nu κ p.N * (R.growth t * p.thetaSeed) := by positivity
  exact ⟨Layer.le_of_polylog_absorb hNpos hR0 hY0 habs (by rw [hpβ]; ring) h1,
    Layer.le_of_polylog_absorb hNpos hR0 hY0 habs (by rw [hpβ]; ring) h2⟩

end Layer
end Ring
end EulerBlowup
