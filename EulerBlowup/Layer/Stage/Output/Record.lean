/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Layer.Recipe.Tables

public import EulerBlowup.Layer.Stage.NodeRows
import CAS.CEGA

/-!
# The stage output record and the half-wavelength shift

We define the normalised wave vector size `gammaHatR`, the half-wavelength shift `xHalfR` across the
crests, and the record `StageOutputRing` of what one ring stage delivers. The corrected layer
vorticity has total integral zero (`corrector_meanZero_N`), and Proposition 4.9 (iv') holds on the
ring: at the half-wavelength shift the swirl gradient is `Θ ξ` and the vorticity is `Ω`, up to a
small relative error (`prop49_ivprime_ring`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup

variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- The normalised wave vector size `ψ0 |ξ(T)| / N` of the layer at the landing time. -/
@[expose] def gammaHatR (p : Layer.LayerParams) (R : NodeRecipeKin κ M B) (T : ℝ) : ℝ :=
  p.psi0 * ‖R.xi p.N T‖ / p.N

/-- The half-wavelength shift `π ξ / |ξ|²` across the crests of the layer, where the wave changes
sign. -/
@[expose] def xHalfR (p : Layer.LayerParams) (R : NodeRecipeKin κ M B) (t : ℝ) : R2 :=
  (Real.pi / ‖R.xi p.N t‖ ^ 2) • R.xi p.N t

/-- The corrected layer vorticity has total integral zero at every time of the stage, past a
threshold in `N`. -/
theorem corrector_meanZero_N (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ)
        (χ₀ : R2 → ℝ), IsCorrectorBumpN g χ₀ → RecipeHyp p R K Nprev Cg →
      ∀ t ∈ Icc B.tIn B.τ, ∫ x, omegaLayerR Pr p R Nprev χ₀ t x = 0 := by
  refine ⟨0, ?_⟩
  intro p hβ _ κ B R K Nprev χ₀ hχ hH t ht
  have hχR : IsCorrectorBumpR g χ₀ := by
    refine ⟨hχ.smooth, hχ.supp.trans ?_, hχ.integral_one⟩
    intro x hx
    change x ∈ Metric.closedBall (0 : R2) g.R₀
    have h1 : dist x 0 < g.R₀ / 2 := hx
    have := g.R₀_pos
    exact Metric.mem_closedBall.mpr (by linarith)
  have hXc : Continuous (R.X t) :=
    (contDiff_of_phaseHypRing _ _ _ _ _ (hH.phase t ht).hx).continuous
  have hterm : ∀ (j l : ℕ) (q : Fin 2), Integrable (fun x ↦
      (piece Pr p R Nprev j).om.g l q t x * Real.cos (Layer.Pres2.phase R.X p.N l q t x)) := by
    intro j l q
    have hph : Continuous (fun x ↦ Real.cos (Layer.Pres2.phase R.X p.N l q t x)) := by
      unfold Layer.Pres2.phase
      exact Real.continuous_cos.comp ((continuous_const.mul hXc).add continuous_const)
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      have h0 : ∀ x, (piece Pr p R Nprev 0).om.g l q t x = 0 := fun x ↦ rfl
      simp only [h0, zero_mul]
      exact integrable_zero _ _ _
    · obtain ⟨-, ⟨hs, hc⟩, -, -⟩ := piece_smooth_ring Pr β Cg p hβ R K Nprev hH j hj t ht l q
      exact (hs.continuous.mul hph).integrable_of_hasCompactSupport hc.mul_right
  have hint : Integrable (omegaPiecesR Pr p R Nprev t) := by
    change Integrable (fun x ↦ ∑ j ∈ Finset.range p.M,
      Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t x)
    refine MeasureTheory.integrable_finsetSum _ fun j _ ↦ ?_
    unfold Layer.Pres2.realOm
    refine MeasureTheory.integrable_finsetSum _ fun l _ ↦ ?_
    exact MeasureTheory.integrable_finsetSum _ fun q _ ↦ hterm (j + 1) l q
  exact corrector_meanZero_ring g χ₀ hχR (omegaPiecesR Pr p R Nprev) t hint

/-- What one ring stage delivers: the layer solves the ring equations with its forces, the forces
are small, the swirl and vorticity have the stated `C^k` sizes, the swirl gradient, vorticity and
shear at the node and at the half-wavelength shift are the predicted ones, the velocity is small at
and near the node, the vorticity amplitude parks at `T` with `θ_park ≤ Θ ≤ 32 θ_park`, and the layer
is supported near the node with vorticity of mean zero. -/
structure StageOutputRing (Kop : (R2 → ℝ) → R2 → R2) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (B : NodeBackground g) (R : NodeRecipeKin κ M B) (Nprev : ℝ) (χ₀ : R2 → ℝ)
    (tv T : ℝ) (Csz : ℕ → ℝ)
    (Csh : ℝ) : Prop where
  /-- Background plus layer solves the ring swirl and vorticity equations with the layer forces. -/
  solves : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ halfPlaneN g (B.xc t),
    HasDerivWithinAt (fun s ↦ gamLayer Pr p R Nprev s x)
      (FlayerGam Kop Pr p R Nprev χ₀ t x
        - advect (fun y ↦ B.U t y + vLayer Kop Pr p R Nprev χ₀ t y) (gamLayer Pr p R Nprev t) x
        - advect (vLayer Kop Pr p R Nprev χ₀ t) (B.Th t) x) (Icc B.tIn B.τ) t ∧
    HasDerivWithinAt (fun s ↦ omegaLayerR Pr p R Nprev χ₀ s x)
      (FlayerOm Kop Pr p R Nprev χ₀ t x
        + (stretchFrame g B (fun y ↦ B.U t y + vLayer Kop Pr p R Nprev χ₀ t y) t x *
              (B.Om t x + omegaLayerR Pr p R Nprev χ₀ t x)
            - stretchFrame g B (B.U t) t x * B.Om t x)
        + (torqueFrame g (B.xc t) (fun y ↦ B.Th t y + gamLayer Pr p R Nprev t y) x
            - torqueFrame g (B.xc t) (B.Th t) x)
        - advect (fun y ↦ B.U t y + vLayer Kop Pr p R Nprev χ₀ t y)
          (omegaLayerR Pr p R Nprev χ₀ t) x
        - advect (vLayer Kop Pr p R Nprev χ₀ t) (B.Om t) x) (Icc B.tIn B.τ) t
  /-- The layer forces are small in the norm of the layer. -/
  force : ∀ t ∈ Icc B.tIn B.τ,
    Analysis.cnorm p.m0 (FlayerGam Kop Pr p R Nprev χ₀ t) +
        velCnormRing g (B.xc t) p.m0 (velFormRing Kop (B.xc t) (FlayerOm Kop Pr p R Nprev χ₀ t)) ≤
      ENNReal.ofReal (3 * p.N ^ (-(1 / 4 : ℝ)))
  /-- The `C^k` norms of the layer swirl. -/
  size_gam : ∀ k : ℕ, ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm k (gamLayer Pr p R Nprev t) ≤
    ENNReal.ofReal (Csz k * Real.log p.N ^ Csz k * p.thetaPark * p.N ^ (k : ℝ))
  /-- The `C^k` norms of the layer vorticity. -/
  size_om : ∀ k : ℕ, ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm k (omegaLayerR Pr p R Nprev χ₀ t) ≤
    ENNReal.ofReal (Csz k * Real.log p.N ^ Csz k * B.nu κ p.N * p.thetaPark * p.N ^ (k : ℝ))
  /-- The swirl gradient at the node is `-Θ ξ` up to a small relative error. -/
  site_grad : ∀ t ∈ Icc B.tIn B.τ,
    ‖Layer.siteGrad (gamLayer Pr p R Nprev t) +
        R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t‖ ≤
      Csh * Real.log p.N ^ Csh * p.N ^ (-(2 * p.β)) * (R.growth t * p.thetaSeed * ‖R.xi p.N t‖)
  /-- The swirl gradient at the half-wavelength shift is `+Θ ξ` up to a small relative error. -/
  site_grad_half : ∀ t ∈ Icc B.tIn B.τ,
    ‖Layer.siteGrad (fun y ↦ gamLayer Pr p R Nprev t (xHalfR p R t + y)) -
        R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t‖ ≤
      Csh * Real.log p.N ^ Csh * p.N ^ (-p.β) * (R.growth t * p.thetaSeed * ‖R.xi p.N t‖)
  /-- The vorticity at the half-wavelength shift is `Ω` up to a small error. -/
  site_vort_half : ∀ t ∈ Icc B.tIn B.τ,
    |omegaLayerR Pr p R Nprev χ₀ t (xHalfR p R t) - R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t| ≤
      Csh * Real.log p.N ^ Csh * p.N ^ (-p.β) * (B.nu κ p.N * (R.growth t * p.thetaSeed))
  /-- The vorticity gradient at the node is small. -/
  site_vort : ∀ t ∈ Icc B.tIn B.τ,
    ‖Layer.siteGrad (omegaLayerR Pr p R Nprev χ₀ t)‖ ≤
      Csh * Real.log p.N ^ Csh * sigmaNext κ Pr p R Nprev T * p.N ^ (3 * p.β / 2)
  /-- The velocity gradient at the node is minus the shear `Ω shear(ξ)` up to a small error. -/
  site_shear : ∀ t ∈ Icc B.tIn B.τ,
    ‖fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ t) 0 +
        R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t • Layer.shearCLM (R.xi p.N t)‖ ≤
      Csh * Real.log p.N ^ Csh * |R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t| *
          (p.N ^ (-1 + 2 * p.β) + p.N ^ (-(4 * p.β))) + B.sigma κ * p.N ^ (-(p.β / 2))
  /-- After the landing time the shear error at the node is of order `σ_next N ^ (-3β/2)`. -/
  resid_shear : ∀ t ∈ Icc T B.τ,
    ‖fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ t) 0 +
        R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t • Layer.shearCLM (R.xi p.N t)‖ ≤
      Csh * Real.log p.N ^ Csh * sigmaNext κ Pr p R Nprev T * p.N ^ (-(3 * p.β / 2))
  /-- The velocity at the node is small. -/
  site_vel : ∀ t ∈ Icc B.tIn B.τ,
    ‖vLayer Kop Pr p R Nprev χ₀ t 0‖ ≤ Csh * Real.log p.N ^ Csh * sigmaNext κ Pr p R Nprev T * p.N ^
        (-2 + 3 * p.β / 2)
  /-- Near the node the velocity is small. -/
  node_vel : ∀ t ∈ Icc B.tIn B.τ, ∀ δ : R2,
    ‖δ‖ ≤ p.N ^ (-2 + 9 / 4 * p.β) →
    ‖vLayer Kop Pr p R Nprev χ₀ t δ‖ ≤
      Csh * Real.log p.N ^ Csh * sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + 11 / 4 * p.β)
  /-- Near the node the velocity across the crests is smaller still. -/
  node_vel_normal : ∀ t ∈ Icc B.tIn B.τ, ∀ δ : R2,
    ‖δ‖ ≤ p.N ^ (-2 + 9 / 4 * p.β) →
    |inner ℝ ((‖R.xi p.N t‖)⁻¹ • R.xi p.N t) (vLayer Kop Pr p R Nprev χ₀ t δ)| ≤
      Csh * Real.log p.N ^ Csh * sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + p.β / 2)
  /-- Near the node the swirl gradient keeps its predicted value. -/
  node_grad : ∀ t ∈ Icc B.tIn B.τ, ∀ δ : R2,
    ‖δ‖ ≤ p.N ^ (-2 + 9 / 4 * p.β) →
    ‖Layer.siteGrad (fun y ↦ gamLayer Pr p R Nprev t (δ + y)) +
        R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t‖ ≤
      Csh * Real.log p.N ^ Csh * p.N ^ (-(2 * p.β)) * (R.growth t * p.thetaSeed * ‖R.xi p.N t‖)
  /-- Near the node, after the landing time, the shear error stays of order `σ_next N ^ (-3β/2)`. -/
  node_resid_shear : ∀ t ∈ Icc T B.τ, ∀ δ : R2,
    ‖δ‖ ≤ p.N ^ (-2 + 9 / 4 * p.β) →
    ‖fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ t) δ +
        R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t • Layer.shearCLM (R.xi p.N t)‖ ≤
      Csh * Real.log p.N ^ Csh * sigmaNext κ Pr p R Nprev T * p.N ^ (-(3 * p.β / 2))
  /-- The layer velocity is small everywhere on the half-plane `r > 0`. -/
  sup_vel : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ halfPlaneN g (B.xc t),
    ‖vLayer Kop Pr p R Nprev χ₀ t x‖ ≤ Csh * Real.log p.N ^ Csh *
      (B.nu κ p.N * (R.growth t * p.thetaSeed) +
        |R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t|) / p.N
  /-- The vorticity amplitude vanishes at the landing time `T`. -/
  parks : R.Omega p.N (ramp Pr B Nprev) p.thetaSeed T = 0
  /-- At `T` the swirl amplitude is between `θ_park` and `32 θ_park`. -/
  parked_amp : p.thetaPark ≤ R.Theta (ramp Pr B Nprev) p.thetaSeed T ∧
        R.Theta (ramp Pr B Nprev) p.thetaSeed T ≤ 32 * p.thetaPark
  /-- The layer swirl is supported in the ball of radius `γ* ℓ`. -/
  supp_gam : ∀ t ∈ Icc B.tIn B.τ,
    tsupport (gamLayer Pr p R Nprev t) ⊆ Metric.closedBall (0 : R2) (p.gammaStar * p.ell)
  /-- The layer vorticity is supported in that ball together with the support of the bump. -/
  supp_om : ∀ t ∈ Icc B.tIn B.τ,
    tsupport (omegaLayerR Pr p R Nprev χ₀ t) ⊆
      Metric.closedBall (0 : R2) (p.gammaStar * p.ell) ∪ tsupport χ₀
  /-- The layer vorticity has total integral zero. -/
  meanZero : ∀ t ∈ Icc B.tIn B.τ, ∫ x, omegaLayerR Pr p R Nprev χ₀ t x = 0

/-- At the half-wavelength shift the swirl gradient is `Θ ξ` and the vorticity is `Ω`, both up to
`N ^ (-β)` times their sizes. -/
private theorem prop49_ivprime_ring_s_asm_4_aux_final1 (g : RingGeom) (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg)
    (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        ‖Layer.siteGrad (fun y ↦ gamLayer Pr p R Nprev t (xHalfR p R t + y)) -
            R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t‖ ≤
          p.N ^ (-p.β) * (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) ∧
        |omegaLayerR Pr p R Nprev χ₀ t (xHalfR p R t) -
            R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t| ≤
          p.N ^ (-p.β) * (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨Nenv, henv⟩ := cnorm_recipe_piece_le_prev_envScale_ring g Pr β Cg hCg
  have h0 := piece_smooth_ring Pr β Cg
  obtain ⟨N2, hcorr2⟩ := corrector_small_N g Pr β Cg hCg 2
  choose C hC using henv
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  obtain ⟨Csum, hCsum0, hCj⟩ := Layer.exists_max_le_of_dite (Mβ + 1) (2 ≤ ·)
    (fun j h ↦ C 0 j zero_le_one h) (fun j h ↦ C 1 j le_rfl h)
  set Kβ : ℝ := (Mβ + 1) * ((2 : ℝ) ^ Mβ + 1) * 2 * 2 with hKβ
  have hKβ0 : 0 ≤ Kβ := by positivity
  clear_value Kβ
  have hχcpt : HasCompactSupport χ₀ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (g.R₀ / 2)) (isClosed_tsupport _)
      (hχ.supp.trans Metric.ball_subset_closedBall)
  set cχ0 : ℝ := Analysis.cn 0 χ₀
  obtain ⟨NA, hNA⟩ := Layer.polylog_absorb 15 |Cg| (1 - 2 * β) (by linarith)
  obtain ⟨NB, hNB⟩ := Layer.polylog_absorb 16 (2 * |Cg|) β hβ0
  obtain ⟨NC, hNC⟩ := Layer.polylog_absorb (2 * Kβ * Csum * (2 + 3 * (2 : ℝ) ^ Mβ)) Csum β hβ0
  obtain ⟨ND, hND⟩ := Layer.polylog_absorb 5 (3 * |Cg|) (2 * β) (by linarith)
  obtain ⟨NE, hNE⟩ := Layer.polylog_absorb (3 * Kβ * (2 : ℝ) ^ Mβ * Csum) Csum β hβ0
  refine ⟨max (max (max Nenv Nenv) (max N2 (3 * cχ0))) (max (max NA NB) (max NC (max ND NE))), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA t ht
  have hG := hH.gauge
  simp only [max_le_iff] at hpN
  obtain ⟨⟨⟨hNenv, _⟩, hN2, hNχ⟩, ⟨hNA', hNB'⟩, hNC', hND', hNE'⟩ := hpN
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hL1 : 1 ≤ Real.log p.N ^ |Cg| := Real.one_le_rpow hlog (abs_nonneg _)
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  have hwf := hH.wf
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  have hX0 : R.X t 0 = 0 := X_apply_zero R hwf t ht
  have hsm := h0 p hpβ R K Nprev hH
  have hXd : Differentiable ℝ (R.X t) := (src_rows_smooth_ring_aux_X R t).differentiable (by simp)
  have hgauge : p.gauge Cg ≤ Real.log p.N ^ |Cg| := by
    unfold Layer.LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
  have hγ1 : 1 ≤ p.gammaStar := hG.one_le_gammaStar
  have hγ : p.gammaStar ≤ Real.log p.N ^ |Cg| := hG.gammaStar.trans hgauge
  have hCX0 : 0 < K.CX := K.CX_pos
  have hCX : K.CX ≤ Real.log p.N ^ |Cg| := hG.CX.trans hgauge
  have hCR : K.CR' ≤ Real.log p.N ^ |Cg| := hG.CR'.trans hgauge
  set GT : ℝ := R.growth t * p.thetaSeed with hGT
  have hGT0 : 0 ≤ GT := mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le
  have hξhalf : 1 ≤ 2 * ‖R.xiN t‖ := by
    have h1 := (hH.stretch t ht).1
    have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
    linarith only [h2.trans h1]
  have hNabs : Real.log p.N ^ |Cg| * 15 ≤ p.N ^ (1 - 2 * p.β) := by
    have := hNA p.N hNA'; rw [← hpβ] at this; linarith only [this]
  have hN12 : 15 ≤ p.N ^ (1 - 2 * p.β) := le_trans (by linarith only [hL1]) hNabs
  have hell : p.ell = p.N ^ (-(2 * p.β)) := rfl
  have hellpos : 0 < p.ell := p.ell_pos
  set u : ℝ := K.CX * (p.gammaStar * p.ell) with hu
  have hu0 : 0 ≤ u := by positivity
  have hu16 : 16 * u ≤ p.N ^ (-p.β) := by
    have hB := hNB p.N hNB'
    rw [← hpβ] at hB
    have hL2 : Real.log p.N ^ |Cg| * Real.log p.N ^ |Cg| = Real.log p.N ^ (2 * |Cg|) := by
      rw [← Real.rpow_add (by linarith only [hlog])]; ring_nf
    have hCXγ : K.CX * p.gammaStar ≤ Real.log p.N ^ (2 * |Cg|) := by
      rw [← hL2]; exact mul_le_mul hCX hγ (by linarith only [hγ1]) (by positivity)
    have hexp : p.N ^ p.β * p.ell = p.N ^ (-p.β) := by
      rw [hell, ← Real.rpow_add hNpos]; ring_nf
    calc 16 * u = 16 * (K.CX * p.gammaStar) * p.ell := by rw [hu]; ring
      _ ≤ 16 * Real.log p.N ^ (2 * |Cg|) * p.ell := by gcongr
      _ ≤ p.N ^ p.β * p.ell := mul_le_mul_of_nonneg_right hB hellpos.le
      _ = p.N ^ (-p.β) := hexp
  have hNβ1 : p.N ^ (-p.β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith only [p.β_pos])
  have hu1 : u ≤ 1 / 16 := by linarith only [hu16, hNβ1]
  obtain ⟨hcore, hε, hdX⟩ := Layer.halfPeriod_phase (xt := xHalfR p R t) rfl hXd hX0
    (Layer.fderiv_poly_eval_zero_apply (R.Xt t)) hξhalf hNpos hγ1 (by linarith only [hNabs, hγ])
    (hH.deform t ht B.tIn htIn) hu1 (hH.phase t ht).hx.grad_dev
  set ξn : ℝ := ‖R.xiN t‖ with hξn
  have hξn0 : 0 ≤ ξn := norm_nonneg _
  have hxi : ‖R.xi p.N t‖ = p.N * ξn := by
    change ‖p.N • R.xiN t‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
  set xt : R2 := xHalfR p R t with hxt
  set ε : ℝ := p.N * R.X t xt - Real.pi with hεdef
  have hε1 : |ε| ≤ 1 / 2 := by linarith only [hε, hu1]
  clear_value GT ξn xt u ε
  have hL : (piece Pr p R Nprev 1).th.L = 1 := by rfl
  have hLom : (piece Pr p R Nprev 1).om.L = 1 := by rfl
  obtain ⟨hw0, hw1⟩ : 0 ≤ ramp Pr B Nprev t ∧ ramp Pr B Nprev t ≤ 1 :=
    Layer.ramp_mem_Icc Pr B.toBackground Nprev t
  set A : ℝ := ramp Pr B Nprev t * GT with hAdef
  have hA0 : 0 ≤ A := mul_nonneg hw0 hGT0
  have hAle : A ≤ GT := mul_le_of_le_one_left hGT0 hw1
  have hΘA : R.Theta (ramp Pr B Nprev) p.thetaSeed t = A := by
    simp only [NodeRecipeKin.Theta, hAdef, hGT]; ring
  obtain ⟨hf1, hfev⟩ := Layer.seed_eq_one_near Pr p.ell⁻¹ (R.Phi B.tIn t) xt hcore
  have hphase : Layer.Pres2.phase R.X p.N 1 0 t xt = ε + Real.pi := by
    simp [Layer.Pres2.phase, Analysis.slotPhase, hεdef]
  have hf : Differentiable ℝ Pr.f := Pr.hf.smooth.smooth.differentiable (by simp)
  have hlin : Differentiable ℝ (fun y : R2 ↦ p.ell⁻¹ • R.backLabel t B.tIn y) := fun y ↦
    ((R.Phi B.tIn t).hasFDerivAt.const_smul p.ell⁻¹).differentiableAt
  obtain ⟨hmain_d, hpd_main⟩ := Layer.realTh_single_mode_pd hXd hL
    (funext fun y ↦ (base_ring_auxCoef Pr p R Nprev t y).1)
    (fun l q h ↦ funext fun y ↦ ((base_ring_auxCoef Pr p R Nprev t y).2.2 l q h).1)
    ((((hf.comp hlin).const_mul p.thetaSeed).mul_const (R.growth t)).const_mul
      (ramp Pr B Nprev t)).neg
    (hfev.mono fun y hy ↦ by
      change -(ramp Pr B Nprev t *
          (p.thetaSeed * Pr.f (p.ell⁻¹ • R.Phi B.tIn t y) * R.growth t)) = -A
      rw [hy, hAdef, hGT]; ring) hphase
  have hM1 : 1 ≤ p.M := by rw [hM, hMβ]; exact Nat.one_le_ceil_iff.2 (by positivity)
  have hN2β : 0 ≤ p.N ^ (-(2 * p.β)) := Real.rpow_nonneg hNpos.le _
  have hes : ∀ j, envScale p R (j + 2 - 1) t * p.N ^ (-(2 * p.β)) ≤ GT * p.N ^ (-(2 * p.β)) :=
    fun j ↦ by
    refine mul_le_mul_of_nonneg_right ?_ hN2β
    unfold envScale; rw [← hGT]
    refine mul_le_of_le_one_right hGT0 (Real.rpow_le_one_of_one_le_of_nonpos hN1 ?_)
    rw [show j + 2 - 1 = j + 1 by omega]
    have : (0 : ℝ) ≤ (((j + 1 : ℕ) : ℝ) - 1) := by
      push_cast; linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    nlinarith only [this, p.β_pos]
  have hes0 : ∀ j, 0 ≤ envScale p R (j + 2 - 1) t * p.N ^ (-(2 * p.β)) := fun j ↦ by
    unfold envScale; rw [← hGT]; exact mul_nonneg
        (mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)) hN2β
  set Tb : ℝ := Csum * Real.log p.N ^ Csum * (GT * p.N ^ (-(2 * p.β))) *
    (p.N ^ (2 * p.β) + p.N * 2 ^ Mβ * (3 * ξn)) with hTb
  have hTb0 : 0 ≤ Tb := by positivity
  obtain ⟨hdS, hSbound⟩ := Layer.realTh_sum_pd_le R.X p.N t (fun j ↦ piece Pr p R Nprev (j + 2))
    (n := p.M - 1) (m := Mβ) (k := Mβ + 1) xt hTb0 (by omega)
    (fun j hj ↦ (piece_bands_ring Pr p R Nprev (j + 2) (by omega)).1.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (fun j hj l q hl i ↦ by
      have hpos2 : 2 ≤ j + 2 := by omega
      have hjM : j + 2 ≤ p.M + 1 := by omega
      obtain ⟨⟨hgs, hgc⟩, -, -, -⟩ := hsm (j + 2) (by omega) t ht l q
      obtain ⟨hC0le, hC1le⟩ := hCj (j + 2) hpos2 (Finset.mem_range.2 (by omega))
      have hE0 := (hC 0 (j + 2) zero_le_one hpos2 p hpβ hNenv R K Nprev hH hA hjM t ht l q).1
      have hE1 := (hC 1 (j + 2) le_rfl hpos2 p hpβ hNenv R K Nprev hH hA hjM t ht l q).1
      have hlam0 : Layer.lamPow p 0 = 1 := by unfold Layer.lamPow; simp
      have hlam1 : Layer.lamPow p 1 = p.N ^ (2 * p.β) := by unfold Layer.lamPow; simp
      rw [show ∀ c : ℝ, c * Real.log p.N ^ c * envScale p R (j + 2 - 1) t * Layer.lamPow p 0 *
          p.N ^ (-(2 * p.β)) =
        c * Real.log p.N ^ c * (envScale p R (j + 2 - 1) t * p.N ^ (-(2 * p.β))) * Layer.lamPow p 0
        from fun c ↦ by ring] at hE0
      rw [show ∀ c : ℝ, c * Real.log p.N ^ c * envScale p R (j + 2 - 1) t * Layer.lamPow p 1 *
          p.N ^ (-(2 * p.β)) =
        c * Real.log p.N ^ c * (envScale p R (j + 2 - 1) t * p.N ^ (-(2 * p.β))) * Layer.lamPow p 1
        from fun c ↦ by ring] at hE1
      have hb0 := Layer.cn_le_max_of_cnorm_le hE0
      have hb1 := Layer.cn_le_max_of_cnorm_le hE1
      have hCL : ∀ {c : ℝ}, max c 0 ≤ Csum →
          max c 0 * Real.log p.N ^ Csum * (envScale p R (j + 2 - 1) t * p.N ^ (-(2 * p.β))) ≤
            Csum * Real.log p.N ^ Csum * (GT * p.N ^ (-(2 * p.β))) := fun hc ↦
        mul_le_mul_of_nonneg_left (hes j)
          (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hlog0 _)) |>.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hlog0 _))
            (mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)))
      refine Layer.mode_sin_pd_le R.X q hXd hgs hgc hNpos.le ?_ ?_ (hdX i).2 (by exact_mod_cast hl)
      · refine hb0.trans ((Layer.max_mul_rpow_mul_mul_le hC0le hlog (hes0 j)
          (by rw [hlam0]; exact zero_le_one)).trans ?_)
        rw [hlam0, mul_one]; exact hCL hC0le
      · refine hb1.trans ((Layer.max_mul_rpow_mul_mul_le hC1le hlog (hes0 j)
          (by rw [hlam1]; exact Real.rpow_nonneg hNpos.le _)).trans ?_)
        rw [hlam1]
        exact mul_le_mul_of_nonneg_right (hCL hC1le) (Real.rpow_nonneg hNpos.le _))
  have hlayer : gamLayer Pr p R Nprev t = fun y ↦
      Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev 1) t y +
      ∑ j ∈ Finset.range (p.M - 1),
        Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 2)) t y := by
    funext y
    unfold gamLayer gamUpTo
    have hrange : Finset.range p.M = Finset.range (p.M - 1 + 1) := by rw [Nat.sub_add_cancel hM1]
    rw [hrange, Finset.sum_range_succ']
    simp only [add_assoc, Nat.reduceAdd, zero_add]
    ring
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  have hNβ0 : 0 ≤ p.N ^ (-p.β) := Real.rpow_nonneg hNpos.le _
  constructor
  · rw [hΘA, hxi, hξn]
    refine Layer.siteGrad_half_sub_le hlayer (hmain_d xt) (hdS xt) hpd_main
        (fun i ↦ (hdX i).1) hA0 hAle hNpos
      (by rwa [hξn] at hξhalf) hε hε1 hu16 (hSbound.trans ?_)
    have hone : (1 : ℝ) ≤ 2 * ξn * p.N ^ (1 - 2 * p.β) := by
      nlinarith only [hξhalf, hN12, hξn0, hξn]
    have hCabs := hNC p.N hNC'
    rw [← hpβ] at hCabs
    rw [← hξn, show ((Mβ + 1 : ℕ) : ℝ) * ((2 ^ Mβ + 1) * 2 * 2 * Tb) =
        Kβ * Tb by rw [hKβ]; push_cast; ring]
    exact Layer.halfPeriod_tail_absorb hNpos hKβ0 (by positivity) hGT0 hξn0 hone hCabs
  · have hseed0 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    set gω : R2 → ℝ := fun y ↦ -(ramp Pr B Nprev t *
      (B.nu κ p.N * 1 * (p.thetaSeed *
        Pr.f (p.ell⁻¹ • R.backLabel t B.tIn y) * R.whatD t))) with hgωdef
    have hgω10 : (piece Pr p R Nprev 1).om.g 1 0 t = gω :=
      funext fun y ↦ (base_ring_auxCoef Pr p R Nprev t y).2.1
    have hrealOm := Layer.realOm_single_mode (X := R.X) (N := p.N) hLom hgω10
      (fun l q h ↦ funext fun y ↦ ((base_ring_auxCoef Pr p R Nprev t y).2.2 l q h).2) xt
    have hgωxt : gω xt = -(ramp Pr B Nprev t * (B.nu κ p.N * (p.thetaSeed * R.whatD t))) := by
      change -(ramp Pr B Nprev t * (B.nu κ p.N * 1 *
        (p.thetaSeed * Pr.f (p.ell⁻¹ • R.Phi B.tIn t xt) * R.whatD t))) = _
      rw [hf1]; ring
    clear_value gω
    have hmainω : |Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev 1) t xt -
        R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t|
        ≤ p.N ^ (-p.β) * (B.nu κ p.N * GT) / 3 := by
      have hD := hND p.N hND'
      rw [← hpβ] at hD
      have hL3 : Real.log p.N ^ |Cg| * (Real.log p.N ^ |Cg| * Real.log p.N ^ |Cg|) =
          Real.log p.N ^ (3 * |Cg|) := by
        rw [← Real.rpow_add (by linarith only [hlog]),
            ← Real.rpow_add (by linarith only [hlog])]; ring_nf
      have hell1 : p.N ^ (2 * p.β) * p.ell = 1 := by
        rw [hell, ← Real.rpow_add hNpos]; ring_nf; simp
      have h5u : 5 * (K.CR' * u) ≤ 1 := by
        have hstep : K.CR' * u ≤ Real.log p.N ^ (3 * |Cg|) * p.ell := by
          rw [hu, ← hL3]
          have :=
            mul_le_mul hCR (mul_le_mul hCX hγ (by linarith only [hγ1]) (Real.rpow_nonneg hlog0 _))
            (mul_nonneg hCX0.le (by linarith only [hγ1])) (Real.rpow_nonneg hlog0 _)
          calc K.CR' * (K.CX * (p.gammaStar * p.ell)) =
                K.CR' * (K.CX * p.gammaStar) * p.ell := by ring
            _ ≤ Real.log p.N ^ |Cg| * (Real.log p.N ^ |Cg| * Real.log p.N ^ |Cg|) * p.ell :=
                mul_le_mul_of_nonneg_right this hellpos.le
        calc 5 * (K.CR' * u) ≤ 5 * (Real.log p.N ^ (3 * |Cg|) * p.ell) := by linarith only [hstep]
          _ = (5 * Real.log p.N ^ (3 * |Cg|)) * p.ell := by ring
          _ ≤ p.N ^ (2 * p.β) * p.ell := mul_le_mul_of_nonneg_right hD hellpos.le
          _ = 1 := hell1
      rw [hrealOm, hgωxt, hphase, hGT]
      exact Layer.abs_mainOmega_half_sub_le hnu hw0 hw1 hseed0 (hA t ht).1
        (hH.abs_whatD_le t ht) hε hu16 h5u
    set Tω : ℝ := B.nu κ p.N * 2 ^ Mβ *
        (Csum * Real.log p.N ^ Csum * (GT * p.N ^ (-(2 * p.β)))) with hTω
    have hTω0 : 0 ≤ Tω := by positivity
    have hcorrω : |∑ j ∈ Finset.range (p.M - 1),
        Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 2)) t xt|
        ≤ p.N ^ (-p.β) * (B.nu κ p.N * GT) / 3 := by
      refine (Layer.abs_realOm_sum_le R.X p.N t (fun j ↦ piece Pr p R Nprev (j + 2)) (m := Mβ)
          (k := Mβ + 1) xt
        hTω0 (by omega) (fun j hj ↦ (piece_bands_ring Pr p R Nprev (j + 2) (by omega)).2.1.trans
          (Nat.pow_le_pow_right (by norm_num) (by omega))) (fun j hj l q hl ↦ ?_)).trans ?_
      · have hpos2 : 2 ≤ j + 2 := by omega
        have hjM : j + 2 ≤ p.M + 1 := by omega
        obtain ⟨-, ⟨hgs, hgc⟩, -, -⟩ := hsm (j + 2) (by omega) t ht l q
        have hk0 : ContDiff ℝ 0 ((piece Pr p R Nprev (j + 2)).om.g l q t) := hgs.of_le (by simp)
        refine (Analysis.abs_iterPartial_le_cn
            (Analysis.cnorm_lt_top hk0 hgc).ne [] (by simp) xt).trans ?_
        obtain ⟨hC0le, -⟩ := hCj (j + 2) hpos2 (Finset.mem_range.2 (by omega))
        have hE0 := (hC 0 (j + 2) zero_le_one hpos2 p hpβ hNenv R K Nprev hH hA hjM t ht l q).2
        have hlam0 : Layer.lamPow p 0 = 1 := by unfold Layer.lamPow; simp
        have hrw : B.nu κ p.N * l *
            (C 0 (j + 2) zero_le_one hpos2 * Real.log p.N ^ C 0 (j + 2) zero_le_one hpos2 *
              envScale p R (j + 2 - 1) t * Layer.lamPow p 0 * p.N ^ (-(2 * p.β)))
            = C 0 (j + 2) zero_le_one hpos2 * Real.log p.N ^ C 0 (j + 2) zero_le_one hpos2 *
              (B.nu κ p.N * l * (envScale p R (j + 2 - 1) t * p.N ^ (-(2 * p.β)))) * 1 := by cas
        rw [hrw] at hE0
        have hQ0 : 0 ≤ B.nu κ p.N * l * (envScale p R (j + 2 - 1) t * p.N ^ (-(2 * p.β))) :=
          mul_nonneg (mul_nonneg hnu (Nat.cast_nonneg _)) (hes0 j)
        refine (Layer.cn_le_max_of_cnorm_le hE0).trans
          ((Layer.max_mul_rpow_mul_mul_le hC0le hlog hQ0 zero_le_one).trans ?_)
        rw [mul_one, hTω]
        have hl' : (l : ℝ) ≤ 2 ^ Mβ := by exact_mod_cast hl
        have hQle : B.nu κ p.N * l * (envScale p R (j + 2 - 1) t * p.N ^ (-(2 * p.β))) ≤
            B.nu κ p.N * 2 ^ Mβ * (GT * p.N ^ (-(2 * p.β))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl' hnu) (hes j) (hes0 j)
            (mul_nonneg hnu (by positivity))
        calc max (C 0 (j + 2) zero_le_one hpos2) 0 * Real.log p.N ^ Csum *
              (B.nu κ p.N * l * (envScale p R (j + 2 - 1) t * p.N ^ (-(2 * p.β))))
            ≤ Csum * Real.log p.N ^ Csum * (B.nu κ p.N * 2 ^ Mβ * (GT * p.N ^ (-(2 * p.β)))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hC0le (Real.rpow_nonneg hlog0 _)) hQle hQ0
                (mul_nonneg hCsum0 (Real.rpow_nonneg hlog0 _))
          _ = B.nu κ p.N * 2 ^ Mβ *
              (Csum * Real.log p.N ^ Csum * (GT * p.N ^ (-(2 * p.β)))) := by ring
      · have hEabs := hNE p.N hNE'
        rw [← hpβ] at hEabs
        have hexp2 : p.N ^ p.β * p.N ^ (-(2 * p.β)) = p.N ^ (-p.β) := by
          rw [← Real.rpow_add hNpos]; ring_nf
        calc ((Mβ + 1 : ℕ) : ℝ) * (((2 : ℝ) ^ Mβ + 1) * 2 * Tω)
            = (3 * Kβ * 2 ^ Mβ * Csum * Real.log p.N ^ Csum) *
              (B.nu κ p.N * GT * p.N ^ (-(2 * p.β))) / 6 := by
              rw [hTω, hKβ]; push_cast; ring
          _ ≤ p.N ^ p.β * (B.nu κ p.N * GT * p.N ^ (-(2 * p.β))) / 6 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hEabs
                (mul_nonneg (mul_nonneg hnu hGT0) (Real.rpow_nonneg hNpos.le _))) (by norm_num)
          _ = p.N ^ (-p.β) * (B.nu κ p.N * GT) / 6 := by
            linear_combination (B.nu κ p.N * GT / 6) * hexp2
          _ ≤ p.N ^ (-p.β) * (B.nu κ p.N * GT) / 3 :=
              div_le_div_of_nonneg_left (mul_nonneg hNβ0 (mul_nonneg hnu hGT0))
                (by norm_num) (by norm_num)
    have hcorrχ : |corrCoeffN Pr p R Nprev t * χ₀ xt| ≤ p.N ^ (-p.β) * (B.nu κ p.N * GT) / 3 :=
      Layer.abs_mul_bump_le hχ.smooth hχcpt xt hN1 (by linarith only [p.β_le]) hnu hGT0 hNχ
        (by rw [hGT]; exact (hcorr2 p hpβ hN2 R K Nprev hH hA t ht).1)
    have hωlayer : omegaPiecesR Pr p R Nprev t xt =
        Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev 1) t xt +
        ∑ j ∈ Finset.range (p.M - 1),
          Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 2)) t xt := by
      unfold omegaPiecesR omUpTo
      have hrange : Finset.range p.M = Finset.range (p.M - 1 + 1) := by rw [Nat.sub_add_cancel hM1]
      rw [hrange, Finset.sum_range_succ']
      simp only [add_assoc, Nat.reduceAdd, zero_add]
      ring
    have hsplitω : omegaLayerR Pr p R Nprev χ₀ t xt - R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t
        = (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev 1) t xt -
          R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t)
          + ∑ j ∈ Finset.range (p.M - 1),
            Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 2)) t xt
          + corrCoeffN Pr p R Nprev t * χ₀ xt := by
      unfold omegaLayerR omegaCorrected corrCoeffN; rw [hωlayer]; ring
    rw [hsplitω]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hmainω hcorrω))
      hcorrχ).trans (le_of_eq (by ring)))

/-- Proposition 4.9 (iv') on the ring: at the half-wavelength shift the swirl gradient is `Θ ξ` and
the vorticity is `Ω`, up to `C (log N) ^ C N ^ (-β)` times their sizes. -/
theorem prop49_ivprime_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        ‖Layer.siteGrad (fun y ↦ gamLayer Pr p R Nprev t (xHalfR p R t + y)) -
            R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t‖ ≤
          C * Real.log p.N ^ C * p.N ^ (-p.β) * (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) ∧
        |omegaLayerR Pr p R Nprev χ₀ t (xHalfR p R t) -
            R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t| ≤
          C * Real.log p.N ^ C * p.N ^ (-p.β) * (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  obtain ⟨Nthr, h⟩ := prop49_ivprime_ring_s_asm_4_aux_final1 g Pr β Cg hCg χ₀ hχ
  refine ⟨Nthr, 1, fun p hpβ hpN κ B R K Nprev hH hA t ht ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h p hpβ hpN R K Nprev hH hA t ht
  have hlog : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
  have hNpos : 0 < p.N := p.N_pos
  have hGT0 : 0 ≤ R.growth t * p.thetaSeed :=
    mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le
  have hnu : 0 ≤ B.nu κ p.N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hk : p.N ^ (-p.β) ≤ 1 * Real.log p.N ^ (1 : ℝ) * p.N ^ (-p.β) := by
    rw [one_mul, Real.rpow_one]; exact le_mul_of_one_le_left (Real.rpow_nonneg hNpos.le _) hlog
  constructor
  · exact h1.trans (mul_le_mul_of_nonneg_right hk (by positivity))
  · exact h2.trans (mul_le_mul_of_nonneg_right hk (by positivity))

end EulerBlowup.Ring.Layer
