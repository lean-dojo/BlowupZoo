/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.CurlInversion.Basic
import BoussinesqBlowup.Layer.Stage.StageProposition
import EulerBlowup.Layer.Recipe.NodeColumnG4.BeyondFrozen
import EulerBlowup.Layer.Stage.LayerForce
import EulerBlowup.Layer.Stage.NodeLip

public import EulerBlowup.Layer.Stage.Output.Record

/-!
# Proposition 4.9 for the ring

Proposition 4.9 for the ring (`exists_stageOutputRing`): the node census (`layer_node_census`), the
shear and sup velocity clauses of (iv) (`prop49_iv_shear_ring`, `prop49_iv_supvel_ring`), the
parked amplitudes (`prop49_iv_A_ring`) and the support of the layer
(`tsupport_layer_subset_ring`). The record `StageOutputRing`, the mean zero corrector and clause
(iv') are in `EulerBlowup.Layer.Stage.Output.Record`.

## The step: one stage of the ring tower

The third step builds one layer of the ring tower over a given background, proves what one ring
stage delivers, and bounds the time derivatives of the layer and its force.

### Main definitions of the step

* `EulerBlowup.Ring.Layer.StageOutputRing`: what one ring stage delivers. The layer solves the ring
  equations with its forces and the forces are small; the swirl and the vorticity have the stated
  `C^k` sizes; the node readouts and the shear are the predicted ones; the velocity is small near
  the node; the amplitude parks with `θ_park ≤ Θ ≤ 32 θ_park`; and the layer is supported near the
  node, with vorticity of mean zero.

### Main results of the step

* `EulerBlowup.Ring.Layer.exists_stageOutputRing`: past a threshold in `N`, a recipe with its
  hypotheses and a landing time after the ramp delivers `StageOutputRing`.
* `EulerBlowup.Ring.Layer.layer_causal_congr`: backgrounds and recipes that agree up to a time `t'`
  give layer fields and forces that agree at `t'`.
* `EulerBlowup.Ring.Layer.time_rates_force_good_ring` and
  `EulerBlowup.Ring.Layer.time_rates_force_ring`: above a threshold, the `j'`-th time derivative of
  the good force of a piece has swirl `C^(m₀ - j')` norm plus velocity norm of its vorticity part at
  most `L ^ j' N ^ (-1/4)`, and that of the whole layer force at most
  `L ^ (j' + 1) (M + 2) N ^ (-1/4)`.
* `EulerBlowup.Ring.Layer.phaseHyp_nonlin_of_polyJet`: a polynomial whose coefficients of degree at
  least 1 are bounded by `A` differs from its first-order Taylor polynomial on the ball of radius
  `2 ℓ'` by at most an explicit constant times `A ℓ' ^ max (2 - j) 0` in `C^j`.

### How the step works

A ring layer is the planar layer of `BoussinesqBlowup` written in the meridional coordinates around
its node. Its amplitude follows the law `Θ' = σ a ŵ`, `ŵ' = σ b Θ + μ ŵ`, which
`EulerBlowup.Layer.Amplitude` conjugates to the planar law; its phase (`EulerBlowup.Layer.Phase`),
its recipe (`EulerBlowup/Layer/Recipe/`) and its node jets (`EulerBlowup.Layer.NodeJets`) are read
against the ring background. `EulerBlowup.Layer.Iteration` and `EulerBlowup.Layer.IterationLemma`
solve the layer equations by a Duhamel iteration, and `EulerBlowup.Layer.ForceRecovery` shows that
the vorticity residual has vanishing moment, so that it is the curl of a small force.
`EulerBlowup/Layer/Stage/` assembles the stage output, with the forces bounded in
`EulerBlowup/Layer/Force/` and the velocity in `EulerBlowup/Layer/Velocity/`.

`EulerBlowup/Layer/TimeRates/` and `EulerBlowup.Layer.TimeRatesNodes` differentiate the layer, its
velocity and its force in time along the time data of the background, on co-moving balls and node
columns.

### Earlier and later steps

Layer takes the ring geometry from `EulerBlowup/Geometry/`, the time rows of the steering flow from
`EulerBlowup/Steering/`, and the planar layer of `BoussinesqBlowup`. `EulerBlowup/TowerData/` stores
the layers; `EulerBlowup/Evolution/` evolves them with their amplitude law, iteration, phase,
recipes and force regularity; `EulerBlowup/StageStep/` and `EulerBlowup/Tower/` use the polynomial
jets and the time rates; and `EulerBlowup/SolutionConstruction/` uses the time rates on co-moving
balls and node columns and the shear decomposition.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup PDE
variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- Proposition 4.9 (iv), the shear: the velocity gradient at the node is `-Ω shear(ξ)` up to
`C (log N) ^ C |Ω| (N ^ (-1 + 2β) + N ^ (-4β)) + σ N ^ (-β/2)`. -/
private theorem prop49_iv_shear_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        ‖fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ t) 0 +
            R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t • Layer.shearCLM (R.xi p.N t)‖ ≤
          C * Real.log p.N ^ C * |R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t| *
              (p.N ^ (-1 + 2 * p.β) + p.N ^ (-(4 * p.β))) + B.sigma κ * p.N ^ (-(p.β / 2)) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, 0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, _⟩ := hβ
  obtain ⟨N0, Ca, ea, hCa0, hcore⟩ := ivsh_s_lit3_5_aux_core g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨NA, hNA⟩ := Layer.polylog_absorb (128 * Ca * 2 ^ ea) (Ca + ea * |Cg|)
      (β / 2) (by linarith)
  refine ⟨max N0 NA, 0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA t ht
  have hN0 : N0 ≤ p.N := (le_max_left _ _).trans hpN
  have hNA' : NA ≤ p.N := (le_max_right _ _).trans hpN
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hph := hH.phase t ht
  have hgauge : p.gauge Cg ≤ Real.log p.N ^ |Cg| := by
    unfold Layer.LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
  have hγ1 : 1 ≤ p.gammaStar := hph.one_le_γ
  have hγ : p.gammaStar ≤ Real.log p.N ^ |Cg| := hG.gammaStar.trans hgauge
  have hCX0 : 0 < K.CX := hph.CX_pos
  have hCX : K.CX ≤ Real.log p.N ^ |Cg| := hG.CX.trans hgauge
  have hPC : p.gammaStar + K.CX ≤ 2 * Real.log p.N ^ |Cg| := by linarith only [hγ, hCX]
  have hPC0 : 0 ≤ p.gammaStar + K.CX := by linarith only [hγ1, hCX0]
  set GT : ℝ := R.growth t * p.thetaSeed with hGT
  have hGT0 : 0 ≤ GT := mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le
  have hGTle : GT ≤ 64 * p.N ^ (-1 + p.β) := by
    have h2 : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by
      have h := (hA t ht).2
      have h0 : (0 : ℝ) < p.thetaPark := p.thetaPark_pos
      linarith
    rw [hGT]; exact h2
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  obtain ⟨hk0, -, -⟩ := hG.kappa
  obtain ⟨hA1, -⟩ := hG.Aflat
  have hs0σ : Real.sqrt (κ / B.Aflat) ≤ B.sigma κ := by
    unfold Layer.Background.sigma
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ (by linarith only [hA1])]
    have h11 : (1 : ℝ) ≤ B.Aflat * B.Aflat := one_le_mul_of_one_le_of_one_le hA1 hA1
    calc κ = κ * 1 := by ring
      _ ≤ κ * (B.Aflat * B.Aflat) := mul_le_mul_of_nonneg_left h11 hk0.le
      _ = κ * B.Aflat * B.Aflat := by ring
  have hνGT : B.nu κ p.N * GT ≤ 64 * B.sigma κ * p.N ^ p.β := by
    have h1 : B.nu κ p.N * GT ≤ p.N * Real.sqrt (κ / B.Aflat) * (64 * p.N ^ (-1 + p.β)) :=
      mul_le_mul_of_nonneg_left hGTle hnu
    have h2 : p.N * p.N ^ (-1 + p.β) = p.N ^ p.β := by
      conv_lhs => rw [show p.N * p.N ^ (-1 + p.β) =
          p.N ^ (1 : ℝ) * p.N ^ (-1 + p.β) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hNpos]; ring_nf
    calc B.nu κ p.N * GT ≤ p.N * Real.sqrt (κ / B.Aflat) * (64 * p.N ^ (-1 + p.β)) := h1
      _ = 64 * Real.sqrt (κ / B.Aflat) * (p.N * p.N ^ (-1 + p.β)) := by ring
      _ ≤ 64 * B.sigma κ * (p.N * p.N ^ (-1 + p.β)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hs0σ])
            (by rw [h2]; exact Real.rpow_nonneg hNpos.le _)
      _ = 64 * B.sigma κ * p.N ^ p.β := by rw [h2]
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hc := hcore p hpβ hN0 R K Nprev hH hA t ht
  rw [← hGT] at hc
  refine hc.trans ?_
  have hzero : (0 : ℝ) * Real.log p.N ^ (0 : ℝ) * |R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t| *
      (p.N ^ (-1 + 2 * p.β) + p.N ^ (-(4 * p.β))) = 0 := by ring
  rw [hzero, zero_add]
  have hPCpow : (p.gammaStar + K.CX) ^ ea ≤ 2 ^ ea * Real.log p.N ^ ((ea : ℝ) * |Cg|) := by
    calc (p.gammaStar + K.CX) ^ ea ≤ (2 * Real.log p.N ^ |Cg|) ^ ea := pow_le_pow_left₀ hPC0 hPC ea
      _ = 2 ^ ea * Real.log p.N ^ ((ea : ℝ) * |Cg|) := by
        rw [mul_pow, Layer.rpow_pow_eq_rpow_nat_mul hlog]
  have habs : 128 * Ca * 2 ^ ea * Real.log p.N ^ (Ca + ea * |Cg|) ≤ p.N ^ (p.β / 2) := by cas
  have hlgsplit : Real.log p.N ^ (Ca + ea * |Cg|) =
      Real.log p.N ^ Ca * Real.log p.N ^ ((ea : ℝ) * |Cg|) := by
    cas
  have hlgCa0 : 0 ≤ Real.log p.N ^ Ca := Real.rpow_nonneg hlog0 _
  have hX0 : 0 ≤ B.nu κ p.N * GT := mul_nonneg hnu hGT0
  have hN2 : 0 ≤ p.N ^ (-(2 * p.β)) := Real.rpow_nonneg hNpos.le _
  have hNb : p.N ^ p.β * p.N ^ (-(2 * p.β)) = p.N ^ (-p.β) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  have hNh : p.N ^ (p.β / 2) * p.N ^ (-p.β) = p.N ^ (-(p.β / 2)) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  have hNm : 0 ≤ p.N ^ (-p.β) := Real.rpow_nonneg hNpos.le _
  have h1 : Ca * (p.gammaStar + K.CX) ^ ea * Real.log p.N ^ Ca * (B.nu κ p.N * GT) *
      p.N ^ (-(2 * p.β)) ≤
      Ca * (2 ^ ea * Real.log p.N ^ ((ea : ℝ) * |Cg|)) * Real.log p.N ^ Ca *
        (64 * B.sigma κ * p.N ^ p.β) * p.N ^ (-(2 * p.β)) := by
    have a := mul_le_mul hPCpow hνGT hX0 (by positivity)
    have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a hN2) (mul_nonneg hCa0 hlgCa0)
    calc Ca * (p.gammaStar + K.CX) ^ ea * Real.log p.N ^ Ca * (B.nu κ p.N * GT) * p.N ^ (-(2 * p.β))
        = Ca * Real.log p.N ^ Ca *
          ((p.gammaStar + K.CX) ^ ea * (B.nu κ p.N * GT) * p.N ^ (-(2 * p.β))) := by ring
      _ ≤ Ca * Real.log p.N ^ Ca *
          (2 ^ ea * Real.log p.N ^ ((ea : ℝ) * |Cg|) *
            (64 * B.sigma κ * p.N ^ p.β) * p.N ^ (-(2 * p.β))) := b
      _ = _ := by ring
  refine h1.trans ?_
  have h2 : Ca * (2 ^ ea * Real.log p.N ^ ((ea : ℝ) * |Cg|)) * Real.log p.N ^ Ca *
      (64 * B.sigma κ * p.N ^ p.β) * p.N ^ (-(2 * p.β))
      = (128 * Ca * 2 ^ ea * Real.log p.N ^ (Ca + ea * |Cg|)) / 2 * (B.sigma κ * p.N ^ (-p.β)) := by
    rw [hlgsplit, ← hNb]; ring
  rw [h2]
  have h3 : (128 * Ca * 2 ^ ea * Real.log p.N ^ (Ca + ea * |Cg|)) / 2 * (B.sigma κ * p.N ^ (-p.β)) ≤
      p.N ^ (p.β / 2) / 2 * (B.sigma κ * p.N ^ (-p.β)) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right habs (by norm_num)) (mul_nonneg hσ0 hNm)
  refine h3.trans ?_
  have hσh : 0 ≤ B.sigma κ * p.N ^ (-(p.β / 2)) := mul_nonneg hσ0 (Real.rpow_nonneg hNpos.le _)
  calc p.N ^ (p.β / 2) / 2 * (B.sigma κ * p.N ^ (-p.β)) =
        B.sigma κ * (p.N ^ (p.β / 2) * p.N ^ (-p.β)) / 2 := by ring
    _ = B.sigma κ * p.N ^ (-(p.β / 2)) / 2 := by rw [hNh]
    _ ≤ B.sigma κ * p.N ^ (-(p.β / 2)) := by linarith only [hσh]

/-- `ν growth θ_seed N ^ (-2) ≤ 96 σ_next N ^ (-2 + β/2)` once the ramp is on. -/
private theorem layer_node_census_s_cyl_3_aux_sigma_tail2 {g : RingGeom} (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg T : ℝ)
    (hH : RecipeHyp p R K Nprev Cg) (hA : AmpBound p R) (hΛ : ReadsOffLambdaR p R T)
    (hT1 : B.tIn + Nprev⁻¹ ≤ T) (hT2 : T ≤ B.τ) :
    ∀ t ∈ Icc B.tIn B.τ,
      B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-2 : ℝ) ≤
        96 * sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + p.β / 2) := by
  intro t ht
  have hN0 : 0 < p.N := p.N_pos
  have e1 : p.N ^ (-2 : ℝ) = p.N ^ (-2 + p.β) * p.N ^ (-p.β) := by cas
  have e2 : p.N ^ (-2 + p.β / 2) = p.N ^ (-2 + 3 * p.β / 2) * p.N ^ (-p.β) := by
    rw [← Real.rpow_add hN0]; congr 1; ring
  calc B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-2 : ℝ)
      = (B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-2 + p.β)) * p.N ^ (-p.β) := by
        rw [e1]; ring
    _ ≤ (96 * sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + 3 * p.β / 2)) * p.N ^ (-p.β) :=
        mul_le_mul_of_nonneg_right
          (nu_growth_le_sigmaNext Pr p R K Nprev Cg T hH hA hΛ hT1 hT2 t ht)
          (Real.rpow_nonneg hN0.le _)
    _ = 96 * sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + p.β / 2) := by rw [e2]; ring

/-- Node census clause (ii): near the node the component of the layer velocity across the crests is
at most `C (log N) ^ C σ_next N ^ (-2 + β/2)`. -/
private theorem layer_node_census_s_cyl_3_xL5_clause_ii (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : IsCorrectorBumpN g χ₀) (Crad ar : ℝ)
    (har1 : ar + 1 + 2 * β ≤ 0) (har2 : 2 * ar + 3 ≤ 0)
    (hnormal : ∀ (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
      ∀ (xc : R2), g.NodeOK xc →
      ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing g X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (f : R2 → ℝ) (G0 lam : ℝ),
        EnvHypRing g f ℓ' G0 lam (N * l) imax →
        ∀ (K : ℕ), 2 * K + 2 ≤ imax → ∀ (ϑ : ℝ),
          |inner ℝ (Layer.gradV X 0) (KN Kop xc (Layer.packet N l X ϑ f) 0)| ≤
            ‖Layer.gradV X 0‖ * (C * (γ + CX) ^ e' *
              ((‖fderiv ℝ f 0‖ + |f 0| * (hessSize X + g.r₀⁻¹ + 1)) / (N * l) ^ 2 +
                G0 * (lam / (N * l)) * ((lam + hessSize X + g.r₀⁻¹) / (N * l) ^ 2) +
                G0 * ((2 * N * l) * (lam / (N * l)) ^ (K + 1))))) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const)
              (Nprev tv T δ : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → HabSelDip R tv T δ → ReadsOffLambdaR p R T →
      B.tIn + Nprev⁻¹ ≤ T → T ≤ B.τ →
      ∀ t ∈ Icc B.tIn B.τ, ∀ d : R2, ‖d‖ ≤ Real.log p.N ^ Crad * p.N ^ ar →
        |inner ℝ ((‖R.xi p.N t‖)⁻¹ • R.xi p.N t) (vLayer Kop Pr p R Nprev χ₀ t d)| ≤
          C * Real.log p.N ^ C * sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + p.β / 2) := by
  obtain ⟨Nthr, C, hC0, h⟩ :=
    nvl_s_lit3_5_aux_normalX g Kop hK Pr β Cg hCg χ₀ hχ Crad ar har1 har2 hnormal
  refine ⟨Nthr, 96 * C, ?_⟩
  intro p hpβ hpN κ B R K Nprev tv T δ hH hA _ hΛR hramp hTτ t ht d hd
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
  have hL0 : 0 ≤ C * Real.log p.N ^ C :=
    mul_nonneg hC0 (Real.rpow_nonneg (zero_le_one.trans hlog) C)
  have hS0 : 0 ≤ sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + p.β / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hNpos.le _)
  have htail := layer_node_census_s_cyl_3_aux_sigma_tail2 Pr p R K Nprev Cg T hH hA
      hΛR hramp hTτ t ht
  calc _ ≤ C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 : ℝ) :=
        h p hpβ hpN R K Nprev hH hA t ht d hd
    _ = C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-2 : ℝ)) := by ring
    _ ≤ C * Real.log p.N ^ C * (96 * sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + p.β / 2)) :=
        mul_le_mul_of_nonneg_left htail hL0
    _ = 96 * C * Real.log p.N ^ C * (sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + p.β / 2)) := by ring
    _ ≤ 96 * C * Real.log p.N ^ (96 * C) * (sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + p.β / 2)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) hS0
        exact Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
    _ = 96 * C * Real.log p.N ^ (96 * C) * sigmaNext κ Pr p R Nprev T * p.N ^
        (-2 + p.β / 2) := by ring

/-- The node census of the ring layer: within `N ^ (-2 + 9β/4)` of the node the layer velocity is at
most `C (log N) ^ C σ_next N ^ (-2 + 11β/4)`, and its component across the crests at most
`C (log N) ^ C σ_next N ^ (-2 + β/2)`. -/
private theorem layer_node_census (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const)
      (Nprev tv T δ : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → HabSelDip R tv T δ → ReadsOffLambdaR p R T →
      B.tIn + Nprev⁻¹ ≤ T → T ≤ B.τ →
      ∀ t ∈ Icc B.tIn B.τ, ∀ d : R2, ‖d‖ ≤ p.N ^ (-2 + 9 / 4 * p.β) →
        ‖vLayer Kop Pr p R Nprev χ₀ t d‖ ≤
          C * Real.log p.N ^ C * sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + 11 / 4 * p.β) ∧
        |inner ℝ ((‖R.xi p.N t‖)⁻¹ • R.xi p.N t) (vLayer Kop Pr p R Nprev χ₀ t d)| ≤
          C * Real.log p.N ^ C * sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + p.β / 2) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, fun p hpβ _ ↦ ?_⟩
    exact absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨N1, C1, h1⟩ := layer_node_census_s_cyl_3_aux_glue_i9 g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨N2, C2, h2⟩ := layer_node_census_s_cyl_3_xL5_clause_ii g Kop hK Pr β Cg hCg χ₀ hχ 0
      (-2 + 9 / 4 * β)
    (by linarith) (by linarith) (fun imax ↦ abs_inner_gradV_KN_packet_le g Kop hK imax)
  refine ⟨max N1 N2, |C1| + |C2|, ?_⟩
  intro p hpβ hN κ B R K Nprev tv T δ hH hA hHab hΛ hT1 hT2 t ht d hd
  have hN1 : N1 ≤ p.N := (le_max_left _ _).trans hN
  have hN2 : N2 ≤ p.N := (le_max_right _ _).trans hN
  have hi := h1 p hpβ hN1 R K Nprev tv T δ hH hA hHab hΛ hT1 hT2 t ht d hd
  have hd' : ‖d‖ ≤ Real.log p.N ^ (0 : ℝ) * p.N ^ (-2 + 9 / 4 * β) := by
    rw [Real.rpow_zero, one_mul, ← hpβ]; exact hd
  have hii := h2 p hpβ hN2 R K Nprev tv T δ hH hA hHab hΛ hT1 hT2 t ht d hd'
  have hNe : Real.exp 1 ≤ p.N := hH.gauge.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
  have hσ0 : 0 ≤ sigmaNext κ Pr p R Nprev T := Real.sqrt_nonneg _
  have hC12 : 0 ≤ |C1| + |C2| := by positivity
  have k1 : C1 * Real.log p.N ^ C1 ≤ (|C1| + |C2|) * Real.log p.N ^ (|C1| + |C2|) :=
    BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le
      (max_le ((le_abs_self _).trans (by linarith [abs_nonneg C2])) hC12) hlog
  have k2 : C2 * Real.log p.N ^ C2 ≤ (|C1| + |C2|) * Real.log p.N ^ (|C1| + |C2|) :=
    BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le
      (max_le ((le_abs_self _).trans (by linarith [abs_nonneg C1])) hC12) hlog
  refine ⟨hi.trans ?_, hii.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k1 hσ0)
        (Real.rpow_nonneg hNpos.le _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k2 hσ0)
        (Real.rpow_nonneg hNpos.le _)

/-- After the landing time and within `N ^ (-2 + 9β/4)` of the node, the layer velocity gradient is
`-Ω shear(ξ)` up to `C (log N) ^ C σ_next N ^ (-3β/2)`. -/
private theorem prop49_node_resid_shear_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const)
      (Nprev tv T δ : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → HabSelDip R tv T δ → ReadsOffLambdaR p R T →
      B.tIn + Nprev⁻¹ ≤ T → T ≤ B.τ →
      ∀ t ∈ Icc T B.τ, ∀ d : R2, ‖d‖ ≤ p.N ^ (-2 + 9 / 4 * p.β) →
        ‖fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ t) d +
            R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t • Layer.shearCLM (R.xi p.N t)‖ ≤
          C * Real.log p.N ^ C * sigmaNext κ Pr p R Nprev T * p.N ^ (-(3 * p.β / 2)) := by
  classical
  by_cases hβ : β ≤ 1 / 80
  swap
  · exact ⟨0, 0, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_le) hβ⟩
  obtain ⟨Nthr, C, h⟩ := nrs_s_lit3_5_aux_node_resid g Kop hK Pr β Cg hCg χ₀ hχ 0
      (-2 + 9 / 4 * β) (by linarith)
  refine ⟨Nthr, C, fun p hpβ hpN κ B R K Nprev tv T δ hH hA hsel hΛ hramp hTτ t ht d hd ↦ ?_⟩
  rw [hpβ] at hd
  have hd' : ‖d‖ ≤ Real.log p.N ^ (0 : ℝ) * p.N ^ (-2 + 9 / 4 * β) := by
    rw [Real.rpow_zero, one_mul]; exact hd
  exact h p hpβ hpN R K Nprev tv T δ hH hA hsel hΛ hramp hTτ t ht d hd'

/-- A smooth function supported in the ball of radius `ρ ≤ R₀`, translated to an admissible node, is
admissible. -/
private theorem prop49_iv_supvel_ring_s_asm_3_aux_adm (g : RingGeom) {xc : R2}
    (hxc : g.NodeOK xc) {f : R2 → ℝ}
    (hf : ContDiff ℝ ∞ f) {ρ : ℝ} (hsupp : tsupport f ⊆ Metric.ball (0 : R2) ρ) (hρ : ρ ≤ g.R₀) :
    Ring3D.AdmSrc g.r₀ (fun y ↦ f (y - xc)) := by
  have hgc : HasCompactSupport f := IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ρ)
    (isClosed_tsupport f) (hsupp.trans Metric.ball_subset_closedBall)
  refine ⟨hf.comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
  · exact hgc.comp_homeomorph (Homeomorph.subRight xc)
  · intro y hy
    have hy' : y - xc ∈ tsupport f := by
      have h := (tsupport_comp_subset_preimage f (continuous_id.sub continuous_const)) hy
      simpa using h
    have hb := hsupp hy'
    rw [Metric.mem_ball, dist_zero_right] at hb
    have h1 : |(y - xc) 1| ≤ ‖y - xc‖ := abs_apply_le_norm (y - xc) 1
    have h2 : |xc 1| ≤ ‖xc‖ := abs_apply_le_norm xc 1
    have h3 : ‖xc‖ ≤ g.R₀ / 2 := hxc
    have h4 := g.R₀_le
    have h5 := g.r₀_pos
    change -g.r₀ < y 1
    have e1 : (y - xc) 1 = y 1 - xc 1 := by simp
    rw [e1] at h1
    have := neg_abs_le (y 1 - xc 1)
    have := neg_abs_le (xc 1)
    linarith

/-- The recentred velocity law is linear on admissible translated sources. -/
private theorem prop49_iv_supvel_ring_s_asm_3_aux_KN_lin (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (xc : R2) {f₁ f₂ : R2 → ℝ} (a b : ℝ)
    (h₁ : Ring3D.AdmSrc g.r₀ (fun y ↦ f₁ (y - xc)))
    (h₂ : Ring3D.AdmSrc g.r₀ (fun y ↦ f₂ (y - xc))) :
    KN Kop xc (fun y ↦ a * f₁ y + b * f₂ y) = fun x ↦ a • KN Kop xc f₁ x + b • KN Kop xc f₂ x := by
  have h := hK.linear _ _ a b h₁ h₂
  funext x
  unfold KN
  have e1 : (fun y ↦ a * f₁ (y - xc) + b * f₂ (y - xc)) = a • (fun y ↦ f₁ (y - xc)) +
      b • (fun y ↦ f₂ (y - xc)) := by
    rfl
  rw [e1, h]
  simp [Pi.add_apply, Pi.smul_apply]

/-- The recentred velocity law of zero is zero. -/
private theorem prop49_iv_supvel_ring_s_asm_3_aux_KN_zero (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (xc : R2) : KN Kop xc (fun _ ↦ 0) = fun _ ↦ 0 := by
  have h0 : Ring3D.AdmSrc g.r₀ (fun y : R2 ↦ ((fun _ : R2 ↦ (0 : ℝ)) (y - xc))) := by
    refine ⟨contDiff_const, ?_, ?_⟩
    · exact HasCompactSupport.zero
    · intro y hy; simp at hy
  have h := prop49_iv_supvel_ring_s_asm_3_aux_KN_lin g Kop hK xc (f₁ := fun _ ↦ 0)
      (f₂ := fun _ ↦ 0) 0 0 h0 h0
  simp only [zero_mul, add_zero, zero_smul] at h
  exact h

/-- A phase in the ring regime is smooth. -/
private theorem prop49_iv_supvel_ring_s_asm_3_aux_Xsmooth (g : RingGeom) {X : R2 → ℝ}
    {M : ℕ} {γ CX ℓ' : ℝ}
    (h : PhaseRegimeRing g X M γ CX ℓ') : ContDiff ℝ ∞ X := by
  obtain ⟨G, hG⟩ := h.hx.poly
  have hXG : X = Analysis.Poly.eval G := funext hG
  have hrepr : Analysis.Poly.eval G = fun x ↦ ∑ ij : Analysis.Idx M,
      (G ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ))) *
        Analysis.monom ij.1.1 ij.1.2 x := by
    funext x; unfold Analysis.Poly.eval Analysis.monom
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hXG, hrepr]; exact ContDiff.sum fun ij _ ↦ Analysis.const_mul_monom_contDiff _ _ _

/-- The realized vorticity as a sum of packets over the pairs of mode and slot. -/
private theorem prop49_iv_supvel_ring_s_asm_3_aux_realOm {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (P : Layer.Pres2) (t : ℝ) :
    Layer.Pres2.realOm R.X N P t = fun y ↦
      ∑ lq ∈ Finset.range (P.om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)),
      Layer.packet N lq.1 (R.X t) (Analysis.slotPhase lq.2) (P.om.g lq.1 lq.2 t) y := by
  funext y
  unfold Layer.Pres2.realOm
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Layer.packet, Layer.phaseΦ, Layer.phiL, Layer.Pres2.phase, mul_assoc]

/-- The recentred velocity law of a finite sum of admissible translated sources is the sum, and the
sum is admissible. -/
private theorem prop49_iv_supvel_ring_s_asm_3_aux_KN_sum (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (xc : R2) {ι : Type*} (s : Finset ι) (F : ι → R2 → ℝ)
    (hF : ∀ i ∈ s, Ring3D.AdmSrc g.r₀ (fun y ↦ F i (y - xc))) :
    KN Kop xc (fun y ↦ ∑ i ∈ s, F i y) = (fun x ↦ ∑ i ∈ s, KN Kop xc (F i) x) ∧
      Ring3D.AdmSrc g.r₀ (fun y ↦ ∑ i ∈ s, F i (y - xc)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨?_, ?_⟩
      · simpa using prop49_iv_supvel_ring_s_asm_3_aux_KN_zero g Kop hK xc
      · have e0 : (fun y : R2 ↦ ∑ i ∈ (∅ : Finset ι), F i (y - xc)) = fun _ ↦ 0 := by funext _; simp
        rw [e0]
        refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
        intro y hy; simp at hy
  | insert a s ha ih =>
      have hFa := hF a (Finset.mem_insert_self a s)
      obtain ⟨ih1, ih2⟩ := ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
      refine ⟨?_, ?_⟩
      · have h := prop49_iv_supvel_ring_s_asm_3_aux_KN_lin g Kop hK xc (f₁ := F a)
            (f₂ := fun y ↦ ∑ i ∈ s, F i y) 1 1 hFa ih2
        simp only [one_mul, one_smul] at h
        have e1 : (fun y ↦ ∑ i ∈ insert a s, F i y) = fun y ↦ F a y + ∑ i ∈ s, F i y := by grind
        rw [e1, h]
        funext x
        rw [Finset.sum_insert ha, ih1]
      · have e2 : (fun y ↦ ∑ i ∈ insert a s, F i (y - xc)) = fun y ↦ F a (y - xc) + ∑ i ∈ s,
            F i (y - xc) := by
          grind
        rw [e2]
        exact admSrc_add _ _ _ hFa ih2

/-- A vector `C^0` bound `b` on a set bounds the field there by `2 b`. -/
private theorem prop49_iv_supvel_ring_s_asm_3_aux_VOn {S : Set R2} {v : R2 → R2}
    {b : ℝ} (hb : 0 ≤ b)
    (h : cnormVOn S 0 v ≤ ENNReal.ofReal b) : ∀ x ∈ S, ‖v x‖ ≤ 2 * b := by
  intro x hx
  have hi : ∀ i : Fin 2, |v x i| ≤ b := by
    intro i
    have hc : Analysis.cnormOn S 0 (fun y ↦ v y i) ≤ ENNReal.ofReal b := by
      fin_cases i
      · exact (le_max_left _ _).trans h
      · exact (le_max_right _ _).trans h
    have hle : (‖iteratedPartialDeriv [] (fun y ↦ v y i) x‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal b := by
      refine le_trans ?_ hc
      unfold Analysis.cnormOn
      exact le_iSup_of_le [] (le_iSup_of_le (by simp) (le_iSup_of_le x (le_iSup_of_le hx le_rfl)))
    have h2 : ‖iteratedPartialDeriv [] (fun y ↦ v y i) x‖ ≤ b :=
      (ENNReal.ofReal_le_ofReal_iff hb).1 ((ofReal_norm _).trans_le hle)
    rw [Real.norm_eq_abs] at h2
    exact h2
  calc ‖v x‖ = ‖v x 0 • (e 0 : R2) +
        v x 1 • e 1‖ := by rw [← BoussinesqBlowup.eq_smul_e_add_smul_e (v x)]
    _ ≤ |v x 0| + |v x 1| := BoussinesqBlowup.norm_smul_e_add_smul_e_le _ _
    _ ≤ 2 * b := by linarith [hi 0, hi 1]

/-- A global vector `C^0` bound `b` bounds the field everywhere by `2 b`. -/
private theorem prop49_iv_supvel_ring_s_asm_3_aux_V {v : R2 → R2} {b : ℝ} (hb : 0 ≤ b)
    (h : Layer.cnormV 0 v ≤ ENNReal.ofReal b) (x : R2) : ‖v x‖ ≤ 2 * b := by
  have hi := (Layer.abs_le_of_cnormV_le hb).1 h x
  calc ‖v x‖ = ‖v x 0 • (e 0 : R2) +
        v x 1 • e 1‖ := by rw [← BoussinesqBlowup.eq_smul_e_add_smul_e (v x)]
    _ ≤ |v x 0| + |v x 1| := BoussinesqBlowup.norm_smul_e_add_smul_e_le _ _
    _ ≤ 2 * b := by linarith [hi 0, hi 1]

/-- The bump velocity is bounded on the half-plane `r > 0`, uniformly over admissible nodes. -/
private theorem prop49_iv_supvel_ring_s_asm_3_aux_corr (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ xc : R2, g.NodeOK xc → ∀ x ∈ halfPlaneN g xc, ‖KN Kop xc χ₀ x‖ ≤ Cχ := by
  have hR : g.R₀ < g.r₀ := by linarith [g.R₀_le, g.r₀_pos]
  obtain ⟨C, hC⟩ := hK.sup_le g.R₀ hR
  have hχc : HasCompactSupport χ₀ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (g.R₀ / 2))
    (isClosed_tsupport χ₀) (hχ.supp.trans Metric.ball_subset_closedBall)
  obtain ⟨Kχ, hK0, hKχ⟩ := CurlInversion.exists_bound_iteratedPartialDeriv hχ.smooth hχc 0
  refine ⟨max C 0 * Kχ, by positivity, fun xc hxc x hx ↦ ?_⟩
  have hadm := prop49_iv_supvel_ring_s_asm_3_aux_adm g hxc hχ.smooth hχ.supp
      (by linarith [g.R₀_pos])
  have hssi : IsSmoothSupportedIn (Metric.closedBall (0 : R2) g.R₀) (fun y ↦ χ₀ (y - xc)) := by
    refine ⟨hadm.1, hadm.2.1, ?_⟩
    intro y hy
    have hy' : y - xc ∈ tsupport χ₀ := by
      have h := (tsupport_comp_subset_preimage χ₀ (continuous_id.sub continuous_const)) hy
      simpa using h
    have hb := hχ.supp hy'
    rw [Metric.mem_ball, dist_zero_right] at hb
    rw [Metric.mem_closedBall, dist_zero_right]
    have h3 : ‖xc‖ ≤ g.R₀ / 2 := hxc
    calc ‖y‖ = ‖(y - xc) + xc‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - xc‖ + ‖xc‖ := norm_add_le _ _
      _ ≤ g.R₀ := by linarith
  have hM : ∀ y, |χ₀ (y - xc)| ≤ Kχ := fun y ↦ hKχ [] (by simp) (y - xc)
  have hx' : xc + x ∈ Ring3D.halfPlane g.r₀ := by
    have h1 : 0 < g.r₀ + (xc + x) 1 := hx
    change -g.r₀ < (xc + x) 1
    linarith
  have h := hC _ hssi Kχ hM (xc + x) hx'
  unfold KN
  calc ‖Kop (fun y ↦ χ₀ (y - xc)) (xc + x)‖ ≤ C * Kχ := h
    _ ≤ max C 0 * Kχ := mul_le_mul_of_nonneg_right (le_max_left _ _) hK0

/-- Arithmetic of the packet velocity bound, ending in `(2 Cz + 8 Cb) P G0 / (N l)`. -/
private theorem prop49_iv_supvel_ring_s_asm_3_aux_pkv
    {A D V VS VC PS PpS PC PpC G0 N l lam Cz Cb Pz Pb P : ℝ}
    (hA : A ≤ D + V) (hV : V ≤ VS + VC) (hVS : VS ≤ PS + PpS) (hVC : VC ≤ PC + PpC)
    (hD : D ≤ 2 * (Cz * Pz * (G0 * (2 * N * l) ^ 0 * (lam / (N * l)) ^ (1 + 1))))
    (hPS : PS ≤ 2 * (Cb * Pb * (G0 / (N * l) * lam ^ 0)))
    (hPC : PC ≤ 2 * (Cb * Pb * (G0 / (N * l) * lam ^ 0)))
    (hPpS : PpS ≤ 2 * (Cb * Pb * (G0 / (N * l) * (lam / (N * l)) * lam ^ 0)))
    (hPpC : PpC ≤ 2 * (Cb * Pb * (G0 / (N * l) * (lam / (N * l)) * lam ^ 0)))
    (hCz : 0 ≤ Cz) (hCb : 0 ≤ Cb) (hG0 : 0 ≤ G0) (hNl : 0 < N * l) (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ N * l)
    (hlam2 : lam ^ 2 ≤ N * l) (hPz0 : 0 ≤ Pz) (hPb0 : 0 ≤ Pb) (hPz : Pz ≤ P) (hPb : Pb ≤ P) :
    A ≤ (2 * Cz + 8 * Cb) * P * (G0 / (N * l)) := by
  have hb0 : 0 ≤ G0 / (N * l) := div_nonneg hG0 hNl.le
  have hq : lam / (N * l) ≤ 1 := (div_le_one hNl).2 hlam
  have hq0 : 0 ≤ lam / (N * l) := div_nonneg hlam0 hNl.le
  have hD' : D ≤ 2 * Cz * P * (G0 / (N * l)) := by
    refine hD.trans ?_
    rw [pow_zero, mul_one, one_add_one_eq_two]
    have h1 : (lam / (N * l)) ^ 2 ≤ 1 / (N * l) := by
      rw [div_pow, div_le_div_iff₀ (by positivity) hNl]
      nlinarith
    calc 2 * (Cz * Pz * (G0 * (lam / (N * l)) ^ 2)) ≤ 2 * (Cz * P * (G0 * (1 / (N * l)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hPz hCz) (mul_le_mul_of_nonneg_left h1 hG0)
            (by positivity) (mul_nonneg hCz (hPz0.trans hPz))
      _ = 2 * Cz * P * (G0 / (N * l)) := by ring
  have hpar : 2 * (Cb * Pb * (G0 / (N * l) * lam ^ 0)) ≤ 2 * Cb * P * (G0 / (N * l)) := by
    rw [pow_zero, mul_one]
    have := mul_le_mul_of_nonneg_left hPb hCb
    nlinarith
  have hperp : 2 * (Cb * Pb * (G0 / (N * l) * (lam / (N * l)) * lam ^ 0)) ≤
      2 * Cb * P * (G0 / (N * l)) := by
    rw [pow_zero, mul_one]
    have h1 : G0 / (N * l) * (lam / (N * l)) ≤ G0 / (N * l) := mul_le_of_le_one_right hb0 hq
    have h2 : Cb * Pb ≤ Cb * P := mul_le_mul_of_nonneg_left hPb hCb
    calc 2 * (Cb * Pb * (G0 / (N * l) * (lam / (N * l)))) ≤ 2 * (Cb * P * (G0 / (N * l))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul h2 h1 (mul_nonneg hb0 hq0) (mul_nonneg hCb (hPb0.trans hPb))
      _ = 2 * Cb * P * (G0 / (N * l)) := by ring
  calc A ≤ D + V := hA
    _ ≤ D + ((PS + PpS) + (PC + PpC)) := by linarith
    _ ≤ 2 * Cz * P * (G0 / (N * l)) + 4 * (2 * Cb * P * (G0 / (N * l))) := by linarith
    _ = (2 * Cz + 8 * Cb) * P * (G0 / (N * l)) := by ring

/-- Domination `A lg ^ a ≤ Cf lg ^ Cf` for `A, a ≤ Cf` and `lg ≥ 1`. -/
private theorem prop49_iv_supvel_ring_s_asm_3_aux_CL {A a Cf lg : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ Cf)
    (ha : a ≤ Cf) (hlg : 1 ≤ lg) :
    A * lg ^ a ≤ Cf * lg ^ Cf :=
  mul_le_mul hA (Real.rpow_le_rpow_of_exponent_le hlg ha)
    (Real.rpow_nonneg (by linarith) _) (hA0.trans hA)

/-- Proposition 4.9 (iv), the sup velocity: on the half-plane `r > 0` the layer velocity is at most
`C (log N) ^ C (ν growth θ_seed + |Ω|) / N`. -/
private theorem prop49_iv_supvel_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ halfPlaneN g (B.xc t),
        ‖vLayer Kop Pr p R Nprev χ₀ t x‖ ≤ C * Real.log p.N ^ C *
          (B.nu κ p.N * (R.growth t * p.thetaSeed) +
            |R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t|) / p.N := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, 0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨Cz, hCz0, ez, hsize⟩ := exists_cnormVOn_KN_packet_sub_vK_ring_le g Kop hK 4
  obtain ⟨Cb, hCb0, eb, hstruct⟩ := exists_cnormV_vParts_ring_le g 4
  obtain ⟨Nenv, Cu, hCu0, henv⟩ := node_column_ring_s_pot_1_aux_env g Pr β Cg hCg hβ0 4
  obtain ⟨N1, hcorr1⟩ := corrector_small_N g Pr β Cg hCg 1
  obtain ⟨Cχ, hCχ0, hCχ⟩ := prop49_iv_supvel_ring_s_asm_3_aux_corr g Kop hK χ₀ hχ
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Kβ : ℝ := (Mβ + 1) * (((2 : ℝ) ^ Mβ + 1) * 2) with hKβ
  have hKβ0 : 0 ≤ Kβ := by positivity
  set Cp : ℝ := 2 * Cz + 8 * Cb with hCp
  have hCp0 : 0 ≤ Cp := by positivity
  set Cf : ℝ := max (Kβ * Cp * 2 ^ (ez + eb) * Cu + Cχ) (Cu + (ez + eb) * |Cg|) with hCf
  clear_value Kβ
  refine ⟨max Nenv N1, Cf, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA t ht x hx
  have hNenv : Nenv ≤ p.N := (le_max_left _ _).trans hpN
  have hN1' : N1 ≤ p.N := (le_max_right _ _).trans hpN
  have hG := hH.gauge
  have hwf := hH.wf
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  set xc : R2 := B.xc t
  have hxc : g.NodeOK xc := hwf.node_ok t ht
  have hph := hH.phase t ht
  have hXs : ContDiff ℝ ∞ (R.X t) := prop49_iv_supvel_ring_s_asm_3_aux_Xsmooth g hph
  have hℓR : p.gammaStar * p.ell ≤ g.R₀ := by
    have h1 := hph.ℓ'_le
    unfold ell0Ring at h1
    have h2 : min 1 (min (g.R₀ / 2) ((((2 : ℝ) ^ (-(1 / 2 : ℝ))) - 1 / 3) / K.CX)) ≤ g.R₀ / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith [g.R₀_pos]
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  have hsm := piece_smooth_ring Pr β Cg p hpβ R K Nprev hH
  have hgauge : p.gauge Cg ≤ Real.log p.N ^ |Cg| := by
    unfold Layer.LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
  have hγ1 : 1 ≤ p.gammaStar := hph.one_le_γ
  have hγ : p.gammaStar ≤ Real.log p.N ^ |Cg| := hG.gammaStar.trans hgauge
  have hCX0 : 0 < K.CX := hph.CX_pos
  have hCX : K.CX ≤ Real.log p.N ^ |Cg| := hG.CX.trans hgauge
  have hPC1 : 1 ≤ p.gammaStar + K.CX := by linarith only [hγ1, hCX0]
  set GT : ℝ := R.growth t * p.thetaSeed with hGT
  have hGT0 : 0 ≤ GT := mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  have hX0' : 0 ≤ B.nu κ p.N * GT := mul_nonneg hnu hGT0
  set pk : ℕ → ℕ × Fin 2 → R2 → ℝ := fun j lq ↦
    Layer.packet p.N lq.1 (R.X t) (Analysis.slotPhase lq.2)
      ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t) with hpk
  set sj : ℕ → Finset (ℕ × Fin 2) := fun j ↦
    Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)) with hsj
  have hgq : ∀ j, 1 ≤ j → ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((piece Pr p R Nprev j).om.g l q t) ∧
      tsupport ((piece Pr p R Nprev j).om.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
    fun j hj l q ↦ ⟨(hsm j hj t ht l q).2.1.1, ((hsp j hj l q).2.1).trans hball⟩
  have hpk_adm : ∀ j lq, Ring3D.AdmSrc g.r₀ (fun y ↦ pk j lq (y - xc)) := by
    intro j lq
    obtain ⟨hg, hgs⟩ := hgq (j + 1) (Nat.succ_pos j) lq.1 lq.2
    refine prop49_iv_supvel_ring_s_asm_3_aux_adm g hxc
        (Layer.contDiff_packet hXs hg hgs p.N lq.1 _).1
      ((tsupport_mul_subset_left).trans hgs) hℓR
  have hχ_adm : Ring3D.AdmSrc g.r₀ (fun y ↦ χ₀ (y - xc)) :=
    prop49_iv_supvel_ring_s_asm_3_aux_adm g hxc hχ.smooth hχ.supp (by linarith [g.R₀_pos])
  have I2 : ∀ y, omegaPiecesR Pr p R Nprev t y = ∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j,
      pk j lq y := by
    intro y
    unfold omegaPiecesR omUpTo
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [prop49_iv_supvel_ring_s_asm_3_aux_realOm R p.N (piece Pr p R Nprev (j + 1)) t]
  have hinner : ∀ j ∈ Finset.range p.M,
      KN Kop xc (fun y ↦ ∑ lq ∈ sj j, pk j lq y) = (fun x ↦ ∑ lq ∈ sj j, KN Kop xc (pk j lq) x) ∧
      Ring3D.AdmSrc g.r₀ (fun y ↦ ∑ lq ∈ sj j, pk j lq (y - xc)) :=
    fun j _ ↦ prop49_iv_supvel_ring_s_asm_3_aux_KN_sum g Kop hK xc (sj j) (pk j)
      (fun lq _ ↦ hpk_adm j lq)
  obtain ⟨houter, hΩadm⟩ := prop49_iv_supvel_ring_s_asm_3_aux_KN_sum g Kop hK xc (Finset.range p.M)
    (fun j y ↦ ∑ lq ∈ sj j, pk j lq y) (fun j hj ↦ (hinner j hj).2)
  have hUfun : vLayer Kop Pr p R Nprev χ₀ t = fun x ↦
      (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, KN Kop xc (pk j lq) x) +
      corrCoeffN Pr p R Nprev t • KN Kop xc χ₀ x := by
    have e1 : omegaLayerR Pr p R Nprev χ₀ t = fun y ↦
        1 * (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, pk j lq y) +
        corrCoeffN Pr p R Nprev t * χ₀ y := by
      funext y
      change omegaPiecesR Pr p R Nprev t y + corrCoeffR (omegaPiecesR Pr p R Nprev) t * χ₀ y = _
      rw [I2 y, one_mul]; rfl
    change KN Kop xc (omegaLayerR Pr p R Nprev χ₀ t) = _
    rw [e1, prop49_iv_supvel_ring_s_asm_3_aux_KN_lin g Kop hK xc
      (f₁ := fun y ↦ ∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, pk j lq y)
        (f₂ := χ₀) 1 _ hΩadm hχ_adm, houter]
    funext x
    simp only [one_smul]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(hinner j hj).1]
  set Tp : ℝ := Cp * (p.gammaStar + K.CX) ^ (ez + eb) *
      (B.nu κ p.N * (Cu * Real.log p.N ^ Cu * GT) / p.N) with hTp
  have hTp0 : 0 ≤ Tp := by positivity
  have hterm : ∀ j ∈ Finset.range p.M, ∀ lq ∈ sj j, ‖KN Kop xc (pk j lq) x‖ ≤ Tp := by
    intro j hj lq _
    have hj1 : j + 1 ≤ p.M := by have := Finset.mem_range.1 hj; omega
    obtain ⟨-, -, -, -, -, hz0, -⟩ := piece_bands_ring Pr p R Nprev (j + 1) (Nat.succ_pos j)
    rcases Nat.eq_zero_or_pos lq.1 with hl0 | hlpos
    · have hzero : KN Kop xc (pk j lq) x = 0 := by
        simp only [hpk]
        rw [hl0, hz0 lq.2 t, layer_node_census_s_cyl_3_xL5_packet_zero,
          prop49_iv_supvel_ring_s_asm_3_aux_KN_zero g Kop hK xc]
      rw [hzero, norm_zero]; exact hTp0
    · have hE := henv p hpβ hNenv R K Nprev hH hA t ht (j + 1) (Nat.succ_pos j) hj1 lq.1 hlpos lq.2
      have hidn := vK_ring_eq_sin_add_cos g xc hxc (R.X t) p.M p.gammaStar K.CX
          (p.gammaStar * p.ell) hph
        p.N hN1 lq.1 hlpos _ hE.smooth hE.supp 1 (Analysis.slotPhase lq.2) x
      have hsz := hsize xc hxc (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hph p.N hN1
          lq.1 hlpos _ _ _ hE
        0 1 (Analysis.slotPhase lq.2) (by norm_num)
      obtain ⟨hPS, hPC, hPpS, hPpC⟩ :=
        hstruct xc hxc (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hph p.N hN1
        lq.1 hlpos _ _ _ hE 0 1 (by norm_num)
      have hG00 : 0 ≤ B.nu κ p.N * lq.1 * (Cu * Real.log p.N ^ Cu * envScale p R (j + 1) t) :=
        hE.G0_nonneg
      have hNl : 0 < p.N * lq.1 := mul_pos hNpos (by exact_mod_cast hlpos)
      have hlam0 : 0 ≤ p.N ^ (2 * p.β) := Real.rpow_nonneg hNpos.le _
      have hlamle : p.N ^ (2 * p.β) ≤ p.N * lq.1 := hE.lam_le
      have hlam2 : (p.N ^ (2 * p.β)) ^ 2 ≤ p.N * lq.1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        calc p.N ^ (2 * p.β * ((2 : ℕ) : ℝ)) ≤ p.N ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith only [p.β_le])
          _ = p.N := Real.rpow_one _
          _ ≤ p.N * lq.1 := le_mul_of_one_le_right hNpos.le (by exact_mod_cast hlpos)
      have hPz0 : 0 ≤ (p.gammaStar + K.CX) ^ ez := pow_nonneg (by linarith only [hPC1]) _
      have hPb0 : 0 ≤ (p.gammaStar + K.CX) ^ eb := pow_nonneg (by linarith only [hPC1]) _
      have hPz : (p.gammaStar + K.CX) ^ ez ≤ (p.gammaStar + K.CX) ^ (ez + eb) :=
        pow_le_pow_right₀ hPC1 (by omega)
      have hPb : (p.gammaStar + K.CX) ^ eb ≤ (p.gammaStar + K.CX) ^ (ez + eb) :=
        pow_le_pow_right₀ hPC1 (by omega)
      have hb0 : 0 ≤ Cz * (p.gammaStar + K.CX) ^ ez *
          (B.nu κ p.N * lq.1 * (Cu * Real.log p.N ^ Cu * envScale p R (j + 1) t) *
            (2 * p.N * lq.1) ^ 0 *
            (p.N ^ (2 * p.β) / (p.N * lq.1)) ^ (1 + 1)) := by positivity
      have hD := prop49_iv_supvel_ring_s_asm_3_aux_VOn hb0 hsz x hx
      have hbs0 : 0 ≤ Cb * (p.gammaStar + K.CX) ^ eb *
          (B.nu κ p.N * lq.1 * (Cu * Real.log p.N ^ Cu * envScale p R (j + 1) t) / (p.N * lq.1) *
            (p.N ^ (2 * p.β)) ^ 0) := by
        positivity
      have hbp0 : 0 ≤ Cb * (p.gammaStar + K.CX) ^ eb *
          (B.nu κ p.N * lq.1 * (Cu * Real.log p.N ^ Cu * envScale p R (j + 1) t) / (p.N * lq.1) *
            (p.N ^ (2 * p.β) / (p.N * lq.1)) * (p.N ^ (2 * p.β)) ^ 0) := by positivity
      have h1 := prop49_iv_supvel_ring_s_asm_3_aux_V hbs0 hPS x
      have h2 := prop49_iv_supvel_ring_s_asm_3_aux_V hbs0 hPC x
      have h3 := prop49_iv_supvel_ring_s_asm_3_aux_V hbp0 hPpS x
      have h4 := prop49_iv_supvel_ring_s_asm_3_aux_V hbp0 hPpC x
      have hA : ‖KN Kop xc (pk j lq) x‖ ≤
          ‖KN Kop xc (Layer.packet p.N lq.1 (R.X t) (Analysis.slotPhase lq.2)
            ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t)) x -
              vKRing g xc p.N (Layer.phiL lq.1 (R.X t)) (Analysis.slotPhase lq.2)
                ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t) 1 x‖ +
            ‖vKRing g xc p.N (Layer.phiL lq.1 (R.X t)) (Analysis.slotPhase lq.2)
              ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t) 1 x‖ := by
        simp only [hpk]
        exact norm_le_norm_sub_add _ _
      have hV : ‖vKRing g xc p.N (Layer.phiL lq.1 (R.X t)) (Analysis.slotPhase lq.2)
          ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t) 1 x‖ ≤
          ‖vSRing g xc p.N lq.1 (R.X t) ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t) 1 x‖ +
          ‖vCRing g xc p.N lq.1 (R.X t) ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t) 1 x‖ := by
        rw [hidn]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
      have hVS : ‖vSRing g xc p.N lq.1 (R.X t)
          ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t) 1 x‖ ≤
          ‖vParSRing g xc p.N lq.1 (R.X t) ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t) 1 x‖ +
          ‖vPerpSRing g xc p.N lq.1 (R.X t)
            ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t) 1 x‖ := by
        unfold vSRing; exact norm_add_le _ _
      have hVC : ‖vCRing g xc p.N lq.1 (R.X t)
          ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t) 1 x‖ ≤
          ‖vParCRing g xc p.N lq.1 (R.X t) ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t) 1 x‖ +
          ‖vPerpCRing g xc p.N lq.1 (R.X t)
            ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t) 1 x‖ := by
        unfold vCRing; exact norm_add_le _ _
      have hfin := prop49_iv_supvel_ring_s_asm_3_aux_pkv hA hV hVS hVC hD h1 h2 h3 h4 hCz0
          hCb0 hG00 hNl hlam0
        hlamle hlam2 hPz0 hPb0 hPz hPb
      refine hfin.trans ?_
      rw [hTp, hCp]
      have hes : envScale p R (j + 1) t ≤ GT := by
        unfold envScale; rw [← hGT]
        refine mul_le_of_le_one_right hGT0 ?_
        refine Real.rpow_le_one_of_one_le_of_nonpos hN1 ?_
        have hj0 : (0 : ℝ) ≤ (((j + 1 : ℕ) : ℝ) - 1) := by
          push_cast; linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
        nlinarith only [hj0, p.β_pos]
      have hid : B.nu κ p.N * lq.1 *
          (Cu * Real.log p.N ^ Cu * envScale p R (j + 1) t) / (p.N * lq.1) =
          B.nu κ p.N * (Cu * Real.log p.N ^ Cu * envScale p R (j + 1) t) / p.N := by
        have hl0 : (lq.1 : ℝ) ≠ 0 := by exact_mod_cast hlpos.ne'
        field_simp
      rw [hid]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCp0 (pow_nonneg (by linarith only [hPC1]) _))
      refine div_le_div_of_nonneg_right ?_ hNpos.le
      exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hes (mul_nonneg hCu0 (Real.rpow_nonneg hlog0 _))) hnu
  have hsumle : ‖∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, KN Kop xc (pk j lq) x‖ ≤ Kβ * Tp := by
    refine (norm_sum_le _ _).trans ?_
    have hper : ∀ j ∈ Finset.range p.M, ‖∑ lq ∈ sj j, KN Kop xc (pk j lq) x‖ ≤
        (((2 : ℝ) ^ Mβ + 1) * 2) * Tp := by
      intro j hj
      have hj1 : j + 1 ≤ p.M := by have := Finset.mem_range.1 hj; omega
      refine (norm_sum_le _ _).trans ?_
      have hcard : ((sj j).card : ℝ) ≤ (2 ^ Mβ + 1) * 2 := by
        obtain ⟨-, hLb, -⟩ := piece_bands_ring Pr p R Nprev (j + 1) (Nat.succ_pos j)
        simp only [hsj]
        rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
        have : (piece Pr p R Nprev (j + 1)).om.L + 1 ≤ 2 ^ Mβ + 1 := by
          have := hLb.trans (Nat.pow_le_pow_right (by norm_num) (by omega : j + 1 ≤ Mβ)); omega
        exact_mod_cast Nat.mul_le_mul_right 2 this
      calc ∑ lq ∈ sj j, ‖KN Kop xc (pk j lq) x‖ ≤ ∑ _ ∈ sj j, Tp := Finset.sum_le_sum (hterm j hj)
        _ = (sj j).card * Tp := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ Mβ + 1) * 2 * Tp := mul_le_mul_of_nonneg_right hcard hTp0
    have hcount : ((Finset.range p.M).card : ℝ) ≤ Mβ + 1 := by cas
    calc ∑ j ∈ Finset.range p.M, ‖∑ lq ∈ sj j, KN Kop xc (pk j lq) x‖
        ≤ ∑ j ∈ Finset.range p.M, (((2 : ℝ) ^ Mβ + 1) * 2) * Tp := Finset.sum_le_sum hper
      _ = (Finset.range p.M).card * ((((2 : ℝ) ^ Mβ + 1) * 2) * Tp) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Mβ + 1) * ((((2 : ℝ) ^ Mβ + 1) * 2) * Tp) :=
        mul_le_mul_of_nonneg_right hcount (mul_nonneg (by positivity) hTp0)
      _ = Kβ * Tp := by rw [hKβ]; ring
  have hcχ : ‖corrCoeffN Pr p R Nprev t • KN Kop xc χ₀ x‖ ≤
      B.nu κ p.N * GT * p.N ^ (-((1 : ℕ) : ℝ)) * Cχ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hc := (hcorr1 p hpβ hN1' R K Nprev hH hA t ht).1
    rw [← hGT] at hc
    exact mul_le_mul hc (hCχ xc hxc x hx) (norm_nonneg _)
        (mul_nonneg hX0' (Real.rpow_nonneg hNpos.le _))
  rw [hUfun]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add hsumle hcχ).trans ?_
  have hN1r : p.N ^ (-((1 : ℕ) : ℝ)) = 1 / p.N := by
    rw [Nat.cast_one, Real.rpow_neg_one, one_div]
  have hP : (p.gammaStar + K.CX) ^ (ez + eb) ≤
      2 ^ (ez + eb) * Real.log p.N ^ ((ez + eb : ℕ) * |Cg|) := by
    have h2 : (p.gammaStar + K.CX) ^ (ez + eb) ≤ (2 * Real.log p.N ^ |Cg|) ^ (ez + eb) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    rwa [mul_pow, Layer.rpow_pow_eq_rpow_nat_mul hlog] at h2
  have hlgC : Real.log p.N ^ (((ez + eb : ℕ) : ℝ) * |Cg|) * Real.log p.N ^ Cu =
      Real.log p.N ^ (Cu + (ez + eb) * |Cg|) := by
    rw [← Real.rpow_add (by linarith)]; push_cast; ring_nf
  have hA0 : 0 ≤ Kβ * Cp * 2 ^ (ez + eb) * Cu + Cχ := by positivity
  have hkey : (Kβ * Cp * 2 ^ (ez + eb) * Cu + Cχ) * Real.log p.N ^ (Cu + (ez + eb) * |Cg|) ≤
      Cf * Real.log p.N ^ Cf :=
    prop49_iv_supvel_ring_s_asm_3_aux_CL hA0 (le_max_left _ _) (le_max_right _ _) hlog
  have hLbig : 1 ≤ Real.log p.N ^ (Cu + (ez + eb) * |Cg|) := Real.one_le_rpow hlog (by positivity)
  have hΩ0 : 0 ≤ |R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t| := abs_nonneg _
  have hT1 : Kβ * Tp ≤ Kβ * Cp * 2 ^ (ez + eb) * Cu * Real.log p.N ^ (Cu + (ez + eb) * |Cg|) *
      (B.nu κ p.N * GT / p.N) := by
    rw [hTp]
    have hid :
        Kβ * (Cp * (p.gammaStar + K.CX) ^ (ez + eb) *
          (B.nu κ p.N * (Cu * Real.log p.N ^ Cu * GT) / p.N)) =
        Kβ * Cp * ((p.gammaStar + K.CX) ^ (ez + eb) * Real.log p.N ^ Cu) * Cu *
          (B.nu κ p.N * GT / p.N) := by ring
    have hid2 : Kβ * Cp * 2 ^ (ez + eb) * Cu * Real.log p.N ^ (Cu + (ez + eb) * |Cg|) *
        (B.nu κ p.N * GT / p.N) =
        Kβ * Cp * (2 ^ (ez + eb) * Real.log p.N ^
          (((ez + eb : ℕ) : ℝ) * |Cg|) * Real.log p.N ^ Cu) * Cu * (B.nu κ p.N * GT / p.N) := by
      rw [mul_assoc (2 ^ (ez + eb) : ℝ), hlgC]; ring
    rw [hid, hid2]
    have hq0 : 0 ≤ B.nu κ p.N * GT / p.N := div_nonneg hX0' hNpos.le
    refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hKβ0 hCp0)) hCu0) hq0
    have := mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg hlog0 Cu)
    push_cast at this ⊢
    linarith [this]
  have hT2 : B.nu κ p.N * GT * p.N ^ (-((1 : ℕ) : ℝ)) * Cχ ≤
      Cχ * Real.log p.N ^ (Cu + (ez + eb) * |Cg|) * (B.nu κ p.N * GT / p.N) := by
    rw [hN1r]
    have hq0 : 0 ≤ B.nu κ p.N * GT / p.N := div_nonneg hX0' hNpos.le
    have hid : B.nu κ p.N * GT * (1 / p.N) * Cχ = Cχ * 1 * (B.nu κ p.N * GT / p.N) := by ring
    rw [hid]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLbig hCχ0) hq0
  calc Kβ * Tp + B.nu κ p.N * GT * p.N ^ (-((1 : ℕ) : ℝ)) * Cχ
      ≤ (Kβ * Cp * 2 ^ (ez + eb) * Cu + Cχ) * Real.log p.N ^ (Cu + (ez + eb) * |Cg|) *
        (B.nu κ p.N * GT / p.N) := by
        linarith
    _ ≤ Cf * Real.log p.N ^ Cf * (B.nu κ p.N * GT / p.N) :=
        mul_le_mul_of_nonneg_right hkey (div_nonneg hX0' hNpos.le)
    _ ≤ Cf * Real.log p.N ^ Cf *
        ((B.nu κ p.N * GT + |R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t|) / p.N) := by
        refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (hA0.trans (le_max_left _ _)) (Real.rpow_nonneg hlog0 _))
        exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    _ = Cf * Real.log p.N ^ Cf * (B.nu κ p.N * GT + |R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t|) /
        p.N := by ring

/-- The vorticity amplitude of the layer vanishes at the landing time `T`, under the selection
hypotheses. -/
private theorem prop49_iv_parks_ring {g : RingGeom} (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev tv T δ : ℝ) (hsel : HabSelDip R tv T δ) :
    R.Omega p.N (ramp Pr B Nprev) p.thetaSeed T = 0 := by
  have h := hsel.parks
  unfold NodeRecipeKin.whatDc at h
  have hD : R.whatD T = 0 := by
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 (Real.exp_pos _).ne'
    · exact h1
  simp [NodeRecipeKin.Omega, hD]

/-- At the landing time, from `e^Λ ≤ growth T` and `growth θ_seed ≤ K θ_park`:
`θ_park ≤ Θ ≤ K θ_park` and the gradient size is between `γ̂ N ^ β / ψ0` and `K` times that. -/
private theorem prop49_iv_A_ring_aux_window {g : RingGeom} (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev T K : ℝ) (hN : 0 < Nprev) (hψ : 0 < p.psi0)
    (hramp : B.tIn + Nprev⁻¹ ≤ T) (hΛlo : Real.exp p.Λ ≤ R.growth T)
    (hAmp : R.growth T * p.thetaSeed ≤ K * p.thetaPark) :
    (p.thetaPark ≤ R.Theta (ramp Pr B Nprev) p.thetaSeed T ∧
      R.Theta (ramp Pr B Nprev) p.thetaSeed T ≤ K * p.thetaPark) ∧
      (gammaHatR p R T * p.psi0⁻¹ * p.N ^ p.β ≤ R.Agrad p.N (ramp Pr B Nprev) p.thetaSeed T ∧
        R.Agrad p.N (ramp Pr B Nprev) p.thetaSeed T ≤
          K * (gammaHatR p R T * p.psi0⁻¹ * p.N ^ p.β)) := by
  have hNpos : 0 < p.N := p.N_pos
  have hmb : (p.m0 : ℝ) + p.β ≠ 0 := by
    have hβ := p.β_pos
    exact ne_of_gt (by linarith)
  have hexp : p.N ^ ((p.m0 : ℝ) + p.β) = Real.exp p.Λ := by
    unfold Layer.LayerParams.N
    rw [← Real.exp_mul, div_mul_cancel₀ _ hmb]
  have hts : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hnorm : p.thetaSeed * Real.exp p.Λ = p.thetaPark := by
    rw [← hexp, Layer.thetaSeed_eq, mul_assoc, ← Real.rpow_add hNpos, neg_add_cancel,
        Real.rpow_zero, mul_one]
  have hw : ramp Pr B Nprev T = 1 := (Layer.ramp_flat Pr B.toBackground Nprev hN T).2 hramp
  have hTh : R.Theta (ramp Pr B Nprev) p.thetaSeed T = p.thetaSeed * R.growth T := by
    unfold NodeRecipeKin.Theta; rw [hw, one_mul]
  have hlo : p.thetaPark ≤ p.thetaSeed * R.growth T := by nlinarith
  have hhi : p.thetaSeed * R.growth T ≤ K * p.thetaPark := by rw [mul_comm]; exact hAmp
  have hparkpos : 0 < p.thetaPark := p.thetaPark_pos
  have hΘpos : 0 < p.thetaSeed * R.growth T := lt_of_lt_of_le hparkpos hlo
  have hid : p.thetaPark * ‖R.xi p.N T‖ = gammaHatR p R T * p.psi0⁻¹ * p.N ^ p.β := by
    unfold gammaHatR Layer.LayerParams.thetaPark
    rw [Real.rpow_add hNpos, Real.rpow_neg_one]
    field_simp
  have hξ0 : 0 ≤ ‖R.xi p.N T‖ := norm_nonneg _
  refine ⟨⟨by rw [hTh]; exact hlo, by rw [hTh]; exact hhi⟩, ?_, ?_⟩
  · unfold NodeRecipeKin.Agrad
    rw [hTh, abs_of_pos hΘpos, ← hid]
    exact mul_le_mul_of_nonneg_right hlo hξ0
  · unfold NodeRecipeKin.Agrad
    rw [hTh, abs_of_pos hΘpos, ← hid]
    calc p.thetaSeed * R.growth T * ‖R.xi p.N T‖ ≤
          K * p.thetaPark * ‖R.xi p.N T‖ := mul_le_mul_of_nonneg_right hhi hξ0
      _ = K * (p.thetaPark * ‖R.xi p.N T‖) := by ring

/-- The parked amplitudes: at the landing time `θ_park ≤ Θ ≤ 32 θ_park`, and the swirl gradient size
lies between `γ̂ N ^ β / ψ0` and 32 times that. -/
private theorem prop49_iv_A_ring {g : RingGeom} (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev T : ℝ) (hN : 0 < Nprev) (hψ : 0 < p.psi0)
    (hramp : B.tIn + Nprev⁻¹ ≤ T) (hT : T ∈ Icc B.tIn B.τ) (hA : AmpBound p R)
    (hΛ : ReadsOffLambdaR p R T) :
    (p.thetaPark ≤ R.Theta (ramp Pr B Nprev) p.thetaSeed T ∧
      R.Theta (ramp Pr B Nprev) p.thetaSeed T ≤ 32 * p.thetaPark) ∧
      (gammaHatR p R T * p.psi0⁻¹ * p.N ^ p.β ≤ R.Agrad p.N (ramp Pr B Nprev) p.thetaSeed T ∧
        R.Agrad p.N (ramp Pr B Nprev) p.thetaSeed T ≤
          32 * (gammaHatR p R T * p.psi0⁻¹ * p.N ^ p.β)) := by
  have hΛlo : Real.exp p.Λ ≤ R.growth T := by
    exact hΛ
  have hAmp : R.growth T * p.thetaSeed ≤ 32 * p.thetaPark := by
    exact (hA T hT).2
  exact prop49_iv_A_ring_aux_window Pr p R Nprev T 32 hN hψ hramp hΛlo hAmp

/-- Support of the ring layer: the swirl is supported in the closed ball of radius `γ* ℓ`, and the
vorticity in that ball together with the support of the bump. -/
theorem tsupport_layer_subset_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∀ (p : Layer.LayerParams), p.β = β →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const)
      (Nprev : ℝ) (χ₀ : R2 → ℝ),
      RecipeHyp p R K Nprev Cg →
      ∀ t ∈ Icc B.tIn B.τ,
        tsupport (gamLayer Pr p R Nprev t) ⊆ Metric.closedBall (0 : R2) (p.gammaStar * p.ell) ∧
        tsupport (omegaLayerR Pr p R Nprev χ₀ t) ⊆
          Metric.closedBall (0 : R2) (p.gammaStar * p.ell) ∪ tsupport χ₀ := by
  have _hCg := hCg
  intro p _ κ B R K Nprev χ₀ hH t ht
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  have hzeroG : ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
      gamLayer Pr p R Nprev t x = 0 := by
    intro x hx
    unfold gamLayer gamUpTo
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    unfold Layer.Pres2.realTh
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    have hx' : x ∉ tsupport ((piece Pr p R Nprev (j + 1)).th.g l q t) := fun h ↦
      hx (Metric.ball_subset_closedBall (hball ((hsp (j + 1) (Nat.succ_pos j) l q).1 h)))
    rw [image_eq_zero_of_notMem_tsupport hx', zero_mul]
  have hzeroO : ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
      omegaPiecesR Pr p R Nprev t x = 0 := by
    intro x hx
    unfold omegaPiecesR omUpTo
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    unfold Layer.Pres2.realOm
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    have hx' : x ∉ tsupport ((piece Pr p R Nprev (j + 1)).om.g l q t) := fun h ↦
      hx (Metric.ball_subset_closedBall (hball ((hsp (j + 1) (Nat.succ_pos j) l q).2.1 h)))
    rw [image_eq_zero_of_notMem_tsupport hx', zero_mul]
  have aux : ∀ {f : R2 → ℝ} {K : Set R2}, IsClosed K → (∀ x ∉ K, f x = 0) → tsupport f ⊆ K :=
    fun hK h ↦ closure_minimal (fun x hx ↦ by_contra fun h' ↦ hx (h x h')) hK
  refine ⟨aux Metric.isClosed_closedBall hzeroG,
    aux (Metric.isClosed_closedBall.union (isClosed_tsupport _)) fun x hx ↦ ?_⟩
  rw [Set.mem_union, not_or] at hx
  unfold omegaLayerR omegaCorrected
  rw [hzeroO x hx.1, image_eq_zero_of_notMem_tsupport hx.2, mul_zero, add_zero]

/-- Monotonicity of `C L ^ C a b` in `C`. -/
private theorem prop49_ring_mono_aux {C C' L a b : ℝ} (hC : C ≤ C') (hC' : 0 ≤ C')
    (hL : 1 ≤ L) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : C * L ^ C * a * b ≤ C' * L ^ C' * a * b := by
  rw [mul_assoc (C * _), mul_assoc (C' * _)]
  exact Layer.mul_rpow_mul_le_of_le hC hC' hL (mul_nonneg ha hb)

/-- Monotonicity of `C L ^ C a b c` in `C`. -/
private theorem prop49_ring_mono3_aux {C C' L a b c : ℝ} (hC : C ≤ C') (hC' : 0 ≤ C')
    (hL : 1 ≤ L) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) : C * L ^ C * a * b * c ≤ C' * L ^ C' * a * b * c := by
  rw [mul_assoc (C * _), mul_assoc (C * _), mul_assoc (C' * _), mul_assoc (C' * _)]
  exact Layer.mul_rpow_mul_le_of_le hC hC' hL (mul_nonneg (mul_nonneg ha hb) hc)

/-- Proposition 4.9 for the ring: past a threshold in `N`, a ring recipe with the recipe, amplitude,
burn-in, selection and read-off hypotheses and a landing time `T` after the ramp delivers the full
stage output `StageOutputRing`. -/
theorem exists_stageOutputRing (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ (Nthr : ℝ) (Csz : ℕ → ℝ) (Csh : ℝ), ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const)
      (Nprev tv T δ : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      HabSelDip R tv T δ →
      ReadsOffLambdaR p R T →
      Nprev⁻¹ ≤ 2 / B.sigma κ → B.tIn + Nprev⁻¹ ≤ T → T ≤ B.τ →
      StageOutputRing Kop Pr p B R Nprev χ₀ tv T Csz Csh := by
  classical
  obtain ⟨N1, h1⟩ := add_layer_solves_ring g Kop hK Pr β Cg
  obtain ⟨N2, h2⟩ := cnorm_layer_force_le_ring g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨N3, h3⟩ := cnorm_gamLayer_le g Pr β Cg hCg
  obtain ⟨N4, h4⟩ := cnorm_omegaLayerR_le g Pr β Cg hCg χ₀ hχ
  obtain ⟨N5, C5, h5⟩ := siteGrad_gamLayer_approx_ring g Pr β Cg hCg
  obtain ⟨N6, C6, h6⟩ := norm_siteGrad_omegaLayerR_le g Pr β Cg hCg χ₀ hχ
  obtain ⟨N7, C7, h7⟩ := prop49_iv_shear_ring g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨N8, C8, h8⟩ := vLayer_node_bounds_ring g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨N9, h9⟩ := corrector_meanZero_N g Pr β Cg
  obtain ⟨N12, C12, h12⟩ := layer_node_census g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨N13, C13, h13⟩ := siteGrad_gamLayer_approx_shifted_ring g Pr β Cg hCg
  obtain ⟨N14, C14, h14⟩ := prop49_node_resid_shear_ring g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨N10, C10, h10⟩ := prop49_ivprime_ring g Pr β Cg hCg χ₀ hχ
  obtain ⟨N11, C11, h11⟩ := prop49_iv_supvel_ring g Kop hK Pr β Cg hCg χ₀ hχ
  have hsupp := tsupport_layer_subset_ring g Pr β Cg hCg
  choose Cth hCth using h3
  choose Com hCom using h4
  set Csh : ℝ :=
    max (max (max (max (max (max C5 C6) (max C7 C8)) (max C10 C11)) C12) (max C13 C14)) 0
  have hCsh0 : 0 ≤ Csh := le_max_right _ _
  have hCsh1 : max (max (max C5 C6) (max C7 C8)) (max C10 C11) ≤ Csh :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hC5 : C5 ≤ Csh :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hCsh1
  have hC6 : C6 ≤ Csh :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hCsh1
  have hC7 : C7 ≤ Csh :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hCsh1
  have hC8 : C8 ≤ Csh :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hCsh1
  have hC10 : C10 ≤ Csh := ((le_max_left _ _).trans (le_max_right _ _)).trans hCsh1
  have hC11 : C11 ≤ Csh := ((le_max_right _ _).trans (le_max_right _ _)).trans hCsh1
  have hC12 : C12 ≤ Csh := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hC13 : C13 ≤ Csh := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hC14 : C14 ≤ Csh := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  refine ⟨max
      (max (max (max (max (max (max N1 N2) (max N3 N4)) (max (max N5 N6) (max N7 N8))) N9)
        (max N10 N11)) N12) (max N13 N14),
    fun k ↦ max (max (Cth k) (Com k)) 0, Csh, ?_⟩
  intro p hpβ hpN κ B R K Nprev tv T δ hH hGl hA hramp3 hsel hΛ hNσ hramp hTτ
  simp only [max_le_iff] at hpN
  obtain ⟨⟨⟨⟨⟨⟨⟨hN1, hN2⟩, hN3, hN4⟩, ⟨hN5, hN6⟩, hN7, hN8⟩, hN9⟩, hN10, hN11⟩, hN12⟩,
      hN13, hN14⟩ := hpN
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hpark : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  have hNprev : 0 < Nprev := by linarith [hG.Nprev.1]
  have hseed : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hsig : 0 ≤ sigmaNext κ Pr p R Nprev T := Real.sqrt_nonneg _
  exact {
    solves := h1 p hpβ hN1 R K Nprev χ₀ hχ hH
    force := h2 p hpβ hN2 R K Nprev hH hGl hA hramp3 hNσ
    size_gam := fun k t ht ↦ (hCth k p hpβ hN3 R K Nprev hH hA t ht).trans
      (ENNReal.ofReal_le_ofReal (prop49_ring_mono_aux
        ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _) hlog hpark
        (Real.rpow_nonneg hNpos.le _)))
    size_om := fun k t ht ↦ (hCom k p hpβ hN4 R K Nprev hH hA t ht).trans
      (ENNReal.ofReal_le_ofReal (prop49_ring_mono3_aux
        ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _) hlog hnu hpark
        (Real.rpow_nonneg hNpos.le _)))
    site_grad := fun t ht ↦ (h5 p hpβ hN5 R K Nprev hH hA t ht).trans
      (prop49_ring_mono_aux hC5 hCsh0 hlog (Real.rpow_nonneg hNpos.le _)
        (mul_nonneg (mul_nonneg (hA t ht).1 hseed) (norm_nonneg _)))
    site_grad_half := fun t ht ↦ (h10 p hpβ hN10 R K Nprev hH hA t ht).1.trans
      (prop49_ring_mono_aux hC10 hCsh0 hlog (Real.rpow_nonneg hNpos.le _)
        (mul_nonneg (mul_nonneg (hA t ht).1 hseed) (norm_nonneg _)))
    site_vort_half := fun t ht ↦ (h10 p hpβ hN10 R K Nprev hH hA t ht).2.trans
      (prop49_ring_mono_aux hC10 hCsh0 hlog (Real.rpow_nonneg hNpos.le _)
        (mul_nonneg hnu (mul_nonneg (hA t ht).1 hseed)))
    node_vel := fun t ht d hd ↦
        ((h12 p hpβ hN12 R K Nprev tv T δ hH hA hsel hΛ hramp hTτ t ht d hd).1).trans
      (prop49_ring_mono_aux hC12 hCsh0 hlog hsig (Real.rpow_nonneg hNpos.le _))
    node_vel_normal := fun t ht d hd ↦
        ((h12 p hpβ hN12 R K Nprev tv T δ hH hA hsel hΛ hramp hTτ t ht d hd).2).trans
      (prop49_ring_mono_aux hC12 hCsh0 hlog hsig (Real.rpow_nonneg hNpos.le _))
    node_grad := fun t ht d hd ↦ (h13 p hpβ hN13 R K Nprev hH hA t ht d hd).trans
      (prop49_ring_mono_aux hC13 hCsh0 hlog (Real.rpow_nonneg hNpos.le _)
        (mul_nonneg (mul_nonneg (hA t ht).1 hseed) (norm_nonneg _)))
    node_resid_shear := fun t ht d hd ↦
        (h14 p hpβ hN14 R K Nprev tv T δ hH hA hsel hΛ hramp hTτ t ht d hd).trans
      (prop49_ring_mono_aux hC14 hCsh0 hlog hsig (Real.rpow_nonneg hNpos.le _))
    sup_vel := fun t ht x hx ↦ (h11 p hpβ hN11 R K Nprev hH hA t ht x hx).trans (by
      have hq : 0 ≤ B.nu κ p.N * (R.growth t * p.thetaSeed) +
          |R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t| :=
        add_nonneg (mul_nonneg hnu (mul_nonneg (hA t ht).1 hseed)) (abs_nonneg _)
      exact div_le_div_of_nonneg_right (Layer.mul_rpow_mul_le_of_le hC11 hCsh0 hlog hq) hNpos.le)
    site_vort := fun t ht ↦ (h6 p hpβ hN6 R K Nprev tv T δ hH hA hsel hΛ hramp hTτ t ht).trans
      (prop49_ring_mono_aux hC6 hCsh0 hlog hsig (Real.rpow_nonneg hNpos.le _))
    site_shear := fun t ht ↦ (h7 p hpβ hN7 R K Nprev hH hA t ht).trans
      (add_le_add (prop49_ring_mono_aux hC7 hCsh0 hlog (abs_nonneg _)
        (add_nonneg (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _))) le_rfl)
    resid_shear := fun t ht ↦ ((h8 p hpβ hN8 R K Nprev tv T δ hH hA hsel hΛ hramp hTτ).1 t ht).trans
      (prop49_ring_mono_aux hC8 hCsh0 hlog hsig (Real.rpow_nonneg hNpos.le _))
    site_vel := fun t ht ↦ ((h8 p hpβ hN8 R K Nprev tv T δ hH hA hsel hΛ hramp hTτ).2 t ht).trans
      (prop49_ring_mono_aux hC8 hCsh0 hlog hsig (Real.rpow_nonneg hNpos.le _))
    parks := prop49_iv_parks_ring Pr p R Nprev tv T δ hsel
    parked_amp := (prop49_iv_A_ring Pr p R Nprev T hNprev hG.psi0_pos hramp
      ⟨by have := inv_pos.mpr hNprev; linarith, hTτ⟩ hA hΛ).1
    supp_gam := fun t ht ↦ (hsupp p hpβ R K Nprev χ₀ hH t ht).1
    supp_om := fun t ht ↦ (hsupp p hpβ R K Nprev χ₀ hH t ht).2
    meanZero := h9 p hpβ hN9 R K Nprev χ₀ hχ hH }

end EulerBlowup.Ring.Layer
