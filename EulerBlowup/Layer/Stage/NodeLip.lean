/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import EulerBlowup.Layer.Recipe.QuadPres

public import EulerBlowup.Layer.Stage.NodeLip.NodeCensus

/-!
# The layer velocity near the node

Within `N ^ (-2 + 9β/4)` of the node the normal component of the layer velocity is small, and the
velocity differs from its value at the node by the shear term `Omega • shearCLM xi` up to a small
error (`vLayer_nodeLip_struct_ring`). The proof uses first-order Taylor bounds for the recentred
packet velocity and the bump velocity (`nvl_s_lit3_5_aux_pk_taylor`,
`nvl_s_lit3_5_aux_corr_taylor`) and the bounds `|ŵ| ≤ CR' growth` and `|Ω| ≤ CR' ν growth θ_seed`.
Clause (i) of the node census is in `EulerBlowup.Layer.Stage.NodeLip.NodeCensus`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup
variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- The component of the layer velocity across the crests, within `(log N) ^ Crad N ^ ar` of the
node, is at most `C (log N) ^ C ν growth θ_seed N ^ (-2)`. -/
theorem nvl_s_lit3_5_aux_normalX (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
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
    ∃ Nthr C : ℝ, 0 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ d : R2, ‖d‖ ≤ Real.log p.N ^ Crad * p.N ^ ar →
        |inner ℝ ((‖R.xi p.N t‖)⁻¹ • R.xi p.N t) (vLayer Kop Pr p R Nprev χ₀ t d)| ≤
          C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 : ℝ) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, 0, le_rfl, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨Ni, C₁, C₃, e, hC₁0, hinst⟩ := layer_node_census_s_cyl_3_aux_inst g Kop hK Pr β Cg hCg 3
  obtain ⟨Nd, C₃', hD3⟩ := piece_om_envHypRing g Pr β Cg hCg 10
  obtain ⟨Cn, hCn0, en, hnorm⟩ := hnormal 10
  obtain ⟨NP, CP, hP1⟩ := layer_node_census_s_cyl_3_aux_P1sharp g Kop hK Pr β Cg hCg
  obtain ⟨Nr, Cr, hCr0, hgrad⟩ := layer_node_census_s_cyl_3_xL5_r470grad g Pr β Cg hCg
  obtain ⟨Nn, Cn', hCn'0, hnode⟩ := layer_node_census_s_cyl_3_xL5_nodecol g Pr β Cg
  obtain ⟨Nc, hcorr⟩ := corrector_small_N g Pr β Cg hCg 2
  obtain ⟨Cχ, hCχ0, hKχ⟩ := layer_node_census_s_cyl_3_xP5_corr_d g hK χ₀ hχ
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set lmax : ℝ := (2 : ℝ) ^ Mβ with hlmaxd
  have hlmax1 : 1 ≤ lmax := one_le_pow₀ (by norm_num)
  set Kβ : ℝ := (Mβ + 1) * ((2 : ℝ) ^ Mβ + 1) * 2 with hKβ
  have hKβ0 : 0 ≤ Kβ := by positivity
  have hR0 : 0 < g.R₀ := g.R₀_pos
  obtain ⟨Nρ, hNρ⟩ := Layer.polylog_absorb (max 1 (2 / g.R₀)) |Crad| (-ar - 2 * β) (by linarith)
  set E₀ : ℝ := Cg + |Crad| + |C₃| + |C₃'| + Cr + Cn' + |CP| + 1 with hE₀
  have hE₀1 : 1 ≤ E₀ := by
    have := abs_nonneg Crad; have := abs_nonneg C₃; have := abs_nonneg C₃'; have := abs_nonneg CP
    rw [hE₀]; linarith
  set kmax : ℕ := e + en + 12 with hkmaxd
  set Cpk : ℝ := |CP| + 26 * C₁ * |C₃| * lmax ^ 3 + Cn * (Cr + 6 * Cn' + 8 * |C₃'| * lmax) with hCpk
  have hCpkA : 0 ≤ 26 * C₁ * |C₃| * lmax ^ 3 := by positivity
  have hCpkB : 0 ≤ Cn * (Cr + 6 * Cn' + 8 * |C₃'| * lmax) := by positivity
  have hCP0 : 0 ≤ |CP| := abs_nonneg _
  have hCpk0 : 0 ≤ Cpk := by rw [hCpk]; positivity
  set Ctot : ℝ := 96 * 2 ^ kmax * (Kβ * Cpk + Cχ) with hCtot
  have hCtot0 : 0 ≤ Ctot := by rw [hCtot]; positivity
  clear_value Ctot Cpk Kβ kmax E₀ lmax Mβ
  refine ⟨max (max (max Ni Nd) (max NP Nr)) (max (max Nn Nc) Nρ), max Ctot (kmax * E₀),
      le_max_of_le_left hCtot0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA t ht d hd
  simp only [max_le_iff] at hpN
  obtain ⟨⟨⟨hNi, hNd⟩, hNP, hNr⟩, ⟨hNn, hNc⟩, hNρ'⟩ := hpN
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  have hph := hH.phase t ht
  have hxc : g.NodeOK (B.xc t) := hH.wf.node_ok t ht
  have hXs := src_rows_smooth_ring_aux_X R t
  have hγ1 : 1 ≤ p.gammaStar := hph.one_le_γ
  have hCX0 : 0 < K.CX := hph.CX_pos
  have hPC1 : 1 ≤ p.gammaStar + K.CX := by linarith only [hγ1, hCX0]
  have hPC0 : 0 ≤ p.gammaStar + K.CX := by linarith only [hPC1]
  have hGg1 : 1 ≤ p.gauge Cg := by unfold Layer.LayerParams.gauge; exact Real.one_le_rpow hlog hCg
  have hGg0 : 0 ≤ p.gauge Cg := zero_le_one.trans hGg1
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 2 * Real.log p.N ^ E₀ := ⟨_, rfl⟩
  have hLE : ∀ x : ℝ, x ≤ E₀ → Real.log p.N ^ x ≤ Λ := fun x hx ↦ by
    rw [hΛ]
    have h1 : Real.log p.N ^ x ≤ Real.log p.N ^ E₀ := Real.rpow_le_rpow_of_exponent_le hlog hx
    have h2 : 0 ≤ Real.log p.N ^ E₀ := Real.rpow_nonneg hlog0 _
    linarith
  have hΛ1 : 1 ≤ Λ := by
    have h := Real.one_le_rpow hlog (by linarith only [hE₀1] : (0 : ℝ) ≤ E₀)
    rw [hΛ]; linarith
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  have habs0 : 0 ≤ |Crad| ∧ 0 ≤ |C₃| ∧ 0 ≤ |C₃'| ∧ 0 ≤ |CP| :=
    ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _⟩
  have hGΛ : p.gauge Cg ≤ Λ := by
    unfold Layer.LayerParams.gauge; exact hLE Cg
        (by rw [hE₀]; linarith [habs0.1, habs0.2.1, habs0.2.2.1, habs0.2.2.2])
  have hPCΛ : p.gammaStar + K.CX ≤ Λ := by
    have h1 : p.gammaStar + K.CX ≤ 2 * p.gauge Cg := by linarith only [hG.gammaStar, hG.CX]
    have h2 : p.gauge Cg ≤ Real.log p.N ^ E₀ := by
      unfold Layer.LayerParams.gauge
      exact Real.rpow_le_rpow_of_exponent_le hlog
          (by rw [hE₀]; linarith [habs0.1, habs0.2.1, habs0.2.2.1, habs0.2.2.2])
    rw [hΛ]; linarith
  have hLrΛ : Real.log p.N ^ Crad ≤ Λ :=
    (Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self Crad)).trans
      (hLE |Crad| (by rw [hE₀]; linarith [habs0.2.1, habs0.2.2.1, habs0.2.2.2]))
  have hCL3 : C₃ * Real.log p.N ^ C₃ ≤ |C₃| * Λ :=
    (BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (show max C₃ 0 ≤
      |C₃| from max_le (le_abs_self _) (abs_nonneg _)) hlog).trans
      (mul_le_mul_of_nonneg_left
        (hLE |C₃| (by rw [hE₀]; linarith [habs0.1, habs0.2.2.1, habs0.2.2.2])) (abs_nonneg _))
  have hCL3' : C₃' * Real.log p.N ^ C₃' ≤ |C₃'| * Λ :=
    (BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (show max C₃' 0 ≤
      |C₃'| from max_le (le_abs_self _) (abs_nonneg _)) hlog).trans
      (mul_le_mul_of_nonneg_left
        (hLE |C₃'| (by rw [hE₀]; linarith [habs0.1, habs0.2.1, habs0.2.2.2])) (abs_nonneg _))
  have hCLP : CP * Real.log p.N ^ CP ≤ |CP| * Λ :=
    (BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (show max CP 0 ≤
      |CP| from max_le (le_abs_self _) (abs_nonneg _)) hlog).trans
      (mul_le_mul_of_nonneg_left
        (hLE |CP| (by rw [hE₀]; linarith [habs0.1, habs0.2.1, habs0.2.2.1])) (abs_nonneg _))
  have hCLr : Cr * Real.log p.N ^ Cr ≤ Cr * Λ :=
    mul_le_mul_of_nonneg_left
      (hLE Cr (by rw [hE₀]; linarith [habs0.1, habs0.2.1, habs0.2.2.1, habs0.2.2.2])) hCr0
  have hCLn : Cn' * Real.log p.N ^ Cn' ≤ Cn' * Λ :=
    mul_le_mul_of_nonneg_left
      (hLE Cn' (by rw [hE₀]; linarith [habs0.1, habs0.2.1, habs0.2.2.1, habs0.2.2.2])) hCn'0
  have hΛpow : ∀ k : ℕ, k ≤ kmax → Λ ^ k ≤ Λ ^ kmax := fun k hk ↦ pow_le_pow_right₀ hΛ1 hk
  set X : ℝ := B.nu κ p.N * (R.growth t * p.thetaSeed) with hXd
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  have hGT0 : 0 ≤ R.growth t * p.thetaSeed :=
    mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le
  have hX0 : 0 ≤ X := mul_nonneg hnu hGT0
  have hN2 : 0 ≤ p.N ^ (-2 : ℝ) := Real.rpow_nonneg hNpos.le _
  set Y0 : ℝ := X * p.N ^ (-2 : ℝ) with hY0
  have hY00 : 0 ≤ Y0 := mul_nonneg hX0 hN2
  set ρ : ℝ := Real.log p.N ^ Crad * p.N ^ ar with hρd
  have hρ0 : 0 ≤ ρ := mul_nonneg (Real.rpow_nonneg hlog0 _) (Real.rpow_nonneg hNpos.le _)
  have hρΛ : ρ ≤ Λ * p.N ^ ar := mul_le_mul_of_nonneg_right hLrΛ (Real.rpow_nonneg hNpos.le _)
  have har1' : ar + 1 + 2 * p.β ≤ 0 := by rw [hpβ]; exact har1
  have hρsmall : ρ ≤ p.N ^ (-(2 * p.β)) ∧ ρ ≤ g.R₀ / 2 := by
    have ha := hNρ p.N hNρ'
    rw [← hpβ] at ha
    have ha1 : 1 ≤ max 1 (2 / g.R₀) := le_max_left _ _
    have hLr : Real.log p.N ^ Crad ≤ Real.log p.N ^ |Crad| :=
      Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
    have hkey : max 1 (2 / g.R₀) * ρ ≤ p.N ^ (-(2 * p.β)) := by
      calc max 1 (2 / g.R₀) * ρ ≤ max 1 (2 / g.R₀) * (Real.log p.N ^ |Crad| * p.N ^ ar) := by
            rw [hρd]; gcongr
        _ = (max 1 (2 / g.R₀) * Real.log p.N ^ |Crad|) * p.N ^ ar := by ring
        _ ≤ p.N ^ (-ar - 2 * p.β) * p.N ^ ar :=
          mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hNpos.le _)
        _ = p.N ^ (-(2 * p.β)) := by rw [← Real.rpow_add hNpos]; ring_nf
    have hNm1 : p.N ^ (-(2 * p.β)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith only [p.β_pos])
    constructor
    · calc ρ = 1 * ρ := (one_mul _).symm
        _ ≤ max 1 (2 / g.R₀) * ρ := mul_le_mul_of_nonneg_right ha1 hρ0
        _ ≤ _ := hkey
    · have h2 : 2 / g.R₀ * ρ ≤
          1 := ((mul_le_mul_of_nonneg_right (le_max_right _ _) hρ0).trans hkey).trans hNm1
      rw [div_mul_eq_mul_div, div_le_one hR0] at h2
      linarith
  have hργℓ : ρ ≤ p.gammaStar * p.ell := by
    unfold Layer.LayerParams.ell
    calc ρ ≤ p.N ^ (-(2 * p.β)) := hρsmall.1
      _ = 1 * p.N ^ (-(2 * p.β)) := (one_mul _).symm
      _ ≤ p.gammaStar * p.N ^ (-(2 * p.β)) :=
        mul_le_mul_of_nonneg_right hγ1 (Real.rpow_nonneg hNpos.le _)
  have hdρ : ‖d‖ ≤ ρ := hd
  obtain ⟨hgradV, hxi⟩ := layer_node_census_s_cyl_3_xL5_gradV R p.N t
  have hξn : ‖R.xi p.N t‖ = p.N * ‖Layer.gradV (R.X t) 0‖ := by
    rw [← hxi, norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
  have hξpos : 0 < ‖R.xi p.N t‖ := by
    rw [hξn, hgradV]
    have := (hH.stretch t ht).1
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    exact mul_pos hNpos (by linarith)
  set cξ : ℝ := (‖R.xi p.N t‖)⁻¹ with hcξ
  have hunit : ‖cξ • (p.N • Layer.gradV (R.X t) 0)‖ = 1 := by
    rw [hxi, hcξ]; exact norm_smul_inv_norm (norm_pos_iff.mp hξpos)
  have hcN : cξ * (p.N * ‖Layer.gradV (R.X t) 0‖) = 1 := by
    rw [hcξ, ← hξn]; exact inv_mul_cancel₀ (ne_of_gt hξpos)
  set PK : ℕ → ℕ × Fin 2 → R2 → R2 := fun j lq ↦
    KN Kop (B.xc t) (Layer.packet p.N lq.1 (R.X t) (Analysis.slotPhase lq.2)
      ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t)) with hPK
  set sj : ℕ → Finset (ℕ × Fin 2) := fun j ↦
    Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)) with hsj
  have hadm : ∀ j l q, Ring3D.AdmSrc g.r₀ (fun y ↦
      Layer.packet p.N l (R.X t) (Analysis.slotPhase q) ((piece Pr p R Nprev (j + 1)).om.g l q t)
        (y - B.xc t)) := by
    intro j l q
    obtain ⟨he, hs, hℓ⟩ := layer_node_census_s_cyl_3_xL5_env Pr p R K Nprev Cg hH t ht (j + 1)
        (Nat.succ_pos j) l q
    exact (layer_node_census_s_cyl_3_xL5_packet_adm g (B.xc t) hxc hXs he hs hℓ p.N l _).2.2
  have hUfun : vLayer Kop Pr p R Nprev χ₀ t d = (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, PK j lq d) +
      corrCoeffN Pr p R Nprev t • KN Kop (B.xc t) χ₀ d := by
    rw [layer_node_census_s_cyl_3_xL5_decomp g Kop hK Pr χ₀ hχ p R K Nprev Cg hH t ht]
    simp only [hPK, hsj]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_product]
  have hhess : hessSize (R.X t) ≤ 4 * (p.gammaStar + K.CX) :=
    (layer_node_census_s_cyl_3_xL5_hess g (R.X t) p.M p.gammaStar K.CX _ hph hXs).trans
      (by linarith only [hγ1])
  have hhessΛ : hessSize (R.X t) ≤ 4 * Λ := hhess.trans (by linarith only [hPCΛ])
  have hhess0 : 0 ≤ hessSize (R.X t) := by unfold hessSize; positivity
  have hr0G : g.r₀⁻¹ ≤ p.gauge Cg := hH.r0_gauge.2
  have hr00 : 0 ≤ g.r₀⁻¹ := inv_nonneg.mpr g.r₀_pos.le
  have hPk0 : 0 ≤ Cpk * Λ ^ kmax * Y0 := mul_nonneg (mul_nonneg hCpk0 (pow_nonneg hΛ0 _)) hY00
  have hpk : ∀ j ∈ Finset.range p.M, ∀ lq ∈ sj j,
      |inner ℝ (cξ • (p.N • Layer.gradV (R.X t) 0)) (PK j lq d)| ≤ Cpk * Λ ^ kmax * Y0 := by
    intro j hj lq hlq
    have hjM : j + 1 ≤ p.M := by have := Finset.mem_range.1 hj; omega
    have hpos : 1 ≤ j + 1 := Nat.succ_pos j
    obtain ⟨-, hLb, -, -, -, hz0, -⟩ := piece_bands_ring Pr p R Nprev (j + 1) hpos
    have hl : (lq.1 : ℝ) ≤ lmax := by
      have h1 : lq.1 < (piece Pr p R Nprev (j + 1)).om.L + 1 := by
        have := (Finset.mem_product.1 (by simpa only [hsj] using hlq)).1
        exact Finset.mem_range.1 this
      have h2 : (piece Pr p R Nprev (j + 1)).om.L ≤ 2 ^ Mβ :=
        hLb.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [hlmaxd]; exact_mod_cast (by omega : lq.1 ≤ 2 ^ Mβ)
    have hfinal0 : 0 ≤ Cpk * Λ ^ kmax * Y0 := hPk0
    rcases Nat.eq_zero_or_pos lq.1 with hl0 | hlpos
    · have hzero : PK j lq d = 0 := by
        simp only [hPK]
        have hge : (piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t = fun _ ↦ 0 := by
          rw [hl0]; exact hz0 lq.2 t
        rw [hge, layer_node_census_s_cyl_3_xL5_packet_zero,
            layer_node_census_s_cyl_3_xL5_KN_zero hK]
      rw [hzero, inner_zero_right, abs_zero]; exact hfinal0
    have hJ := hinst p hpβ hNi R K Nprev hH hA (j + 1) hpos hjM t ht lq.1 lq.2 hlpos ρ hρ0 hργℓ
    have hdiff : ∀ y : R2, ‖y‖ ≤ ρ → DifferentiableAt ℝ (KN Kop (B.xc t)
        (Layer.packet p.N lq.1 (R.X t) (Analysis.slotPhase lq.2)
          ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t))) y :=
      fun y hy ↦ layer_node_census_s_cyl_3_xL5_KN_diffAt g hK (B.xc t) hxc (hadm j lq.1 lq.2) y
        (hy.trans hρsmall.2)
    have hB0 : 0 ≤ C₁ * (p.gammaStar + K.CX) ^ e *
        (B.nu κ p.N * lq.1 * (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) t)) := by
      have h := hJ.scal 0 (by simp only [norm_zero]; exact hρ0) 0 (by omega)
      rw [pow_zero, mul_one] at h
      exact (norm_nonneg _).trans h
    have hNl0 : 0 ≤ p.N * lq.1 := by positivity
    obtain ⟨hε0, -⟩ := layer_node_census_s_cyl_3_xL5_epsK (β := p.β)
        (G := p.gauge Cg) hN1 hGg1 hlpos
    have hes : envScale p R (j + 1) t ≤ R.growth t * p.thetaSeed := by
      unfold envScale
      refine mul_le_of_le_one_right hGT0 (Real.rpow_le_one_of_one_le_of_nonpos hN1 ?_)
      have : (0 : ℝ) ≤ (((j + 1 : ℕ) : ℝ) - 1) := by
        push_cast; linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      exact neg_nonpos.mpr (mul_nonneg p.β_pos.le this)
    have hes0 : 0 ≤ envScale p R (j + 1) t := by
      unfold envScale; exact mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)
    have hGTfac : ∀ (Cx : ℝ), Cx * Real.log p.N ^ Cx ≤ |Cx| * Λ →
        B.nu κ p.N * lq.1 * (Cx * Real.log p.N ^ Cx * envScale p R (j + 1) t) ≤
          X * lq.1 * (|Cx| * Λ) := by
      intro Cx hCx
      have hcl : Cx * Real.log p.N ^ Cx * envScale p R (j + 1) t ≤
          |Cx| * Λ * (R.growth t * p.thetaSeed) := by
        have hnn : 0 ≤ |Cx| * Λ * (R.growth t * p.thetaSeed) :=
          mul_nonneg (mul_nonneg (abs_nonneg _) hΛ0) hGT0
        rcases le_or_gt 0 (Cx * Real.log p.N ^ Cx) with _ | hc
        · exact mul_le_mul hCx hes hes0 (mul_nonneg (abs_nonneg _) hΛ0)
        · exact (mul_nonpos_of_nonpos_of_nonneg hc.le hes0).trans hnn
      calc B.nu κ p.N * lq.1 * (Cx * Real.log p.N ^ Cx * envScale p R (j + 1) t)
          ≤ B.nu κ p.N * lq.1 * (|Cx| * Λ * (R.growth t * p.thetaSeed)) :=
            mul_le_mul_of_nonneg_left hcl (mul_nonneg hnu (Nat.cast_nonneg _))
        _ = X * lq.1 * (|Cx| * Λ) := by rw [hXd]; ring
    have hBm : C₁ * (p.gammaStar + K.CX) ^ e *
        (B.nu κ p.N * lq.1 * (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) t))
        ≤ C₁ * Λ ^ e * (X * lmax * (|C₃| * Λ)) := by
      have h1 : C₁ * (p.gammaStar + K.CX) ^ e ≤ C₁ * Λ ^ e :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPC0 hPCΛ e) hC₁0
      rcases le_or_gt 0 (B.nu κ p.N * lq.1 *
          (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) t)) with hG0 | hG0
      · have h2 : B.nu κ p.N * lq.1 * (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) t) ≤
            X * lmax * (|C₃| * Λ) :=
          (hGTfac C₃ hCL3).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hl hX0) (by positivity))
        exact mul_le_mul h1 h2 hG0 (by positivity)
      · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hC₁0 (pow_nonneg hPC0 _)) hG0.le).trans
            (by positivity)
    have hdisp := layer_node_census_s_cyl_3_xL5_disp_arith (l := lq.1) hN1 p.β_pos p.β_le hGg1 hΛ1
        hΛ1 hB0 hBm hlpos hl
      (norm_nonneg d) hdρ har2 hρΛ hhess0 hhessΛ hr00 hr0G
    have hG4Λ : p.gauge Cg ^ 4 ≤ Λ ^ 4 := pow_le_pow_left₀ hGg0 hGΛ 4
    have hdispb : 26 * (C₁ * Λ ^ e * (X * lmax * (|C₃| * Λ))) * Λ * p.gauge Cg ^ 4 * lmax ^ 2 * Λ ^
        2 * p.N ^ (-2 : ℝ)
        ≤ (26 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * Y0 := by
      have h1 : Λ ^ e * Λ * Λ * Λ ^ 4 * Λ ^ 2 ≤ Λ ^ kmax := by
        calc Λ ^ e * Λ * Λ * Λ ^ 4 * Λ ^ 2 = Λ ^ (e + 8) := by ring
          _ ≤ Λ ^ kmax := hΛpow _ (by rw [hkmaxd]; omega)
      have h2 : Λ ^ e * Λ * Λ * p.gauge Cg ^ 4 * Λ ^ 2 ≤ Λ ^ e * Λ * Λ * Λ ^ 4 * Λ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG4Λ (by positivity)) (by positivity)
      calc 26 * (C₁ * Λ ^ e * (X * lmax * (|C₃| * Λ))) * Λ * p.gauge Cg ^ 4 * lmax ^ 2 * Λ ^
            2 * p.N ^ (-2 : ℝ)
          = (26 * C₁ * |C₃| * lmax ^ 3) * (Λ ^ e * Λ * Λ * p.gauge Cg ^ 4 * Λ ^ 2) * Y0 := by
            rw [hY0]; ring
        _ ≤ (26 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * Y0 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h2.trans h1) hCpkA) hY00
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      by_cases hq : lq = (1, (0 : Fin 2))
      · have hPKeq : PK 0 lq = KN Kop (B.xc t)
            (Layer.packet p.N 1 (R.X t) (Analysis.slotPhase 0)
              ((piece Pr p R Nprev 1).om.g 1 0 t)) := by
          cas
        have hV0 : |inner ℝ (cξ • (p.N • Layer.gradV (R.X t) 0)) (KN Kop (B.xc t)
            (Layer.packet p.N lq.1 (R.X t) (Analysis.slotPhase lq.2)
              ((piece Pr p R Nprev (0 + 1)).om.g lq.1 lq.2 t)) 0)| ≤
            CP * Real.log p.N ^ CP * X * p.N ^ (-2 : ℝ) := by
          have h1 := layer_node_census_s_cyl_3_xL5_inner_le (le_of_eq hunit) (KN Kop (B.xc t)
            (Layer.packet p.N lq.1 (R.X t) (Analysis.slotPhase lq.2)
              ((piece Pr p R Nprev (0 + 1)).om.g lq.1 lq.2 t)) 0)
          refine h1.trans ?_
          have h2 := hP1 p hpβ hNP R K Nprev hH hA t ht
          rw [hq]; simpa [hXd] using h2
        have hmain := layer_node_census_s_cyl_3_aux_packet_normal2 hJ (by norm_num) hρ0 hB0 hNl0 hε0
            cξ _ hdiff hV0 d hdρ
        rw [hunit, one_mul] at hmain
        refine hmain.trans ?_
        have hV0b : CP * Real.log p.N ^ CP * X * p.N ^ (-2 : ℝ) ≤ |CP| * Λ ^ kmax * Y0 := by
          calc CP * Real.log p.N ^ CP * X * p.N ^ (-2 : ℝ) =
                (CP * Real.log p.N ^ CP) * Y0 := by rw [hY0]; ring
            _ ≤ (|CP| * Λ) * Y0 := mul_le_mul_of_nonneg_right hCLP hY00
            _ = |CP| * Λ ^ 1 * Y0 := by rw [pow_one]
            _ ≤ |CP| * Λ ^ kmax * Y0 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hΛpow 1 (by rw [hkmaxd]; omega)) (abs_nonneg _)) hY00
        have hsum : |CP| * Λ ^ kmax * Y0 + (26 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * Y0 ≤
            Cpk * Λ ^ kmax * Y0 := by
          rw [← add_mul, ← add_mul]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hΛ0 _)) hY00
          rw [hCpk]; linarith only [hCpkB]
        linarith only [hdisp, hdispb, hV0b, hsum]
      · have hne : (lq.1, lq.2) ≠ (1, (0 : Fin 2)) := by omega
        have hge : (piece Pr p R Nprev (0 + 1)).om.g lq.1 lq.2 t = fun _ ↦ 0 :=
          funext fun y ↦
            (layer_node_census_s_cyl_3_xL5_main_coef Pr p R Nprev t y).2.1 lq.1 lq.2 hne
        have hzero : PK 0 lq d = 0 := by
          simp only [hPK]
          rw [hge, layer_node_census_s_cyl_3_xL5_packet_zero,
              layer_node_census_s_cyl_3_xL5_KN_zero hK]
        rw [hzero, inner_zero_right, abs_zero]; exact hfinal0
    · have hE := hD3 p hpβ hNd R K Nprev hH hA (j + 1) hpos hjM t ht lq.1 lq.2 hlpos
      have hnm := hnorm (B.xc t) hxc (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hph
          p.N hN1 lq.1 hlpos
        _ _ _ hE 3 (by norm_num) (Analysis.slotPhase lq.2)
      set gj : R2 → ℝ := (piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t with hgj
      have hgradb := hgrad p hpβ hNr R K Nprev hH hA t ht (j + 1) (by omega) hjM lq.1 lq.2
      have hg0b := hnode p hpβ hNn R K Nprev hH hA t ht (j + 1) (by omega) hjM lq.1 lq.2
      rw [← hgj] at hgradb hg0b
      have hA1 : ‖fderiv ℝ gj 0‖ ≤ X * lq.1 * (Cr * Λ) := by
        refine hgradb.trans ?_
        calc B.nu κ p.N * lq.1 * (Cr * Real.log p.N ^ Cr * (R.growth t * p.thetaSeed))
            = X * lq.1 * (Cr * Real.log p.N ^ Cr) := by rw [hXd]; ring
          _ ≤ X * lq.1 * (Cr * Λ) := mul_le_mul_of_nonneg_left hCLr (by positivity)
      have hA2 : |gj 0| ≤ X * lq.1 * (Cn' * Λ) * p.N ^ (-1 + p.β) := by
        refine hg0b.trans ?_
        calc B.nu κ p.N * lq.1 * (Cn' * Real.log p.N ^ Cn' *
            (R.growth t * p.thetaSeed) * p.N ^ (-1 + p.β))
            = X * lq.1 * (Cn' * Real.log p.N ^ Cn') * p.N ^ (-1 + p.β) := by rw [hXd]; ring
          _ ≤ X * lq.1 * (Cn' * Λ) * p.N ^ (-1 + p.β) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCLn (by positivity))
                (Real.rpow_nonneg hNpos.le _)
      have hA3 : B.nu κ p.N * lq.1 * (C₃' * Real.log p.N ^ C₃' * envScale p R (j + 1) t) ≤
          X * lq.1 * (|C₃'| * Λ) :=
        hGTfac C₃' hCL3'
      have hbr := layer_node_census_s_cyl_3_xL5_v0_arith (l := lq.1) hN1 p.β_pos p.β_le hGg1
          hΛ1 hX0 hlpos hl
        (by positivity : 0 ≤ Cr * Λ) (by positivity : 0 ≤ Cn' * Λ) (by positivity : 0 ≤ |C₃'| * Λ)
        hA1 hA2 hA3 hhess0 hhessΛ hr00 hr0G
      have hV0 : |inner ℝ (cξ • (p.N • Layer.gradV (R.X t) 0)) (KN Kop (B.xc t)
          (Layer.packet p.N lq.1 (R.X t) (Analysis.slotPhase lq.2) gj) 0)| ≤
          Cn * (p.gammaStar + K.CX) ^ en *
            ((Cr * Λ + 6 * (Cn' * Λ) + 8 * (|C₃'| * Λ) * lmax) * Λ * p.gauge Cg ^ 4 * Y0) := by
        rw [real_inner_smul_left, real_inner_smul_left, abs_mul, abs_mul,
            abs_of_pos (inv_pos.mpr hξpos),
          abs_of_pos hNpos]
        have h1 := mul_le_mul_of_nonneg_left (hnm.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hbr (mul_nonneg hCn0 (pow_nonneg hPC0 _))) (norm_nonneg _)))
          (mul_nonneg (inv_nonneg.mpr hξpos.le) hNpos.le)
        calc cξ * (p.N * |inner ℝ (Layer.gradV (R.X t) 0)
            (KN Kop (B.xc t) (Layer.packet p.N lq.1 (R.X t) (Analysis.slotPhase lq.2) gj) 0)|)
            = (cξ * p.N) * |inner ℝ (Layer.gradV (R.X t) 0)
              (KN Kop (B.xc t) (Layer.packet p.N lq.1 (R.X t)
                (Analysis.slotPhase lq.2) gj) 0)| := by ring
          _ ≤ (cξ * p.N) * (‖Layer.gradV (R.X t) 0‖ * (Cn * (p.gammaStar + K.CX) ^ en *
                ((Cr * Λ + 6 * (Cn' * Λ) + 8 * (|C₃'| * Λ) * lmax) * Λ * p.gauge Cg ^ 4 *
                  (X * p.N ^ (-2 : ℝ))))) := h1
          _ = (cξ * (p.N * ‖Layer.gradV (R.X t) 0‖)) * (Cn * (p.gammaStar + K.CX) ^ en *
                ((Cr * Λ + 6 * (Cn' * Λ) + 8 * (|C₃'| * Λ) * lmax) *
                  Λ * p.gauge Cg ^ 4 * Y0)) := by rw [hY0]; ring
          _ = _ := by rw [hcN, one_mul]
      have hmain := layer_node_census_s_cyl_3_aux_packet_normal2 hJ (by norm_num) hρ0 hB0 hNl0 hε0
          cξ _ hdiff hV0 d hdρ
      rw [hunit, one_mul] at hmain
      have hPKeq : PK j lq = KN Kop (B.xc t)
          (Layer.packet p.N lq.1 (R.X t) (Analysis.slotPhase lq.2) gj) := by
        rfl
      rw [hPKeq]
      refine hmain.trans ?_
      have hV0b : Cn * (p.gammaStar + K.CX) ^ en *
          ((Cr * Λ + 6 * (Cn' * Λ) + 8 * (|C₃'| * Λ) * lmax) * Λ * p.gauge Cg ^ 4 * Y0)
          ≤ (Cn * (Cr + 6 * Cn' + 8 * |C₃'| * lmax)) * Λ ^ kmax * Y0 := by
        have h1 : (p.gammaStar + K.CX) ^ en ≤ Λ ^ en := pow_le_pow_left₀ hPC0 hPCΛ en
        have h2 : Λ ^ en * Λ * Λ * Λ ^ 4 ≤ Λ ^ kmax := by
          calc Λ ^ en * Λ * Λ * Λ ^ 4 = Λ ^ (en + 6) := by ring
            _ ≤ Λ ^ kmax := hΛpow _ (by rw [hkmaxd]; omega)
        have hid : Cn * (p.gammaStar + K.CX) ^ en *
            ((Cr * Λ + 6 * (Cn' * Λ) + 8 * (|C₃'| * Λ) * lmax) * Λ * p.gauge Cg ^ 4 * Y0)
            = (Cn * (Cr + 6 * Cn' + 8 * |C₃'| * lmax)) *
              ((p.gammaStar + K.CX) ^ en * Λ * Λ * p.gauge Cg ^ 4) * Y0 := by ring
        rw [hid]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCpkB) hY00
        calc (p.gammaStar + K.CX) ^ en * Λ * Λ * p.gauge Cg ^ 4 ≤ Λ ^ en * Λ * Λ * Λ ^ 4 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hΛ0) hΛ0) hG4Λ
                (pow_nonneg hGg0 _) (by positivity)
          _ ≤ Λ ^ kmax := h2
      have hsum : (Cn * (Cr + 6 * Cn' + 8 * |C₃'| * lmax)) * Λ ^ kmax * Y0 +
          (26 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * Y0
          ≤ Cpk * Λ ^ kmax * Y0 := by
        rw [← add_mul, ← add_mul]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hΛ0 _)) hY00
        rw [hCpk]; linarith only [hCP0]
      linarith only [hdisp, hdispb, hV0b, hsum]
  have hsumS : |inner ℝ (cξ • (p.N • Layer.gradV (R.X t) 0)) (∑ j ∈ Finset.range p.M,
      ∑ lq ∈ sj j, PK j lq d)| ≤
      Kβ * Cpk * Λ ^ kmax * Y0 := by
    refine (layer_node_census_s_cyl_3_xL5_inner_sum _ _ _).trans ?_
    have hper : ∀ j ∈ Finset.range p.M,
        |inner ℝ (cξ • (p.N • Layer.gradV (R.X t) 0)) (∑ lq ∈ sj j, PK j lq d)| ≤
        ((2 : ℝ) ^ Mβ + 1) * 2 * (Cpk * Λ ^ kmax * Y0) := by
      intro j hj
      refine (layer_node_census_s_cyl_3_xL5_inner_sum _ _ _).trans ?_
      have hjM : j + 1 ≤ p.M := by have := Finset.mem_range.1 hj; omega
      have hcard : ((sj j).card : ℝ) ≤ (2 ^ Mβ + 1) * 2 := by
        obtain ⟨-, hLb, -⟩ := piece_bands_ring Pr p R Nprev (j + 1) (by omega)
        simp only [hsj]
        rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
        have : (piece Pr p R Nprev (j + 1)).om.L + 1 ≤ 2 ^ Mβ + 1 := by
          have := hLb.trans (Nat.pow_le_pow_right (by norm_num) (by omega : j + 1 ≤ Mβ)); omega
        exact_mod_cast Nat.mul_le_mul_right 2 this
      calc ∑ lq ∈ sj j, |inner ℝ (cξ • (p.N • Layer.gradV (R.X t) 0)) (PK j lq d)| ≤ ∑ _ ∈ sj j,
            Cpk * Λ ^ kmax * Y0 :=
            Finset.sum_le_sum (hpk j hj)
        _ = (sj j).card * (Cpk * Λ ^ kmax * Y0) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ Mβ + 1) * 2 * (Cpk * Λ ^ kmax * Y0) := mul_le_mul_of_nonneg_right hcard hPk0
    have hcount : ((Finset.range p.M).card : ℝ) ≤ Mβ + 1 := by cas
    calc ∑ j ∈ Finset.range p.M,
          |inner ℝ (cξ • (p.N • Layer.gradV (R.X t) 0)) (∑ lq ∈ sj j, PK j lq d)|
        ≤ ∑ j ∈ Finset.range p.M, ((2 : ℝ) ^ Mβ + 1) * 2 * (Cpk * Λ ^ kmax * Y0) :=
          Finset.sum_le_sum hper
      _ = (Finset.range p.M).card * (((2 : ℝ) ^ Mβ + 1) * 2 * (Cpk * Λ ^ kmax * Y0)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Mβ + 1) * (((2 : ℝ) ^ Mβ + 1) * 2 * (Cpk * Λ ^ kmax * Y0)) :=
          mul_le_mul_of_nonneg_right hcount (mul_nonneg (by positivity) hPk0)
      _ = ((Mβ + 1) * ((2 : ℝ) ^ Mβ + 1) * 2) * (Cpk * Λ ^ kmax * Y0) := by ring
      _ = Kβ * Cpk * Λ ^ kmax * Y0 := by rw [← hKβ]; ring
  have hcχ : |inner ℝ (cξ • (p.N • Layer.gradV (R.X t) 0))
      (corrCoeffN Pr p R Nprev t • KN Kop (B.xc t) χ₀ d)| ≤
      Cχ * Λ ^ kmax * Y0 := by
    refine (layer_node_census_s_cyl_3_xL5_inner_le (le_of_eq hunit) _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hc := (hcorr p hpβ hNc R K Nprev hH hA t ht).1
    have hk := hKχ (B.xc t) hxc d (hdρ.trans hρsmall.2)
    have h22 : p.N ^ (-((2 : ℕ) : ℝ)) = p.N ^ (-2 : ℝ) := by norm_num
    rw [h22] at hc
    calc |corrCoeffN Pr p R Nprev t| * ‖KN Kop (B.xc t) χ₀ d‖ ≤
          (B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-2 : ℝ)) * Cχ :=
          mul_le_mul hc hk (norm_nonneg _) (by positivity)
      _ = Cχ * Λ ^ 0 * Y0 := by rw [hY0, hXd, pow_zero]; ring
      _ ≤ Cχ * Λ ^ kmax * Y0 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hΛpow 0 (Nat.zero_le _)) hCχ0) hY00
  rw [← hxi, hUfun, inner_add_right]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add hsumS hcχ).trans ?_
  have hΛk : Λ ^ kmax = 2 ^ kmax * Real.log p.N ^ ((kmax : ℝ) * E₀) := by
    rw [hΛ, mul_pow, Layer.rpow_pow_eq_rpow_nat_mul hlog]
  set C : ℝ := max Ctot (kmax * E₀)
  have hlgC : Real.log p.N ^ ((kmax : ℝ) * E₀) ≤ Real.log p.N ^ C :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _)
  have hlg0 : 0 ≤ Real.log p.N ^ ((kmax : ℝ) * E₀) := Real.rpow_nonneg hlog0 _
  have hC96 : (Kβ * Cpk + Cχ) * 2 ^ kmax ≤ Ctot := by linarith
  calc Kβ * Cpk * Λ ^ kmax * Y0 + Cχ * Λ ^ kmax * Y0 = ((Kβ * Cpk + Cχ) * 2 ^ kmax) * Real.log p.N ^
        ((kmax : ℝ) * E₀) * Y0 := by
        rw [hΛk]; ring
    _ ≤ C * Real.log p.N ^ C * Y0 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hC96.trans (le_max_left _ _)) hlgC hlg0
            ((hCtot0).trans (le_max_left _ _))) hY00
    _ = C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 : ℝ) := by
      rw [hY0, hXd]; ring

/-- The vorticity amplitude satisfies `|Ω| ≤ CR' ν growth θ_seed`. -/
private theorem nvl_s_lit3_5_aux_omega {g : RingGeom} {κ : ℝ} {B : NodeBackground g}
    (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hH : RecipeHyp p R K Nprev Cg) :
    ∀ u ∈ Icc B.tIn B.τ, |R.Omega p.N (ramp Pr B Nprev) p.thetaSeed u| ≤
      K.CR' * (B.nu κ p.N * (R.growth u * p.thetaSeed)) := by
  intro u hu
  have hNpos : 0 < p.N := p.N_pos
  have hnu : 0 ≤ B.nu κ p.N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hth : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hw := Layer.wb_mem_Icc Pr (Nprev * (u - B.tIn))
  have hW := hH.abs_whatD_le u hu
  unfold NodeRecipeKin.Omega
  rw [abs_mul, abs_of_nonneg hnu, abs_mul, abs_mul, abs_of_nonneg hth]
  have hr : |ramp Pr B Nprev u| ≤ 1 := by
    unfold ramp BoussinesqBlowup.Layer.ramp; rw [abs_of_nonneg hw.1]; exact hw.2
  calc B.nu κ p.N * (|ramp Pr B Nprev u| * p.thetaSeed * |R.whatD u|)
      ≤ B.nu κ p.N * (1 * p.thetaSeed * (K.CR' * R.growth u)) := by
        apply mul_le_mul_of_nonneg_left _ hnu
        exact mul_le_mul (mul_le_mul_of_nonneg_right hr hth) hW (abs_nonneg _) (by positivity)
    _ = K.CR' * (B.nu κ p.N * (R.growth u * p.thetaSeed)) := by ring

/-- First-order Taylor bound for the recentred packet velocity at offsets `|δ| ≤ d`, from the
displaced site jets. -/
private theorem nvl_s_lit3_5_aux_pk_taylor {rg : RingGeom} {Kop : (R2 → ℝ) → R2 → R2} {xc : R2}
    {X : R2 → ℝ} {N : ℝ} {l : ℕ} {ϑ : ℝ} {g : R2 → ℝ} {lam B Bθ εK d : ℝ} {nω nv : ℕ}
    (hJ : DisplacedSiteJets rg Kop xc X N l ϑ g lam B Bθ εK d nω nv) (hnv : 2 ≤ nv) (hd : 0 ≤ d)
    (hB : 0 ≤ B) (hNl : 0 ≤ N * l) (hε : 0 ≤ εK)
    (hdiff : ∀ y : R2, ‖y‖ ≤ d → DifferentiableAt ℝ (KN Kop xc (Layer.packet N l X ϑ g)) y) :
    ∀ δ : R2, ‖δ‖ ≤ d →
      ‖KN Kop xc (Layer.packet N l X ϑ g) δ - KN Kop xc (Layer.packet N l X ϑ g) 0 -
          fderiv ℝ (KN Kop xc (Layer.packet N l X ϑ g)) 0 δ‖ ≤
            2 * (B * ((N * l) + (2 * N * l) ^ 2 * εK) * d * ‖δ‖) := by
  intro δ hδ
  set u := KN Kop xc (Layer.packet N l X ϑ g)
  have hδ0 : ‖(0 : R2)‖ ≤ d := by simp only [norm_zero]; exact hd
  have hdiffi : ∀ i : Fin 2, ∀ y : R2, ‖y‖ ≤ d → DifferentiableAt ℝ (fun x ↦ u x i) y :=
    fun i y hy ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y (hdiff y hy).hasFDerivAt).differentiableAt
  have hcomp : ∀ i : Fin 2, (fderiv ℝ u 0 δ) i = fderiv ℝ (fun x ↦ u x i) 0 δ := by
    intro i
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp 0 (hdiff 0 hδ0).hasFDerivAt).fderiv
    have : (fun x ↦ u x i) = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ u := by funext x; rfl
    rw [this, h]; rfl
  have hci : ∀ i : Fin 2, |(u δ - u 0 - fderiv ℝ u 0 δ) i| ≤
      B * ((N * l) + (2 * N * l) ^ 2 * εK) * d * ‖δ‖ := by
    intro i
    have h := layer_node_census_s_cyl_3_aux_packet_taylor hJ hnv hd hB hNl hε i (hdiffi i) δ hδ
    have : (u δ - u 0 - fderiv ℝ u 0 δ) i = u δ i - u 0 i - fderiv ℝ (fun x ↦ u x i) 0 δ := by cas
    rw [this]; exact h
  calc ‖u δ - u 0 - fderiv ℝ u 0 δ‖ ≤ |(u δ - u 0 - fderiv ℝ u 0 δ) 0| +
        |(u δ - u 0 - fderiv ℝ u 0 δ) 1| :=
        BoussinesqBlowup.norm_le_abs_add_abs _
    _ ≤ _ := add_le_add (hci 0) (hci 1)
    _ = 2 * (B * ((N * l) + (2 * N * l) ^ 2 * εK) * d * ‖δ‖) := by ring

/-- First-order Taylor bound `2 Cχ |δ|` for the bump velocity at offsets within `R₀ / 2`, uniformly
over admissible nodes. -/
private theorem nvl_s_lit3_5_aux_corr_taylor (g : RingGeom) {Kop : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ xc : R2, g.NodeOK xc → ∀ δ : R2, ‖δ‖ ≤ g.R₀ / 2 →
      ‖KN Kop xc χ₀ δ - KN Kop xc χ₀ 0 - fderiv ℝ (KN Kop xc χ₀) 0 δ‖ ≤ 2 * Cχ * ‖δ‖ := by
  obtain ⟨Cχ, hCχ0, hC⟩ := nrs_s_lit3_5_aux_corrvel_at g hK χ₀ hχ
  refine ⟨Cχ, hCχ0, fun xc hxc δ hδ ↦ ?_⟩
  have hadm := admSrc_comp_sub_node g xc hxc hχ.smooth
      (hχ.supp.trans Metric.ball_subset_closedBall)
  have hmv : ‖KN Kop xc χ₀ δ - KN Kop xc χ₀ 0‖ ≤ Cχ * ‖δ - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (s := Metric.closedBall (0 : R2) (g.R₀ / 2))
      (fun y hy ↦ layer_node_census_s_cyl_3_xL5_KN_diffAt g hK xc hxc hadm y (by simpa using hy))
      (fun y hy ↦ hC xc hxc y (by simpa using hy)) (convex_closedBall _ _)
        (by simp; linarith [g.R₀_pos]) (by simpa using hδ)
  rw [sub_zero] at hmv
  have h2 : ‖fderiv ℝ (KN Kop xc χ₀) 0 δ‖ ≤ Cχ * ‖δ‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC xc hxc 0 (by simp; linarith [g.R₀_pos])) (norm_nonneg _))
  calc ‖KN Kop xc χ₀ δ - KN Kop xc χ₀ 0 - fderiv ℝ (KN Kop xc χ₀) 0 δ‖
      ≤ ‖KN Kop xc χ₀ δ - KN Kop xc χ₀ 0‖ + ‖fderiv ℝ (KN Kop xc χ₀) 0 δ‖ := norm_sub_le _ _
    _ ≤ Cχ * ‖δ‖ + Cχ * ‖δ‖ := add_le_add hmv h2
    _ = 2 * Cχ * ‖δ‖ := by ring

set_option maxHeartbeats 800000 in
-- 246010 heartbeats: 30 `positivity`, 19 `linarith`, 11 `omega`; 425-line proof, 14-line statement
/-- Near the node the layer velocity is its node value minus the shear `Ω shear(ξ) d` up to
`C (log N) ^ C ν growth θ_seed (N ^ (-2β) |d| + N |d|²)`. -/
private theorem nvl_s_lit3_5_aux_struct (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ u ∈ Icc B.tIn B.τ,
        |R.Omega p.N (ramp Pr B Nprev) p.thetaSeed u| ≤
            C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth u * p.thetaSeed)) ∧
        ∀ d : R2, ‖d‖ ≤ p.N ^ (-2 + 9 / 4 * p.β) →
          ‖vLayer Kop Pr p R Nprev χ₀ u d - vLayer Kop Pr p R Nprev χ₀ u 0 +
              R.Omega p.N (ramp Pr B Nprev) p.thetaSeed u • Layer.shearCLM (R.xi p.N u) d‖ ≤
            C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth u * p.thetaSeed)) *
              (p.N ^ (-(2 * p.β)) * ‖d‖ + p.N * ‖d‖ ^ 2) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, 0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨N0, Ca, ea, hCa0, hcore⟩ := ivsh_s_lit3_5_aux_core g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨Ni, C₁, C₃, e, hC₁0, hinst⟩ := layer_node_census_s_cyl_3_aux_inst g Kop hK Pr β Cg hCg 3
  obtain ⟨Nc, hcorr⟩ := corrector_small_N g Pr β Cg hCg 2
  obtain ⟨Cχ, hCχ0, hKχ⟩ := nvl_s_lit3_5_aux_corr_taylor g hK χ₀ hχ
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set lmax : ℝ := (2 : ℝ) ^ Mβ with hlmaxd
  have hlmax1 : 1 ≤ lmax := one_le_pow₀ (by norm_num)
  set Kβ : ℝ := (Mβ + 1) * ((2 : ℝ) ^ Mβ + 1) * 2 with hKβ
  have hKβ0 : 0 ≤ Kβ := by positivity
  have hR0 : 0 < g.R₀ := g.R₀_pos
  obtain ⟨Nρ, hNρ⟩ := Layer.polylog_absorb (2 / g.R₀) 0 (2 * β) (by linarith)
  set E₀ : ℝ := Cg + |C₃| + Ca + ea * Cg + 1 with hE₀
  have hE₀1 : 1 ≤ E₀ := by
    have := abs_nonneg C₃; rw [hE₀]; nlinarith [hCa0, hCg, (Nat.cast_nonneg ea : (0 : ℝ) ≤ ea)]
  set kmax : ℕ := e + ea + 8 with hkmaxd
  have hCdA : 0 ≤ 18 * C₁ * |C₃| * lmax ^ 3 := by positivity
  set Ctay : ℝ := Kβ * (18 * C₁ * |C₃| * lmax ^ 3) with hCtay
  have hCtay0 : 0 ≤ Ctay := by rw [hCtay]; positivity
  set Clin : ℝ := Ca * 2 ^ ea + 2 * Cχ with hClin
  have hClin0 : 0 ≤ Clin := by rw [hClin]; positivity
  set Cfin : ℝ := max (max (2 ^ kmax * (Ctay + Clin)) |Cg|) (kmax * E₀) with hCfin
  clear_value Cfin Clin Ctay kmax E₀ Kβ lmax Mβ
  refine ⟨max (max N0 Ni) (max Nc Nρ), Cfin, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA u hu
  simp only [max_le_iff] at hpN
  obtain ⟨⟨hN0', hNi⟩, hNc, hNρ'⟩ := hpN
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  have hph := hH.phase u hu
  have hxc : g.NodeOK (B.xc u) := hH.wf.node_ok u hu
  have hXs := src_rows_smooth_ring_aux_X R u
  have hγ1 : 1 ≤ p.gammaStar := hph.one_le_γ
  have hCX0 : 0 < K.CX := hph.CX_pos
  have hPC0 : 0 ≤ p.gammaStar + K.CX := by linarith only [hγ1, hCX0]
  have hGg1 : 1 ≤ p.gauge Cg := by unfold Layer.LayerParams.gauge; exact Real.one_le_rpow hlog hCg
  have hGg0 : 0 ≤ p.gauge Cg := zero_le_one.trans hGg1
  set X : ℝ := B.nu κ p.N * (R.growth u * p.thetaSeed) with hXd
  have hnu : 0 ≤ B.nu κ p.N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hGT0 : 0 ≤ R.growth u * p.thetaSeed :=
    mul_nonneg (hA u hu).1 (Real.rpow_pos_of_pos hNpos _).le
  have hX0 : 0 ≤ X := mul_nonneg hnu hGT0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 2 * Real.log p.N ^ E₀ := ⟨_, rfl⟩
  have habs0 : 0 ≤ |C₃| := abs_nonneg _
  have hea0 : (0 : ℝ) ≤ ea * Cg := mul_nonneg (Nat.cast_nonneg _) hCg
  have hLE : ∀ x : ℝ, x ≤ E₀ → Real.log p.N ^ x ≤ Λ := fun x hx ↦ by
    rw [hΛ]
    have h1 : Real.log p.N ^ x ≤ Real.log p.N ^ E₀ := Real.rpow_le_rpow_of_exponent_le hlog hx
    have h2 : 0 ≤ Real.log p.N ^ E₀ := Real.rpow_nonneg hlog0 _
    linarith
  have hΛ1 : 1 ≤ Λ := by
    have h := Real.one_le_rpow hlog (by linarith only [hE₀1] : (0 : ℝ) ≤ E₀)
    rw [hΛ]; linarith
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hGΛ : p.gauge Cg ≤ Λ := by
    unfold Layer.LayerParams.gauge; exact hLE Cg (by rw [hE₀]; linarith [habs0, hCa0, hea0])
  have hPCΛ : p.gammaStar + K.CX ≤ Λ := by
    have h1 : p.gammaStar + K.CX ≤ 2 * p.gauge Cg := by linarith only [hG.gammaStar, hG.CX]
    have h2 : p.gauge Cg ≤ Real.log p.N ^ E₀ := by
      unfold Layer.LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlog
          (by rw [hE₀]; linarith [habs0, hCa0, hea0])
    rw [hΛ]; linarith
  have hCL3 : C₃ * Real.log p.N ^ C₃ ≤ |C₃| * Λ :=
    (BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (show max C₃ 0 ≤
      |C₃| from max_le (le_abs_self _) (abs_nonneg _)) hlog).trans
      (mul_le_mul_of_nonneg_left (hLE |C₃| (by rw [hE₀]; linarith [hCa0, hea0])) (abs_nonneg _))
  have hΛpow : ∀ k : ℕ, k ≤ kmax → Λ ^ k ≤ Λ ^ kmax := fun k hk ↦ pow_le_pow_right₀ hΛ1 hk
  have hG4Λ : p.gauge Cg ^ 4 ≤ Λ ^ 4 := pow_le_pow_left₀ hGg0 hGΛ 4
  have hΩ := nvl_s_lit3_5_aux_omega Pr p R K Nprev Cg hH u hu
  have hClause1 : |R.Omega p.N (ramp Pr B Nprev) p.thetaSeed u| ≤
      Cfin * Real.log p.N ^ Cfin * X := by
    refine hΩ.trans ?_
    have h1 : K.CR' ≤ Cfin * Real.log p.N ^ Cfin := by
      have hCgabs : p.gauge Cg ≤ Real.log p.N ^ |Cg| := by
        unfold Layer.LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
      have hlgC : Real.log p.N ^ |Cg| ≤ Real.log p.N ^ Cfin :=
        Real.rpow_le_rpow_of_exponent_le hlog
          (by rw [hCfin]; exact (le_max_right _ _).trans (le_max_left _ _))
      have hC1 : 1 ≤ Cfin := by
        rw [hCfin]
        refine le_trans ?_ (le_max_right _ _)
        have : (1 : ℝ) ≤ kmax := by rw [hkmaxd]; exact_mod_cast (by omega : 1 ≤ e + ea + 8)
        nlinarith [hE₀1]
      calc K.CR' ≤ Real.log p.N ^ Cfin := (hG.CR'.trans hCgabs).trans hlgC
        _ = 1 * Real.log p.N ^ Cfin := (one_mul _).symm
        _ ≤ Cfin * Real.log p.N ^ Cfin := mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hlog0 _)
    exact mul_le_mul_of_nonneg_right h1 hX0
  refine ⟨hClause1, ?_⟩
  intro d hd
  have hdβ : ‖d‖ ≤ p.N ^ (-(2 * p.β)) :=
    hd.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [p.β_pos, p.β_le]))
  have hdR : ‖d‖ ≤ g.R₀ / 2 := by
    have ha := hNρ p.N hNρ'
    rw [Real.rpow_zero, mul_one, ← hpβ] at ha
    have h1 : p.N ^ (-(2 * p.β)) ≤ g.R₀ / 2 := by
      rw [Real.rpow_neg hNpos.le]
      have hpos : 0 < p.N ^ (2 * p.β) := Real.rpow_pos_of_pos hNpos _
      rw [inv_le_comm₀ hpos (by positivity)]
      calc (g.R₀ / 2)⁻¹ = 2 / g.R₀ := by rw [inv_div]
        _ ≤ _ := ha
    exact hdβ.trans h1
  have h0R : ‖(0 : R2)‖ ≤ g.R₀ / 2 := by rw [norm_zero]; linarith only [hR0]
  have hdγℓ : ‖d‖ ≤ p.gammaStar * p.ell := by
    unfold Layer.LayerParams.ell
    calc ‖d‖ ≤ p.N ^ (-(2 * p.β)) := hdβ
      _ = 1 * p.N ^ (-(2 * p.β)) := (one_mul _).symm
      _ ≤ p.gammaStar * p.N ^ (-(2 * p.β)) :=
        mul_le_mul_of_nonneg_right hγ1 (Real.rpow_nonneg hNpos.le _)
  have hd0 : 0 ≤ ‖d‖ := norm_nonneg _
  set PK : ℕ → ℕ × Fin 2 → R2 → R2 := fun j lq ↦
    KN Kop (B.xc u) (Layer.packet p.N lq.1 (R.X u) (Analysis.slotPhase lq.2)
      ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 u)) with hPK
  set sj : ℕ → Finset (ℕ × Fin 2) := fun j ↦
    Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)) with hsj
  have hadm : ∀ j l q, Ring3D.AdmSrc g.r₀ (fun y ↦
      Layer.packet p.N l (R.X u) (Analysis.slotPhase q) ((piece Pr p R Nprev (j + 1)).om.g l q u)
        (y - B.xc u)) := by
    intro j l q
    obtain ⟨he, hs, hℓ⟩ := layer_node_census_s_cyl_3_xL5_env Pr p R K Nprev Cg hH u hu (j + 1)
        (Nat.succ_pos j) l q
    exact (layer_node_census_s_cyl_3_xL5_packet_adm g (B.xc u) hxc hXs he hs hℓ p.N l _).2.2
  have hχa : Ring3D.AdmSrc g.r₀ (fun y ↦ χ₀ (y - B.xc u)) :=
    admSrc_comp_sub_node g (B.xc u) hxc hχ.smooth
      (hχ.supp.trans Metric.ball_subset_closedBall)
  have hUfun : vLayer Kop Pr p R Nprev χ₀ u = fun y ↦
      (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, PK j lq y) +
      corrCoeffN Pr p R Nprev u • KN Kop (B.xc u) χ₀ y := by
    rw [layer_node_census_s_cyl_3_xL5_decomp g Kop hK Pr χ₀ hχ p R K Nprev Cg hH u hu]
    funext y
    simp only [hPK, hsj]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_product]
  have hPKd : ∀ j lq (y : R2), ‖y‖ ≤ g.R₀ / 2 → DifferentiableAt ℝ (PK j lq) y := fun j lq y hy ↦ by
    simp only [hPK]
    exact layer_node_census_s_cyl_3_xL5_KN_diffAt g hK (B.xc u) hxc (hadm j lq.1 lq.2) y hy
  have hCVd : ∀ y : R2, ‖y‖ ≤ g.R₀ / 2 → DifferentiableAt ℝ (KN Kop (B.xc u) χ₀) y := fun y hy ↦
    layer_node_census_s_cyl_3_xL5_KN_diffAt g hK (B.xc u) hxc hχa y hy
  have hderiv0 : fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ u) 0 =
      (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, fderiv ℝ (PK j lq) 0) +
        corrCoeffN Pr p R Nprev u • fderiv ℝ (KN Kop (B.xc u) χ₀) 0 := by
    rw [hUfun]
    have h1 : HasFDerivAt (fun y ↦ ∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, PK j lq y)
        (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, fderiv ℝ (PK j lq) 0) 0 :=
      HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun lq _ ↦ (hPKd j lq 0 h0R).hasFDerivAt
    have h2 := (hCVd 0 h0R).hasFDerivAt.const_smul (corrCoeffN Pr p R Nprev u)
    exact (h1.add h2).fderiv
  have hPk0 : 0 ≤ (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * (X * p.N * ‖d‖ ^ 2) := by positivity
  have hpk : ∀ j ∈ Finset.range p.M, ∀ lq ∈ sj j,
      ‖PK j lq d - PK j lq 0 - fderiv ℝ (PK j lq) 0 d‖ ≤ (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax *
        (X * p.N * ‖d‖ ^ 2) := by
    intro j hj lq hlq
    have hjM : j + 1 ≤ p.M := by have := Finset.mem_range.1 hj; omega
    have hpos : 1 ≤ j + 1 := Nat.succ_pos j
    obtain ⟨-, hLb, -, -, -, hz0, -⟩ := piece_bands_ring Pr p R Nprev (j + 1) hpos
    have hl : (lq.1 : ℝ) ≤ lmax := by
      have h1 : lq.1 < (piece Pr p R Nprev (j + 1)).om.L + 1 := by
        have := (Finset.mem_product.1 (by simpa only [hsj] using hlq)).1
        exact Finset.mem_range.1 this
      have h2 : (piece Pr p R Nprev (j + 1)).om.L ≤ 2 ^ Mβ :=
        hLb.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [hlmaxd]; exact_mod_cast (by omega : lq.1 ≤ 2 ^ Mβ)
    rcases Nat.eq_zero_or_pos lq.1 with hl0 | hlpos
    · have hzero : PK j lq = fun _ ↦ 0 := by
        simp only [hPK]
        have hge : (piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 u = fun _ ↦ 0 := by
          rw [hl0]; exact hz0 lq.2 u
        rw [hge, layer_node_census_s_cyl_3_xL5_packet_zero,
            layer_node_census_s_cyl_3_xL5_KN_zero hK]
      have hz : PK j lq d - PK j lq 0 - fderiv ℝ (PK j lq) 0 d = 0 := by
        rw [hzero, fderiv_const_apply]; simp
      rw [hz, norm_zero]; exact hPk0
    have hJ := hinst p hpβ hNi R K Nprev hH hA (j + 1) hpos hjM u hu lq.1 lq.2 hlpos ‖d‖ hd0 hdγℓ
    have hdiff : ∀ y : R2, ‖y‖ ≤ ‖d‖ → DifferentiableAt ℝ (KN Kop (B.xc u)
        (Layer.packet p.N lq.1 (R.X u) (Analysis.slotPhase lq.2)
          ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 u))) y :=
      fun y hy ↦ layer_node_census_s_cyl_3_xL5_KN_diffAt g hK (B.xc u) hxc (hadm j lq.1 lq.2)
        y (hy.trans hdR)
    have hB0 : 0 ≤ C₁ * (p.gammaStar + K.CX) ^ e *
        (B.nu κ p.N * lq.1 * (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) u)) := by
      have h := hJ.scal 0 (by simp) 0 (by omega)
      rw [pow_zero, mul_one] at h
      exact (norm_nonneg _).trans h
    have hNl0 : 0 ≤ p.N * lq.1 := by positivity
    obtain ⟨hε0, hε⟩ := layer_node_census_s_cyl_3_xL5_epsK (β := p.β)
        (G := p.gauge Cg) hN1 hGg1 hlpos
    have htay := nvl_s_lit3_5_aux_pk_taylor hJ (by norm_num) hd0 hB0 hNl0 hε0 hdiff d le_rfl
    have hPKeq : PK j lq = KN Kop (B.xc u)
        (Layer.packet p.N lq.1 (R.X u) (Analysis.slotPhase lq.2)
          ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 u)) := by
      rfl
    rw [hPKeq]
    refine htay.trans ?_
    have hes : envScale p R (j + 1) u ≤ R.growth u * p.thetaSeed := by
      unfold envScale
      refine mul_le_of_le_one_right hGT0 (Real.rpow_le_one_of_one_le_of_nonpos hN1 ?_)
      have : (0 : ℝ) ≤ (((j + 1 : ℕ) : ℝ) - 1) := by
        push_cast; linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      exact neg_nonpos.mpr (mul_nonneg p.β_pos.le this)
    have hes0 : 0 ≤ envScale p R (j + 1) u := by
      unfold envScale; exact mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)
    have hBm : C₁ * (p.gammaStar + K.CX) ^ e *
        (B.nu κ p.N * lq.1 * (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) u))
        ≤ C₁ * Λ ^ e * (X * lmax * (|C₃| * Λ)) := by
      have h1 : C₁ * (p.gammaStar + K.CX) ^ e ≤ C₁ * Λ ^ e :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPC0 hPCΛ e) hC₁0
      have hcl : C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) u ≤
          |C₃| * Λ * (R.growth u * p.thetaSeed) := by
        have hnn : 0 ≤ |C₃| * Λ * (R.growth u * p.thetaSeed) :=
          mul_nonneg (mul_nonneg (abs_nonneg _) hΛ0) hGT0
        rcases le_or_gt 0 (C₃ * Real.log p.N ^ C₃) with _ | hc
        · exact mul_le_mul hCL3 hes hes0 (mul_nonneg (abs_nonneg _) hΛ0)
        · exact (mul_nonpos_of_nonpos_of_nonneg hc.le hes0).trans hnn
      rcases le_or_gt 0 (B.nu κ p.N * lq.1 *
          (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) u)) with hG0 | hG0
      · have h2 : B.nu κ p.N * lq.1 * (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) u) ≤
            X * lmax * (|C₃| * Λ) := by
          calc B.nu κ p.N * lq.1 * (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) u)
              ≤ B.nu κ p.N * lq.1 * (|C₃| * Λ * (R.growth u * p.thetaSeed)) :=
                mul_le_mul_of_nonneg_left hcl (mul_nonneg hnu (Nat.cast_nonneg _))
            _ = X * lq.1 * (|C₃| * Λ) := by rw [hXd]; ring
            _ ≤ X * lmax * (|C₃| * Λ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hX0)
                  (mul_nonneg (abs_nonneg _) hΛ0)
        exact mul_le_mul h1 h2 hG0 (by positivity)
      · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hC₁0 (pow_nonneg hPC0 _)) hG0.le).trans
            (by positivity)
    set Bv : ℝ := C₁ * (p.gammaStar + K.CX) ^ e *
        (B.nu κ p.N * lq.1 * (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) u))
    set εK := (2 * p.N * lq.1) * ((p.N ^ (2 * p.β) * p.gauge Cg) / (p.N * lq.1)) ^ (3 + 1) with hεK
    have hG4 : 1 ≤ p.gauge Cg ^ 4 := one_le_pow₀ hGg1
    have hA2 : (p.N * lq.1) + (2 * p.N * lq.1) ^ 2 * εK ≤ 9 * p.gauge Cg ^ 4 * lmax ^ 2 * p.N := by
      have h1 : (p.N * (lq.1 : ℝ)) ≤ p.gauge Cg ^ 4 * lmax ^ 2 * p.N := by
        calc p.N * (lq.1 : ℝ) ≤ p.N * lmax := by gcongr
          _ = 1 * (lmax * 1) * p.N := by ring
          _ ≤ p.gauge Cg ^ 4 * (lmax * lmax) * p.N := by gcongr
          _ = p.gauge Cg ^ 4 * lmax ^ 2 * p.N := by ring
      have h2 : (2 * p.N * lq.1) ^ 2 * εK ≤ 8 * p.gauge Cg ^ 4 * lmax ^ 2 * p.N := by
        calc (2 * p.N * lq.1) ^ 2 * εK ≤
              (2 * p.N * lq.1) ^ 2 * (2 * p.gauge Cg ^ 4 * p.N ^ (8 * p.β - 3)) := by
              rw [hεK]; gcongr
          _ = 8 * p.gauge Cg ^ 4 * (lq.1 : ℝ) ^ 2 * (p.N ^ 2 * p.N ^ (8 * p.β - 3)) := by ring
          _ ≤ 8 * p.gauge Cg ^ 4 * lmax ^ 2 * p.N := by
              have he : p.N ^ 2 * p.N ^ (8 * p.β - 3) ≤ p.N := by
                rw [← Real.rpow_natCast p.N 2, ← Real.rpow_add hNpos]
                conv_rhs => rw [← Real.rpow_one p.N]
                exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith only [p.β_le])
              gcongr
      linarith
    have hBm0 : 0 ≤ C₁ * Λ ^ e * (X * lmax * (|C₃| * Λ)) := by positivity
    have hstep : 2 * (Bv * ((p.N * lq.1) + (2 * p.N * lq.1) ^ 2 * εK) * ‖d‖ * ‖d‖) ≤
        2 * ((C₁ * Λ ^ e * (X * lmax * (|C₃| * Λ))) *
          (9 * p.gauge Cg ^ 4 * lmax ^ 2 * p.N) * ‖d‖ * ‖d‖) := by
      have := mul_le_mul hBm hA2 (by positivity) hBm0
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hd0) hd0
      linarith
    refine hstep.trans ?_
    have h1 : Λ ^ e * Λ * Λ ^ 4 ≤ Λ ^ kmax := by
      calc Λ ^ e * Λ * Λ ^ 4 = Λ ^ (e + 5) := by ring
        _ ≤ Λ ^ kmax := hΛpow _ (by rw [hkmaxd]; omega)
    have h2 : Λ ^ e * Λ * p.gauge Cg ^ 4 ≤ Λ ^ e * Λ * Λ ^ 4 :=
      mul_le_mul_of_nonneg_left hG4Λ (by positivity)
    calc 2 * ((C₁ * Λ ^ e * (X * lmax * (|C₃| * Λ))) *
        (9 * p.gauge Cg ^ 4 * lmax ^ 2 * p.N) * ‖d‖ * ‖d‖)
        = (18 * C₁ * |C₃| * lmax ^ 3) * (Λ ^ e * Λ * p.gauge Cg ^ 4) *
          (X * p.N * ‖d‖ ^ 2) := by ring
      _ ≤ (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * (X * p.N * ‖d‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h2.trans h1) hCdA) (by positivity)
  have hsumS : ‖∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j,
      (PK j lq d - PK j lq 0 - fderiv ℝ (PK j lq) 0 d)‖ ≤
      Ctay * Λ ^ kmax * (X * p.N * ‖d‖ ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    have hper : ∀ j ∈ Finset.range p.M, ‖∑ lq ∈ sj j,
        (PK j lq d - PK j lq 0 - fderiv ℝ (PK j lq) 0 d)‖ ≤
        ((2 : ℝ) ^ Mβ + 1) * 2 * ((18 * C₁ * |C₃| * lmax ^ 3) * Λ ^
          kmax * (X * p.N * ‖d‖ ^ 2)) := by
      intro j hj
      refine (norm_sum_le _ _).trans ?_
      have hjM : j + 1 ≤ p.M := by have := Finset.mem_range.1 hj; omega
      have hcard : ((sj j).card : ℝ) ≤ (2 ^ Mβ + 1) * 2 := by
        obtain ⟨-, hLb, -⟩ := piece_bands_ring Pr p R Nprev (j + 1) (by omega)
        simp only [hsj]
        rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
        have : (piece Pr p R Nprev (j + 1)).om.L + 1 ≤ 2 ^ Mβ + 1 := by
          have := hLb.trans (Nat.pow_le_pow_right (by norm_num) (by omega : j + 1 ≤ Mβ)); omega
        exact_mod_cast Nat.mul_le_mul_right 2 this
      calc ∑ lq ∈ sj j, ‖PK j lq d - PK j lq 0 - fderiv ℝ (PK j lq) 0 d‖
          ≤ ∑ lq ∈ sj j, (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * (X * p.N * ‖d‖ ^ 2) :=
            Finset.sum_le_sum (hpk j hj)
        _ = (sj j).card * ((18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * (X * p.N * ‖d‖ ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ Mβ + 1) * 2 * ((18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * (X * p.N * ‖d‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard hPk0
    have hcount : ((Finset.range p.M).card : ℝ) ≤ Mβ + 1 := by cas
    calc ∑ j ∈ Finset.range p.M, ‖∑ lq ∈ sj j, (PK j lq d - PK j lq 0 - fderiv ℝ (PK j lq) 0 d)‖
        ≤ ∑ j ∈ Finset.range p.M,
          ((2 : ℝ) ^ Mβ + 1) * 2 * ((18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * (X * p.N * ‖d‖ ^ 2)) :=
          Finset.sum_le_sum hper
      _ = (Finset.range p.M).card *
          (((2 : ℝ) ^ Mβ + 1) * 2 *
            ((18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * (X * p.N * ‖d‖ ^ 2))) := by
          norm_num
      _ ≤ (Mβ + 1) * (((2 : ℝ) ^ Mβ + 1) * 2 *
          ((18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * (X * p.N * ‖d‖ ^ 2))) :=
          mul_le_mul_of_nonneg_right hcount (mul_nonneg (by positivity) hPk0)
      _ = ((Mβ + 1) * ((2 : ℝ) ^ Mβ + 1) * 2) * (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax *
          (X * p.N * ‖d‖ ^ 2) := by ring
      _ = Ctay * Λ ^ kmax * (X * p.N * ‖d‖ ^ 2) := by rw [hCtay, ← hKβ]
  have hcχ : ‖corrCoeffN Pr p R Nprev u • (KN Kop (B.xc u) χ₀ d - KN Kop (B.xc u) χ₀ 0 -
      fderiv ℝ (KN Kop (B.xc u) χ₀) 0 d)‖ ≤
      2 * Cχ * (X * (p.N ^ (-(2 * p.β)) * ‖d‖)) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hc := (hcorr p hpβ hNc R K Nprev hH hA u hu).1
    have hk := hKχ (B.xc u) hxc d hdR
    have h22 : p.N ^ (-((2 : ℕ) : ℝ)) ≤ p.N ^ (-(2 * p.β)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith only [p.β_le])
    calc |corrCoeffN Pr p R Nprev u| * ‖KN Kop (B.xc u) χ₀ d - KN Kop (B.xc u) χ₀ 0 -
          fderiv ℝ (KN Kop (B.xc u) χ₀) 0 d‖
        ≤ (B.nu κ p.N * (R.growth u * p.thetaSeed) * p.N ^ (-((2 : ℕ) : ℝ))) * (2 * Cχ * ‖d‖) :=
          mul_le_mul hc hk (norm_nonneg _) (by positivity)
      _ ≤ (B.nu κ p.N * (R.growth u * p.thetaSeed) * p.N ^ (-(2 * p.β))) * (2 * Cχ * ‖d‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h22 hGT0 |> fun _ ↦ by
            exact mul_le_mul_of_nonneg_left h22 (mul_nonneg hnu hGT0)) (by positivity)
      _ = 2 * Cχ * (X * (p.N ^ (-(2 * p.β)) * ‖d‖)) := by rw [hXd]; ring
  have hnode := hcore p hpβ hN0' R K Nprev hH hA u hu
  rw [← hXd] at hnode
  have hPCpow : (p.gammaStar + K.CX) ^ ea ≤ Λ ^ ea := pow_le_pow_left₀ hPC0 hPCΛ ea
  have hlgCa : Real.log p.N ^ Ca ≤ Λ := hLE Ca (by rw [hE₀]; linarith [habs0, hea0])
  have hnode' : ‖fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ u) 0 +
      R.Omega p.N (ramp Pr B Nprev) p.thetaSeed u • Layer.shearCLM (R.xi p.N u)‖
      ≤ (Ca * 2 ^ ea) * Λ ^ kmax * (X * p.N ^ (-(2 * p.β))) := by
    refine hnode.trans ?_
    have h1 : (p.gammaStar + K.CX) ^ ea * Real.log p.N ^ Ca ≤ Λ ^ ea * Λ :=
      mul_le_mul hPCpow hlgCa (Real.rpow_nonneg hlog0 _) (pow_nonneg hΛ0 _)
    have h2 : Λ ^ ea * Λ ≤ Λ ^ kmax := by
      calc Λ ^ ea * Λ = Λ ^ (ea + 1) := by ring
        _ ≤ Λ ^ kmax := hΛpow _ (by rw [hkmaxd]; omega)
    have h3 : (1 : ℝ) ≤ 2 ^ ea := one_le_pow₀ (by norm_num)
    calc Ca * (p.gammaStar + K.CX) ^ ea * Real.log p.N ^ Ca * X * p.N ^ (-(2 * p.β))
        = Ca * 1 * ((p.gammaStar + K.CX) ^ ea * Real.log p.N ^ Ca) *
          (X * p.N ^ (-(2 * p.β))) := by ring
      _ ≤ Ca * 2 ^ ea * Λ ^ kmax * (X * p.N ^ (-(2 * p.β))) := by
          have := mul_le_mul (mul_le_mul_of_nonneg_left h3 hCa0) (h1.trans h2) (by positivity)
              (by positivity)
          exact mul_le_mul_of_nonneg_right this (by positivity)
  have hsplit : vLayer Kop Pr p R Nprev χ₀ u d - vLayer Kop Pr p R Nprev χ₀ u 0 +
      R.Omega p.N (ramp Pr B Nprev) p.thetaSeed u • Layer.shearCLM (R.xi p.N u) d
      = (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, (PK j lq d - PK j lq 0 - fderiv ℝ (PK j lq) 0 d)) +
        corrCoeffN Pr p R Nprev u • (KN Kop (B.xc u) χ₀ d - KN Kop (B.xc u) χ₀ 0 -
          fderiv ℝ (KN Kop (B.xc u) χ₀) 0 d) +
        (fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ u) 0 + R.Omega p.N (ramp Pr B Nprev) p.thetaSeed u •
          Layer.shearCLM (R.xi p.N u)) d := by
    have hv : ∀ y, vLayer Kop Pr p R Nprev χ₀ u y =
        (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, PK j lq y) +
        corrCoeffN Pr p R Nprev u • KN Kop (B.xc u) χ₀ y := fun y ↦ by rw [hUfun]
    rw [hv d, hv 0, add_apply, hderiv0, add_apply,
      smul_apply, sum_apply]
    simp only [sum_apply, Finset.sum_sub_distrib, smul_sub]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add hsumS hcχ))
      ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hnode' hd0))).trans ?_
  have hΛk : Λ ^ kmax = 2 ^ kmax * Real.log p.N ^ ((kmax : ℝ) * E₀) := by
    rw [hΛ, mul_pow, Layer.rpow_pow_eq_rpow_nat_mul hlog]
  have hlgK : Real.log p.N ^ ((kmax : ℝ) * E₀) ≤ Real.log p.N ^ Cfin :=
    Real.rpow_le_rpow_of_exponent_le hlog (by rw [hCfin]; exact le_max_right _ _)
  have hlgF0 : 0 ≤ Real.log p.N ^ Cfin := Real.rpow_nonneg hlog0 _
  have hCfin1 : 2 ^ kmax * (Ctay + Clin) ≤ Cfin := by
    rw [hCfin]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hΛkle : Λ ^ kmax ≤ 2 ^ kmax * Real.log p.N ^ Cfin := by
    rw [hΛk]; exact mul_le_mul_of_nonneg_left hlgK (by positivity)
  have hT1 : Ctay * Λ ^ kmax * (X * p.N * ‖d‖ ^ 2) ≤ Ctay * (2 ^ kmax * Real.log p.N ^ Cfin) *
      (X * p.N * ‖d‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛkle hCtay0) (by positivity)
  have hT2 : 2 * Cχ * (X * (p.N ^ (-(2 * p.β)) * ‖d‖)) ≤ 2 * Cχ * (2 ^ kmax * Real.log p.N ^ Cfin) *
      (X * (p.N ^ (-(2 * p.β)) * ‖d‖)) := by
    have h1 : (1 : ℝ) ≤ 2 ^ kmax * Real.log p.N ^ Cfin :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (Real.one_le_rpow hlog (by rw [hCfin]; exact le_trans (by positivity) (le_max_right _ _)))
    calc 2 * Cχ * (X * (p.N ^ (-(2 * p.β)) * ‖d‖)) =
          2 * Cχ * 1 * (X * (p.N ^ (-(2 * p.β)) * ‖d‖)) := by ring
      _ ≤ 2 * Cχ * (2 ^ kmax * Real.log p.N ^ Cfin) * (X * (p.N ^ (-(2 * p.β)) * ‖d‖)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
  have hT3 : Ca * 2 ^ ea * Λ ^ kmax * (X * p.N ^ (-(2 * p.β))) * ‖d‖ ≤
      Ca * 2 ^ ea * (2 ^ kmax * Real.log p.N ^ Cfin) * (X * p.N ^ (-(2 * p.β))) * ‖d‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΛkle (by positivity)) (by positivity)) hd0
  have hXN0 : 0 ≤ X * (p.N ^ (-(2 * p.β)) * ‖d‖ + p.N * ‖d‖ ^ 2) := by positivity
  calc Ctay * Λ ^ kmax * (X * p.N * ‖d‖ ^ 2) + 2 * Cχ * (X * (p.N ^ (-(2 * p.β)) * ‖d‖)) +
        Ca * 2 ^ ea * Λ ^ kmax * (X * p.N ^ (-(2 * p.β))) * ‖d‖
      ≤ Ctay * (2 ^ kmax * Real.log p.N ^ Cfin) * (X * p.N * ‖d‖ ^ 2) +
          2 * Cχ * (2 ^ kmax * Real.log p.N ^ Cfin) * (X * (p.N ^ (-(2 * p.β)) * ‖d‖)) +
          Ca * 2 ^ ea * (2 ^ kmax * Real.log p.N ^ Cfin) * (X * p.N ^ (-(2 * p.β))) * ‖d‖ :=
            add_le_add (add_le_add hT1 hT2) hT3
    _ = (2 ^ kmax * Real.log p.N ^ Cfin) *
        (Ctay * (X * (p.N * ‖d‖ ^ 2)) + Clin * (X * (p.N ^ (-(2 * p.β)) * ‖d‖))) := by
        rw [hClin]; ring
    _ ≤ (2 ^ kmax * Real.log p.N ^ Cfin) *
        ((Ctay + Clin) * (X * (p.N ^ (-(2 * p.β)) * ‖d‖ + p.N * ‖d‖ ^ 2))) := by
        have hA0 : 0 ≤ X * (p.N * ‖d‖ ^ 2) := by positivity
        have hB0 : 0 ≤ X * (p.N ^ (-(2 * p.β)) * ‖d‖) := by positivity
        have h1 := mul_nonneg hCtay0 hB0
        have h2 := mul_nonneg hClin0 hA0
        have hkey : Ctay * (X * (p.N * ‖d‖ ^ 2)) + Clin * (X * (p.N ^ (-(2 * p.β)) * ‖d‖)) ≤
            (Ctay + Clin) * (X * (p.N ^ (-(2 * p.β)) * ‖d‖ + p.N * ‖d‖ ^ 2)) := by linarith
        have h2k : 0 ≤ 2 ^ kmax * Real.log p.N ^ Cfin := by positivity
        exact mul_le_mul_of_nonneg_left hkey h2k
    _ = (2 ^ kmax * (Ctay + Clin)) * Real.log p.N ^ Cfin *
        (X * (p.N ^ (-(2 * p.β)) * ‖d‖ + p.N * ‖d‖ ^ 2)) := by ring
    _ ≤ Cfin * Real.log p.N ^ Cfin * (X * (p.N ^ (-(2 * p.β)) * ‖d‖ + p.N * ‖d‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCfin1 hlgF0) hXN0
    _ = Cfin * Real.log p.N ^ Cfin * X * (p.N ^ (-(2 * p.β)) * ‖d‖ + p.N * ‖d‖ ^ 2) := by ring

/-- The structure bound of `nvl_s_lit3_5_aux_struct` together with the normal-component bound, past
a threshold in `N`. -/
theorem nvl_s_lit3_5_aux_mainX (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ u ∈ Icc B.tIn B.τ,
        |R.Omega p.N (ramp Pr B Nprev) p.thetaSeed u| ≤
            C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth u * p.thetaSeed)) ∧
        ‖vLayer Kop Pr p R Nprev χ₀ u 0‖ ≤
            C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth u * p.thetaSeed)) * p.N ^ (-2 + p.β) ∧
        (∀ d : R2, ‖d‖ ≤ p.N ^ (-2 + 9 / 4 * p.β) →
          |inner ℝ ((‖R.xi p.N u‖)⁻¹ • R.xi p.N u) (vLayer Kop Pr p R Nprev χ₀ u d)| ≤
            C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth u * p.thetaSeed)) * p.N ^ (-2 : ℝ)) ∧
        (∀ d : R2, ‖d‖ ≤ p.N ^ (-2 + 9 / 4 * p.β) →
          ‖vLayer Kop Pr p R Nprev χ₀ u d - vLayer Kop Pr p R Nprev χ₀ u 0 +
              R.Omega p.N (ramp Pr B Nprev) p.thetaSeed u • Layer.shearCLM (R.xi p.N u) d‖ ≤
            C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth u * p.thetaSeed)) *
              (p.N ^ (-(2 * p.β)) * ‖d‖ + p.N * ‖d‖ ^ 2)) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, 0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨N1, C1, h1⟩ := nvl_s_lit3_5_aux_struct g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨N2, C2, -, h2⟩ := nvl_s_lit3_5_auxp_site_vel_X g Kop hK Pr β Cg hCg χ₀ hχ
    (ivnd_s_lit3_5_aux_hjet g Kop hK) (norm_KN_main_packet_zero_le g Kop hK Pr β Cg hCg)
    (fun p {κ} {B} R Nprev l q h t x ↦
      (layer_node_census_s_cyl_3_xL5_main_coef Pr p R Nprev t x).2.1 l q
      (fun heq ↦ h (Prod.mk.inj heq)))
  obtain ⟨N3, C3, -, h3⟩ := nvl_s_lit3_5_aux_normalX g Kop hK Pr β Cg hCg χ₀ hχ 0 (-2 + 9 / 4 * β)
    (by linarith) (by linarith) (fun imax ↦ abs_inner_gradV_KN_packet_le g Kop hK imax)
  set Cu : ℝ := max (max (max C1 0) (max C2 0)) (max C3 0) with hCu
  refine ⟨max N1 (max N2 N3), Cu, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA u hu
  simp only [max_le_iff] at hpN
  obtain ⟨hN1, hN2, hN3⟩ := hpN
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hX0 : 0 ≤ B.nu κ p.N * (R.growth u * p.thetaSeed) := by
    have hnu : 0 ≤ B.nu κ p.N := by
      unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
    exact mul_nonneg hnu (mul_nonneg (hA u hu).1 (Real.rpow_pos_of_pos hNpos _).le)
  have hup1 : C1 * Real.log p.N ^ C1 ≤ Cu * Real.log p.N ^ Cu :=
    BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le
      (by rw [hCu]; exact (le_max_left _ _).trans (le_max_left _ _)) hlog
  have hup2 : C2 * Real.log p.N ^ C2 ≤ Cu * Real.log p.N ^ Cu :=
    BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le
      (by rw [hCu]; exact (le_max_right _ _).trans (le_max_left _ _)) hlog
  have hup3 : C3 * Real.log p.N ^ C3 ≤ Cu * Real.log p.N ^ Cu :=
    BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (by rw [hCu]; exact le_max_right _ _) hlog
  obtain ⟨ha, hb⟩ := h1 p hpβ hN1 R K Nprev hH hA u hu
  refine ⟨ha.trans (mul_le_mul_of_nonneg_right hup1 hX0), ?_, ?_, ?_⟩
  · exact (h2 p hpβ hN2 R K Nprev hH hA u hu).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hup2 hX0)
        (Real.rpow_nonneg hNpos.le _))
  · intro d hd
    have hd' : ‖d‖ ≤ Real.log p.N ^ (0 : ℝ) * p.N ^ (-2 + 9 / 4 * β) := by
      rw [Real.rpow_zero, one_mul, ← hpβ]; exact hd
    exact (h3 p hpβ hN3 R K Nprev hH hA u hu d hd').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hup3 hX0)
        (Real.rpow_nonneg hNpos.le _))
  · intro d hd
    exact (hb d hd).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hup1 hX0) (by positivity))

/-- The layer velocity near the node on the ring: within `N ^ (-2 + 9β/4)` of the node its component
across the crests is small, and it equals its node value minus the shear term `Ω shear(ξ) d` up to
`C (log N) ^ C N ^ β gauge (N ^ (-2β) |d| + N |d|²)`. -/
theorem vLayer_nodeLip_struct_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ u ∈ Icc B.tIn B.τ,
        |R.Omega p.N (ramp Pr B Nprev) p.thetaSeed u| ≤
            C * Real.log p.N ^ C * (p.N ^ p.β * p.gauge Cg) ∧
        ‖vLayer Kop Pr p R Nprev χ₀ u 0‖ ≤
            C * Real.log p.N ^ C * (p.N ^ p.β * p.gauge Cg) * p.N ^ (-2 + p.β) ∧
        (∀ d : R2, ‖d‖ ≤ p.N ^ (-2 + 9 / 4 * p.β) →
          |inner ℝ ((‖R.xi p.N u‖)⁻¹ • R.xi p.N u) (vLayer Kop Pr p R Nprev χ₀ u d)| ≤
            C * Real.log p.N ^ C * (p.N ^ p.β * p.gauge Cg) * p.N ^ (-2 : ℝ)) ∧
        (∀ d : R2, ‖d‖ ≤ p.N ^ (-2 + 9 / 4 * p.β) →
          ‖vLayer Kop Pr p R Nprev χ₀ u d - vLayer Kop Pr p R Nprev χ₀ u 0 +
              R.Omega p.N (ramp Pr B Nprev) p.thetaSeed u • Layer.shearCLM (R.xi p.N u) d‖ ≤
            C * Real.log p.N ^ C * (p.N ^ p.β * p.gauge Cg) *
              (p.N ^ (-(2 * p.β)) * ‖d‖ + p.N * ‖d‖ ^ 2)) := by
  classical
  obtain ⟨Nthr, C, h⟩ := nvl_s_lit3_5_aux_mainX g Kop hK Pr β Cg hCg χ₀ hχ
  refine ⟨Nthr, max (64 * max C 0) (max C 0), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA u hu
  obtain ⟨ha, hr2, hr3, hb⟩ := h p hpβ hpN R K Nprev hH hA u hu
  have hNpos : 0 < p.N := p.N_pos
  have hkey := nodeAmp_le_gauge_ring p R K Nprev Cg C hCg hH hA hu
  refine ⟨ha.trans hkey, hr2.trans (mul_le_mul_of_nonneg_right hkey (Real.rpow_nonneg hNpos.le _)),
    fun d hd ↦ (hr3 d hd).trans (mul_le_mul_of_nonneg_right hkey (Real.rpow_nonneg hNpos.le _)),
    fun d hd ↦ (hb d hd).trans (mul_le_mul_of_nonneg_right hkey (by positivity))⟩

end EulerBlowup.Ring.Layer
