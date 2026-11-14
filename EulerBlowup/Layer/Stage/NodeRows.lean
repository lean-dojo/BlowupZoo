/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.Layer.Strain
import EulerBlowup.Layer.Recipe.QuadPres

public import EulerBlowup.Layer.Stage.NodeVorticity
import CAS.CEGA

/-!
# Normal and cross rows of the layer velocity

Near the node, the normal row and the cross entry of the gradient of the layer velocity, after the
shear term is removed, are small (`vLayer_nodeNormalRow_ring`, `vLayer_nodeCross_ring`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup

variable {κ : ℝ} {g : RingGeom} {B : NodeBackground g}

/-- From the displaced site jets, the gradient of the recentred packet velocity moves by at most
`2 B (N l + (2 N l)² εK) |δ|` from the node to `δ`. -/
private theorem nrs_s_lit3_5_aux_grad_disp {rg : RingGeom} {Kop : (R2 → ℝ) → R2 → R2} {xc : R2}
    {X : R2 → ℝ} {N : ℝ} {l : ℕ} {ϑ : ℝ} {g : R2 → ℝ} {lam B Bθ εK d : ℝ} {nω nv : ℕ}
    (hJ : DisplacedSiteJets rg Kop xc X N l ϑ g lam B Bθ εK d nω nv) (hnv : 2 ≤ nv)
    (hdiff : ∀ y : R2, ‖y‖ ≤ d → DifferentiableAt ℝ (KN Kop xc (Layer.packet N l X ϑ g)) y) :
    ∀ δ : R2, ‖δ‖ ≤ d →
      ‖fderiv ℝ (KN Kop xc (Layer.packet N l X ϑ g)) δ -
        fderiv ℝ (KN Kop xc (Layer.packet N l X ϑ g)) 0‖ ≤
        2 * (B * ((N * l) + (2 * N * l) ^ 2 * εK) * ‖δ‖) := by
  intro δ hδ
  set u := KN Kop xc (Layer.packet N l X ϑ g)
  have hd0 : 0 ≤ d := (norm_nonneg δ).trans hδ
  have hδ0 : ‖(0 : R2)‖ ≤ d := by simp only [norm_zero]; exact hd0
  have hb0 : 0 ≤ B * ((N * l) + (2 * N * l) ^ 2 * εK) * ‖δ‖ := by
    have h := hJ.vel_disp δ hδ 1 (by omega) 0
    rw [pow_one, show (1 : ℕ) + 1 = 2 from rfl] at h
    exact (norm_nonneg _).trans h
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hcomp : ∀ i : Fin 2, ∀ y : R2, ‖y‖ ≤ d → (fderiv ℝ u y v) i =
      fderiv ℝ (fun x ↦ u x i) y v := by
    intro i y hy
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y (hdiff y hy).hasFDerivAt).fderiv
    have : (fun x ↦ u x i) = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ u := by funext x; rfl
    rw [this, h]; rfl
  have hci : ∀ i : Fin 2, |(fderiv ℝ u δ v - fderiv ℝ u 0 v) i| ≤
      B * ((N * l) + (2 * N * l) ^ 2 * εK) * ‖δ‖ * ‖v‖ := by
    intro i
    have h := hJ.vel_disp δ hδ 1 (by omega) i
    rw [pow_one, show (1 : ℕ) + 1 = 2 from rfl] at h
    have happ : (fderiv ℝ u δ v - fderiv ℝ u 0 v) i =
        (iteratedFDeriv ℝ 1 (fun x ↦ u x i) δ - iteratedFDeriv ℝ 1 (fun x ↦ u x i) 0)
          (fun _ ↦ v) := by
      rw [PiLp.sub_apply, hcomp i δ hδ, hcomp i 0 hδ0, sub_apply,
        iteratedFDeriv_one_apply, iteratedFDeriv_one_apply]
    rw [happ, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Fin.prod_univ_one]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  calc ‖(fderiv ℝ u δ - fderiv ℝ u 0) v‖ = ‖fderiv ℝ u δ v - fderiv ℝ u 0 v‖ := by rw [sub_apply]
    _ ≤ |(fderiv ℝ u δ v - fderiv ℝ u 0 v) 0| + |(fderiv ℝ u δ v - fderiv ℝ u 0 v) 1| :=
      BoussinesqBlowup.norm_le_abs_add_abs _
    _ ≤ _ := add_le_add (hci 0) (hci 1)
    _ = 2 * (B * ((N * l) + (2 * N * l) ^ 2 * εK) * ‖δ‖) * ‖v‖ := by ring

/-- Arithmetic of the gradient displacement bound, ending in `18 Bm G⁴ lmax² Lr N ^ (-2β)`. -/
private theorem nrs_s_lit3_5_aux_disp1_arith {N β G Lr Bv Bm lmax ρ' ar : ℝ} {l : ℕ}
    (hN : 1 ≤ N) (hβ0 : 0 < β) (hβ : β ≤ 1 / 80) (hG : 1 ≤ G) (hLr : 1 ≤ Lr)
    (hBv0 : 0 ≤ Bv) (hBv : Bv ≤ Bm) (hl : 1 ≤ l) (hlmax : (l : ℝ) ≤ lmax)
    (hρ'0 : 0 ≤ ρ') (har : ar + 1 + 2 * β ≤ 0) (hρ' : ρ' ≤ Lr * N ^ ar) :
    2 *
      (Bv * ((N * l) + (2 * N * l) ^ 2 *
        ((2 * N * l) * ((N ^ (2 * β) * G) / (N * l)) ^ (3 + 1))) * ρ')
      ≤ 18 * Bm * G ^ 4 * lmax ^ 2 * Lr * N ^ (-(2 * β)) := by
  have hN0 : 0 < N := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlmax1 : 1 ≤ lmax := hl1.trans hlmax
  obtain ⟨hε0, hε⟩ := layer_node_census_s_cyl_3_xL5_epsK (β := β) hN hG hl
  set εK := (2 * N * l) * ((N ^ (2 * β) * G) / (N * l)) ^ (3 + 1)
  have hG4 : 1 ≤ G ^ 4 := one_le_pow₀ hG
  have hA2 : (N * l) + (2 * N * l) ^ 2 * εK ≤ 9 * G ^ 4 * lmax ^ 2 * N := by
    have h1 : (N * (l : ℝ)) ≤ G ^ 4 * lmax ^ 2 * N := by
      calc N * (l : ℝ) ≤ N * lmax := by gcongr
        _ = 1 * (lmax * 1) * N := by ring
        _ ≤ G ^ 4 * (lmax * lmax) * N := by gcongr
        _ = G ^ 4 * lmax ^ 2 * N := by ring
    have h2 : (2 * N * l) ^ 2 * εK ≤ 8 * G ^ 4 * lmax ^ 2 * N := by
      calc (2 * N * l) ^ 2 * εK ≤ (2 * N * l) ^ 2 * (2 * G ^ 4 * N ^ (8 * β - 3)) := by gcongr
        _ = 8 * G ^ 4 * (l : ℝ) ^ 2 * (N ^ 2 * N ^ (8 * β - 3)) := by ring
        _ ≤ 8 * G ^ 4 * lmax ^ 2 * N := by
            have he : N ^ 2 * N ^ (8 * β - 3) ≤ N := by
              rw [← Real.rpow_natCast N 2, ← Real.rpow_add hN0]
              conv_rhs => rw [← Real.rpow_one N]
              exact Real.rpow_le_rpow_of_exponent_le hN (by push_cast; linarith)
            gcongr
    linarith
  have hBm0 : 0 ≤ Bm := hBv0.trans hBv
  have h3 := mul_le_mul (mul_le_mul hBv hA2 (by positivity) hBm0) hρ' hρ'0 (by positivity)
  have hexp : N * N ^ ar ≤ N ^ (-(2 * β)) := by
    rw [show N * N ^ ar = N ^ (1 : ℝ) * N ^ ar by rw [Real.rpow_one], ← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  calc 2 * (Bv * ((N * l) + (2 * N * l) ^ 2 * εK) * ρ') ≤
        2 * (Bm * (9 * G ^ 4 * lmax ^ 2 * N) * (Lr * N ^ ar)) := by
        linarith
    _ = 18 * Bm * G ^ 4 * lmax ^ 2 * Lr * (N * N ^ ar) := by ring
    _ ≤ 18 * Bm * G ^ 4 * lmax ^ 2 * Lr * N ^ (-(2 * β)) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Near the node, after the landing time `T`, the layer velocity gradient plus the shear term
`Ω shear(ξ)` is at most `C (log N) ^ C σ_next N ^ (-3β/2)`. -/
theorem nrs_s_lit3_5_aux_node_resid (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : IsCorrectorBumpN g χ₀) (Crad ar : ℝ)
    (har : ar + 1 + 2 * β ≤ 0) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const)
      (Nprev tv T δ : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → HabSelDip R tv T δ → ReadsOffLambdaR p R T →
      B.tIn + Nprev⁻¹ ≤ T → T ≤ B.τ →
      ∀ t ∈ Icc T B.τ, ∀ d : R2, ‖d‖ ≤ Real.log p.N ^ Crad * p.N ^ ar →
        ‖fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ t) d +
            R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t • Layer.shearCLM (R.xi p.N t)‖ ≤
          C * Real.log p.N ^ C * sigmaNext κ Pr p R Nprev T * p.N ^ (-(3 * p.β / 2)) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, 0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨N1, C1r, hres⟩ := fderiv_vLayer_approx_of_le g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨Ni, C₁, C₃, e, hC₁0, hinst⟩ := layer_node_census_s_cyl_3_aux_inst g Kop hK Pr β Cg hCg 3
  obtain ⟨Nc, hcorr⟩ := corrector_small_N g Pr β Cg hCg 2
  obtain ⟨Cχ, hCχ0, hKχ⟩ := nrs_s_lit3_5_aux_corrvel_at g hK χ₀ hχ
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set lmax : ℝ := (2 : ℝ) ^ Mβ with hlmaxd
  have hlmax1 : 1 ≤ lmax := one_le_pow₀ (by norm_num)
  set Kβ : ℝ := (Mβ + 1) * ((2 : ℝ) ^ Mβ + 1) * 2 with hKβ
  have hKβ0 : 0 ≤ Kβ := by positivity
  have hR0 : 0 < g.R₀ := g.R₀_pos
  obtain ⟨Nρ, hNρ⟩ := Layer.polylog_absorb (max 1 (2 / g.R₀)) |Crad| (-ar - 2 * β) (by linarith)
  set E₀ : ℝ := Cg + |Crad| + |C₃| + 1 with hE₀
  have hE₀1 : 1 ≤ E₀ := by have := abs_nonneg Crad; have := abs_nonneg C₃; rw [hE₀]; linarith
  set kmax : ℕ := e + 6 with hkmaxd
  have hCdA : 0 ≤ 18 * C₁ * |C₃| * lmax ^ 3 := by positivity
  set Cdisp : ℝ := Kβ * (18 * C₁ * |C₃| * lmax ^ 3) + 2 * Cχ with hCdisp
  have hCdisp0 : 0 ≤ Cdisp := by rw [hCdisp]; positivity
  set A : ℝ := max C1r 0 with hAdef
  have hA0 : 0 ≤ A := le_max_right _ _
  set Cfin : ℝ := max (A + 96 * 2 ^ kmax * Cdisp) (max A (kmax * E₀)) with hCfin
  clear_value Cfin A Cdisp kmax E₀ Kβ lmax Mβ
  refine ⟨max (max N1 Ni) (max Nc Nρ), Cfin, ?_⟩
  intro p hpβ hpN κ B R K Nprev tv T δ hH hA hsel hΛR hramp hTτ t ht d hd
  simp only [max_le_iff] at hpN
  obtain ⟨⟨hN1', hNi⟩, hNc, hNρ'⟩ := hpN
  have hG := hH.gauge
  have hNp0 : 0 < Nprev := by linarith only [hG.Nprev.1]
  have hTin : B.tIn ≤ T := by
    have : 0 ≤ Nprev⁻¹ := inv_nonneg.mpr hNp0.le; linarith only [this, hramp]
  have ht' : t ∈ Icc B.tIn B.τ := ⟨hTin.trans ht.1, ht.2⟩
  have hT' : T ∈ Icc B.tIn B.τ := ⟨hTin, hTτ⟩
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  have hph := hH.phase t ht'
  have hxc : g.NodeOK (B.xc t) := hH.wf.node_ok t ht'
  have hXs := src_rows_smooth_ring_aux_X R t
  have hγ1 : 1 ≤ p.gammaStar := hph.one_le_γ
  have hCX0 : 0 < K.CX := hph.CX_pos
  have hPC0 : 0 ≤ p.gammaStar + K.CX := by linarith only [hγ1, hCX0]
  have hGg1 : 1 ≤ p.gauge Cg := by unfold Layer.LayerParams.gauge; exact Real.one_le_rpow hlog hCg
  have hGg0 : 0 ≤ p.gauge Cg := zero_le_one.trans hGg1
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 2 * Real.log p.N ^ E₀ := ⟨_, rfl⟩
  have habs0 : 0 ≤ |Crad| ∧ 0 ≤ |C₃| := ⟨abs_nonneg _, abs_nonneg _⟩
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
    unfold Layer.LayerParams.gauge; exact hLE Cg (by rw [hE₀]; linarith [habs0.1, habs0.2])
  have hPCΛ : p.gammaStar + K.CX ≤ Λ := by
    have h1 : p.gammaStar + K.CX ≤ 2 * p.gauge Cg := by linarith only [hG.gammaStar, hG.CX]
    have h2 : p.gauge Cg ≤ Real.log p.N ^ E₀ := by
      unfold Layer.LayerParams.gauge
      exact Real.rpow_le_rpow_of_exponent_le hlog (by rw [hE₀]; linarith [habs0.1, habs0.2])
    rw [hΛ]; linarith
  have hLrΛ : Real.log p.N ^ Crad ≤ Λ :=
    (Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self Crad)).trans
      (hLE |Crad| (by rw [hE₀]; linarith [habs0.2]))
  have hCL3 : C₃ * Real.log p.N ^ C₃ ≤ |C₃| * Λ :=
    (BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (show max C₃ 0 ≤
      |C₃| from max_le (le_abs_self _) (abs_nonneg _)) hlog).trans
      (mul_le_mul_of_nonneg_left (hLE |C₃| (by rw [hE₀]; linarith [habs0.1])) (abs_nonneg _))
  have hΛpow : ∀ k : ℕ, k ≤ kmax → Λ ^ k ≤ Λ ^ kmax := fun k hk ↦ pow_le_pow_right₀ hΛ1 hk
  have hG4Λ : p.gauge Cg ^ 4 ≤ Λ ^ 4 := pow_le_pow_left₀ hGg0 hGΛ 4
  set X : ℝ := B.nu κ p.N * (R.growth t * p.thetaSeed) with hXd
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  have hGT0 : 0 ≤ R.growth t * p.thetaSeed :=
    mul_nonneg (hA t ht').1 (Real.rpow_pos_of_pos hNpos _).le
  have hX0 : 0 ≤ X := mul_nonneg hnu hGT0
  have hN2β : 0 ≤ p.N ^ (-(2 * p.β)) := Real.rpow_nonneg hNpos.le _
  set Z0 : ℝ := X * p.N ^ (-(2 * p.β)) with hZ0
  have hZ00 : 0 ≤ Z0 := mul_nonneg hX0 hN2β
  obtain ⟨hk0, -, -⟩ := hG.kappa
  obtain ⟨hA1, -⟩ := hG.Aflat
  have hmb : (p.m0 : ℝ) + p.β ≠ 0 := by have := p.β_pos; positivity
  have hexp : p.N ^ ((p.m0 : ℝ) + p.β) = Real.exp p.Λ := by
    unfold Layer.LayerParams.N
    rw [← Real.exp_mul, div_mul_cancel₀ _ hmb]
  have hΛlo : Real.exp p.Λ ≤ R.growth T := by exact hΛR
  have hseed0 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hparkle : p.thetaPark ≤ p.thetaSeed * R.growth T := by
    have hid : p.thetaSeed * Real.exp p.Λ = p.thetaPark := by
      rw [← hexp, Layer.thetaSeed_eq, mul_assoc, ← Real.rpow_add hNpos, neg_add_cancel,
          Real.rpow_zero, mul_one]
    rw [← hid]; exact mul_le_mul_of_nonneg_left hΛlo hseed0
  have hw : ramp Pr B Nprev T = 1 := (Layer.ramp_flat Pr B.toBackground Nprev hNp0 T).2 hramp
  have hThge : p.thetaPark ≤ R.Theta (ramp Pr B Nprev) p.thetaSeed T := by
    unfold NodeRecipeKin.Theta; rw [hw, one_mul]; exact hparkle
  have hσNge : Real.sqrt (κ * (p.N ^ (-1 + p.β) * (p.N * ‖R.xiN T‖))) ≤
      sigmaNext κ Pr p R Nprev T := by
    unfold sigmaNext NodeRecipeKin.Agrad NodeRecipeKin.xi
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hk0.le)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc p.N ^ (-1 + p.β) = p.thetaPark := rfl
      _ ≤ R.Theta (ramp Pr B Nprev) p.thetaSeed T := hThge
      _ ≤ |R.Theta (ramp Pr B Nprev) p.thetaSeed T| := le_abs_self _
  have hξT : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN T‖ := (hH.stretch T hT').1
  have hsig0 := ivnd_s_lit3_5_aux_sigma (β := p.β) hk0.le hA1 hGT0
    (by
      have h := (hA t ht').2
      have h0 : (0 : ℝ) < p.N ^ (-1 + p.β) := Real.rpow_pos_of_pos hNpos _
      unfold Layer.LayerParams.thetaPark at h
      linarith) hξT hN1
  have hsig :=
    hsig0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσNge (by norm_num))
    (Real.rpow_nonneg hNpos.le _))
  have hZtail : Z0 ≤ 96 * sigmaNext κ Pr p R Nprev T * p.N ^ (-(3 * p.β / 2)) := by
    have : Z0 = p.N * Real.sqrt (κ / B.Aflat) * (R.growth t * p.thetaSeed) * p.N ^
        (-(2 * p.β)) := by
      rfl
    rw [this]; exact hsig
  set ρ : ℝ := Real.log p.N ^ Crad * p.N ^ ar with hρd
  have hρ0 : 0 ≤ ρ := mul_nonneg (Real.rpow_nonneg hlog0 _) (Real.rpow_nonneg hNpos.le _)
  have hρΛ : ρ ≤ Λ * p.N ^ ar := mul_le_mul_of_nonneg_right hLrΛ (Real.rpow_nonneg hNpos.le _)
  have har' : ar + 1 + 2 * p.β ≤ 0 := by rw [hpβ]; exact har
  have hρsmall : ρ ≤ p.N ^ (-(2 * p.β)) ∧ ρ ≤ g.R₀ / 2 := by
    have ha := hNρ p.N hNρ'
    rw [← hpβ] at ha
    have ha1 : 1 ≤ max 1 (2 / g.R₀) := le_max_left _ _
    have hkey : max 1 (2 / g.R₀) * ρ ≤ p.N ^ (-(2 * p.β)) := by
      calc max 1 (2 / g.R₀) * ρ ≤ max 1 (2 / g.R₀) * (Real.log p.N ^ |Crad| * p.N ^ ar) := by
            rw [hρd]; gcongr; exact le_abs_self _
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
  have hdR : ‖d‖ ≤ g.R₀ / 2 := hdρ.trans hρsmall.2
  have h0R : ‖(0 : R2)‖ ≤ g.R₀ / 2 := by rw [norm_zero]; linarith only [hR0]
  set PK : ℕ → ℕ × Fin 2 → R2 → R2 := fun j lq ↦
    KN Kop (B.xc t) (Layer.packet p.N lq.1 (R.X t) (Analysis.slotPhase lq.2)
      ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t)) with hPK
  set sj : ℕ → Finset (ℕ × Fin 2) := fun j ↦
    Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)) with hsj
  have hadm : ∀ j l q, Ring3D.AdmSrc g.r₀ (fun y ↦
      Layer.packet p.N l (R.X t) (Analysis.slotPhase q) ((piece Pr p R Nprev (j + 1)).om.g l q t)
        (y - B.xc t)) := by
    intro j l q
    obtain ⟨he, hs, hℓ⟩ := layer_node_census_s_cyl_3_xL5_env Pr p R K Nprev Cg hH t ht' (j + 1)
        (Nat.succ_pos j) l q
    exact (layer_node_census_s_cyl_3_xL5_packet_adm g (B.xc t) hxc hXs he hs hℓ p.N l _).2.2
  have hχa : Ring3D.AdmSrc g.r₀ (fun y ↦ χ₀ (y - B.xc t)) :=
    admSrc_comp_sub_node g (B.xc t) hxc hχ.smooth
      (hχ.supp.trans Metric.ball_subset_closedBall)
  have hUfun : vLayer Kop Pr p R Nprev χ₀ t = fun y ↦
      (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, PK j lq y) +
      corrCoeffN Pr p R Nprev t • KN Kop (B.xc t) χ₀ y := by
    rw [layer_node_census_s_cyl_3_xL5_decomp g Kop hK Pr χ₀ hχ p R K Nprev Cg hH t ht']
    funext y
    simp only [hPK, hsj]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_product]
  have hPKd : ∀ j lq (y : R2), ‖y‖ ≤ g.R₀ / 2 → DifferentiableAt ℝ (PK j lq) y := fun j lq y hy ↦ by
    simp only [hPK]
    exact layer_node_census_s_cyl_3_xL5_KN_diffAt g hK (B.xc t) hxc (hadm j lq.1 lq.2) y hy
  have hCVd : ∀ y : R2, ‖y‖ ≤ g.R₀ / 2 → DifferentiableAt ℝ (KN Kop (B.xc t) χ₀) y := fun y hy ↦
    layer_node_census_s_cyl_3_xL5_KN_diffAt g hK (B.xc t) hxc hχa y hy
  have hderiv : ∀ y : R2, ‖y‖ ≤ g.R₀ / 2 → fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ t) y =
      (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, fderiv ℝ (PK j lq) y) +
        corrCoeffN Pr p R Nprev t • fderiv ℝ (KN Kop (B.xc t) χ₀) y := by
    intro y hy
    rw [hUfun]
    have h1 : HasFDerivAt (fun y ↦ ∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, PK j lq y)
        (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, fderiv ℝ (PK j lq) y) y :=
      HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun lq _ ↦ (hPKd j lq y hy).hasFDerivAt
    have h2 := (hCVd y hy).hasFDerivAt.const_smul (corrCoeffN Pr p R Nprev t)
    exact (h1.add h2).fderiv
  have hPk0 : 0 ≤ (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * Z0 := by positivity
  have hpk : ∀ j ∈ Finset.range p.M, ∀ lq ∈ sj j,
      ‖fderiv ℝ (PK j lq) d - fderiv ℝ (PK j lq) 0‖ ≤
        (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * Z0 := by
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
        have hge : (piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t = fun _ ↦ 0 := by
          rw [hl0]; exact hz0 lq.2 t
        rw [hge, layer_node_census_s_cyl_3_xL5_packet_zero,
            layer_node_census_s_cyl_3_xL5_KN_zero hK]
      have hz : fderiv ℝ (PK j lq) d - fderiv ℝ (PK j lq) 0 = 0 := by
        rw [hzero, fderiv_const_apply, fderiv_const_apply, sub_self]
      rw [hz, norm_zero]; exact hPk0
    have hJ := hinst p hpβ hNi R K Nprev hH hA (j + 1) hpos hjM t ht' lq.1 lq.2 hlpos ρ hρ0 hργℓ
    have hdiff : ∀ y : R2, ‖y‖ ≤ ρ → DifferentiableAt ℝ (KN Kop (B.xc t)
        (Layer.packet p.N lq.1 (R.X t) (Analysis.slotPhase lq.2)
          ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t))) y :=
      fun y hy ↦ layer_node_census_s_cyl_3_xL5_KN_diffAt g hK (B.xc t) hxc (hadm j lq.1 lq.2) y
        (hy.trans hρsmall.2)
    have hgd := nrs_s_lit3_5_aux_grad_disp hJ (by norm_num) hdiff d hdρ
    have hB0 : 0 ≤ C₁ * (p.gammaStar + K.CX) ^ e *
        (B.nu κ p.N * lq.1 * (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) t)) := by
      have h := hJ.scal 0 (by simp only [norm_zero]; exact hρ0) 0 (by omega)
      rw [pow_zero, mul_one] at h
      exact (norm_nonneg _).trans h
    have hes : envScale p R (j + 1) t ≤ R.growth t * p.thetaSeed := by
      unfold envScale
      refine mul_le_of_le_one_right hGT0 (Real.rpow_le_one_of_one_le_of_nonpos hN1 ?_)
      have : (0 : ℝ) ≤ (((j + 1 : ℕ) : ℝ) - 1) := by
        push_cast; linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      exact neg_nonpos.mpr (mul_nonneg p.β_pos.le this)
    have hes0 : 0 ≤ envScale p R (j + 1) t := by
      unfold envScale; exact mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)
    have hBm : C₁ * (p.gammaStar + K.CX) ^ e *
        (B.nu κ p.N * lq.1 * (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) t))
        ≤ C₁ * Λ ^ e * (X * lmax * (|C₃| * Λ)) := by
      have h1 : C₁ * (p.gammaStar + K.CX) ^ e ≤ C₁ * Λ ^ e :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPC0 hPCΛ e) hC₁0
      have hcl : C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) t ≤
          |C₃| * Λ * (R.growth t * p.thetaSeed) := by
        have hnn : 0 ≤ |C₃| * Λ * (R.growth t * p.thetaSeed) :=
          mul_nonneg (mul_nonneg (abs_nonneg _) hΛ0) hGT0
        rcases le_or_gt 0 (C₃ * Real.log p.N ^ C₃) with _ | hc
        · exact mul_le_mul hCL3 hes hes0 (mul_nonneg (abs_nonneg _) hΛ0)
        · exact (mul_nonpos_of_nonpos_of_nonneg hc.le hes0).trans hnn
      rcases le_or_gt 0 (B.nu κ p.N * lq.1 *
          (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) t)) with hG0 | hG0
      · have h2 : B.nu κ p.N * lq.1 * (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) t) ≤
            X * lmax * (|C₃| * Λ) := by
          calc B.nu κ p.N * lq.1 * (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) t)
              ≤ B.nu κ p.N * lq.1 * (|C₃| * Λ * (R.growth t * p.thetaSeed)) :=
                mul_le_mul_of_nonneg_left hcl (mul_nonneg hnu (Nat.cast_nonneg _))
            _ = X * lq.1 * (|C₃| * Λ) := by rw [hXd]; ring
            _ ≤ X * lmax * (|C₃| * Λ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hX0)
                  (mul_nonneg (abs_nonneg _) hΛ0)
        exact mul_le_mul h1 h2 hG0 (by positivity)
      · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hC₁0 (pow_nonneg hPC0 _)) hG0.le).trans
            (by positivity)
    have hda := nrs_s_lit3_5_aux_disp1_arith (l := lq.1) hN1 p.β_pos p.β_le hGg1 hΛ1
        hB0 hBm hlpos hl
      (norm_nonneg d) har' (hdρ.trans hρΛ)
    have hPKeq : PK j lq = KN Kop (B.xc t)
        (Layer.packet p.N lq.1 (R.X t) (Analysis.slotPhase lq.2)
          ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t)) := by
      rfl
    rw [hPKeq]
    refine (hgd.trans hda).trans ?_
    have h1 : Λ ^ e * Λ * Λ ^ 4 * Λ ≤ Λ ^ kmax := by
      calc Λ ^ e * Λ * Λ ^ 4 * Λ = Λ ^ (e + 6) := by ring
        _ ≤ Λ ^ kmax := hΛpow _ (by rw [hkmaxd])
    have h2 : Λ ^ e * Λ * p.gauge Cg ^ 4 * Λ ≤ Λ ^ e * Λ * Λ ^ 4 * Λ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG4Λ (by positivity)) hΛ0
    calc 18 * (C₁ * Λ ^ e * (X * lmax * (|C₃| * Λ))) * p.gauge Cg ^ 4 * lmax ^ 2 * Λ *
          p.N ^ (-(2 * p.β))
        = (18 * C₁ * |C₃| * lmax ^ 3) * (Λ ^ e * Λ * p.gauge Cg ^ 4 * Λ) * Z0 := by rw [hZ0]; ring
      _ ≤ (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * Z0 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h2.trans h1) hCdA) hZ00
  have hsumS : ‖∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j,
      (fderiv ℝ (PK j lq) d - fderiv ℝ (PK j lq) 0)‖ ≤
      Kβ * (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * Z0 := by
    refine (norm_sum_le _ _).trans ?_
    have hper : ∀ j ∈ Finset.range p.M, ‖∑ lq ∈ sj j,
        (fderiv ℝ (PK j lq) d - fderiv ℝ (PK j lq) 0)‖ ≤
        ((2 : ℝ) ^ Mβ + 1) * 2 * ((18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * Z0) := by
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
      calc ∑ lq ∈ sj j, ‖fderiv ℝ (PK j lq) d - fderiv ℝ (PK j lq) 0‖
          ≤ ∑ lq ∈ sj j, (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * Z0 := Finset.sum_le_sum (hpk j hj)
        _ = (sj j).card * ((18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * Z0) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ Mβ + 1) * 2 * ((18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * Z0) :=
          mul_le_mul_of_nonneg_right hcard hPk0
    have hcount : ((Finset.range p.M).card : ℝ) ≤ Mβ + 1 := by cas
    calc ∑ j ∈ Finset.range p.M, ‖∑ lq ∈ sj j, (fderiv ℝ (PK j lq) d - fderiv ℝ (PK j lq) 0)‖
        ≤ ∑ j ∈ Finset.range p.M,
          ((2 : ℝ) ^ Mβ + 1) * 2 * ((18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * Z0) :=
          Finset.sum_le_sum hper
      _ = (Finset.range p.M).card *
          (((2 : ℝ) ^ Mβ + 1) * 2 * ((18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * Z0)) := by
          norm_num
      _ ≤ (Mβ + 1) * (((2 : ℝ) ^ Mβ + 1) * 2 * ((18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * Z0)) :=
          mul_le_mul_of_nonneg_right hcount (mul_nonneg (by positivity) hPk0)
      _ = ((Mβ + 1) * ((2 : ℝ) ^ Mβ + 1) * 2) *
          ((18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * Z0) := by ring
      _ = Kβ * (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * Z0 := by rw [← hKβ]; ring
  have hcχ : ‖corrCoeffN Pr p R Nprev t •
      (fderiv ℝ (KN Kop (B.xc t) χ₀) d - fderiv ℝ (KN Kop (B.xc t) χ₀) 0)‖ ≤
      2 * Cχ * Λ ^ kmax * Z0 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hc := (hcorr p hpβ hNc R K Nprev hH hA t ht').1
    have hk : ‖fderiv ℝ (KN Kop (B.xc t) χ₀) d - fderiv ℝ (KN Kop (B.xc t) χ₀) 0‖ ≤ Cχ + Cχ :=
      (norm_sub_le _ _).trans (add_le_add (hKχ (B.xc t) hxc d hdR) (hKχ (B.xc t) hxc 0 h0R))
    have h22 : p.N ^ (-((2 : ℕ) : ℝ)) ≤ p.N ^ (-(2 * p.β)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith only [p.β_le])
    have hΛk1 : 1 ≤ Λ ^ kmax := one_le_pow₀ hΛ1
    calc |corrCoeffN Pr p R Nprev t| * ‖fderiv ℝ (KN Kop (B.xc t) χ₀) d -
          fderiv ℝ (KN Kop (B.xc t) χ₀) 0‖
        ≤ (B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-((2 : ℕ) : ℝ))) * (Cχ + Cχ) :=
          mul_le_mul hc hk (norm_nonneg _) (by positivity)
      _ ≤ (B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(2 * p.β))) * (Cχ + Cχ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h22 hX0) (by positivity)
      _ = 2 * Cχ * 1 * Z0 := by rw [hZ0, hXd]; ring
      _ ≤ 2 * Cχ * Λ ^ kmax * Z0 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛk1 (by positivity)) hZ00
  have hnode := hres p hpβ hN1' R K Nprev tv T δ hH hA hsel hΛR hramp hTτ t ht
  have hsplit : fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ t) d +
      R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t • Layer.shearCLM (R.xi p.N t)
      = (fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ t) 0 + R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t •
        Layer.shearCLM (R.xi p.N t))
        + ((∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, (fderiv ℝ (PK j lq) d - fderiv ℝ (PK j lq) 0))
          + corrCoeffN Pr p R Nprev t •
            (fderiv ℝ (KN Kop (B.xc t) χ₀) d - fderiv ℝ (KN Kop (B.xc t) χ₀) 0)) := by
    rw [hderiv d hdR, hderiv 0 h0R, smul_sub]
    simp only [Finset.sum_sub_distrib]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add hnode ((norm_add_le _ _).trans (add_le_add hsumS hcχ))).trans ?_
  have hσ0 : 0 ≤ sigmaNext κ Pr p R Nprev T := Real.sqrt_nonneg _
  set S : ℝ := sigmaNext κ Pr p R Nprev T * p.N ^ (-(3 * p.β / 2)) with hS
  have hS0 : 0 ≤ S := mul_nonneg hσ0 (Real.rpow_nonneg hNpos.le _)
  have hΛk : Λ ^ kmax = 2 ^ kmax * Real.log p.N ^ ((kmax : ℝ) * E₀) := by
    rw [hΛ, mul_pow, Layer.rpow_pow_eq_rpow_nat_mul hlog]
  have hAexp : A ≤ Cfin := by rw [hCfin]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hlgA : C1r * Real.log p.N ^ C1r ≤ A * Real.log p.N ^ Cfin :=
    (BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (le_of_eq hAdef.symm) hlog).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog hAexp) hA0)
  have hlgK : Real.log p.N ^ ((kmax : ℝ) * E₀) ≤ Real.log p.N ^ Cfin :=
    Real.rpow_le_rpow_of_exponent_le hlog
      (by rw [hCfin]; exact (le_max_right _ _).trans (le_max_right _ _))
  have hlgF0 : 0 ≤ Real.log p.N ^ Cfin := Real.rpow_nonneg hlog0 _
  have hdisp_tot : Kβ * (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * Z0 + 2 * Cχ * Λ ^ kmax * Z0 ≤
      (96 * 2 ^ kmax * Cdisp) * Real.log p.N ^ Cfin * S := by
    have h1 : Kβ * (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * Z0 + 2 * Cχ * Λ ^ kmax * Z0 =
        Cdisp * Λ ^ kmax * Z0 := by
      rw [hCdisp]; ring
    rw [h1, hΛk]
    calc Cdisp * (2 ^ kmax * Real.log p.N ^ ((kmax : ℝ) * E₀)) * Z0
        ≤ Cdisp * (2 ^ kmax * Real.log p.N ^ Cfin) * (96 * S) := by
          rw [hS]
          exact mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlgK (by positivity)) hCdisp0)
            (by rw [← mul_assoc]; exact hZtail) hZ00 (by positivity)
      _ = (96 * 2 ^ kmax * Cdisp) * Real.log p.N ^ Cfin * S := by ring
  have hnode' : C1r * Real.log p.N ^ C1r * sigmaNext κ Pr p R Nprev T * p.N ^ (-(3 * p.β / 2)) ≤
      A * Real.log p.N ^ Cfin * S := by
    rw [hS, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlgA hσ0)
        (Real.rpow_nonneg hNpos.le _)
  have hCfin1 : A + 96 * 2 ^ kmax * Cdisp ≤ Cfin := by rw [hCfin]; exact le_max_left _ _
  calc C1r * Real.log p.N ^ C1r * sigmaNext κ Pr p R Nprev T * p.N ^ (-(3 * p.β / 2)) +
        (Kβ * (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * Z0 + 2 * Cχ * Λ ^ kmax * Z0)
      ≤ A * Real.log p.N ^ Cfin * S + (96 * 2 ^ kmax * Cdisp) * Real.log p.N ^ Cfin * S :=
        add_le_add hnode' hdisp_tot
    _ = (A + 96 * 2 ^ kmax * Cdisp) * (Real.log p.N ^ Cfin * S) := by ring
    _ ≤ Cfin * (Real.log p.N ^ Cfin * S) := mul_le_mul_of_nonneg_right hCfin1 (mul_nonneg hlgF0 hS0)
    _ = Cfin * Real.log p.N ^ Cfin * sigmaNext κ Pr p R Nprev T * p.N ^ (-(3 * p.β / 2)) := by
      rw [hS]; ring

/-- The shear along `ξ` has no component along multiples of `ξ`. -/
private theorem ncx_s_lit3_5_aux_cross_vanish (ξ w : R2) (a c₁ c₂ : ℝ) :
    inner ℝ (c₁ • ξ) ((a • Layer.shearCLM (c₂ • ξ)) w) = 0 := by
  rw [smul_apply, inner_smul_right, real_inner_smul_left]
  unfold Layer.shearCLM
  rw [smul_apply, ContinuousLinearMap.smulRight_apply, inner_smul_right, inner_smul_right,
    Tower.frame2D_facts_aux_perp_smul, inner_smul_right, Tower.frame2D_facts_aux_inner_self_perp]
  ring

/-- `|⟨a, A v⟩| ≤ ‖A‖ |v|` for `|a| ≤ 1`. -/
private theorem nrw_s_lit3_5_aux_inner_opv {a : R2} (ha : ‖a‖ ≤ 1) (A : R2 →L[ℝ] R2) (v : R2) :
    |inner ℝ a (A v)| ≤ ‖A‖ * ‖v‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc ‖a‖ * ‖A v‖ ≤ 1 * (‖A‖ * ‖v‖) := mul_le_mul ha (A.le_opNorm v) (norm_nonneg _) zero_le_one
    _ = ‖A‖ * ‖v‖ := one_mul _

/-- The normal row of the layer velocity gradient after removing the shear,
`⟨ξ̂, (Dv + Ω shear(ξ)) v⟩`, is at most `C (log N) ^ C ν growth θ_seed (N ^ (-1 + 2β) + N |d|) |v|`
near the node. -/
private theorem nrw_s_lit3_5_aux_mainRowX (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ u ∈ Icc B.tIn B.τ, ∀ d : R2, ‖d‖ ≤ p.N ^ (-2 + 9 / 4 * p.β) → ∀ v : R2,
        |inner ℝ ((‖R.xi p.N u‖)⁻¹ • R.xi p.N u)
            ((fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ u) d +
                R.Omega p.N (ramp Pr B Nprev) p.thetaSeed u • Layer.shearCLM (R.xi p.N u)) v)| ≤
          C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth u * p.thetaSeed)) *
            (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖) * ‖v‖ := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, 0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨Ni, C₁, C₃, eJ, hC₁0, hinst⟩ := layer_node_census_s_cyl_3_aux_inst g Kop hK Pr β Cg hCg 3
  obtain ⟨Nc, hcorr⟩ := corrector_small_N g Pr β Cg hCg 2
  obtain ⟨Cχ, hCχ0, hKχ⟩ := nrs_s_lit3_5_aux_corrvel_at g hK χ₀ hχ
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set lmax : ℝ := (2 : ℝ) ^ Mβ with hlmaxd
  have hlmax1 : 1 ≤ lmax := one_le_pow₀ (by norm_num)
  set Kβ : ℝ := (Mβ + 1) * ((2 : ℝ) ^ Mβ + 1) * 2 with hKβ
  have hKβ0 : 0 ≤ Kβ := by positivity
  have hR0 : 0 < g.R₀ := g.R₀_pos
  obtain ⟨Nρ, hNρ⟩ := Layer.polylog_absorb (2 / g.R₀) 0 (2 * β) (by linarith)
  set E₀ : ℝ := Cg + |C₃| + 1 with hE₀
  have hE₀1 : 1 ≤ E₀ := by have := abs_nonneg C₃; rw [hE₀]; linarith
  set kmax : ℕ := eJ + 8 with hkmaxd
  have hCdA : 0 ≤ 18 * C₁ * |C₃| * lmax ^ 3 := by positivity
  set Cone : ℝ := Kβ * (18 * C₁ * |C₃| * lmax ^ 3) + Cχ with hCone
  have hCone0 : 0 ≤ Cone := by rw [hCone]; positivity
  set Cfin : ℝ := max (2 ^ kmax * Cone) (kmax * E₀) with hCfin
  clear_value Cfin Cone kmax E₀ Kβ lmax Mβ
  refine ⟨max Ni (max Nc Nρ), Cfin, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA u hu d hd v
  simp only [max_le_iff] at hpN
  obtain ⟨hNi, hNc, hNρ'⟩ := hpN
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
    unfold Layer.LayerParams.gauge; exact hLE Cg (by rw [hE₀]; linarith [habs0])
  have hPCΛ : p.gammaStar + K.CX ≤ Λ := by
    have h1 : p.gammaStar + K.CX ≤ 2 * p.gauge Cg := by linarith only [hG.gammaStar, hG.CX]
    have h2 : p.gauge Cg ≤ Real.log p.N ^ E₀ := by
      unfold Layer.LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlog
          (by rw [hE₀]; linarith [habs0])
    rw [hΛ]; linarith
  have hCL3 : C₃ * Real.log p.N ^ C₃ ≤ |C₃| * Λ :=
    (BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (show max C₃ 0 ≤
      |C₃| from max_le (le_abs_self _) (abs_nonneg _)) hlog).trans
      (mul_le_mul_of_nonneg_left (hLE |C₃| (by rw [hE₀]; linarith)) (abs_nonneg _))
  have hΛpow : ∀ k : ℕ, k ≤ kmax → Λ ^ k ≤ Λ ^ kmax := fun k hk ↦ pow_le_pow_right₀ hΛ1 hk
  have hG4Λ : p.gauge Cg ^ 4 ≤ Λ ^ 4 := pow_le_pow_left₀ hGg0 hGΛ 4
  have hCXΛ : K.CX ≤ Λ := hG.CX.trans hGΛ
  have hr0Λ : g.r₀⁻¹ ≤ Λ := hH.r0_gauge.2.trans hGΛ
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
  have hdγℓ : ‖d‖ ≤ p.gammaStar * p.ell := by
    unfold Layer.LayerParams.ell
    calc ‖d‖ ≤ p.N ^ (-(2 * p.β)) := hdβ
      _ = 1 * p.N ^ (-(2 * p.β)) := (one_mul _).symm
      _ ≤ p.gammaStar * p.N ^ (-(2 * p.β)) :=
        mul_le_mul_of_nonneg_right hγ1 (Real.rpow_nonneg hNpos.le _)
  have hd0 : 0 ≤ ‖d‖ := norm_nonneg _
  obtain ⟨hgrad, hxi⟩ := layer_node_census_s_cyl_3_xL5_gradV R p.N u
  set a : R2 := (‖R.xi p.N u‖)⁻¹ • R.xi p.N u with had
  have hxi0 : 0 < ‖R.xi p.N u‖ := by
    rw [← hxi, norm_smul, Real.norm_eq_abs, abs_of_pos hNpos, hgrad]
    exact mul_pos hNpos (lt_of_lt_of_le (by positivity) (hH.stretch u hu).1)
  have ha1 : ‖a‖ ≤ 1 := by
    rw [had, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxi0.ne']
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
  have hderiv : ∀ y : R2, ‖y‖ ≤ g.R₀ / 2 → fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ u) y =
      (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, fderiv ℝ (PK j lq) y) +
        corrCoeffN Pr p R Nprev u • fderiv ℝ (KN Kop (B.xc u) χ₀) y := by
    intro y hy
    rw [hUfun]
    have h1 : HasFDerivAt (fun y ↦ ∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, PK j lq y)
        (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, fderiv ℝ (PK j lq) y) y :=
      HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun lq _ ↦ (hPKd j lq y hy).hasFDerivAt
    have h2 := (hCVd y hy).hasFDerivAt.const_smul (corrCoeffN Pr p R Nprev u)
    exact (h1.add h2).fderiv
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
  have hPk0 : 0 ≤ (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax *
      (X * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖)) * ‖v‖ := by positivity
  have hpk : ∀ j ∈ Finset.range p.M, ∀ lq ∈ sj j,
      |inner ℝ a ((fderiv ℝ (PK j lq) d) v)| ≤ (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax *
          (X * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖)) * ‖v‖ := by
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
      rw [hzero, fderiv_const_apply]; simp only [zero_apply, inner_zero_right, abs_zero]; exact hPk0
    have hJ := hinst p hpβ hNi R K Nprev hH hA (j + 1) hpos hjM u hu lq.1 lq.2 hlpos ‖d‖ hd0 hdγℓ
    have hdiff : ∀ y : R2, ‖y‖ ≤ ‖d‖ → DifferentiableAt ℝ (KN Kop (B.xc u)
        (Layer.packet p.N lq.1 (R.X u) (Analysis.slotPhase lq.2)
          ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 u))) y :=
      fun y hy ↦ layer_node_census_s_cyl_3_xL5_KN_diffAt g hK (B.xc u) hxc (hadm j lq.1 lq.2)
        y (hy.trans hdR)
    have hB0 : 0 ≤ C₁ * (p.gammaStar + K.CX) ^ eJ *
        (B.nu κ p.N * lq.1 * (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) u)) := by
      have h := hJ.scal 0 (by simp) 0 (by omega)
      rw [pow_zero, mul_one] at h
      exact (norm_nonneg _).trans h
    have hNl0 : 0 ≤ p.N * lq.1 := by positivity
    obtain ⟨hε0, hε⟩ := layer_node_census_s_cyl_3_xL5_epsK (β := p.β)
        (G := p.gauge Cg) hN1 hGg1 hlpos
    have hgd := nrs_s_lit3_5_aux_grad_disp hJ (by norm_num) hdiff d le_rfl
    have hsh := hJ.shear_node
    have hPKeq : PK j lq = KN Kop (B.xc u)
        (Layer.packet p.N lq.1 (R.X u) (Analysis.slotPhase lq.2)
          ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 u)) := by
      rfl
    set Sg := ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 u 0) •
      (Real.cos (Analysis.slotPhase lq.2) • Layer.shearCLM (p.N • Layer.gradV (R.X u) 0)) with hSg
    have hvan : inner ℝ a (Sg v) = 0 := by
      rw [hSg, had, ← hxi, hgrad]
      simp only [smul_smul]
      exact ncx_s_lit3_5_aux_cross_vanish (R.xiN u) _ _ _ _
    have hsplitPK : fderiv ℝ (PK j lq) d = (fderiv ℝ (PK j lq) d - fderiv ℝ (PK j lq) 0) +
        (fderiv ℝ (PK j lq) 0 - Sg) + Sg := by abel
    rw [hsplitPK, add_apply, add_apply, inner_add_right, inner_add_right, hvan, add_zero]
    refine (abs_add_le _ _).trans ?_
    have h1 : |inner ℝ a ((fderiv ℝ (PK j lq) d - fderiv ℝ (PK j lq) 0) v)| ≤
        2 * (C₁ * (p.gammaStar + K.CX) ^ eJ *
          (B.nu κ p.N * lq.1 * (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) u)) *
          ((p.N * lq.1) + (2 * p.N * lq.1) ^ 2 *
            ((2 * p.N * lq.1) * ((p.N ^ (2 * p.β) * p.gauge Cg) / (p.N * lq.1)) ^ (3 + 1))) *
            ‖d‖) * ‖v‖ := by
      refine (nrw_s_lit3_5_aux_inner_opv ha1 _ v).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hv0
      rw [hPKeq]; exact hgd
    have h2 : |inner ℝ a ((fderiv ℝ (PK j lq) 0 - Sg) v)| ≤
        C₁ * (p.gammaStar + K.CX) ^ eJ *
          (B.nu κ p.N * lq.1 * (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) u)) *
          ((p.N ^ (2 * p.β) * p.gauge Cg + hessSize (R.X u) + g.r₀⁻¹) / (p.N * lq.1) +
            (2 * p.N * lq.1) * ((p.N ^ (2 * p.β) * p.gauge Cg) / (p.N * lq.1)) ^
              (3 + 1)) * ‖v‖ := by
      refine (nrw_s_lit3_5_aux_inner_opv ha1 _ v).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hv0
      rw [hPKeq, hSg]; exact hsh
    refine (add_le_add h1 h2).trans ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hv0
    have hes : envScale p R (j + 1) u ≤ R.growth u * p.thetaSeed := by
      unfold envScale
      refine mul_le_of_le_one_right hGT0 (Real.rpow_le_one_of_one_le_of_nonpos hN1 ?_)
      have : (0 : ℝ) ≤ (((j + 1 : ℕ) : ℝ) - 1) := by
        push_cast; linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      exact neg_nonpos.mpr (mul_nonneg p.β_pos.le this)
    have hes0 : 0 ≤ envScale p R (j + 1) u := by
      unfold envScale; exact mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)
    have hBm : C₁ * (p.gammaStar + K.CX) ^ eJ *
        (B.nu κ p.N * lq.1 * (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) u))
        ≤ C₁ * Λ ^ eJ * (X * lmax * (|C₃| * Λ)) := by
      have h1 : C₁ * (p.gammaStar + K.CX) ^ eJ ≤ C₁ * Λ ^ eJ :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPC0 hPCΛ eJ) hC₁0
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
    set Bv : ℝ := C₁ * (p.gammaStar + K.CX) ^ eJ *
        (B.nu κ p.N * lq.1 * (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) u))
    set εK := (2 * p.N * lq.1) * ((p.N ^ (2 * p.β) * p.gauge Cg) / (p.N * lq.1)) ^ (3 + 1) with hεK
    have hG4 : 1 ≤ p.gauge Cg ^ 4 := one_le_pow₀ hGg1
    have hl1 : (1 : ℝ) ≤ lq.1 := by exact_mod_cast hlpos
    have hBm0 : 0 ≤ C₁ * Λ ^ eJ * (X * lmax * (|C₃| * Λ)) := by positivity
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
    have hhess : hessSize (R.X u) ≤ 4 * K.CX :=
      layer_node_census_s_cyl_3_xL5_hess g (R.X u) p.M p.gammaStar K.CX _ hph hXs
    have hN2β1 : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith only [p.β_pos])
    have hN2β0 : 0 ≤ p.N ^ (2 * p.β) := Real.rpow_nonneg hNpos.le _
    have hΛ4 : Λ ≤ Λ ^ 4 := by
      calc Λ = Λ ^ 1 := (pow_one Λ).symm
        _ ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ1 (by norm_num)
    have hB2 : (p.N ^ (2 * p.β) * p.gauge Cg + hessSize (R.X u) + g.r₀⁻¹) / (p.N * lq.1) + εK ≤
        8 * Λ ^ 4 * p.N ^ (2 * p.β - 1) := by
      have hnum : p.N ^ (2 * p.β) * p.gauge Cg + hessSize (R.X u) + g.r₀⁻¹ ≤
          6 * Λ ^ 4 * p.N ^ (2 * p.β) := by
        have h1 : p.N ^ (2 * p.β) * p.gauge Cg ≤ p.N ^ (2 * p.β) * Λ ^ 4 :=
          mul_le_mul_of_nonneg_left (hGΛ.trans hΛ4) hN2β0
        have h2 : hessSize (R.X u) ≤ 4 * Λ ^ 4 * p.N ^ (2 * p.β) := by
          calc hessSize (R.X u) ≤ 4 * K.CX := hhess
            _ ≤ 4 * Λ ^ 4 := by linarith [hCXΛ.trans hΛ4]
            _ = 4 * Λ ^ 4 * 1 := (mul_one _).symm
            _ ≤ 4 * Λ ^ 4 * p.N ^ (2 * p.β) := mul_le_mul_of_nonneg_left hN2β1 (by positivity)
        have h3 : g.r₀⁻¹ ≤ Λ ^ 4 * p.N ^ (2 * p.β) := by
          calc g.r₀⁻¹ ≤ Λ ^ 4 := hr0Λ.trans hΛ4
            _ = Λ ^ 4 * 1 := (mul_one _).symm
            _ ≤ Λ ^ 4 * p.N ^ (2 * p.β) := mul_le_mul_of_nonneg_left hN2β1 (by positivity)
        linarith
      have hdiv : (p.N ^ (2 * p.β) * p.gauge Cg + hessSize (R.X u) + g.r₀⁻¹) / (p.N * lq.1) ≤
          6 * Λ ^ 4 * p.N ^ (2 * p.β - 1) := by
        rw [div_le_iff₀ (by positivity)]
        calc p.N ^ (2 * p.β) * p.gauge Cg + hessSize (R.X u) + g.r₀⁻¹ ≤
              6 * Λ ^ 4 * p.N ^ (2 * p.β) := hnum
          _ = 6 * Λ ^ 4 * (p.N ^ (2 * p.β - 1) * p.N) * 1 := by
              rw [show p.N ^ (2 * p.β - 1) * p.N =
                  p.N ^ (2 * p.β - 1) * p.N ^ (1 : ℝ) by rw [Real.rpow_one],
                ← Real.rpow_add hNpos]; ring_nf
          _ ≤ 6 * Λ ^ 4 * (p.N ^ (2 * p.β - 1) * p.N) * lq.1 := by gcongr
          _ = 6 * Λ ^ 4 * p.N ^ (2 * p.β - 1) * (p.N * lq.1) := by ring
      have hεb : εK ≤ 2 * Λ ^ 4 * p.N ^ (2 * p.β - 1) := by
        calc εK ≤ 2 * p.gauge Cg ^ 4 * p.N ^ (8 * p.β - 3) := by rw [hεK]; exact hε
          _ ≤ 2 * Λ ^ 4 * p.N ^ (2 * p.β - 1) := by
              have : p.N ^ (8 * p.β - 3) ≤ p.N ^ (2 * p.β - 1) :=
                Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [p.β_le])
              gcongr
      linarith
    have hstep1 : 2 * (Bv * ((p.N * lq.1) + (2 * p.N * lq.1) ^ 2 * εK) * ‖d‖) ≤
        2 * ((C₁ * Λ ^ eJ * (X * lmax * (|C₃| * Λ))) *
          (9 * p.gauge Cg ^ 4 * lmax ^ 2 * p.N) * ‖d‖) := by
      have := mul_le_mul hBm hA2 (by positivity) hBm0
      have h3 := mul_le_mul_of_nonneg_right this hd0
      linarith
    have hhess0 : 0 ≤ hessSize (R.X u) := by unfold hessSize; positivity
    have hr00 : 0 ≤ g.r₀⁻¹ := inv_nonneg.mpr g.r₀_pos.le
    have hbr0 : 0 ≤ (p.N ^ (2 * p.β) * p.gauge Cg + hessSize (R.X u) + g.r₀⁻¹) /
        (p.N * lq.1) + εK :=
      add_nonneg (div_nonneg (by positivity) hNl0) hε0
    have hstep2 :
        Bv * ((p.N ^ (2 * p.β) * p.gauge Cg + hessSize (R.X u) + g.r₀⁻¹) / (p.N * lq.1) + εK) ≤
        (C₁ * Λ ^ eJ * (X * lmax * (|C₃| * Λ))) * (8 * Λ ^ 4 * p.N ^ (2 * p.β - 1)) :=
      mul_le_mul hBm hB2 hbr0 hBm0
    refine (add_le_add hstep1 hstep2).trans ?_
    have h1 : Λ ^ eJ * Λ * Λ ^ 4 ≤ Λ ^ kmax := by
      calc Λ ^ eJ * Λ * Λ ^ 4 = Λ ^ (eJ + 5) := by ring
        _ ≤ Λ ^ kmax := hΛpow _ (by rw [hkmaxd]; omega)
    have h2 : Λ ^ eJ * Λ * p.gauge Cg ^ 4 ≤ Λ ^ kmax :=
      (mul_le_mul_of_nonneg_left hG4Λ (by positivity)).trans h1
    have hN2 : p.N ^ (2 * p.β - 1) = p.N ^ (-1 + 2 * p.β) := by ring_nf
    have hlm : lmax ≤ lmax ^ 3 := by
      calc lmax = lmax ^ 1 := (pow_one _).symm
        _ ≤ lmax ^ 3 := pow_le_pow_right₀ hlmax1 (by norm_num)
    calc 2 * ((C₁ * Λ ^ eJ * (X * lmax * (|C₃| * Λ))) *
          (9 * p.gauge Cg ^ 4 * lmax ^ 2 * p.N) * ‖d‖) +
          (C₁ * Λ ^ eJ * (X * lmax * (|C₃| * Λ))) * (8 * Λ ^ 4 * p.N ^ (2 * p.β - 1))
        = (18 * C₁ * |C₃| * lmax ^ 3) * (Λ ^ eJ * Λ * p.gauge Cg ^ 4) * (X * (p.N * ‖d‖)) +
          (8 * C₁ * |C₃| * lmax) * (Λ ^ eJ * Λ * Λ ^ 4) * (X * p.N ^ (-1 + 2 * p.β)) := by
            rw [hN2]; ring
      _ ≤ (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * (X * (p.N * ‖d‖)) +
          (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * (X * p.N ^ (-1 + 2 * p.β)) := by
          have ha' : (18 * C₁ * |C₃| * lmax ^ 3) * (Λ ^ eJ * Λ * p.gauge Cg ^ 4) *
              (X * (p.N * ‖d‖)) ≤
              (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * (X * (p.N * ‖d‖)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCdA) (by positivity)
          have hb' : (8 * C₁ * |C₃| * lmax) * (Λ ^ eJ * Λ * Λ ^ 4) * (X * p.N ^ (-1 + 2 * p.β)) ≤
              (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * (X * p.N ^ (-1 + 2 * p.β)) := by
            have hcc : 0 ≤ C₁ * |C₃| := mul_nonneg hC₁0 habs0
            have hc : 8 * C₁ * |C₃| * lmax ≤ 18 * C₁ * |C₃| * lmax ^ 3 := by
              calc 8 * C₁ * |C₃| * lmax = (8 * (C₁ * |C₃|)) * lmax := by ring
                _ ≤ (18 * (C₁ * |C₃|)) * lmax ^ 3 :=
                    mul_le_mul (by linarith [hcc]) hlm (zero_le_one.trans hlmax1) (by positivity)
                _ = 18 * C₁ * |C₃| * lmax ^ 3 := by ring
            have hΛe0 : 0 ≤ Λ ^ eJ * Λ * Λ ^ 4 := by positivity
            have hW : 0 ≤ X * p.N ^ (-1 + 2 * p.β) := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul hc h1 hΛe0 hCdA) hW
          exact add_le_add ha' hb'
      _ = (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax *
          (X * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖)) := by ring
  set Q : ℝ := (18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax *
      (X * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖)) * ‖v‖ with hQ
  have hsumS : |inner ℝ a ((∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, fderiv ℝ (PK j lq) d) v)| ≤
      Kβ * Q := by
    rw [sum_apply]
    refine (layer_node_census_s_cyl_3_xL5_inner_sum _ _ _).trans ?_
    have hper : ∀ j ∈ Finset.range p.M, |inner ℝ a ((∑ lq ∈ sj j, fderiv ℝ (PK j lq) d) v)| ≤
        ((2 : ℝ) ^ Mβ + 1) * 2 * Q := by
      intro j hj
      rw [sum_apply]
      refine (layer_node_census_s_cyl_3_xL5_inner_sum _ _ _).trans ?_
      have hjM : j + 1 ≤ p.M := by have := Finset.mem_range.1 hj; omega
      have hcard : ((sj j).card : ℝ) ≤ (2 ^ Mβ + 1) * 2 := by
        obtain ⟨-, hLb, -⟩ := piece_bands_ring Pr p R Nprev (j + 1) (by omega)
        simp only [hsj]
        rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
        have : (piece Pr p R Nprev (j + 1)).om.L + 1 ≤ 2 ^ Mβ + 1 := by
          have := hLb.trans (Nat.pow_le_pow_right (by norm_num) (by omega : j + 1 ≤ Mβ)); omega
        exact_mod_cast Nat.mul_le_mul_right 2 this
      calc ∑ lq ∈ sj j, |inner ℝ a ((fderiv ℝ (PK j lq) d) v)| ≤ ∑ _ ∈ sj j,
            Q := Finset.sum_le_sum (hpk j hj)
        _ = (sj j).card * Q := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ Mβ + 1) * 2 * Q := mul_le_mul_of_nonneg_right hcard hPk0
    have hcount : ((Finset.range p.M).card : ℝ) ≤ Mβ + 1 := by cas
    calc ∑ j ∈ Finset.range p.M, |inner ℝ a ((∑ lq ∈ sj j, fderiv ℝ (PK j lq) d) v)|
        ≤ ∑ j ∈ Finset.range p.M, ((2 : ℝ) ^ Mβ + 1) * 2 * Q := Finset.sum_le_sum hper
      _ = (Finset.range p.M).card * (((2 : ℝ) ^ Mβ + 1) * 2 * Q) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Mβ + 1) * (((2 : ℝ) ^ Mβ + 1) * 2 * Q) :=
        mul_le_mul_of_nonneg_right hcount (mul_nonneg (by positivity) hPk0)
      _ = ((Mβ + 1) * ((2 : ℝ) ^ Mβ + 1) * 2) * Q := by ring
      _ = Kβ * Q := by rw [← hKβ]
  have hcχ : |inner ℝ a ((corrCoeffN Pr p R Nprev u • fderiv ℝ (KN Kop (B.xc u) χ₀) d) v)| ≤
      Cχ * (X * p.N ^ (-1 + 2 * p.β)) * ‖v‖ := by
    refine (nrw_s_lit3_5_aux_inner_opv ha1 _ v).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hv0
    rw [norm_smul, Real.norm_eq_abs]
    have hc := (hcorr p hpβ hNc R K Nprev hH hA u hu).1
    have hk := hKχ (B.xc u) hxc d hdR
    have h22 : p.N ^ (-((2 : ℕ) : ℝ)) ≤ p.N ^ (-1 + 2 * p.β) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith only [p.β_pos])
    calc |corrCoeffN Pr p R Nprev u| * ‖fderiv ℝ (KN Kop (B.xc u) χ₀) d‖
        ≤ (B.nu κ p.N * (R.growth u * p.thetaSeed) * p.N ^ (-((2 : ℕ) : ℝ))) * Cχ :=
          mul_le_mul hc hk (norm_nonneg _) (by positivity)
      _ ≤ (B.nu κ p.N * (R.growth u * p.thetaSeed) * p.N ^ (-1 + 2 * p.β)) * Cχ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h22 (mul_nonneg hnu hGT0)) hCχ0
      _ = Cχ * (X * p.N ^ (-1 + 2 * p.β)) := by rw [hXd]; ring
  have hΩvan :
      inner ℝ a ((R.Omega p.N (ramp Pr B Nprev) p.thetaSeed u • Layer.shearCLM (R.xi p.N u)) v) =
      0 := by
    rw [had, ← hxi, hgrad]
    simp only [smul_smul]
    exact ncx_s_lit3_5_aux_cross_vanish (R.xiN u) _ _ _ _
  rw [hderiv d hdR, add_apply, add_apply, inner_add_right, inner_add_right, hΩvan, add_zero]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add hsumS hcχ).trans ?_
  have hΛk : Λ ^ kmax = 2 ^ kmax * Real.log p.N ^ ((kmax : ℝ) * E₀) := by
    rw [hΛ, mul_pow, Layer.rpow_pow_eq_rpow_nat_mul hlog]
  have hlgK : Real.log p.N ^ ((kmax : ℝ) * E₀) ≤ Real.log p.N ^ Cfin :=
    Real.rpow_le_rpow_of_exponent_le hlog (by rw [hCfin]; exact le_max_right _ _)
  have hlgF0 : 0 ≤ Real.log p.N ^ Cfin := Real.rpow_nonneg hlog0 _
  have hCfin1 : 2 ^ kmax * Cone ≤ Cfin := by rw [hCfin]; exact le_max_left _ _
  have hΛkle : Λ ^ kmax ≤ 2 ^ kmax * Real.log p.N ^ Cfin := by
    rw [hΛk]; exact mul_le_mul_of_nonneg_left hlgK (by positivity)
  have hW0 : 0 ≤ X * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖) := by positivity
  have hW1 : X * p.N ^ (-1 + 2 * p.β) ≤ X * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖) := by
    have h0 : 0 ≤ X * (p.N * ‖d‖) := by positivity
    have hex : X * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖) = X * p.N ^ (-1 + 2 * p.β) +
        X * (p.N * ‖d‖) := by ring
    rw [hex]; linarith only [h0]
  have h2k1 : (1 : ℝ) ≤ 2 ^ kmax * Real.log p.N ^ Cfin :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (Real.one_le_rpow hlog (by rw [hCfin]; exact le_trans (by positivity) (le_max_right _ _)))
  have hcore :
      Kβ * ((18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * (X * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖))) +
      Cχ * (X * p.N ^ (-1 + 2 * p.β)) ≤
      Cfin * Real.log p.N ^ Cfin * X * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖) := by
    calc Kβ * ((18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * (X * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖))) +
          Cχ * (X * p.N ^ (-1 + 2 * p.β))
        ≤ Kβ * ((18 * C₁ * |C₃| * lmax ^ 3) * (2 ^ kmax * Real.log p.N ^ Cfin) *
          (X * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖))) +
          Cχ * ((2 ^ kmax * Real.log p.N ^ Cfin) * (X * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖))) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛkle hCdA) hW0) hKβ0
          · refine mul_le_mul_of_nonneg_left ?_ hCχ0
            calc X * p.N ^ (-1 + 2 * p.β) ≤
                  1 * (X * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖)) := by rw [one_mul]; exact hW1
              _ ≤ (2 ^ kmax * Real.log p.N ^ Cfin) * (X * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖)) :=
                mul_le_mul_of_nonneg_right h2k1 hW0
      _ = (2 ^ kmax * Cone) * Real.log p.N ^ Cfin * (X * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖)) := by
        rw [hCone]; ring
      _ ≤ Cfin * Real.log p.N ^ Cfin * (X * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCfin1 hlgF0) hW0
      _ = Cfin * Real.log p.N ^ Cfin * X * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖) := by ring
  calc Kβ * Q + Cχ * (X * p.N ^ (-1 + 2 * p.β)) * ‖v‖
      = (Kβ * ((18 * C₁ * |C₃| * lmax ^ 3) * Λ ^ kmax * (X * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖))) +
        Cχ * (X * p.N ^ (-1 + 2 * p.β))) * ‖v‖ := by
        linarith
    _ ≤ (Cfin * Real.log p.N ^ Cfin * X * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖)) * ‖v‖ :=
      mul_le_mul_of_nonneg_right hcore hv0

/-- The normal row of the layer velocity gradient near the node, after the shear is removed, is at
most `C (log N) ^ C (|Ω| N ^ (-1 + 4β) + N ^ β gauge (N ^ (-1 + 2β) + N |d|)) |v|`. -/
theorem vLayer_nodeNormalRow_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ u ∈ Icc B.tIn B.τ, ∀ d : R2, ‖d‖ ≤ p.N ^ (-2 + 9 / 4 * p.β) → ∀ v : R2,
        |inner ℝ ((‖R.xi p.N u‖)⁻¹ • R.xi p.N u)
            ((fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ u) d +
                R.Omega p.N (ramp Pr B Nprev) p.thetaSeed u • Layer.shearCLM (R.xi p.N u)) v)| ≤
          C * Real.log p.N ^ C *
            (|R.Omega p.N (ramp Pr B Nprev) p.thetaSeed u| * p.N ^ (-1 + 4 * p.β) +
              (p.N ^ p.β * p.gauge Cg) * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖)) * ‖v‖ := by
  classical
  obtain ⟨Nthr, C, h⟩ := nrw_s_lit3_5_aux_mainRowX g Kop hK Pr β Cg hCg χ₀ hχ
  refine ⟨Nthr, max (64 * max C 0) (max C 0), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA u hu d hd v
  have hb := h p hpβ hpN R K Nprev hH hA u hu d hd v
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
  have hNpos : 0 < p.N := p.N_pos
  have hlog0 : 0 ≤ Real.log p.N :=
    Real.log_nonneg (le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hH.gauge.N_ge)
  have hkey := nodeAmp_le_gauge_ring p R K Nprev Cg C hCg hH hA hu
  set Cu : ℝ := max (64 * max C 0) (max C 0)
  have hW0 : 0 ≤ p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖ := by positivity
  have hΩ0 : 0 ≤ Cu * Real.log p.N ^ Cu *
      (|R.Omega p.N (ramp Pr B Nprev) p.thetaSeed u| * p.N ^ (-1 + 4 * p.β)) := by
    positivity
  calc |inner ℝ ((‖R.xi p.N u‖)⁻¹ • R.xi p.N u)
          ((fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ u) d + R.Omega p.N (ramp Pr B Nprev) p.thetaSeed
            u • Layer.shearCLM (R.xi p.N u)) v)|
      ≤ C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth u * p.thetaSeed)) *
        (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖) * ‖v‖ := hb
    _ ≤ Cu * Real.log p.N ^ Cu * (p.N ^ p.β * p.gauge Cg) *
        (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkey hW0) hv0
    _ ≤ (Cu * Real.log p.N ^ Cu *
        (|R.Omega p.N (ramp Pr B Nprev) p.thetaSeed u| * p.N ^ (-1 + 4 * p.β))) * ‖v‖ +
        Cu * Real.log p.N ^ Cu * (p.N ^ p.β * p.gauge Cg) *
          (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖) * ‖v‖ :=
        le_add_of_nonneg_left (mul_nonneg hΩ0 hv0)
    _ = Cu * Real.log p.N ^ Cu *
        (|R.Omega p.N (ramp Pr B Nprev) p.thetaSeed u| * p.N ^ (-1 + 4 * p.β) +
        (p.N ^ p.β * p.gauge Cg) * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖)) * ‖v‖ := by ring

/-- The cross entry `⟨ξ̂, (Dv + Ω shear(ξ)) ξ̂^⊥⟩` of the layer velocity gradient near the node has
the same bound. -/
theorem vLayer_nodeCross_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ u ∈ Icc B.tIn B.τ, ∀ d : R2, ‖d‖ ≤ p.N ^ (-2 + 9 / 4 * p.β) →
        |inner ℝ ((‖R.xi p.N u‖)⁻¹ • R.xi p.N u)
            ((fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ u) d +
                R.Omega p.N (ramp Pr B Nprev) p.thetaSeed u • Layer.shearCLM (R.xi p.N u))
              (Layer.perp ((‖R.xi p.N u‖)⁻¹ • R.xi p.N u)))| ≤
          C * Real.log p.N ^ C *
            (|R.Omega p.N (ramp Pr B Nprev) p.thetaSeed u| * p.N ^ (-1 + 4 * p.β) +
              (p.N ^ p.β * p.gauge Cg) * (p.N ^ (-1 + 2 * p.β) + p.N * ‖d‖)) := by
  obtain ⟨Nthr, C, h⟩ := vLayer_nodeNormalRow_ring g Kop hK Pr β Cg hCg χ₀ hχ
  refine ⟨Nthr, C, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA u hu d hd
  have hNpos : 0 < p.N := p.N_pos
  obtain ⟨hgrad, hxi⟩ := layer_node_census_s_cyl_3_xL5_gradV R p.N u
  set a : R2 := (‖R.xi p.N u‖)⁻¹ • R.xi p.N u with had
  have hxi0 : 0 < ‖R.xi p.N u‖ := by
    rw [← hxi, norm_smul, Real.norm_eq_abs, abs_of_pos hNpos, hgrad]
    exact mul_pos hNpos (lt_of_lt_of_le (by positivity) (hH.stretch u hu).1)
  have ha1 : ‖a‖ = 1 := by
    rw [had, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxi0.ne']
  have h1 : inner ℝ (Layer.perp a) (Layer.perp a) = inner ℝ a a := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Layer.perp, e, dotProduct, Fin.sum_univ_two]; ring
  have hsq : ‖Layer.perp a‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, h1, real_inner_self_eq_norm_sq, ha1, one_pow]
  have hb1 : ‖Layer.perp a‖ = 1 := by nlinarith [norm_nonneg (Layer.perp a)]
  have hb := h p hpβ hpN R K Nprev hH hA u hu d hd (Layer.perp a)
  rwa [hb1, mul_one] at hb

end EulerBlowup.Ring.Layer
