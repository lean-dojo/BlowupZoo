/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Layer.Stage.StageProposition.Force
import BoussinesqBlowup.Layer.TimeRates.NodesB.PieceRows
import BoussinesqBlowup.Layer.TimeRates.Shear.NonlocalShear
import EulerBlowup.Layer.Stage.Residual.CorrectorBound
import EulerBlowup.Layer.TimeRates.JointSmooth.Layer

public import EulerBlowup.Layer.TimeRates.Fields.Velocity

/-!
# Time rates at the site and the rate threshold

Crude and gradient rates at the site: the time derivatives of the swirl gradient and of the
velocity gradient at the node are bounded (`time_rates_site_crude_ring`), and after `t₁` so are
those of the error `∇Γ(0) + Θ ξ` in the swirl gradient (`time_rates_site_grad_ring`). The threshold
`NthrRatesRing` is the largest of the individual thresholds, and past it all the rates hold
together (`nthrRatesRing_spec`, `nthrRatesRing_kin`). The time rows of the layer sums
`timeRows_layerSums_ring` are in `EulerBlowup.Layer.TimeRates.Fields.LayerSums`, and the rates
of the layer fields and velocity `time_rates_fields_ring`, `time_rates_vel_ring` are in
`EulerBlowup.Layer.TimeRates.Fields.Velocity`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE
variable {g : RingGeom}

/-- Time derivatives of the velocity gradient at the node are at most `4 A` from `C^1` time rows `A`
on a ball. -/
private theorem time_rates_site_crude_ring_aux_node {a b ρ A : ℝ} (hab : a < b)
    (hρ : 0 < ρ) (hA : 0 ≤ A)
    (v : ℝ → R2 → R2)
    (hv : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ v z.1 z.2 i)
      (Icc a b ×ˢ Metric.ball (0 : R2) ρ))
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b)
    (hb : ∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) ρ) 1
      (fun x ↦ iteratedDerivWithin n (fun s ↦ v s x i) (Icc a b) t) ≤ ENNReal.ofReal A) :
    ‖iteratedDerivWithin n (fun s ↦ fderiv ℝ (v s) 0) (Icc a b) t‖ ≤ 4 * A := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hρ4 : (0 : ℝ) < ρ / 4 := by positivity
  have hρ42 : ρ / 4 < ρ / 2 := by linarith
  let ψb : ContDiffBump (0 : R2) := ⟨ρ / 4, ρ / 2, hρ4, hρ42⟩
  let ψ : R2 → ℝ := fun y ↦ ψb y
  have hψ : ContDiff ℝ ∞ ψ := ψb.contDiff
  have hψs : tsupport ψ ⊆ Metric.ball (0 : R2) ρ := by
    intro y hy
    have hy' : y ∈ Metric.closedBall (0 : R2) (ρ / 2) := by
      have h := ψb.tsupport_eq
      exact h ▸ hy
    exact Metric.closedBall_subset_ball (by show ρ / 2 < ρ; linarith) hy'
  have hψ1 : ∀ᶠ y in 𝓝 (0 : R2), ψ y = 1 := by
    have hB : Metric.ball (0 : R2) (ρ / 4) ∈ 𝓝 (0 : R2) := Metric.ball_mem_nhds _ hρ4
    exact Filter.mem_of_superset hB fun y hy ↦
        ψb.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  set w : Fin 2 → ℝ → R2 → ℝ := fun m s y ↦ ψ y * v s y m with hwdef
  have hw : ∀ m : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ w m z.1 z.2) (Icc a b ×ˢ univ) := fun m ↦
    time_rates_site_crude_ring_aux_cut ψ hψ hψs (fun s y ↦ v s y m) (hv m)
  set V : ℝ → R2 → R2 := fun s y ↦ ψ y • v s y with hVdef
  have hVcomp : ∀ m : Fin 2, (fun z : ℝ × R2 ↦ V z.1 z.2 m) = fun z ↦ w m z.1 z.2 := by
    intro m; funext z; simp [hVdef, hwdef, PiLp.smul_apply, smul_eq_mul]
  have hV : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ V z.1 z.2) (Icc a b ×ˢ univ) :=
    contDiffOn_euclidean.2 fun m ↦ by rw [hVcomp m]; exact hw m
  have hsl := Kit.fderiv_slice_contDiffOn (fun s y ↦ V s y) a b hV
  have hloc : ∀ s, v s =ᶠ[𝓝 (0 : R2)] V s := fun s ↦
    hψ1.mono fun y hy ↦ by simp [hVdef, hy]
  have hfd : ∀ s, fderiv ℝ (v s) 0 = fderiv ℝ (V s) 0 := fun s ↦ (hloc s).fderiv_eq
  have hDt : ContDiffWithinAt ℝ n (fun s ↦ fderiv ℝ (v s) 0) (Icc a b) t := by
    have h1 : ContDiffWithinAt ℝ ∞ (fun s ↦ fderiv ℝ (V s) 0) (Icc a b) t :=
      (hsl.2.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun s hs ↦ ⟨hs, mem_univ _⟩)) t ht
    exact (h1.congr (fun s _ ↦ hfd s) (hfd t)).of_le (by exact_mod_cast le_top)
  have hent : ∀ c m : Fin 2,
      |(iteratedDerivWithin n (fun s ↦ fderiv ℝ (v s) 0) (Icc a b) t (e c)) m| ≤ A := by
    intro c m
    have h1 : iteratedDerivWithin n (fun s ↦ fderiv ℝ (v s) 0 (e c)) (Icc a b) t =
        iteratedDerivWithin n (fun s ↦ fderiv ℝ (v s) 0) (Icc a b) t (e c) := by
      have h := Layer.timeRows_Xt_aux_clm (ContinuousLinearMap.apply ℝ R2 (e c)) hDt hU ht
      simpa only [ContinuousLinearMap.apply_apply] using h
    have hDc : ContDiffWithinAt ℝ n (fun s ↦ fderiv ℝ (v s) 0 (e c)) (Icc a b) t :=
      hDt.clm_apply contDiffWithinAt_const
    have h2 : iteratedDerivWithin n (fun s ↦ fderiv ℝ (v s) 0 (e c) m) (Icc a b) t =
        iteratedDerivWithin n (fun s ↦ fderiv ℝ (v s) 0 (e c)) (Icc a b) t m :=
      Layer.timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) m) hDc hU ht
    rw [← h1, ← h2]
    have h3 : EqOn (fun s ↦ fderiv ℝ (v s) 0 (e c) m)
        (fun s ↦ iteratedPartialDeriv [c] (w m s) 0) (Icc a b) := by
      intro s hs
      have hd : DifferentiableAt ℝ (V s) 0 := (hsl.1 s hs 0).differentiableAt
      change fderiv ℝ (v s) 0 (e c) m = iteratedPartialDeriv [c] (w m s) 0
      rw [hfd s, ← Layer.time_rates_site_crude_aux_entry hd c m]
      change ∂[c] (fun y ↦ V s y m) 0 = iteratedPartialDeriv [c] (w m s) 0
      have : (fun y ↦ V s y m) = w m s := by
        funext y; simp [hVdef, hwdef, PiLp.smul_apply, smul_eq_mul]
      rw [this]; rfl
    rw [iteratedDerivWithin_congr h3 ht, Layer.timeRows_Xt_aux_comm hab [c] (w m) (hw m) n t ht 0]
    have h4 : (fun y ↦ iteratedDerivWithin n (fun s ↦ w m s y) (Icc a b) t) =ᶠ[𝓝 (0 : R2)]
        fun y ↦ iteratedDerivWithin n (fun s ↦ v s y m) (Icc a b) t :=
      hψ1.mono fun y hy ↦ by simp [hwdef, hy]
    have h5 : iteratedPartialDeriv [c] (fun y ↦
        iteratedDerivWithin n (fun s ↦ w m s y) (Icc a b) t) 0 =
        iteratedPartialDeriv [c] (fun y ↦
          iteratedDerivWithin n (fun s ↦ v s y m) (Icc a b) t) 0 := by
      change ∂[c] (iteratedPartialDeriv [] fun y ↦
          iteratedDerivWithin n (fun s ↦ w m s y) (Icc a b) t) 0 =
        ∂[c] (iteratedPartialDeriv [] fun y ↦ iteratedDerivWithin n (fun s ↦ v s y m) (Icc a b) t) 0
      simp only [iteratedPartialDeriv_word, PDE.partialDeriv]
      rw [h4.fderiv_eq]
    rw [h5]
    exact Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hA (hb m)
        [c] (by simp) 0 (Metric.mem_ball_self hρ)
  exact time_rates_site_crude_ring_aux_opnorm _ A hA hent

/-- Crude site rates: the time derivatives of the swirl gradient at the node and of the velocity
gradient at the node are at most `Ccr (log N) ^ Ccr L ^ j' θ_park N ^ (j' + 1)`, with an extra `ν`
for the velocity. -/
theorem time_rates_site_crude_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr : ℝ, ∃ Ccr : ℕ → ℝ, (∀ n, 0 ≤ Ccr n) ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j + 1, ∀ t ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ Layer.siteGrad (gamLayer Pr p R Nprev s))
          (Icc B.tIn B.τ) t‖ ≤
          Ccr j' * Real.log p.N ^ Ccr j' * L ^ j' * p.thetaPark * p.N ^ ((j' + 1 : ℕ) : ℝ) ∧
        ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0)
          (Icc B.tIn B.τ) t‖ ≤
          Ccr j' * Real.log p.N ^ Ccr j' * L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^
            ((j' + 1 : ℕ) : ℝ) := by
  obtain ⟨N1, Cf, hCf, hF⟩ := time_rates_fields_ring g Pr β Cg hCg χ₀ hχ
  obtain ⟨N2, Cv, hCv, hV⟩ := time_rates_vel_ring g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨N3, hsm⟩ := layer_jointSmooth_ring g Kop hK Pr β Cg χ₀ hχ
  refine ⟨max (max N1 N2) (max N3 (Real.exp 1)), fun n ↦ 2 * Cf (n + 1) + 4 * Cv (n + 1),
    fun n ↦ by have := hCf (n + 1); have := hCv (n + 1); positivity, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA j L hBg hNL j' hj' t ht
  have hN1 : N1 ≤ p.N := (le_max_left N1 N2).trans ((le_max_left _ _).trans hpN)
  have hN2 : N2 ≤ p.N := (le_max_right N1 N2).trans ((le_max_left _ _).trans hpN)
  have hN3 : N3 ≤ p.N := (le_max_left N3 _).trans ((le_max_right _ _).trans hpN)
  have he : Real.exp 1 ≤ p.N := (le_max_right N3 _).trans ((le_max_right _ _).trans hpN)
  have hNpos : 0 < p.N := p.N_pos
  have hlog1 : 1 ≤ Real.log p.N := by
    have h := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have hab : B.tIn < B.τ := hH.wf.tIn_lt
  have hL1 : 1 ≤ L := K.P_one.trans hBg.planar.P_le
  have hν : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hΘp : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hCf1 := hCf (j' + 1)
  have hCv1 := hCv (j' + 1)
  obtain ⟨hθ1, -, -⟩ := hF p hpβ hN1 R K Nprev hH hA j L hBg hNL j' hj' 1 t ht
  obtain ⟨hΓs, -, hvs, -⟩ := hsm p hpβ hN3 R K Nprev hH hA
  have hx : 0 ≤ L ^ j' * p.thetaPark * p.N ^ ((j' + 1 : ℕ) : ℝ) := by positivity
  constructor
  · have hA0 : 0 ≤ Cf (j' + 1) * Real.log p.N ^ Cf (j' + 1) * L ^ j' * p.thetaPark * p.N ^
        ((j' + 1 : ℕ) : ℝ) := by
      positivity
    rw [Layer.time_rates_site_crude_aux_siteGrad hab _ hΓs j' ht]
    refine (Layer.norm_siteGrad_le _).trans ?_
    have hi : ∀ i : Fin 2,
        |pd i (fun y ↦ iteratedDerivWithin j' (fun s ↦
            gamLayer Pr p R Nprev s y) (Icc B.tIn B.τ) t) 0| ≤
          Cf (j' + 1) * Real.log p.N ^ Cf (j' + 1) * L ^ j' * p.thetaPark * p.N ^
            ((j' + 1 : ℕ) : ℝ) :=
      fun i ↦ Analysis.abs_iterPartial_le_of_cnorm_le hA0 hθ1 [i] (by simp) 0
    refine (add_le_add (hi 0) (hi 1)).trans ?_
    have h := Layer.time_rates_site_crude_aux_mono (a := 2)
        (C' := 2 * Cf (j' + 1) + 4 * Cv (j' + 1)) hCf1
      (by linarith) (by linarith) hlog1 hx
    calc _ = 2 * (Cf (j' + 1) * Real.log p.N ^ Cf (j' + 1) *
          (L ^ j' * p.thetaPark * p.N ^ ((j' + 1 : ℕ) : ℝ))) := by
          linarith
      _ ≤ (2 * Cf (j' + 1) + 4 * Cv (j' + 1)) * Real.log p.N ^ (2 * Cf (j' + 1) + 4 * Cv (j' + 1)) *
            (L ^ j' * p.thetaPark * p.N ^ ((j' + 1 : ℕ) : ℝ)) := h
      _ = _ := by ring
  · have hA0 : 0 ≤ Cv (j' + 1) * Real.log p.N ^ Cv (j' + 1) * L ^ j' * B.nu κ p.N * p.thetaPark *
        p.N ^ ((j' + 1 : ℕ) : ℝ) := by positivity
    have hr₀ := g.r₀_pos
    have hballH : Metric.ball (0 : R2) (g.r₀ / 2) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have h1 : |x 1| ≤ ‖x‖ := by
        have := PiLp.norm_apply_le x 1
        simpa [Real.norm_eq_abs] using this
      change -(3 * g.r₀ / 4) < x 1
      have := neg_abs_le (x 1)
      linarith
    have hv1 : ∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) (g.r₀ / 2)) 1
        (fun x ↦ iteratedDerivWithin j' (fun s ↦
          vLayer Kop Pr p R Nprev χ₀ s x i) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Cv (j' + 1) * Real.log p.N ^ Cv (j' + 1) * L ^ j' *
          B.nu κ p.N * p.thetaPark *
          p.N ^ ((j' + 1 : ℕ) : ℝ)) := by
      intro i
      exact le_trans (Analysis.cnormOn_mono_set hballH 1 _)
          (hV p hpβ hN2 R K Nprev hH hA j L hBg hNL j' hj' 1 t ht i)
    have hvs' : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ vLayer Kop Pr p R Nprev χ₀ z.1 z.2 i)
        (Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (g.r₀ / 2)) :=
      fun i ↦ (hvs i).mono (Set.prod_mono subset_rfl hballH)
    refine (time_rates_site_crude_ring_aux_node hab (by positivity : (0 : ℝ) < g.r₀ / 2)
        hA0 _ hvs' j' ht hv1).trans ?_
    have hx' : 0 ≤ L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^ ((j' + 1 : ℕ) : ℝ) := by positivity
    have h := Layer.time_rates_site_crude_aux_mono (a := 4)
        (C' := 2 * Cf (j' + 1) + 4 * Cv (j' + 1)) hCv1
      (by linarith) (by linarith) hlog1 hx'
    calc _ = 4 * (Cv (j' + 1) * Real.log p.N ^ Cv (j' + 1) *
            (L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^ ((j' + 1 : ℕ) : ℝ))) := by ring
      _ ≤ (2 * Cf (j' + 1) + 4 * Cv (j' + 1)) * Real.log p.N ^ (2 * Cf (j' + 1) + 4 * Cv (j' + 1)) *
            (L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^ ((j' + 1 : ℕ) : ℝ)) := h
      _ = _ := by ring

/-- Time derivatives of the error `∇Γ(0) + Θ ξ` in the swirl gradient at the node, after `t₁`, are
at most `rowG c j' (L + b σ) ^ j' N ^ (-7β/4) growth θ_seed |ξ|`. -/
private theorem time_rates_site_grad_ring_aux_corr (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hNJ0 : ∃ c : ℝ, 1 ≤ c ∧ ∃ Nthr : ℝ, c ≤ Real.log Nthr ∧ ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ) (q : Fin 2) (w : List (Fin 2)),
        w.length ≤ 2 * p.M + 3 →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        (|iteratedDerivWithin j' (fun s ↦
          iteratedPartialDeriv w ((piece Pr p R Nprev n).th.g l q s) 0) (Icc t₁ B.τ) t| ≤
          Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
            (envScale p R n t * Layer.lamPow p w.length) ∧
        |iteratedDerivWithin j' (fun s ↦
            iteratedPartialDeriv w ((piece Pr p R Nprev n).om.g l q s) 0) (Icc t₁ B.τ) t| ≤
          B.nu κ p.N * l * (Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
            (envScale p R n t * Layer.lamPow p w.length))) ∧
        (2 ≤ n → w.length ≤ 1 →
          |iteratedDerivWithin j' (fun s ↦
              iteratedPartialDeriv w ((piece Pr p R Nprev n).th.g l q s) 0) (Icc t₁ B.τ) t| ≤
            Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
              (envScale p R (n - 1) t * Layer.lamPow p w.length * p.N ^ (-(2 * p.β))) ∧
          |iteratedDerivWithin j' (fun s ↦
              iteratedPartialDeriv w ((piece Pr p R Nprev n).om.g l q s) 0) (Icc t₁ B.τ) t| ≤
            B.nu κ p.N * l * (Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
              (envScale p R (n - 1) t * Layer.lamPow p w.length * p.N ^ (-(2 * p.β))))))
    (hSA0 : ∃ c : ℝ, 1 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
              bbar * L ^ a) →
      (ContDiffOn ℝ ∞ (fun s ↦ R.xi p.N s) (Icc t₁ B.τ) ∧
              ContDiffOn ℝ ∞ (fun s ↦ R.Rhat s B.tIn (e 0)) (Icc t₁ B.τ)) ∧
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ R.xi p.N s) (Icc t₁ B.τ) t‖ ≤
          Layer.rowG c j' * Real.log p.N ^ c * L ^ j' * ‖R.xi p.N t‖ ∧
        ‖iteratedDerivWithin j' (fun s ↦ R.Rhat s B.tIn (e 0)) (Icc t₁ B.τ) t‖ ≤
          Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
              ‖R.Rhat t B.tIn (e 0)‖ ∧
        |iteratedDerivWithin j' (fun s ↦ R.Theta (ramp Pr B Nprev) p.thetaSeed s) (Icc t₁ B.τ) t| ≤
          Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
            (‖R.Rhat t B.tIn (e 0)‖ * p.thetaSeed) ∧
        |iteratedDerivWithin j' (fun s ↦ R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s)
            (Icc t₁ B.τ) t| ≤
          Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
            (B.nu κ p.N * (‖R.Rhat t B.tIn (e 0)‖ * p.thetaSeed))) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ Nthr : ℝ, c ≤ Real.log Nthr ∧ ∀ (p : Layer.LayerParams), p.β =
            β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
            bbar * L ^ a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ Layer.siteGrad (gamLayer Pr p R Nprev s) +
            R.Theta (ramp Pr B Nprev) p.thetaSeed s • R.xi p.N s) (Icc t₁ B.τ) t‖ ≤
          Layer.rowG c j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
            (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, Real.exp 1, by rw [Real.log_exp], fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  obtain ⟨c₁, hc₁, N₁, _, hNJ⟩ := hNJ0
  obtain ⟨c₂, hc₂, N₂, hSA'⟩ := hSA0
  obtain ⟨N0, _⟩ : ∃ N0 : ℝ, N0 = 0 := ⟨_, rfl⟩
  obtain ⟨Nj, _⟩ : ∃ Nj : ℝ, Nj = 0 := ⟨_, rfl⟩
  obtain ⟨Mβ, hMβ⟩ : ∃ Mβ : ℕ, Mβ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = max (max c₁ c₂) 3 := ⟨_, rfl⟩
  have hc₀3 : 3 ≤ c₀ := by rw [hc₀]; exact le_max_right _ _
  have hc₀1 : 1 ≤ c₀ := by linarith
  have hc₁c₀ : c₁ ≤ c₀ := by rw [hc₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hc₂c₀ : c₂ ≤ c₀ := by rw [hc₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = c₀ ^ 3 := ⟨_, rfl⟩
  have hc₀c : c₀ ≤ c := by
    rw [hc]; calc c₀ = c₀ ^ 1 := (pow_one _).symm
      _ ≤ c₀ ^ 3 := pow_le_pow_right₀ hc₀1 (by norm_num)
  have hc1 : 1 ≤ c := hc₀1.trans hc₀c
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 2 * ((2 : ℝ) ^ Mβ + 1) * 2 * ((Mβ : ℝ) + 1) *
      (2 + 2 ^ Mβ * (3 * c₀ ^ 6)) := ⟨_, rfl⟩
  obtain ⟨Na, habs⟩ := Layer.polylog_absorb Kc (c₁ + c₂) (β / 4) (by positivity)
  refine ⟨c, hc1, max (max (max N₁ N₂) (max N0 Nj)) (max Na (Real.exp c)), ?_, ?_⟩
  · have hpos : 0 < Real.exp c := Real.exp_pos c
    calc c = Real.log (Real.exp c) := (Real.log_exp c).symm
      _ ≤ Real.log (max (max (max N₁ N₂) (max N0 Nj)) (max Na (Real.exp c))) :=
          Real.log_le_log hpos ((le_max_right _ _).trans (le_max_right _ _))
  intro p hpβ hpN κ B R K Nprev hS hA i L hBT t₁ bbar ht₁ ht₁τ hB j' hj' t ht
  have hG := hS.gauge
  have hN₁' : N₁ ≤ p.N :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hpN
  have hN₂' : N₂ ≤ p.N :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hpN
  have hNa' : Na ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hpN
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hpβ]
  have hM1 : 1 ≤ p.M := by rw [hM, hMβ]; exact Nat.one_le_ceil_iff.2 (by positivity)
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hU : UniqueDiffOn ℝ (Icc t₁ B.τ) := uniqueDiffOn_Icc ht₁τ
  have htera : t ∈ Icc B.tIn B.τ := hera ht
  have hL1 : 1 ≤ L := K.P_one.trans hBT.planar.P_le
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hB 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hLr0 : 0 ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar hσ; linarith
  have hLLr : L ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar hσ; linarith
  have hL0 : 0 ≤ L := by linarith
  obtain ⟨GT, hGT⟩ : ∃ GT : ℝ, GT = R.growth t * p.thetaSeed := ⟨_, rfl⟩
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have hGT0 : 0 ≤ GT := by rw [hGT]; exact mul_nonneg (hA t htera).1 hth.le
  have hxi_eq : ∀ s, R.xi p.N s = p.N • R.xiN s := fun s ↦ rfl
  have hξn : 1 ≤ 2 * ‖R.xi p.N t‖ / p.N := by
    have h1 := (hS.stretch t htera).1
    have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
    have hx : ‖R.xi p.N t‖ = p.N * ‖R.xiN t‖ := by
      rw [hxi_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
    rw [hx, show 2 * (p.N * ‖R.xiN t‖) / p.N = 2 * ‖R.xiN t‖ by field_simp]
    linarith [h2.trans h1]
  have hNJ' := hNJ p hpβ hN₁' R K Nprev hS hA i L hBT hBT.planar.P_le t₁ bbar ht₁ ht₁τ hB
  obtain ⟨⟨hξC, -⟩, hξrows⟩ :=
    hSA' p hpβ hN₂' R K Nprev hS hA i L hBT hBT.planar.P_le t₁ bbar ht₁ ht₁τ hB
  have hjs' := piece_jointSmooth_ring Pr β Cg p hpβ R K Nprev hS
  have hes1 : ∀ jj, envScale p R (jj + 2 - 1) t ≤ GT := fun jj ↦ by
    rw [hGT]; unfold envScale
    have h1 : p.N ^ (-(p.β * (((jj + 2 - 1 : ℕ) : ℝ) - 1))) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos hN1 ?_
      have : (0 : ℝ) ≤ ((jj + 2 - 1 : ℕ) : ℝ) - 1 := by norm_num
      have := p.β_pos
      nlinarith
    calc R.growth t * p.thetaSeed * p.N ^ (-(p.β * (((jj + 2 - 1 : ℕ) : ℝ) - 1)))
        ≤ R.growth t * p.thetaSeed * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (hA t htera).1 hth.le)
      _ = R.growth t * p.thetaSeed := mul_one _
  have hes : ∀ jj, envScale p R (jj + 2 - 1) t * p.N ^ (-(2 * p.β)) ≤ GT * p.N ^ (-(2 * p.β)) :=
    fun jj ↦
    mul_le_mul_of_nonneg_right (hes1 jj) (Real.rpow_nonneg hNpos.le _)
  have hes0 : ∀ jj, 0 ≤ envScale p R (jj + 2 - 1) t * p.N ^ (-(2 * p.β)) := fun jj ↦ by
    unfold envScale
    exact mul_nonneg (mul_nonneg (mul_nonneg (hA t htera).1 hth.le) (Real.rpow_nonneg hNpos.le _))
        (Real.rpow_nonneg hNpos.le _)
  have hNN : p.N ^ (-(2 * p.β)) * p.N ^ (2 * p.β) = 1 := by rw [← Real.rpow_add hNpos]; simp
  have hNinv : GT ≤ GT * p.N ^ (-(2 * p.β)) * (2 * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖)) := by
    have h1 : p.N⁻¹ ≤ p.N ^ (-(2 * p.β)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [p.β_le])
    have hlc2 : 1 ≤ Real.log p.N ^ c₂ := Real.one_le_rpow hlog (by linarith)
    have hξn' : 1 ≤ 2 * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖) / p.N := by
      refine hξn.trans ?_
      rw [div_le_div_iff_of_pos_right hNpos]
      have := norm_nonneg (R.xi p.N t)
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left this hlc2) (by norm_num)
    have h2 : 1 ≤ p.N ^ (-(2 * p.β)) * (2 * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖)) := by
      calc (1 : ℝ) ≤ 2 * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖) / p.N := hξn'
        _ = p.N⁻¹ * (2 * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖)) := by ring
        _ ≤ p.N ^ (-(2 * p.β)) * (2 * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
    calc GT = GT * 1 := (mul_one _).symm
      _ ≤ GT * (p.N ^ (-(2 * p.β)) * (2 * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖))) :=
        mul_le_mul_of_nonneg_left h2 hGT0
      _ = GT * p.N ^ (-(2 * p.β)) * (2 * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖)) := by ring
  obtain ⟨cf, hcf⟩ : ∃ cf : ℕ → ℕ → Fin 2 → Fin 2 → ℝ → ℝ, cf = fun jj l q ii s ↦
      iteratedPartialDeriv [ii] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0 *
        Real.sin (Analysis.slotPhase q) +
      (Real.cos (Analysis.slotPhase q) * l) *
        (iteratedPartialDeriv [] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0 * R.xi p.N s ii) :=
          ⟨_, rfl⟩
  obtain ⟨Tb, hTb⟩ : ∃ Tb : ℝ, Tb =
      (2 + 2 ^ Mβ * (3 * c₀ ^ 6)) * (Layer.rowG c j' * Real.log p.N ^ c₁ *
      (L + bbar * B.sigma κ) ^ j' *
        (GT * p.N ^ (-(2 * p.β)) * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖))) := ⟨_, rfl⟩
  have hTb0 : 0 ≤ Tb := by
    rw [hTb]; have : 0 ≤ Layer.rowG c j' := by unfold Layer.rowG; positivity
    positivity
  have hmode : ∀ jj, jj + 2 ≤ p.M → ∀ (l : ℕ) (q : Fin 2), l ≤ 2 ^ Mβ → ∀ ii : Fin 2,
      ContDiffOn ℝ ∞ (cf jj l q ii) (Icc t₁ B.τ) ∧
      |iteratedDerivWithin j' (cf jj l q ii) (Icc t₁ B.τ) t| ≤ Tb := by
    intro jj hjj l q hl ii
    have hpos : 1 ≤ jj + 2 := by omega
    obtain ⟨hgs, -, -, -⟩ := hjs' (jj + 2) hpos l q
    have hA : ContDiffOn ℝ ∞ (fun s ↦
        iteratedPartialDeriv [ii] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0) (Icc t₁ B.τ) := by
      have h := (Kit.iterPartial_slice_contDiffOn _ B.tIn B.τ hgs [ii]).1
      have hmap : ContDiff ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) :=
        contDiff_id.prodMk contDiff_const
      exact (h.comp hmap.contDiffOn (fun s hs ↦ ⟨hs, mem_univ _⟩)).mono hera
    have hBf : ContDiffOn ℝ ∞ (fun s ↦
        iteratedPartialDeriv [] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0) (Icc t₁ B.τ) := by
      have h := (Kit.iterPartial_slice_contDiffOn _ B.tIn B.τ hgs []).1
      have hmap : ContDiff ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) :=
        contDiff_id.prodMk contDiff_const
      exact (h.comp hmap.contDiffOn (fun s hs ↦ ⟨hs, mem_univ _⟩)).mono hera
    have hΞ : ContDiffOn ℝ ∞ (fun s ↦ R.xi p.N s ii) (Icc t₁ B.τ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) ii).contDiff.comp_contDiffOn hξC
    have hBΞ : ContDiffOn ℝ ∞ (fun s ↦
        iteratedPartialDeriv [] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0 * R.xi p.N s ii)
        (Icc t₁ B.τ) := hBf.mul hΞ
    have hsmooth : ContDiffOn ℝ ∞ (cf jj l q ii) (Icc t₁ B.τ) := by
      rw [hcf]; exact (hA.mul contDiffOn_const).add (contDiffOn_const.mul hBΞ)
    refine ⟨hsmooth, ?_⟩
    have hArow := ((hNJ' (jj + 2) hpos hjj l q [ii] (by simp) j' hj' t ht).2 (by omega) (by simp)).1
    rw [show envScale p R (jj + 2 - 1) t * Layer.lamPow p [ii].length * p.N ^ (-(2 * p.β)) =
        (envScale p R (jj + 2 - 1) t * p.N ^ (-(2 * p.β))) *
          Layer.lamPow p [ii].length by ring] at hArow
    have hBrow : ∀ a ≤ j', |iteratedDerivWithin a (fun s ↦
        iteratedPartialDeriv [] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0)
        (Icc t₁ B.τ) t| ≤ Layer.rowG c₁ a * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ a *
          (envScale p R (jj + 2 - 1) t * p.N ^ (-(2 * p.β))) := by
      intro a ha
      have h :=
        ((hNJ' (jj + 2) hpos hjj l q [] (by simp) a (ha.trans hj') t ht).2 (by omega) (by simp)).1
      have hl0 : Layer.lamPow p ([] : List (Fin 2)).length = 1 := by unfold Layer.lamPow; simp
      rw [hl0, mul_one] at h
      exact h
    have hΞrow : ∀ a ≤ j', |iteratedDerivWithin a (fun s ↦ R.xi p.N s ii) (Icc t₁ B.τ) t| ≤
        Layer.rowG c₂ a * L ^ a * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖) := by
      intro a ha
      rw [Layer.duhamelNodeVec_rows_aux_coord ht₁τ _ hξC ii a ht]
      exact ((abs_apply_le_norm _ ii).trans ((hξrows a (ha.trans hj') t ht).1)).trans
          (le_of_eq (by ring))
    have hsplit : iteratedDerivWithin j' (cf jj l q ii) (Icc t₁ B.τ) t =
        iteratedDerivWithin j' (fun s ↦
          iteratedPartialDeriv [ii] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0) (Icc t₁ B.τ) t *
          Real.sin (Analysis.slotPhase q) +
        (Real.cos (Analysis.slotPhase q) * l) * iteratedDerivWithin j'
          (fun s ↦ iteratedPartialDeriv []
            ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0 * R.xi p.N s ii) (Icc t₁ B.τ) t := by
      rw [hcf]
      have h1 : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦
          iteratedPartialDeriv [ii] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0 *
          Real.sin (Analysis.slotPhase q)) (Icc t₁ B.τ) t := ((hA.mul contDiffOn_const) t ht).of_le
            (by exact_mod_cast le_top)
      have h2 : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ (Real.cos (Analysis.slotPhase q) * l) *
          (iteratedPartialDeriv [] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0 * R.xi p.N s ii))
            (Icc t₁ B.τ) t :=
        ((contDiffOn_const.mul hBΞ) t ht).of_le (by exact_mod_cast le_top)
      rw [iteratedDerivWithin_fun_add ht hU h1 h2,
        iteratedDerivWithin_mul_const ht hU ((hA t ht).of_le (by exact_mod_cast le_top)),
        iteratedDerivWithin_const_mul ht hU _ ((hBΞ t ht).of_le (by exact_mod_cast le_top))]
    have hprod := Layer.timeRows_siteGrad_corr_aux_prod ht₁τ _ _ hBf hΞ j' ht
    have hE := hes jj
    have hE0 := hes0 jj
    have hconv : ∑ a ∈ Finset.range (j' + 1), (j'.choose a : ℝ) *
        |iteratedDerivWithin a (fun s ↦
            iteratedPartialDeriv [] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0) (Icc t₁ B.τ) t| *
        |iteratedDerivWithin (j' - a) (fun s ↦ R.xi p.N s ii) (Icc t₁ B.τ) t| ≤
        (Real.log p.N ^ c₁ * (envScale p R (jj + 2 - 1) t * p.N ^ (-(2 * p.β))) *
            (Real.log p.N ^ c₂ * ‖R.xi p.N t‖)) *
          (3 * c₀ ^ 6 * (Layer.rowG c₀ j' * (L + bbar * B.sigma κ) ^ j')) := by
      have hterm : ∀ a ∈ Finset.range (j' + 1), (j'.choose a : ℝ) *
          |iteratedDerivWithin a (fun s ↦
              iteratedPartialDeriv [] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0)
              (Icc t₁ B.τ) t| *
          |iteratedDerivWithin (j' - a) (fun s ↦ R.xi p.N s ii) (Icc t₁ B.τ) t| ≤
          (Real.log p.N ^ c₁ * (envScale p R (jj + 2 - 1) t * p.N ^ (-(2 * p.β))) *
              (Real.log p.N ^ c₂ * ‖R.xi p.N t‖)) *
            ((j'.choose a : ℝ) * (Layer.rowG c₀ a * (L + bbar * B.sigma κ) ^ a) *
              (Layer.rowG c₀ (j' - a) * (L + bbar * B.sigma κ) ^ (j' - a))) := by
        intro a ha
        have ha' : a ≤ j' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have h1 := hBrow a ha'
        have h2 := hΞrow (j' - a) (by omega)
        have h1' : |iteratedDerivWithin a (fun s ↦
            iteratedPartialDeriv [] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0) (Icc t₁ B.τ) t| ≤
            Layer.rowG c₀ a * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ a *
              (envScale p R (jj + 2 - 1) t * p.N ^ (-(2 * p.β))) :=
          h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (Layer.timeRows_solOp_aux_rowG_mono hc₁ hc₁c₀ a) (Real.rpow_nonneg hlog0 _))
              (pow_nonneg hLr0 _)) hE0)
        have h2' : |iteratedDerivWithin (j' - a) (fun s ↦ R.xi p.N s ii) (Icc t₁ B.τ) t| ≤
            Layer.rowG c₀ (j' - a) * (L + bbar * B.sigma κ) ^ (j' - a) *
              (Real.log p.N ^ c₂ * ‖R.xi p.N t‖) :=
          h2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul (Layer.timeRows_solOp_aux_rowG_mono hc₂ hc₂c₀ _)
            (pow_le_pow_left₀ hL0 hLLr _) (pow_nonneg hL0 _) (by unfold Layer.rowG; positivity))
              (mul_nonneg (Real.rpow_nonneg hlog0 _) (norm_nonneg _)))
        have h0 : 0 ≤ (j'.choose a : ℝ) := Nat.cast_nonneg _
        have hr0a : 0 ≤ Layer.rowG c₀ a := by unfold Layer.rowG; positivity
        calc (j'.choose a : ℝ) *
              |iteratedDerivWithin a (fun s ↦
                  iteratedPartialDeriv [] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0)
                  (Icc t₁ B.τ) t| *
              |iteratedDerivWithin (j' - a) (fun s ↦ R.xi p.N s ii) (Icc t₁ B.τ) t|
            ≤ (j'.choose a : ℝ) * (Layer.rowG c₀ a * Real.log p.N ^ c₁ *
                  (L + bbar * B.sigma κ) ^ a *
                  (envScale p R (jj + 2 - 1) t * p.N ^ (-(2 * p.β)))) *
                (Layer.rowG c₀ (j' - a) * (L + bbar * B.sigma κ) ^ (j' - a) *
                  (Real.log p.N ^ c₂ * ‖R.xi p.N t‖)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1' h0) h2' (abs_nonneg _) (by positivity)
          _ = _ := by ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Layer.rowG_conv (by linarith) hLr0 le_rfl hLr0 le_rfl j'
    have hsin : |Real.sin (Analysis.slotPhase q)| ≤ 1 := Real.abs_sin_le_one _
    have hcos : |Real.cos (Analysis.slotPhase q)| ≤ 1 := Real.abs_cos_le_one _
    have hl' : (l : ℝ) ≤ 2 ^ Mβ := by exact_mod_cast hl
    have hrow0 : 0 ≤ Layer.rowG c j' := by unfold Layer.rowG; positivity
    have hrow1 : Layer.rowG c₁ j' ≤ Layer.rowG c j' :=
      Layer.timeRows_solOp_aux_rowG_mono hc₁ (hc₁c₀.trans hc₀c) j'
    have hrow2 : 3 * c₀ ^ 6 * Layer.rowG c₀ j' ≤ 3 * c₀ ^ 6 * Layer.rowG c j' :=
      mul_le_mul_of_nonneg_left (Layer.timeRows_solOp_aux_rowG_mono hc₀1 hc₀c j') (by positivity)
    have hlam1 : Layer.lamPow p ([ii] : List (Fin 2)).length = p.N ^ (2 * p.β) := by
      unfold Layer.lamPow; simp
    have hTA : |iteratedDerivWithin j' (fun s ↦
        iteratedPartialDeriv [ii] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0) (Icc t₁ B.τ) t *
          Real.sin (Analysis.slotPhase q)| ≤
        2 * (Layer.rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
          (GT * p.N ^ (-(2 * p.β)) * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖))) := by
      rw [abs_mul]
      rw [hlam1] at hArow
      have hElam : (envScale p R (jj + 2 - 1) t * p.N ^ (-(2 * p.β))) * p.N ^ (2 * p.β) ≤ GT := by
        calc (envScale p R (jj + 2 - 1) t * p.N ^ (-(2 * p.β))) * p.N ^ (2 * p.β) ≤
              GT * p.N ^ (-(2 * p.β)) * p.N ^ (2 * p.β) :=
            mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg hNpos.le _)
          _ = GT := by rw [mul_assoc, hNN, mul_one]
      have h1 : |iteratedDerivWithin j' (fun s ↦
          iteratedPartialDeriv [ii] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0) (Icc t₁ B.τ) t| ≤
          Layer.rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' * GT := by
        refine hArow.trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hrow1 (Real.rpow_nonneg hlog0 _))
          (pow_nonneg hLr0 _)) hElam (by positivity) (by positivity)
      calc |iteratedDerivWithin j' (fun s ↦
            iteratedPartialDeriv [ii] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0)
            (Icc t₁ B.τ) t| *
            |Real.sin (Analysis.slotPhase q)|
          ≤ (Layer.rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' * GT) * 1 :=
              mul_le_mul h1 hsin (abs_nonneg _) (by positivity)
        _ ≤ (Layer.rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j') *
            (GT * p.N ^ (-(2 * p.β)) * (2 * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖))) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hNinv (by positivity)
        _ = 2 * (Layer.rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
            (GT * p.N ^ (-(2 * p.β)) * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖))) := by
            linarith
    have hTB : |(Real.cos (Analysis.slotPhase q) * l) * iteratedDerivWithin j'
          (fun s ↦ iteratedPartialDeriv []
            ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0 * R.xi p.N s ii) (Icc t₁ B.τ) t| ≤
        (2 ^ Mβ * (3 * c₀ ^ 6)) *
          (Layer.rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
            (GT * p.N ^ (-(2 * p.β)) * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖))) := by
      rw [abs_mul, abs_mul, Nat.abs_cast]
      have h1 := hprod.trans hconv
      have h2 : Real.log p.N ^ c₁ * (envScale p R (jj + 2 - 1) t * p.N ^ (-(2 * p.β))) *
          (Real.log p.N ^ c₂ * ‖R.xi p.N t‖) *
          (3 * c₀ ^ 6 * (Layer.rowG c₀ j' * (L + bbar * B.sigma κ) ^ j')) ≤
          (3 * c₀ ^ 6) * (Layer.rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
            (GT * p.N ^ (-(2 * p.β)) * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖))) := by
        have := Real.rpow_nonneg hlog0 c₁
        have hr : Layer.rowG c₀ j' ≤ Layer.rowG c j' :=
          Layer.timeRows_solOp_aux_rowG_mono hc₀1 hc₀c j'
        have : 0 ≤ Layer.rowG c₀ j' := by unfold Layer.rowG; positivity
        calc Real.log p.N ^ c₁ * (envScale p R (jj + 2 - 1) t * p.N ^ (-(2 * p.β))) *
              (Real.log p.N ^ c₂ * ‖R.xi p.N t‖) *
              (3 * c₀ ^ 6 * (Layer.rowG c₀ j' * (L + bbar * B.sigma κ) ^ j'))
            = (3 * c₀ ^ 6) * (Layer.rowG c₀ j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
              ((envScale p R (jj + 2 - 1) t * p.N ^ (-(2 * p.β))) *
                (Real.log p.N ^ c₂ * ‖R.xi p.N t‖))) := by
              linarith
          _ ≤ (3 * c₀ ^ 6) * (Layer.rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
              (GT * p.N ^ (-(2 * p.β)) * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hlog0 _))
                (pow_nonneg hLr0 _)) (mul_le_mul_of_nonneg_right hE
                  (mul_nonneg (Real.rpow_nonneg hlog0 _) (norm_nonneg _))) (by positivity)
                  (by positivity)
      calc |Real.cos (Analysis.slotPhase q)| * (l : ℝ) *
            |iteratedDerivWithin j' (fun s ↦
                iteratedPartialDeriv [] ((piece Pr p R Nprev (jj + 2)).th.g l q s)
                0 * R.xi p.N s ii)
              (Icc t₁ B.τ) t|
          ≤ 1 * 2 ^ Mβ * ((3 * c₀ ^ 6) *
              (Layer.rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
                (GT * p.N ^ (-(2 * p.β)) * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖)))) :=
            mul_le_mul (mul_le_mul hcos hl' (Nat.cast_nonneg _) zero_le_one) (h1.trans h2)
                (abs_nonneg _) (by positivity)
        _ = _ := by ring
    rw [hsplit, hTb]
    refine (abs_add_le _ _).trans ?_
    calc _ ≤ 2 * (Layer.rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
          (GT * p.N ^ (-(2 * p.β)) * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖))) +
        (2 ^ Mβ * (3 * c₀ ^ 6)) *
          (Layer.rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
          (GT * p.N ^ (-(2 * p.β)) * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖))) :=
          add_le_add hTA hTB
      _ = _ := by ring
  obtain ⟨sset, hsset⟩ : ∃ sset : ℕ → Finset (ℕ × Fin 2),
      sset = fun jj ↦ Finset.range ((piece Pr p R Nprev (jj + 2)).th.L + 1) ×ˢ Finset.univ :=
        ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → R2, Φ = fun s ↦ ∑ jj ∈ Finset.range (p.M - 1), ∑ lq ∈ sset jj,
      (cf jj lq.1 lq.2 0 s • e 0 + cf jj lq.1 lq.2 1 s • e 1) := ⟨_, rfl⟩
  have hident : Set.EqOn (fun s ↦ Layer.siteGrad (gamLayer Pr p R Nprev s) +
      R.Theta (ramp Pr B Nprev) p.thetaSeed s • R.xi p.N s)
      Φ (Icc t₁ B.τ) := by
    intro s hs
    have hsera : s ∈ Icc B.tIn B.τ := hera hs
    have hodd : R.X s 0 = 0 := X_apply_zero R hS.wf s hsera
    have hsm := piece_smooth_ring Pr β Cg p hpβ R K Nprev hS
    have hXd : Differentiable ℝ (R.X s) := (src_rows_smooth_ring_aux_X R s).differentiable (by simp)
    obtain ⟨hmain_d, hmain⟩ := siteGrad_main_piece_ring Pr p R Nprev s hodd
    have hmodeS : ∀ jj, jj + 2 ≤ p.M → ∀ (lq : ℕ × Fin 2),
        Differentiable ℝ (fun y ↦
          (piece Pr p R Nprev (jj + 2)).th.g lq.1 lq.2 s y *
          Real.sin (Layer.Pres2.phase R.X p.N lq.1 lq.2 s y)) ∧
        Layer.siteGrad (fun y ↦ (piece Pr p R Nprev (jj + 2)).th.g lq.1 lq.2 s y *
          Real.sin (Layer.Pres2.phase R.X p.N lq.1 lq.2 s y)) =
          cf jj lq.1 lq.2 0 s • e 0 + cf jj lq.1 lq.2 1 s • e 1 := by
      intro jj _ lq
      have hpos : 1 ≤ jj + 2 := by omega
      obtain ⟨⟨hgs, -⟩, -, -⟩ := hsm (jj + 2) hpos s hsera lq.1 lq.2
      have hgd : Differentiable ℝ ((piece Pr p R Nprev (jj + 2)).th.g lq.1 lq.2 s) :=
        hgs.differentiable (by simp)
      have hsd : Differentiable ℝ (fun y ↦ Real.sin (Layer.Pres2.phase R.X p.N lq.1 lq.2 s y)) := by
        unfold Layer.Pres2.phase; exact ((hXd.const_mul _).add_const _).sin
      refine ⟨hgd.mul hsd, ?_⟩
      have hc : ∀ ii : Fin 2, pd ii (fun y ↦ (piece Pr p R Nprev (jj + 2)).th.g lq.1 lq.2 s y *
          Real.sin (Layer.Pres2.phase R.X p.N lq.1 lq.2 s y)) 0 = cf jj lq.1 lq.2 ii s := by
        intro ii
        rw [pd_mul_sin_phase_zero_ring R p.N s hodd lq.1 lq.2 (hgd 0) ii, hcf]
        have hx : p.N * R.xiN s ii = R.xi p.N s ii := by rw [hxi_eq]; simp
        change _ = ∂[ii] ((piece Pr p R Nprev (jj + 2)).th.g lq.1 lq.2 s) 0 *
            Real.sin (Analysis.slotPhase lq.2) +
          Real.cos (Analysis.slotPhase lq.2) * lq.1 *
            ((piece Pr p R Nprev (jj + 2)).th.g lq.1 lq.2 s 0 * R.xi p.N s ii)
        rw [← hx]
        unfold pd PDE.partialDeriv
        change _ = fderiv ℝ ((piece Pr p R Nprev (jj + 2)).th.g lq.1 lq.2 s) 0 (e ii) * _ + _
        ring
      unfold Layer.siteGrad
      rw [hc 0, hc 1]
    have hlayer : gamLayer Pr p R Nprev s =
        fun y ↦ Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev 1) s y +
          ∑ jj ∈ Finset.range (p.M - 1),
          Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (jj + 2)) s y := by
      funext y
      unfold gamLayer gamUpTo
      have hrange : Finset.range p.M = Finset.range (p.M - 1 + 1) := by rw [Nat.sub_add_cancel hM1]
      rw [hrange, Finset.sum_range_succ']
      simp only [add_assoc, Nat.reduceAdd, zero_add]
      ring
    have hF : ∀ jj ∈ Finset.range (p.M - 1),
        Differentiable ℝ (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (jj + 2)) s) ∧
        Layer.siteGrad (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (jj + 2)) s) =
          ∑ lq ∈ sset jj, (cf jj lq.1 lq.2 0 s • e 0 + cf jj lq.1 lq.2 1 s • e 1) := by
      intro jj hjj
      have hjj2 : jj + 2 ≤ p.M := by have := Finset.mem_range.1 hjj; omega
      have hFeq : Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (jj + 2)) s = fun y ↦
          ∑ lq ∈ sset jj,
          (piece Pr p R Nprev (jj + 2)).th.g lq.1 lq.2 s y *
            Real.sin (Layer.Pres2.phase R.X p.N lq.1 lq.2 s y) := by
        funext y; simp only [Layer.Pres2.realTh, hsset, Finset.sum_product]
      rw [hFeq]
      obtain ⟨hdiff, hsg⟩ := Layer.siteGrad_finset_sum (sset jj) _ (fun lq _ ↦
          (hmodeS jj hjj2 lq).1)
      exact ⟨hdiff, hsg.trans (Finset.sum_congr rfl fun lq _ ↦ (hmodeS jj hjj2 lq).2)⟩
    obtain ⟨hdS, hsgS⟩ := Layer.siteGrad_finset_sum (Finset.range (p.M - 1))
      (fun jj ↦ Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (jj + 2)) s)
        (fun jj hjj ↦ (hF jj hjj).1)
    change Layer.siteGrad (gamLayer Pr p R Nprev s) + R.Theta (ramp Pr B Nprev) p.thetaSeed s •
        R.xi p.N s = Φ s
    rw [hlayer, Layer.siteGrad_add (hmain_d 0) (hdS 0), hmain, hsgS, hΦ]
    simp only [neg_smul, neg_add_cancel_comm]
    exact Finset.sum_congr rfl fun jj hjj ↦ (hF jj hjj).2
  rw [iteratedDerivWithin_congr hident ht, hΦ]
  have hcfW : ∀ jj ∈ Finset.range (p.M - 1), ∀ lq ∈ sset jj, ∀ ii : Fin 2,
      ContDiffOn ℝ ∞ (cf jj lq.1 lq.2 ii) (Icc t₁ B.τ) ∧
      |iteratedDerivWithin j' (cf jj lq.1 lq.2 ii) (Icc t₁ B.τ) t| ≤ Tb := by
    intro jj hjj lq hlq ii
    have hjj2 : jj + 2 ≤ p.M := by have := Finset.mem_range.1 hjj; omega
    have hl : lq.1 ≤ 2 ^ Mβ := by
      have h1 := Finset.mem_range.1 (Finset.mem_product.1 (by rw [hsset] at hlq; exact hlq)).1
      obtain ⟨hLth, -⟩ := piece_bands_ring Pr p R Nprev (jj + 2) (by omega)
      have : (piece Pr p R Nprev (jj + 2)).th.L ≤ 2 ^ Mβ :=
        hLth.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    exact hmode jj hjj2 lq.1 lq.2 hl ii
  have hmodeW : ∀ jj ∈ Finset.range (p.M - 1), ∀ lq ∈ sset jj,
      ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ cf jj lq.1 lq.2 0 s • e 0 + cf jj lq.1 lq.2 1 s • e 1)
        (Icc t₁ B.τ) t ∧
      ‖iteratedDerivWithin j' (fun s ↦ cf jj lq.1 lq.2 0 s • e 0 + cf jj lq.1 lq.2 1 s • e 1)
        (Icc t₁ B.τ) t‖ ≤ 2 * Tb := by
    intro jj hjj lq hlq
    obtain ⟨h0s, h0b⟩ := hcfW jj hjj lq hlq 0
    obtain ⟨h1s, h1b⟩ := hcfW jj hjj lq hlq 1
    have h0w : ContDiffWithinAt ℝ (j' : ℕ) (cf jj lq.1 lq.2 0) (Icc t₁ B.τ) t :=
      (h0s t ht).of_le (by exact_mod_cast le_top)
    have h1w : ContDiffWithinAt ℝ (j' : ℕ) (cf jj lq.1 lq.2 1) (Icc t₁ B.τ) t :=
      (h1s t ht).of_le (by exact_mod_cast le_top)
    have hs0 : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ cf jj lq.1 lq.2 0 s • (e 0 : R2))
        (Icc t₁ B.τ) t :=
      h0w.smul contDiffWithinAt_const
    have hs1 : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ cf jj lq.1 lq.2 1 s • (e 1 : R2))
        (Icc t₁ B.τ) t :=
      h1w.smul contDiffWithinAt_const
    refine ⟨hs0.add hs1, ?_⟩
    rw [iteratedDerivWithin_fun_add ht hU hs0 hs1,
      iteratedDerivWithin_smul_const ht hU h0w, iteratedDerivWithin_smul_const ht hU h1w]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have he0 : ‖(e 0 : R2)‖ = 1 := by simp [e]
    have he1 : ‖(e 1 : R2)‖ = 1 := by simp [e]
    rw [he0, he1, mul_one, mul_one]
    linarith
  rw [iteratedDerivWithin_fun_sum ht hU (fun jj hjj ↦ ContDiffWithinAt.sum fun lq hlq ↦
      (hmodeW jj hjj lq hlq).1)]
  refine (norm_sum_le _ _).trans ?_
  have hinner : ∀ jj ∈ Finset.range (p.M - 1),
      ‖iteratedDerivWithin j' (fun s ↦
        ∑ lq ∈ sset jj, (cf jj lq.1 lq.2 0 s • e 0 + cf jj lq.1 lq.2 1 s • e 1)) (Icc t₁ B.τ) t‖ ≤
        ((2 : ℝ) ^ Mβ + 1) * 2 * (2 * Tb) := by
    intro jj hjj
    have hjj2 : jj + 2 ≤ p.M := by have := Finset.mem_range.1 hjj; omega
    rw [iteratedDerivWithin_fun_sum ht hU (fun lq hlq ↦ (hmodeW jj hjj lq hlq).1)]
    refine (norm_sum_le _ _).trans ?_
    have hcard : ((sset jj).card : ℝ) ≤ (2 ^ Mβ + 1) * 2 := by
      rw [hsset]
      simp only [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
      obtain ⟨hLth, -⟩ := piece_bands_ring Pr p R Nprev (jj + 2) (by omega)
      have : (piece Pr p R Nprev (jj + 2)).th.L + 1 ≤ 2 ^ Mβ + 1 :=
        Nat.succ_le_succ (hLth.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      exact_mod_cast Nat.mul_le_mul_right 2 this
    calc ∑ lq ∈ sset jj, ‖iteratedDerivWithin j' (fun s ↦
          cf jj lq.1 lq.2 0 s • e 0 + cf jj lq.1 lq.2 1 s • e 1) (Icc t₁ B.τ) t‖
        ≤ ∑ lq ∈ sset jj, 2 * Tb := Finset.sum_le_sum fun lq hlq ↦ (hmodeW jj hjj lq hlq).2
      _ = (sset jj).card * (2 * Tb) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ Mβ + 1) * 2 * (2 * Tb) := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hcount : ((Finset.range (p.M - 1)).card : ℝ) ≤ Mβ + 1 := by
    rw [Finset.card_range]
    have : p.M - 1 ≤ Mβ + 1 := by omega
    exact_mod_cast this
  have htot : ∑ jj ∈ Finset.range (p.M - 1),
      ‖iteratedDerivWithin j' (fun s ↦
        ∑ lq ∈ sset jj, (cf jj lq.1 lq.2 0 s • e 0 + cf jj lq.1 lq.2 1 s • e 1)) (Icc t₁ B.τ) t‖ ≤
      Kc * (Layer.rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
        (GT * p.N ^ (-(2 * p.β)) * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖))) := by
    calc _ ≤ ∑ jj ∈ Finset.range (p.M - 1),
          ((2 : ℝ) ^ Mβ + 1) * 2 * (2 * Tb) := Finset.sum_le_sum hinner
      _ = (Finset.range (p.M - 1)).card * (((2 : ℝ) ^ Mβ + 1) * 2 * (2 * Tb)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Mβ + 1) * (((2 : ℝ) ^ Mβ + 1) * 2 * (2 * Tb)) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = Kc * (Layer.rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
          (GT * p.N ^ (-(2 * p.β)) * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖))) := by
          rw [hKc, hTb]; ring
  refine htot.trans ?_
  have habs' := habs p.N hNa'
  rw [← hpβ] at habs'
  have hexp : p.N ^ (p.β / 4) * p.N ^ (-(2 * p.β)) = p.N ^ (-(7 / 4 * p.β)) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  have hrow0 : 0 ≤ Layer.rowG c j' := by unfold Layer.rowG; positivity
  have hlogmul : Real.log p.N ^ c₁ * Real.log p.N ^ c₂ = Real.log p.N ^ (c₁ + c₂) :=
    (Real.rpow_add (by linarith) _ _).symm
  calc Kc * (Layer.rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
      (GT * p.N ^ (-(2 * p.β)) * (Real.log p.N ^ c₂ * ‖R.xi p.N t‖)))
      = (Kc * (Real.log p.N ^ c₁ * Real.log p.N ^ c₂)) *
        (Layer.rowG c j' * (L + bbar * B.sigma κ) ^ j' *
          (GT * p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖)) := by ring
    _ = (Kc * Real.log p.N ^ (c₁ + c₂)) *
        (Layer.rowG c j' * (L + bbar * B.sigma κ) ^ j' *
          (GT * p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖)) := by rw [hlogmul]
    _ ≤ p.N ^ (p.β / 4) * (Layer.rowG c j' * (L + bbar * B.sigma κ) ^ j' *
        (GT * p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖)) :=
        mul_le_mul_of_nonneg_right habs' (by positivity)
    _ = Layer.rowG c j' * (L + bbar * B.sigma κ) ^ j' * (p.N ^ (p.β / 4) * p.N ^ (-(2 * p.β))) *
        (GT * ‖R.xi p.N t‖) := by ring
    _ = Layer.rowG c j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
        (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by
        rw [hexp, hGT]

/-- Gradient site rates: past a threshold in `N`, the time derivatives after `t₁` of the swirl
gradient error at the node are at most
`Cs (log N) ^ Cs (L + b σ) ^ j' N ^ (-7β/4) growth θ_seed |ξ|`. -/
theorem time_rates_site_grad_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Cs : ℕ → ℝ, (∀ n, 0 ≤ Cs n) ∧ ∃ Nthr : ℝ,
      ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ Layer.siteGrad (gamLayer Pr p R Nprev s) +
            R.Theta (ramp Pr B Nprev) p.thetaSeed s • R.xi p.N s) (Icc t₁ B.τ) t‖ ≤
          Cs j' * Real.log p.N ^ Cs j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
            (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by
  obtain ⟨c, hc1, Nthr, -, hrow⟩ := time_rates_site_grad_ring_aux_corr g Pr β Cg
    (timeRows_nodeJets_ring g Pr β Cg hCg) (nodeRows_piece_ring_s_pot_0_aux_siteAmps g Pr β Cg)
  refine ⟨fun n ↦ Layer.rowG c n, fun n ↦ by unfold Layer.rowG; positivity, Nthr, ?_⟩
  intro p hβ hN κ B R K Nprev hS hA i L hbg _ t₁ bbar ht₁ ht₁τ hamp j' hj' t ht
  beta_reduce
  have h := hrow p hβ hN R K Nprev hS hA i L hbg t₁ bbar ht₁ ht₁τ hamp j' hj' t ht
  refine h.trans ?_
  have hG := hS.gauge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hG1 : 1 ≤ Real.log p.N ^ Layer.rowG c j' :=
    Real.one_le_rpow hlog (by unfold Layer.rowG; positivity)
  have hP : 0 ≤ Layer.rowG c j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
      (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := (norm_nonneg _).trans h
  calc Layer.rowG c j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) * (R.growth t *
      p.thetaSeed * ‖R.xi p.N t‖)
      ≤ Layer.rowG c j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
        (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) *
          Real.log p.N ^ Layer.rowG c j' := le_mul_of_one_le_right hP hG1
    _ = Layer.rowG c j' * Real.log p.N ^ Layer.rowG c j' * (L + bbar * B.sigma κ) ^ j' * p.N ^
        (-(7 / 4 * p.β)) *
          (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by ring

/-- The threshold in `N` chosen by the kinematic time rows `timeRows_kin_ring`. -/
def NthrKinRing (g : RingGeom) (β Cg : ℝ) (hCg : 0 ≤ Cg) : ℝ :=
  Classical.choose (Classical.choose_spec
    (Classical.choose_spec (timeRows_kin_ring g β Cg hCg))).2.2

/-- The common threshold in `N` for all the time rates of the ring layer, the largest of the
individual thresholds. -/
@[expose]
def NthrRatesRing (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) : ℝ :=
  max
    (max
      (max
        (max
          (max
            (max (max (NthrKinRing g β Cg hCg)
              (Classical.choose (time_rates_fields_ring g Pr β Cg hCg χ₀ hχ)))
    (Classical.choose (time_rates_vel_ring g Kop hK Pr β Cg hCg χ₀ hχ)))
    (Classical.choose (time_rates_site_crude_ring g Kop hK Pr β Cg hCg χ₀ hχ)))
    (Classical.choose (Classical.choose_spec (time_rates_site_grad_ring g Pr β Cg hCg)).2))
    (Real.exp 1))
    (∑ n ∈ Finset.range (Nat.floor (1 / (8 * β)) - 10 + 2),
      |if hβ : 0 < β then
        Classical.choose (Layer.polylog_absorb
            (Classical.choose (time_rates_site_grad_ring g Pr β Cg hCg) n)
          (Classical.choose (time_rates_site_grad_ring g Pr β Cg hCg) n) (β / 8)
            (div_pos hβ (by norm_num)))
      else 0|))
    (Classical.choose (show ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gamLayer Pr p R Nprev z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ omegaLayerR Pr p R Nprev χ₀ z.1 z.2)
          (Icc B.tIn B.τ ×ˢ univ) ∧
        (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ vLayer Kop Pr p R Nprev χ₀ z.1 z.2 i)
          (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4))) ∧
        ContDiffOn ℝ ∞ (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) from by
      exact layer_jointSmooth_ring g Kop hK Pr β Cg χ₀ hχ))

/-- Past `NthrRatesRing` all the field, velocity and site rates hold together, with the site
gradient error at most `(L + b σ) ^ j' N ^ (-13β/8) growth θ_seed |ξ|`. -/
theorem nthrRatesRing_spec (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Cf Ccr : ℕ → ℝ, (∀ n, 0 ≤ Cf n ∧ 0 ≤ Ccr n) ∧
      ∀ (p : Layer.LayerParams), p.β = β → NthrRatesRing g Kop hK Pr β Cg hCg χ₀ hχ ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L →
        (∀ j' ≤ j + 1, ∀ k : ℕ, ∀ t ∈ Icc B.tIn B.τ,
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
            gamLayer Pr p R Nprev s x) (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (Cf (j' + k) * Real.log p.N ^ Cf (j' + k) * L ^ j' * p.thetaPark *
              p.N ^ ((j' + k : ℕ) : ℝ)) ∧
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
            omegaLayerR Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (Cf (j' + k) * Real.log p.N ^ Cf (j' + k) * L ^ j' *
              B.nu κ p.N * p.thetaPark *
              p.N ^ ((j' + k : ℕ) : ℝ)) ∧
          ∀ i : Fin 2,
            Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k
                (fun x ↦ iteratedDerivWithin j' (fun s ↦
                  vLayer Kop Pr p R Nprev χ₀ s x i) (Icc B.tIn B.τ) t) ≤
              ENNReal.ofReal (Cf (j' + k) * Real.log p.N ^ Cf (j' + k) * L ^ j' *
                B.nu κ p.N * p.thetaPark *
                p.N ^ ((j' + k : ℕ) : ℝ))) ∧
        (∀ j' ≤ j + 1, ∀ t ∈ Icc B.tIn B.τ,
          ‖iteratedDerivWithin j' (fun s ↦ Layer.siteGrad (gamLayer Pr p R Nprev s))
            (Icc B.tIn B.τ) t‖ ≤
            Ccr j' * Real.log p.N ^ Ccr j' * L ^ j' * p.thetaPark * p.N ^ ((j' + 1 : ℕ) : ℝ) ∧
          ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0)
            (Icc B.tIn B.τ) t‖ ≤
            Ccr j' * Real.log p.N ^ Ccr j' * L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^
              ((j' + 1 : ℕ) : ℝ)) ∧
        (j ≤ p.m0 → ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
          (∀ a ≤ j, ∀ s ∈ Icc t₁ B.τ,
            ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
              bbar * L ^ a) →
          ∀ j' ≤ j + 1, ∀ t ∈ Icc t₁ B.τ,
            ‖iteratedDerivWithin j' (fun s ↦ Layer.siteGrad (gamLayer Pr p R Nprev s) +
                R.Theta (ramp Pr B Nprev) p.thetaSeed s • R.xi p.N s) (Icc t₁ B.τ) t‖ ≤
              (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(13 / 8 * p.β)) *
                (R.growth t * p.thetaSeed * ‖R.xi p.N t‖)) := by
  obtain ⟨Cf, hCf0, hF⟩ := Classical.choose_spec (time_rates_fields_ring g Pr β Cg hCg χ₀ hχ)
  obtain ⟨Cv, hCv0, hV⟩ := Classical.choose_spec (time_rates_vel_ring g Kop hK Pr β Cg hCg χ₀ hχ)
  obtain ⟨Ccr, hCcr0, hCr⟩ :=
    Classical.choose_spec (time_rates_site_crude_ring g Kop hK Pr β Cg hCg χ₀ hχ)
  have hG := Classical.choose_spec (time_rates_site_grad_ring g Pr β Cg hCg)
  have hG2 := Classical.choose_spec hG.2
  refine ⟨fun n ↦ max (Cf n) (Cv n), Ccr, fun n ↦ ⟨(hCf0 n).trans (le_max_left _ _), hCcr0 n⟩, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA j L hBg hNL
  have hNpos : 0 < p.N := p.N_pos
  have hT0 : ∀ x : ℝ, x ≤ max (max (max (max (NthrKinRing g β Cg hCg)
      (Classical.choose (time_rates_fields_ring g Pr β Cg hCg χ₀ hχ)))
      (Classical.choose (time_rates_vel_ring g Kop hK Pr β Cg hCg χ₀ hχ)))
      (Classical.choose (time_rates_site_crude_ring g Kop hK Pr β Cg hCg χ₀ hχ)))
      (Classical.choose hG.2) → x ≤ p.N := by
    intro x hx
    refine le_trans (hx.trans ?_) hpN
    unfold NthrRatesRing
    exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hR1 : Classical.choose (time_rates_fields_ring g Pr β Cg hCg χ₀ hχ) ≤ p.N :=
    hT0 _
      ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans
        (le_max_left _ _))
  have hR2 : Classical.choose (time_rates_vel_ring g Kop hK Pr β Cg hCg χ₀ hχ) ≤ p.N :=
    hT0 _ (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hR3 : Classical.choose (time_rates_site_crude_ring g Kop hK Pr β Cg hCg χ₀ hχ) ≤ p.N :=
    hT0 _ ((le_max_right _ _).trans (le_max_left _ _))
  have hR4 : Classical.choose hG.2 ≤ p.N := hT0 _ (le_max_right _ _)
  have hRe : Real.exp 1 ≤ p.N := by
    refine le_trans ?_ hpN
    unfold NthrRatesRing
    exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hRe
  have hmono : ∀ C C' : ℝ, 0 ≤ C → C ≤ C' → C * Real.log p.N ^ C ≤ C' * Real.log p.N ^ C' :=
    fun C C' h0 h ↦ mul_le_mul h (Real.rpow_le_rpow_of_exponent_le hlog1 h)
      (Real.rpow_nonneg (by linarith) _) (h0.trans h)
  have hGa := hH.gauge
  have hL1 : 1 ≤ L := K.P_one.trans hBg.planar.P_le
  have hν : 0 ≤ B.nu κ p.N := (Layer.piece_size_om_aux_nu p B.toBackground K Nprev Cg hGa).1
  have hΘp : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  refine ⟨?_, fun j' hj' t ht ↦ hCr p hpβ hR3 R K Nprev hH hA j L hBg hNL j' hj' t ht, ?_⟩
  · intro j' hj' k t ht
    obtain ⟨h1, h2, -⟩ := hF p hpβ hR1 R K Nprev hH hA j L hBg hNL j' hj' k t ht
    have h3 := fun i ↦ hV p hpβ hR2 R K Nprev hH hA j L hBg hNL j' hj' k t ht i
    have hA0 : 0 ≤ L ^ j' * p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ) := by positivity
    have hB0 : 0 ≤ L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ) := by positivity
    have e1 : ∀ C : ℝ, C * Real.log p.N ^ C * L ^ j' * p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ) =
        (C * Real.log p.N ^ C) * (L ^ j' * p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ)) :=
          fun C ↦ by ring
    have e2 : ∀ C : ℝ, C * Real.log p.N ^ C * L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^
        ((j' + k : ℕ) : ℝ) =
        (C * Real.log p.N ^ C) * (L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ)) :=
          fun C ↦ by ring
    have hf1 :=
      mul_le_mul_of_nonneg_right
          (hmono _ _ (hCf0 (j' + k)) (le_max_left (Cf (j' + k)) (Cv (j' + k)))) hA0
    have hf2 :=
      mul_le_mul_of_nonneg_right
          (hmono _ _ (hCf0 (j' + k)) (le_max_left (Cf (j' + k)) (Cv (j' + k)))) hB0
    have hf3 :=
      mul_le_mul_of_nonneg_right
          (hmono _ _ (hCv0 (j' + k)) (le_max_right (Cf (j' + k)) (Cv (j' + k)))) hB0
    rw [← e1, ← e1] at hf1
    rw [← e2, ← e2] at hf2 hf3
    exact ⟨h1.trans (ENNReal.ofReal_le_ofReal hf1), h2.trans (ENNReal.ofReal_le_ofReal hf2),
      fun i ↦ (h3 i).trans (ENNReal.ofReal_le_ofReal hf3)⟩
  · intro hjm t₁ bbar ht₁ ht₁τ hamp j' hj' t ht
    have h := hG2 p hpβ hR4 R K Nprev hH hA j L hBg hjm t₁ bbar ht₁ ht₁τ hamp j' hj' t ht
    refine h.trans ?_
    have hβ : 0 < β := hpβ ▸ p.β_pos
    have hm0 : p.m0 = Nat.floor (1 / (8 * β)) - 10 := by unfold Layer.LayerParams.m0; rw [hpβ]
    have hmem : j' ∈ Finset.range (Nat.floor (1 / (8 * β)) - 10 + 2) :=
      Finset.mem_range.2 (by omega)
    have hPA := Layer.polylog_absorb (Classical.choose (time_rates_site_grad_ring g Pr β Cg hCg) j')
      (Classical.choose (time_rates_site_grad_ring g Pr β Cg hCg) j') (β / 8)
        (div_pos hβ (by norm_num))
    have hN0 : Classical.choose hPA ≤ p.N := by
      refine le_trans ?_ hpN
      unfold NthrRatesRing
      refine le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _))
      refine le_trans ?_ (Finset.single_le_sum (fun n _ ↦ abs_nonneg _) hmem)
      rw [dite_eq_left hβ]
      exact le_abs_self _
    have habs : Classical.choose (time_rates_site_grad_ring g Pr β Cg hCg) j' *
        Real.log p.N ^ Classical.choose (time_rates_site_grad_ring g Pr β Cg hCg) j' ≤
          p.N ^ (β / 8) :=
      Classical.choose_spec hPA p.N hN0
    have hexp7 : p.N ^ (β / 8) * p.N ^ (-(7 / 4 * p.β)) = p.N ^ (-(13 / 8 * p.β)) := by
      rw [← Real.rpow_add hNpos, hpβ]; ring_nf
    have hNinv : 0 ≤ Nprev⁻¹ := inv_nonneg.2 (zero_le_one.trans hGa.Nprev.1)
    have htIn : B.tIn ≤ t := by linarith [ht.1]
    have hgr : 0 ≤ R.growth t := (hA t ⟨htIn, ht.2⟩).1
    have hbbar : 0 ≤ bbar := by
      have h' := hamp 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
      rw [pow_zero, mul_one] at h'
      exact (norm_nonneg _).trans h'
    have hσ : 0 ≤ B.sigma κ := by unfold Layer.Background.sigma; exact Real.sqrt_nonneg _
    have hΘ : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    have hX : 0 ≤ (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
        (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by
      positivity
    calc _ = (Classical.choose (time_rates_site_grad_ring g Pr β Cg hCg) j' *
          Real.log p.N ^ Classical.choose (time_rates_site_grad_ring g Pr β Cg hCg) j') *
          ((L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
            (R.growth t * p.thetaSeed * ‖R.xi p.N t‖)) := by ring
      _ ≤ p.N ^ (β / 8) *
          ((L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
            (R.growth t * p.thetaSeed * ‖R.xi p.N t‖)) :=
          mul_le_mul_of_nonneg_right habs hX
      _ = (L + bbar * B.sigma κ) ^ j' * (p.N ^ (β / 8) * p.N ^ (-(7 / 4 * p.β))) *
          (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by ring
      _ = _ := by rw [hexp7]

/-- Past `NthrRatesRing` the amplitude generator is smooth with time derivatives at most
`Cb (log N) ^ Cb L ^ (a + 1)`. -/
theorem nthrRatesRing_kin (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Cx Cb : ℕ → ℝ, (∀ n, 1 ≤ Cx n ∧ 1 ≤ Cb n) ∧ (∀ n n', n ≤ n' → Cb n ≤ Cb n') ∧
      ∀ (p : Layer.LayerParams), p.β = β → NthrRatesRing g Kop hK Pr β Cg hCg χ₀ hχ ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L →
        Layer.FunTimeRows (Icc B.tIn B.τ) (fun s ↦ R.xiN s) (j + 1) (fun j' ↦
          Cx j' * Real.log p.N ^ Cx j' * L ^ j') ∧
        ContDiffOn ℝ ∞ (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) ∧
        (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
          ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
            Cb a * Real.log p.N ^ Cb a * L ^ (a + 1)) := by
  obtain ⟨h1, h2, h3⟩ :=
    Classical.choose_spec (Classical.choose_spec (timeRows_kin_ring g β Cg hCg))
  have h4 := Classical.choose_spec h3
  refine ⟨_, _, h1, h2, fun p hpβ hpN ↦ h4 p hpβ (le_trans ?_ hpN)⟩
  change NthrKinRing g β Cg hCg ≤ NthrRatesRing g Kop hK Pr β Cg hCg χ₀ hχ
  unfold NthrRatesRing
  exact le_trans
      (le_trans
        (le_trans
          (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
    (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)

end Layer
end Ring
end EulerBlowup
