/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Layer.Stage.LayerForce

public import EulerBlowup.Layer.TimeRates.Sources
import PDE.Spaces.Sobolev.Calculus.Product.ClassicalLeibniz
import BoussinesqBlowup.Layer.TimeRates.Force.Total.Quadratic

/-!
# Smoothness of the parts of the good force

The parts of the good force of each piece, quadratic, both leaks, brace, transport and `RX`, are
jointly smooth in time and space on the stage interval (`time_rates_force_good_smooth_ring`). It
also proves the Leibniz bounds for products in time and space
(`time_rates_force_good_transport_ring_s_asm_1_aux_remTerm`,
`time_rates_force_good_transport_ring_s_asm_1_aux_prodRows`), the Taylor remainder on a ball and
the time rows of the axial weights and their Taylor remainders
(`time_rates_force_good_transport_ring_s_asm_1_aux_weightRem`).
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

/-- A function jointly smooth on the moving half plane around the node, vanishing off the closed
ball of radius `ρ` with `ρ + R₀ / 2 < r₀`, is jointly smooth on the stage interval times `ℝ²`. -/
private theorem time_rates_force_good_smooth_ring_s_asm_2_aux_glue {g : RingGeom}
    {B : NodeBackground g}
    (hwf : B.WellFormed) (F : ℝ → R2 → ℝ) (ρ : ℝ)
    (hρ : ρ + g.R₀ / 2 < g.r₀)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)})
    (hz : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) ρ, F s x = 0) :
    Layer.EnvSmooth (Icc B.tIn B.τ) F := by
  obtain ⟨-, -, hradeq, hradj, -, hhalf⟩ := pjw_s_pot_6_aux2_rad B hwf
  intro z hzS
  have hs : z.1 ∈ Icc B.tIn B.τ := (Set.mem_prod.mp hzS).1
  by_cases hx : z.2 ∈ Metric.closedBall (0 : R2) ρ
  · have hpos : 0 < B.rad z.1 z.2 := by
      rw [hradeq]
      have h1 : |z.2 1| ≤ ‖z.2‖ := by
        have := PiLp.norm_apply_le z.2 1; rwa [Real.norm_eq_abs] at this
      have h2 : |(B.xc z.1) 1| ≤ ‖B.xc z.1‖ := by
        have := PiLp.norm_apply_le (B.xc z.1) 1; rwa [Real.norm_eq_abs] at this
      have h3 : ‖B.xc z.1‖ ≤ g.R₀ / 2 := hwf.node_ok z.1 hs
      have h4 : ‖z.2‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have h1' := (abs_le.mp h1).1
      have h2' := (abs_le.mp h2).1
      change 0 < g.rc B.xc z.1 + z.2 1
      unfold RingGeom.rc RingGeom.rad Ring3D.rr
      linarith
    have hD : {w : ℝ × R2 | w.1 ∈ Icc B.tIn B.τ ∧ w.2 ∈ halfPlaneN g (B.xc w.1)} ∈
        𝓝[Icc B.tIn B.τ ×ˢ univ] z := by
      have hc : ContinuousWithinAt (fun w : ℝ × R2 ↦ B.rad w.1 w.2) (Icc B.tIn B.τ ×ˢ univ) z :=
        hradj.continuousOn z hzS
      have h1 := hc.preimage_mem_nhdsWithin (Ioi_mem_nhds hpos)
      filter_upwards [h1, self_mem_nhdsWithin] with w hw hwS
      exact ⟨(Set.mem_prod.mp hwS).1, (hhalf w.1 w.2).mpr hw⟩
    exact (hF z ⟨hs, (hhalf _ _).mpr hpos⟩).mono_of_mem_nhdsWithin hD
  · have hU : (Metric.closedBall (0 : R2) ρ)ᶜ ∈
        𝓝 z.2 := Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx
    have h2 : {w : ℝ × R2 | w.2 ∈ (Metric.closedBall (0 : R2) ρ)ᶜ} ∈ 𝓝 z :=
      continuous_snd.continuousAt.preimage_mem_nhds hU
    have hev : (fun w : ℝ × R2 ↦ F w.1 w.2) =ᶠ[𝓝[Icc B.tIn B.τ ×ˢ univ] z] fun _ ↦ 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with w hw hwS
      exact hz w.1 (Set.mem_prod.mp hwS).1 w.2 hw
    exact contDiffWithinAt_const.congr_of_eventuallyEq hev (hz z.1 hs z.2 hx)

/-- The mean field velocity `vMf` of a vorticity profile vanishes off a closed set off which every
vorticity envelope vanishes. -/
private theorem time_rates_force_good_smooth_ring_s_asm_2_aux_vMf_zero {κ : ℝ}
    {M : ℕ} {g : RingGeom}
    {B : NodeBackground g} {K : Set R2} (hK : IsClosed K)
    (R : NodeRecipeKin κ M B) (N : ℝ) {P : Layer.Pres2} {t : ℝ}
    (h : ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, P.om.g l sl t x = 0) :
      ∀ x ∉ K, Def46r.vMf B R N P t x = 0 := by
  intro x hx
  unfold Def46r.vMf Def46r.vMfun
  exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦
    vK_ring_eq_zero_off hK (h l q) g (B.xc t) N _ _ M x hx

/-- An advection `u · ∇f` vanishes off a closed set off which `f` vanishes. -/
theorem time_rates_force_good_smooth_ring_s_asm_2_aux_advect_zero {K : Set R2} (hK : IsClosed K)
    (u : R2 → R2) {f : R2 → ℝ}
    (hf : ∀ x ∉ K, f x = 0) : ∀ x ∉ K, advect u f x = 0 := by
  intro x hx
  have hd := Layer.fderiv_eq_zero_of_eq_zero_off hK hf x hx
  simp [advect, pd, hd]

/-- An advection `u · ∇f` vanishes where `u` does. -/
private theorem time_rates_force_good_smooth_ring_s_asm_2_aux_advect_zero' {u : R2 → R2} {x : R2}
    (hu : u x = 0) (f : R2 → ℝ) : advect u f x = 0 := by
  simp [advect, hu]

/-- The parts of the good force of each piece `1 ≤ jp ≤ M` are jointly smooth in `(t, x)` on the
stage interval: quadratic, both leaks, brace, transport and `RX` for swirl and vorticity, and the
torque and stretching remainders for vorticity. So are the good force of index `0` and the real
parts of the error `Ftilde` of the last piece. The vorticity parts also vanish outside the closed
ball of radius `2 R₀` at every time of the stage, which the velocity norm of their time derivatives
needs. -/
theorem time_rates_force_good_smooth_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      (∀ jp, 1 ≤ jp → jp ≤ p.M →
        Layer.EnvSmooth (Icc B.tIn B.τ) (Def46r.FgG_quad B R p.N (pieceFam Pr p R Nprev jp) jp) ∧
        Layer.EnvSmooth (Icc B.tIn B.τ)
          (Def46r.FgG_leakSelf B Kop R p.N (pieceFam Pr p R Nprev jp) jp) ∧
        Layer.EnvSmooth (Icc B.tIn B.τ)
          (Def46r.FgG_leakOlder B Kop R p.N (pieceFam Pr p R Nprev jp) jp) ∧
        Layer.EnvSmooth (Icc B.tIn B.τ)
          (Def46r.FgG_brace B Kop R p.N (pieceFam Pr p R Nprev jp) jp) ∧
        Layer.EnvSmooth (Icc B.tIn B.τ)
          (Def46r.FgG_transport B R p.N (pieceFam Pr p R Nprev jp) jp) ∧
        Layer.EnvSmooth (Icc B.tIn B.τ) (Def46r.FgG_RX B R p.N (pieceFam Pr p R Nprev jp) jp) ∧
        (Layer.EnvSmooth (Icc B.tIn B.τ) (Def46r.FgO_quad B R p.N (pieceFam Pr p R Nprev jp) jp) ∧
          ∀ s ∈ Icc B.tIn B.τ, tsupport (Def46r.FgO_quad B R p.N (pieceFam Pr p R Nprev jp) jp s) ⊆
            Metric.closedBall (0 : R2) (2 * g.R₀)) ∧
        (Layer.EnvSmooth (Icc B.tIn B.τ)
          (Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev jp) jp) ∧
          ∀ s ∈ Icc B.tIn B.τ, tsupport
            (Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev jp) jp s) ⊆
            Metric.closedBall (0 : R2) (2 * g.R₀)) ∧
        (Layer.EnvSmooth (Icc B.tIn B.τ)
          (Def46r.FgO_leakSelf B Kop R p.N (pieceFam Pr p R Nprev jp) jp) ∧
          ∀ s ∈ Icc B.tIn B.τ, tsupport
            (Def46r.FgO_leakSelf B Kop R p.N (pieceFam Pr p R Nprev jp) jp s) ⊆
            Metric.closedBall (0 : R2) (2 * g.R₀)) ∧
        (Layer.EnvSmooth (Icc B.tIn B.τ)
          (Def46r.FgO_leakOlder B Kop R p.N (pieceFam Pr p R Nprev jp) jp) ∧
          ∀ s ∈ Icc B.tIn B.τ, tsupport
            (Def46r.FgO_leakOlder B Kop R p.N (pieceFam Pr p R Nprev jp) jp s) ⊆
            Metric.closedBall (0 : R2) (2 * g.R₀)) ∧
        (Layer.EnvSmooth (Icc B.tIn B.τ)
          (Def46r.FgO_brace B Kop R p.N (pieceFam Pr p R Nprev jp) jp) ∧
          ∀ s ∈ Icc B.tIn B.τ, tsupport
            (Def46r.FgO_brace B Kop R p.N (pieceFam Pr p R Nprev jp) jp s) ⊆
            Metric.closedBall (0 : R2) (2 * g.R₀)) ∧
        (Layer.EnvSmooth (Icc B.tIn B.τ)
          (Def46r.FgO_transport B R p.N (pieceFam Pr p R Nprev jp) jp) ∧
          ∀ s ∈ Icc B.tIn B.τ, tsupport
            (Def46r.FgO_transport B R p.N (pieceFam Pr p R Nprev jp) jp s) ⊆
            Metric.closedBall (0 : R2) (2 * g.R₀)) ∧
        (Layer.EnvSmooth (Icc B.tIn B.τ) (Def46r.FgO_RX B R p.N (pieceFam Pr p R Nprev jp) jp) ∧
          ∀ s ∈ Icc B.tIn B.τ, tsupport (Def46r.FgO_RX B R p.N (pieceFam Pr p R Nprev jp) jp s) ⊆
            Metric.closedBall (0 : R2) (2 * g.R₀)) ∧
        (Layer.EnvSmooth (Icc B.tIn B.τ)
          (Def46r.FgO_torqueRem B R p.N (pieceFam Pr p R Nprev jp) jp) ∧
          ∀ s ∈ Icc B.tIn B.τ, tsupport
            (Def46r.FgO_torqueRem B R p.N (pieceFam Pr p R Nprev jp) jp s) ⊆
            Metric.closedBall (0 : R2) (2 * g.R₀)) ∧
        (Layer.EnvSmooth (Icc B.tIn B.τ)
          (Def46r.FgO_stretchRem B R p.N (pieceFam Pr p R Nprev jp) jp) ∧
          ∀ s ∈ Icc B.tIn B.τ, tsupport
            (Def46r.FgO_stretchRem B R p.N (pieceFam Pr p R Nprev jp) jp s) ⊆
            Metric.closedBall (0 : R2) (2 * g.R₀)) ∧
        True) ∧
      Layer.EnvSmooth (Icc B.tIn B.τ) (FgoodG Kop Pr p R Nprev 0) ∧
      (Layer.EnvSmooth (Icc B.tIn B.τ) (FgoodO Kop Pr p R Nprev 0) ∧
        ∀ s ∈ Icc B.tIn B.τ, tsupport (FgoodO Kop Pr p R Nprev 0 s) ⊆
          Metric.closedBall (0 : R2) (2 * g.R₀)) ∧
      Layer.EnvSmooth (Icc B.tIn B.τ) (Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M)) ∧
      (Layer.EnvSmooth (Icc B.tIn B.τ) (Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M)) ∧
        ∀ s ∈ Icc B.tIn B.τ, tsupport (Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s) ⊆
          Metric.closedBall (0 : R2) (2 * g.R₀)) := by
  refine ⟨0, ?_⟩
  intro p _ _ κ B R K Nprev hH hGl _ _ _
  have hwf := hH.wf
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  have hM1 : 1 ≤ p.M := by
    unfold Layer.LayerParams.M; exact Nat.one_le_ceil_iff.2 (by have := p.β_pos; positivity)
  obtain ⟨hN, hr, hrR, hpos, hrad, _, _, hX⟩ := pjw_s_pot_6_aux2_discharge B p R K Nprev Cg hH
  have hR0 := g.R₀_pos; have hr0 := g.r₀_pos; have hRle := g.R₀_le
  set Kp : Set R2 := Metric.closedBall (0 : R2) (p.gammaStar * p.ell)
  set Kc : Set R2 := Metric.closedBall (0 : R2) (2 * g.R₀) with hKc
  set K2 : Set R2 := Metric.closedBall (0 : R2) (2 * g.R₀)
  have hKpcl : IsClosed Kp := Metric.isClosed_closedBall
  have hKccl : IsClosed Kc := Metric.isClosed_closedBall
  have hK2cl : IsClosed K2 := Metric.isClosed_closedBall
  have hKpc : Kp ⊆ Kc := Metric.closedBall_subset_closedBall (by linarith)
  have hKc2 : Kc ⊆ K2 := Metric.closedBall_subset_closedBall (by linarith)
  have hρc : 2 * g.R₀ + g.R₀ / 2 < g.r₀ := by linarith
  have hρ2 : 2 * g.R₀ + g.R₀ / 2 < g.r₀ := by linarith
  have upK : ∀ {f : R2 → ℝ} {A A' : Set R2}, A ⊆ A' → (∀ x ∉ A, f x = 0) → ∀ x ∉ A', f x = 0 :=
    fun hAA hf x hx ↦ hf x fun h ↦ hx (hAA h)
  have toTs : ∀ {f : R2 → ℝ} {A : Set R2}, IsClosed A → (∀ x ∉ A, f x = 0) → tsupport f ⊆ A :=
    fun hA hf ↦ closure_minimal (fun x hx ↦ by by_contra h; exact hx (hf x h)) hA
  obtain ⟨hΦ, hRh⟩ := pjw_s_pot_6_auxdProps R hwf hH.coefSmooth.1 hH.coefSmooth.2.1
      (pjw_s_pot_6_aux2_mu B hwf)
  have hsupp := pjw_s_pot_6_auxdSupp Pr p R K Nprev Cg hH
  obtain ⟨hFam, hFt⟩ := pjw_s_pot_6_auxdFam Pr p R Nprev hwf hΦ hRh _ hsupp
    (pjw_s_pot_6_aux2_Ft_of_supp B p R K Nprev Cg hH)
  obtain ⟨_, _, _, _, _, _, -, -, -⟩ := pjw_s_pot_6_aux2_bg B hwf
  have hOmz : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Kc, B.Om s x = 0 := fun s hs x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hGl.omSupp s hs h)
  have hThz : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ K2, B.Th s x = 0 := fun s hs x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hGl.thSupp s hs h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro jp _ _
    set Z : ℕ → Layer.Pres2 := pieceFam Pr p R Nprev jp
    have hZ : ∀ i, (∀ (l : ℕ) (sl : Fin 2),
        ContDiffOn ℝ ∞ (Function.uncurry (((Z i).th).g l sl)) (Icc B.tIn B.τ ×ˢ univ)) ∧
        (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (((Z i).om).g l sl))
          (Icc B.tIn B.τ ×ˢ univ)) :=
      fun i ↦ ⟨fun l sl ↦ (hFam jp i l sl).1, fun l sl ↦ (hFam jp i l sl).2⟩
    have hZs := hsupp jp
    have hS := pjw_s_pot_6_aux2_sumTo B hZ
    have hZv : ∀ i, ∀ t ∈ Icc B.tIn B.τ,
        (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kp, (Z i).th.g l sl t x = 0) ∧
        (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kp, (Z i).om.g l sl t x = 0) := fun i t ht ↦
      ⟨fun l sl x hx ↦ (hZs i t ht l sl x hx).1, fun l sl x hx ↦ (hZs i t ht l sl x hx).2⟩
    have hSv : ∀ n, ∀ t ∈ Icc B.tIn B.τ,
        (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kp, (sumTo Z n).th.g l sl t x = 0) ∧
        (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kp, (sumTo Z n).om.g l sl t x = 0) :=
      fun n t ht ↦ pjw_s_pot_6_aux2_sumTo_supp (t := t) (fun i ↦ hZv i t ht) n
    have hVj := fun m ↦ pjw_s_pot_6_auxv_vMpres hwf R hX p.N hN hr hpos hrad (hZ jp).2
        (fun t ht ↦ (hZv jp t ht).2) m
    have hVs := fun m ↦ pjw_s_pot_6_auxv_vMpres hwf R hX p.N hN hr hpos hrad (hS (jp - 1)).2
      (fun t ht ↦ (hSv (jp - 1) t ht).2) m
    have hMj := vel_s_pot_8_aux_vMf hwf R hX p.N hpos hrad (P := Z jp) (hZ jp).2
        (fun t ht ↦ (hZv jp t ht).2)
    have hMs := vel_s_pot_8_aux_vMf hwf R hX p.N hpos hrad (P := sumTo Z (jp - 1))
        (hS (jp - 1)).2
      (fun t ht ↦ (hSv (jp - 1) t ht).2)
    have hRj := pjw_s_pot_6_aux2_real B R hwf p.N (hZ jp).1 (hZ jp).2
    have hRs := pjw_s_pot_6_aux2_real B R hwf p.N (hS (jp - 1)).1 (hS (jp - 1)).2
    have hRjv : ∀ t ∈ Icc B.tIn B.τ, (∀ x ∉ Kp, Layer.Pres2.realTh R.X p.N (Z jp) t x = 0) ∧
        (∀ x ∉ Kp, Layer.Pres2.realOm R.X p.N (Z jp) t x = 0) := fun t ht ↦
      Layer.Fgood_jointSmooth_auxRealSupp R.X p.N (t := t) (hZv jp t ht)
    have hRsv : ∀ n, ∀ t ∈ Icc B.tIn B.τ,
        (∀ x ∉ Kp, Layer.Pres2.realTh R.X p.N (sumTo Z n) t x = 0) ∧
        (∀ x ∉ Kp, Layer.Pres2.realOm R.X p.N (sumTo Z n) t x = 0) := fun n t ht ↦
      Layer.Fgood_jointSmooth_auxRealSupp R.X p.N (t := t) (hSv n t ht)
    have hsuppRj : ∀ t ∈ Icc B.tIn B.τ, tsupport (Layer.Pres2.realOm R.X p.N (Z jp) t) ⊆ Kp :=
      fun t ht ↦ toTs hKpcl (hRjv t ht).2
    have hsuppRs : ∀ t ∈ Icc B.tIn B.τ,
        tsupport (Layer.Pres2.realOm R.X p.N (sumTo Z (jp - 1)) t) ⊆ Kp :=
      fun t ht ↦ toTs hKpcl (hRsv (jp - 1) t ht).2
    have hEj := vel_s_pot_8_aux_vEx hwf Kop hK R p.N (Z jp) hRj.2 hrR hsuppRj
    have hEs := vel_s_pot_8_aux_vEx hwf Kop hK R p.N (sumTo Z (jp - 1)) hRs.2 hrR hsuppRs
    obtain ⟨⟨t1, t2, t3, t4, t5, t6⟩, ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩⟩ :=
      time_rates_force_good_smooth_ring_s_asm_2_aux_Fg B Kop R hwf p.N jp hZ hVj hVs hEj hEs hMj hMs
    have hMfz : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∉ Kp, Def46r.vMf B R p.N (Z jp) t x = 0 := fun t ht ↦
      time_rates_force_good_smooth_ring_s_asm_2_aux_vMf_zero hKpcl R p.N (hZv jp t ht).2
    have hVPj : ∀ t ∈ Icc B.tIn B.τ, ∀ m : Fin 2, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kp,
        (vMpres g B.xc p.M R.X p.N (Z jp).om m).g l sl t x = 0 := fun t ht m ↦
      vMpres_eq_zero_off g B.xc hKpcl p.M (hZv jp t ht).2 m
    have hVPs : ∀ t ∈ Icc B.tIn B.τ, ∀ m : Fin 2, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kp,
        (vMpres g B.xc p.M R.X p.N (sumTo Z (jp - 1)).om m).g l sl t x = 0 := fun t ht m ↦
      vMpres_eq_zero_off g B.xc hKpcl p.M (hSv (jp - 1) t ht).2 m
    have zG1 : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ K2, Def46r.FgG_quad B R p.N Z jp s x = 0 := by
      intro s hs x hx
      have h := Layer.pres_add_eq_zero_off
        (Layer.pres_dot_eq_zero_off (V := fun m ↦
          Layer.presGrad R.X p.N m (sumTo Z jp).th) (hVPj s hs))
        (Layer.pres_dot_eq_zero_off (V := fun m ↦ Layer.presGrad R.X p.N m (Z jp).th) (hVPs s hs))
      exact upK (hKpc.trans hKc2) (fun y hy ↦ h 0 1 y hy) x hx
    have zG2 : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ K2, Def46r.FgG_leakSelf B Kop R p.N Z jp s x =
        0 := fun s hs ↦
      upK (hKpc.trans hKc2) (time_rates_force_good_smooth_ring_s_asm_2_aux_advect_zero
        hKpcl _ (hRsv jp s hs).1)
    have zG3 : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ K2, Def46r.FgG_leakOlder B Kop R p.N Z jp s x =
        0 := fun s hs ↦
      upK (hKpc.trans hKc2) (time_rates_force_good_smooth_ring_s_asm_2_aux_advect_zero
        hKpcl _ (hRjv s hs).1)
    have zG4 : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ K2, Def46r.FgG_brace B Kop R p.N Z jp s x = 0 := by
      intro s hs x hx
      unfold Def46r.FgG_brace
      rw [time_rates_force_good_smooth_ring_s_asm_2_aux_advect_zero hK2cl _ (hThz s hs) x hx,
        time_rates_force_good_smooth_ring_s_asm_2_aux_advect_zero'
          (hMfz s hs x fun h ↦ hx (hKc2 (hKpc h))) _, sub_zero]
    have zG5 : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ K2, Def46r.FgG_transport B R p.N Z jp s x =
        0 := fun s hs ↦
      upK (hKpc.trans hKc2) (time_rates_force_good_smooth_ring_s_asm_2_aux_advect_zero
        hKpcl _ (hRjv s hs).1)
    have zG6 : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ K2, Def46r.FgG_RX B R p.N Z jp s x = 0 := by
      intro s hs x hx
      unfold Def46r.FgG_RX
      exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ by
        rw [(hZv jp s hs).1 l q x fun h ↦ hx (hKc2 (hKpc h))]; ring
    have zO1 : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Kc, Def46r.FgO_quad B R p.N Z jp s x = 0 := by
      intro s hs x hx
      have hq := Layer.pres_add_eq_zero_off
        (Layer.pres_dot_eq_zero_off (V := fun m ↦
          Layer.presGrad R.X p.N m (Layer.omToTrig (sumTo Z jp).om)) (hVPj s hs))
        (Layer.pres_dot_eq_zero_off (V := fun m ↦
          Layer.presGrad R.X p.N m (Layer.omToTrig (Z jp).om)) (hVPs s hs))
      have hsq := Layer.pres_smulFun_eq_zero_off (fun t x ↦ -B.PMinvR p.M t x)
        (Layer.pres_add_eq_zero_off
          (Layer.pres_mul_eq_zero_off (Q := Layer.omToTrig (sumTo Z jp).om) (hVPj s hs 1))
          (Layer.pres_mul_eq_zero_off (Q := Layer.omToTrig (Z jp).om) (hVPs s hs 1)))
      have e1 : (Def46r.quadO B R p.N Z jp).g 0 1 s x = 0 := upK hKpc (fun y hy ↦ hq 0 1 y hy) x hx
      have e2 : (Def46r.stretchQuadO B R p.N Z jp).g 0 1 s x = 0 :=
        upK hKpc (fun y hy ↦ hsq 0 1 y hy) x hx
      change (Def46r.quadO B R p.N Z jp).g 0 1 s x +
          (Def46r.stretchQuadO B R p.N Z jp).g 0 1 s x = 0
      rw [e1, e2, add_zero]
    have zO2 : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Kc, Def46r.FgO_bilinearZero B R p.N Z jp s x = 0 := by
      intro s hs x hx
      have hb := Layer.pres_smulFun_eq_zero_off (fun t x ↦ -B.PMinvR3 p.M t x)
        (Layer.presGrad_eq_zero_off (X := R.X) (N := p.N) hKpcl
          (Layer.pres_mul_eq_zero_off
            (Q := Analysis.Pres.add (sumTo Z (jp - 1)).th (sumTo Z jp).th)
            (hZv jp s hs).1) 0)
      exact upK hKpc (fun y hy ↦ hb 0 1 y hy) x hx
    have zO3 : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Kc, Def46r.FgO_leakSelf B Kop R p.N Z jp s x = 0 := by
      intro s hs x hx
      unfold Def46r.FgO_leakSelf
      rw [upK hKpc (time_rates_force_good_smooth_ring_s_asm_2_aux_advect_zero
          hKpcl _ (hRsv jp s hs).2) x hx,
        upK hKpc (hRsv jp s hs).2 x hx, mul_zero, sub_zero]
    have zO4 : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Kc, Def46r.FgO_leakOlder B Kop R p.N Z jp s x = 0 := by
      intro s hs x hx
      unfold Def46r.FgO_leakOlder
      rw [upK hKpc (time_rates_force_good_smooth_ring_s_asm_2_aux_advect_zero
          hKpcl _ (hRjv s hs).2) x hx,
        upK hKpc (hRjv s hs).2 x hx, mul_zero, sub_zero]
    have zO5 : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Kc, Def46r.FgO_brace B Kop R p.N Z jp s x = 0 := by
      intro s hs x hx
      have hv : Def46r.vMf B R p.N (Z jp) s x = 0 := hMfz s hs x fun h ↦ hx (hKpc h)
      unfold Def46r.FgO_brace
      rw [time_rates_force_good_smooth_ring_s_asm_2_aux_advect_zero hKccl _ (hOmz s hs) x hx,
          hOmz s hs x hx,
        time_rates_force_good_smooth_ring_s_asm_2_aux_advect_zero' hv _, hv]
      simp
    have zO6 : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Kc, Def46r.FgO_transport B R p.N Z jp s x = 0 := by
      intro s hs x hx
      unfold Def46r.FgO_transport
      rw [upK hKpc (time_rates_force_good_smooth_ring_s_asm_2_aux_advect_zero hKpcl _ (hRjv s hs).2)
          x hx, upK hKpc (hRjv s hs).2 x hx,
        mul_zero, sub_zero]
    have zO7 : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Kc, Def46r.FgO_torqueRem B R p.N Z jp s x = 0 := by
      intro s hs x hx
      have hprod : ∀ y ∉ Kp, (fun y ↦ Layer.Pres2.realTh R.X p.N (Z jp) s y *
          (Layer.Pres2.realTh R.X p.N (sumTo Z (jp - 1)) s y +
            Layer.Pres2.realTh R.X p.N (sumTo Z jp) s y)) y = 0 :=
        fun y hy ↦ by simp only; rw [(hRjv s hs).1 y hy, zero_mul]
      unfold Def46r.FgO_torqueRem
      rw [upK hKpc (pd_eq_zero_off hKpcl (hRjv s hs).1 0) x hx,
          upK hKpc (hRjv s hs).1 x hx,
        upK hKpc (pd_eq_zero_off hKpcl hprod 0) x hx]
      ring
    have zO8 : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Kc, Def46r.FgO_stretchRem B R p.N Z jp s x = 0 := by
      intro s hs x hx
      unfold Def46r.FgO_stretchRem
      rw [upK hKpc (hRsv jp s hs).2 x hx, upK hKpc (hRjv s hs).2 x hx]
      ring
    have zO9 : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Kc, Def46r.FgO_RX B R p.N Z jp s x = 0 := by
      intro s hs x hx
      unfold Def46r.FgO_RX
      rw [neg_eq_zero]
      exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ by
        rw [(hZv jp s hs).2 l q x fun h ↦ hx (hKpc h)]; ring
    have gl2 : ∀ {F : ℝ → R2 → ℝ}, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2)
        {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} →
        (∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ K2, F s x = 0) → Layer.EnvSmooth (Icc B.tIn B.τ) F :=
      fun hF hz ↦ time_rates_force_good_smooth_ring_s_asm_2_aux_glue hwf _ _ hρ2 hF hz
    have glc : ∀ {F : ℝ → R2 → ℝ}, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2)
        {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} →
        (∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Kc, F s x = 0) →
        Layer.EnvSmooth (Icc B.tIn B.τ) F ∧ ∀ s ∈ Icc B.tIn B.τ, tsupport (F s) ⊆ Kc :=
      fun hF hz ↦ ⟨time_rates_force_good_smooth_ring_s_asm_2_aux_glue hwf _ _ hρc hF hz, fun s hs ↦
        toTs hKccl (hz s hs)⟩
    exact ⟨gl2 t1 zG1, gl2 t2 zG2, gl2 t3 zG3, gl2 t4 zG4, gl2 t5 zG5, gl2 t6 zG6,
      glc o1 zO1, glc o2 zO2, glc o3 zO3, glc o4 zO4, glc o5 zO5, glc o6 zO6, glc o9 zO9,
        glc o7 zO7, glc o8 zO8,
      trivial⟩
  · have hI := pjw_s_pot_6_auxdIns Pr p R Nprev hΦ hRh
    have hR0 := pjw_s_pot_6_aux2_real B R hwf p.N (P := insertionForce Pr p R Nprev)
      (fun l sl ↦ (hI l sl).1) (fun l sl ↦ (hI l sl).2)
    exact hR0.1.congr fun z _ ↦ by simp [FgoodG, Function.uncurry]
  · have hI := pjw_s_pot_6_auxdIns Pr p R Nprev hΦ hRh
    have hR0 := pjw_s_pot_6_aux2_real B R hwf p.N (P := insertionForce Pr p R Nprev)
      (fun l sl ↦ (hI l sl).1) (fun l sl ↦ (hI l sl).2)
    refine ⟨hR0.2.congr fun z _ ↦ by simp [FgoodO, Function.uncurry], ?_⟩
    intro s hs
    have hUsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
        (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
      exact hwf.smoothU.mono (pjw_s_pot_6_aux10_Dgeom B hwf).2.2.1
    have hDc : ContinuousOn (fun t ↦ B.D t) (Icc B.tIn B.τ) :=
      continuousOn_D_of_contDiffOn B.toBackground hwf.tIn_lt
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous)
        (by change -(3 * g.r₀ / 4) < (0 : R2) 1; simp; linarith [g.r₀_pos]) hUsm
    have hcyc : ∀ x, R.Phi B.tIn B.tIn (R.Phi B.tIn s x) = R.Phi B.tIn s x := by
      intro x
      have h := Layer.linPropagator_cocycle (fun t ↦ B.D t) B.tIn B.τ hDc R.Phi R.flow s hs B.tIn
          htIn B.tIn htIn
      exact DFunLike.congr_fun h x
    have hins := Layer.pres2_smulTime_eq_zero_off (rampDeriv Pr B Nprev)
      (solOp_eq_zero_off_seedSupp_ring Pr p R p.N B.tIn s hcyc
        (seedMode_eq_zero_off_seedSupp_ring Pr p R (R.flow.init B.tIn htIn) B.tIn).1
        (seedMode_eq_zero_off_seedSupp_ring Pr p R (R.flow.init B.tIn htIn) B.tIn).2)
    have hseed := (layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH s hs).2
    have h0 := (Layer.Fgood_jointSmooth_auxRealSupp R.X p.N (t := s) hins).2
    refine toTs hKccl fun x hx ↦ ?_
    change Layer.Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) s x = 0
    exact h0 x fun h ↦ hx (hKpc (Metric.ball_subset_closedBall (hseed h)))
  · have hT := (hFt p.M hM1)
    have hR := pjw_s_pot_6_aux2_real B R hwf p.N (P := Ftilde Pr p R Nprev p.M)
      (fun l sl ↦ (hT l sl).2.2.1) (fun l sl ↦ (hT l sl).2.2.2)
    exact hR.1.congr fun z _ ↦ by simp only [Function.uncurry]
  · have hT := (hFt p.M hM1)
    have hR := pjw_s_pot_6_aux2_real B R hwf p.N (P := Ftilde Pr p R Nprev p.M)
      (fun l sl ↦ (hT l sl).2.2.1) (fun l sl ↦ (hT l sl).2.2.2)
    refine ⟨hR.2.congr fun z _ ↦ by simp only [Function.uncurry], fun s hs ↦ ?_⟩
    obtain ⟨hrows, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH s hs
    have hv : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kp, (Ftilde Pr p R Nprev p.M).th.g l sl s x = 0) ∧
        (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kp, (Ftilde Pr p R Nprev p.M).om.g l sl s x = 0) := by
      refine ⟨fun l sl x hx ↦ ?_, fun l sl x hx ↦ ?_⟩
      · exact image_eq_zero_of_notMem_tsupport fun h ↦
          hx (Metric.ball_subset_closedBall (hseed ((hrows p.M hM1 l sl).2.2.1 h)))
      · exact image_eq_zero_of_notMem_tsupport fun h ↦
          hx (Metric.ball_subset_closedBall (hseed ((hrows p.M hM1 l sl).2.2.2 h)))
    exact toTs hKccl (upK hKpc (Layer.Fgood_jointSmooth_auxRealSupp R.X p.N (t := s) hv).2)

/-- Leibniz bound for a product `c Fr` in time and space, with `Fr` supported in the ball of radius
`ℓ₀` and `c` bounded on the ball of radius `4 ℓ₀` with each space derivative costing `(4 ℓ₀)⁻¹`.
Each term of the Leibniz sum in time and the whole sum are bounded in `C^m`. -/
theorem time_rates_force_good_transport_ring_s_asm_1_aux_remTerm {tIn τ : ℝ}
    (hab : tIn < τ) (m j' : ℕ)
    (c : ℝ → R2 → ℝ) (hc : Layer.EnvSmooth (Icc tIn τ) c) (KT : ℕ → ℝ) (hKT0 : ∀ i, 0 ≤ KT i)
    (Fr : ℝ → R2 → ℝ) (hFrs : Layer.EnvSmooth (Icc tIn τ) Fr) (ℓ₀ : ℝ) (hℓ₀ : 0 < ℓ₀)
    (hℓ : 4 * ℓ₀ ≤ 1)
    (hFrsupp : ∀ s ∈ Icc tIn τ, Function.support (Fr s) ⊆ Metric.ball (0 : R2) ℓ₀)
    (Gz : ℕ → ℝ) (Λ : ℝ) (hGz0 : ∀ i, 0 ≤ Gz i) (hΛ : (2 * (2 * ℓ₀))⁻¹ ≤ Λ) {t : ℝ}
    (ht : t ∈ Icc tIn τ)
    (hcb : ∀ i1 ≤ j', ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * (2 * ℓ₀)),
      |iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin i1 (fun s ↦ c s y) (Icc tIn τ) t) y| ≤
        KT i1 * ((2 * (2 * ℓ₀))⁻¹) ^ v.length)
    (hcn : ∀ i2 ≤ j', ∀ n ≤ m + 1,
      Analysis.cn n (fun y ↦ iteratedDerivWithin i2 (fun s ↦ Fr s y) (Icc tIn τ) t) ≤
          Gz i2 * Λ ^ n) :
    (∀ i1 ≤ j', Analysis.cnorm m (fun x ↦
      iteratedDerivWithin i1 (fun s ↦ c s x) (Icc tIn τ) t *
        iteratedDerivWithin (j' - i1) (fun s ↦ Fr s x) (Icc tIn τ) t) ≤
      ENNReal.ofReal (2 ^ m * KT i1 * (((m : ℝ) + 1) * (Gz (j' - i1) * Λ ^ (m + 1))))) ∧
    Analysis.cnorm m (fun x ↦ iteratedDerivWithin j' (fun s ↦ c s x * Fr s x) (Icc tIn τ) t) ≤
      ENNReal.ofReal (∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) *
        (2 * (2 ^ m * KT n1 * (((m : ℝ) + 1) * (Gz (j' - n1) * Λ ^ (m + 1)))))) := by
  have h2ℓ : 2 * (2 * ℓ₀) ≤ 1 := by linarith
  have hLsc1 : 1 ≤ (2 * (2 * ℓ₀))⁻¹ := (one_le_inv₀ (by positivity)).mpr h2ℓ
  have hΛ1 : 1 ≤ Λ := hLsc1.trans hΛ
  have hterm : ∀ i1 ≤ j', Analysis.cnorm m (fun x ↦
      iteratedDerivWithin i1 (fun s ↦ c s x) (Icc tIn τ) t *
        iteratedDerivWithin (j' - i1) (fun s ↦ Fr s x) (Icc tIn τ) t) ≤
      ENNReal.ofReal (2 ^ m * KT i1 * (((m : ℝ) + 1) * (Gz (j' - i1) * Λ ^ (m + 1)))) := by
    intro i1 hi1
    set Tn : R2 → ℝ := fun y ↦ iteratedDerivWithin i1 (fun s ↦ c s y) (Icc tIn τ) t
    set Fn : R2 → ℝ := fun y ↦ iteratedDerivWithin (j' - i1) (fun s ↦ Fr s y) (Icc tIn τ) t
    have hTns : ContDiff ℝ ∞ Tn := Layer.timeRows_mul_fun_aux_xsmooth hab _ hc i1 t ht
    have hFns : ContDiff ℝ ∞ Fn := Layer.timeRows_mul_fun_aux_xsmooth hab _ hFrs (j' - i1) t ht
    have hFnsupp : tsupport Fn ⊆ Metric.ball (0 : R2) (2 * ℓ₀) :=
      (Layer.time_rates_force_good_transport_aux_suppT Fr ℓ₀ hFrsupp (j' - i1) ht).trans
        (Metric.closedBall_subset_ball (by linarith))
    have hfun : (fun x ↦ Tn x * Fn x) = fun x ↦ Fn x * Tn x := by funext x; ring
    change Analysis.cnorm m (fun x ↦ Tn x * Fn x) ≤ _
    rw [hfun]
    have h1 := Layer.cnorm_mul_le_of_deriv_bound m Fn Tn (2 * ℓ₀) (KT i1)
        ((2 * (2 * ℓ₀))⁻¹) hFns hFnsupp
      (hTns.of_le (by exact_mod_cast le_top)) (hKT0 i1) hLsc1 (fun v hv y hy ↦ hcb i1 hi1 v hv y hy)
    refine h1.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left ?_ (by have := hKT0 i1; positivity)))
    have heach : ∀ n ∈ Finset.range (m + 1), Analysis.cn n Fn * ((2 * (2 * ℓ₀))⁻¹) ^ (m - n) ≤
        Gz (j' - i1) * Λ ^ (m + 1) := by
      intro n hn
      have hn' : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hc1 : Analysis.cn n Fn ≤ Gz (j' - i1) * Λ ^ n := hcn (j' - i1) (by omega) n (by omega)
      have hc2 : ((2 * (2 * ℓ₀))⁻¹) ^ (m - n) ≤ Λ ^ (m - n) := pow_le_pow_left₀ (by positivity) hΛ _
      calc Analysis.cn n Fn * ((2 * (2 * ℓ₀))⁻¹) ^ (m - n) ≤ (Gz (j' - i1) * Λ ^ n) * Λ ^ (m - n) :=
            mul_le_mul hc1 hc2 (by positivity) (by have := hGz0 (j' - i1); positivity)
        _ = Gz (j' - i1) * Λ ^ m := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hn']
        _ ≤ Gz (j' - i1) * Λ ^ (m + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ1 (Nat.le_succ m)) (hGz0 _)
    calc ∑ n ∈ Finset.range (m + 1), Analysis.cn n Fn * ((2 * (2 * ℓ₀))⁻¹) ^ (m - n)
        ≤ ∑ _ ∈ Finset.range (m + 1), Gz (j' - i1) * Λ ^ (m + 1) := Finset.sum_le_sum heach
      _ = ((m : ℝ) + 1) * (Gz (j' - i1) * Λ ^ (m + 1)) := by norm_num
  refine ⟨hterm, ?_⟩
  have hz : Layer.EnvSmooth (Icc tIn τ) (fun _ _ ↦ (0 : ℝ)) := contDiffOn_const
  have hleib := Layer.timeRows_rowOm_transport_aux_leib hab
    (fun d ↦ if d = 0 then c else fun _ _ ↦ 0) (fun _ ↦ Fr)
    (fun d ↦ by fin_cases d <;> simp [hc, hz]) (fun _ ↦ hFrs) j' m ht
    (fun n1 ↦ 2 ^ m * KT n1 * (((m : ℝ) + 1) * (Gz (j' - n1) * Λ ^ (m + 1))))
    (fun n1 ↦ by have := hKT0 n1; have := hGz0 (j' - n1); positivity)
    (fun d n1 hn1 ↦ by
      fin_cases d
      · simpa using hterm n1 hn1
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
        have e : (fun x : R2 ↦ iteratedDerivWithin n1 (fun _ : ℝ ↦ (0 : ℝ)) (Icc tIn τ) t *
            iteratedDerivWithin (j' - n1) (fun s ↦ Fr s x) (Icc tIn τ) t) = fun _ ↦ 0 := by
          norm_num
        rw [e]
        exact Layer.cnorm_zero_fun_le m _)
  have e : (fun x ↦ iteratedDerivWithin j' (fun s ↦ c s x * Fr s x) (Icc tIn τ) t) =
      fun x ↦ iteratedDerivWithin j' (fun s ↦
        (if (0 : Fin 2) = 0 then c else fun _ _ ↦ 0) s x * Fr s x +
        (if (1 : Fin 2) = 0 then c else fun _ _ ↦ (0 : ℝ)) s x * Fr s x) (Icc tIn τ) t := by
    norm_num
  rw [e]
  exact hleib

/-- Partial derivatives of `y ↦ U (λ y)`: `∂^w (U ∘ λ) = λ ^ |w| (∂^w U) ∘ λ`. -/
private theorem time_rates_force_good_transport_ring_s_asm_1_aux_iterScale {U : R2 → ℝ}
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (lam : ℝ) :
    ∀ w : List (Fin 2), iteratedPartialDeriv w (fun y : R2 ↦ U (lam • y)) =
      fun h : R2 ↦ lam ^ w.length * iteratedPartialDeriv w U (lam • h)
  | [] => by funext h; simp [iteratedPartialDeriv_word]
  | d :: w => by
      have ih := time_rates_force_good_transport_ring_s_asm_1_aux_iterScale hU lam w
      have hd : Differentiable ℝ (iteratedPartialDeriv w U) :=
        (contDiff_top_iteratedPartialDeriv hU _).differentiable (by simp)
      change ∂[d] (iteratedPartialDeriv w (fun y : R2 ↦ U (lam • y))) = _
      rw [ih, Analysis.partialDeriv_const_mul]
      funext h
      rw [SobolevSpace.partialDeriv_comp_const_smul _ (hd _)]
      simp only [List.length_cons, pow_succ]
      change lam ^ w.length * (lam * ∂[d] (iteratedPartialDeriv w U) (lam • h)) =
        lam ^ w.length * lam * iteratedPartialDeriv (d :: w) U (lam • h)
      rw [show iteratedPartialDeriv (d :: w) U = ∂[d] (iteratedPartialDeriv w U) from rfl]
      ring

/-- The Taylor polynomial of `y ↦ f (ρ y)` at `x` is the Taylor polynomial of `f` at `ρ x`. -/
private theorem time_rates_force_good_transport_ring_s_asm_1_aux_taylorScale {f : R2 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (ρ : ℝ) (M : ℕ) (x : R2) :
    Analysis.taylorTrunc M (fun y : R2 ↦ f (ρ • y)) x = Analysis.taylorTrunc M f (ρ • x) := by
  unfold Analysis.taylorTrunc
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hm : Analysis.mixedPartial j (i - j) (fun y : R2 ↦ f (ρ • y)) 0 =
      ρ ^ i * Analysis.mixedPartial j (i - j) f 0 := by
    unfold Analysis.mixedPartial
    rw [time_rates_force_good_transport_ring_s_asm_1_aux_iterScale hf ρ]
    simp only [smul_zero, List.length_append, List.length_replicate]
    rw [show j + (i - j) = i by omega]
  rw [hm]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]
  have : ρ ^ j * ρ ^ (i - j) = ρ ^ i := by rw [← pow_add]; congr 1; omega
  calc x 0 ^ j * x 1 ^ (i - j) / ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) * (ρ ^ i *
      Analysis.mixedPartial j (i - j) f 0)
      = (ρ ^ j * ρ ^ (i - j)) * (x 0 ^ j * x 1 ^ (i - j)) /
        ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) *
          Analysis.mixedPartial j (i - j) f 0 := by rw [this]; ring
    _ = ρ ^ j * x 0 ^ j * (ρ ^ (i - j) * x 1 ^ (i - j)) /
        ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) *
          Analysis.mixedPartial j (i - j) f 0 := by ring

/-- Taylor remainder on a ball. For each `M` there is `C` such that, if `f` has `C^k` norms at most
`A` on the ball of radius `2 ρ` for `k ≤ M + 1`, then on the ball of radius `ρ` the derivatives of
order at most `M + 1` of `f` minus its Taylor polynomial of degree `M` are at most
`C A ρ ^ (-(M + 1)) ‖y‖ ^ (M + 1 - |w|)`. -/
theorem time_rates_force_good_transport_ring_s_asm_1_aux_taylorBall (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ρ : ℝ), 0 < ρ → ρ ≤ 1 → ∀ (f : R2 → ℝ) (A : ℝ), 0 ≤ A → ContDiff ℝ ∞ f →
    (∀ k ≤ M + 1, Analysis.cnormOn (Metric.ball (0 : R2) (2 * ρ)) k f ≤ ENNReal.ofReal A) →
    ∀ w : List (Fin 2), w.length ≤ M + 1 → ∀ y : R2, ‖y‖ ≤ ρ →
      |iteratedPartialDeriv w (fun x ↦ f x - Analysis.taylorTrunc M f x) y| ≤
        C * A * (ρ⁻¹) ^ (M + 1) * ‖y‖ ^ (M + 1 - w.length) := by
  obtain ⟨C, hC0, hC⟩ := Layer.taylor_rem_ball M
  refine ⟨C, hC0, ?_⟩
  intro ρ hρ hρ1 f A hA hf hcn w hw y hy
  have hf' : ContDiff ℝ (⊤ : ℕ∞) f := hf.of_le (by exact_mod_cast le_top)
  set g : R2 → ℝ := fun x ↦ f (ρ • x) with hg
  have hgs : ContDiff ℝ ∞ g := hf.comp (contDiff_const_smul ρ)
  have hgcn : ∀ k ≤ M + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k g ≤ ENNReal.ofReal A := by
    intro k hk
    refine Analysis.cnormOn_le_of_forall fun v hv x hx ↦ ?_
    rw [hg, time_rates_force_good_transport_ring_s_asm_1_aux_iterScale hf' ρ v]
    change |ρ ^ v.length * iteratedPartialDeriv v f (ρ • x)| ≤ A
    have hx' : ρ • x ∈ Metric.ball (0 : R2) (2 * ρ) := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      rw [Metric.mem_ball, dist_zero_right] at hx
      nlinarith
    have h1 : |iteratedPartialDeriv v f (ρ • x)| ≤ A :=
      Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hA (hcn k hk) v hv (ρ • x) hx'
    have h2 : |ρ ^ v.length| ≤ 1 := by rw [abs_pow, abs_of_pos hρ]; exact pow_le_one₀ hρ.le hρ1
    rw [abs_mul]
    calc |ρ ^ v.length| * |iteratedPartialDeriv v f (ρ • x)| ≤ 1 * A :=
          mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
      _ = A := one_mul A
  have hrem : (fun x ↦ g x - Analysis.taylorTrunc M g x) = fun x ↦
      (fun z ↦ f z - Analysis.taylorTrunc M f z) (ρ • x) := by
    funext x; rw [hg, time_rates_force_good_transport_ring_s_asm_1_aux_taylorScale hf' ρ M x]
  have hRs : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ f z - Analysis.taylorTrunc M f z) :=
    hf'.sub ((Layer.brace_split_aux_taylor M f).of_le (by exact_mod_cast le_top))
  set z : R2 := ρ⁻¹ • y with hz
  have hzn : ‖z‖ ≤ 1 := by
    rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ),
        inv_mul_le_iff₀ hρ, mul_one]; exact hy
  have hyz : ρ • z = y := by rw [hz, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  have key := hC g A hA hgs hgcn w hw z hzn
  rw [hrem, time_rates_force_good_transport_ring_s_asm_1_aux_iterScale hRs ρ w] at key
  change |ρ ^ w.length * iteratedPartialDeriv w (fun z ↦
      f z - Analysis.taylorTrunc M f z) (ρ • z)| ≤
      _ at key
  rw [hyz, abs_mul, abs_pow, abs_of_pos hρ] at key
  have hρw : 0 < ρ ^ w.length := pow_pos hρ _
  have hzy : ‖z‖ = ρ⁻¹ * ‖y‖ := by rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ)]
  rw [hzy, mul_pow] at key
  have key' := (le_div_iff₀' hρw).mpr key
  refine key'.trans (le_of_eq ?_)
  have hsplit : (ρ⁻¹) ^ (M + 1) = (ρ⁻¹) ^ (M + 1 - w.length) * (ρ ^ w.length)⁻¹ := by
    rw [← inv_pow, ← pow_add, Nat.sub_add_cancel hw]
  rw [hsplit]
  field_simp

/-- Time rows of the axial weights and their Taylor remainders. For each `jm` and `M` one constant
`Cr` works for every well-formed node background with `1 ≤ L` and `P ≤ L`: smooth extensions of
`1 / r` and of the remainders `1 / r - P_M(1 / r)`, `1 / r ^ 3 - P_M(1 / r ^ 3)` and
`r_c / r - P_M(r_c / r)` from the ball of radius `R₀ / 2`, with `1 / r` bounded by `Cr L ^ i` and
the remainders by `Cr L ^ i T ^ (M + 1) T ^ (-|v|)` on the ball of radius `T`. -/
theorem time_rates_force_good_transport_ring_s_asm_1_aux_weightRem (g : RingGeom) (jm M : ℕ) :
    ∃ Cr : ℝ, 0 ≤ Cr ∧
    ∀ {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g} (K : Layer.S4Const) (L : ℝ),
      B.WellFormed → BgTimeDataRing κ p B K jm L → 1 ≤ L → K.P ≤ L →
      ∃ h1 c1 c3 cr : ℝ → R2 → ℝ, Layer.EnvSmooth (Icc B.tIn B.τ) h1 ∧
      Layer.EnvSmooth (Icc B.tIn B.τ) c1 ∧ Layer.EnvSmooth (Icc B.tIn B.τ) c3 ∧
      Layer.EnvSmooth (Icc B.tIn B.τ) cr ∧
      (∀ s ∈ Icc B.tIn B.τ, ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2), h1 s y = (B.rad s y)⁻¹ ∧
        c1 s y = (B.rad s y)⁻¹ - B.PMinvR M s y ∧ c3 s y = (B.rad s y ^ 3)⁻¹ - B.PMinvR3 M s y ∧
        cr s y = B.rc s / B.rad s y - B.PMrcOverR M s y) ∧
      (∀ i ≤ jm, ∀ t ∈ Icc B.tIn B.τ, ∀ (v : List (Fin 2)), v.length ≤ M + 1 →
        ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2),
        |iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin i (fun s ↦ h1 s y) (Icc B.tIn B.τ) t)
            y| ≤ Cr * L ^ i) ∧
      ∀ (T : ℝ), 0 < T → T ≤ min (g.R₀ / 4) 1 →
      ∀ i ≤ jm, ∀ t ∈ Icc B.tIn B.τ, ∀ (v : List (Fin 2)), v.length ≤ M + 1 →
            ∀ y ∈ Metric.ball (0 : R2) T,
        |iteratedPartialDeriv v (fun y ↦
            iteratedDerivWithin i (fun s ↦ c1 s y) (Icc B.tIn B.τ) t) y| ≤
            Cr * L ^ i * T ^ (M + 1) * (T⁻¹) ^ v.length ∧
        |iteratedPartialDeriv v (fun y ↦
            iteratedDerivWithin i (fun s ↦ c3 s y) (Icc B.tIn B.τ) t) y| ≤
            Cr * L ^ i * T ^ (M + 1) * (T⁻¹) ^ v.length ∧
        |iteratedPartialDeriv v (fun y ↦
            iteratedDerivWithin i (fun s ↦ cr s y) (Icc B.tIn B.τ) t) y| ≤
            Cr * L ^ i * T ^ (M + 1) * (T⁻¹) ^ v.length := by
  have hR₀ := g.R₀_pos
  obtain ⟨Cw, hCw0, hW⟩ := timeRows_weights_ring g jm (M + 1)
  obtain ⟨Ct, hCt0, hTay⟩ := time_rates_force_good_transport_ring_s_asm_1_aux_taylorBall M
  set ρ : ℝ := min (g.R₀ / 4) 1 with hρ
  have hρpos : 0 < ρ := lt_min (by positivity) one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρR : 2 * ρ ≤ g.R₀ / 2 := by have := min_le_left (g.R₀ / 4) 1; rw [← hρ] at this; linarith
  refine ⟨Ct * Cw * (ρ⁻¹) ^ (M + 1) + Cw, by positivity, ?_⟩
  intro κ p B K L hwf hBT hL hPL
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hxc := hBT.smoothXc
  obtain ⟨_, _, hrows⟩ := hW p K L hwf hBT hL hPL
  obtain ⟨ψ, hψs, hψeq, hψb, _⟩ :=
    timeRows_weights_ring_s_asm_1_aux_clamp (g.R₀ / 2) (by positivity)
  have hden' : ∀ s ∈ Icc B.tIn B.τ, ∀ y : ℝ, 0 < B.rc s + ψ y := by
    intro s hs y
    have h1 := timeRows_weights_ring_s_asm_1_aux_rc_lb B hwf s hs
    have h2 : |ψ y| ≤ 2 * (g.R₀ / 2) := hψb y
    have h3 := neg_abs_le (ψ y)
    have h4 := g.R₀_le
    linarith
  have hagree : ∀ (s : ℝ), ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2), B.rad s y = B.rc s + ψ (y 1) := by
    intro s y hy
    have h1 : |y 1| ≤ ‖y‖ := by have := PiLp.norm_apply_le y 1; rwa [Real.norm_eq_abs] at this
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [row_O4_s_asm_4_aux_p6Rad, hψeq (y 1) (by linarith)]
  set H1 : ℝ → R2 → ℝ := fun s y ↦ ((B.rc s + ψ (y 1)) ^ 1)⁻¹
  set H3 : ℝ → R2 → ℝ := fun s y ↦ ((B.rc s + ψ (y 1)) ^ 3)⁻¹
  set Hr : ℝ → R2 → ℝ := fun s y ↦ B.rc s * ((B.rc s + ψ (y 1)) ^ 1)⁻¹
  have hH1s : Layer.EnvSmooth (Icc B.tIn B.τ) H1 :=
    (timeRows_weights_ring_s_asm_1_aux_H_smooth B hxc hψs hden' 1).1
  have hH3s : Layer.EnvSmooth (Icc B.tIn B.τ) H3 :=
    (timeRows_weights_ring_s_asm_1_aux_H_smooth B hxc hψs hden' 3).1
  have hHrs : Layer.EnvSmooth (Icc B.tIn B.τ) Hr :=
    (timeRows_weights_ring_s_asm_1_aux_H_smooth B hxc hψs hden' 1).2
  have hV : IsOpen (Metric.ball (0 : R2) (g.R₀ / 2)) := Metric.isOpen_ball
  have h0V : (0 : R2) ∈ Metric.ball (0 : R2) (g.R₀ / 2) := Metric.mem_ball_self (by positivity)
  have hEq1 : ∀ s, ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2), H1 s y = (B.rad s y)⁻¹ := fun s y hy ↦ by
    change ((B.rc s + ψ (y 1)) ^ 1)⁻¹ = _; rw [pow_one, hagree s y hy]
  have hEq3 : ∀ s, ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2), H3 s y = (B.rad s y ^ 3)⁻¹ :=
    fun s y hy ↦ by
    change ((B.rc s + ψ (y 1)) ^ 3)⁻¹ = _; rw [hagree s y hy]
  have hEqr : ∀ s, ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2), Hr s y = B.rc s / B.rad s y :=
    fun s y hy ↦ by
    change B.rc s * ((B.rc s + ψ (y 1)) ^ 1)⁻¹ = _; rw [pow_one, hagree s y hy, div_eq_mul_inv]
  have key : ∀ (H : ℝ → R2 → ℝ) (w : ℝ → R2 → ℝ), Layer.EnvSmooth (Icc B.tIn B.τ) H →
      (∀ s, ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2), H s y = w s y) →
      (∀ i ≤ jm, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ M + 1,
        Analysis.cnormOn (Metric.ball (0 : R2) (g.R₀ / 2)) k
          (fun x ↦ iteratedDerivWithin i (fun s ↦ w s x) (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (Cw * L ^ i)) →
      Layer.EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ H s y - Analysis.taylorTrunc M (H s) y) ∧
      (∀ s y, Analysis.taylorTrunc M (H s) y = Analysis.taylorTrunc M (w s) y) ∧
      ∀ (T : ℝ), 0 < T → T ≤ ρ → ∀ i ≤ jm, ∀ t ∈ Icc B.tIn B.τ, ∀ (v : List (Fin 2)),
        v.length ≤ M + 1 →
        ∀ y ∈ Metric.ball (0 : R2) T,
        |iteratedPartialDeriv v (fun y ↦
            iteratedDerivWithin i (fun s ↦ H s y - Analysis.taylorTrunc M (H s) y)
            (Icc B.tIn B.τ) t) y| ≤ (Ct * Cw * (ρ⁻¹) ^ (M + 1) + Cw) * L ^ i * T ^ (M +
              1) * (T⁻¹) ^ v.length := by
    intro H w hHs hHw hwrows
    obtain ⟨hTs, hTd⟩ := Layer.timeRows_rowTh_taylor_aux_tayComm hab H hHs M
    refine ⟨hHs.sub hTs, fun s y ↦ ?_, ?_⟩
    · exact congrFun (Layer.taylor_rem_ball_aux_trunc_congr M hV h0V (fun z hz ↦ hHw s z hz)) y
    intro T hT0 hTρ i hi t ht v hv y hy
    have hU := uniqueDiffOn_Icc hab
    set F : R2 → ℝ := fun y ↦ iteratedDerivWithin i (fun s ↦ H s y) (Icc B.tIn B.τ) t with hF
    have hFs : ContDiff ℝ ∞ F := Layer.timeRows_mul_fun_aux_xsmooth hab H hHs i t ht
    have hfun :
        (fun y ↦ iteratedDerivWithin i (fun s ↦
          H s y - Analysis.taylorTrunc M (H s) y) (Icc B.tIn B.τ) t) =
        fun y ↦ F y - Analysis.taylorTrunc M F y := by
      funext y
      have h1 : ContDiffWithinAt ℝ i (fun s ↦ H s y) (Icc B.tIn B.τ) t :=
        ((Layer.timeRows_mul_fun_aux_tslice hab H hHs y) t ht).of_le (by exact_mod_cast le_top)
      have h2 : ContDiffWithinAt ℝ i (fun s ↦ Analysis.taylorTrunc M (H s) y) (Icc B.tIn B.τ) t :=
        ((Layer.timeRows_mul_fun_aux_tslice hab _ hTs y) t ht).of_le (by exact_mod_cast le_top)
      change iteratedDerivWithin i ((fun s ↦ H s y) - fun s ↦ Analysis.taylorTrunc M (H s) y)
          (Icc B.tIn B.τ) t = _
      rw [iteratedDerivWithin_sub ht hU h1 h2, hTd i t ht y]
    rw [hfun]
    have hFA : ∀ k ≤ M + 1, Analysis.cnormOn (Metric.ball (0 : R2) (2 * ρ)) k F ≤
        ENNReal.ofReal (Cw * L ^ i) := by
      intro k hk
      refine Analysis.cnormOn_le_of_forall fun w' hw' z hz ↦ ?_
      have hz' : z ∈ Metric.ball (0 : R2) (g.R₀ / 2) := Metric.ball_subset_ball hρR hz
      have heqF : ∀ z ∈ Metric.ball (0 : R2) (g.R₀ / 2),
          F z = (fun x ↦ iteratedDerivWithin i (fun s ↦ w s x) (Icc B.tIn B.τ) t) z := by
        intro z hz
        change iteratedDerivWithin i (fun s ↦ H s z) (Icc B.tIn B.τ) t =
            iteratedDerivWithin i (fun s ↦ w s z) (Icc B.tIn B.τ) t
        have : (fun s ↦ H s z) = fun s ↦ w s z := funext fun s ↦ hHw s z hz
        rw [this]
      rw [Layer.iteratedPartialDeriv_congr_of_eqOn hV heqF w' z hz']
      exact Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity)
          (hwrows i hi t ht k hk) w' hw' z hz'
    have hyρ : ‖y‖ ≤ ρ := by rw [Metric.mem_ball, dist_zero_right] at hy; linarith
    have hb := hTay ρ hρpos hρ1 F (Cw * L ^ i) (by positivity) hFs hFA v hv y hyρ
    refine hb.trans ?_
    have hyT : ‖y‖ ≤ T := by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le
    have hpow : ‖y‖ ^ (M + 1 - v.length) ≤ T ^ (M + 1) * (T⁻¹) ^ v.length := by
      calc ‖y‖ ^ (M + 1 - v.length) ≤
            T ^ (M + 1 - v.length) := pow_le_pow_left₀ (norm_nonneg _) hyT _
        _ = T ^ (M + 1) * (T⁻¹) ^ v.length := by
            rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hT0.ne'), ← pow_add,
                Nat.sub_add_cancel hv]
    calc Ct * (Cw * L ^ i) * (ρ⁻¹) ^ (M + 1) * ‖y‖ ^ (M + 1 - v.length)
        ≤ Ct * (Cw * L ^ i) * (ρ⁻¹) ^ (M + 1) * (T ^ (M + 1) * (T⁻¹) ^ v.length) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (Ct * Cw * (ρ⁻¹) ^ (M + 1)) * L ^ i * T ^ (M + 1) * (T⁻¹) ^ v.length := by ring
      _ ≤ _ := by
          have : 0 ≤ L ^ i * T ^ (M + 1) * (T⁻¹) ^ v.length := by positivity
          nlinarith
  obtain ⟨hc1s, hP1, hc1b⟩ :=
    key H1 (fun s y ↦ (B.rad s y)⁻¹) hH1s hEq1 (fun i hi t ht k hk ↦ (hrows i hi t ht k hk).1)
  obtain ⟨hc3s, hP3, hc3b⟩ :=
    key H3 (fun s y ↦ (B.rad s y ^ 3)⁻¹) hH3s hEq3 (fun i hi t ht k hk ↦ (hrows i hi t ht k hk).2.1)
  obtain ⟨hcrs, hPr, hcrb⟩ :=
    key Hr (fun s y ↦ B.rc s / B.rad s y) hHrs hEqr (fun i hi t ht k hk ↦
        (hrows i hi t ht k hk).2.2)
  have hH1rows : ∀ i ≤ jm, ∀ t ∈ Icc B.tIn B.τ, ∀ (v : List (Fin 2)), v.length ≤ M + 1 →
      ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2),
      |iteratedPartialDeriv v (fun y ↦
          iteratedDerivWithin i (fun s ↦ H1 s y) (Icc B.tIn B.τ) t) y| ≤
        (Ct * Cw * (ρ⁻¹) ^ (M + 1) + Cw) * L ^ i := by
    intro i hi t ht v hv y hy
    have heqF : ∀ z ∈ Metric.ball (0 : R2) (g.R₀ / 2),
        (fun y ↦ iteratedDerivWithin i (fun s ↦ H1 s y) (Icc B.tIn B.τ) t) z =
        (fun x ↦ iteratedDerivWithin i (fun s ↦ (B.rad s x)⁻¹) (Icc B.tIn B.τ) t) z := by
      intro z hz
      change iteratedDerivWithin i (fun s ↦ H1 s z) (Icc B.tIn B.τ) t = _
      have : (fun s ↦ H1 s z) = fun s ↦ (B.rad s z)⁻¹ := funext fun s ↦ hEq1 s z hz
      rw [this]
    rw [Layer.iteratedPartialDeriv_congr_of_eqOn hV heqF v y hy]
    refine (Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity)
        ((hrows i hi t ht (v.length) hv).1) v le_rfl y hy).trans ?_
    have : 0 ≤ Ct * Cw * (ρ⁻¹) ^ (M + 1) * L ^ i := by positivity
    nlinarith
  refine ⟨H1, fun s y ↦ H1 s y - Analysis.taylorTrunc M (H1 s) y, fun s y ↦
      H3 s y - Analysis.taylorTrunc M (H3 s) y,
    fun s y ↦ Hr s y - Analysis.taylorTrunc M (Hr s) y, hH1s, hc1s, hc3s, hcrs, fun s _ y hy ↦
      ⟨hEq1 s y hy, ?_, ?_, ?_⟩,
    hH1rows, ?_⟩
  · change H1 s y - Analysis.taylorTrunc M (H1 s) y = _
    rw [hEq1 s y hy, hP1 s y]; rfl
  · change H3 s y - Analysis.taylorTrunc M (H3 s) y = _
    rw [hEq3 s y hy, hP3 s y]; rfl
  · change Hr s y - Analysis.taylorTrunc M (Hr s) y = _
    rw [hEqr s y hy, hPr s y]; rfl
  · intro T hT0 hTρ i hi t ht v hv y hy
    exact ⟨hc1b T hT0 hTρ i hi t ht v hv y hy, hc3b T hT0 hTρ i hi t ht v hv y hy,
        hcrb T hT0 hTρ i hi t ht v hv y hy⟩

/-- Leibniz bound for a product `A B` on a set `S`, when both factors have rows `K i μ ^ |v|`: the
product has rows `2 ^ m ∑ binom(i, i2) KA i2 KB (i - i2) μ ^ |v|`. -/
theorem time_rates_force_good_transport_ring_s_asm_1_aux_prodRows {tIn τ : ℝ} (hab : tIn < τ)
    (A Bf : ℝ → R2 → ℝ) (hA : Layer.EnvSmooth (Icc tIn τ) A)
    (hB : Layer.EnvSmooth (Icc tIn τ) Bf) (jm m : ℕ) (S : Set R2) (KA KB : ℕ → ℝ)
    (μ : ℝ) (hμ : 1 ≤ μ)
    (hKA : ∀ i, 0 ≤ KA i) (hKB : ∀ i, 0 ≤ KB i) {t : ℝ} (ht : t ∈ Icc tIn τ)
    (hAr : ∀ i ≤ jm, ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ S,
      |iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin i (fun s ↦ A s y) (Icc tIn τ) t) y| ≤
          KA i * μ ^ v.length)
    (hBr : ∀ i ≤ jm, ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ S,
      |iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin i (fun s ↦ Bf s y) (Icc tIn τ) t) y| ≤
          KB i * μ ^ v.length) :
    ∀ i ≤ jm, ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ S,
      |iteratedPartialDeriv v (fun y ↦
          iteratedDerivWithin i (fun s ↦ A s y * Bf s y) (Icc tIn τ) t) y| ≤
        (2 ^ m * ∑ i2 ∈ Finset.range (i + 1), (i.choose i2 : ℝ) * (KA i2 * KB (i - i2))) *
          μ ^ v.length := by
  intro i hi v hv y hy
  have hU := uniqueDiffOn_Icc hab
  have hLeib : (fun x ↦ iteratedDerivWithin i (fun s ↦ A s x * Bf s x) (Icc tIn τ) t) =
      fun x ↦ ∑ i2 ∈ Finset.range (i + 1), (i.choose i2 : ℝ) *
        (iteratedDerivWithin i2 (fun s ↦ A s x) (Icc tIn τ) t * iteratedDerivWithin (i - i2)
          (fun s ↦ Bf s x) (Icc tIn τ) t) := by
    funext x
    have hAx : ContDiffWithinAt ℝ (i : ℕ) (fun s ↦ A s x) (Icc tIn τ) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab A hA x) t ht).of_le (by exact_mod_cast le_top)
    have hBx : ContDiffWithinAt ℝ (i : ℕ) (fun s ↦ Bf s x) (Icc tIn τ) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab Bf hB x) t ht).of_le (by exact_mod_cast le_top)
    have hfg : (fun s ↦ A s x * Bf s x) = (fun s ↦ A s x) * (fun s ↦ Bf s x) := rfl
    rw [hfg, iteratedDerivWithin_mul ht hU hAx hBx]
    exact Finset.sum_congr rfl fun i2 _ ↦ by ring
  rw [hLeib]
  have hsm : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦
      iteratedDerivWithin n (fun s ↦ A s x) (Icc tIn τ) t) := fun n ↦
    (Layer.timeRows_mul_fun_aux_xsmooth hab A hA n t ht).of_le (by exact_mod_cast le_top)
  have hsm' : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦
      iteratedDerivWithin n (fun s ↦ Bf s x) (Icc tIn τ) t) := fun n ↦
    (Layer.timeRows_mul_fun_aux_xsmooth hab Bf hB n t ht).of_le (by exact_mod_cast le_top)
  have hsum : iteratedPartialDeriv v (fun x ↦ ∑ i2 ∈ Finset.range (i + 1), (i.choose i2 : ℝ) *
        (iteratedDerivWithin i2 (fun s ↦ A s x) (Icc tIn τ) t * iteratedDerivWithin (i - i2)
          (fun s ↦ Bf s x) (Icc tIn τ) t)) =
      fun x ↦ ∑ i2 ∈ Finset.range (i + 1), iteratedPartialDeriv v (fun x ↦ (i.choose i2 : ℝ) *
        (iteratedDerivWithin i2 (fun s ↦ A s x) (Icc tIn τ) t * iteratedDerivWithin (i - i2)
          (fun s ↦ Bf s x) (Icc tIn τ) t)) x :=
    Analysis.iterPartial_finset_sum (Finset.range (i + 1)) (fun i2 x ↦ (i.choose i2 : ℝ) *
        (iteratedDerivWithin i2 (fun s ↦ A s x) (Icc tIn τ) t * iteratedDerivWithin (i - i2)
          (fun s ↦ Bf s x) (Icc tIn τ) t))
      (fun i2 _ ↦ contDiff_const.mul ((hsm i2).mul (hsm' (i - i2)))) v
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i2 ∈ Finset.range (i + 1), |iteratedPartialDeriv v (fun x ↦ (i.choose i2 : ℝ) *
      (iteratedDerivWithin i2 (fun s ↦ A s x) (Icc tIn τ) t * iteratedDerivWithin (i - i2)
        (fun s ↦ Bf s x) (Icc tIn τ) t)) y| ≤
      (i.choose i2 : ℝ) * (2 ^ m * (KA i2 * KB (i - i2)) * μ ^ v.length) := by
    intro i2 hi2
    have hi2' : i2 ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi2)
    have e1 : (fun x ↦ (i.choose i2 : ℝ) * (iteratedDerivWithin i2 (fun s ↦ A s x) (Icc tIn τ) t *
        iteratedDerivWithin (i - i2) (fun s ↦ Bf s x) (Icc tIn τ) t)) = fun x ↦ (i.choose i2 : ℝ) *
        (fun x ↦ iteratedDerivWithin i2 (fun s ↦ A s x) (Icc tIn τ) t * iteratedDerivWithin (i - i2)
          (fun s ↦ Bf s x) (Icc tIn τ) t) x := rfl
    rw [e1, Analysis.iterPartial_const_mul, abs_mul, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hP := Analysis.abs_iteratedPartialDeriv_mul_le_of_prod S v _ _
        (KA i2 * KB (i - i2) * μ ^ v.length)
      ((hsm i2).of_le (by exact_mod_cast le_top)) ((hsm' (i - i2)).of_le (by exact_mod_cast le_top))
      (fun u u' huu z hz ↦ by
        have h1 := hAr i2 (hi2'.trans hi) u (by omega) z hz
        have h2 := hBr (i - i2) (by omega) u' (by omega) z hz
        calc |iteratedPartialDeriv u (fun y ↦
              iteratedDerivWithin i2 (fun s ↦ A s y) (Icc tIn τ) t) z| *
              |iteratedPartialDeriv u' (fun y ↦
                  iteratedDerivWithin (i - i2) (fun s ↦ Bf s y) (Icc tIn τ) t) z|
            ≤ (KA i2 * μ ^ u.length) * (KB (i - i2) * μ ^ u'.length) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by have := hKA i2; positivity)
          _ = KA i2 * KB (i - i2) * μ ^ (u.length + u'.length) := by rw [pow_add]; ring
          _ ≤ KA i2 * KB (i - i2) * μ ^ v.length := by
              apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hμ huu)
                  (by have := hKA i2; have := hKB (i - i2); positivity))
      y hy
    refine hP.trans ?_
    have h2 : (2 : ℝ) ^ v.length ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hv
    have h0 : 0 ≤ KA i2 * KB (i - i2) * μ ^ v.length := by
      have := hKA i2; have := hKB (i - i2); positivity
    calc (2 : ℝ) ^ v.length * (KA i2 * KB (i - i2) * μ ^ v.length) ≤
          2 ^ m * (KA i2 * KB (i - i2) * μ ^ v.length) :=
          mul_le_mul_of_nonneg_right h2 h0
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i2 _ ↦ by ring

end Layer
end Ring
end EulerBlowup
