/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Layer.Stage.LayerForce
import EulerBlowup.Layer.Stage.NodeLip

public import EulerBlowup.Evolution.PDE.Interface.StageFacts

/-!
# The interface of the ring rows

We prove `nbg_regular_along_run`, the regularity of the node background along a partial run, and the
Lipschitz form of the layer velocity near the centre (`stage_nodeVel_lipschitz_ring`). The
predicates of the interface `PDEIface.ofPDE` pass to any tower that agrees through stage `k`
(`PDEIface.ofPDE_stagePDE_transport`, `PDEIface.ofPDE_sizes_transport`,
`PDEIface.ofPDE_realised_transport` and the others), so the interface is local
(`PDEIface.ofPDE_isLocal`). The facts of a stage, the interface itself and the lemmas that restrict
them to earlier times are in `EulerBlowup.Evolution.PDE.Interface.StageFacts`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

/-- Lipschitz form of the layer velocity near the centre: there is a shear amplitude `ω` with
`|ω| ≤ 6 N^(β/2) P · C (log N)^C`, and for `‖δ‖ ≤ N^(-2+9β/4)` the velocity minus its value at 0 and
the shear is at most a gauge times `N^(-3β/2) ‖δ‖ + N^(1+β/2) ‖δ‖²`. -/
theorem stage_nodeVel_lipschitz_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (T : Tower.TowerData g κc Pr) (Cr : ℝ → ℝ)
    (m : ℕ) (s : ℝ)
    (hm : 1 ≤ m) (hCr : 0 ≤ Cr (T.pl.P m).β)
    (hthr' : NvlNthrRingOf g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) χ₀ hχ ≤ (T.pl.P m).N)
    (hpde : T.StagePDEAtRing Cr m s) :
    ∀ R' : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s), T.IsKinOnRing m s R' →
      ∃ ωm : ℝ → ℝ,
        (∀ u ∈ Icc (T.pl.tIn m) s, |ωm u| ≤ 6 * (T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cr m) *
          T.pl.N m ^ ((T.pl.P m).β / 2) *
          (NvlCRingOf g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) χ₀ hχ * Real.log (T.pl.N m) ^
            NvlCRingOf g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) χ₀ hχ)) ∧
        (∀ u ∈ Icc (T.pl.tIn m) s, ∀ δ : R2, ‖δ‖ ≤ T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) →
          ‖Layer.vLayer K Pr (T.pl.P m) R' (T.pl.N (m - 1)) χ₀ u δ -
            Layer.vLayer K Pr (T.pl.P m) R' (T.pl.N (m - 1)) χ₀ u 0 -
              (ωm u) • ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T.pl.xi m u)))
                (Layer.perp (Tower.unitVec (T.pl.xi m u))) δ‖ ≤
            6 * (T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cr m) *
              (NvlCRingOf g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) χ₀ hχ * Real.log (T.pl.N m) ^
                NvlCRingOf g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) χ₀ hχ) *
              (T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)) * ‖δ‖ +
                T.pl.N m ^ (1 + (T.pl.P m).β / 2) * ‖δ‖ ^ 2)) := by
  intro R' hKin'
  classical
  obtain ⟨R, hKin, hAmp, Kc, hRec, -, -⟩ := hpde
  have hm0 : m ≠ 0 := by omega
  have hNm : T.pl.N m = (T.pl.P m).N := by
    change (if m = 0 then T.pl.base.N0 else (T.pl.P m).N) = _; rw [ite_eq_right hm0]
  have hNpos : 0 < (T.pl.P m).N := (T.pl.P m).N_pos
  have hκ : 0 < κc := hRec.gauge.kappa.1
  have hCr0 : max (Cr (T.pl.P m).β) 0 = Cr (T.pl.P m).β := max_eq_left hCr
  have hGL : T.gaugeL Cr m = (T.pl.P m).gauge (max (Cr (T.pl.P m).β) 0) := by rw [hCr0]; rfl
  have hspec := Classical.choose_spec (Classical.choose_spec
    (Layer.vLayer_nodeLip_struct_ring g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
      (le_max_right (Cr (T.pl.P m).β) 0) χ₀ hχ))
  have h := hspec (T.pl.P m) rfl hthr' R Kc (T.pl.N (m - 1))
    (Layer.targets_ring_s_cyl_8_aux_recipeMono _ R Kc _ (le_max_left _ 0) hRec) hAmp
  have hcong := layerR_congr_of_isKinOnRing K T m s (T.pl.N (m - 1)) χ₀ R R' hKin hKin'
  refine ⟨fun u ↦
      -(R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
        (T.pl.P m).thetaSeed u), ?_, ?_⟩
  · intro u hu
    have hu' : u ∈ Icc (T.nbg m s).tIn (T.nbg m s).τ := hu
    obtain ⟨ha, -, -, -⟩ := h u hu'
    rw [abs_neg]
    refine ha.trans ?_
    set NC : ℝ := NvlCRingOf g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) χ₀ hχ
    have hx0 : 0 ≤ NC * Real.log (T.pl.P m).N ^ NC *
        ((T.pl.P m).N ^ (T.pl.P m).β * (T.pl.P m).gauge (max (Cr (T.pl.P m).β) 0)) :=
      (abs_nonneg _).trans ha
    have hsplit : (T.pl.P m).N ^ (T.pl.P m).β = (T.pl.P m).N ^ ((T.pl.P m).β / 2) * (T.pl.P m).N ^
        ((T.pl.P m).β / 2) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    rw [hNm, hGL]
    calc NC * Real.log (T.pl.P m).N ^ NC * ((T.pl.P m).N ^ (T.pl.P m).β *
        (T.pl.P m).gauge (max (Cr (T.pl.P m).β) 0))
        ≤ 6 * (NC * Real.log (T.pl.P m).N ^ NC *
          ((T.pl.P m).N ^ (T.pl.P m).β * (T.pl.P m).gauge (max (Cr (T.pl.P m).β) 0))) := by
          linarith
      _ = 6 * ((T.pl.P m).N ^ ((T.pl.P m).β / 2) * (T.pl.P m).gauge (max (Cr (T.pl.P m).β) 0)) *
          (T.pl.P m).N ^ ((T.pl.P m).β / 2) *
            (NC * Real.log (T.pl.P m).N ^ NC) := by rw [hsplit]; ring
  · intro u hu δ hδ
    have hu' : u ∈ Icc (T.nbg m s).tIn (T.nbg m s).τ := hu
    obtain ⟨-, -, -, hb⟩ := h u hu'
    rw [hNm] at hδ
    have hb' := hb δ hδ
    have hxiN : T.pl.xiN m u = R.xiN u := hKin.xiN_eq u hu
    have hxi : T.pl.xi m u = R.xi (T.pl.P m).N u := by
      change T.pl.N m • T.pl.xiN m u = (T.pl.P m).N • R.xiN u
      rw [hNm, hxiN]
    have hT : ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T.pl.xi m u)))
        (Layer.perp (Tower.unitVec (T.pl.xi m u))) =
        Layer.shearCLM (R.xi (T.pl.P m).N u) := by
      rw [← hxi]; unfold Tower.unitVec; exact (Layer.shearCLM_eq_smulRight_ring _).symm
    have hv : ∀ x, Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ u x =
        Layer.vLayer K Pr (T.pl.P m) R' (T.pl.N (m - 1)) χ₀ u x :=
      fun x ↦ (hcong u hu x).2.2.1
    rw [← hv δ, ← hv 0, hT, neg_smul, sub_neg_eq_add]
    refine hb'.trans ?_
    set NC : ℝ := NvlCRingOf g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) χ₀ hχ
    have hy0 : 0 ≤ NC * Real.log (T.pl.P m).N ^ NC *
        ((T.pl.P m).N ^ (T.pl.P m).β * (T.pl.P m).gauge (max (Cr (T.pl.P m).β) 0)) *
        ((T.pl.P m).N ^ (-(2 * (T.pl.P m).β)) * ‖δ‖ + (T.pl.P m).N * ‖δ‖ ^ 2) :=
          (norm_nonneg _).trans hb'
    rw [hNm, hGL]
    have hsplit : (T.pl.P m).N ^ (T.pl.P m).β = (T.pl.P m).N ^ ((T.pl.P m).β / 2) * (T.pl.P m).N ^
        ((T.pl.P m).β / 2) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    have e1 : (T.pl.P m).N ^ ((T.pl.P m).β / 2) * (T.pl.P m).N ^ (-(2 * (T.pl.P m).β)) =
        (T.pl.P m).N ^ (-(3 / 2 * (T.pl.P m).β)) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    have e2 : (T.pl.P m).N ^ ((T.pl.P m).β / 2) * (T.pl.P m).N =
        (T.pl.P m).N ^ (1 + (T.pl.P m).β / 2) := by
      conv_lhs => rw [show (T.pl.P m).N ^ ((T.pl.P m).β / 2) * (T.pl.P m).N =
          (T.pl.P m).N ^ ((T.pl.P m).β / 2) * (T.pl.P m).N ^ (1 : ℝ) by
        rw [Real.rpow_one]]
      rw [← Real.rpow_add hNpos]; ring_nf
    calc NC * Real.log (T.pl.P m).N ^ NC *
          ((T.pl.P m).N ^ (T.pl.P m).β * (T.pl.P m).gauge (max (Cr (T.pl.P m).β) 0)) *
          ((T.pl.P m).N ^ (-(2 * (T.pl.P m).β)) * ‖δ‖ + (T.pl.P m).N * ‖δ‖ ^ 2)
        ≤ 6 * (NC * Real.log (T.pl.P m).N ^ NC *
          ((T.pl.P m).N ^ (T.pl.P m).β * (T.pl.P m).gauge (max (Cr (T.pl.P m).β) 0)) *
          ((T.pl.P m).N ^ (-(2 * (T.pl.P m).β)) * ‖δ‖ + (T.pl.P m).N * ‖δ‖ ^ 2)) := by linarith
      _ = 6 * ((T.pl.P m).N ^ ((T.pl.P m).β / 2) * (T.pl.P m).gauge (max (Cr (T.pl.P m).β) 0)) *
          (NC * Real.log (T.pl.P m).N ^ NC) *
          (((T.pl.P m).N ^ ((T.pl.P m).β / 2) * (T.pl.P m).N ^ (-(2 * (T.pl.P m).β))) * ‖δ‖ +
            ((T.pl.P m).N ^ ((T.pl.P m).β / 2) * (T.pl.P m).N) * ‖δ‖ ^ 2) := by rw [hsplit]; ring
      _ = 6 * ((T.pl.P m).N ^ ((T.pl.P m).β / 2) * (T.pl.P m).gauge (max (Cr (T.pl.P m).β) 0)) *
          (NC * Real.log (T.pl.P m).N ^ NC) *
          ((T.pl.P m).N ^ (-(3 / 2 * (T.pl.P m).β)) * ‖δ‖ +
            (T.pl.P m).N ^ (1 + (T.pl.P m).β / 2) * ‖δ‖ ^ 2) := by rw [e1, e2]

/-- The derivative in space of a jointly smooth family of maps is jointly smooth. -/
theorem nbg_regular_along_run_s_cyl_7_aux_fderiv {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (I : Set ℝ) (Ω : Set R2) (hΩ : IsOpen Ω)
    (G : ℝ → R2 → X) (hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (I ×ˢ Ω)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ fderiv ℝ (G z.1) z.2) (I ×ˢ Ω) := by
  intro z hz
  have hf : ContDiffWithinAt ℝ ∞ (Function.uncurry (fun (w : ℝ × R2) (y : R2) ↦ G w.1 y))
      ((I ×ˢ Ω) ×ˢ Ω) (z, z.2) := by
    have hlin : ContDiff ℝ ∞ (fun q : (ℝ × R2) × R2 ↦ ((q.1.1, q.2) : ℝ × R2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
    have hmaps : MapsTo (fun q : (ℝ × R2) × R2 ↦ ((q.1.1, q.2) : ℝ × R2))
        ((I ×ˢ Ω) ×ˢ Ω) (I ×ˢ Ω) := by
      intro q hq; exact ⟨hq.1.1, hq.2⟩
    exact (hG (z.1, z.2) ⟨hz.1, hz.2⟩).comp (z, z.2) hlin.contDiffWithinAt hmaps
  have h := ContDiffWithinAt.fderivWithin (m := ∞) hf contDiffWithinAt_snd
      hΩ.uniqueDiffOn (by simp) hz
    (by intro w hw; exact hw.2)
  exact h.congr (fun w hw ↦ (fderivWithin_of_isOpen hΩ hw.2).symm)
      (fderivWithin_of_isOpen hΩ hz.2).symm

/-- For an admissible source on the half-plane, the velocity law has curl `f` and divergence
`-(K f)_r / r`, and is differentiable. -/
private theorem nbg_regular_along_run_s_cyl_7_aux_curl_div_K (g : RingGeom) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (f : R2 → ℝ) (hf : Ring3D.AdmSrc g.r₀ f)
    (y : R2) (hy : y ∈ Ring3D.halfPlane g.r₀) :
    curl2 (K f) y = f y ∧ div2 (K f) y = -((K f y) 1) / g.rad y ∧ DifferentiableAt ℝ (K f) y := by
  obtain ⟨Ψ, hΨs, hKΨ, hL⟩ := hK.stream f hf
  have hopen : IsOpen (Ring3D.halfPlane g.r₀) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hny : Ring3D.halfPlane g.r₀ ∈ 𝓝 y := hopen.mem_nhds hy
  have hev : K f =ᶠ[𝓝 y] vOfPsi g Ψ :=
    Filter.eventually_of_mem hny (fun x hx ↦ hKΨ x hx)
  have hr : g.rad y ≠ 0 := by
    have : -g.r₀ < y 1 := hy
    change g.r₀ + y 1 ≠ 0
    linarith
  have hΨ2 : ContDiffAt ℝ 2 Ψ y := (contDiffWithinAt_infty.mp (hΨs y hy) 2).contDiffAt hny
  have hpd : ∀ i j : Fin 2, pd i (fun x ↦ K f x j) y = pd i (fun x ↦ vOfPsi g Ψ x j) y := by
    intro i j
    have hev' : (fun x ↦ K f x j) =ᶠ[𝓝 y] (fun x ↦ vOfPsi g Ψ x j) :=
      hev.mono (fun x hx ↦ by change K f x j = vOfPsi g Ψ x j; rw [hx])
    unfold pd
    rw [hev'.fderiv_eq]
  refine ⟨?_, ?_, ?_⟩
  · have e : curl2 (K f) y = curl2 (vOfPsi g Ψ) y := by unfold curl2; rw [hpd 0 1, hpd 1 0]
    rw [e, curl_vOfPsi g Ψ y hΨ2 hr]
    have hLy := hL y hy
    have e2 : opL g Ψ y = -(g.rad y * f y) := by linarith
    rw [e2]; field_simp
  · have e : div2 (K f) y = div2 (vOfPsi g Ψ) y := by unfold div2; rw [hpd 0 0, hpd 1 1]
    rw [e, div_vOfPsi g Ψ y hΨ2 hr, hKΨ y hy]
  · have hd : DifferentiableAt ℝ (vOfPsi g Ψ) y := by
      have hg1 : ∀ i : Fin 2, DifferentiableAt ℝ (fun x ↦ pd i Ψ x) y := fun i ↦ by
        have h := (hΨ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        exact ((ContinuousLinearMap.apply ℝ ℝ (e i)).differentiableAt).comp y h
      have hrinv : DifferentiableAt ℝ (fun x : R2 ↦ (Ring3D.rr g.r₀ x)⁻¹) y := by
        have h1 : DifferentiableAt ℝ (fun x : R2 ↦ Ring3D.rr g.r₀ x) y :=
          (base_node_s_pot_10_aux2 g y).differentiableAt
        exact h1.inv hr
      change DifferentiableAt ℝ (fun x ↦ -((Ring3D.rr g.r₀ x)⁻¹) • perpGrad Ψ x) y
      refine hrinv.neg.smul ?_
      have : perpGrad Ψ = fun x ↦ -(pd 1 Ψ x) • e 0 + (pd 0 Ψ x) • e 1 := rfl
      rw [this]
      exact ((hg1 1).neg.smul_const _).add ((hg1 0).smul_const _)
    exact hd.congr_of_eventuallyEq hev

/-- A point within `R₀/2` of the middle of the core has positive radius and lies in the
half-plane. -/
theorem nbg_regular_along_run_s_cyl_7_aux_rad_pos (g : RingGeom) (x : R2) (hx : ‖x‖ ≤ g.R₀ / 2) :
    0 < g.rad x ∧ x ∈ Ring3D.halfPlane g.r₀ := by
  have h1 : |x 1| ≤ ‖x‖ := by
    have h := PiLp.norm_apply_le x 1
    rwa [Real.norm_eq_abs] at h
  have hR := g.R₀_le
  have hr := g.r₀_pos
  have := (abs_le.mp h1).1
  refine ⟨?_, ?_⟩
  · change 0 < g.r₀ + x 1; linarith
  · change -g.r₀ < x 1; linarith

/-- Partial derivatives commute with finite sums of differentiable maps. -/
private theorem nbg_regular_along_run_s_cyl_7_aux_pd_sum {ι : Type*} (S : Finset ι)
    (F : ι → R2 → R2)
    (y : R2) (hF : ∀ a ∈ S, DifferentiableAt ℝ (F a) y)
    (i j : Fin 2) : pd i (fun x ↦ (∑ a ∈ S, F a x) j) y = ∑ a ∈ S, pd i (fun x ↦ F a x j) y := by
  unfold pd
  have h : ∀ a ∈ S, DifferentiableAt ℝ (fun x ↦ F a x j) y := fun a ha ↦
    (EuclideanSpace.proj j : R2 →L[ℝ] ℝ).differentiableAt.comp y (hF a ha)
  have e1 : (fun x ↦ (∑ a ∈ S, F a x) j) = fun x ↦ ∑ a ∈ S, F a x j := by norm_num
  rw [e1, fderiv_fun_sum h, sum_apply]

/-- Curl and divergence of a finite sum of differentiable fields are the sums of the curls and
divergences. -/
private theorem nbg_regular_along_run_s_cyl_7_aux_curl_div_sum {ι : Type*} (S : Finset ι)
    (F : ι → R2 → R2) (y : R2)
    (hF : ∀ a ∈ S, DifferentiableAt ℝ (F a) y) :
    curl2 (fun x ↦ ∑ a ∈ S, F a x) y = ∑ a ∈ S, curl2 (F a) y ∧
      div2 (fun x ↦ ∑ a ∈ S, F a x) y = ∑ a ∈ S, div2 (F a) y := by
  unfold curl2 div2
  rw [nbg_regular_along_run_s_cyl_7_aux_pd_sum S F y hF 0 1,
      nbg_regular_along_run_s_cyl_7_aux_pd_sum S F y hF 1 0,
      nbg_regular_along_run_s_cyl_7_aux_pd_sum S F y hF 0 0,
      nbg_regular_along_run_s_cyl_7_aux_pd_sum S F y hF 1 1,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact ⟨rfl, rfl⟩

/-- Translating a field and subtracting a constant shifts its curl and divergence. -/
private theorem nbg_regular_along_run_s_cyl_7_aux_curl_div_shift (F : R2 → R2) (a y : R2) (c : R2) :
    curl2 (fun x ↦ F (a + x) - c) y = curl2 F (a + y) ∧ div2 (fun x ↦ F (a + x) - c) y =
      div2 F (a + y) := by
  have h : ∀ i j : Fin 2, pd i (fun x ↦ (F (a + x) - c) j) y = pd i (fun x ↦ F x j) (a + y) := by
    intro i j
    unfold pd
    have e1 : (fun x ↦ (F (a + x) - c) j) = fun x ↦ F (a + x) j - c j := by rfl
    have e2 := fderiv_comp_add_left (𝕜 := ℝ) (f := fun z : R2 ↦ F z j) (x := y) a
    simp only at e2
    rw [e1, fderiv_sub_const, e2]
  unfold curl2 div2
  rw [h 0 1, h 1 0, h 0 0, h 1 1]
  exact ⟨rfl, rfl⟩

/-- Fields that agree near `y` have the same curl and divergence at `y`. -/
private theorem nbg_regular_along_run_s_cyl_7_aux_curl_div_congr (F G : R2 → R2) (y : R2)
    (h : F =ᶠ[𝓝 y] G) :
    curl2 F y = curl2 G y ∧ div2 F y = div2 G y := by
  have hp : ∀ i j : Fin 2, pd i (fun x ↦ F x j) y = pd i (fun x ↦ G x j) y := by
    intro i j
    have h' : (fun x ↦ F x j) =ᶠ[𝓝 y] (fun x ↦ G x j) :=
      h.mono (fun x hx ↦ by change F x j = G x j; rw [hx])
    unfold pd; rw [h'.fderiv_eq]
  unfold curl2 div2
  rw [hp 0 1, hp 1 0, hp 0 0, hp 1 1]
  exact ⟨rfl, rfl⟩

/-- Translating a field shifts its curl and divergence. -/
private theorem nbg_regular_along_run_s_cyl_7_aux_curl_div_shift0 (F : R2 → R2) (a y : R2) :
    curl2 (fun x ↦ F (a + x)) y = curl2 F (a + y) ∧ div2 (fun x ↦ F (a + x)) y =
      div2 F (a + y) := by
  have h := nbg_regular_along_run_s_cyl_7_aux_curl_div_shift F a y 0
  simp only [sub_zero] at h
  exact h

/-- Curl and divergence are additive on differentiable fields. -/
private theorem nbg_regular_along_run_s_cyl_7_aux_curl_div_add (F G : R2 → R2) (y : R2)
    (hF : DifferentiableAt ℝ F y) (hG : DifferentiableAt ℝ G y) :
    curl2 (fun x ↦ F x + G x) y = curl2 F y + curl2 G y ∧ div2 (fun x ↦ F x + G x) y =
      div2 F y + div2 G y := by
  have hp : ∀ i j : Fin 2, pd i (fun x ↦ (F x + G x) j) y = pd i (fun x ↦ F x j) y +
      pd i (fun x ↦ G x j) y := by
    intro i j
    unfold pd
    have e1 : (fun x ↦ (F x + G x) j) = fun x ↦ F x j + G x j := by funext x; simp
    have hF' : DifferentiableAt ℝ (fun x ↦ F x j) y :=
      (EuclideanSpace.proj j : R2 →L[ℝ] ℝ).differentiableAt.comp y hF
    have hG' : DifferentiableAt ℝ (fun x ↦ G x j) y :=
      (EuclideanSpace.proj j : R2 →L[ℝ] ℝ).differentiableAt.comp y hG
    rw [e1, fderiv_fun_add hF' hG']
    rfl
  unfold curl2 div2
  rw [hp 0 1, hp 1 0, hp 0 0, hp 1 1]
  constructor <;> ring

/-- Regularity of the node backgrounds along a regular run: for every inserted layer the node
background is well formed, and its stretching rate, swirl gradient and effective buoyancy are
continuous on the window. -/
theorem nbg_regular_along_run (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g)
    (T T' : Tower.TowerData g κc Pr) (k : ℕ) (c : Tower.ControlMember Tower.flatScheme)
    (βnext Λnext aPrevNext t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) :
    ∀ m, 1 ≤ m → m ≤ k + 1 → T'.pl.tIn m < t₁ →
      (T'.nbg m t₁).WellFormed ∧ ContinuousOn (T'.nbg m t₁).mu (Icc (T'.pl.tIn m) t₁) ∧
      ContinuousOn (fun t ↦ (T'.nbg m t₁).G t) (Icc (T'.pl.tIn m) t₁) ∧
      ContinuousOn (T'.nbg m t₁).kappaC (Icc (T'.pl.tIn m) t₁) := by
  intro m _ hm hlt
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hψ, -, -, -, -, -, hkin, hUK⟩ := hrun
  have hord : ∀ i, i ≤ m → 0 ≤ T'.pl.tIn i ∧ T'.pl.tIn i ≤ T'.pl.tIn m := fun i hi ↦
    ⟨hreg.tIn_nonneg i (hi.trans hm), hreg.tIn_mono i m hi hm⟩
  have htIn0 : 0 ≤ T'.pl.tIn m := (hord m le_rfl).1
  have htInMono : ∀ i, i ≤ m → T'.pl.tIn i ≤ T'.pl.tIn m := fun i hi ↦ (hord i hi).2
  set I := Icc (T'.pl.tIn m) t₁ with hI
  have hI0 : I ⊆ Icc 0 t₁ := Icc_subset_Icc htIn0 le_rfl
  have hIi : ∀ i, i ≤ m → I ⊆ Icc (T'.pl.tIn i) t₁ :=
    fun i hi ↦ Icc_subset_Icc (htInMono i hi) le_rfl
  have hUD : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hlt
  have hopen : IsOpen (Ring3D.halfPlane g.r₀) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hcl : ∀ t ∈ I, max (min t t₁) (T'.pl.tIn m) = t := fun t ht ↦ by grind
  have hnode : ContDiffOn ℝ ∞ (T'.node m) I := hreg.nodes m hm
  set v : ℝ → R2 := fun t ↦ derivWithin (T'.node m) I t with hv
  have hvs : ContDiffOn ℝ ∞ v I := hnode.derivWithin hUD (by simp)
  have hv_eq : ∀ t ∈ I, v t = T'.Vlt m t (T'.nodeRel m t) := fun t ht ↦
    (hkin.nodes m hm t ht (htIn0.trans ht.1)).derivWithin (hUD t ht)
  have hxc : ContDiffOn ℝ ∞ T'.xc I := hreg.site.mono hI0
  have hrel : ContDiffOn ℝ ∞ (T'.nodeRel m) I := hnode.sub hxc
  have hsite : ∀ t ∈ I, ‖T'.xc t‖ ≤ g.R₀ / 2 := fun t ht ↦ hreg.siteOK t (hI0 ht)
  have hnOK : ∀ t ∈ I, ‖T'.node m t‖ ≤ g.R₀ / 2 := hreg.nodesOK m hm
  have hrad : ∀ t ∈ I, 0 < g.rad (T'.node m t) :=
    fun t ht ↦ (nbg_regular_along_run_s_cyl_7_aux_rad_pos g _ (hnOK t ht)).1
  have hxc_eq : ∀ t ∈ I, (T'.nbg m t₁).xc t = T'.node m t := fun t ht ↦ by
    change T'.node m (max (min t t₁) (T'.pl.tIn m)) + (t - max (min t t₁) (T'.pl.tIn m)) • _ = _
    rw [hcl t ht, sub_self, zero_smul, add_zero]
  have hU_eq : ∀ t ∈ I, ∀ x, (T'.nbg m t₁).U t x = T'.Vlt m t (T'.nodeRel m t + x) - v t :=
    fun t ht x ↦ by
    change T'.Vlt m (min t t₁) (T'.nodeRel m (max (min t t₁) (T'.pl.tIn m)) + x) -
      derivWithin (T'.node m) (Icc (T'.pl.tIn m) t₁) (max (min t t₁) (T'.pl.tIn m)) = _
    rw [hcl t ht, min_eq_left ht.2]
  have hUfun : ∀ t ∈ I, (T'.nbg m t₁).U t = fun x ↦ T'.Vlt m t (T'.nodeRel m t + x) - v t :=
    fun t ht ↦ funext (hU_eq t ht)
  have hTh_eq : ∀ t ∈ I, ∀ x, (T'.nbg m t₁).Th t x = T'.GamFlat m t (T'.nodeRel m t + x) :=
    fun t ht x ↦ by
    change T'.GamFlat m (min t t₁) (T'.nodeRel m (max (min t t₁) (T'.pl.tIn m)) + x) = _
    rw [hcl t ht, min_eq_left ht.2]
  have hOm_eq : ∀ t ∈ I, ∀ x, (T'.nbg m t₁).Om t x = T'.Wlt m t (T'.nodeRel m t + x) :=
    fun t ht x ↦ by
    change T'.Wlt m (min t t₁) (T'.nodeRel m (max (min t t₁) (T'.pl.tIn m)) + x) = _
    rw [hcl t ht, min_eq_left ht.2]
  have hlab : ∀ t x, T'.xc t + (T'.nodeRel m t + x) = T'.node m t + x := by
    intro t x; simp only [Tower.TowerData.nodeRel]; abel
  have hradN : ∀ (a x : R2), x ∈ Layer.halfPlaneN g a ↔ a + x ∈ Ring3D.halfPlane g.r₀ := by
    intro a x
    change 0 < g.r₀ + (a + x) 1 ↔ -g.r₀ < (a + x) 1
    constructor <;> intro h <;> linarith
  set Dphys : Set (ℝ × R2) := {z | z.1 ∈ I ∧ z.2 ∈ Layer.halfPlaneN g (T'.xc z.1)} with hDphys
  set DU : Set (ℝ × R2) := {z | z.1 ∈ I ∧ z.2 ∈ Layer.halfPlaneN g (T'.node m z.1)} with hDU
  have hshift : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ ((p.1, T'.xc p.1 + p.2) : ℝ × R2)) (I ×ˢ univ) :=
    contDiffOn_fst.prodMk ((hxc.comp contDiffOn_fst (fun _ ↦ And.left)).add contDiffOn_snd)
  have hnshift : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦
      ((p.1, T'.nodeRel m p.1 + p.2) : ℝ × R2)) (I ×ˢ univ) :=
    contDiffOn_fst.prodMk ((hrel.comp contDiffOn_fst (fun _ ↦ And.left)).add contDiffOn_snd)
  have hDphys_sub : Dphys ⊆ I ×ˢ univ := fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hDU_sub : DU ⊆ I ×ˢ univ := fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hV : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T'.Vlt m p.1 p.2) Dphys := by
    have h0 : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T'.vStS p.1 p.2) Dphys :=
      hreg.vSt.comp (hshift.mono hDphys_sub) (fun p hp ↦ ⟨hI0 hp.1, by grind⟩)
    have hs : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ ∑ i ∈ Finset.range m, T'.pl.uL i p.1 p.2) Dphys :=
      ContDiffOn.sum fun i hi ↦ (hreg.uL i ((Finset.mem_range.mp hi).le.trans hm)).mono (fun p hp ↦
        ⟨hIi i (Finset.mem_range.mp hi).le hp.1, hp.2⟩)
    exact h0.add hs
  have hG : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T'.GamFlat m p.1 p.2) (I ×ˢ univ) := by
    have h0 : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T'.GamBarS p.1 p.2) (I ×ˢ univ) :=
      hreg.gamBar.comp_contDiffOn ((hxc.comp contDiffOn_fst (fun _ ↦ And.left)).add contDiffOn_snd)
    have hs : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦
        ∑ i ∈ Finset.range m, T'.pl.θL i p.1 p.2) (I ×ˢ univ) :=
      ContDiffOn.sum fun i hi ↦ (hreg.thL i ((Finset.mem_range.mp hi).le.trans hm)).mono
        (prod_mono (hIi i (Finset.mem_range.mp hi).le) subset_rfl)
    exact h0.add hs
  have hVsh : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T'.Vlt m p.1 (T'.nodeRel m p.1 + p.2) - v p.1) DU :=
    (hV.comp (hnshift.mono hDU_sub) (fun p hp ↦ ⟨hp.1, by
      grind⟩)).sub (hvs.comp contDiffOn_fst (fun p hp ↦ hp.1))
  have hGsh : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦
      T'.GamFlat m p.1 (T'.nodeRel m p.1 + p.2)) (I ×ˢ univ) :=
    hG.comp hnshift (fun p hp ↦ ⟨hp.1, mem_univ _⟩)
  have hKfacts : ∀ t ∈ I, ∀ y : R2, T'.xc t + y ∈ Ring3D.halfPlane g.r₀ →
      DifferentiableAt ℝ (T'.Vlt m t) y ∧ curl2 (T'.Vlt m t) y = T'.Wlt m t y ∧
      div2 (T'.Vlt m t) y = -((T'.Vlt m t y) 1) / g.rad (T'.xc t + y) := by
    intro t ht y hy
    have ht0 : t ∈ Icc 0 t₁ := hI0 ht
    have hO : IsOpen {x : R2 | T'.xc t + x ∈ Ring3D.halfPlane g.r₀} :=
      hopen.preimage (continuous_const.add continuous_id)
    have hOy : {x : R2 | T'.xc t + x ∈ Ring3D.halfPlane g.r₀} ∈ 𝓝 y := hO.mem_nhds hy
    obtain ⟨hc0, hd0, hdiff0⟩ :=
      nbg_regular_along_run_s_cyl_7_aux_curl_div_K g K hK (T'.omSt t) (hreg.admSt t ht0)
          (T'.xc t + y) hy
    have hev0 : T'.vStS t =ᶠ[𝓝 y] (fun x ↦ K (T'.omSt t) (T'.xc t + x)) :=
      Filter.eventually_of_mem hOy (fun x hx ↦ hUK.2 t ht0 _ hx)
    have hdS : DifferentiableAt ℝ (T'.vStS t) y :=
      ((hdiff0.comp y ((differentiableAt_const _).add differentiableAt_id))).congr_of_eventuallyEq
        hev0
    have hcS : curl2 (T'.vStS t) y = T'.omStS t y ∧ div2 (T'.vStS t) y =
        -((T'.vStS t y) 1) / g.rad (T'.xc t + y) := by
      obtain ⟨e1, e2⟩ := nbg_regular_along_run_s_cyl_7_aux_curl_div_congr _ _ y hev0
      obtain ⟨e3, e4⟩ := nbg_regular_along_run_s_cyl_7_aux_curl_div_shift0
          (K (T'.omSt t)) (T'.xc t) y
      refine ⟨by rw [e1, e3, hc0]; rfl, ?_⟩
      rw [e2, e4, hd0]
      change -((K (T'.omSt t) (T'.xc t + y)) 1) / _ = -((T'.vSt t (T'.xc t + y)) 1) / _
      rw [hUK.2 t ht0 _ hy]
    have hL : ∀ i ∈ Finset.range m, DifferentiableAt ℝ (T'.pl.uL i t) y ∧ curl2 (T'.pl.uL i t) y =
        T'.pl.omL i t y ∧
        div2 (T'.pl.uL i t) y = -((T'.pl.uL i t y) 1) / g.rad (T'.xc t + y) := by
      intro i hi
      have hi' := (Finset.mem_range.mp hi).le
      have hik : i ≤ k + 1 := hi'.trans hm
      have htIni : T'.pl.tIn i ≤ t := (htInMono i hi').trans ht.1
      obtain ⟨hc1, hd1, hdiff1⟩ :=
        nbg_regular_along_run_s_cyl_7_aux_curl_div_K g K hK (fun y' ↦ T'.pl.omL i t (y' - T'.xc t))
        (hreg.adm i hik t ⟨htIni, ht.2⟩) (T'.xc t + y) hy
      have hev1 : T'.pl.uL i t =ᶠ[𝓝 y] (fun x ↦
          K (fun y' ↦ T'.pl.omL i t (y' - T'.xc t)) (T'.xc t + x)) :=
        Filter.eventually_of_mem hOy (fun x hx ↦ by
          have h := hUK.1 i hik t ht0 htIni (T'.xc t + x) hx
          rwa [add_sub_cancel_left] at h)
      refine ⟨((hdiff1.comp y
          ((differentiableAt_const _).add differentiableAt_id))).congr_of_eventuallyEq hev1, ?_, ?_⟩
      · obtain ⟨e1, -⟩ := nbg_regular_along_run_s_cyl_7_aux_curl_div_congr _ _ y hev1
        obtain ⟨e3, -⟩ := nbg_regular_along_run_s_cyl_7_aux_curl_div_shift0
            (K (fun y' ↦ T'.pl.omL i t (y' - T'.xc t))) (T'.xc t) y
        rw [e1, e3, hc1, add_sub_cancel_left]
      · obtain ⟨-, e2⟩ := nbg_regular_along_run_s_cyl_7_aux_curl_div_congr _ _ y hev1
        obtain ⟨-, e4⟩ := nbg_regular_along_run_s_cyl_7_aux_curl_div_shift0
            (K (fun y' ↦ T'.pl.omL i t (y' - T'.xc t))) (T'.xc t) y
        rw [e2, e4, hd1]
        have h := hUK.1 i hik t ht0 htIni (T'.xc t + y) hy
        rw [add_sub_cancel_left] at h
        rw [← h]
    have hsumD : DifferentiableAt ℝ (fun x ↦ ∑ i ∈ Finset.range m, T'.pl.uL i t x) y :=
      DifferentiableAt.fun_sum (fun i hi ↦ (hL i hi).1)
    obtain ⟨hcs, hds⟩ := nbg_regular_along_run_s_cyl_7_aux_curl_div_sum (Finset.range m)
        (fun i ↦ T'.pl.uL i t) y (fun i hi ↦ (hL i hi).1)
    have hVdef : T'.Vlt m t = fun x ↦ T'.vStS t x + ∑ i ∈ Finset.range m, T'.pl.uL i t x := rfl
    obtain ⟨hca, hda⟩ := nbg_regular_along_run_s_cyl_7_aux_curl_div_add (T'.vStS t) (fun x ↦
        ∑ i ∈ Finset.range m, T'.pl.uL i t x) y hdS hsumD
    refine ⟨?_, ?_, ?_⟩
    · rw [hVdef]; exact hdS.add hsumD
    · rw [hVdef, hca, hcs, hcS.1, Finset.sum_congr rfl (fun i hi ↦ (hL i hi).2.1)]; rfl
    · rw [hVdef, hda, hds, hcS.2, Finset.sum_congr rfl (fun i hi ↦ (hL i hi).2.2)]
      simp only [PiLp.add_apply, R2.sum_apply, neg_div, Finset.sum_neg_distrib,
        Finset.sum_div, neg_add, add_div]
  have hderiv : ∀ t ∈ I, HasDerivAt (T'.nbg m t₁).xc (v t) t := by
    intro t ht
    have hxcdef : (T'.nbg m t₁).xc = fun s ↦ T'.node m (max (min s t₁) (T'.pl.tIn m)) +
        (s - max (min s t₁) (T'.pl.tIn m)) • v (max (min s t₁) (T'.pl.tIn m)) := rfl
    have hR : HasDerivWithinAt (T'.nbg m t₁).xc (v t) (Ici t) t := by
      rcases lt_or_eq_of_le ht.2 with hlt' | heq
      · have hn : HasDerivWithinAt (T'.node m) (v t) (Icc t t₁) t :=
          ((hnode.differentiableOn (by simp) t ht).hasDerivWithinAt.mono
            (Icc_subset_Icc ht.1 le_rfl))
        have hn' : HasDerivWithinAt (T'.nbg m t₁).xc (v t) (Icc t t₁) t :=
          hn.congr (fun s hs ↦ hxc_eq s ⟨ht.1.trans hs.1, hs.2⟩) (hxc_eq t ht)
        exact hn'.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hlt')
      · subst heq
        have ha : HasDerivWithinAt (fun s ↦ T'.node m t + (s - t) • v t) (v t) (Ici t) t := by
          have h1 : HasDerivWithinAt (fun s ↦ (s - t) • v t) ((1 : ℝ) • v t) (Ici t) t :=
            ((hasDerivWithinAt_id t (Ici t)).sub_const t).smul_const (v t)
          simpa using h1.const_add (T'.node m t)
        refine ha.congr (fun s hs ↦ ?_) ?_
        · rw [hxcdef]; simp only
          rw [min_eq_right (show t ≤ s from hs), max_eq_left ht.1]
        · rw [hxc_eq t ht]; simp
    have hL : HasDerivWithinAt (T'.nbg m t₁).xc (v t) (Iic t) t := by
      rcases lt_or_eq_of_le ht.1 with hlt' | heq
      · have hn : HasDerivWithinAt (T'.node m) (v t) (Icc (T'.pl.tIn m) t) t :=
          ((hnode.differentiableOn (by simp) t ht).hasDerivWithinAt.mono
            (Icc_subset_Icc le_rfl ht.2))
        have hn' : HasDerivWithinAt (T'.nbg m t₁).xc (v t) (Icc (T'.pl.tIn m) t) t :=
          hn.congr (fun s hs ↦ hxc_eq s ⟨hs.1, hs.2.trans ht.2⟩) (hxc_eq t ht)
        exact hn'.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hlt')
      · have ha : HasDerivWithinAt (fun s ↦ T'.node m t + (s - t) • v t) (v t) (Iic t) t := by
          have h1 : HasDerivWithinAt (fun s ↦ (s - t) • v t) ((1 : ℝ) • v t) (Iic t) t :=
            ((hasDerivWithinAt_id t (Iic t)).sub_const t).smul_const (v t)
          simpa using h1.const_add (T'.node m t)
        refine ha.congr (fun s hs ↦ ?_) ?_
        · rw [hxcdef]; simp only
          have hs' : s ≤ t := hs
          rw [min_eq_left (hs'.trans ht.2), max_eq_right (heq ▸ hs'), ← heq]
        · rw [hxc_eq t ht]; simp
    have h := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h
  have hnodeVel : ∀ t ∈ I, nodeVel (T'.nbg m t₁).xc t = v t := fun t ht ↦
    ((hderiv t ht).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 t (htIn0.trans ht.1))
  have hmu_eq : ∀ t ∈ I, (T'.nbg m t₁).mu t =
      (T'.Vlt m t (T'.nodeRel m t)) 1 / g.rad (T'.node m t) := by
    intro t ht
    change (nodeVel (T'.nbg m t₁).xc t) 1 / g.rad ((T'.nbg m t₁).xc t) = _
    rw [hnodeVel t ht, hv_eq t ht, hxc_eq t ht]
  refine ⟨⟨hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine (hVsh.congr (fun p hp ↦ hU_eq p.1 hp.1 p.2)).mono (fun z hz ↦ ⟨hz.1, ?_⟩)
    have h2 := hz.2
    rw [hxc_eq z.1 hz.1] at h2
    exact h2
  · refine (hGsh.congr (fun p hp ↦ hTh_eq p.1 hp.1 p.2)).mono (fun z hz ↦ ⟨hz.1, mem_univ _⟩)
  · exact (hψ.mono hI0).congr (fun t ht ↦ by change T'.pl.ψ (min t t₁) = _; rw [min_eq_left ht.2])
  · exact hnode.congr hxc_eq
  · intro t ht
    change ‖(T'.nbg m t₁).xc t‖ ≤ g.R₀ / 2
    rw [hxc_eq t ht]; exact hnOK t ht
  · intro t ht x hx
    have hx' : x ∈ Layer.halfPlaneN g (T'.node m t) := by rwa [hxc_eq t ht] at hx
    have hy : T'.xc t + (T'.nodeRel m t + x) ∈ Ring3D.halfPlane g.r₀ := by grind
    obtain ⟨-, hc, -⟩ := hKfacts t ht (T'.nodeRel m t + x) hy
    obtain ⟨e1, -⟩ := nbg_regular_along_run_s_cyl_7_aux_curl_div_shift (T'.Vlt m t)
        (T'.nodeRel m t) x (v t)
    rw [hOm_eq t ht, hUfun t ht, e1, hc]
  · intro t ht
    rw [hU_eq t ht, add_zero, hv_eq t ht, sub_self]
  · intro t ht
    have hy : T'.xc t + (T'.nodeRel m t + 0) ∈ Ring3D.halfPlane g.r₀ := by
      rw [hlab, add_zero]; exact (nbg_regular_along_run_s_cyl_7_aux_rad_pos g _ (hnOK t ht)).2
    obtain ⟨-, -, hd⟩ := hKfacts t ht (T'.nodeRel m t + 0) hy
    obtain ⟨-, e2⟩ := nbg_regular_along_run_s_cyl_7_aux_curl_div_shift (T'.Vlt m t)
        (T'.nodeRel m t) 0 (v t)
    have hlab0 : T'.xc t + T'.nodeRel m t = T'.node m t := by
      simp only [Tower.TowerData.nodeRel]; abel
    rw [hUfun t ht, e2, hd, hmu_eq t ht, add_zero, hlab0, neg_div]
  · have hc : ContinuousOn (fun t ↦ (T'.Vlt m t (T'.nodeRel m t)) 1 / g.rad (T'.node m t)) I := by
      refine ContinuousOn.div ?_ ?_ (fun t ht ↦ (hrad t ht).ne')
      · exact (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous.comp_continuousOn
            (hkin.nodes_cont m hm)
      · change ContinuousOn (fun t ↦ g.r₀ + (T'.node m t) 1) I
        exact continuousOn_const.add
          ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous.comp_continuousOn
            hnode.continuousOn)
    exact hc.congr hmu_eq
  · have hfd := (nbg_regular_along_run_s_cyl_7_aux_fderiv I univ isOpen_univ _ hG).continuousOn.comp
      (continuousOn_id.prodMk hrel.continuousOn) (fun t ht ↦ ⟨ht, mem_univ _⟩)
    have hpd : ∀ i : Fin 2, ContinuousOn (fun t ↦ pd i ((T'.nbg m t₁).Th t) 0) I := by
      intro i
      have h1 : ContinuousOn (fun t ↦ fderiv ℝ (T'.GamFlat m t) (T'.nodeRel m t) (e i)) I :=
        hfd.clm_apply continuousOn_const
      refine h1.congr (fun t ht ↦ ?_)
      have hThfun : (T'.nbg m t₁).Th t = fun y ↦ T'.GamFlat m t (T'.nodeRel m t + y) :=
        funext (hTh_eq t ht)
      change fderiv ℝ ((T'.nbg m t₁).Th t) 0 (e i) = _
      have e2 := fderiv_comp_add_left (𝕜 := ℝ) (f := T'.GamFlat m t)
          (x := (0 : R2)) (T'.nodeRel m t)
      rw [hThfun, e2, add_zero]
    change ContinuousOn (fun t ↦
        (pd 0 ((T'.nbg m t₁).Th t) 0) • e 0 + (pd 1 ((T'.nbg m t₁).Th t) 0) • e 1) I
    exact ((hpd 0).smul continuousOn_const).add ((hpd 1).smul continuousOn_const)
  · have hTh0 : ContinuousOn (fun t ↦ (T'.nbg m t₁).Th t 0) I := by
      have h := hG.continuousOn.comp (continuousOn_id.prodMk hrel.continuousOn)
          (fun t ht ↦ ⟨ht, mem_univ _⟩)
      refine h.congr (fun t ht ↦ ?_)
      change (T'.nbg m t₁).Th t 0 = T'.GamFlat m t (T'.nodeRel m t)
      rw [hTh_eq t ht, add_zero]
    have hrc : ContinuousOn (fun t ↦ (T'.nbg m t₁).rc t) I := by
      have h : ContinuousOn (fun t ↦ g.rad (T'.node m t)) I := by
        change ContinuousOn (fun t ↦ g.r₀ + (T'.node m t) 1) I
        exact continuousOn_const.add
          ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous.comp_continuousOn
            hnode.continuousOn)
      refine h.congr (fun t ht ↦ ?_)
      change g.rad ((T'.nbg m t₁).xc t) = _
      rw [hxc_eq t ht]
    change ContinuousOn (fun t ↦ 2 * (T'.nbg m t₁).Th t 0 / (T'.nbg m t₁).rc t ^ 3) I
    refine ((continuousOn_const.mul hTh0).div (hrc.pow 3) (fun t ht ↦ ?_))
    have : (T'.nbg m t₁).rc t = g.rad (T'.node m t) := by
      change g.rad ((T'.nbg m t₁).xc t) = _; rw [hxc_eq t ht]
    rw [this]; exact pow_ne_zero 3 (hrad t ht).ne'

/-- The stage PDE facts pass to any tower that agrees through stage `k`. -/
private theorem PDEIface.ofPDE_stagePDE_transport (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) :
    ∀ (T T' : Tower.TowerData g κc Pr) (k : ℕ), T.AgreesUpTo T' k →
    (∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k) → ∀ (Cg : ℝ → ℝ) (m : ℕ), m ≤ k →
    ∀ s ≤ T.pl.t k, T.StagePDEAtRing Cg m s → T'.StagePDEAtRing Cg m s := by
  intro T T' k h hmono Cg m hm s hs hp
  obtain ⟨hP, hN, htIn', -, hXf, hPhi, hRhat, -, -, hXiN⟩ :=
    isKinOnRing_transport_aux_pins T T' k h m hm s hs
  have hB : T'.nbg m s = T.nbg m s := nbg_transport T T' k h hmono m hm s hs
  obtain ⟨R, hR, hamp, Kc, hrec, hglob, ε, hε, hdress⟩ := hp
  obtain ⟨R', hX, hΦ, hRt, -, -, -, hxi, -, -, hE, hA, hRH, hD, -⟩ :=
    isKinOnRing_transport_aux_cast hP hB R
  have hkin : T'.IsKinOnRing m s R' :=
    (isKinOnRing_transport_aux_kin T T' m s R' R hX hΦ hRt hxi hE htIn' hXf hXiN hPhi hRhat).2 hR
  refine ⟨R', hkin, hA.2 hamp, Kc, (hRH Kc _ _).2 ?_, ?_, ε, hε, (hD ε).2 hdress⟩
  · rw [hN, hP]; exact hrec
  · rw [hB, hP]; exact hglob

/-- Towers that agree through stage `k` have the same flat rates for `m ≤ k`. -/
theorem ofPDE_sizes_transport_aux_sigmaFlat {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T T' : Tower.TowerData g κc Pr) (k : ℕ)
    (h : T.AgreesUpTo T' k) (hmono : ∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k) (m : ℕ) (hm : m ≤ k) :
    T'.pl.sigmaFlat m = T.pl.sigmaFlat m := by
  have hP : T'.pl.P m = T.pl.P m := (h.pl.params m hm).1
  have hNi : ∀ i, i ≤ k → T'.pl.N i = T.pl.N i := by
    intro i hi
    unfold Tower.TowerData.N
    by_cases hi0 : i = 0
    · simp [hi0, h.pl.base]
    · rw [ite_eq_right hi0, ite_eq_right hi0, (h.pl.params i hi).1]
  have htm : T'.pl.t m = T.pl.t m := (h.pl.times m hm).1
  have htIn' : T'.pl.tIn m = T.pl.tIn m := by
    unfold Tower.TowerData.tIn; exact (h.pl.times (m - 1) (by omega)).1
  have htmle : T.pl.t m ≤ T.pl.t k := hmono m hm
  have htInle : T.pl.tIn m ≤ T.pl.t k := by
    unfold Tower.TowerData.tIn; exact hmono (m - 1) (by omega)
  have hR : T'.pl.Rhat m (T.pl.t m) (T.pl.tIn m) = T.pl.Rhat m (T.pl.t m) (T.pl.tIn m) :=
    (h.pl.kin m hm (T.pl.tIn m) htInle (T.pl.t m) htmle).2
  have hxi : T'.pl.xiN m (T.pl.t m) = T.pl.xiN m (T.pl.t m) := by
    unfold Tower.TowerData.xiN
    rw [h.pl.control _ htmle, (h.pl.fields m hm _ htmle).2.2.2]
  unfold Tower.TowerData.sigmaFlat Tower.TowerData.Aflat Tower.TowerData.Agrad Tower.TowerData.Theta
      Tower.TowerData.growth
    Tower.TowerData.ramp Tower.TowerData.xi
  rw [htm, htIn', hP, hNi m hm, hNi (m - 1) (by omega), hR, hxi, h.pl.base]

/-- Towers that agree through stage `k` have the same shears for `1 ≤ m ≤ k` before `t_k`. -/
private theorem ofPDE_sizes_transport_aux_Omega {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T T' : Tower.TowerData g κc Pr) (k : ℕ)
    (h : T.AgreesUpTo T' k) (hmono : ∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k) (m : ℕ)
    (hm : m ≤ k) (hm1 : 1 ≤ m)
    (t' : ℝ) (ht' : t' ≤ T.pl.t k) : T'.pl.Omega m t' = T.pl.Omega m t' := by
  have hm0 : m ≠ 0 := by omega
  have hP : T'.pl.P m = T.pl.P m := (h.pl.params m hm).1
  have hNi : ∀ i, i ≤ k → T'.pl.N i = T.pl.N i := by
    intro i hi
    unfold Tower.TowerData.N
    by_cases hi0 : i = 0
    · simp [hi0, h.pl.base]
    · rw [ite_eq_right hi0, ite_eq_right hi0, (h.pl.params i hi).1]
  have htIn' : T'.pl.tIn m = T.pl.tIn m := by
    unfold Tower.TowerData.tIn; exact (h.pl.times (m - 1) (by omega)).1
  have htInle : T.pl.tIn m ≤ T.pl.t k := by
    unfold Tower.TowerData.tIn; exact hmono (m - 1) (by omega)
  have hbg : T'.pl.bg m (T.pl.tIn m) = T.pl.bg m (T.pl.tIn m) :=
    Tower.bg_eq_of_agrees T.pl T'.pl k h.pl m (by omega) htInle (T.pl.tIn m) htInle
  have hR : T'.pl.Rhat m t' (T.pl.tIn m) = T.pl.Rhat m t' (T.pl.tIn m) :=
    (h.pl.kin m hm (T.pl.tIn m) htInle t' ht').2
  unfold Tower.TowerData.Omega Tower.TowerData.nu Tower.TowerData.Aflat4 Tower.TowerData.Glt
      Tower.TowerData.ramp
      Tower.TowerData.whatD
  rw [ite_eq_right hm0, ite_eq_right hm0, htIn', hbg, hP, hNi m hm, hNi (m - 1) (by omega), hR]

/-- The stage sizes pass to any tower that agrees through stage `k`. -/
private theorem PDEIface.ofPDE_sizes_transport (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles)
    (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) :
    ∀ (T T' : Tower.TowerData g κc Pr) (k : ℕ), T.AgreesUpTo T' k →
    (∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k) → ∀ (Cg : ℝ → ℝ) (m : ℕ), m ≤ k → ∀ s ≤ T.pl.t k,
      T.StageSizesAtRing K hK χ₀ hχ Cg m s → T'.StageSizesAtRing K hK χ₀ hχ Cg m s := by
  intro T T' k h hmono Cg m hm s hs hsz
  obtain ⟨hP, hN, htIn', htm, hXf, hPhi, hRhat, hfl, hrel, hXiN⟩ :=
    isKinOnRing_transport_aux_pins T T' k h m hm s hs
  have hB : T'.nbg m s = T.nbg m s := nbg_transport T T' k h hmono m hm s hs
  have hσf : T'.pl.sigmaFlat m = T.pl.sigmaFlat m :=
    ofPDE_sizes_transport_aux_sigmaFlat T T' k h hmono m hm
  obtain ⟨R, hR, tv, hso, hσn, hΩ, hθ, hω, hu, hsm⟩ := hsz
  obtain ⟨R', hX, hΦ, hRt, -, -, -, hxi, hSig, hOmg, hE, -, -, -, hSO, hLay, -⟩ :=
    isKinOnRing_transport_aux_cast hP hB R
  have hkin : T'.IsKinOnRing m s R' :=
    (isKinOnRing_transport_aux_kin T T' m s R' R hX hΦ hRt hxi hE htIn' hXf hXiN hPhi hRhat).2 hR
  obtain ⟨l1, l2, l3⟩ := hLay K Pr (T'.pl.N (m - 1)) χ₀
  refine ⟨R', hkin, tv, (hSO K Pr _ χ₀ tv _ _ _).2 ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hN, htm, hP]; exact hso
  · intro htm'
    rw [hSig, hN, htm, hσf]; exact hσn (htm ▸ htm')
  · intro hm1 t' ht'
    rw [htIn'] at ht'
    rw [hOmg, hB, hN, hP, ofPDE_sizes_transport_aux_Omega T T' k h hmono m hm
        hm1 t' (ht'.2.trans hs)]
    exact hΩ hm1 t' ht'
  · intro t' ht' x
    rw [htIn'] at ht'
    rw [(hfl t' ht').1, l1, hN, hrel t' ht']; exact hθ t' ht' x
  · intro t' ht' x
    rw [htIn'] at ht'
    rw [(hfl t' ht').2.1, l2, hN, hrel t' ht']; exact hω t' ht' x
  · intro t' ht' x
    rw [htIn'] at ht'
    rw [(hfl t' ht').2.2, l3, hN, hrel t' ht']; exact hu t' ht' x
  · intro t' ht'
    rw [htIn'] at ht'
    rw [l1, l2, l3, hN, hB]; exact hsm t' ht'

/-- Built layers stay built in any tower that agrees through stage `k`. -/
theorem PDEIface.ofPDE_childBuilt_transport (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) :
    ∀ (T T' : Tower.TowerData g κc Pr) (k : ℕ), T.AgreesUpTo T' k →
    (∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k) → ∀ (Cg : ℝ → ℝ) (m : ℕ), m ≤ k →
    T.ChildBuiltAtRing K hK χ₀ hχ Cg m → T'.ChildBuiltAtRing K hK χ₀ hχ Cg m := by
  intro T T' k h hmono Cg m hm hb
  have htm : T'.pl.t m = T.pl.t m := (h.pl.times m hm).1
  unfold Tower.TowerData.ChildBuiltAtRing
  rw [htm]
  exact PDEIface.ofPDE_sizes_transport g κc Pr K hK χ₀ hχ T T' k h hmono Cg m hm (T.pl.t m)
      (hmono m hm) hb

/-- Smallness of the force passes to any tower that agrees through stage `k`. -/
private theorem PDEIface.ofPDE_forceOK_transport (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles)
    (K : KOp) :
    ∀ (T T' : Tower.TowerData g κc Pr) (k : ℕ), T.AgreesUpTo T' k →
    (∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k) → ∀ (m : ℕ), m ≤ k → ∀ s ≤ T.pl.t k, T.ForceOKAtRing K m s →
    T'.ForceOKAtRing K m s := by
  intro T T' k h hmono m hm s hs hforce
  obtain ⟨hP, hN, htIn', -, hXf, hPhi, hRhat, -, -, hXiN⟩ :=
    isKinOnRing_transport_aux_pins T T' k h m hm s hs
  have hB : T'.nbg m s = T.nbg m s := nbg_transport T T' k h hmono m hm s hs
  obtain ⟨R, hR, hrest⟩ := hforce
  obtain ⟨R', hX, hΦ, hRt, -, -, -, hxi, -, -, hE, -, -, -, -, -, hF⟩ :=
    isKinOnRing_transport_aux_cast hP hB R
  have hkin : T'.IsKinOnRing m s R' :=
    (isKinOnRing_transport_aux_kin T T' m s R' R hX hΦ hRt hxi hE htIn' hXf hXiN hPhi hRhat).2 hR
  refine ⟨R', hkin, fun t ht ↦ ?_⟩
  rw [htIn'] at ht
  have hf := hrest t ht
  obtain ⟨f1, f2, f3⟩ := hF K Pr (T'.pl.N (m - 1))
  rw [f1, f2, f3, hX, hP, hB, hN]
  exact hf

/-- Realisation of a layer passes to any tower that agrees through stage `k`. -/
private theorem PDEIface.ofPDE_realised_transport (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles)
    (K : KOp) (χ₀ : R2 → ℝ) :
    ∀ (T T' : Tower.TowerData g κc Pr) (k : ℕ), T.AgreesUpTo T' k →
    (∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k) → ∀ (m : ℕ), m ≤ k →
    ∀ s ≤ T.pl.t k, T.RealisedAtRing K χ₀ m s → T'.RealisedAtRing K χ₀ m s := by
  intro T T' k h hmono m hm s hs hr
  obtain ⟨hP, hN, htIn', htm, hXf, hPhi, hRhat, hfl, hrel, hXiN⟩ :=
    isKinOnRing_transport_aux_pins T T' k h m hm s hs
  have hB : T'.nbg m s = T.nbg m s := nbg_transport T T' k h hmono m hm s hs
  have hσf : T'.pl.sigmaFlat m = T.pl.sigmaFlat m :=
    ofPDE_sizes_transport_aux_sigmaFlat T T' k h hmono m hm
  obtain ⟨R, hR, hθ, hω, hu, hσn, hΩ, hsm⟩ := hr
  obtain ⟨R', hX, hΦ, hRt, -, -, -, hxi, hSig, hOmg, hE, -, -, -, -, hLay, -⟩ :=
    isKinOnRing_transport_aux_cast hP hB R
  have hkin : T'.IsKinOnRing m s R' :=
    (isKinOnRing_transport_aux_kin T T' m s R' R hX hΦ hRt hxi hE htIn' hXf hXiN hPhi hRhat).2 hR
  obtain ⟨l1, l2, l3⟩ := hLay K Pr (T'.pl.N (m - 1)) χ₀
  refine ⟨R', hkin, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t' ht' x
    rw [htIn'] at ht'
    rw [(hfl t' ht').1, l1, hN, hrel t' ht']; exact hθ t' ht' x
  · intro t' ht' x
    rw [htIn'] at ht'
    rw [(hfl t' ht').2.1, l2, hN, hrel t' ht']; exact hω t' ht' x
  · intro t' ht' x
    rw [htIn'] at ht'
    rw [(hfl t' ht').2.2, l3, hN, hrel t' ht']; exact hu t' ht' x
  · intro htm'
    rw [hSig, hN, htm, hσf]; exact hσn (htm ▸ htm')
  · intro hm1 t' ht'
    rw [htIn'] at ht'
    rw [hOmg, hB, hN, hP, ofPDE_sizes_transport_aux_Omega T T' k h hmono m hm
        hm1 t' (ht'.2.trans hs)]
    exact hΩ hm1 t' ht'
  · intro t' ht'
    rw [htIn'] at ht'
    rw [l1, l2, l3, hN, hB]; exact hsm t' ht'

/-- The steering condition passes to any tower that agrees through stage `k`. -/
private theorem PDEIface.ofPDE_steering_transport {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles} (η : ℝ → ℝ) :
    ∀ (T T' : Tower.TowerData g κc Pr) (k : ℕ), T.AgreesUpTo T' k →
    (∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k) → ∀ s ≤ T.pl.t k, T.SteerAlongRun η s →
    T'.SteerAlongRun η s := by
  intro T T' k h _ s hs hst
  have hder : ∀ u, u ≤ T.pl.t k → deriv T'.pl.ψ u = deriv T.pl.ψ u := by
    intro u hu
    rcases eq_or_lt_of_le hu with h' | h'
    · rw [h']; exact h.pl.control_deriv
    · apply Filter.EventuallyEq.deriv_eq
      filter_upwards [Iio_mem_nhds h'] with v hv
      exact h.pl.control v (le_of_lt hv)
  refine ⟨hst.1, fun t ht ↦ ?_⟩
  have htk : t ≤ T.pl.t k := ht.2.trans hs
  obtain ⟨h1, h2, h3⟩ := hst.2 t ht
  have hv : ReducedSystem.vSt g η T'.xc T'.pl.ψ t = ReducedSystem.vSt g η T.xc T.pl.ψ t := by
    unfold ReducedSystem.vSt ReducedSystem.PsiSt RingGeom.rc
    rw [hder t htk, h.site t htk]
  rw [hv, (h.steer t htk).1, (h.steer t htk).2, h.site t htk]
  exact ⟨h1, h2, h3⟩

/-- Carried pieces and the layer proposition pass to any tower that agrees through stage `k`. -/
private theorem PDEIface.ofPDE_carried_prop49_transport (g : RingGeom) (κc : ℝ)
    (Pr : Layer.Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g) :
    (∀ (T T' : Tower.TowerData g κc Pr) (k : ℕ), T.AgreesUpTo T' k →
      (∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k) → ∀ (Cg : ℝ → ℝ) (m : ℕ), m ≤ k →
      ∀ (r : Layer.RowGamma ⊕ Layer.RowOmega), ∀ s ≤ T.pl.t k,
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).carriedPiece T Cg m r s →
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).carriedPiece T' Cg m r s) ∧
    (∀ (T T' : Tower.TowerData g κc Pr) (k : ℕ), T.AgreesUpTo T' k →
      (∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k) → ∀ (Cg : ℝ → ℝ) (k' : ℕ), k' + 1 ≤ k → ∀ s ≤ T.pl.t k,
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T Cg k' s →
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cg k' s) := by
  refine ⟨fun T T' k h hmono Cg m hm r s hs hp ↦ ?_, fun T T' k h hmono Cg k' hk s hs hp ↦ ?_⟩
  · exact PDEIface.ofPDE_sizes_transport g κc Pr K hK χ₀ hχ T T' k h hmono Cg m hm s hs hp
  · exact ⟨PDEIface.ofPDE_stagePDE_transport g κc Pr T T' k h hmono Cg (k' + 1) hk s hs hp.1,
      fun hL hpark ↦ PDEIface.ofPDE_sizes_transport g κc Pr K hK χ₀ hχ T T' k h hmono Cg
        (k' + 1) hk s hs
        (hp.2 ((Tower.TowerData.LandedR_transport T T' k h hmono (k' + 1) hk).2 hL)
          (by rw [← (h.pl.times (k' + 1) hk).1]; exact hpark))⟩

/-- The ring PDE interface is local: all its predicates pass between towers that agree through the
stage. -/
theorem PDEIface.ofPDE_isLocal (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g) :
    (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).IsLocal := by
  exact
    { childBuilt := PDEIface.ofPDE_childBuilt_transport g κc Pr K hK χ₀ hχ
      forceOK := PDEIface.ofPDE_forceOK_transport g κc Pr K
      stagePDE := PDEIface.ofPDE_stagePDE_transport g κc Pr
      sizes := PDEIface.ofPDE_sizes_transport g κc Pr K hK χ₀ hχ
      realised := PDEIface.ofPDE_realised_transport g κc Pr K χ₀
      steering := PDEIface.ofPDE_steering_transport η
      carriedPiece := (PDEIface.ofPDE_carried_prop49_transport g κc Pr K hK χ₀ hχ η b).1
      layerPropOn := (PDEIface.ofPDE_carried_prop49_transport g κc Pr K hK χ₀ hχ η b).2 }

end Tower
end EulerBlowup.Ring
