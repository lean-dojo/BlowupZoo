/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Angles
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.TowerEstimates.Orr
import CAS.CEGA

/-!
# The steering facts and the rate of the angle gaps

The steering facts along the run (`K5_steering_facts_ring`): the steering angle has one-sided
derivatives `ψ'` on `[0, t]`. The rate of the gap `δ_j = φ_j - φ_{j+1}` between consecutive angles
splits into a main part and errors (`KC12_delta_rate_bounds_hat`), and under the Theorem R inputs
it has a two-sided bound from the shears of the older layers and the site errors
(`RInputsRing.angles_aux_rate`). The flow of a strain field close to a class-M gradient is bounded
on the way (`norm_flow_le_of_classMGradient_approx`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

section KLayer
variable {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}

/-- Steering facts along a ring state: the steering angle has one-sided derivatives `ψ'` on
`[0, t]`, `ψ'` is continuous there, `ψ` is differentiable inside, and `|ψ'| ≤ 1`. -/
private theorem K5_steering_facts_ring {pde : PDEIface g κc Pr} {b : RingBaseParams g}
    (T : Tower.TowerData g κc Pr) (k : ℕ) (t : ℝ)
    (Cg : ℝ → ℝ) (hS : T.State pde Cg k) (hB : T.BaseOKRing Cg b)
    (hwf : (T.nbg 1 t).WellFormed) (hclass : TowerEstimates.TowerData.ClassFacts T.pl k t)
    (htk : T.pl.t k ≤ t)
    (hψt : DifferentiableAt ℝ T.pl.ψ t) :
    (∀ u ∈ Icc 0 t, HasDerivWithinAt T.pl.ψ (deriv T.pl.ψ u) (Icc 0 t) u) ∧
    ContinuousOn (deriv T.pl.ψ) (Icc 0 t) ∧
    (∀ u ∈ Ioo 0 t, DifferentiableAt ℝ T.pl.ψ u) ∧ ∀ u ∈ Icc 0 t, |deriv T.pl.ψ u| ≤ 1 := by
  have ht0 : T.pl.t 0 = 0 := hB.t_zero
  have htIn : (T.nbg 1 t).tIn = 0 := by cas
  have hτ : (T.nbg 1 t).τ = t := rfl
  have h0t : 0 < t := by
    have h := hwf.tIn_lt
    rw [htIn, hτ] at h
    exact h
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) T.pl.ψ (Icc 0 t) := by
    have h := hwf.smoothψ
    rw [htIn, hτ] at h
    exact h.congr fun s hs ↦ by change T.pl.ψ s = T.pl.ψ (min s t); rw [min_eq_left hs.2]
  have hU : UniqueDiffOn ℝ (Icc 0 t) := uniqueDiffOn_Icc h0t
  have hdiffOn : DifferentiableOn ℝ T.pl.ψ (Icc 0 t) := hsm.differentiableOn (by simp)
  have hint0 : ∀ u ∈ Ioo 0 t, DifferentiableAt ℝ T.pl.ψ u := fun u hu ↦
    (hdiffOn u ⟨hu.1.le, hu.2.le⟩).differentiableAt (Icc_mem_nhds hu.1 hu.2)
  have hwpos : 0 < T.pl.base.firstFreeLength / Real.sqrt (κc * T.pl.base.A0) := by
    have h2 : 0 < κc * T.pl.base.A0 := by rw [hB.normalisation]; norm_num
    exact div_pos T.pl.base.firstFreeLength_pos (Real.sqrt_pos.2 h2)
  have hzero : HasDerivWithinAt T.pl.ψ 0 (Icc 0 t) 0 := by
    have hev : T.pl.ψ =ᶠ[nhdsWithin 0 (Icc 0 t)] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (inter_mem_nhdsWithin (Icc 0 t) (Iio_mem_nhds hwpos))
        fun s hs ↦ hB.free_window s ⟨hs.1.1, hs.2.le⟩
    exact (hasDerivWithinAt_const (0 : ℝ) (Icc 0 t) (0 : ℝ)).congr_of_eventuallyEq hev
      (hB.free_window 0 ⟨le_rfl, hwpos.le⟩)
  have h1 : ∀ u ∈ Icc 0 t, HasDerivWithinAt T.pl.ψ (deriv T.pl.ψ u) (Icc 0 t) u := by
    intro u hu
    by_cases hd : DifferentiableAt ℝ T.pl.ψ u
    · exact hd.hasDerivAt.hasDerivWithinAt
    · have hu0 : u = 0 := by grind
      subst hu0
      rw [deriv_zero_of_not_differentiableAt hd]
      exact hzero
  refine ⟨h1, ?_, hint0, fun u hu ↦ ?_⟩
  · exact (hsm.continuousOn_derivWithin hU (by simp)).congr fun u hu ↦
        ((h1 u hu).derivWithin (hU u hu)).symm
  · by_cases hk : T.pl.t k ≤ u
    · exact hclass.steerRate u ⟨hk, hu.2⟩
    · rw [not_le] at hk
      have htkpos : 0 < T.pl.t k := lt_of_le_of_lt hu.1 hk
      have hsub : Icc 0 (T.pl.t k) ⊆ Icc 0 t := Icc_subset_Icc le_rfl htk
      have hmem : u ∈ Icc 0 (T.pl.t k) := ⟨hu.1, hk.le⟩
      have hw : derivWithin T.pl.ψ (Icc 0 (T.pl.t k)) u = deriv T.pl.ψ u :=
        ((h1 u hu).mono hsub).derivWithin (uniqueDiffOn_Icc htkpos u hmem)
      have h := hS.1.S9_vel u hmem
      rwa [hw] at h

/-- For a well-formed node background of layer `n`, its velocity gradient at time `u` does not
depend on the horizon, has trace `-μ`, and is continuous on the window. -/
private theorem K6_site_gradients_ring_aux_node (T : Tower.TowerData g κc Pr) (n : ℕ) (τ' : ℝ)
    (hwf : (T.nbg n τ').WellFormed) :
    (∀ u ∈ Icc (T.pl.tIn n) τ', (T.nbg n u).D u = (T.nbg n τ').D u ∧
      Tower.tr2 ((T.nbg n τ').D u) = -(T.nbg n τ').mu u) ∧
    ContinuousOn (fun u ↦ (T.nbg n τ').D u) (Icc (T.pl.tIn n) τ') := by
  have hIcc : Icc (T.nbg n τ').tIn (T.nbg n τ').τ = Icc (T.pl.tIn n) τ' := rfl
  have hopen : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    change IsOpen {x : R2 | -(3 * g.r₀ / 4) < x 1}
    exact isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have h0 : (0 : R2) ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    change -(3 * g.r₀ / 4) < (0 : R2) 1
    have := g.r₀_pos
    simp only [PiLp.zero_apply]
    linarith
  have hlt : T.pl.tIn n < τ' := hwf.tIn_lt
  have hsubN : Icc (T.pl.tIn n) τ' ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ⊆
      {z : ℝ × R2 | z.1 ∈ Icc (T.pl.tIn n) τ' ∧
        z.2 ∈ Layer.halfPlaneN g ((T.nbg n τ').xc z.1)} := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    refine ⟨ht, ?_⟩
    have hnode : ‖(T.nbg n τ').xc t‖ ≤ g.R₀ / 2 := hwf.node_ok t (hIcc ▸ ht)
    have hc1 : |((T.nbg n τ').xc t) 1| ≤ ‖(T.nbg n τ').xc t‖ := by
      have h := PiLp.norm_apply_le ((T.nbg n τ').xc t) 1
      rwa [Real.norm_eq_abs] at h
    have hx' : -(3 * g.r₀ / 4) < x 1 := hx
    have hR := g.R₀_le
    have hr := g.r₀_pos
    change 0 < g.radN ((T.nbg n τ').xc t) x
    change 0 < Ring3D.rr g.r₀ ((T.nbg n τ').xc t + x)
    unfold Ring3D.rr
    rw [PiLp.add_apply]
    have := (abs_le.1 (hc1.trans hnode)).1
    linarith
  have hsmU : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × R2 ↦ (T.nbg n τ').U z.1 z.2)
      (Icc (T.pl.tIn n) τ' ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    have h := hwf.smoothU
    rw [hIcc] at h
    exact h.mono hsubN
  obtain ⟨hsl, hcd⟩ := Kit.fderiv_slice_contDiffOn_open (T.nbg n τ').U (T.pl.tIn n) τ'
      hlt _ hopen hsmU
  have hDclamp : ∀ u ∈ Icc (T.pl.tIn n) τ', (T.nbg n u).D u = (T.nbg n τ').D u := by
    intro u hu
    have e1 : (T.nbg n u).U u = fun x ↦ T.Vlt n u (T.nodeRel n u + x) -
        derivWithin (T.node n) (Icc (T.pl.tIn n) u) u := by
      funext x
      change T.Vlt n (min u u) (T.nodeRel n (max (min u u) (T.pl.tIn n)) + x) -
        derivWithin (T.node n) (Icc (T.pl.tIn n) u) (max (min u u) (T.pl.tIn n)) = _
      rw [min_self, max_eq_left hu.1]
    have e2 : (T.nbg n τ').U u = fun x ↦ T.Vlt n u (T.nodeRel n u + x) -
        derivWithin (T.node n) (Icc (T.pl.tIn n) τ') u := by
      funext x
      change T.Vlt n (min u τ') (T.nodeRel n (max (min u τ') (T.pl.tIn n)) + x) -
        derivWithin (T.node n) (Icc (T.pl.tIn n) τ') (max (min u τ') (T.pl.tIn n)) = _
      rw [min_eq_left hu.2, max_eq_left hu.1]
    change fderiv ℝ ((T.nbg n u).U u) 0 = fderiv ℝ ((T.nbg n τ').U u) 0
    rw [e1, e2, fderiv_sub_const, fderiv_sub_const]
  have htrdiv : ∀ (U : R2 → R2), DifferentiableAt ℝ U 0 → Tower.tr2 (fderiv ℝ U 0) = div2 U 0 := by
    intro U hU
    have hc : ∀ j : Fin 2, fderiv ℝ (fun y ↦ U y j) 0 =
        (EuclideanSpace.proj j).comp (fderiv ℝ U 0) := by
      intro j
      have : (fun y ↦ U y j) = (EuclideanSpace.proj j) ∘ U := rfl
      rw [this]; exact ((EuclideanSpace.proj j).hasFDerivAt.comp 0 hU.hasFDerivAt).fderiv
    unfold Tower.tr2 div2 pd
    rw [hc 0, hc 1]; rfl
  have htr1 : ∀ u ∈ Icc (T.pl.tIn n) τ', Tower.tr2 ((T.nbg n τ').D u) = -(T.nbg n τ').mu u := by
    intro u hu
    change Tower.tr2 (fderiv ℝ ((T.nbg n τ').U u) 0) = _
    rw [htrdiv _ (hsl u hu 0 h0).differentiableAt]
    exact hwf.trD u (hIcc ▸ hu)
  have hDcont : ContinuousOn (fun u ↦ (T.nbg n τ').D u) (Icc (T.pl.tIn n) τ') := by
    have hmap : MapsTo (fun u : ℝ ↦ ((u, (0 : R2)) : ℝ × R2)) (Icc (T.pl.tIn n) τ')
        (Icc (T.pl.tIn n) τ' ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := fun u hu ↦ ⟨hu, h0⟩
    have hφ : Continuous (fun u : ℝ ↦ ((u, (0 : R2)) : ℝ × R2)) :=
      continuous_id.prodMk continuous_const
    exact (hcd.continuousOn.comp hφ.continuousOn hmap).congr fun u _ ↦ rfl
  exact ⟨fun u hu ↦ ⟨hDclamp u hu, htr1 u hu⟩, hDcont⟩

/-- Rate of the gap `δ_j = φ_j - φ_{j+1}` between consecutive angles: its derivative splits into a
main part from the shears of the older layers, a nonpositive part `M`, and errors `C`, `O`, `N_d`
bounded by the site errors, the jet tolerance `eps_j σ_j` and `η`. -/
private theorem KC12_delta_rate_bounds_hat {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (j : ℕ) (eps : ℕ → ℝ) (c : ℕ → ℝ) {S : Set ℝ} {u δ η : ℝ}
    (B B' E : R2 →L[ℝ] R2)
    (hξ : HasDerivWithinAt (T.pl.xiN j) (-(ContinuousLinearMap.adjoint B (T.pl.xiN j u))) S u)
    (hξ' : HasDerivWithinAt (T.pl.xiN (j + 1))
      (-(ContinuousLinearMap.adjoint B' (T.pl.xiN (j + 1) u))) S u)
    (hB : ‖B - T.pl.Dlt j u‖ ≤ δ)
    (hsplit : B' = B + fderiv ℝ (T.pl.uL j u) 0 + E) (hE : ‖E‖ ≤ η)
    (hjets : ∀ i < j, SiteJetBoundsRing T eps i u) (heps : ∀ i ≤ j, 0 ≤ eps i)
    (hc : ∀ i ≤ j, 0 < c i)
    (hvelc : ∀ i ≤ j, ‖fderiv ℝ (T.pl.uL i u) 0 -
      (c i * T.pl.Omega i u) • ContinuousLinearMap.smulRight
        (innerSL ℝ (‖T.pl.xi i u‖⁻¹ • T.pl.xi i u))
        (Layer.perp (‖T.pl.xi i u‖⁻¹ • T.pl.xi i u))‖ ≤ eps i * T.pl.sigmaFlat i)
    (hσ : ∀ i < j, T.pl.sigmaFlat i ≤ T.pl.sigmaFlat (j - 1))
    (hφ : ∀ i ≤ j + 1, T.pl.xiN i u ≠ 0 ∧ T.pl.phiAng i u ∈ Ioo 0 Real.pi)
    (hord : T.pl.phiAng (j + 1) u ≤ T.pl.phiAng j u ∧
      ∀ i < j, T.pl.phiAng j u ≤ T.pl.phiAng i u ∧
      T.pl.phiAng i u - T.pl.phiAng (j + 1) u ≤ Real.pi / 2)
    (hΩ : ∀ i ≤ j, 0 ≤ T.pl.Omega i u) :
    ∃ r M C O Nd : ℝ, HasDerivWithinAt (T.pl.delta j) r S u ∧ r = M + C + O + Nd ∧
      M = (∑ i ∈ Finset.range j, c i * T.pl.Omega i u *
            (Real.sin (T.pl.phiAng i u - T.pl.phiAng j u) ^ 2 -
              Real.sin (T.pl.phiAng i u - T.pl.phiAng (j + 1) u) ^ 2)) -
          c j * T.pl.Omega j u * Real.sin (T.pl.phiAng j u - T.pl.phiAng (j + 1) u) ^ 2 ∧
      M ≤ 0 ∧
      |C| ≤ 2 * (1.84 * TowerEstimates.epsUpTo eps j * T.pl.sigmaFlat (j - 1) + δ) *
          (T.pl.phiAng j u - T.pl.phiAng (j + 1) u) ∧
      |O| ≤ eps j * T.pl.sigmaFlat j ∧
      |Nd| ≤ η := by
  obtain ⟨h0j, hφj⟩ := hφ j (by omega)
  obtain ⟨h0j1, hφj1⟩ := hφ (j + 1) le_rfl
  obtain ⟨hfj, hvj, hwj⟩ := TowerEstimates.TowerData.delta_rate_bounds_aux_frame T.pl j u h0j
  obtain ⟨hfj1, hvj1, hwj1⟩ :=
    TowerEstimates.TowerData.delta_rate_bounds_aux_frame T.pl (j + 1) u h0j1
  set wj := Tower.unitVec (T.pl.xiN j u)
  set wj1 := Tower.unitVec (T.pl.xiN (j + 1) u)
  set a := deriv T.pl.ψ u
  set Ωv : ℕ → ℝ := fun i ↦ c i * T.pl.Omega i u
  set v : ℕ → R2 := fun i ↦ Tower.unitVec (T.pl.xi i u) with hv
  set Ec := B - Tower.classMGradient a Ωv v j with hEc
  set Pj := ContinuousLinearMap.smulRight (innerSL ℝ (v j)) (Layer.perp (v j)) with hPj
  set Eo := fderiv ℝ (T.pl.uL j u) 0 - Ωv j • Pj with hEo
  have hDj : B = Tower.classMGradient a Ωv v j + Ec := by rw [hEc]; abel
  have hsucc : Tower.classMGradient a Ωv v (j + 1) = Tower.classMGradient a Ωv v j + Ωv j • Pj := by
    unfold Tower.classMGradient; rw [Finset.sum_range_succ, hPj]; abel
  have hDj1 : B' = Tower.classMGradient a Ωv v (j + 1) + (Ec + (Eo + E)) := by
    rw [hsplit, hsucc, hEo, hDj]; abel
  have hEc1 : ‖Ec‖ ≤ 1.84 * TowerEstimates.epsUpTo eps j * T.pl.sigmaFlat (j - 1) + δ := by
    have h1 :=
      ((K12_delta_rate_bounds_ring_s_asm_6_aux_sitecoefc T eps c j u hjets
          (fun i hi ↦ hvelc i hi.le)).1).trans
      (BoussinesqBlowup.TowerEstimates.TowerData.logAgrad_rate_bounds_aux_sum eps _ j _
        (fun i hi ↦ heps i hi.le) hσ)
    have : Ec = (B - T.pl.Dlt j u) + (T.pl.Dlt j u - Tower.classMGradient a Ωv v j) := by
      rw [hEc]; abel
    rw [this]
    exact (norm_add_le _ _).trans (by linarith)
  have hEo1 : ‖Eo‖ ≤ eps j * T.pl.sigmaFlat j := by
    have h := hvelc j le_rfl
    have hP : Pj = ContinuousLinearMap.smulRight (innerSL ℝ (‖T.pl.xi j u‖⁻¹ • T.pl.xi j u))
        (Layer.perp (‖T.pl.xi j u‖⁻¹ • T.pl.xi j u)) := by
      rw [hPj, hv]; simp only [Tower.unitVec, one_div]
    rw [hEo, hP]
    exact h
  have hslit : T.pl.zc j u * (starRingEnd ℂ) (T.pl.zc (j + 1) u) ∈ Complex.slitPlane := by
    obtain ⟨harg, -, -⟩ := TowerEstimates.relAngle_eq_sub (T.pl.xiN j u) (T.pl.xiN (j + 1) u)
        h0j h0j1 hφj hφj1
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, mul_ne_zero (BoussinesqBlowup.TowerEstimates.lab_angle_of_tilt_aux_ne _ h0j)
      ((map_ne_zero _).2 (BoussinesqBlowup.TowerEstimates.lab_angle_of_tilt_aux_ne _ h0j1))⟩
    show Complex.arg (T.pl.zc j u * (starRingEnd ℂ) (T.pl.zc (j + 1) u)) ≠ Real.pi
    have : Complex.arg (T.pl.zc j u * (starRingEnd ℂ) (T.pl.zc (j + 1) u)) =
        T.pl.phiAng j u - T.pl.phiAng (j + 1) u := harg
    rw [this]; linarith [hφj.2, hφj1.1]
  obtain ⟨hder, -⟩ := TowerEstimates.TowerData.angle_rates T.pl j hξ hξ' h0j h0j1
  have hder := hder hslit
  have hid := TowerEstimates.consec_rate_identity a Ωv v j Ec (Eo + E) wj wj1 hwj hwj1
  rw [← hDj, ← hDj1] at hid
  have hdet : ∀ i ≤ j, Tower.det2 wj (v i) = Real.sin (T.pl.phiAng i u - T.pl.phiAng j u) ∧
      Tower.det2 wj1 (v i) = Real.sin (T.pl.phiAng i u - T.pl.phiAng (j + 1) u) := by
    intro i hi
    obtain ⟨h0i, hφi⟩ := hφ i (by omega)
    obtain ⟨d1, -, -⟩ := TowerEstimates.TowerData.logAgrad_rate_bounds_aux_frame T.pl i j u
        h0i h0j hφi hφj
    obtain ⟨d2, -, -⟩ := TowerEstimates.TowerData.logAgrad_rate_bounds_aux_frame T.pl i (j + 1) u
        h0i h0j1 hφi hφj1
    rw [hvj] at d1; rw [hvj1] at d2
    exact ⟨d1, d2⟩
  set M := (∑ i ∈ Finset.range j, c i * T.pl.Omega i u *
      (Real.sin (T.pl.phiAng i u - T.pl.phiAng j u) ^ 2 -
        Real.sin (T.pl.phiAng i u - T.pl.phiAng (j + 1) u) ^ 2)) -
    c j * T.pl.Omega j u * Real.sin (T.pl.phiAng j u - T.pl.phiAng (j + 1) u) ^ 2 with hM
  set C := inner ℝ wj1 (Ec (Layer.perp wj1)) - inner ℝ wj (Ec (Layer.perp wj))
  set O := inner ℝ wj1 (Eo (Layer.perp wj1))
  set Nd := inner ℝ wj1 (E (Layer.perp wj1)) with hNd
  have hON : inner ℝ wj1 ((Eo + E) (Layer.perp wj1)) = O + Nd := by
    rw [add_apply, inner_add_right]
  have hM' : ((∑ i ∈ Finset.range j, Ωv i * (Tower.det2 wj (v i) ^ 2 - Tower.det2 wj1 (v i) ^ 2)) -
      Ωv j * Tower.det2 wj1 (v j) ^ 2) = M := by
    rw [hM, (hdet j le_rfl).2]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by
        obtain ⟨d1, d2⟩ := hdet i (Finset.mem_range.1 hi).le
        rw [d1, d2]
  refine ⟨_, M, C, O, Nd, hder, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hON] at hid
    rw [← hM']
    linarith [hid]
  · have h :=
      (TowerEstimates.consec_classM_bounds Ωv (fun i ↦ Real.sin (T.pl.phiAng i u - T.pl.phiAng j u))
      (fun i ↦ Real.sin (T.pl.phiAng i u - T.pl.phiAng (j + 1) u)) j
      (Real.sin (T.pl.phiAng j u - T.pl.phiAng (j + 1) u)) (fun i hi ↦
        mul_nonneg (hc i hi).le (hΩ i hi)) ?_).1
    · exact h
    · intro i hi
      obtain ⟨h1, h2⟩ := hord.2 i hi
      have hlo : 0 ≤ T.pl.phiAng i u - T.pl.phiAng j u := by linarith
      constructor
      · exact Real.sin_nonneg_of_nonneg_of_le_pi hlo (by linarith [Real.pi_pos, hord.1])
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2
            (by linarith [hord.1])
  · have h := TowerEstimates.common_error_bound Ec (T.pl.phiAng j u) (T.pl.phiAng (j + 1) u)
    rw [← hfj, ← hfj1] at h
    have hnn : 0 ≤ T.pl.phiAng j u - T.pl.phiAng (j + 1) u := by linarith [hord.1]
    rw [abs_of_nonneg hnn] at h
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_right hEc1 hnn
    nlinarith
  · exact (TowerEstimates.TowerData.delta_rate_bounds_aux_inner_le Eo wj1 hwj1).trans hEo1
  · exact (TowerEstimates.TowerData.delta_rate_bounds_aux_inner_le E wj1 hwj1).trans hE

end KLayer

/-- Projections of the Theorem R inputs: the planar towers agree through `k`, the steering follows
the schedule, `t_k ≤ t`, the manoeuvre starts after `t_k`, and the steering angle is smooth and
differentiable at both ends. -/
theorem RInputsRing.angles_aux_pins {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    T₀.pl.AgreesUpTo T.pl k ∧ (T.pl.P (k + 1)).steer = T₀.pl.steerSched (k + 1) ∧ T₀.pl.t k ≤ t ∧
      T₀.pl.t k < T.pl.manStart (k + 1) ∧
      (ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T.pl.ψ (Icc 0 t) ∧
        DifferentiableAt ℝ T.pl.ψ (T₀.pl.t k) ∧
        DifferentiableAt ℝ T.pl.ψ t) ∧
      True := by
  obtain ⟨hagree, -, hsteer, htk, hms, -, -, -, -, -, -, -, hsmooth, hends, -⟩ := H.run
  exact ⟨hagree.pl, hsteer, htk, hms, ⟨hsmooth, hends.1, hends.2.1⟩, trivial⟩

/-- The steering facts of `K5_steering_facts_ring` under the Theorem R inputs. -/
theorem RInputsRing.angles_aux_stubK_steering_facts {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    (∀ u ∈ Icc 0 t, HasDerivWithinAt T.pl.ψ (deriv T.pl.ψ u) (Icc 0 t) u) ∧
    ContinuousOn (deriv T.pl.ψ) (Icc 0 t) ∧
    (∀ u ∈ Ioo 0 t, DifferentiableAt ℝ T.pl.ψ u) ∧ ∀ u ∈ Icc 0 t, |deriv T.pl.ψ u| ≤ 1 := by
  obtain ⟨ht, _, htk, -⟩ := RInputsRing.prelim_aux_times H
  obtain ⟨-, -, -, -, ⟨_, hdk, hdt⟩, -⟩ := RInputsRing.angles_aux_pins H
  rw [← ht k le_rfl] at hdk
  exact K5_steering_facts_ring T k t Cg H.state H.base (H.wfAt 1 le_rfl H.hk).1 H.cls htk hdt

/-- The ring jet tolerances are nonnegative and at most `2.7·10⁻⁴ (e^(-0.05) ψ₀Sched(m + 1))²`. -/
theorem RInputsRing.angles_aux_absR {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hεR : 0 ≤ T.epsJRing Cε 0 ∧ T.epsJRing Cε 0 ≤ 1e-10 ∧
      T.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T₀.pl.psi0Sched 1) ^ 2) (m : ℕ) (hm :
        m + 1 ≤ k + 1) :
    0 ≤ T.epsJRing Cε m ∧ T.epsJRing Cε m ≤
      2.7e-4 * (fun j ↦ Real.exp (-0.05) * T₀.pl.psi0Sched j) (m + 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    exact ⟨hεR.1, hεR.2.2⟩
  · rw [K0i_epsJRing_succ T Cε m (by omega)]
    exact H.abs.2.1 m hm

/-- The cumulative ring jet tolerance satisfies `1.84 epsUpTo ≤ 1.84·10⁻⁸ + 10⁻¹⁰`. -/
theorem RInputsRing.angles_aux_epsUpToR {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hεR : 0 ≤ T.epsJRing Cε 0 ∧ T.epsJRing Cε 0 ≤ 1e-10 ∧
      T.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T₀.pl.psi0Sched 1) ^ 2) (m :
        ℕ) (hm : m ≤ k + 1) :
    0 ≤ TowerEstimates.epsUpTo (T.epsJRing Cε) m ∧ 1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m ≤
      1.84e-8 + 1e-10 := by
  obtain ⟨_, _, -⟩ := id hεR
  obtain ⟨-, hεle, hεtot⟩ :=
    TowerEstimates.epsUpTo_le (T.pl.epsJ Cε) (fun j ↦ Real.exp (-0.05) * T₀.pl.psi0Sched j)
      (k + 1) H.abs m hm
  have hnn : ∀ i, i < m → 0 ≤ T.epsJRing Cε i :=
    fun i hi ↦ (RInputsRing.angles_aux_absR H hεR i (by omega)).1
  refine ⟨Finset.sum_nonneg fun i hi ↦ div_nonneg (hnn i (Finset.mem_range.1 hi)) (by norm_num), ?_⟩
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    norm_num [TowerEstimates.epsUpTo]
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have key : TowerEstimates.epsUpTo (T.epsJRing Cε) (n + 1) =
        TowerEstimates.epsUpTo (T.pl.epsJ Cε) (n + 1) +
        T.epsJRing Cε 0 / 1.84 := by
      unfold TowerEstimates.epsUpTo
      rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun i ↦ T.pl.epsJ Cε i / 1.84)]
      have h0 : T.pl.epsJ Cε 0 = 0 := H.abs.1
      rw [h0, zero_div, add_zero]
      simp only [K0i_epsJRing_succ T Cε (_ + 1) (Nat.le_add_left 1 _)]
    have hc : (1.84 : ℝ) * (T.epsJRing Cε 0 / 1.84) = T.epsJRing Cε 0 := by field_simp
    rw [key, mul_add, hc]
    linarith

/-- Under the Theorem R inputs the flat amplitudes grow by at least `10¹⁰` per stage, the flat rates
increase, and `∑_{i<j} σ_i ≤ (1 + 2·10⁻⁵) σ_{j-1}`. -/
theorem RInputsRing.angles_aux_aflat_chain {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    (∀ i j, i ≤ j → j ≤ k → T.pl.Aflat i * (1e10 : ℝ) ^ (j - i) ≤ T.pl.Aflat j) ∧
    (∀ i j, i ≤ j → j ≤ k → T.pl.sigmaFlat i ≤ T.pl.sigmaFlat j) ∧
    (∀ j, 1 ≤ j → j ≤ k + 1 → ∑ i ∈ Finset.range j, T.pl.sigmaFlat i ≤
      (1 + 2e-5) * T.pl.sigmaFlat (j - 1)) :=
  TowerEstimates.TowerData.aflat_chain T.pl k H.state.1.toStateCore

/-- The gap rate decomposition of `KC12_delta_rate_bounds_hat` in the form used for the angle rows,
with the extra error `E` at most `2 δ_B`. -/
private theorem RInputsRing.angles_aux_K12B4 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (j : ℕ) (eps : ℕ → ℝ) {S : Set ℝ} {u : ℝ}
    (B B' : R2 →L[ℝ] R2) (δB : ℝ) (hB : ‖B - T.pl.Dlt j u‖ ≤ δB)
    (hB' : ‖B' - T.pl.Dlt (j + 1) u‖ ≤ δB)
    (hξ : HasDerivWithinAt (T.pl.xiN j) (-(ContinuousLinearMap.adjoint B (T.pl.xiN j u))) S u)
    (hξ' : HasDerivWithinAt (T.pl.xiN (j + 1))
      (-(ContinuousLinearMap.adjoint B' (T.pl.xiN (j + 1) u))) S u)
    (hsplit : T.pl.Dlt (j + 1) u = T.pl.Dlt j u + fderiv ℝ (T.pl.uL j u) 0)
    (hjets : ∀ i ≤ j, SiteJetBoundsRing T eps i u) (heps : ∀ i ≤ j, 0 ≤ eps i)
    (hσ : ∀ i < j, T.pl.sigmaFlat i ≤ T.pl.sigmaFlat (j - 1))
    (hφ : ∀ i ≤ j + 1, T.pl.xiN i u ≠ 0 ∧ T.pl.phiAng i u ∈ Ioo 0 Real.pi)
    (hord : T.pl.phiAng (j + 1) u ≤ T.pl.phiAng j u ∧
      ∀ i < j, T.pl.phiAng j u ≤ T.pl.phiAng i u ∧
      T.pl.phiAng i u - T.pl.phiAng (j + 1) u ≤ Real.pi / 2)
    (hΩ : ∀ i ≤ j, 0 ≤ T.pl.Omega i u) :
    ∃ r M C O E : ℝ, ∃ c : ℕ → ℝ, (∀ i, i ≤ j → Real.exp (-1e-7) ≤ c i ∧ c i ≤ Real.exp 1e-7) ∧
      HasDerivWithinAt (T.pl.delta j) r S u ∧ r = M + C + O + E ∧
      M = (∑ i ∈ Finset.range j, (c i * T.pl.Omega i u) *
            (Real.sin (T.pl.phiAng i u - T.pl.phiAng j u) ^ 2 -
              Real.sin (T.pl.phiAng i u - T.pl.phiAng (j + 1) u) ^ 2)) -
          (c j * T.pl.Omega j u) * Real.sin (T.pl.phiAng j u - T.pl.phiAng (j + 1) u) ^ 2 ∧
      M ≤ 0 ∧
      |C| ≤ 2 * (1.84 * TowerEstimates.epsUpTo eps j * T.pl.sigmaFlat (j - 1) + δB) *
          (T.pl.phiAng j u - T.pl.phiAng (j + 1) u) ∧
      |O| ≤ eps j * T.pl.sigmaFlat j ∧ |E| ≤ 2 * δB := by
  set E : R2 →L[ℝ] R2 := B' - B - fderiv ℝ (T.pl.uL j u) 0 with hEdef
  have hsplit' : B' = B + fderiv ℝ (T.pl.uL j u) 0 + E := by rw [hEdef]; abel
  have hEeq : E = (B' - T.pl.Dlt (j + 1) u) - (B - T.pl.Dlt j u) := by
    rw [hEdef, hsplit]; abel
  have hE : ‖E‖ ≤ 2 * δB := by
    rw [hEeq]
    calc ‖(B' - T.pl.Dlt (j + 1) u) - (B - T.pl.Dlt j u)‖
        ≤ ‖B' - T.pl.Dlt (j + 1) u‖ + ‖B - T.pl.Dlt j u‖ := norm_sub_le _ _
      _ ≤ δB + δB := add_le_add hB' hB
      _ = 2 * δB := by ring
  have hcpos : ∀ i ≤ j, 0 < T.conjFactor i u :=
    fun i hi ↦ lt_of_lt_of_le (Real.exp_pos _) (hjets i hi).conj.1
  obtain ⟨r, M, C, O, Nd, hr, hsum, hM, hM0, hC, hO, hNd⟩ :=
    KC12_delta_rate_bounds_hat T j eps (fun i ↦ T.conjFactor i u) B B' E hξ hξ' hB hsplit' hE
      (fun i hi ↦ hjets i hi.le) heps hcpos (fun i hi ↦ (hjets i hi).vel) hσ hφ hord hΩ
  refine ⟨r, M, C, O, Nd, fun i ↦ T.conjFactor i u, fun i hi ↦ (hjets i hi).conj, hr, hsum,
      ?_, hM0, hC, hO, hNd⟩
  rw [hM]

/-- Time order for a layer `m`: `t_k ≤ t`, `t_in(m) ≤ t_k`, and insertion times increase with
`m`. -/
theorem RInputsRing.angles_aux_times4 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm : 1 ≤ m) (hmk : m ≤ k) :
    T.pl.t k ≤ t ∧ T.pl.tIn m ≤ T.pl.t k ∧ (2 ≤ m → T.pl.tIn (m - 1) ≤ T.pl.tIn m) := by
  have hmono := H.state.1.t_mono
  have hle : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    hmono.monotoneOn (show i ∈ {i | i ≤ k} from le_trans hij hjk) (show j ∈
      {i | i ≤ k} from hjk) hij
  refine ⟨H.cls.elapsed.1, ?_, fun h2 ↦ ?_⟩
  · change T.pl.t (m - 1) ≤ T.pl.t k
    exact hle (m - 1) k (by omega) le_rfl
  · change T.pl.t (m - 1 - 1) ≤ T.pl.t (m - 1)
    exact hle _ _ (by omega) (by omega)

/-- Under the Theorem R inputs the wave vectors of layer `m` are dual transported by its node
background and the normalised one never vanishes. -/
theorem RInputsRing.angles_aux_xiN_transport4 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm : 1 ≤ m) (hmk : m ≤ k) :
    Tower.IsDualTransported (fun u ↦ (T.nbg m u).D u) (Icc (T.pl.tIn m) t) (T.pl.xiN m) ∧
    Tower.IsDualTransported (fun u ↦ (T.nbg m u).D u) (Icc (T.pl.tIn m) t) (T.pl.xi m) ∧
    ∀ u ∈ Icc (T.pl.tIn m) t, T.pl.xiN m u ≠ 0 := by
  obtain ⟨htk, -, -⟩ := RInputsRing.angles_aux_times4 H m hm hmk
  obtain ⟨R, hK, -, -, -⟩ := H.kin t ⟨htk, le_rfl⟩ m hm hmk
  exact K1_xiN_transport_ring T m t R hK (H.wfAt m hm hmk).1

/-- Under the Theorem R inputs the stretching rate of the node background of layer `m` is continuous
with `∫ |μ| ≤ 10⁻⁷`. -/
theorem RInputsRing.angles_aux_mu4 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm : 1 ≤ m) (hmk : m ≤ k) :
    ContinuousOn (T.nbg m t).mu (Icc (T.pl.tIn m) t) ∧ ∫ u in (T.pl.tIn m)..t,
      |(T.nbg m t).mu u| ≤ 1e-7 := by
  obtain ⟨htk, -, -⟩ := RInputsRing.angles_aux_times4 H m hm hmk
  obtain ⟨R, -, hd, -, -⟩ := H.kin t ⟨htk, le_rfl⟩ m hm hmk
  exact ⟨hd.mu_cont, hd.mu_small⟩

/-- Under the Theorem R inputs the reduced quantities of layer `m` are continuous on its window. -/
theorem RInputsRing.angles_aux_reduced_continuity4 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm : 1 ≤ m) (hmk : m ≤ k) :
    ContinuousOn (T.pl.xiN m) (Icc (T.pl.tIn m) t) ∧
    ContinuousOn (fun u ↦ ‖T.pl.xi m u‖) (Icc (T.pl.tIn m) t) ∧
    ContinuousOn (T.pl.Agrad m) (Icc (T.pl.tIn m) t) ∧
    ContinuousOn (T.pl.Theta m) (Icc (T.pl.tIn m) t) ∧
    ContinuousOn (T.pl.Omega m) (Icc (T.pl.tIn m) t) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ T.pl.Phi m p.1 p.2)
      (Icc (T.pl.tIn m) t ×ˢ Icc (T.pl.tIn m) t) := by
  obtain ⟨htk, -, -⟩ := RInputsRing.angles_aux_times4 H m hm hmk
  obtain ⟨R, hK, hd, -, -⟩ := H.kin t ⟨htk, le_rfl⟩ m hm hmk
  exact K3_reduced_continuity_ring T m hm t R hK (H.wfAt m hm hmk).1 hd.mu_cont

/-- Under the Theorem R inputs the kinematic propagator of layer `m` is the linear propagator of its
node background. -/
theorem RInputsRing.angles_aux_K7flow4 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm : 1 ≤ m) (hmk : m ≤ k) :
    Layer.IsLinPropagator (fun u ↦ (T.nbg m u).D u) (Icc (T.pl.tIn m) t) (T.pl.Phi m) := by
  obtain ⟨htk, -, -⟩ := RInputsRing.angles_aux_times4 H m hm hmk
  obtain ⟨R, hK, -, -, -⟩ := H.kin t ⟨htk, le_rfl⟩ m hm hmk
  exact K7_phi_isLinPropagator_ring T m t R hK

/-- Under the Theorem R inputs the node background gradients of layers `m` and `m - 1` are
independent of the horizon, have trace `-μ` and are continuous. -/
theorem RInputsRing.angles_aux_K6facts4 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm : 1 ≤ m) (hmk : m ≤ k) :
    (∀ u ∈ Icc (T.pl.tIn m) t, (T.nbg m u).D u = (T.nbg m t).D u ∧
      Tower.tr2 ((T.nbg m u).D u) = -(T.nbg m t).mu u) ∧
    ContinuousOn (fun u ↦ (T.nbg m u).D u) (Icc (T.pl.tIn m) t) ∧
    (2 ≤ m → (∀ u ∈ Icc (T.pl.tIn m) t, (T.nbg (m - 1) u).D u = (T.nbg (m - 1) t).D u ∧
        Tower.tr2 ((T.nbg (m - 1) u).D u) = -(T.nbg (m - 1) t).mu u) ∧
      ContinuousOn (fun u ↦ (T.nbg (m - 1) u).D u) (Icc (T.pl.tIn m) t)) := by
  obtain ⟨-, -, hmono⟩ := RInputsRing.angles_aux_times4 H m hm hmk
  obtain ⟨hn, hc⟩ := K6_site_gradients_ring_aux_node T m t (H.wfAt m hm hmk).1
  refine ⟨fun u hu ↦ ⟨(hn u hu).1, by rw [(hn u hu).1]; exact (hn u hu).2⟩,
    hc.congr fun u hu ↦ (hn u hu).1, fun h2 ↦ ?_⟩
  obtain ⟨hn', hc'⟩ := K6_site_gradients_ring_aux_node T (m - 1) t
      (H.wfAt (m - 1) (by omega) (by omega)).1
  have hsub : Icc (T.pl.tIn m) t ⊆ Icc (T.pl.tIn (m - 1)) t := Icc_subset_Icc (hmono h2) le_rfl
  exact ⟨fun u hu ↦ ⟨(hn' u (hsub hu)).1, by rw [(hn' u (hsub hu)).1]; exact (hn' u (hsub hu)).2⟩,
    (hc'.mono hsub).congr fun u hu ↦ (hn' u (hsub hu)).1⟩

/-- Under the Theorem R inputs the parent wave vector `ξ_{m-1}` is dual transported by its node
background on the window of layer `m`. -/
theorem RInputsRing.angles_aux_K8par4 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hmk : m ≤ k) (h2 : 2 ≤ m) :
    Tower.IsDualTransported (fun u ↦ (T.nbg (m - 1) u).D u) (Icc (T.pl.tIn m) t)
      (T.pl.xi (m - 1)) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨htk, -, hmono⟩ := RInputsRing.angles_aux_times4 H m hm hmk
  obtain ⟨R, hK, -, -, -⟩ := H.kin t ⟨htk, le_rfl⟩ (m - 1) (by omega) (by omega)
  obtain ⟨-, hxi, -⟩ :=
    K1_xiN_transport_ring T (m - 1) t R hK (H.wfAt (m - 1) (by omega) (by omega)).1
  have hsub : Icc (T.pl.tIn m) t ⊆ Icc (T.pl.tIn (m - 1)) t := Icc_subset_Icc (hmono h2) le_rfl
  exact fun u hu ↦ (hxi u (hsub hu)).mono hsub

/-- For continuous `f` on `[t₀, t₁]`, `|∫_s^a f/2| ≤ (∫_{t₀}^{t₁} |f|)/2` for all `s, a` in the
interval. -/
theorem RInputsRing.angles_aux_halfint4 (f : ℝ → ℝ) (t₀ t₁ : ℝ) (h01 : t₀ ≤ t₁)
    (hfc : ContinuousOn f (Icc t₀ t₁)) :
    ∀ s ∈ Icc t₀ t₁, ∀ a ∈ Icc t₀ t₁, |∫ x in s..a, f x / 2| ≤ (∫ u in t₀..t₁, |f u|) / 2 := by
  intro s hs a ha
  have hfi : IntervalIntegrable (fun x ↦ |f x|) volume t₀ t₁ := by
    have h : IntervalIntegrable (fun x ↦ ‖f x‖) volume t₀ t₁ :=
      (hfc.norm).intervalIntegrable_of_Icc h01
    simpa only [Real.norm_eq_abs] using h
  have hsub : Set.uIoc s a ⊆ Set.uIoc t₀ t₁ := by grind
  have h1 : |∫ x in s..a, f x| ≤ |(∫ x in s..a, |f x|)| := by
    have h := intervalIntegral.norm_integral_le_abs_integral_norm (f := f) (a := s)
        (b := a) (μ := volume)
    simpa only [Real.norm_eq_abs] using h
  have h2 : |(∫ x in s..a, |f x|)| ≤ |(∫ x in t₀..t₁, |f x|)| :=
    intervalIntegral.abs_integral_mono_interval hsub
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hfi
  have h3 : |(∫ x in t₀..t₁, |f x|)| = ∫ x in t₀..t₁, |f x| :=
    abs_of_nonneg (intervalIntegral.integral_nonneg h01 fun _ _ ↦ abs_nonneg _)
  rw [intervalIntegral.integral_div, abs_div, abs_two]
  linarith

/-- Numerical bounds `e^(0.1231 + 3·10⁻⁷) ≤ 1.1312` and `e^(10⁻⁶ + 3·10⁻⁷) ≤ 1.000002`. -/
theorem RInputsRing.angles_aux_windows4 :
    (1 ≤ Real.exp (0.1231 + 3e-7) ∧ Real.exp (0.1231 + 3e-7) ≤ 1.1312) ∧
    (1 ≤ Real.exp (1e-6 + 3e-7) ∧ Real.exp (1e-6 + 3e-7) ≤ 1.000002) := by cega

/-- Under the Theorem R inputs the conjugation factor of layer `i` is continuous on its window. -/
theorem RInputsRing.angles_aux_conjFactor_cont4 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (i : ℕ)
    (hik : i ≤ k + 1) :
    ContinuousOn (T.conjFactor i) (Icc (T.pl.tIn i) t) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnk, -⟩ := H.run
  have hmono := H.state.1.t_mono
  have h0 : 0 ≤ T.pl.tIn i := by
    have h : T.pl.t 0 ≤ T.pl.t (i - 1) :=
      hmono.monotoneOn (show (0 : ℕ) ∈ {i | i ≤ k} from Nat.zero_le k) (show i - 1 ∈ {i | i ≤ k} by
        change i - 1 ≤ k; omega) (Nat.zero_le _)
    rw [H.base.t_zero] at h
    exact h
  have hnode : ContinuousOn (T.node i) (Icc (T.pl.tIn i) t) := fun u hu ↦
    (hnk.nodes i hik u hu (h0.trans hu.1)).continuousWithinAt
  have hrad : Continuous (fun x : R2 ↦ g.rad x) := by
    change Continuous fun x : R2 ↦ Ring3D.rr g.r₀ x
    unfold Ring3D.rr
    exact continuous_const.add (EuclideanSpace.proj (1 : Fin 2)).continuous
  change ContinuousOn (fun u ↦ g.rad (T.node i u) / g.rad (T.node i (T.pl.tIn i)))
      (Icc (T.pl.tIn i) t)
  exact (hrad.comp_continuousOn hnode).div_const _

/-- The flow of a strain field close to a class-M gradient grows at most by the integrated vortex
strengths and error. -/
theorem norm_flow_le_of_classMGradient_approx
    (A : ℝ → (R2 →L[ℝ] R2)) (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (ζ : ℝ → R2) (s₀ s₁ : ℝ)
    (hset : Tower.StrainSetting A Φ ζ s₀ s₁)
    (γ w : ℝ)
    (hG : ∀ s ∈ Icc s₀ s₁, ∀ u ∈ Icc s₀ s₁, ‖ζ u‖ ≤ γ * ‖ζ s‖)
    (hW : ∀ s ∈ Icc s₀ s₁, ∀ u ∈ Icc s₀ s₁, ∀ τ ∈ Icc s u, ‖ζ s‖ * ‖ζ u‖ ≤ w * ‖ζ τ‖ ^ 2)
    (m : ℕ) (ψd : ℝ → ℝ) (a : ℕ → ℝ → ℝ) (v : ℕ → ℝ → R2)
    (ha : ∀ i < m, ContinuousOn (a i) (Icc s₀ s₁)) (hv : ∀ i < m, ∀ u ∈ Icc s₀ s₁, v i u ≠ 0)
    (η : ℝ → ℝ) (hηc : ContinuousOn η (Icc s₀ s₁))
    (hDM : ∀ u ∈ Icc s₀ s₁, ‖A u - Tower.classMGradient (ψd u) (fun i ↦ a i u)
      (fun i ↦ Tower.unitVec (v i u)) m‖ ≤ η u) :
    ∀ s ∈ Icc s₀ s₁, ∀ u ∈ Icc s₀ s₁, s ≤ u →
      ‖Φ u s‖ ≤ γ + w * ((∫ τ in s..u, ∑ i ∈ Finset.range m, |a i τ|) + 2 * ∫ τ in s..u, η τ) ∧
      ‖Φ s u‖ ≤ γ + w * ((∫ τ in s..u, ∑ i ∈ Finset.range m, |a i τ|) + 2 * ∫ τ in s..u, η τ) := by
  intro s hs u hu hsu
  set J := Icc s₀ s₁
  have hζs : 0 < ‖ζ s‖ := norm_pos_iff.mpr (hset.ne s hs)
  have hζu : 0 < ‖ζ u‖ := norm_pos_iff.mpr (hset.ne u hu)
  have hw0 : 0 ≤ w := by
    have h1 := hW s hs u hu s ⟨le_rfl, hsu⟩
    have h2 : 0 < ‖ζ s‖ * ‖ζ u‖ := mul_pos hζs hζu
    nlinarith [sq_nonneg ‖ζ s‖]
  obtain ⟨h1, h2⟩ := Tower.norm_flow_le A (Φ) ζ s₀ s₁ hset s hs u hu hsu
  have hGle : max (Tower.stretchG ζ s u) (Tower.stretchG ζ s u)⁻¹ ≤ γ := by
    unfold Tower.stretchG
    rw [inv_div]
    exact max_le ((div_le_iff₀ hζs).mpr (hG s hs u hu)) ((div_le_iff₀ hζu).mpr (hG u hu s hs))
  have hsub : Icc s u ⊆ J := Icc_subset_Icc hs.1 hu.2
  have hζc : ContinuousOn ζ J := fun τ hτ ↦ (hset.dual τ hτ).continuousWithinAt
  have hS : ∀ τ ∈ J, |Tower.symPart (A τ) (Tower.unitVec (ζ τ))
      (Layer.perp (Tower.unitVec (ζ τ)))| ≤
      (1 / 2) * (∑ i ∈ Finset.range m, |a i τ|) + η τ := by
    intro τ hτ
    set C := Tower.classMGradient (ψd τ) (fun i ↦ a i τ) (fun i ↦ Tower.unitVec (v i τ)) m
      with hC
    have hw1 : ‖Tower.unitVec (ζ τ)‖ = 1 := Tower.frame2D_facts_aux_unit_norm _ (hset.ne τ hτ)
    have hdec : A τ = C + (A τ - C) := by abel
    have hCb := Tower.strain_rate_sym (ψd τ) (fun i ↦ a i τ) (fun i ↦ Tower.unitVec (v i τ)) m
      (fun i hi ↦ Tower.frame2D_facts_aux_unit_norm _ (hv i hi τ hτ)) (Tower.unitVec (ζ τ)) hw1
    have hEb : |Tower.symPart (A τ - C) (Tower.unitVec (ζ τ)) (Layer.perp (Tower.unitVec (ζ τ)))| ≤
        η τ := by
      have hn := hDM τ hτ
      rw [← hC] at hn
      unfold Tower.symPart
      have hp : ‖Layer.perp (Tower.unitVec (ζ τ))‖ = 1 := by
        rw [Tower.frame2D_facts_aux_norm_perp, hw1]
      have e1 : |inner ℝ ((A τ - C) (Tower.unitVec (ζ τ))) (Layer.perp (Tower.unitVec (ζ τ)))| ≤
          η τ := by
        calc |inner ℝ ((A τ - C) (Tower.unitVec (ζ τ))) (Layer.perp (Tower.unitVec (ζ τ)))|
            ≤ ‖(A τ - C) (Tower.unitVec (ζ τ))‖ * ‖Layer.perp (Tower.unitVec (ζ τ))‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (‖A τ - C‖ * ‖Tower.unitVec (ζ τ)‖) * ‖Layer.perp (Tower.unitVec (ζ τ))‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ η τ := by rw [hw1, hp, mul_one, mul_one]; exact hn
      have e2 : |inner ℝ (Tower.unitVec (ζ τ)) ((A τ - C) (Layer.perp (Tower.unitVec (ζ τ))))| ≤
          η τ := by
        calc |inner ℝ (Tower.unitVec (ζ τ)) ((A τ - C) (Layer.perp (Tower.unitVec (ζ τ))))|
            ≤ ‖Tower.unitVec (ζ τ)‖ * ‖(A τ - C) (Layer.perp (Tower.unitVec (ζ τ)))‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖Tower.unitVec (ζ τ)‖ * (‖A τ - C‖ * ‖Layer.perp (Tower.unitVec (ζ τ))‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ η τ := by rw [hw1, hp, one_mul, mul_one]; exact hn
      rw [abs_div, abs_two]
      have :=
        abs_add_le (inner ℝ ((A τ - C) (Tower.unitVec (ζ τ))) (Layer.perp (Tower.unitVec (ζ τ))))
        (inner ℝ (Tower.unitVec (ζ τ)) ((A τ - C) (Layer.perp (Tower.unitVec (ζ τ)))))
      linarith
    calc |Tower.symPart (A τ) (Tower.unitVec (ζ τ)) (Layer.perp (Tower.unitVec (ζ τ)))|
        = |Tower.symPart C (Tower.unitVec (ζ τ)) (Layer.perp (Tower.unitVec (ζ τ))) +
            Tower.symPart (A τ - C) (Tower.unitVec (ζ τ)) (Layer.perp (Tower.unitVec (ζ τ)))| := by
          conv_lhs => rw [hdec]
          rw [Tower.strain_rate_sym_add_aux]
      _ ≤ |Tower.symPart C (Tower.unitVec (ζ τ)) (Layer.perp (Tower.unitVec (ζ τ)))| +
            |Tower.symPart (A τ - C) (Tower.unitVec (ζ τ)) (Layer.perp (Tower.unitVec (ζ τ)))| :=
              abs_add_le _ _
      _ ≤ (1 / 2) * (∑ i ∈ Finset.range m, |a i τ|) + η τ := add_le_add hCb hEb
  have hFc := Tower.continuousOn_strainK_integrand A ζ J hset.cont hζc hset.ne
  have hFi : IntervalIntegrable
      (fun τ ↦ Tower.symPart (A τ) (Tower.unitVec (ζ τ))
        (Layer.perp (Tower.unitVec (ζ τ))) / ‖ζ τ‖ ^ 2)
      MeasureTheory.volume s u := by
    apply (hFc.mono _).intervalIntegrable
    rw [uIcc_of_le hsu]
    exact hsub
  have hBc : ContinuousOn (fun τ ↦
      2 * w * ((1 / 2) * (∑ i ∈ Finset.range m, |a i τ|) + η τ)) J := by
    apply continuousOn_const.mul
    apply ContinuousOn.add _ hηc
    apply continuousOn_const.mul
    exact continuousOn_finsetSum (Finset.range m)
      (fun i hi ↦ continuous_abs.comp_continuousOn (ha i (Finset.mem_range.mp hi)))
  have hBi : IntervalIntegrable
      (fun τ ↦ 2 * w * ((1 / 2) * (∑ i ∈ Finset.range m, |a i τ|) + η τ))
      MeasureTheory.volume s u := by
    apply (hBc.mono _).intervalIntegrable
    rw [uIcc_of_le hsu]
    exact hsub
  have hpt : ∀ τ ∈ Icc s u,
      2 * ‖ζ s‖ * ‖ζ u‖ * |Tower.symPart (A τ) (Tower.unitVec (ζ τ))
        (Layer.perp (Tower.unitVec (ζ τ))) / ‖ζ τ‖ ^ 2| ≤
        2 * w * ((1 / 2) * (∑ i ∈ Finset.range m, |a i τ|) + η τ) := by
    intro τ hτ
    have hτJ : τ ∈ J := hsub hτ
    have hζτ : 0 < ‖ζ τ‖ := norm_pos_iff.mpr (hset.ne τ hτJ)
    have hwt : ‖ζ s‖ * ‖ζ u‖ / ‖ζ τ‖ ^ 2 ≤ w := by
      rw [div_le_iff₀ (by positivity)]
      exact hW s hs u hu τ hτ
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖ζ τ‖ ^ 2)]
    calc 2 * ‖ζ s‖ * ‖ζ u‖ * (|Tower.symPart (A τ) (Tower.unitVec (ζ τ))
        (Layer.perp (Tower.unitVec (ζ τ)))| / ‖ζ τ‖ ^ 2)
        = 2 * (‖ζ s‖ * ‖ζ u‖ / ‖ζ τ‖ ^ 2) *
            |Tower.symPart (A τ) (Tower.unitVec (ζ τ))
                (Layer.perp (Tower.unitVec (ζ τ)))| := by ring
      _ ≤ 2 * w * ((1 / 2) * (∑ i ∈ Finset.range m, |a i τ|) + η τ) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hwt (by norm_num)) (hS τ hτJ) (abs_nonneg _)
          positivity
  have hK : |Tower.strainK A ζ s u| ≤
      w * ((∫ τ in s..u, ∑ i ∈ Finset.range m, |a i τ|) + 2 * ∫ τ in s..u, η τ) := by
    unfold Tower.strainK
    have hsum_i : IntervalIntegrable (fun τ ↦ ∑ i ∈ Finset.range m, |a i τ|)
        MeasureTheory.volume s u := by
      apply ((continuousOn_finsetSum (Finset.range m)
        (fun i hi ↦ continuous_abs.comp_continuousOn (ha i (Finset.mem_range.mp hi)))).mono
          _).intervalIntegrable
      rw [uIcc_of_le hsu]
      exact hsub
    have hη_i : IntervalIntegrable η MeasureTheory.volume s u := by
      apply (hηc.mono _).intervalIntegrable
      rw [uIcc_of_le hsu]
      exact hsub
    calc |(-2) * ‖ζ s‖ * ‖ζ u‖ *
          ∫ τ in s..u, Tower.symPart (A τ) (Tower.unitVec (ζ τ))
            (Layer.perp (Tower.unitVec (ζ τ))) / ‖ζ τ‖ ^ 2|
        = 2 * ‖ζ s‖ * ‖ζ u‖ *
          |∫ τ in s..u, Tower.symPart (A τ) (Tower.unitVec (ζ τ))
            (Layer.perp (Tower.unitVec (ζ τ))) /
            ‖ζ τ‖ ^ 2| := by
          norm_num
      _ ≤ 2 * ‖ζ s‖ * ‖ζ u‖ *
          ∫ τ in s..u, |Tower.symPart (A τ) (Tower.unitVec (ζ τ))
            (Layer.perp (Tower.unitVec (ζ τ))) / ‖ζ τ‖ ^ 2| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hsu)
            (by positivity)
      _ = ∫ τ in s..u, 2 * ‖ζ s‖ * ‖ζ u‖ *
          |Tower.symPart (A τ) (Tower.unitVec (ζ τ)) (Layer.perp (Tower.unitVec (ζ τ))) /
              ‖ζ τ‖ ^ 2| := by
          norm_num
      _ ≤ ∫ τ in s..u, 2 * w * ((1 / 2) * (∑ i ∈ Finset.range m, |a i τ|) + η τ) :=
          intervalIntegral.integral_mono_on hsu (hFi.abs.const_mul _) hBi hpt
      _ = w * ((∫ τ in s..u, ∑ i ∈ Finset.range m, |a i τ|) + 2 * ∫ τ in s..u, η τ) := by
          rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_add (hsum_i.const_mul _) hη_i,
            intervalIntegral.integral_const_mul]
          ring
  constructor
  · linarith
  · linarith

/-- Two-time flow bound for a gradient field `B` within `η` of the class-M gradient of the tower:
the propagator and its inverse are at most `γ + w (e^(10⁻⁷) strain + 2 ∫ η)`. -/
theorem RInputsRing.angles_aux_H2addHat4 {κ : ℝ} {Pr : Layer.Profiles}
    (T : BoussinesqBlowup.Tower.TowerData κ Pr)
    (m : ℕ) (τ' : ℝ)
    (B : ℝ → (R2 →L[ℝ] R2)) (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (ζ : ℝ → R2)
    (hset : Tower.StrainSetting B Φ ζ (T.tIn m) τ')
    (γ w : ℝ)
    (hG : ∀ s ∈ Icc (T.tIn m) τ', ∀ u ∈ Icc (T.tIn m) τ', ‖ζ u‖ ≤ γ * ‖ζ s‖)
    (hW : ∀ s ∈ Icc (T.tIn m) τ', ∀ u ∈ Icc (T.tIn m) τ', ∀ τ ∈ Icc s u,
      ‖ζ s‖ * ‖ζ u‖ ≤ w * ‖ζ τ‖ ^ 2)
    (η : ℝ → ℝ) (hηc : ContinuousOn η (Icc (T.tIn m) τ'))
    (c : ℕ → ℝ → ℝ) (hc : ∀ i < m, ∀ u ∈ Icc (T.tIn m) τ', Real.exp (-1e-7) ≤ c i u ∧
      c i u ≤ Real.exp 1e-7)
    (hcc : ∀ i < m, ContinuousOn (c i) (Icc (T.tIn m) τ'))
    (hDM : ∀ u ∈ Icc (T.tIn m) τ',
      ‖B u - Tower.classMGradient (deriv T.ψ u) (fun i ↦ c i u * T.Omega i u) (fun i ↦
        Tower.unitVec (T.xi i u)) m‖ ≤ η u)
    (hxi : ∀ i < m, ∀ u ∈ Icc (T.tIn m) τ', T.xi i u ≠ 0)
    (hΩc : ∀ i < m, ContinuousOn (T.Omega i) (Icc (T.tIn m) τ')) :
    ∀ s ∈ Icc (T.tIn m) τ', ∀ u ∈ Icc (T.tIn m) τ', s ≤ u →
      ‖Φ u s‖ ≤ γ + w * (Real.exp 1e-7 * T.strain m s u + 2 * ∫ τ in s..u, η τ) ∧
      ‖Φ s u‖ ≤ γ + w * (Real.exp 1e-7 * T.strain m s u + 2 * ∫ τ in s..u, η τ) := by
  intro s hs u hu hsu
  have hsub : uIcc s u ⊆ Icc (T.tIn m) τ' := by rw [uIcc_of_le hsu]; exact Icc_subset_Icc hs.1 hu.2
  have hw0 : 0 ≤ w := by
    have h1 := hW s hs u hu s ⟨le_rfl, hsu⟩
    have h2 : 0 < ‖ζ s‖ * ‖ζ u‖ :=
      mul_pos (norm_pos_iff.mpr (hset.ne s hs)) (norm_pos_iff.mpr (hset.ne u hu))
    nlinarith [sq_nonneg ‖ζ s‖]
  have hcΩ : ∀ i < m, ContinuousOn (fun u ↦ c i u * T.Omega i u) (Icc (T.tIn m) τ') :=
    fun i hi ↦ (hcc i hi).mul (hΩc i hi)
  have hle : (∫ τ in s..u, ∑ i ∈ Finset.range m, |c i τ * T.Omega i τ|) ≤
      Real.exp 1e-7 * T.strain m s u := by
    unfold Tower.TowerData.strain
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hsu
      (((continuousOn_finsetSum (Finset.range m) fun i hi ↦
        continuous_abs.comp_continuousOn (hcΩ i (Finset.mem_range.mp hi))).mono
          hsub).intervalIntegrable)
      ((((continuousOn_finsetSum (Finset.range m) fun i hi ↦
        continuous_abs.comp_continuousOn (hΩc i (Finset.mem_range.mp hi))).mono
          hsub).intervalIntegrable).const_mul _)
      fun τ hτ ↦ ?_
    have hτ' : τ ∈ Icc (T.tIn m) τ' := Icc_subset_Icc hs.1 hu.2 hτ
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    have hcp : 0 < c i τ := lt_of_lt_of_le (Real.exp_pos _) (hc i hi' τ hτ').1
    rw [abs_mul, abs_of_pos hcp]
    exact mul_le_mul_of_nonneg_right (hc i hi' τ hτ').2 (abs_nonneg _)
  obtain ⟨h1, h2⟩ := norm_flow_le_of_classMGradient_approx B Φ ζ (T.tIn m) τ' hset γ w hG
      hW m (deriv T.ψ)
    (fun i u ↦ c i u * T.Omega i u) T.xi hcΩ hxi η hηc hDM s hs u hu hsu
  have hw' := mul_le_mul_of_nonneg_left hle hw0
  constructor
  · linarith
  · linarith

/-- Angle facts during stage `m + 1`: wave vectors nonzero, angles in `(0, π)`, differences of
angles are sums of gaps, gaps in `(0, 0.312 ψ₀]`, and shears in `[0, 2.467 σ_S2]`. -/
theorem RInputsRing.angles_aux_facts {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm : m + 1 ≤ k) :
    ∀ s ∈ Ico (T.pl.t (m + 1)) t,
      (∀ i, i ≤ m + 1 → T.pl.xiN i s ≠ 0 ∧ T.pl.phiAng i s ∈ Ioo 0 Real.pi) ∧
      (∀ i j, i ≤ j → j ≤ m + 1 → T.pl.phiAng i s - T.pl.phiAng j s =
        ∑ l ∈ Finset.Ico i j, T.pl.delta l s) ∧
      (∀ j, j ≤ m → 0 < T.pl.delta j s ∧ T.pl.delta j s ≤ 0.312 * T.pl.psi0 (j + 1)) ∧
      (∀ i, i ≤ m → 0 ≤ T.pl.Omega i s ∧ T.pl.Omega i s ≤ 2.467 * T.pl.sigmaS2 i) := by
  intro s hs
  obtain ⟨_, hle, _, _⟩ := (RInputsRing.prelim_aux_times H)
  obtain ⟨hψ, -, -, -, -⟩ := H.prelim
  obtain ⟨hidx, hσ, hwin, hfanP⟩ := H.past
  rcases lt_or_ge s (T.pl.t k) with hsk | hsk
  · obtain ⟨j, hmj, hjk, hsj⟩ := hidx (m + 1) s hm ⟨hs.1, hsk⟩
    obtain ⟨hnz, -, hbook, -⟩ := hfanP j hjk s hsj
    have hsk' : s ≤ T.pl.t k := hsk.le
    refine ⟨fun i hi ↦ ⟨(hnz i (by omega)).1, (hbook i (by omega)).1⟩, fun i i' hii' hi' ↦ ?_,
      fun l hl ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨-, hφi, hτi⟩ := hbook i (by omega)
      obtain ⟨-, hφi', hτi'⟩ := hbook i' (by omega)
      have e3 := Finset.sum_Ico_consecutive (fun l ↦ T.pl.delta l s) hii' (show i' ≤ j by omega)
      linarith
    · have hsl : s ∈ Icc (T.pl.t (l + 1))
          (T.pl.t k) := ⟨(hle (l + 1) (m + 1) (by omega) hm).trans hs.1, hsk'⟩
      obtain ⟨-, -, -, -, hlo, hhi⟩ := hwin l (by omega) s hsl
      have := (hψ (l + 1) (by omega) (by omega)).1
      exact ⟨by nlinarith, by nlinarith⟩
    · have hsi : s ∈ Icc (T.pl.t (i + 1))
          (T.pl.t k) := ⟨(hle (i + 1) (m + 1) (by omega) hm).trans hs.1, hsk'⟩
      obtain ⟨hclo, hchi, hΩpos, -, -, -⟩ := hwin i (by omega) s hsi
      obtain ⟨-, hσpos⟩ := hσ i (by omega)
      have hΩeq : T.pl.Omega i s = T.pl.clock i s * T.pl.sigmaS2 i := by
        unfold Tower.TowerData.clock; field_simp
      refine ⟨hΩpos.le, ?_⟩
      rw [hΩeq]; nlinarith
  · have hsI : s ∈ Ico (T.pl.t k) t := ⟨hsk, hs.2⟩
    obtain ⟨-, hfan⟩ := H.fan
    obtain ⟨hnz, -, -, hbook, -⟩ := hfan s hsI
    refine ⟨fun i hi ↦ ⟨(hnz i (by omega)).1, (hbook i (by omega)).1⟩, fun i i' hii' hi' ↦ ?_,
      fun l hl ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨-, hφi, hτi⟩ := hbook i (by omega)
      obtain ⟨-, hφi', hτi'⟩ := hbook i' (by omega)
      have e3 := Finset.sum_Ico_consecutive (fun l ↦ T.pl.delta l s) hii' (show i' ≤ k by omega)
      linarith
    · obtain ⟨-, -, -, -, hδ⟩ := (RInputsRing.prelim_aux_carried H) s hsI l (by omega)
      have := (hψ (l + 1) (by omega) (by omega)).1
      exact ⟨by nlinarith [hδ.1], hδ.2⟩
    · obtain ⟨-, -, -, hclock, -⟩ := (RInputsRing.prelim_aux_carried H) s hsI i (by omega)
      obtain ⟨-, hσpos⟩ := hσ i (by omega)
      have hΩeq : T.pl.Omega i s = T.pl.clock i s * T.pl.sigmaS2 i := by
        unfold Tower.TowerData.clock; field_simp
      rw [hΩeq]
      exact ⟨by nlinarith [hclock.1], by nlinarith [hclock.2]⟩

set_option maxHeartbeats 800000 in
-- 248328 heartbeats: 32 `omega`, 14 `linarith`, 3 `nlinarith`; 223-line proof, 29-line statement
/-- Two-sided bound on the rate of the gap `δ_m`, from the shears of the older layers, the site
errors, the jet tolerances and the node offsets. -/
theorem RInputsRing.angles_aux_rate {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hεR : 0 ≤ T.epsJRing Cε 0 ∧ T.epsJRing Cε 0 ≤ 1e-10 ∧
      T.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T₀.pl.psi0Sched 1) ^ 2) (m :
        ℕ) (hm : m + 1 ≤ k) :
    ∀ s ∈ Ioo (T.pl.t (m + 1)) t, ∃ r : ℝ, HasDerivAt (T.pl.delta m) r s ∧
      r ≤ 2 * (1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m * T.pl.sigmaFlat (m - 1) +
        ((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
          T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β))) *
        T.pl.delta m s +
        (T.epsJRing Cε m * T.pl.sigmaFlat m +
          2 * ((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
            T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β))) ∧
      -((Real.exp 1e-7 * (2 * (∑ i ∈ Finset.range m,
        2.4343 * T.pl.sigmaFlat i * (0.3124 * T.pl.psi0 (i + 1))) +
            2.4343 * T.pl.sigmaFlat m * (0.312 * T.pl.psi0 (m + 1))) +
            2 * (1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m * T.pl.sigmaFlat (m - 1) +
              ((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
                T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β)))) *
              T.pl.delta m s) -
          (T.epsJRing Cε m * T.pl.sigmaFlat m +
            2 *
            ((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
              T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β))) ≤ r := by
  intro s hs
  have hSR := H.state.1
  obtain ⟨_, hle, _, hlt⟩ := (RInputsRing.prelim_aux_times H)
  obtain ⟨hψ, -, -, _, -⟩ := H.prelim
  have hsI : s ∈ Ico (T.pl.t (m + 1)) t := ⟨hs.1.le, hs.2⟩
  have hst : s ≤ t := hs.2.le
  have ht0 : T.pl.t 0 = 0 := hSR.t_zero
  have htin : ∀ j, j ≤ k → T.pl.tIn j ≤ T.pl.t (m + 1) → T.pl.tIn j < s :=
    fun j _ hj ↦ lt_of_le_of_lt hj hs.1
  obtain ⟨hφ, hdiff, hδ, -⟩ := (RInputsRing.angles_aux_facts H) m hm s hsI
  obtain ⟨-, -, hang⟩ := (RInputsRing.orr_aux_angles H) (m + 1) hm s hsI
  have hdm : T.pl.phiAng m s - T.pl.phiAng (m + 1) s = T.pl.delta m s := by cas
  obtain ⟨hδpos, hδle⟩ := hδ m le_rfl
  obtain ⟨OFFm, hOFFm⟩ : ∃ X : ℝ, X =
      ((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
        T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β)) := ⟨_, rfl⟩
  rw [← hOFFm]
  have hOFF0 : ∀ j, 0 ≤ T.gaugeL Cg j ^ 2 * T.pl.N j ^ (-2 + 2 * (T.pl.P j).β) := fun j ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg
      (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl j).le _)
  have hOFFg :
      0 ≤ (if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) := by
    grind
  have hOFFm0 : 0 ≤ OFFm := by rw [hOFFm]; exact add_nonneg hOFFg (hOFF0 (m + 1))
  have h0s : 0 < s := by
    have := hlt 0 (m + 1) (by omega) hm; rw [ht0] at this; linarith [hs.1]
  have hnode : ∀ j, 1 ≤ j → j ≤ m + 1 → ∃ Bj : R2 →L[ℝ] R2,
      HasDerivWithinAt (T.pl.xiN j) (-(ContinuousLinearMap.adjoint Bj (T.pl.xiN j s)))
        (Ioo (T.pl.t (m + 1)) t) s ∧
      ‖Bj - T.pl.Dlt j s‖ ≤ T.gaugeL Cg j ^ 2 * T.pl.N j ^ (-2 + 2 * (T.pl.P j).β) := by
    intro j hj1 hj
    obtain ⟨htr, -, -⟩ := RInputsRing.angles_aux_xiN_transport4 H j hj1 (by omega)
    have htinj : T.pl.tIn j < s := by
      change T.pl.t (j - 1) < s
      exact lt_of_le_of_lt (hle (j - 1) (m + 1) (by omega) hm) hs.1
    have hd := (htr s ⟨htinj.le, hst⟩).hasDerivAt (Icc_mem_nhds htinj hs.2)
    obtain ⟨E, hE, hEn⟩ := K0f'_nbg_D_eq_Dlt T j s s htinj.le le_rfl (H.steerJet s ⟨h0s.le, hst⟩)
      (fun i hi ↦ (H.jets i (by omega) s ⟨(hle i (m + 1) (by omega) hm).trans hs.1.le, hst⟩).diffu)
      (T.gaugeL Cg j) (fun x hx ↦ ((H.hess j hj1 (by omega) s ⟨htinj.le, hst⟩) x hx).2)
    refine ⟨(T.nbg j s).D s, hd.hasDerivWithinAt, ?_⟩
    rw [hE, add_sub_cancel_left]
    have hoff := H.nodeOff j hj1 (by omega) s ⟨htinj.le, hst⟩
    by_cases hP : 0 ≤ T.gaugeL Cg j
    · calc ‖E‖ ≤ T.gaugeL Cg j * ‖T.nodeRel j s‖ := hEn
        _ ≤ T.gaugeL Cg j * (T.pl.N j ^ (-2 + 2 * (T.pl.P j).β) * T.gaugeL Cg j) :=
          mul_le_mul_of_nonneg_left hoff hP
        _ = T.gaugeL Cg j ^ 2 * T.pl.N j ^ (-2 + 2 * (T.pl.P j).β) := by ring
    · have h0 : ‖E‖ ≤ 0 :=
        hEn.trans (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.1 hP)) (norm_nonneg _))
      exact h0.trans (hOFF0 j)
  have htrans : ∀ j, (j = m ∨ j = m + 1) → ∃ Bj : R2 →L[ℝ] R2,
      HasDerivWithinAt (T.pl.xiN j) (-(ContinuousLinearMap.adjoint Bj (T.pl.xiN j s)))
        (Ioo (T.pl.t (m + 1)) t) s ∧
      ‖Bj - T.pl.Dlt j s‖ ≤ OFFm := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      obtain ⟨-, -, -, -, ⟨hcd, -, -⟩, -⟩ := RInputsRing.angles_aux_pins H
      have hψd : DifferentiableAt ℝ T.pl.ψ s :=
        (hcd.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds h0s hs.2)
      obtain ⟨hder, hadj, -⟩ :=
        TowerEstimates.TowerData.xiN_base_hasDeriv T.pl
            (hψd.hasDerivAt.hasDerivWithinAt (s := Ioo (T.pl.t (m + 1)) t))
      have hU0 : T.pl.Ult 0 s = T.pl.uSt s := by funext x; simp [Tower.TowerData.Ult]
      have hDlt0 : T.pl.Dlt 0 s = fderiv ℝ (T.pl.Ult 0 s) 0 := by
        have h : T.pl.Dlt 0 s = fderiv ℝ (fun x ↦ T.pl.Ult 0 (min s s) x) 0 := rfl
        rw [h, min_self]
      have hD0 : T.pl.Dlt 0 s = deriv T.pl.ψ s • Tower.Jop := by
        rw [hDlt0, hU0]; exact TowerEstimates.TowerData.steering_site_gradient T.pl s
      refine ⟨T.pl.Dlt 0 s, ?_, by rw [sub_self, norm_zero]; exact hOFFm0⟩
      refine hder.congr_deriv ?_
      rw [hadj, hD0]
    · obtain ⟨Bj, hBj, hn⟩ := hnode j hj1 (by omega)
      refine ⟨Bj, hBj, hn.trans ?_⟩
      rcases hj with rfl | rfl
      · rw [hOFFm, ite_eq_right (by omega)]; linarith [hOFF0 (j + 1)]
      · rw [hOFFm]; linarith [hOFFg]
  obtain ⟨Bm, hξm, hBm⟩ := htrans m (Or.inl rfl)
  obtain ⟨Bm1, hξm1, hBm1⟩ := htrans (m + 1) (Or.inr rfl)
  have hsplit : T.pl.Dlt (m + 1) s = T.pl.Dlt m s + fderiv ℝ (T.pl.uL m s) 0 := by
    have hD : ∀ n, T.pl.Dlt n s = fderiv ℝ (T.pl.Ult n s) 0 := fun n ↦ by
      have h : T.pl.Dlt n s = fderiv ℝ (fun x ↦ T.pl.Ult n (min s s) x) 0 := rfl
      rw [h, min_self]
    have hev : T.pl.uSt s =ᶠ[nhds 0] ⇑((deriv T.pl.ψ s) • Tower.Jop) := by
      filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
      rw [smul_apply, Tower.TowerData.uSt,
        TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
    have hdst : DifferentiableAt ℝ (T.pl.uSt s) 0 :=
      (((deriv T.pl.ψ s) • Tower.Jop).differentiableAt).congr_of_eventuallyEq hev
    have hdU : DifferentiableAt ℝ (T.pl.Ult m s) 0 := by
      have e : T.pl.Ult m s = fun x ↦ T.pl.uSt s x + ∑ i ∈ Finset.range m, T.pl.uL i s x := rfl
      rw [e]
      have hdi : ∀ i ∈ Finset.range m, DifferentiableAt ℝ (fun x ↦ T.pl.uL i s x) 0 := by
        intro i hi
        have him := Finset.mem_range.1 hi
        exact (H.jets i (by omega) s ⟨(hle i (m + 1) (by omega) hm).trans hs.1.le, hst⟩).diffu
      exact hdst.add (DifferentiableAt.fun_sum hdi)
    have hdu : DifferentiableAt ℝ (T.pl.uL m s) 0 :=
      (H.jets m (by omega) s ⟨(hle m (m + 1) (by omega) hm).trans hs.1.le, hst⟩).diffu
    have hU : T.pl.Ult (m + 1) s = fun x ↦ T.pl.Ult m s x + T.pl.uL m s x := by
      funext x; simp only [Tower.TowerData.Ult, Finset.sum_range_succ]; abel
    rw [hD, hD, hU]
    exact fderiv_add hdU hdu
  have hjets : ∀ i ≤ m, SiteJetBoundsRing T (T.epsJRing Cε) i s := fun i hi ↦
    H.jets i (by omega) s ⟨(hle i (m + 1) (by omega) hm).trans hs.1.le, hst⟩
  have heps : ∀ i ≤ m, 0 ≤ T.epsJRing Cε i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h1
    · rw [h0]; exact hεR.1
    · rw [K0i_epsJRing_succ T Cε i (by omega)]; exact (H.abs.2.1 i (by omega)).1
  clear hεR
  obtain ⟨-, hσmono, -⟩ := RInputsRing.angles_aux_aflat_chain H
  have hσ : ∀ i < m, T.pl.sigmaFlat i ≤ T.pl.sigmaFlat (m - 1) :=
    fun i hi ↦ hσmono i (m - 1) (by omega) (by omega)
  have hord : T.pl.phiAng (m + 1) s ≤ T.pl.phiAng m s ∧
      ∀ i < m, T.pl.phiAng m s ≤ T.pl.phiAng i s ∧ T.pl.phiAng i s - T.pl.phiAng (m + 1) s ≤
        Real.pi / 2 := by
    refine ⟨by linarith, fun i hi ↦ ⟨?_, ?_⟩⟩
    · rw [← sub_nonneg, hdiff i m hi.le (by omega)]
      exact Finset.sum_nonneg fun l hl ↦ (hδ l (by have := (Finset.mem_Ico.1 hl).2; omega)).1.le
    · have h1 := (hang i (by omega)).2.2.2
      have h2 := (hψ (i + 1) (by omega) (by omega)).2
      nlinarith [Real.pi_gt_three]
  have hΩ : ∀ i ≤ m, 0 ≤ T.pl.Omega i s := fun i hi ↦
    ((RInputsRing.orr_aux_Omega H) i (by omega) s
      ⟨(hle (i + 1) (m + 1) (by omega) hm).trans hs.1.le, hs.2⟩).1.le
  obtain ⟨r, M, Cc, O, Er, cw, hcw, hder, hrMCO, hMdef, hM0, hC, hO, hEr⟩ :=
    RInputsRing.angles_aux_K12B4 T m (T.epsJRing Cε)
    Bm Bm1 OFFm hBm hBm1 hξm hξm1 hsplit hjets heps hσ hφ hord hΩ
  have hEabs := abs_le.1 hEr
  have hexp7 : (1 : ℝ) ≤ Real.exp 1e-7 := Real.one_le_exp (by norm_num)
  have hcpos : ∀ i, i ≤ m → 0 < cw i := fun i hi ↦ lt_of_lt_of_le (Real.exp_pos _) (hcw i hi).1
  have hderAt : HasDerivAt (T.pl.delta m) r s := hder.hasDerivAt (Ioo_mem_nhds hs.1 hs.2)
  rw [hdm] at hC
  have hCabs := abs_le.1 hC
  have hOabs := abs_le.1 hO
  refine ⟨r, hderAt, by linarith [hEabs.2, hCabs.2, hOabs.2], ?_⟩
  have hd0 : 0 ≤ T.pl.delta m s := hδpos.le
  have hterm : ∀ i ∈ Finset.range m,
      -(Real.exp 1e-7 * (2 * (2.4343 * T.pl.sigmaFlat i * (0.3124 * T.pl.psi0 (i + 1)))) *
        T.pl.delta m s) ≤
        (cw i * T.pl.Omega i s) * (Real.sin (T.pl.phiAng i s - T.pl.phiAng m s) ^ 2 -
          Real.sin (T.pl.phiAng i s - T.pl.phiAng (m + 1) s) ^ 2) := by
    intro i hi
    have him : i < m := Finset.mem_range.1 hi
    have hx : 0 ≤ T.pl.phiAng i s - T.pl.phiAng m s := by linarith [(hord.2 i him).1]
    have hxd : T.pl.phiAng i s - T.pl.phiAng m s + T.pl.delta m s ≤ Real.pi / 2 := by
      linarith [(hord.2 i him).2]
    have e : T.pl.phiAng i s - T.pl.phiAng (m + 1) s = (T.pl.phiAng i s - T.pl.phiAng m s) +
        T.pl.delta m s := by linarith
    obtain ⟨htrig, -⟩ := BoussinesqBlowup.TowerEstimates.TowerData.RInputs.angles_aux_trig
        (T.pl.phiAng i s - T.pl.phiAng m s) (T.pl.delta m s) hx hd0 hxd
    rw [e]
    have hΩi := (RInputsRing.orr_aux_Omega H) i (by omega) s
        ⟨(hle (i + 1) (m + 1) (by omega) hm).trans hs.1.le, hs.2⟩
    have hB : T.pl.phiAng i s - T.pl.phiAng m s + T.pl.delta m s ≤ 0.3124 * T.pl.psi0 (i + 1) := by
      linarith [(hang i (by omega)).2.2.2]
    have hci := hcw i (by omega)
    have hcΩ0 : 0 ≤ cw i * T.pl.Omega i s := (mul_pos (hcpos i (by omega)) hΩi.1).le
    have hcΩ : cw i * T.pl.Omega i s ≤ Real.exp 1e-7 * (2.4343 * T.pl.sigmaFlat i) :=
      mul_le_mul hci.2 hΩi.2 hΩi.1.le (Real.exp_pos _).le
    have h1 : (cw i * T.pl.Omega i s) *
        (Real.sin (T.pl.phiAng i s - T.pl.phiAng m s + T.pl.delta m s) ^ 2 -
        Real.sin (T.pl.phiAng i s - T.pl.phiAng m s) ^ 2) ≤
        (cw i * T.pl.Omega i s) *
          (2 * (T.pl.phiAng i s - T.pl.phiAng m s + T.pl.delta m s) * T.pl.delta m s) :=
      mul_le_mul_of_nonneg_left htrig hcΩ0
    have h2 : (cw i * T.pl.Omega i s) *
        (2 * (T.pl.phiAng i s - T.pl.phiAng m s + T.pl.delta m s) * T.pl.delta m s) ≤
        (Real.exp 1e-7 * (2.4343 * T.pl.sigmaFlat i)) *
          (2 * (0.3124 * T.pl.psi0 (i + 1)) * T.pl.delta m s) :=
      mul_le_mul hcΩ (mul_le_mul_of_nonneg_right (by linarith) hd0)
        (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hd0)
        (mul_nonneg (Real.exp_pos _).le (by linarith [hΩi.1, hΩi.2]))
    nlinarith [h1, h2]
  have hsum := Finset.sum_le_sum hterm
  have e1 : ∑ i ∈ Finset.range m,
      -(Real.exp 1e-7 * (2 * (2.4343 * T.pl.sigmaFlat i * (0.3124 * T.pl.psi0 (i + 1)))) *
        T.pl.delta m s) =
      -(Real.exp 1e-7 * (2 * (∑ i ∈ Finset.range m,
        2.4343 * T.pl.sigmaFlat i * (0.3124 * T.pl.psi0 (i + 1)))) * T.pl.delta m s) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [e1] at hsum
  have hown : (cw m * T.pl.Omega m s) * Real.sin (T.pl.phiAng m s - T.pl.phiAng (m + 1) s) ^ 2 ≤
      Real.exp 1e-7 * (2.4343 * T.pl.sigmaFlat m * (0.312 * T.pl.psi0 (m + 1))) *
        T.pl.delta m s := by
    rw [hdm]
    obtain ⟨-, hsq⟩ := BoussinesqBlowup.TowerEstimates.TowerData.RInputs.angles_aux_trig 0
        (T.pl.delta m s) le_rfl hd0 (by
      have := (hψ (m + 1) (by omega) hm).2; nlinarith [Real.pi_gt_three])
    have hΩm := (RInputsRing.orr_aux_Omega H) m hm s hsI
    have hcm := hcw m le_rfl
    have hcΩ0 : 0 ≤ cw m * T.pl.Omega m s := (mul_pos (hcpos m le_rfl) hΩm.1).le
    have hcΩ : cw m * T.pl.Omega m s ≤ Real.exp 1e-7 * (2.4343 * T.pl.sigmaFlat m) :=
      mul_le_mul hcm.2 hΩm.2 hΩm.1.le (Real.exp_pos _).le
    calc (cw m * T.pl.Omega m s) * Real.sin (T.pl.delta m s) ^ 2 ≤
          (cw m * T.pl.Omega m s) * (T.pl.delta m s * T.pl.delta m s) :=
          mul_le_mul_of_nonneg_left hsq hcΩ0
      _ ≤ (Real.exp 1e-7 * (2.4343 * T.pl.sigmaFlat m)) *
          ((0.312 * T.pl.psi0 (m + 1)) * T.pl.delta m s) :=
          mul_le_mul hcΩ (mul_le_mul_of_nonneg_right hδle hd0) (by positivity)
            (mul_nonneg (Real.exp_pos _).le (by linarith [hΩm.1, hΩm.2]))
      _ = Real.exp 1e-7 * (2.4343 * T.pl.sigmaFlat m * (0.312 * T.pl.psi0 (m + 1))) *
          T.pl.delta m s := by ring
  rw [hMdef] at hrMCO
  clear hnode htrans hξm hξm1 hBm hBm1 hder hderAt hjets heps hσ hφ hord hΩ hterm e1 hcpos
  have hgoal :
      -((Real.exp 1e-7 * (2 * (∑ i ∈ Finset.range m,
        2.4343 * T.pl.sigmaFlat i * (0.3124 * T.pl.psi0 (i + 1))) +
            2.4343 * T.pl.sigmaFlat m * (0.312 * T.pl.psi0 (m + 1))) +
            2 * (1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m * T.pl.sigmaFlat (m - 1) + OFFm)) *
              T.pl.delta m s) -
          (T.epsJRing Cε m * T.pl.sigmaFlat m + 2 * OFFm) =
      -(Real.exp 1e-7 * (2 * (∑ i ∈ Finset.range m,
        2.4343 * T.pl.sigmaFlat i * (0.3124 * T.pl.psi0 (i + 1)))) * T.pl.delta m s) +
      -(Real.exp 1e-7 * (2.4343 * T.pl.sigmaFlat m * (0.312 * T.pl.psi0 (m + 1))) *
        T.pl.delta m s) +
      -(2 * (1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m * T.pl.sigmaFlat (m - 1) + OFFm) *
        T.pl.delta m s) +
      -(T.epsJRing Cε m * T.pl.sigmaFlat m) + -(2 * OFFm) := by ring
  rw [hgoal, hrMCO]
  linarith [hsum, hown, hCabs.1, hOabs.1, hEabs.1]

end Tower
end EulerBlowup.Ring
