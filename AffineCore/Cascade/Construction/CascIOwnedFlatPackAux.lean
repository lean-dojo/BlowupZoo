/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Construction.CascIOwnedVanishAux
import AffineCore.Cascade.Construction.CascIOwnedFlatAux
import AffineCore.Cascade.Construction.CascIOwnedGlueAux

/-!
# Flatness of the summed levels at the planting time and the tube boundary

For the owned-force part of the cascade lemma at the edge of the region where the layer lives: the
summed temperature `Vs` and stream function `Ps`, smooth on the slab, have zero first and second
derivatives at the planting time when they vanish before it (`casc_i_own_p_flatpack_tIn`), and on
the boundary `|a| = ℓ` when they vanish for `|a| > ℓ` (`casc_i_own_p_flatpack_outer`). There the
Laplacian in natural coordinates vanishes too.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.CascIOwnedFlatPackAux

open BoussinesqBlowup AffineCore AffineCore.TwoScale
open AffineCore.Construction.Cascade.CascIOwnedVanishAux
open AffineCore.Construction.Cascade.CascIOwnedFlatAux

/-- The slab `0 < t < T*` is open. -/
private theorem casc_i_own_p_isOpen_slab (Tstar : ℝ) :
    IsOpen {q : ℝ × ℝ × R2 | 0 < q.1 ∧ q.1 < Tstar} :=
  (isOpen_Ioo.preimage continuous_fst : IsOpen {q : ℝ × ℝ × R2 | q.1 ∈ Ioo 0 Tstar})

/-- A function smooth on an open set is differentiable at its points. -/
private theorem casc_i_own_p_differentiableAt {U : Set (ℝ × ℝ × R2)} (hU : IsOpen U)
    {φ : ℝ × ℝ × R2 → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) {z : ℝ × ℝ × R2} (hz : z ∈ U) :
    DifferentiableAt ℝ φ z :=
  ((hφ.differentiableOn (by simp)) z hz).differentiableAt (hU.mem_nhds hz)

/-- A differentiable function with zero derivative has the zero map as derivative. -/
private theorem casc_i_own_p_hasFDerivAt_zero {φ : ℝ × ℝ × R2 → ℝ} {z : ℝ × ℝ × R2}
    (hd : DifferentiableAt ℝ φ z) (h0 : fderiv ℝ φ z = 0) :
    HasFDerivAt φ (0 : ℝ × ℝ × R2 →L[ℝ] ℝ) z := by
  have h := hd.hasFDerivAt
  rwa [h0] at h

/-- The Laplacian in natural coordinates vanishes at a point where all second derivatives do. -/
private theorem casc_i_own_p_DeltaNMAt_eq_zero {Ψ : ℝ × ℝ × R2 → ℝ} {q : ℝ × ℝ × R2}
    (h2 : ∀ u u' : ℝ × ℝ × R2, CascadeClasses.dd u (CascadeClasses.dd u' Ψ) q = 0) (N : ℝ)
    (M : Mat2) (p : R2) :
    TwoScale.DeltaNMAt N M p Ψ q = 0 := by
  rw [casc_i_own_DeltaNMAt_expand]
  simp only [TwoScale.dS, TwoScale.dA, h2, mul_zero, Finset.sum_const_zero, add_zero]

/-- At the planting time, summed levels that vanish before it have zero first derivatives at the
lifted point, and the stream function has zero second derivatives there. -/
theorem casc_i_own_p_flatpack_tIn (Nf : ℝ) (ζ : ℝ → R2) (Mi : ℝ → Mat2) (p : R2)
    (Vs Ps : ℝ × ℝ × R2 → ℝ) {tIn Tstar : ℝ} (x : R2) (htIn : 0 < tIn ∧ tIn < Tstar)
    (hVs : ContDiffOn ℝ ∞ Vs {q : ℝ × ℝ × R2 | 0 < q.1 ∧ q.1 < Tstar})
    (hPs : ContDiffOn ℝ ∞ Ps {q : ℝ × ℝ × R2 | 0 < q.1 ∧ q.1 < Tstar})
    (hearlyV : ∀ q : ℝ × ℝ × R2, q.1 ≤ tIn → Vs q = 0)
    (hearlyP : ∀ q : ℝ × ℝ × R2, q.1 ≤ tIn → Ps q = 0) :
    HasFDerivAt Vs (0 : ℝ × ℝ × R2 →L[ℝ] ℝ) ((tIn, Nf * inner ℝ (ζ tIn) x, Mi tIn x) : ℝ × ℝ × R2) ∧
    HasFDerivAt Ps (0 : ℝ × ℝ × R2 →L[ℝ] ℝ) ((tIn, Nf * inner ℝ (ζ tIn) x, Mi tIn x) : ℝ × ℝ × R2) ∧
    (∀ u u' : ℝ × ℝ × R2,
      CascadeClasses.dd u (CascadeClasses.dd u' Ps)
        ((tIn, Nf * inner ℝ (ζ tIn) x, Mi tIn x) : ℝ × ℝ × R2) = 0 ∧
      HasFDerivAt (CascadeClasses.dd u (CascadeClasses.dd u' Ps)) (0 : ℝ × ℝ × R2 →L[ℝ] ℝ)
        ((tIn, Nf * inner ℝ (ζ tIn) x, Mi tIn x) : ℝ × ℝ × R2)) ∧
    fderiv ℝ (fun q : ℝ × ℝ × R2 ↦ TwoScale.DeltaNMAt Nf (Mi q.1) p Ps q)
      ((tIn, Nf * inner ℝ (ζ tIn) x, Mi tIn x) : ℝ × ℝ × R2) = 0 := by
  set z : ℝ × ℝ × R2 := (tIn, Nf * inner ℝ (ζ tIn) x, Mi tIn x)
  have hU := casc_i_own_p_isOpen_slab Tstar
  have hzU : z ∈ {q : ℝ × ℝ × R2 | 0 < q.1 ∧ q.1 < Tstar} := htIn
  have hz1 : z.1 ≤ tIn := le_rfl
  have h2 : ∀ u u' : ℝ × ℝ × R2, ∀ y : ℝ × ℝ × R2, y.1 ≤ tIn →
      CascadeClasses.dd u (CascadeClasses.dd u' Ps) y = 0 :=
    fun u u' ↦ casc_i_own_dd_early (casc_i_own_dd_early hearlyP u') u
  refine ⟨?_, ?_, fun u u' ↦ ⟨h2 u u' z hz1, ?_⟩, ?_⟩
  · exact casc_i_own_p_hasFDerivAt_zero (casc_i_own_p_differentiableAt hU hVs hzU)
      (casc_i_own_fderiv_eq_zero_of_early hearlyV hz1)
  · exact casc_i_own_p_hasFDerivAt_zero (casc_i_own_p_differentiableAt hU hPs hzU)
      (casc_i_own_fderiv_eq_zero_of_early hearlyP hz1)
  · have hsm : ContDiffOn ℝ ∞ (CascadeClasses.dd u (CascadeClasses.dd u' Ps))
        {q : ℝ × ℝ × R2 | 0 < q.1 ∧ q.1 < Tstar} :=
      CascadeClasses.contDiffOn_dd hU (CascadeClasses.contDiffOn_dd hU hPs u') u
    exact casc_i_own_p_hasFDerivAt_zero (casc_i_own_p_differentiableAt hU hsm hzU)
      (casc_i_own_fderiv_eq_zero_of_early (h2 u u') hz1)
  · exact casc_i_own_fderiv_eq_zero_of_early
      (fun y hy ↦ casc_i_own_p_DeltaNMAt_eq_zero (fun u u' ↦ h2 u u' y hy) Nf (Mi y.1) p) hz1

/-- At a point with `|a| = ℓ`, summed levels that vanish for `|a| > ℓ` have zero first derivatives,
and the stream function has zero second derivatives there. -/
theorem casc_i_own_p_flatpack_outer (Nf : ℝ) (ζ : ℝ → R2) (Mi : ℝ → Mat2) (p : R2)
    (Vs Ps : ℝ × ℝ × R2 → ℝ) {ell Tstar t : ℝ} (x : R2) (hell : 0 < ell)
    (ht : 0 < t ∧ t < Tstar)
    (hVs : ContDiffOn ℝ ∞ Vs {q : ℝ × ℝ × R2 | 0 < q.1 ∧ q.1 < Tstar})
    (hPs : ContDiffOn ℝ ∞ Ps {q : ℝ × ℝ × R2 | 0 < q.1 ∧ q.1 < Tstar})
    (houtV : ∀ q : ℝ × ℝ × R2, ell < ‖q.2.2‖ → Vs q = 0)
    (houtP : ∀ q : ℝ × ℝ × R2, ell < ‖q.2.2‖ → Ps q = 0)
    (hzl : ell ≤ ‖Mi t x‖) :
    HasFDerivAt Vs (0 : ℝ × ℝ × R2 →L[ℝ] ℝ) ((t, Nf * inner ℝ (ζ t) x, Mi t x) : ℝ × ℝ × R2) ∧
    HasFDerivAt Ps (0 : ℝ × ℝ × R2 →L[ℝ] ℝ) ((t, Nf * inner ℝ (ζ t) x, Mi t x) : ℝ × ℝ × R2) ∧
    (∀ u u' : ℝ × ℝ × R2,
      CascadeClasses.dd u (CascadeClasses.dd u' Ps)
        ((t, Nf * inner ℝ (ζ t) x, Mi t x) : ℝ × ℝ × R2) = 0 ∧
      HasFDerivAt (CascadeClasses.dd u (CascadeClasses.dd u' Ps)) (0 : ℝ × ℝ × R2 →L[ℝ] ℝ)
        ((t, Nf * inner ℝ (ζ t) x, Mi t x) : ℝ × ℝ × R2)) ∧
    fderiv ℝ (fun q : ℝ × ℝ × R2 ↦ TwoScale.DeltaNMAt Nf (Mi q.1) p Ps q)
      ((t, Nf * inner ℝ (ζ t) x, Mi t x) : ℝ × ℝ × R2) = 0 := by
  set z : ℝ × ℝ × R2 := (t, Nf * inner ℝ (ζ t) x, Mi t x)
  set U : Set (ℝ × ℝ × R2) := {q | 0 < q.1 ∧ q.1 < Tstar}
  set W : Set (ℝ × ℝ × R2) := {q | ell < ‖q.2.2‖}
  have hU : IsOpen U := casc_i_own_p_isOpen_slab Tstar
  have hW : IsOpen W :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_snd.comp continuous_snd))
  have hzU : z ∈ U := ht
  have hzl' : ell ≤ ‖z.2.2‖ := hzl
  have hsm1 : ∀ u' : ℝ × ℝ × R2, ContDiffOn ℝ ∞ (CascadeClasses.dd u' Ps) U :=
    fun u' ↦ CascadeClasses.contDiffOn_dd hU hPs u'
  have hsm2 : ∀ u u' : ℝ × ℝ × R2,
      ContDiffOn ℝ ∞ (CascadeClasses.dd u (CascadeClasses.dd u' Ps)) U :=
    fun u u' ↦ CascadeClasses.contDiffOn_dd hU (hsm1 u') u
  have hW1 : ∀ u' : ℝ × ℝ × R2, ∀ y : ℝ × ℝ × R2, ell < ‖y.2.2‖ → CascadeClasses.dd u' Ps y = 0 :=
    fun u' y hy ↦ CascIOwnedGlueAux.casc_i_own_g_dd_eq_zero_on hW
      (fun y' hy' ↦ houtP y' hy') u' y hy
  have hW2 : ∀ u u' : ℝ × ℝ × R2, ∀ y : ℝ × ℝ × R2, ell < ‖y.2.2‖ →
      CascadeClasses.dd u (CascadeClasses.dd u' Ps) y = 0 :=
    fun u u' y hy ↦ CascIOwnedGlueAux.casc_i_own_g_dd_eq_zero_on hW
      (fun y' hy' ↦ hW1 u' y' hy') u y hy
  have hz2 : ∀ u u' : ℝ × ℝ × R2, CascadeClasses.dd u (CascadeClasses.dd u' Ps) z = 0 := by
    intro u u'
    simp only [CascadeClasses.dd]
    rw [casc_i_own_f_fderiv_eq_zero_outer hU (hsm1 u') hell (hW1 u') hzU hzl']
    rfl
  refine ⟨?_, ?_, fun u u' ↦ ⟨hz2 u u', ?_⟩, ?_⟩
  · exact casc_i_own_p_hasFDerivAt_zero (casc_i_own_p_differentiableAt hU hVs hzU)
      (casc_i_own_f_fderiv_eq_zero_outer hU hVs hell houtV hzU hzl')
  · exact casc_i_own_p_hasFDerivAt_zero (casc_i_own_p_differentiableAt hU hPs hzU)
      (casc_i_own_f_fderiv_eq_zero_outer hU hPs hell houtP hzU hzl')
  · exact casc_i_own_p_hasFDerivAt_zero (casc_i_own_p_differentiableAt hU (hsm2 u u') hzU)
      (casc_i_own_f_fderiv_eq_zero_outer hU (hsm2 u u') hell (hW2 u u') hzU hzl')
  · exact casc_i_own_fderiv_eq_zero_of_exterior hell
      (fun y hy ↦ casc_i_own_p_DeltaNMAt_eq_zero (fun u u' ↦ hW2 u u' y hy) Nf (Mi y.1) p)
      (casc_i_own_p_DeltaNMAt_eq_zero hz2 Nf (Mi z.1) p) hzl'

end AffineCore.Construction.Cascade.CascIOwnedFlatPackAux
