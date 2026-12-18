/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.TangentCone.Prod
import BoussinesqBlowup.Kit.SmoothODE

public import EulerBlowup.Layer.Recipe.Smoothness.GoodForce

/-!
# Joint smoothness of the phase, the velocities and the propagator

We prove that the ingredients of a ring recipe are jointly smooth in time and space: the Taylor
polynomials of the ring fields (`pjw_s_pot_6_aux2_ringjets`), the phase (`pjw_s_pot_6_aux2_X`), the
mode phases and the realized fields, the model and frozen velocity presentations
(`pjw_s_pot_6_auxv_vMpres`, `pjw_s_pot_6_auxv_uFrPres`) and the recentred velocity law
(`pjw_s_pot_6_auxv_KN`). The linear flow, the propagator and the solution operator are jointly
smooth in their two times (`pjw_s_pot_6_auxdProps`, `pjw_s_pot_6_auxdSol`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE
variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- Joint smoothness of the Taylor polynomials of the ring fields `r_c / r`, `κ`, `g_z` and `Ω / r`
on the window. -/
theorem pjw_s_pot_6_aux2_ringjets {g : RingGeom} (B : NodeBackground g)
    (hwf : B.WellFormed) (M : ℕ)
    (D : Set (ℝ × R2))
    (hD : D = {z | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)}) :
    (ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (B.rad z.1 z.2)⁻¹) D) ∧
    (ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (B.rad z.1 z.2 ^ 3)⁻¹) D) ∧
    (ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.rc z.1 / B.rad z.1 z.2) D) ∧
    (ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.kappaEffN z.1 z.2) D) ∧
    (ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.gzField z.1 z.2) D) ∧
    (ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Om z.1 z.2 / B.rad z.1 z.2) D) ∧
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.PMinvR M t x)) (Icc B.tIn B.τ ×ˢ univ)) ∧
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.PMinvR3 M t x)) (Icc B.tIn B.τ ×ˢ univ)) ∧
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.PMrcOverR M t x)) (Icc B.tIn B.τ ×ˢ univ)) ∧
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.PMkappa M t x)) (Icc B.tIn B.τ ×ˢ univ)) ∧
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.PMgz M t x)) (Icc B.tIn B.τ ×ˢ univ)) ∧
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.PMOmOverR M t x)) (Icc B.tIn B.τ ×ˢ univ)) := by
  subst hD
  set D : Set (ℝ × R2) :=
    {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} with hDdef
  obtain ⟨hTh, _, hOm, -, -, -, -, -, hpdTh⟩ := pjw_s_pot_6_aux2_bg B hwf
  obtain ⟨_, hrc, hrad, hradj, hrc78, hhalf⟩ := pjw_s_pot_6_aux2_rad B hwf
  have hr0 := g.r₀_pos
  have hDsub : D ⊆ Icc B.tIn B.τ ×ˢ univ := fun z hz ↦ ⟨hz.1, mem_univ _⟩
  have hDne : ∀ z ∈ D, B.rad z.1 z.2 ≠ 0 := fun z hz ↦ ne_of_gt ((hhalf z.1 z.2).mp hz.2)
  set U : Set R2 := Metric.ball (0 : R2) (g.r₀ / 2) with hUdef
  have hUo : IsOpen U := Metric.isOpen_ball
  have hU0 : (0 : R2) ∈ U := Metric.mem_ball_self (by positivity)
  have hEsub : Icc B.tIn B.τ ×ˢ U ⊆ Icc B.tIn B.τ ×ˢ univ := prod_mono subset_rfl (subset_univ _)
  have hEsubD : Icc B.tIn B.τ ×ˢ U ⊆ D := by
    rw [hDdef, hUdef]; exact (pjw_s_pot_6_aux10_Dgeom B hwf).2.2.2.1
  have hEne : ∀ z ∈ Icc B.tIn B.τ ×ˢ U, B.rad z.1 z.2 ≠ 0 := by grind
  have hradD := hradj.mono hDsub
  have hradE := hradj.mono hEsub
  have hinvD : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (B.rad z.1 z.2)⁻¹) D := hradD.inv hDne
  have hinvE : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (B.rad z.1 z.2)⁻¹) (Icc B.tIn B.τ ×ˢ U) :=
    hradE.inv hEne
  have hinv3D : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (B.rad z.1 z.2 ^ 3)⁻¹) D :=
    (hradD.pow 3).inv fun z hz ↦ pow_ne_zero 3 (hDne z hz)
  have hinv3E : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (B.rad z.1 z.2 ^ 3)⁻¹) (Icc B.tIn B.τ ×ˢ U) :=
    (hradE.pow 3).inv fun z hz ↦ pow_ne_zero 3 (hEne z hz)
  have hrcD : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.rc z.1) (Icc B.tIn B.τ ×ˢ univ) :=
    hrc.comp contDiffOn_fst fun z hz ↦ (mem_prod.1 hz).1
  have key : ∀ S ⊆ D, (∀ z ∈ S, B.rad z.1 z.2 ≠ 0) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.rc z.1 / B.rad z.1 z.2) S ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.kappaEffN z.1 z.2) S ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.gzField z.1 z.2) S ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Om z.1 z.2 / B.rad z.1 z.2) S := by
    intro S hS hne
    have hr := hradj.mono (hS.trans hDsub)
    have hr3 : ∀ z ∈ S, B.rad z.1 z.2 ^ 3 ≠ 0 := fun z hz ↦ pow_ne_zero 3 (hne z hz)
    refine ⟨(hrcD.mono (hS.trans hDsub)).div hr hne, ?_, ?_, (hOm.mono hS).div hr hne⟩
    · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ 2 * B.Th z.1 z.2 / B.rad z.1 z.2 ^ 3) S
      exact (contDiffOn_const.mul (hTh.mono hS)).div (hr.pow 3) hr3
    · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ 2 * pd 0 (B.Th z.1) z.2 / B.rad z.1 z.2 ^ 3) S
      exact (contDiffOn_const.mul ((hpdTh 0).mono hS)).div (hr.pow 3) hr3
  obtain ⟨k1, k2, k3, k4⟩ := key D subset_rfl hDne
  obtain ⟨e1, e2, e3, e4⟩ := key _ hEsubD hEne
  refine ⟨hinvD, hinv3D, k1, k2, k3, k4,
    pjw_s_pot_6_aux2_taylor_local (F := fun t x ↦ (B.rad t x)⁻¹) hUo hU0 hinvE M,
    pjw_s_pot_6_aux2_taylor_local (F := fun t x ↦ (B.rad t x ^ 3)⁻¹) hUo hU0 hinv3E M,
    pjw_s_pot_6_aux2_taylor_local (F := fun t x ↦ B.rc t / B.rad t x) hUo hU0 e1 M,
    pjw_s_pot_6_aux2_taylor_local (F := fun t x ↦ B.kappaEffN t x) hUo hU0 e2 M,
    pjw_s_pot_6_aux2_taylor_local (F := fun t x ↦ B.gzField t x) hUo hU0 e3 M,
    pjw_s_pot_6_aux2_taylor_local (F := fun t x ↦ B.Om t x / B.rad t x) hUo hU0 e4 M⟩

/-- Functions equal near `z` have equal iterated partial derivatives at `z`. -/
theorem pjw_s_pot_6_aux10_iter_congr_pt {f g : R2 → ℝ} {z : R2} (h : f =ᶠ[𝓝 z] g)
    (w : List (Fin 2)) :
    iteratedPartialDeriv w f z = iteratedPartialDeriv w g z :=
  (Filter.EventuallyEq.iteratedPartialDeriv h w).self_of_nhds

/-- A jointly smooth extension of the background velocity with the same truncated jets and equal to
it on the ball of radius `r₀ / 4`. -/
theorem timeRows_Xt_ring_s_unq_4_aux_Ucut {g : RingGeom} (B : NodeBackground g)
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (3 * g.r₀ / 4))) (k : ℕ) :
    ∃ U' : ℝ → R2 → R2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ U' z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) ∧
      (∀ t, Analysis.truncJet k (U' t) = Analysis.truncJet k (B.U t)) ∧
      (∀ t, ∀ x ∈ Metric.ball (0 : R2) (g.r₀ / 4), U' t x = B.U t x) := by
  have hr := g.r₀_pos
  set S : Set R2 := Metric.ball (0 : R2) (3 * g.r₀ / 4) with hS
  have hSo : IsOpen S := Metric.isOpen_ball
  let φ : ContDiffBump (0 : R2) := ⟨g.r₀ / 4, g.r₀ / 2, by positivity, by linarith⟩
  set ψ : R2 → ℝ := fun x ↦ φ x
  have hψs : ContDiff ℝ ∞ ψ := φ.contDiff
  have hψ1 : ∀ x ∈ Metric.ball (0 : R2) (g.r₀ / 4), ψ x = 1 := fun x hx ↦
    φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have hψT : tsupport ψ ⊆ S := by
    have : tsupport ψ = Metric.closedBall (0 : R2) (g.r₀ / 2) := φ.tsupport_eq
    rw [this, hS]
    exact Metric.closedBall_subset_ball (by linarith)
  set U' : ℝ → R2 → R2 := fun t x ↦ ψ x • B.U t x
  have hU's : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ U' z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) := by
    intro z hz
    by_cases hx : z.2 ∈ S
    · have hmem : Icc B.tIn B.τ ×ˢ S ∈ 𝓝[Icc B.tIn B.τ ×ˢ univ] z := by
        refine mem_nhdsWithin.mpr ⟨univ ×ˢ S, isOpen_univ.prod hSo, ⟨mem_univ _, hx⟩, ?_⟩
        rintro w ⟨⟨-, hw2⟩, hw1, -⟩
        exact ⟨hw1, hw2⟩
      have h1 : ContDiffWithinAt ℝ ∞ (fun z : ℝ × R2 ↦ ψ z.2 • B.U z.1 z.2)
          (Icc B.tIn B.τ ×ˢ S) z :=
        ((hψs.comp contDiff_snd).contDiffAt.contDiffWithinAt).smul (hU z ⟨hz.1, hx⟩)
      exact h1.mono_of_mem_nhdsWithin hmem
    · have hx' : z.2 ∉ tsupport ψ := fun h ↦ hx (hψT h)
      have hV : (tsupport ψ)ᶜ ∈ 𝓝 z.2 := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hx'
      have hzero : (fun z : ℝ × R2 ↦ ψ z.2 • B.U z.1 z.2) =ᶠ[𝓝[Icc B.tIn B.τ ×ˢ univ] z]
          fun _ ↦ 0 := by
        have hB' : ∀ᶠ w in 𝓝[Icc B.tIn B.τ ×ˢ univ] z, w ∈ Prod.snd ⁻¹' (tsupport ψ)ᶜ :=
          mem_nhdsWithin_of_mem_nhds (continuousAt_snd.preimage_mem_nhds hV)
        refine hB'.mono fun w hw ↦ ?_
        simp only [image_eq_zero_of_notMem_tsupport hw, zero_smul]
      exact (contDiffWithinAt_const (c := (0 : R2))).congr_of_eventuallyEq hzero
        (by change ψ z.2 • B.U z.1 z.2 = 0; rw [image_eq_zero_of_notMem_tsupport hx', zero_smul])
  have hagree : ∀ t, ∀ x ∈ Metric.ball (0 : R2) (g.r₀ / 4), U' t x = B.U t x := by
    intro t x hx; change ψ x • B.U t x = B.U t x; rw [hψ1 x hx, one_smul]
  have hJ : ∀ t, Analysis.truncJet k (U' t) = Analysis.truncJet k (B.U t) := by
    intro t
    funext m p q
    unfold Analysis.truncJet Analysis.vjet Analysis.mixedPartial
    have hloc : (fun x ↦ U' t x m) =ᶠ[𝓝 (0 : R2)] fun x ↦ B.U t x m := by
      have hb : Metric.ball (0 : R2) (g.r₀ / 4) ∈ 𝓝 (0 : R2) :=
        Metric.ball_mem_nhds _ (by positivity)
      refine Filter.mem_of_superset hb fun x hx ↦ ?_
      change (U' t x) m = B.U t x m
      rw [hagree t x hx]
    rw [pjw_s_pot_6_aux10_iter_congr_pt hloc]
  exact ⟨U', hU's, hJ, hagree⟩

/-- A polynomial phase solving the truncated transport equation is smooth in time. -/
theorem pjw_s_pot_6_aux10_XtSmooth {g : RingGeom} (B : NodeBackground g)
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (3 * g.r₀ / 4)))
    {k l : ℕ} (Xt : ℝ → Analysis.Poly l) (hX : Analysis.SolvesTrunc k l B.U (Icc B.tIn B.τ) Xt) :
    ContDiffOn ℝ ∞ Xt (Icc B.tIn B.τ) := by
  obtain ⟨U', hU's, hJ, -⟩ := timeRows_Xt_ring_s_unq_4_aux_Ucut B hU k
  have hX' : Analysis.SolvesTrunc k l U' (Icc B.tIn B.τ) Xt := by
    intro t ht
    have h := hX t ht
    have e : Analysis.truncField k l U' t (Xt t) = Analysis.truncField k l B.U t (Xt t) := by
      unfold Analysis.truncField; rw [hJ t]
    rw [e]; exact h
  exact Kit.solvesTrunc_contDiffOn k l U' B.tIn B.τ hU's Xt hX'

/-- The phase of a ring recipe is smooth in time and jointly smooth in time and space. -/
theorem pjw_s_pot_6_aux2_X {g : RingGeom} (B : NodeBackground g) {κ : ℝ} {M : ℕ}
    (R : NodeRecipeKin κ M B) (hwf : B.WellFormed) :
    ContDiffOn ℝ ∞ R.Xt (Icc B.tIn B.τ) ∧
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ R.X t x)) (Icc B.tIn B.τ ×ˢ univ)) := by
  have hballH : Metric.ball (0 : R2) (3 * g.r₀ / 4) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    have h1 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; simpa using this
    change -(3 * g.r₀ / 4) < x 1
    have := abs_le.mp h1
    linarith
  have hUball : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (3 * g.r₀ / 4)) := by
    exact hwf.smoothU.mono ((prod_mono subset_rfl hballH).trans
        (pjw_s_pot_6_aux10_Dgeom B hwf).2.2.1)
  have hXt : ContDiffOn ℝ ∞ R.Xt (Icc B.tIn B.τ) :=
    pjw_s_pot_6_aux10_XtSmooth B hUball R.Xt R.phase.solves
  have hXij : ∀ ij : Analysis.Idx M, ContDiffOn ℝ ∞ (fun t ↦ R.Xt t ij) (Icc B.tIn B.τ) := fun ij ↦
    (contDiffOn_pi.1 hXt) ij
  have hXf : ∀ t, R.X t = fun x ↦ ∑ ij : Analysis.Idx M,
      (R.Xt t ij / ((Nat.factorial (ij.val.1 : ℕ) : ℝ) * (Nat.factorial (ij.val.2 : ℕ) : ℝ))) *
        Analysis.monom ij.val.1 ij.val.2 x := by
    intro t; funext x
    simp only [NodeRecipeKin.X, Analysis.Poly.eval, Analysis.monom]
    exact Finset.sum_congr rfl fun ij _ ↦ by ring
  have h := Layer.piece_jointSmooth_auxJ_sum (A := Icc B.tIn B.τ)
      (Finset.univ : Finset (Analysis.Idx M))
    (F := fun ij t x ↦
      (R.Xt t ij / ((Nat.factorial (ij.val.1 : ℕ) : ℝ) * (Nat.factorial (ij.val.2 : ℕ) : ℝ))) *
      Analysis.monom ij.val.1 ij.val.2 x)
    (fun ij _ ↦ Layer.piece_jointSmooth_auxJ_smul ((hXij ij).div_const _)
      (Layer.piece_jointSmooth_auxJ_xonly (Analysis.monom_contDiff _ _)))
  exact ⟨hXt, Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ hXf t) h⟩

/-- The mode phases and their `sin` and `cos` are jointly smooth. -/
theorem pjw_s_pot_6_aux2_trig {g : RingGeom} (B : NodeBackground g) {κ : ℝ} {M : ℕ}
    (R : NodeRecipeKin κ M B) (hwf : B.WellFormed) (N : ℝ) (l : ℕ) (q : Fin 2) :
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Layer.Pres2.phase R.X N l q t x))
      (Icc B.tIn B.τ ×ˢ univ)) ∧
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Real.sin (Layer.Pres2.phase R.X N l q t x)))
      (Icc B.tIn B.τ ×ˢ univ)) ∧
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Real.cos (Layer.Pres2.phase R.X N l q t x)))
      (Icc B.tIn B.τ ×ˢ univ)) := by
  have hX := (pjw_s_pot_6_aux2_X B R hwf).2
  have hph :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Layer.Pres2.phase R.X N l q t x))
        (Icc B.tIn B.τ ×ˢ univ)) := by
    have h :=
      Layer.piece_jointSmooth_auxJ_add
          (Layer.piece_jointSmooth_auxJ_smul (contDiffOn_const (c := N * (l : ℝ))) hX)
      (Layer.piece_jointSmooth_auxJ_const (A := Icc B.tIn B.τ)
        (contDiffOn_const (c := Analysis.slotPhase q)))
    exact Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [Layer.Pres2.phase]) h
  refine ⟨hph, ?_, ?_⟩
  · have := Real.contDiff_sin.comp_contDiffOn hph
    simp only [Layer.piece_jointSmooth_auxJ_unc] at this ⊢
    exact this
  · have := Real.contDiff_cos.comp_contDiffOn hph
    simp only [Layer.piece_jointSmooth_auxJ_unc] at this ⊢
    exact this

/-- The realized swirl and vorticity of a presentation with jointly smooth envelopes are jointly
smooth. -/
theorem pjw_s_pot_6_aux2_real {g : RingGeom} (B : NodeBackground g) {κ : ℝ} {M : ℕ}
    (R : NodeRecipeKin κ M B) (hwf : B.WellFormed) (N : ℝ) {P : Layer.Pres2}
    (hth : ∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((P.th).g l sl)) (Icc B.tIn B.τ ×ˢ univ)))
    (hom : ∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((P.om).g l sl)) (Icc B.tIn B.τ ×ˢ univ))) :
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Layer.Pres2.realTh R.X N P t x))
      (Icc B.tIn B.τ ×ˢ univ)) ∧
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Layer.Pres2.realOm R.X N P t x))
      (Icc B.tIn B.τ ×ˢ univ)) := by
  have hsin := fun l q ↦ (pjw_s_pot_6_aux2_trig B R hwf N l q).2.1
  have hcos := fun l q ↦ (pjw_s_pot_6_aux2_trig B R hwf N l q).2.2
  constructor
  · have h := Layer.piece_jointSmooth_auxJ_sum (Finset.range (P.th.L + 1)) (fun l _ ↦
      Layer.piece_jointSmooth_auxJ_sum (Finset.univ : Finset (Fin 2)) (fun q _ ↦
        Layer.piece_jointSmooth_auxJ_mul (hth l q) (hsin l q)))
    exact Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [Layer.Pres2.realTh]) h
  · have h := Layer.piece_jointSmooth_auxJ_sum (Finset.range (P.om.L + 1)) (fun l _ ↦
      Layer.piece_jointSmooth_auxJ_sum (Finset.univ : Finset (Fin 2)) (fun q _ ↦
        Layer.piece_jointSmooth_auxJ_mul (hom l q) (hcos l q)))
    exact Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [Layer.Pres2.realOm]) h

/-- The transport remainder `RX` is jointly smooth. -/
theorem pjw_s_pot_6_aux2_RX {g : RingGeom} (B : NodeBackground g) {κ : ℝ} {M : ℕ}
    (R : NodeRecipeKin κ M B) (hwf : B.WellFormed) :
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ R.RX t x)) (Icc B.tIn B.τ ×ˢ univ)) := by
  have hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hwf.tIn_lt
  obtain ⟨-, -, -, -, hPMU, -⟩ := pjw_s_pot_6_aux2_bg B hwf
  have hX := (pjw_s_pot_6_aux2_X B R hwf).2
  have hA := Layer.Fgood_jointSmooth_auxAdvect (B := B.toBackground) hAU (hPMU M) hX
  have h := Layer.piece_jointSmooth_auxJ_sub hA (Layer.piece_jointSmooth_auxJ_taylor hA M)
  exact Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl) h

/-- The gradient of a presentation with jointly smooth envelopes has jointly smooth envelopes. -/
theorem pjw_s_pot_6_aux2_presGrad {g : RingGeom} (B : NodeBackground g) {κ : ℝ} {M : ℕ}
    (R : NodeRecipeKin κ M B) (hwf : B.WellFormed) (N : ℝ) {P : Analysis.Pres}
    (h : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((P).g l sl)) (Icc B.tIn B.τ ×ˢ univ))
    (i : Fin 2) :
    ∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((Layer.presGrad R.X N i P).g l sl))
      (Icc B.tIn B.τ ×ˢ univ) := by
  have hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hwf.tIn_lt
  have hX := (pjw_s_pot_6_aux2_X B R hwf).2
  intro l sl
  have hc := Layer.piece_jointSmooth_auxJ_smul (contDiffOn_const (c := N * (l : ℝ)))
    (Layer.piece_jointSmooth_auxJ_pderiv hAU i hX)
  fin_cases sl
  · exact Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [Layer.presGrad]; rfl)
      (Layer.piece_jointSmooth_auxJ_sub (Layer.piece_jointSmooth_auxJ_pderiv hAU i (h l 0))
        (Layer.piece_jointSmooth_auxJ_mul (h l 1) hc))
  · exact Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [Layer.presGrad]; rfl)
      (Layer.piece_jointSmooth_auxJ_add (Layer.piece_jointSmooth_auxJ_pderiv hAU i (h l 1))
        (Layer.piece_jointSmooth_auxJ_mul (h l 0) hc))

/-- Sums of pieces with jointly smooth envelopes have jointly smooth envelopes. -/
theorem pjw_s_pot_6_aux2_sumTo {g : RingGeom} (B : NodeBackground g) {Z : ℕ → Layer.Pres2}
    (hZ : ∀ i, (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry (((Z i).th).g l sl)) (Icc B.tIn B.τ ×ˢ univ)) ∧
      (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (((Z i).om).g l sl))
        (Icc B.tIn B.τ ×ˢ univ)))
    (n : ℕ) :
    (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (((sumTo Z n).th).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) ∧
    (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (((sumTo Z n).om).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) := by
  induction n with
  | zero =>
      exact ⟨fun _ _ ↦ Layer.piece_jointSmooth_auxJ_zero2 _, fun _ _ ↦
          Layer.piece_jointSmooth_auxJ_zero2 _⟩
  | succ n ih =>
      exact ⟨Layer.piece_jointSmooth_auxJ_P_add ih.1 (hZ (n + 1)).1,
          Layer.piece_jointSmooth_auxJ_P_add ih.2 (hZ (n + 1)).2⟩

/-- Rows O7, O8 and O9 have jointly smooth envelopes when the swirl of piece `j` does. -/
private theorem pjw_s_pot_6_aux2_torqueRows {g : RingGeom} (B : NodeBackground g) {κ : ℝ} {M : ℕ}
    (R : NodeRecipeKin κ M B) (hwf : B.WellFormed) (N : ℝ) {Z : ℕ → Layer.Pres2} {j : ℕ}
    (h : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry (((Z j).th).g l sl)) (Icc B.tIn B.τ ×ˢ univ)) :
    (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞
      (Function.uncurry ((Def46r.FtO_torqueJet B R N Z j).g l sl)) (Icc B.tIn B.τ ×ˢ univ)) ∧
    (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞
      (Function.uncurry ((Def46r.FtO_torqueCurv B R N Z j).g l sl)) (Icc B.tIn B.τ ×ˢ univ)) ∧
    (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞
      (Function.uncurry ((Def46r.FtO_torqueEnv B R N Z j).g l sl)) (Icc B.tIn B.τ ×ˢ univ)) := by
  have hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hwf.tIn_lt
  have hX := (pjw_s_pot_6_aux2_X B R hwf).2
  obtain ⟨hTh, -, -, -, -, -, -⟩ := pjw_s_pot_6_aux2_bg B hwf
  obtain ⟨-, hrc, -, -, hrc78, -⟩ := pjw_s_pot_6_aux2_rad B hwf
  obtain ⟨-, -, -, -, -, -, -, -, -, hPMk, -⟩ := pjw_s_pot_6_aux2_ringjets B hwf M _ rfl
  have hp0 : ContDiffOn ℝ ∞ (fun t ↦ pd 0 (R.X t) 0) (Icc B.tIn B.τ) :=
    (Layer.piece_jointSmooth_auxJ_pderiv hAU 0 hX).comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun t ht ↦ mk_mem_prod ht (mem_univ (0 : R2)))
  have hpe2 : ∀ t x, ∂[0] (fun x ↦ R.X t x) x = pd 0 (R.X t) x := fun t x ↦ rfl
  have hTh0 : ContDiffOn ℝ ∞ (fun t ↦ B.Th t 0) (Icc B.tIn B.τ) :=
    hTh.comp (contDiffOn_id.prodMk contDiffOn_const) (fun t ht ↦
      ⟨ht, (pjw_s_pot_6_aux10_Dgeom B hwf).2.2.2.2 t ht⟩)
  have hkC : ContDiffOn ℝ ∞ B.kappaC (Icc B.tIn B.τ) := by
    change ContDiffOn ℝ ∞ (fun t ↦ 2 * B.GamC t / B.rc t ^ 3) _
    refine (contDiffOn_const.mul hTh0).div (hrc.pow 3) fun t ht ↦ pow_ne_zero 3 ?_
    have := hrc78 t ht; have := g.r₀_pos; exact ne_of_gt (by linarith)
  have hfacJ := fun l : ℕ ↦
    Layer.piece_jointSmooth_auxJ_mul
      (Layer.piece_jointSmooth_auxJ_sub hPMk (Layer.piece_jointSmooth_auxJ_const hkC))
      (Layer.piece_jointSmooth_auxJ_mul (h l 0)
        (Layer.piece_jointSmooth_auxJ_smul (contDiffOn_const (c := N * (l : ℝ)))
        (Layer.piece_jointSmooth_auxJ_pderiv hAU 0 hX)))
  have hfacJ' := fun l : ℕ ↦
    Layer.piece_jointSmooth_auxJ_mul
      (Layer.piece_jointSmooth_auxJ_sub hPMk (Layer.piece_jointSmooth_auxJ_const hkC))
      (Layer.piece_jointSmooth_auxJ_mul (h l 1)
        (Layer.piece_jointSmooth_auxJ_smul (contDiffOn_const (c := N * (l : ℝ)))
        (Layer.piece_jointSmooth_auxJ_pderiv hAU 0 hX)))
  have hfacC := fun l : ℕ ↦
    Layer.piece_jointSmooth_auxJ_smul (contDiffOn_const (c := N * (l : ℝ)))
      (Layer.piece_jointSmooth_auxJ_sub (Layer.piece_jointSmooth_auxJ_pderiv hAU 0 hX)
        (Layer.piece_jointSmooth_auxJ_const hp0))
  refine ⟨fun l sl ↦ ?_, fun l sl ↦ ?_, fun l sl ↦ ?_⟩
  · fin_cases sl
    · refine Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_) (hfacJ' l)
      funext x
      change (∑ q : Fin 2, Layer.requad q 0
        (-((B.PMkappa M t x - B.kappaC t) * ((Z j).th.g l q t x * (N * l * pd 0 (R.X t) x)))) 0) = _
      rw [Fin.sum_univ_two, ← hpe2 t x]
      simp only [Layer.requad, Fin.isValue, ↓reduceIte, one_ne_zero]
      ring
    · refine Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_)
          (Layer.piece_jointSmooth_auxJ_neg (hfacJ l))
      funext x
      change (∑ q : Fin 2, Layer.requad q 0
        (-((B.PMkappa M t x - B.kappaC t) * ((Z j).th.g l q t x * (N * l * pd 0 (R.X t) x)))) 1) = _
      rw [Fin.sum_univ_two, ← hpe2 t x]
      simp only [Layer.requad, Fin.isValue, ↓reduceIte, one_ne_zero]
      ring
  · fin_cases sl
    · refine Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_)
        (Layer.piece_jointSmooth_auxJ_smul hkC (Layer.piece_jointSmooth_auxJ_mul (h l 1) (hfacC l)))
      funext x
      change (∑ q : Fin 2, Layer.requad q 0
        (-(B.kappaC t * ((Z j).th.g l q t x * (N * l * (pd 0 (R.X t) x - pd 0 (R.X t) 0))))) 0) = _
      rw [Fin.sum_univ_two, ← hpe2 t x]
      simp only [Layer.requad, Fin.isValue, ↓reduceIte, one_ne_zero]
      ring
    · refine Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_)
        (Layer.piece_jointSmooth_auxJ_neg
          (Layer.piece_jointSmooth_auxJ_smul hkC
            (Layer.piece_jointSmooth_auxJ_mul (h l 0) (hfacC l))))
      funext x
      change (∑ q : Fin 2, Layer.requad q 0
        (-(B.kappaC t * ((Z j).th.g l q t x * (N * l * (pd 0 (R.X t) x - pd 0 (R.X t) 0))))) 1) = _
      rw [Fin.sum_univ_two, ← hpe2 t x]
      simp only [Layer.requad, Fin.isValue, ↓reduceIte, one_ne_zero]
      ring
  · fin_cases sl
    · refine Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_)
        (Layer.piece_jointSmooth_auxJ_neg
          (Layer.piece_jointSmooth_auxJ_mul hPMk
            (Layer.piece_jointSmooth_auxJ_pderiv hAU 0 (h l 0))))
      funext x
      change (∑ q : Fin 2, Layer.requad q (-(B.PMkappa M t x * pd 0 ((Z j).th.g l q t) x)) 0 0) = _
      rw [Fin.sum_univ_two]
      simp only [Layer.requad, Fin.isValue, ↓reduceIte, one_ne_zero, neg_zero, add_zero]
      rfl
    · refine Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_)
        (Layer.piece_jointSmooth_auxJ_neg
          (Layer.piece_jointSmooth_auxJ_mul hPMk
            (Layer.piece_jointSmooth_auxJ_pderiv hAU 0 (h l 1))))
      funext x
      change (∑ q : Fin 2, Layer.requad q (-(B.PMkappa M t x * pd 0 ((Z j).th.g l q t) x)) 0 1) = _
      rw [Fin.sum_univ_two]
      simp only [Layer.requad, Fin.isValue, ↓reduceIte, one_ne_zero, zero_add]
      rfl

/-- The force of piece `j` has jointly smooth envelopes, given joint smoothness of the pieces and of
the model velocities involved. -/
theorem pjw_s_pot_6_aux2_Ft {g : RingGeom} (B : NodeBackground g) {κ : ℝ} {M : ℕ}
    (R : NodeRecipeKin κ M B) (hwf : B.WellFormed) (N : ℝ) {Z : ℕ → Layer.Pres2} (j : ℕ)
    (hZ : ∀ i, (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry (((Z i).th).g l sl)) (Icc B.tIn B.τ ×ˢ univ)) ∧
      (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (((Z i).om).g l sl))
        (Icc B.tIn B.τ ×ˢ univ)))
    (hVj : ∀ m : Fin 2, (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((vMpres g B.xc M R.X N (Z j).om m).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)))
    (hVs : ∀ m : Fin 2, (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry
        ((vMpres g B.xc M R.X N (sumTo Z (j - 1)).om m).g l sl)) (Icc B.tIn B.τ ×ˢ univ)))
    (hW : ∀ m : Fin 2, (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((wMpres g B.xc M R.X N (R.xi N) (Z j).om m).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)))
    (hFr : ∀ m : Fin 2, (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Layer.uFrPres (R.xi N) (Z j).om m).g l sl))
      (Icc B.tIn B.τ ×ˢ univ))) :
    (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (((Def46r.Ft B R N Z j).th).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) ∧
      (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (((Def46r.Ft B R N Z j).om).g l sl))
        (Icc B.tIn B.τ ×ˢ univ)) := by
  have hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hwf.tIn_lt
  obtain ⟨_, _, hOm, _, hPMU, hPMOm, hG, hpdPMTh, -⟩ := pjw_s_pot_6_aux2_bg B hwf
  obtain ⟨-, hrc, -, -, hrc78, -⟩ := pjw_s_pot_6_aux2_rad B hwf
  obtain ⟨-, -, -, -, -, -, hPMinvR, hPMinvR3, hPMrc, _, hPMgz, hPMOmR⟩ :=
    pjw_s_pot_6_aux2_ringjets B hwf M _ rfl
  have hmu := pjw_s_pot_6_aux2_mu B hwf
  have hS := pjw_s_pot_6_aux2_sumTo B hZ
  obtain ⟨hTqJ, hTqC, hTqE⟩ := pjw_s_pot_6_aux2_torqueRows B R hwf N (hZ j).1
  have hr0 := g.r₀_pos
  have hrcne : ∀ t ∈ Icc B.tIn B.τ, B.rc t ≠ 0 := fun t ht ↦ by
    have := hrc78 t ht; exact ne_of_gt (by linarith)
  have ha1 : ∀ i : Fin 2, ContDiffOn ℝ ∞
      (Function.uncurry (fun t x ↦ pd i (B.PMTh M t) x - pd i (B.PMTh 1 t) x))
      (Icc B.tIn B.τ ×ˢ univ) :=
        fun i ↦ Layer.piece_jointSmooth_auxJ_sub (hpdPMTh i M) (hpdPMTh i 1)
  have ha2 : ∀ i : Fin 2, ContDiffOn ℝ ∞ (Function.uncurry (fun t (_ : R2) ↦ B.G t i))
      (Icc B.tIn B.τ ×ˢ univ) :=
    fun i ↦ Layer.piece_jointSmooth_auxJ_const (hG i)
  have ha3 : ∀ i : Fin 2, ContDiffOn ℝ ∞
      (Function.uncurry (fun t x ↦ B.PMU M t x i - B.PMU 1 t x i))
      (Icc B.tIn B.τ ×ˢ univ) := fun i ↦ Layer.piece_jointSmooth_auxJ_sub (hPMU M i) (hPMU 1 i)
  have ha4 : ∀ i : Fin 2, ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ pd i (B.PMOm M t) x))
      (Icc B.tIn B.τ ×ˢ univ) :=
    fun i ↦ Layer.piece_jointSmooth_auxJ_pderiv hAU i (hPMOm M)
  have hH : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun t ↦ B.H t i) (Icc B.tIn B.τ) := by
    have hp : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun t ↦ pd i (B.Om t) 0) (Icc B.tIn B.τ) := fun i ↦
      (pjw_s_pot_6_aux10_pdD B hwf hOm i).comp (contDiffOn_id.prodMk contDiffOn_const)
        (fun t ht ↦ ⟨ht, (pjw_s_pot_6_aux10_Dgeom B hwf).2.2.2.2 t ht⟩)
    intro i
    have hfun : (fun t ↦ B.H t i) = fun t ↦ pd i (B.Om t) 0 := by
      funext t; fin_cases i <;> simp [NodeBackground.H, e]
    rw [hfun]; exact hp i
  have hOmC : ContDiffOn ℝ ∞ (fun t ↦ -(B.OmC t / B.rc t)) (Icc B.tIn B.τ) :=
    ((hOm.comp (contDiffOn_id.prodMk contDiffOn_const) (fun t ht ↦
      ⟨ht, (pjw_s_pot_6_aux10_Dgeom B hwf).2.2.2.2 t ht⟩)).div
      hrc hrcne).neg
  have hgz : ContDiffOn ℝ ∞ B.gz (Icc B.tIn B.τ) := by
    change ContDiffOn ℝ ∞ (fun t ↦ 2 * (B.G t 0) / B.rc t ^ 3) _
    exact (contDiffOn_const.mul (hG 0)).div (hrc.pow 3) fun t ht ↦ pow_ne_zero 3 (hrcne t ht)
  have ha5 : ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
      -(B.PMU M t x 1 * B.PMinvR M t x) - B.mu t * (B.PMrcOverR M t x - 1))) (Icc B.tIn
        B.τ ×ˢ univ) :=
    Layer.piece_jointSmooth_auxJ_sub
      (Layer.piece_jointSmooth_auxJ_neg (Layer.piece_jointSmooth_auxJ_mul (hPMU M 1) hPMinvR))
      (Layer.piece_jointSmooth_auxJ_mul (Layer.piece_jointSmooth_auxJ_const hmu)
        (Layer.piece_jointSmooth_auxJ_sub hPMrc
          (Layer.piece_jointSmooth_auxJ_const (contDiffOn_const (c := (1 : ℝ))))))
  have ha6 : ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ -(B.PMgz M t x - B.gz t)))
      (Icc B.tIn B.τ ×ˢ univ) :=
    Layer.piece_jointSmooth_auxJ_neg
      (Layer.piece_jointSmooth_auxJ_sub hPMgz (Layer.piece_jointSmooth_auxJ_const hgz))
  have hq : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.quadG B R N Z j).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) :=
    Layer.piece_jointSmooth_auxJ_P_add
      (Layer.piece_jointSmooth_auxJ_P_dot (fun m ↦ hVj m) (fun m ↦
        pjw_s_pot_6_aux2_presGrad B R hwf N (hS j).1 m))
      (Layer.piece_jointSmooth_auxJ_P_dot (fun m ↦ hVs m) (fun m ↦
        pjw_s_pot_6_aux2_presGrad B R hwf N (hZ j).1 m))
  have hT1 : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.FtG_quad B R N Z j).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) := Layer.piece_jointSmooth_auxJ_P_Ppos hq
  have hT2 : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.FtG_taylor B R N Z j).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) :=
    Layer.piece_jointSmooth_auxJ_P_add (Layer.piece_jointSmooth_auxJ_P_smulFun (ha1 0) (hVj 0))
      (Layer.piece_jointSmooth_auxJ_P_smulFun (ha1 1) (hVj 1))
  have hT3 : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.FtG_frozen B R N Z j).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) :=
    Layer.piece_jointSmooth_auxJ_P_add (Layer.piece_jointSmooth_auxJ_P_smulFun (ha2 0) (hW 0))
      (Layer.piece_jointSmooth_auxJ_P_smulFun (ha2 1) (hW 1))
  have hT4 : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.FtG_transport B R N Z j).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) :=
    Layer.piece_jointSmooth_auxJ_P_add
      (Layer.piece_jointSmooth_auxJ_P_smulFun (ha3 0)
        (Layer.piece_jointSmooth_auxPGC (B := B.toBackground) hAU (hZ j).1 0))
      (Layer.piece_jointSmooth_auxJ_P_smulFun (ha3 1)
        (Layer.piece_jointSmooth_auxPGC (B := B.toBackground) hAU (hZ j).1 1))
  have hTh' : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.FtG B R N Z j).g l sl)) (Icc B.tIn B.τ ×ˢ univ)) :=
    Layer.piece_jointSmooth_auxJ_P_add
      (Layer.piece_jointSmooth_auxJ_P_add (Layer.piece_jointSmooth_auxJ_P_add hT1 hT2) hT3) hT4
  have hOTj := Layer.piece_jointSmooth_auxOT (B := B.toBackground) (hZ j).2
  have hOTs := Layer.piece_jointSmooth_auxOT (B := B.toBackground) (hS j).2
  have hqO : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.quadO B R N Z j).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) :=
    Layer.piece_jointSmooth_auxJ_P_add
      (Layer.piece_jointSmooth_auxJ_P_dot (fun m ↦ hVj m) (fun m ↦
        pjw_s_pot_6_aux2_presGrad B R hwf N hOTs m))
      (Layer.piece_jointSmooth_auxJ_P_dot (fun m ↦ hVs m) (fun m ↦
        pjw_s_pot_6_aux2_presGrad B R hwf N hOTj m))
  have hO1 : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.FtO_quad B R N Z j).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) := Layer.piece_jointSmooth_auxJ_P_Ppos hqO
  have hO2 : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.FtO_stretchQuad B R N Z j).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) :=
    Layer.piece_jointSmooth_auxJ_P_Ppos
      (Layer.piece_jointSmooth_auxJ_P_smulFun (Layer.piece_jointSmooth_auxJ_neg hPMinvR)
      (Layer.piece_jointSmooth_auxJ_P_add (Layer.piece_jointSmooth_auxJ_P_mul (hVj 1) hOTs)
        (Layer.piece_jointSmooth_auxJ_P_mul (hVs 1) hOTj)))
  have hO3 : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.FtO_Hline B R N Z j).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) :=
    Layer.piece_jointSmooth_auxJ_P_add
      (Layer.piece_jointSmooth_auxJ_P_add
        (Layer.piece_jointSmooth_auxJ_P_smulFun (Layer.piece_jointSmooth_auxJ_const (hH 0)) (hFr 0))
        (Layer.piece_jointSmooth_auxJ_P_smulFun
          (Layer.piece_jointSmooth_auxJ_const (hH 1)) (hFr 1)))
      (Layer.piece_jointSmooth_auxJ_P_smulFun (Layer.piece_jointSmooth_auxJ_const hOmC) (hFr 1))
  have hOab : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.FtO_advectBg B R N Z j).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) :=
    Layer.piece_jointSmooth_auxJ_P_add
      (Layer.piece_jointSmooth_auxJ_P_add (Layer.piece_jointSmooth_auxJ_P_smulFun (ha4 0) (hVj 0))
        (Layer.piece_jointSmooth_auxJ_P_smulFun (ha4 1) (hVj 1)))
      (Layer.piece_jointSmooth_auxJ_P_smulFun (Layer.piece_jointSmooth_auxJ_neg hPMOmR) (hVj 1))
  have hO4 : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.FtO_advTaylor B R N Z j).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) :=
    Layer.piece_jointSmooth_auxJ_P_add hOab (Layer.piece_jointSmooth_auxJ_P_neg hO3)
  have hO5 : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.FtO_transport B R N Z j).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) :=
    Layer.piece_jointSmooth_auxJ_P_add
      (Layer.piece_jointSmooth_auxJ_P_smulFun (ha3 0)
        (Layer.piece_jointSmooth_auxPGC (B := B.toBackground) hAU hOTj 0))
      (Layer.piece_jointSmooth_auxJ_P_smulFun (ha3 1)
        (Layer.piece_jointSmooth_auxPGC (B := B.toBackground) hAU hOTj 1))
  have hO6 : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.FtO_stretchV B R N Z j).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) := Layer.piece_jointSmooth_auxJ_P_smulFun ha5 hOTj
  have hO10 : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.FtO_gzNodal B R N Z j).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) :=
    Layer.piece_jointSmooth_auxJ_P_smulFun (Layer.piece_jointSmooth_auxJ_const hgz.neg) (hZ j).1
  have hO11 : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.FtO_gzTaylor B R N Z j).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) := Layer.piece_jointSmooth_auxJ_P_smulFun ha6 (hZ j).1
  have hO14 : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.FtO_bilinear B R N Z j).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) :=
    Layer.piece_jointSmooth_auxJ_P_Ppos
      (Layer.piece_jointSmooth_auxJ_P_smulFun (Layer.piece_jointSmooth_auxJ_neg hPMinvR3)
      (pjw_s_pot_6_aux2_presGrad B R hwf N
        (Layer.piece_jointSmooth_auxJ_P_mul (hZ j).1
          (Layer.piece_jointSmooth_auxJ_P_add (hS (j - 1)).1 (hS j).1)) 0))
  have hOm' : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.FtOTrig B R N Z j).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) :=
    Layer.piece_jointSmooth_auxJ_P_add
      (Layer.piece_jointSmooth_auxJ_P_add (Layer.piece_jointSmooth_auxJ_P_add
      (Layer.piece_jointSmooth_auxJ_P_add
        (Layer.piece_jointSmooth_auxJ_P_add (Layer.piece_jointSmooth_auxJ_P_add
      (Layer.piece_jointSmooth_auxJ_P_add
        (Layer.piece_jointSmooth_auxJ_P_add (Layer.piece_jointSmooth_auxJ_P_add
      (Layer.piece_jointSmooth_auxJ_P_add (Layer.piece_jointSmooth_auxJ_P_add hO1 hO2) hO3)
        hO4) hO5)
        hO6) hTqJ) hTqC)
      hTqE) hO10) hO11) hO14
  exact ⟨hTh', Layer.piece_jointSmooth_auxTO (B := B.toBackground) hOm'⟩

/-- The recentred velocity law of a jointly smooth vorticity supported in the disc of radius
`ρ ≤ R₀ / 2` is jointly smooth on the region `r > 0`. -/
theorem pjw_s_pot_6_auxv_KN {g : RingGeom} {B : NodeBackground g} (hwf : B.WellFormed)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (f : ℝ → R2 → ℝ) (hf : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc B.tIn B.τ ×ˢ univ))
    {ρ : ℝ} (hρ : ρ ≤ g.R₀ / 2)
    (hfs : ∀ t ∈ Icc B.tIn B.τ, tsupport (f t) ⊆ Metric.closedBall (0 : R2) ρ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ KN Kop (B.xc z.1) (f z.1) z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
  have hxc : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ) := hwf.smoothxc
  have hR : g.R₀ < g.r₀ := by linarith [g.R₀_le, g.r₀_pos, g.R₀_pos]
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (z.1, z.2 - B.xc z.1)) (Icc B.tIn B.τ ×ˢ univ) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.sub (hxc.comp contDiffOn_fst fun z hz ↦ hz.1))
  have hOm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 (z.2 - B.xc z.1)) (Icc B.tIn B.τ ×ˢ univ) :=
    hf.comp h1 fun z hz ↦ ⟨hz.1, mem_univ _⟩
  have hOs : ∀ t ∈ Icc B.tIn B.τ, tsupport (fun y ↦ f t (y - B.xc t)) ⊆
      Metric.closedBall (0 : R2) g.R₀ := by
    intro t ht
    have hnode : ‖B.xc t‖ ≤ g.R₀ / 2 := hwf.node_ok t ht
    refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    have hy' : y - B.xc t ∈ tsupport (f t) := subset_tsupport _ hy
    have h1 : ‖y - B.xc t‖ ≤ ρ := mem_closedBall_zero_iff.1 (hfs t ht hy')
    rw [mem_closedBall_zero_iff]
    calc ‖y‖ = ‖(y - B.xc t) + B.xc t‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - B.xc t‖ + ‖B.xc t‖ := norm_add_le _ _
      _ ≤ g.R₀ := by linarith
  have hKf := pjw_s_pot_6_aux2_K_closed_era g.r₀ Kop hK B.tIn B.τ g.R₀ hwf.tIn_lt hR
    (fun t y ↦ f t (y - B.xc t)) hOm hOs
  have h2' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (z.1, B.xc z.1 + z.2)) (Icc B.tIn B.τ ×ˢ univ) :=
    contDiffOn_fst.prodMk ((hxc.comp contDiffOn_fst fun _ ↦ And.left).add contDiffOn_snd)
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (z.1, B.xc z.1 + z.2))
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    h2'.mono fun z hz ↦ ⟨hz.1, mem_univ _⟩
  have hmaps : Set.MapsTo (fun z : ℝ × R2 ↦ (z.1, B.xc z.1 + z.2))
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)}
        (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane g.r₀) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have h : 0 < g.radN (B.xc z.1) z.2 := hz.2
    change -g.r₀ < (B.xc z.1 + z.2) 1
    have h' : 0 < g.r₀ + (B.xc z.1 + z.2) 1 := h
    linarith
  exact hKf.comp h2 hmaps

/-- Directional derivatives of a jointly smooth complex field are jointly smooth. -/
private theorem pjw_s_pot_6_auxv_fderivC {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {A : Set α} (hA : UniqueDiffOn ℝ A) (a : α → R2 → ℂ)
    (ha : ContDiffOn ℝ ∞ (fun z : α × R2 ↦ a z.1 z.2) (A ×ˢ univ)) (v : R2) :
    ContDiffOn ℝ ∞ (fun z : α × R2 ↦ fderiv ℝ (a z.1) z.2 v) (A ×ˢ univ) := by
  set G : α × R2 → ℂ := fun z ↦ a z.1 z.2
  set S : Set (α × R2) := A ×ˢ univ
  have hU : UniqueDiffOn ℝ S := hA.prod uniqueDiffOn_univ
  have h1 : ∀ t ∈ A, ∀ x : R2,
      HasFDerivAt (a t) ((fderivWithin ℝ G S (t, x)).comp (ContinuousLinearMap.inr ℝ α R2)) x := by
    intro t ht x
    have hd : HasFDerivWithinAt G (fderivWithin ℝ G S (t, x)) S (t, x) :=
      (ha.differentiableOn (by simp) (t, x) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun y : R2 ↦ ((t, y) : α × R2))
        (ContinuousLinearMap.inr ℝ α R2) univ x :=
      (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
    exact (hd.comp x h2 (fun y _ ↦ ⟨ht, mem_univ _⟩)).hasFDerivAt_of_univ
  have hD : ContDiffOn ℝ ∞ (fun z ↦
      (fderivWithin ℝ G S z).comp (ContinuousLinearMap.inr ℝ α R2) v) S :=
    (((contDiffOn_infty_iff_fderivWithin hU).1 ha).2.clm_comp contDiffOn_const).clm_apply
      contDiffOn_const
  refine hD.congr ?_
  rintro ⟨t, x⟩ ⟨ht, -⟩
  change fderiv ℝ (a t) x v = _
  rw [(h1 t ht x).fderiv]

/-- Complex partial derivatives of a jointly smooth complex field are jointly smooth. -/
private theorem pjw_s_pot_6_auxv_pdC {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {A : Set α} (hA : UniqueDiffOn ℝ A) (a : α → R2 → ℂ)
    (ha : ContDiffOn ℝ ∞ (fun z : α × R2 ↦ a z.1 z.2) (A ×ˢ univ)) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : α × R2 ↦ Layer.pdC i (a z.1) z.2) (A ×ˢ univ) :=
  pjw_s_pot_6_auxv_fderivC hA a ha (e i)

/-- The node radius is jointly smooth in time and offset. -/
private theorem pjw_s_pot_6_auxv_radN {g : RingGeom} {B : NodeBackground g} (hwf : B.WellFormed) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ g.radN (B.xc t) x)) (Icc B.tIn B.τ ×ˢ univ) := by
  have hxc : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ) := hwf.smoothxc
  have h : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g.r₀ + ((B.xc z.1) 1 + z.2 1))
      (Icc B.tIn B.τ ×ˢ univ) :=
    contDiffOn_const.add
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp_contDiffOn
        (hxc.comp contDiffOn_fst fun _ ↦ And.left)).add
       ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp_contDiffOn contDiffOn_snd))
  refine h.congr fun z _ ↦ ?_
  simp [Function.uncurry, RingGeom.radN, RingGeom.rad, Ring3D.rr]

/-- The amplitude terms of a jointly smooth envelope supported in a fixed disc are jointly smooth.
-/
private theorem pjw_s_pot_6_auxv_aRingJ {g : RingGeom} {B : NodeBackground g} (hwf : B.WellFormed)
    (X : ℝ → R2 → ℝ) (hX : ContDiffOn ℝ ∞ (Function.uncurry X) (Icc B.tIn B.τ ×ˢ univ))
    (N : ℝ) (hN : N ≠ 0) {r : ℝ} (hr : 0 < r)
    (hpos : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < Layer.gradSq (X t) x)
    (hrad : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < g.radN (B.xc t) x)
    {gf : ℝ → R2 → ℝ} (hg : ContDiffOn ℝ ∞ (Function.uncurry gf) (Icc B.tIn B.τ ×ˢ univ))
    (hgs : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) r, gf t x = 0)
    (l : ℕ) (hl : 1 ≤ l) :
    ∀ k, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        aRing g (B.xc z.1) N (fun y ↦ (l : ℝ) * X z.1 y) (gf z.1) k z.2) (Icc B.tIn
          B.τ ×ˢ univ) := by
  have hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hwf.tIn_lt
  have hφ : ContDiffOn ℝ ∞ (Function.uncurry (fun t y ↦ (l : ℝ) * X t y)) (Icc B.tIn B.τ ×ˢ univ) :=
    Layer.piece_jointSmooth_auxJ_smul (contDiffOn_const (c := (l : ℝ))) hX
  have hp : ∀ i : Fin 2, ContDiffOn ℝ ∞
      (Function.uncurry (fun t x ↦ pd i (fun y ↦ (l : ℝ) * X t y) x))
      (Icc B.tIn B.τ ×ˢ univ) := fun i ↦ Layer.piece_jointSmooth_auxJ_pderiv hAU i hφ
  have hlap : ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Layer.lap (fun y ↦ (l : ℝ) * X t y) x))
      (Icc B.tIn B.τ ×ˢ univ) :=
    Layer.piece_jointSmooth_auxJ_add (Layer.piece_jointSmooth_auxJ_pderiv hAU 0 (hp 0))
      (Layer.piece_jointSmooth_auxJ_pderiv hAU 1 (hp 1))
  have hgsq :
      ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * X t y) x))
      (Icc B.tIn B.τ ×ˢ univ) := by
    have h := Layer.piece_jointSmooth_auxJ_smul (contDiffOn_const (c := N ^ 2))
      (Layer.piece_jointSmooth_auxJ_add (Layer.piece_jointSmooth_auxJ_mul (hp 0) (hp 0))
        (Layer.piece_jointSmooth_auxJ_mul (hp 1) (hp 1)))
    refine Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_) h
    funext x
    simp only [Layer.gradSq, sq]
  have hradN := pjw_s_pot_6_auxv_radN hwf
  have hpd : ∀ t ∈ Icc B.tIn B.τ, ∀ (i : Fin 2) (x : R2),
      pd i (fun y ↦ (l : ℝ) * X t y) x = (l : ℝ) * pd i (X t) x := by
    intro t ht i x
    have hd : DifferentiableAt ℝ (X t) x :=
      ((Layer.piece_jointSmooth_auxJ_slice hX t ht).differentiable (by simp)).differentiableAt
    change fderiv ℝ (fun y ↦ (l : ℝ) * X t y) x (e i) = (l : ℝ) * fderiv ℝ (X t) x (e i)
    rw [(hd.hasFDerivAt.const_mul (l : ℝ)).fderiv]
    simp [smul_eq_mul]
  have hposφ : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r),
      0 < N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * X t y) x := by
    intro t ht x hx
    have h1 := hpos t ht x hx
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
    unfold Layer.gradSq at h1 ⊢
    rw [hpd t ht 0 x, hpd t ht 1 x]
    have : 0 < N ^ 2 := by positivity
    nlinarith [mul_pos this (mul_pos (mul_pos hl0 hl0) h1)]
  let χ : ContDiffBump (0 : R2) := ⟨r, 3 * r / 2, hr, by linarith⟩
  have hχ1 : ∀ x ∈ Metric.closedBall (0 : R2) r, χ x = 1 := fun x hx ↦ χ.one_of_mem_closedBall hx
  have hχ0 : ∀ x, x ∉ Metric.ball (0 : R2) (2 * r) → χ x = 0 := fun x hx ↦
    χ.zero_of_le_dist
      (by rw [Metric.mem_ball] at hx; change 3 * r / 2 ≤ dist x 0; linarith [not_lt.mp hx])
  have hDn : ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
      χ x * (N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * X t y) x) +
        (1 - χ x))) (Icc B.tIn B.τ ×ˢ univ) :=
    Layer.piece_jointSmooth_auxJ_add (Layer.piece_jointSmooth_auxJ_mul
      (Layer.piece_jointSmooth_auxJ_xonly (A := Icc B.tIn B.τ) χ.contDiff) hgsq)
      (Layer.piece_jointSmooth_auxJ_xonly (A := Icc B.tIn B.τ) (contDiff_const.sub χ.contDiff))
  have hDn0 : ∀ t ∈ Icc B.tIn B.τ, ∀ x,
      χ x * (N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * X t y) x) + (1 - χ x) ≠ 0 := by
    intro t ht x
    by_cases hx : x ∈ Metric.ball (0 : R2) (2 * r)
    · have ha := hposφ t ht x hx
      by_cases hc : χ x = 0
      · rw [hc]; norm_num
      · have hcp : 0 < χ x := lt_of_le_of_ne χ.nonneg (Ne.symm hc)
        have hc1 : χ x ≤ 1 := χ.le_one
        nlinarith [mul_pos hcp ha]
    · rw [hχ0 x hx]; norm_num
  have hDeq : ∀ t (x : R2), x ∈ Metric.closedBall (0 : R2) r →
      N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * X t y) x =
        χ x * (N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * X t y) x) + (1 - χ x) := by grind
  have hEn : ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
      χ x * g.radN (B.xc t) x + (1 - χ x))) (Icc B.tIn B.τ ×ˢ univ) :=
    Layer.piece_jointSmooth_auxJ_add (Layer.piece_jointSmooth_auxJ_mul
      (Layer.piece_jointSmooth_auxJ_xonly (A := Icc B.tIn B.τ) χ.contDiff) hradN)
      (Layer.piece_jointSmooth_auxJ_xonly (A := Icc B.tIn B.τ) (contDiff_const.sub χ.contDiff))
  have hEn0 : ∀ t ∈ Icc B.tIn B.τ, ∀ x, χ x * g.radN (B.xc t) x + (1 - χ x) ≠ 0 := by
    intro t ht x
    by_cases hx : x ∈ Metric.ball (0 : R2) (2 * r)
    · have ha := hrad t ht x hx
      by_cases hc : χ x = 0
      · rw [hc]; norm_num
      · have hcp : 0 < χ x := lt_of_le_of_ne χ.nonneg (Ne.symm hc)
        have hc1 : χ x ≤ 1 := χ.le_one
        nlinarith [mul_pos hcp ha]
    · rw [hχ0 x hx]; norm_num
  have hEeq : ∀ t (x : R2), x ∈ Metric.closedBall (0 : R2) r →
      g.radN (B.xc t) x = χ x * g.radN (B.xc t) x + (1 - χ x) := by grind
  have hK : IsClosed (Metric.closedBall (0 : R2) r) := Metric.isClosed_closedBall
  have hsupp : ∀ t ∈ Icc B.tIn B.τ, ∀ k, ∀ x ∉ Metric.closedBall (0 : R2) r,
      aRing g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) (gf t) k x = 0 :=
    fun t ht ↦ aRing_eq_zero_off hK (hgs t ht) g (B.xc t) N _
  have cφ : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      ((pd i (fun y ↦ (l : ℝ) * X z.1 y) z.2 : ℝ) : ℂ))
      (Icc B.tIn B.τ ×ˢ univ) := fun i ↦
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hp i)).congr fun z _ ↦ rfl
  have cLap : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      ((Layer.lap (fun y ↦ (l : ℝ) * X z.1 y) z.2 : ℝ) : ℂ))
      (Icc B.tIn B.τ ×ˢ univ) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hlap).congr fun z _ ↦ rfl
  have cDinv : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      (((χ z.2 * (N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * X z.1 y) z.2) + (1 - χ z.2))⁻¹ : ℝ) : ℂ))
      (Icc B.tIn B.τ ×ˢ univ) := by
    have h := hDn.inv fun z hz ↦ hDn0 z.1 hz.1 z.2
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn h).congr fun z _ ↦ rfl
  have cEinv : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      (((χ z.2 * g.radN (B.xc z.1) z.2 + (1 - χ z.2))⁻¹ : ℝ) : ℂ)) (Icc B.tIn B.τ ×ˢ univ) := by
    have h := hEn.inv fun z hz ↦ hEn0 z.1 hz.1 z.2
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn h).congr fun z _ ↦ rfl
  intro k
  induction k with
  | zero =>
      have hq :=
        Layer.piece_jointSmooth_auxJ_div (Layer.piece_jointSmooth_auxJ_mul hradN hg) hDn hDn0
      have cq := Complex.ofRealCLM.contDiff.comp_contDiffOn hq
      refine cq.congr ?_
      rintro ⟨t, x⟩ ⟨ht, -⟩
      change aRing g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) (gf t) 0 x = _
      simp only [aRing, Function.comp_apply, Function.uncurry, Complex.ofRealCLM_apply]
      by_cases hx : x ∈ Metric.closedBall (0 : R2) r
      · rw [← hDeq t x hx]; push_cast; ring
      · rw [hgs t ht x hx]; simp
  | succ k ih =>
      have cA : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
          aRing g (B.xc z.1) N (fun y ↦ (l : ℝ) * X z.1 y) (gf z.1) k z.2) (Icc B.tIn
            B.τ ×ˢ univ) := ih
      have cP : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
          Layer.pdC i (aRing g (B.xc z.1) N (fun y ↦ (l : ℝ) * X z.1 y) (gf z.1) k) z.2) (Icc B.tIn
            B.τ ×ˢ univ) :=
        fun i ↦ pjw_s_pot_6_auxv_pdC hAU
          (fun t x ↦ aRing g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) (gf t) k x) ih i
      have cPP : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
          Layer.pdC i
            (Layer.pdC j (aRing g (B.xc z.1) N (fun y ↦ (l : ℝ) * X z.1 y) (gf z.1) k)) z.2)
          (Icc B.tIn B.τ ×ˢ univ) :=
        fun i j ↦ pjw_s_pot_6_auxv_pdC hAU
          (fun t x ↦ Layer.pdC j (aRing g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) (gf t) k) x) (cP j) i
      have cnum : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
          (Layer.pdC 0 (Layer.pdC 0
            (aRing g (B.xc z.1) N (fun y ↦ (l : ℝ) * X z.1 y) (gf z.1) k)) z.2
            + Layer.pdC 1 (Layer.pdC 1
              (aRing g (B.xc z.1) N (fun y ↦ (l : ℝ) * X z.1 y) (gf z.1) k)) z.2
            + 2 * Complex.I * N *
              (((pd 0 (fun y ↦ (l : ℝ) * X z.1 y) z.2 : ℝ) : ℂ) *
                  Layer.pdC 0 (aRing g (B.xc z.1) N (fun y ↦ (l : ℝ) * X z.1 y) (gf z.1) k) z.2
                + ((pd 1 (fun y ↦ (l : ℝ) * X z.1 y) z.2 : ℝ) : ℂ) *
                  Layer.pdC 1 (aRing g (B.xc z.1) N (fun y ↦ (l : ℝ) * X z.1 y) (gf z.1) k) z.2)
            + Complex.I * N * aRing g (B.xc z.1) N (fun y ↦ (l : ℝ) * X z.1 y) (gf z.1) k z.2 *
              ((Layer.lap (fun y ↦ (l : ℝ) * X z.1 y) z.2 : ℝ) : ℂ))
          - (((χ z.2 * g.radN (B.xc z.1) z.2 + (1 - χ z.2))⁻¹ : ℝ) : ℂ) *
            (Layer.pdC 1 (aRing g (B.xc z.1) N (fun y ↦ (l : ℝ) * X z.1 y) (gf z.1) k) z.2
              + Complex.I * N * ((pd 1 (fun y ↦ (l : ℝ) * X z.1 y) z.2 : ℝ) : ℂ) *
                aRing g (B.xc z.1) N (fun y ↦ (l : ℝ) * X z.1 y) (gf z.1) k z.2))
          (Icc B.tIn B.τ ×ˢ univ) :=
        ((((cPP 0 0).add (cPP 1 1)).add
          (contDiffOn_const.mul (((cφ 0).mul (cP 0)).add ((cφ 1).mul (cP 1))))).add
          ((contDiffOn_const.mul cA).mul cLap)).sub
          (cEinv.mul ((cP 1).add ((contDiffOn_const.mul (cφ 1)).mul cA)))
      have cq := cnum.mul cDinv
      refine (cq.congr ?_)
      rintro ⟨t, x⟩ ⟨ht, -⟩
      change aRing g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) (gf t) (k + 1) x = _
      dsimp only
      by_cases hx : x ∈ Metric.closedBall (0 : R2) r
      · simp only [aRing, TLop, Layer.parT, Layer.lapC]
        rw [← hDeq t x hx, ← hEeq t x hx, div_eq_mul_inv, ← Complex.ofReal_inv]
      · have h0 := hsupp t ht k x hx
        have h1 : ∀ i, Layer.pdC i (aRing g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) (gf t) k) x =
            0 := fun i ↦ by
          change fderiv ℝ _ x (e i) = 0
          rw [Layer.fderiv_eq_zero_of_eq_zero_off hK (hsupp t ht k) x hx]; simp
        have h2 :
            ∀ i j, Layer.pdC i (Layer.pdC j (aRing g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) (gf t) k))
            x = 0 :=
          fun i j ↦ by
            change fderiv ℝ _ x (e i) = 0
            rw [Layer.fderiv_eq_zero_of_eq_zero_off hK (fun y hy ↦ ?_) x hx]
            · simp
            · change fderiv ℝ _ y (e j) = 0
              rw [Layer.fderiv_eq_zero_of_eq_zero_off hK (hsupp t ht k) y hy]; simp
        rw [hsupp t ht (k + 1) x hx]
        simp [h0, h1 0, h1 1, h2 0 0, h2 1 1]

/-- The explicit packet velocity of the zeroth harmonic vanishes. -/
private theorem pjw_s_pot_6_auxv_vK0 (rg : RingGeom) (xc : R2) (X : ℝ → R2 → ℝ) (N ϑ : ℝ)
    (gg : R2 → ℝ) (K : ℕ)
    (t : ℝ) (x : R2) :
    vKRing rg xc N (fun y ↦ ((0 : ℕ) : ℝ) * X t y) ϑ gg K x = 0 := by
  have hφ : (fun y : R2 ↦ ((0 : ℕ) : ℝ) * X t y) = fun _ ↦ (0 : ℝ) := by funext y; simp
  have hgs : ∀ y : R2, Layer.gradSq (fun _ : R2 ↦ (0 : ℝ)) y = 0 := fun y ↦ by
    simp [Layer.gradSq, pd]
  have hA : ∀ k : ℕ, aRing rg xc N (fun _ : R2 ↦ (0 : ℝ)) gg k = fun _ ↦ 0 := by
    intro k
    induction k with
    | zero => funext y; simp [aRing, hgs y]
    | succ k _ => funext y; simp [aRing, hgs y]
  have hAK : ARing rg xc N (fun _ : R2 ↦ (0 : ℝ)) gg K = fun _ ↦ 0 := by
    funext y; unfold ARing; exact Finset.sum_eq_zero fun k _ ↦ by rw [hA k]
  have hψ : PsiK_ring rg xc N (fun _ : R2 ↦ (0 : ℝ)) ϑ gg K = fun _ ↦ 0 := by
    funext y; unfold PsiK_ring; rw [hAK]; simp
  rw [hφ]
  unfold vKRing
  rw [hψ]
  ext i
  fin_cases i <;> simp [perpGrad, pd, e]

/-- With frequency `N = 0` every term of the ring amplitude divides by `0`, so the packet velocity
vanishes. -/
private theorem pjw_s_pot_6_auxv_vK_freq_zero (rg : RingGeom) (xc : R2) (φl : R2 → ℝ) (ϑ : ℝ)
    (gg : R2 → ℝ) (K : ℕ) (x : R2) :
    vKRing rg xc 0 φl ϑ gg K x = 0 := by
  have hA : ∀ k : ℕ, aRing rg xc 0 φl gg k = fun _ ↦ 0 := by
    intro k
    cases k <;> funext y <;> simp [aRing]
  have hψ : PsiK_ring rg xc 0 φl ϑ gg K = fun _ ↦ 0 := by
    funext y; unfold PsiK_ring ARing; simp [hA]
  unfold vKRing
  rw [hψ]
  ext i
  fin_cases i <;> simp [perpGrad, pd, e]

/-- A zero envelope has zero ring amplitude, so its packet velocity vanishes. -/
private theorem pjw_s_pot_6_auxv_vK_envelope_zero (rg : RingGeom) (xc : R2) (N : ℝ) (φl : R2 → ℝ)
    (ϑ : ℝ) (K : ℕ) (x : R2) :
    vKRing rg xc N φl ϑ (fun _ ↦ 0) K x = 0 := by
  have h0 : ∀ i, Layer.pdC i (fun _ : R2 ↦ (0 : ℂ)) = fun _ ↦ 0 := fun i ↦ by
    funext y; simp [Layer.pdC]
  have hT : ∀ y, TLop rg xc N φl (fun _ ↦ 0) y = 0 := fun y ↦ by
    simp [TLop, Layer.parT, Layer.lapC, h0]
  have hA : ∀ k : ℕ, aRing rg xc N φl (fun _ ↦ 0) k = fun _ ↦ 0 := by
    intro k
    induction k with
    | zero => funext y; simp [aRing]
    | succ k ih => funext y; simp [aRing, ih, hT]
  have hψ : PsiK_ring rg xc N φl ϑ (fun _ ↦ 0) K = fun _ ↦ 0 := by
    funext y; unfold PsiK_ring ARing; simp [hA]
  unfold vKRing
  rw [hψ]
  ext i
  fin_cases i <;> simp [perpGrad, pd, e]

/-- The truncated stream function and the explicit packet velocity of a jointly smooth envelope are
jointly smooth. -/
private theorem pjw_s_pot_6_auxv_vK {g : RingGeom} {B : NodeBackground g} (hwf : B.WellFormed)
    (X : ℝ → R2 → ℝ) (hX : ContDiffOn ℝ ∞ (Function.uncurry X) (Icc B.tIn B.τ ×ˢ univ))
    (N : ℝ) (hN : N ≠ 0) {r : ℝ} (hr : 0 < r)
    (hpos : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < Layer.gradSq (X t) x)
    (hrad : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < g.radN (B.xc t) x)
    {gf : ℝ → R2 → ℝ} (hg : ContDiffOn ℝ ∞ (Function.uncurry gf) (Icc B.tIn B.τ ×ˢ univ))
    (hgs : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) r, gf t x = 0)
    (l : ℕ) (hl : 1 ≤ l) (K : ℕ) (ϑ : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        PsiK_ring g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) ϑ (gf t) K x)) (Icc B.tIn B.τ ×ˢ univ) ∧
      ∀ i : Fin 2, ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        vKRing g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) ϑ (gf t) K x i)) (Icc B.tIn
          B.τ ×ˢ univ) := by
  have hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hwf.tIn_lt
  have main := pjw_s_pot_6_auxv_aRingJ hwf X hX N hN hr hpos hrad hg hgs l hl
  have hK : IsClosed (Metric.closedBall (0 : R2) r) := Metric.isClosed_closedBall
  have hsupp : ∀ t ∈ Icc B.tIn B.τ, ∀ k, ∀ x ∉ Metric.closedBall (0 : R2) r,
      aRing g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) (gf t) k x = 0 :=
    fun t ht ↦ aRing_eq_zero_off hK (hgs t ht) g (B.xc t) N _
  have cAK : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      ARing g (B.xc z.1) N (fun y ↦ (l : ℝ) * X z.1 y) (gf z.1) K z.2) (Icc B.tIn B.τ ×ˢ univ) := by
    unfold ARing
    exact ContDiffOn.sum fun k _ ↦ main k
  have hθ : ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ N * ((l : ℝ) * X t x) + ϑ))
      (Icc B.tIn B.τ ×ˢ univ) :=
    Layer.piece_jointSmooth_auxJ_add (Layer.piece_jointSmooth_auxJ_smul (contDiffOn_const (c := N))
      (Layer.piece_jointSmooth_auxJ_smul (contDiffOn_const (c := (l : ℝ))) hX))
      (Layer.piece_jointSmooth_auxJ_const (A := Icc B.tIn B.τ) (contDiffOn_const (c := ϑ)))
  have cθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      Complex.exp (Complex.I * ((N * ((l : ℝ) * X z.1 z.2) + ϑ : ℝ) : ℂ))) (Icc B.tIn
        B.τ ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((N * ((l : ℝ) * X z.1 z.2) + ϑ : ℝ) : ℂ))
        (Icc B.tIn B.τ ×ˢ univ) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hθ).congr fun z _ ↦ rfl
    exact Complex.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul h1)
  have hΨ : ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
      PsiK_ring g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) ϑ (gf t) K x)) (Icc B.tIn B.τ ×ˢ univ) :=
    (Complex.reCLM.contDiff.comp_contDiffOn (cAK.mul cθ)).congr fun z _ ↦ rfl
  have hΨ0 : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) r,
      PsiK_ring g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) ϑ (gf t) K x = 0 := by
    intro t ht x hx
    have hA : ARing g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) (gf t) K x = 0 := by
      unfold ARing
      exact Finset.sum_eq_zero fun k _ ↦ hsupp t ht k x hx
    simp [PsiK_ring, hA]
  have hpd0 : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) r, ∀ i : Fin 2,
      pd i (PsiK_ring g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) ϑ (gf t) K) x = 0 := by
    intro t ht x hx i
    change fderiv ℝ _ x (e i) = 0
    rw [Layer.fderiv_eq_zero_of_eq_zero_off hK (hΨ0 t ht) x hx]; simp
  have hpdΨ : ∀ i : Fin 2, ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
      pd i (PsiK_ring g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) ϑ (gf t) K) x)) (Icc B.tIn
        B.τ ×ˢ univ) :=
    fun i ↦ Layer.piece_jointSmooth_auxJ_pderiv hAU i hΨ
  have hpc : ∀ i : Fin 2, ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
      perpGrad (PsiK_ring g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) ϑ (gf t) K) x i)) (Icc B.tIn
        B.τ ×ˢ univ) := by
    intro i
    fin_cases i
    · exact Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [perpGrad, e])
        (Layer.piece_jointSmooth_auxJ_neg (hpdΨ 1))
    · exact Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [perpGrad, e]) (hpdΨ 0)
  have hradN := pjw_s_pot_6_auxv_radN hwf
  let χ : ContDiffBump (0 : R2) := ⟨r, 3 * r / 2, hr, by linarith⟩
  have hχ1 : ∀ x ∈ Metric.closedBall (0 : R2) r, χ x = 1 := fun x hx ↦ χ.one_of_mem_closedBall hx
  have hχ0 : ∀ x, x ∉ Metric.ball (0 : R2) (2 * r) → χ x = 0 := fun x hx ↦
    χ.zero_of_le_dist
      (by rw [Metric.mem_ball] at hx; change 3 * r / 2 ≤ dist x 0; linarith [not_lt.mp hx])
  have hEn : ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
      χ x * g.radN (B.xc t) x + (1 - χ x))) (Icc B.tIn B.τ ×ˢ univ) :=
    Layer.piece_jointSmooth_auxJ_add (Layer.piece_jointSmooth_auxJ_mul
      (Layer.piece_jointSmooth_auxJ_xonly (A := Icc B.tIn B.τ) χ.contDiff) hradN)
      (Layer.piece_jointSmooth_auxJ_xonly (A := Icc B.tIn B.τ) (contDiff_const.sub χ.contDiff))
  have hEn0 : ∀ t ∈ Icc B.tIn B.τ, ∀ x, χ x * g.radN (B.xc t) x + (1 - χ x) ≠ 0 := by
    intro t ht x
    by_cases hx : x ∈ Metric.ball (0 : R2) (2 * r)
    · have ha := hrad t ht x hx
      by_cases hc : χ x = 0
      · rw [hc]; norm_num
      · have hcp : 0 < χ x := lt_of_le_of_ne χ.nonneg (Ne.symm hc)
        have hc1 : χ x ≤ 1 := χ.le_one
        nlinarith [mul_pos hcp ha]
    · rw [hχ0 x hx]; norm_num
  have hEeq : ∀ t (x : R2), x ∈ Metric.closedBall (0 : R2) r →
      g.radN (B.xc t) x = χ x * g.radN (B.xc t) x + (1 - χ x) := by grind
  refine ⟨hΨ, fun i ↦ ?_⟩
  have h := Layer.piece_jointSmooth_auxJ_neg (Layer.piece_jointSmooth_auxJ_div (hpc i) hEn hEn0)
  refine Layer.piece_jointSmooth_auxJ_congr (fun t ht ↦ ?_) h
  funext x
  show vKRing g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) ϑ (gf t) K x i = _
  simp only [vKRing, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ Metric.closedBall (0 : R2) r
  · rw [← hEeq t x hx, inv_mul_eq_div]
  · have hz : perpGrad (PsiK_ring g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) ϑ (gf t) K) x = 0 := by
      simp [perpGrad, hpd0 t ht x hx]
    simp [hz]

/-- The model velocity field of a presentation with jointly smooth envelopes supported in a fixed
disc is jointly smooth. -/
theorem pjw_s_pot_6_auxv_vMfun {g : RingGeom} {B : NodeBackground g} (hwf : B.WellFormed)
    {κ : ℝ} {M : ℕ}
    (R : NodeRecipeKin κ M B) (hX : ContDiffOn ℝ ∞ (Function.uncurry R.X) (Icc B.tIn B.τ ×ˢ univ))
    (N : ℝ) {r : ℝ}
    (hpos : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < Layer.gradSq (R.X t) x)
    (hrad : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < g.radN (B.xc t) x)
    {P : Analysis.Pres} (h : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry (P.g l sl)) (Icc B.tIn B.τ ×ˢ univ))
    (hs : ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
      ∀ x ∉ Metric.closedBall (0 : R2) r, P.g l sl t x = 0) :
    ∀ i : Fin 2, ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Def46r.vMfun B R N P t x i))
      (Icc B.tIn B.τ ×ˢ univ) := by
  intro i
  have hterm : ∀ (l : ℕ) (q : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
      vKRing g (B.xc t) N (fun y ↦ (l : ℝ) * R.X t y) (Analysis.slotPhase q) (P.g l q t) M x i))
      (Icc B.tIn B.τ ×ˢ univ) := by
    intro l q
    rcases le_or_gt r 0 with hr0 | hr
    · -- For `r ≤ 0` the envelopes vanish off `0`, hence everywhere by continuity.
      refine Layer.piece_jointSmooth_auxJ_congr (fun t ht ↦ ?_)
          (Layer.piece_jointSmooth_auxJ_zero2 _)
      have hc : Continuous fun x ↦ P.g l q t x :=
        continuousOn_univ.1 ((h l q).continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn (fun x _ ↦ ⟨ht, mem_univ x⟩))
      have hzero : P.g l q t = fun _ ↦ 0 := by
        refine Continuous.ext_on (dense_compl_singleton (0 : R2)) hc continuous_const
          (fun x hx ↦ hs t ht l q x fun hxb ↦ hx ?_)
        rw [Metric.mem_closedBall, dist_zero_right] at hxb
        exact norm_le_zero_iff.1 (hxb.trans hr0)
      funext x
      rw [hzero, pjw_s_pot_6_auxv_vK_envelope_zero]
      rfl
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · refine Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_)
          (Layer.piece_jointSmooth_auxJ_zero2 _)
      funext x
      rw [pjw_s_pot_6_auxv_vK0]
      rfl
    · by_cases hN : N = 0
      · subst hN
        refine Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_)
            (Layer.piece_jointSmooth_auxJ_zero2 _)
        funext x
        rw [pjw_s_pot_6_auxv_vK_freq_zero]
        rfl
      exact (pjw_s_pot_6_auxv_vK hwf R.X hX N hN hr hpos hrad (h l q)
          (fun t ht x hx ↦ hs t ht l q x hx) l hl M
        (Analysis.slotPhase q)).2 i
  have hsum := Layer.piece_jointSmooth_auxJ_sum (Finset.range (P.L + 1)) (fun l _ ↦
    Layer.piece_jointSmooth_auxJ_sum (Finset.univ : Finset (Fin 2)) (fun q _ ↦ hterm l q))
  refine Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_) hsum
  funext x
  simp only [Def46r.vMfun, WithLp.ofLp_sum, Finset.sum_apply]

/-- A jointly smooth nonvanishing stand-in for the node radius that equals it on the closed ball of
radius `r`. -/
private theorem pjw_s_pot_6_auxv_weightJ {g : RingGeom} {B : NodeBackground g} (hwf : B.WellFormed)
    {r : ℝ} (hr : 0 < r)
    (hrad : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < g.radN (B.xc t) x) :
    ∃ E : ℝ → R2 → ℝ, ContDiffOn ℝ ∞ (Function.uncurry E) (Icc B.tIn B.τ ×ˢ univ) ∧
      (∀ t ∈ Icc B.tIn B.τ, ∀ x, E t x ≠ 0) ∧
      (∀ t, ∀ x ∈ Metric.closedBall (0 : R2) r, E t x = g.radN (B.xc t) x) := by
  have hradN := pjw_s_pot_6_auxv_radN hwf
  let χ : ContDiffBump (0 : R2) := ⟨r, 3 * r / 2, hr, by linarith⟩
  have hχ1 : ∀ x ∈ Metric.closedBall (0 : R2) r, χ x = 1 := fun x hx ↦ χ.one_of_mem_closedBall hx
  have hχ0 : ∀ x, x ∉ Metric.ball (0 : R2) (2 * r) → χ x = 0 := fun x hx ↦
    χ.zero_of_le_dist
      (by rw [Metric.mem_ball] at hx; change 3 * r / 2 ≤ dist x 0; linarith [not_lt.mp hx])
  refine ⟨fun t x ↦ χ x * g.radN (B.xc t) x + (1 - χ x), ?_, ?_, ?_⟩
  · exact Layer.piece_jointSmooth_auxJ_add (Layer.piece_jointSmooth_auxJ_mul
      (Layer.piece_jointSmooth_auxJ_xonly (A := Icc B.tIn B.τ) χ.contDiff) hradN)
      (Layer.piece_jointSmooth_auxJ_xonly (A := Icc B.tIn B.τ) (contDiff_const.sub χ.contDiff))
  · intro t ht x
    change χ x * g.radN (B.xc t) x + (1 - χ x) ≠ 0
    by_cases hx : x ∈ Metric.ball (0 : R2) (2 * r)
    · have ha := hrad t ht x hx
      by_cases hc : χ x = 0
      · rw [hc]; norm_num
      · have hcp : 0 < χ x := lt_of_le_of_ne χ.nonneg (Ne.symm hc)
        have hc1 : χ x ≤ 1 := χ.le_one
        nlinarith [mul_pos hcp ha]
    · rw [hχ0 x hx]; norm_num
  · intro t x hx
    change χ x * g.radN (B.xc t) x + (1 - χ x) = g.radN (B.xc t) x
    rw [hχ1 x hx]; ring

/-- The perpendicular gradient of a jointly smooth field is jointly smooth. -/
private theorem pjw_s_pot_6_auxv_perpGradJ {A : Set ℝ} (hA : UniqueDiffOn ℝ A) {F : ℝ → R2 → ℝ}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (A ×ˢ univ)) (m : Fin 2) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ perpGrad (F t) x m)) (A ×ˢ univ) := by
  fin_cases m
  · exact Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [perpGrad, e]; rfl)
      (Layer.piece_jointSmooth_auxJ_neg (Layer.piece_jointSmooth_auxJ_pderiv hA 1 hF))
  · exact Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [perpGrad, e]; rfl)
      (Layer.piece_jointSmooth_auxJ_pderiv hA 0 hF)

/-- The `sin` and `cos` velocity coefficients of a jointly smooth envelope are jointly smooth. -/
private theorem pjw_s_pot_6_auxv_vSC {g : RingGeom} {B : NodeBackground g} (hwf : B.WellFormed)
    (X : ℝ → R2 → ℝ) (hX : ContDiffOn ℝ ∞ (Function.uncurry X) (Icc B.tIn B.τ ×ˢ univ))
    (N : ℝ) (hN : N ≠ 0) {r : ℝ} (hr : 0 < r)
    (hpos : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < Layer.gradSq (X t) x)
    (hrad : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < g.radN (B.xc t) x)
    {gf : ℝ → R2 → ℝ} (hg : ContDiffOn ℝ ∞ (Function.uncurry gf) (Icc B.tIn B.τ ×ˢ univ))
    (hgs : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) r, gf t x = 0)
    (l : ℕ) (hl : 1 ≤ l) (K : ℕ) (m : Fin 2) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ vSRing g (B.xc t) N l (X t) (gf t) K x m))
      (Icc B.tIn B.τ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ vCRing g (B.xc t) N l (X t) (gf t) K x m))
      (Icc B.tIn B.τ ×ˢ univ) := by
  have hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hwf.tIn_lt
  have main := pjw_s_pot_6_auxv_aRingJ hwf X hX N hN hr hpos hrad hg hgs l hl
  have hK : IsClosed (Metric.closedBall (0 : R2) r) := Metric.isClosed_closedBall
  have hsupp : ∀ t ∈ Icc B.tIn B.τ, ∀ k, ∀ x ∉ Metric.closedBall (0 : R2) r,
      aRing g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) (gf t) k x = 0 :=
    fun t ht ↦ aRing_eq_zero_off hK (hgs t ht) g (B.xc t) N _
  have cAK : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      ARing g (B.xc z.1) N (fun y ↦ (l : ℝ) * X z.1 y) (gf z.1) K z.2) (Icc B.tIn B.τ ×ˢ univ) := by
    unfold ARing
    exact ContDiffOn.sum fun k _ ↦ main k
  have hRe : ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
      (ARing g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) (gf t) K x).re)) (Icc B.tIn B.τ ×ˢ univ) :=
    (Complex.reCLM.contDiff.comp_contDiffOn cAK).congr fun z _ ↦ rfl
  have hIm : ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
      (ARing g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) (gf t) K x).im)) (Icc B.tIn B.τ ×ˢ univ) :=
    (Complex.imCLM.contDiff.comp_contDiffOn cAK).congr fun z _ ↦ rfl
  have hA0 : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) r,
      ARing g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) (gf t) K x = 0 := by
    intro t ht x hx
    unfold ARing
    exact Finset.sum_eq_zero fun k _ ↦ hsupp t ht k x hx
  have hRe0 : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) r,
      (fun y ↦ (ARing g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) (gf t) K y).re) x = 0 :=
        fun t ht x hx ↦ by
    cas
  have hIm0 : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) r,
      (fun y ↦ (ARing g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) (gf t) K y).im) x = 0 :=
        fun t ht x hx ↦ by
    cas
  have hpgRe0 : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) r,
      perpGrad (fun y ↦ (ARing g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) (gf t) K y).re) x = 0 := by
    intro t ht x hx
    have h := Layer.fderiv_eq_zero_of_eq_zero_off hK (hRe0 t ht) x hx
    simp [perpGrad, pd, h]
  have hpgIm0 : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) r,
      perpGrad (fun y ↦ (ARing g (B.xc t) N (fun y ↦ (l : ℝ) * X t y) (gf t) K y).im) x = 0 := by
    intro t ht x hx
    have h := Layer.fderiv_eq_zero_of_eq_zero_off hK (hIm0 t ht) x hx
    simp [perpGrad, pd, h]
  have pgRe := pjw_s_pot_6_auxv_perpGradJ hAU hRe m
  have pgIm := pjw_s_pot_6_auxv_perpGradJ hAU hIm m
  have pgX := pjw_s_pot_6_auxv_perpGradJ hAU hX m
  obtain ⟨E, hE, hE0, hEeq⟩ := pjw_s_pot_6_auxv_weightJ hwf hr hrad
  constructor
  · have h := Layer.piece_jointSmooth_auxJ_div (Layer.piece_jointSmooth_auxJ_add
      (Layer.piece_jointSmooth_auxJ_mul
        (Layer.piece_jointSmooth_auxJ_smul (contDiffOn_const (c := N * (l : ℝ))) hRe) pgX)
      pgIm) hE hE0
    refine Layer.piece_jointSmooth_auxJ_congr (fun t ht ↦ ?_) h
    funext x
    show vSRing g (B.xc t) N l (X t) (gf t) K x m = _
    have hφeq : Layer.phiL l (X t) = fun y ↦ (l : ℝ) * X t y := rfl
    simp only [vSRing, vParSRing, vPerpSRing, hφeq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ Metric.closedBall (0 : R2) r
    · rw [hEeq t x hx, div_eq_mul_inv]
      ring
    · rw [hpgIm0 t ht x hx, hA0 t ht x hx]
      simp
  · have h := Layer.piece_jointSmooth_auxJ_div (Layer.piece_jointSmooth_auxJ_sub
      (Layer.piece_jointSmooth_auxJ_mul
        (Layer.piece_jointSmooth_auxJ_smul (contDiffOn_const (c := N * (l : ℝ))) hIm) pgX)
      pgRe) hE hE0
    refine Layer.piece_jointSmooth_auxJ_congr (fun t ht ↦ ?_) h
    funext x
    show vCRing g (B.xc t) N l (X t) (gf t) K x m = _
    have hφeq : Layer.phiL l (X t) = fun y ↦ (l : ℝ) * X t y := rfl
    simp only [vCRing, vParCRing, vPerpCRing, hφeq, PiLp.add_apply, PiLp.smul_apply,
        PiLp.neg_apply, smul_eq_mul]
    by_cases hx : x ∈ Metric.closedBall (0 : R2) r
    · rw [hEeq t x hx, div_eq_mul_inv]
      ring
    · rw [hpgRe0 t ht x hx, hA0 t ht x hx]
      simp

/-- The velocity coefficients of the zeroth harmonic vanish. -/
theorem pjw_s_pot_6_auxv_vSC0 (rg : RingGeom) (xc : R2) (N : ℝ) (Xt : R2 → ℝ) (gg : R2 → ℝ)
    (K : ℕ) (x : R2) :
    vSRing rg xc N 0 Xt gg K x = 0 ∧ vCRing rg xc N 0 Xt gg K x = 0 := by
  have hφ : Layer.phiL 0 Xt = fun _ ↦ (0 : ℝ) := by funext y; simp [Layer.phiL]
  have hgs : ∀ y : R2, Layer.gradSq (fun _ : R2 ↦ (0 : ℝ)) y = 0 := fun y ↦ by
    simp [Layer.gradSq, pd]
  have hA : ∀ k : ℕ, aRing rg xc N (fun _ : R2 ↦ (0 : ℝ)) gg k = fun _ ↦ 0 := by
    intro k
    induction k with
    | zero => funext y; simp [aRing, hgs y]
    | succ k _ => funext y; simp [aRing, hgs y]
  have hAK : ARing rg xc N (fun _ : R2 ↦ (0 : ℝ)) gg K = fun _ ↦ 0 := by
    funext y; unfold ARing; exact Finset.sum_eq_zero fun k _ ↦ by rw [hA k]
  have hre : (fun y ↦ (ARing rg xc N (fun _ : R2 ↦ (0 : ℝ)) gg K y).re) = fun _ ↦ 0 := by cas
  have him : (fun y ↦ (ARing rg xc N (fun _ : R2 ↦ (0 : ℝ)) gg K y).im) = fun _ ↦ 0 := by cas
  have hpg0 : perpGrad (fun _ : R2 ↦ (0 : ℝ)) x = 0 := by simp [perpGrad, pd]
  have hAx : ARing rg xc N (fun _ : R2 ↦ (0 : ℝ)) gg K x = 0 := by rw [hAK]
  refine ⟨?_, ?_⟩
  · rw [vSRing, vParSRing, vPerpSRing, hφ, him, hpg0, hAx]
    simp
  · rw [vCRing, vParCRing, vPerpCRing, hφ, hre, hpg0, hAx]
    simp

/-- At `N = 0` every amplitude term divides by `0`, so the velocity coefficients vanish. -/
private theorem pjw_s_pot_6_auxv_vSC_N0 (rg : RingGeom) (xc : R2) (l : ℕ) (Xt gg : R2 → ℝ) (K : ℕ)
    (x : R2) : vSRing rg xc 0 l Xt gg K x = 0 ∧ vCRing rg xc 0 l Xt gg K x = 0 := by
  have hA : ∀ k : ℕ, aRing rg xc 0 (Layer.phiL l Xt) gg k = fun _ ↦ 0 := by
    intro k; cases k <;> funext y <;> simp [aRing]
  have hAK : ARing rg xc 0 (Layer.phiL l Xt) gg K = fun _ ↦ 0 := by
    funext y; unfold ARing; exact Finset.sum_eq_zero fun k _ ↦ by rw [hA k]
  refine ⟨?_, ?_⟩
  · rw [vSRing, vParSRing, vPerpSRing, hAK]; simp [perpGrad, pd]
  · rw [vCRing, vParCRing, vPerpCRing, hAK]; simp [perpGrad, pd]

/-- The model velocity presentation has jointly smooth envelopes. -/
theorem pjw_s_pot_6_auxv_vMpres {g : RingGeom} {B : NodeBackground g} (hwf : B.WellFormed)
    {κ : ℝ} {M : ℕ}
    (R : NodeRecipeKin κ M B) (hX : ContDiffOn ℝ ∞ (Function.uncurry R.X) (Icc B.tIn B.τ ×ˢ univ))
    (N : ℝ) (hN : N ≠ 0) {r : ℝ} (hr : 0 < r)
    (hpos : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < Layer.gradSq (R.X t) x)
    (hrad : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < g.radN (B.xc t) x)
    {P : Analysis.Pres} (h : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry (P.g l sl)) (Icc B.tIn B.τ ×ˢ univ))
    (hs : ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
      ∀ x ∉ Metric.closedBall (0 : R2) r, P.g l sl t x = 0) (m : Fin 2) :
    ∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((vMpres g B.xc M R.X N P m).g l sl))
      (Icc B.tIn B.τ ×ˢ univ) := by
  intro l sl
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · refine Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_) (Layer.piece_jointSmooth_auxJ_zero2 _)
    funext x
    change (∑ q : Fin 2, Layer.requad q ((vSRing g (B.xc t) N 0 (R.X t) (P.g 0 q t) M x) m)
      ((vCRing g (B.xc t) N 0 (R.X t) (P.g 0 q t) M x) m) sl) = 0
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [(pjw_s_pot_6_auxv_vSC0 g (B.xc t) N (R.X t) (P.g 0 q t) M x).1,
      (pjw_s_pot_6_auxv_vSC0 g (B.xc t) N (R.X t) (P.g 0 q t) M x).2]
    fin_cases q <;> fin_cases sl <;> simp [Layer.requad]
  · have hS := fun q : Fin 2 ↦ (pjw_s_pot_6_auxv_vSC hwf R.X hX N hN hr hpos hrad (h l q)
      (fun t ht x hx ↦ hs t ht l q x hx) l hl M m).1
    have hC := fun q : Fin 2 ↦ (pjw_s_pot_6_auxv_vSC hwf R.X hX N hN hr hpos hrad (h l q)
      (fun t ht x hx ↦ hs t ht l q x hx) l hl M m).2
    fin_cases sl
    · exact Layer.piece_jointSmooth_auxJ_congr
        (fun t _ ↦ by funext x; simp [vMpres, Layer.requad, Fin.sum_univ_two]; ring)
        (Layer.piece_jointSmooth_auxJ_sub (hS 0) (hC 1))
    · exact Layer.piece_jointSmooth_auxJ_congr
        (fun t _ ↦ by funext x; simp [vMpres, Layer.requad, Fin.sum_univ_two])
        (Layer.piece_jointSmooth_auxJ_add (hC 0) (hS 1))

/-- The frozen packet velocity presentation has jointly smooth envelopes for a smooth nonvanishing
wave vector. -/
theorem pjw_s_pot_6_auxv_uFrPres {a b : ℝ} (ξ : ℝ → R2) (hξs : ContDiffOn ℝ ∞ ξ (Icc a b))
    (hξ0 : ∀ t ∈ Icc a b, ξ t ≠ 0) {P : Analysis.Pres}
    (h : ∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (P.g l sl)) (Icc a b ×ˢ univ))
    (m : Fin 2) :
    ∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((Layer.uFrPres ξ P m).g l sl))
      (Icc a b ×ˢ univ) := by
  have hperp : ContDiff ℝ ∞ (Layer.perp : R2 → R2) := by
    unfold Layer.perp
    exact ((((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff (n := ∞)).neg.smul
        contDiff_const)).add
      ((((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff (n := ∞))).smul contDiff_const)
  intro l sl
  have hc : ContDiffOn ℝ ∞ (fun t ↦ Layer.perp ((l : ℝ) • ξ t) m / ‖(l : ℝ) • ξ t‖ ^ 2)
      (Icc a b) := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · refine (contDiffOn_const (c := (0 : ℝ))).congr fun t _ ↦ ?_
      simp
    · have hv : ContDiffOn ℝ ∞ (fun t ↦ (l : ℝ) • ξ t) (Icc a b) := hξs.const_smul (l : ℝ)
      refine ((((EuclideanSpace.proj m).contDiff.comp hperp).comp_contDiffOn hv)).div
        (hv.norm_sq ℝ) fun t ht ↦ ?_
      have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
      exact pow_ne_zero _ (norm_ne_zero_iff.2 (smul_ne_zero hl0.ne' (hξ0 t ht)))
  have hk := Layer.piece_jointSmooth_auxJ_smul hc (h l sl)
  refine Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_) hk
  funext x
  change (∑ q : Fin 2, Layer.requad q
      (P.g l q t x * Layer.perp ((l : ℝ) • ξ t) m / ‖(l : ℝ) • ξ t‖ ^ 2) 0 sl) =
    Layer.perp ((l : ℝ) • ξ t) m / ‖(l : ℝ) • ξ t‖ ^ 2 * P.g l sl t x
  rw [Fin.sum_univ_two]
  fin_cases sl <;> simp only [Layer.requad, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      ↓reduceIte, one_ne_zero] <;> ring

/-- The model velocity minus its frozen part has jointly smooth envelopes. -/
theorem pjw_s_pot_6_auxv_wMpres {g : RingGeom} {B : NodeBackground g} (hwf : B.WellFormed)
    {κ : ℝ} {M : ℕ}
    (R : NodeRecipeKin κ M B) (hX : ContDiffOn ℝ ∞ (Function.uncurry R.X) (Icc B.tIn B.τ ×ˢ univ))
    (N : ℝ) {r : ℝ} (hr : 0 < r)
    (hpos : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < Layer.gradSq (R.X t) x)
    (hrad : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < g.radN (B.xc t) x)
    (ξ : ℝ → R2) (hξs : ContDiffOn ℝ ∞ ξ (Icc B.tIn B.τ)) (hξ0 : ∀ t ∈ Icc B.tIn B.τ, ξ t ≠ 0)
    {P : Analysis.Pres} (h : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry (P.g l sl)) (Icc B.tIn B.τ ×ˢ univ))
    (hs : ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
      ∀ x ∉ Metric.closedBall (0 : R2) r, P.g l sl t x = 0) (m : Fin 2) :
    ∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((wMpres g B.xc M R.X N ξ P m).g l sl))
      (Icc B.tIn B.τ ×ˢ univ) := by
  unfold wMpres
  refine Layer.piece_jointSmooth_auxJ_P_add ?_
    (Layer.piece_jointSmooth_auxJ_P_neg (pjw_s_pot_6_auxv_uFrPres ξ hξs hξ0 h m))
  rcases eq_or_ne N 0 with rfl | hN
  · -- At `N = 0` the model velocity vanishes.
    intro l sl
    refine Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_) (Layer.piece_jointSmooth_auxJ_zero2 _)
    funext x
    change (∑ q : Fin 2, Layer.requad q ((vSRing g (B.xc t) 0 l (R.X t) (P.g l q t) M x) m)
      ((vCRing g (B.xc t) 0 l (R.X t) (P.g l q t) M x) m) sl) = 0
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [(pjw_s_pot_6_auxv_vSC_N0 g (B.xc t) l (R.X t) (P.g l q t) M x).1,
      (pjw_s_pot_6_auxv_vSC_N0 g (B.xc t) l (R.X t) (P.g l q t) M x).2]
    fin_cases q <;> fin_cases sl <;> simp [Layer.requad]
  · exact pjw_s_pot_6_auxv_vMpres hwf R hX N hN hr hpos hrad h hs m

/-- A gradient size at least `1/3` gives a positive squared gradient. -/
private theorem pjw_s_pot_6_aux2_gradSq_pos (X : R2 → ℝ) (x : R2) (h : 1 / 3 ≤ gradSize X x) :
    0 < Layer.gradSq X x := by
  by_contra hle
  push Not at hle
  have h0 : pd 0 X x = 0 := by
    have : pd 0 X x ^ 2 ≤ 0 := by unfold Layer.gradSq at hle; nlinarith [sq_nonneg (pd 1 X x)]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
  have h1 : pd 1 X x = 0 := by
    have : pd 1 X x ^ 2 ≤ 0 := by unfold Layer.gradSq at hle; nlinarith [sq_nonneg (pd 0 X x)]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
  have hf : fderiv ℝ X x = 0 := by
    ext v
    have hv : v = (v 0) • e 0 + (v 1) • e 1 := by
      ext i; fin_cases i <;> simp [e]
    rw [hv, map_add, map_smul, map_smul]
    change v 0 • pd 0 X x + v 1 • pd 1 X x = _
    simp [h0, h1]
  have : gradSize X x = 0 := by simp [gradSize, hf]
  linarith

/-- Consequences of the recipe hypotheses used for joint smoothness: positive squared phase gradient
and positive radius on the ball of radius `2 γ* ℓ`, a smooth nonvanishing wave vector, and a jointly
smooth phase. -/
theorem pjw_s_pot_6_aux2_discharge {g : RingGeom} (B : NodeBackground g) {κ : ℝ}
    (p : Layer.LayerParams) (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : RecipeHyp p R K Nprev Cg) :
    p.N ≠ 0 ∧ 0 < p.gammaStar * p.ell ∧ p.gammaStar * p.ell ≤ g.R₀ / 2 ∧
    (∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
      0 < Layer.gradSq (R.X t) x) ∧
    (∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
      0 < g.radN (B.xc t) x) ∧
    ContDiffOn ℝ ∞ (R.xi p.N) (Icc B.tIn B.τ) ∧ (∀ t ∈ Icc B.tIn B.τ, R.xi p.N t ≠ 0) ∧
    ContDiffOn ℝ ∞ (Function.uncurry R.X) (Icc B.tIn B.τ ×ˢ univ) := by
  have hwf := hH.wf
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  have hph0 := hH.phase B.tIn htIn
  have hN : 0 < p.N := p.N_pos
  have hℓ : 0 < p.gammaStar * p.ell := hph0.ℓ'_pos
  have hℓR : p.gammaStar * p.ell ≤ g.R₀ / 2 :=
    hph0.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨_, _, hradeq, -, hrc78, -⟩ := pjw_s_pot_6_aux2_rad B hwf
  obtain ⟨hXt, hX⟩ := pjw_s_pot_6_aux2_X B R hwf
  refine ⟨hN.ne', hℓ, hℓR, fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_, ?_, fun t ht ↦ ?_, hX⟩
  · exact pjw_s_pot_6_aux2_gradSq_pos _ _
        (phaseRing_grad_band_X g (R.X t) p.M _ _ _ (hH.phase t ht) x hx).1
  · rw [Metric.mem_ball, dist_zero_right] at hx
    have h1 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; simpa using this
    have := abs_le.mp h1
    have := hrc78 t ht
    have := g.R₀_le
    have := g.r₀_pos
    change 0 < B.rad t x
    rw [hradeq]
    linarith
  · have hc : ∀ i j : ℕ, ContDiffOn ℝ ∞ (fun t ↦ (R.Xt t).coeff i j) (Icc B.tIn B.τ) := by
      intro i j
      by_cases h : i + j ≤ p.M
      · simp only [Analysis.Poly.coeff, dite_eq_left h]; exact (contDiffOn_pi.1 hXt) _
      · simp only [Analysis.Poly.coeff, dite_eq_right h]; exact contDiffOn_const
    have he : ∀ t, R.xi p.N t =
        p.N • (((R.Xt t).coeff 1 0) • e 0 + ((R.Xt t).coeff 0 1) • e 1) := by
      intro t
      change p.N • R.xiN t = _
      congr 1
      ext i
      fin_cases i <;> simp [NodeRecipeKin.xiN, Layer.xiN, Analysis.Poly.linVec, e]
    have h : ContDiffOn ℝ ∞ (fun t ↦
        p.N • (((R.Xt t).coeff 1 0) • e 0 + ((R.Xt t).coeff 0 1) • e 1))
        (Icc B.tIn B.τ) :=
      (((hc 1 0).smul contDiffOn_const).add ((hc 0 1).smul contDiffOn_const)).const_smul _
    exact h.congr fun t _ ↦ he t
  · have hs := (hH.stretch t ht).1
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    have hne : R.xiN t ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hs; linarith
    change p.N • R.xiN t ≠ 0
    exact smul_ne_zero hN.ne' hne

/-- The linear flow and the propagator are jointly smooth in their two times when the coefficients
and the stretching rate are smooth. -/
theorem pjw_s_pot_6_auxdProps {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (hwf : B.WellFormed)
    (had : ContDiffOn ℝ ∞ R.ad (Icc B.tIn B.τ)) (hbd : ContDiffOn ℝ ∞ R.bd (Icc B.tIn B.τ))
    (hmu : ContDiffOn ℝ ∞ B.mu (Icc B.tIn B.τ)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Phi p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Rhat p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) := by
  have hopen : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    change IsOpen {x : R2 | -(3 * g.r₀ / 4) < x 1}
    exact isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have h0 : (0 : R2) ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    change -(3 * g.r₀ / 4) < (0 : R2) 1
    have := g.r₀_pos
    simp only [PiLp.zero_apply]
    linarith
  have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    exact hwf.smoothU.mono (pjw_s_pot_6_aux10_Dgeom B hwf).2.2.1
  have hD : ContDiffOn ℝ ∞ (fun t ↦ B.D t) (Icc B.tIn B.τ) :=
    (Kit.fderiv_slice_contDiffOn_open B.U B.tIn B.τ hwf.tIn_lt _ hopen hsm).2.comp
      (contDiffOn_id.prodMk contDiffOn_const)
      (fun t ht ↦ mk_mem_prod ht h0)
  have h1 : ContDiffOn ℝ ∞ (fun t ↦ B.sigma κ * R.ad t) (Icc B.tIn B.τ) := contDiffOn_const.mul had
  have h2 : ContDiffOn ℝ ∞ (fun t ↦ B.sigma κ * R.bd t) (Icc B.tIn B.τ) := contDiffOn_const.mul hbd
  have hgen : ContDiffOn ℝ ∞ (fun t ↦ ampGenRing (B.sigma κ * R.ad t) (B.sigma κ * R.bd t) (B.mu t))
      (Icc B.tIn B.τ) := by
    simp only [ampGenRing_eq]
    exact ((h1.smul contDiffOn_const).add (h2.smul contDiffOn_const)).add
        (hmu.smul contDiffOn_const)
  exact ⟨Kit.linPropagator_contDiffOn_joint _ _ _ hD R.Phi R.flow,
    Kit.linPropagator_contDiffOn_joint
      (fun t ↦ ampGenRing (B.sigma κ * R.ad t) (B.sigma κ * R.bd t) (B.mu t)) B.tIn B.τ
        hgen R.Rhat R.prop⟩

/-- The solution operator applied to jointly smooth data is jointly smooth in the two times and the
offset. -/
theorem pjw_s_pot_6_auxdSol {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ)
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Phi p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    (hRh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Rhat p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    {P : Layer.Pres2}
    (hth : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry (P.th.g l sl)) (Icc B.tIn B.τ ×ˢ univ))
    (hom : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry (P.om.g l sl)) (Icc B.tIn B.τ ×ˢ univ))
    (l : ℕ) (q : Fin 2) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun (p : ℝ × ℝ) x ↦ (solOp R N p.2 P).th.g l q p.1 x))
        ((Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (Function.uncurry (fun (p : ℝ × ℝ) x ↦ (solOp R N p.2 P).om.g l q p.1 x))
        ((Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) ×ˢ univ) :=
  R.layerKin.contDiffOn_uncurry_solOp N hΦ hRh hth hom l q

end Layer
end Ring
end EulerBlowup
