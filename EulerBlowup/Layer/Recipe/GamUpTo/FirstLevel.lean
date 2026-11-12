/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.PresentationCalculus
import BoussinesqBlowup.Basic
import BoussinesqBlowup.Layer.Iteration.ExactEquation
import Mathlib.Analysis.Calculus.ContDiff.WithLp

public import EulerBlowup.Layer.Recipe.Smoothness
import CAS.CEGA

/-!
# The sums of the pieces and the first level

The good force `FgoodG`, `FgoodO` and the sums of the pieces up to a level (`gamUpTo`, `omUpTo`,
`velUpTo`), with the forces `forceGamThrough` and `forceOmThrough` left through a level and the
frame terms `torqueFrame`, `stretchFrame`. Lemma 4.7 (i) at the first level: the background plus
the first piece solves the swirl and vorticity equations at the node up to these forces
(`lemma47i_ring_base`), from the identities of one step (`lemma47i_ring_base_aux_idG`,
`lemma47i_ring_base_aux_idO`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
open BoussinesqBlowup.Layer (seedMode)

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- The good swirl force of piece `j`: the realized insertion force for `j = 0` and `Def46r.FgG` for
`j ≥ 1`. -/
@[expose] def FgoodG (Kop : (R2 → ℝ) → R2 → R2) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (R : NodeRecipeKin κ M B) (Nprev : ℝ) (j : ℕ)
    (t : ℝ) (x : R2) : ℝ :=
  if j = 0 then Layer.Pres2.realTh R.X p.N (insertionForce Pr p R Nprev) t x
  else Def46r.FgG B Kop R p.N (pieceFam Pr p R Nprev j) j t x

/-- The good vorticity force of piece `j`: the realized insertion force for `j = 0` and `Def46r.FgO`
for `j ≥ 1`. -/
@[expose] def FgoodO (Kop : (R2 → ℝ) → R2 → R2) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (R : NodeRecipeKin κ M B) (Nprev : ℝ) (j : ℕ)
    (t : ℝ) (x : R2) : ℝ :=
  if j = 0 then Layer.Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
  else Def46r.FgO B Kop R p.N (pieceFam Pr p R Nprev j) j t x

/-- The good swirl and vorticity forces of piece `j` are jointly smooth on the region `r > 0`, given
joint smoothness of the pieces and their model velocities. -/
private theorem fg_s_pot_2_aux_Fg {g : RingGeom} (B : NodeBackground g) {κ : ℝ} {M : ℕ}
    (Kop : (R2 → ℝ) → R2 → R2) (R : NodeRecipeKin κ M B) (hwf : B.WellFormed) (N : ℝ)
    {Z : ℕ → Layer.Pres2} (j : ℕ)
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
    (hEj : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.vEx B Kop R N (Z j) z.1 z.2 i)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)})
    (hEs : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      Def46r.vEx B Kop R N (sumTo Z (j - 1)) z.1 z.2 i)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)})
    (hMj : ∀ i : Fin 2, ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Def46r.vMf B R N (Z j) t x i))
      (Icc B.tIn B.τ ×ˢ univ))
    (hMs : ∀ i : Fin 2, ContDiffOn ℝ ∞
      (Function.uncurry (fun t x ↦ Def46r.vMf B R N (sumTo Z (j - 1)) t x i))
      (Icc B.tIn B.τ ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgG B Kop R N Z j z.1 z.2)
    {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgO B Kop R N Z j z.1 z.2)
    {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
  obtain ⟨⟨t1, t2, t3, t4, t5, t6⟩, o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ :=
    time_rates_force_good_smooth_ring_s_asm_2_aux_Fg B Kop R hwf N j hZ hVj hVs hEj hEs hMj hMs
  exact ⟨((((t1.add t2).add t3).add t4).add t5).add t6,
    (((((((o1.add o2).add o3).add o4).add o5).add o6).add o7).add o8).add o9⟩

/-- Under the recipe hypotheses the good forces of every piece are jointly smooth on the region
`r > 0`. -/
theorem fg_s_pot_2_aux_main (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∀ (p : Layer.LayerParams), p.β = β →
      ∀ {κ : ℝ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ)
        (Kop : (R2 → ℝ) → R2 → R2), Ring3D.KaxiFacts g.r₀ Kop →
      RecipeHyp p R K Nprev Cg →
      ∀ j, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ FgoodG Kop Pr p R Nprev j z.1 z.2)
          {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ FgoodO Kop Pr p R Nprev j z.1 z.2)
          {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
  intro p _ κ g B R K Nprev Kop hK hH j
  have hwf := hH.wf
  have hDsub : {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ⊆
      Icc B.tIn B.τ ×ˢ univ := fun z hz ↦ ⟨hz.1, mem_univ _⟩
  obtain ⟨hΦ, hRh⟩ := pjw_s_pot_6_auxdProps R hwf hH.coefSmooth.1 hH.coefSmooth.2.1
    (pjw_s_pot_6_aux2_mu B hwf)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hI := pjw_s_pot_6_auxdIns Pr p R Nprev hΦ hRh
    have hR0 := pjw_s_pot_6_aux2_real B R hwf p.N (P := insertionForce Pr p R Nprev)
      (fun l sl ↦ (hI l sl).1) (fun l sl ↦ (hI l sl).2)
    refine ⟨(hR0.1.mono hDsub).congr fun z _ ↦ ?_, (hR0.2.mono hDsub).congr fun z _ ↦ ?_⟩
    · simp [FgoodG, Function.uncurry]
    · simp [FgoodO, Function.uncurry]
  · obtain ⟨hN, hr, hrR, hpos, hrad, _, _, hX⟩ := pjw_s_pot_6_aux2_discharge B p R K Nprev Cg hH
    have hsupp := pjw_s_pot_6_auxdSupp Pr p R K Nprev Cg hH
    obtain ⟨hFam, -⟩ := pjw_s_pot_6_auxdFam Pr p R Nprev hwf hΦ hRh _ hsupp
      (pjw_s_pot_6_aux2_Ft_of_supp B p R K Nprev Cg hH)
    set Z : ℕ → Layer.Pres2 := pieceFam Pr p R Nprev j with hZdef
    have hZ : ∀ i, (∀ (l : ℕ) (sl : Fin 2),
        ContDiffOn ℝ ∞ (Function.uncurry (((Z i).th).g l sl)) (Icc B.tIn B.τ ×ˢ univ)) ∧
        (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (((Z i).om).g l sl))
          (Icc B.tIn B.τ ×ˢ univ)) :=
      fun i ↦ ⟨fun l sl ↦ (hFam j i l sl).1, fun l sl ↦ (hFam j i l sl).2⟩
    have hZs := hsupp j
    have hS := pjw_s_pot_6_aux2_sumTo B hZ
    have hZom : ∀ i, ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
        ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
        (Z i).om.g l sl t x = 0 := fun i t ht l sl x hx ↦ (hZs i t ht l sl x hx).2
    have hSs : ∀ n, ∀ t ∈ Icc B.tIn B.τ,
        (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
          (sumTo Z n).th.g l sl t x = 0) ∧
        (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
          (sumTo Z n).om.g l sl t x = 0) :=
      fun n t ht ↦ pjw_s_pot_6_aux2_sumTo_supp (t := t) (fun i ↦
        ⟨fun l sl x hx ↦ (hZs i t ht l sl x hx).1,
        fun l sl x hx ↦ (hZs i t ht l sl x hx).2⟩) n
    have hVj := fun m ↦ pjw_s_pot_6_auxv_vMpres hwf R hX p.N hN hr hpos hrad (hZ j).2 (hZom j) m
    have hVs := fun m ↦ pjw_s_pot_6_auxv_vMpres hwf R hX p.N hN hr hpos hrad (hS (j - 1)).2
        (fun t ht ↦ (hSs (j - 1) t ht).2) m
    have hMj := vel_s_pot_8_aux_vMf hwf R hX p.N hpos hrad (P := Z j) (hZ j).2 (hZom j)
    have hMs := vel_s_pot_8_aux_vMf hwf R hX p.N hpos hrad
        (P := sumTo Z (j - 1)) (hS (j - 1)).2
      (fun t ht ↦ (hSs (j - 1) t ht).2)
    have hRj := pjw_s_pot_6_aux2_real B R hwf p.N (hZ j).1 (hZ j).2
    have hRs := pjw_s_pot_6_aux2_real B R hwf p.N (hS (j - 1)).1 (hS (j - 1)).2
    have hsuppRj : ∀ t ∈ Icc B.tIn B.τ, tsupport (Layer.Pres2.realOm R.X p.N (Z j) t) ⊆
        Metric.closedBall (0 : R2) (p.gammaStar * p.ell) := by
      intro t ht
      have h0 := (Layer.Fgood_jointSmooth_auxRealSupp R.X p.N (t := t)
        ⟨fun l sl x hx ↦ (hZs j t ht l sl x hx).1, fun l sl x hx ↦ (hZs j t ht l sl x hx).2⟩).2
      exact Evolution.tsupport_subset_of_vanish fun x hx ↦ h0 x (by
        rw [Metric.mem_closedBall, dist_zero_right]; exact not_le.mpr hx)
    have hsuppRs : ∀ t ∈ Icc B.tIn B.τ,
        tsupport (Layer.Pres2.realOm R.X p.N (sumTo Z (j - 1)) t) ⊆
        Metric.closedBall (0 : R2) (p.gammaStar * p.ell) := by
      intro t ht
      have h0 := (Layer.Fgood_jointSmooth_auxRealSupp R.X p.N (t := t) (hSs (j - 1) t ht)).2
      exact Evolution.tsupport_subset_of_vanish fun x hx ↦ h0 x (by
        rw [Metric.mem_closedBall, dist_zero_right]; exact not_le.mpr hx)
    have hEj := vel_s_pot_8_aux_vEx hwf Kop hK R p.N (Z j) hRj.2 hrR hsuppRj
    have hEs := vel_s_pot_8_aux_vEx hwf Kop hK R p.N (sumTo Z (j - 1)) hRs.2 hrR hsuppRs
    obtain ⟨hG, hO⟩ := fg_s_pot_2_aux_Fg B Kop R hwf p.N j hZ hVj hVs hEj hEs hMj hMs
    have hj0 : j ≠ 0 := Nat.pos_iff_ne_zero.mp hj
    refine ⟨hG.congr fun z _ ↦ ?_, hO.congr fun z _ ↦ ?_⟩
    · simp [FgoodG, hj0, hZdef]
    · simp [FgoodO, hj0, hZdef]

/-- The swirl of the pieces up to `j₀`, realized at offset `x` from the node. -/
@[expose] def gamUpTo (Pr : Layer.Profiles) (p : Layer.LayerParams) (R : NodeRecipeKin κ M B)
    (Nprev : ℝ) (j₀ : ℕ)
    (t : ℝ) (x : R2) : ℝ :=
  ∑ j ∈ Finset.range j₀, Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) t x

/-- The vorticity of the pieces up to `j₀`. -/
@[expose] def omUpTo (Pr : Layer.Profiles) (p : Layer.LayerParams) (R : NodeRecipeKin κ M B)
    (Nprev : ℝ) (j₀ : ℕ)
    (t : ℝ) (x : R2) : ℝ :=
  ∑ j ∈ Finset.range j₀, Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t x

/-- The velocity of the pieces up to `j₀`, the velocity law at the node applied to each realized
vorticity. -/
@[expose] def velUpTo (Kop : (R2 → ℝ) → R2 → R2) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (R : NodeRecipeKin κ M B)
    (Nprev : ℝ) (j₀ : ℕ) (t : ℝ) (x : R2) : R2 :=
  ∑ j ∈ Finset.range j₀, KN Kop (B.xc t)
    (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t) x

/-- The swirl force through level `j₀`: the good swirl forces of pieces 0 to `j₀` plus the swirl
force left by piece `j₀`. -/
@[expose]
def forceGamThrough (Kop : (R2 → ℝ) → R2 → R2) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (R : NodeRecipeKin κ M B)
    (Nprev : ℝ) (j₀ : ℕ) (t : ℝ) (x : R2) : ℝ :=
  (∑ j ∈ Finset.range (j₀ + 1), FgoodG Kop Pr p R Nprev j t x) +
    Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev j₀) t x

/-- The vorticity force through level `j₀`: the good vorticity forces of pieces 0 to `j₀` plus the
vorticity force left by piece `j₀`. -/
@[expose]
def forceOmThrough (Kop : (R2 → ℝ) → R2 → R2) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (R : NodeRecipeKin κ M B)
    (Nprev : ℝ) (j₀ : ℕ) (t : ℝ) (x : R2) : ℝ :=
  (∑ j ∈ Finset.range (j₀ + 1), FgoodO Kop Pr p R Nprev j t x) +
    Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev j₀) t x

/-- The torque `r⁻³ ∂_z (Γ²)` with `r` measured from the node. -/
@[expose] def torqueFrame (g : RingGeom) (xc : R2) (Γ : R2 → ℝ) (x : R2) : ℝ :=
  (g.radN xc x)⁻¹ ^ 3 * pd 0 (fun y ↦ Γ y ^ 2) x

/-- The stretching coefficient `(w_r + ẋ_c,r) / r` of a velocity `w` read in the frame of the moving
node. -/
@[expose]
def stretchFrame (g : RingGeom) (B : NodeBackground g) (w : R2 → R2) (t : ℝ) (x : R2) : ℝ :=
  ((w x) 1 + (nodeVel B.xc t) 1) / g.radN (B.xc t) x

/-- The explicit packet velocity and its `sin` and `cos` coefficients vanish for the zeroth
harmonic. -/
private theorem lemma47i_ring_base_aux_vK0 (rg : RingGeom) (xc : R2) (N ϑ : ℝ) (X g : R2 → ℝ)
    (K : ℕ) (x : R2) :
    vKRing rg xc N (fun _ ↦ (0 : ℝ)) ϑ g K x = 0 ∧
    vSRing rg xc N 0 X g K x = 0 ∧ vCRing rg xc N 0 X g K x = 0 := by
  have hφ' : Layer.phiL 0 X = fun _ ↦ (0 : ℝ) := by funext y; simp [Layer.phiL]
  have hpd0 : ∀ (i : Fin 2) (y : R2), pd i (fun _ : R2 ↦ (0 : ℝ)) y = 0 := by
    intro i y; simp [pd]
  have hgs : ∀ y, Layer.gradSq (fun _ : R2 ↦ (0 : ℝ)) y = 0 := by
    intro y; simp [Layer.gradSq, hpd0]
  have haR : ∀ k y, aRing rg xc N (fun _ : R2 ↦ (0 : ℝ)) g k y = 0 := by
    intro k
    induction k with
    | zero => intro y; simp [aRing, hgs]
    | succ k _ => intro y; simp [aRing, hgs]
  have hAR : (fun y ↦ ARing rg xc N (fun _ : R2 ↦ (0 : ℝ)) g K y) = fun _ ↦ 0 := by
    funext y; simp [ARing, haR]
  have hPG0 : ∀ y, perpGrad (fun _ : R2 ↦ (0 : ℝ)) y = 0 := by
    intro y; simp [perpGrad, hpd0]
  have hPsi : PsiK_ring rg xc N (fun _ : R2 ↦ (0 : ℝ)) ϑ g K = fun _ ↦ 0 := by
    funext y; simp [PsiK_ring, congrFun hAR y]
  refine ⟨?_, ?_, ?_⟩
  · unfold vKRing; rw [hPsi, hPG0]; simp
  · unfold vSRing vParSRing vPerpSRing
    rw [hφ']
    have him : (fun y ↦ (ARing rg xc N (fun _ : R2 ↦ (0 : ℝ)) g K y).im) = fun _ ↦ 0 := by cas
    rw [him, hPG0]; simp
  · unfold vCRing vParCRing vPerpCRing
    rw [hφ']
    have hre : (fun y ↦ (ARing rg xc N (fun _ : R2 ↦ (0 : ℝ)) g K y).re) = fun _ ↦ 0 := by cas
    rw [hre, hPG0]; simp

/-- The model velocity field of a presentation is the realization of its model velocity
presentation. -/
private theorem lemma47i_ring_base_aux_vMreal (g : RingGeom) {κ : ℝ} {M : ℕ} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (t γ CX ℓ' : ℝ) (hxc : g.NodeOK (B.xc t))
    (hph : PhaseRegimeRing g (R.X t) M γ CX ℓ') (hN : 1 ≤ N) (P : Analysis.Pres)
    (hg : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.g l q t) ∧ tsupport (P.g l q t) ⊆
      Metric.ball (0 : R2) ℓ')
    (m : Fin 2) (x : R2) :
    Def46r.vMfun B R N P t x m = Layer.realTrig R.X N (vMpres g B.xc M R.X N P m) t x := by
  unfold Def46r.vMfun Layer.realTrig vMpres
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  by_cases hl : l = 0
  · subst hl
    have h0 := fun q : Fin 2 ↦
        lemma47i_ring_base_aux_vK0 g (B.xc t) N (Analysis.slotPhase q) (R.X t) (P.g 0 q t) M x
    simp [(h0 _).1, (h0 _).2.1, (h0 _).2.2, Layer.requad]
  · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl
    have key :
        ∀ q : Fin 2,
        (vKRing g (B.xc t) N (fun y ↦ (l : ℝ) * R.X t y) (Analysis.slotPhase q) (P.g l q t) M x) m
        = Real.sin (Layer.Pres2.phase R.X N l q t x) *
          (vSRing g (B.xc t) N l (R.X t) (P.g l q t) M x) m
          + Real.cos (Layer.Pres2.phase R.X N l q t x) *
            (vCRing g (B.xc t) N l (R.X t) (P.g l q t) M x) m := by
      intro q
      have h := vK_ring_eq_sin_add_cos g (B.xc t) hxc (R.X t) M γ CX ℓ' hph N hN l
          hl1 (P.g l q t)
        (hg l q).1 (hg l q).2 M (Analysis.slotPhase q) x
      have hph' : Layer.phaseΦ N l (R.X t) (Analysis.slotPhase q) x =
          Layer.Pres2.phase R.X N l q t x := by
        simp only [Layer.phaseΦ, Layer.phiL, Layer.Pres2.phase]; ring
      rw [show (fun y ↦ (l : ℝ) * R.X t y) = Layer.phiL l (R.X t) from rfl, h, hph']
      simp [smul_eq_mul]
    simp only [key, Fin.sum_univ_two, Layer.requad, Fin.isValue, ite_true,
      show ((1 : Fin 2) = 0) = False by decide, ite_false]
    simp only [Layer.Pres2.phase, Analysis.slotPhase, Fin.val_zero, Fin.val_one,
        Nat.cast_zero, Nat.cast_one,
      zero_mul, one_mul, add_zero, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    ring

/-- With exact coefficients, `σ a / (ν l)` is the planar coupling `p_l(ξ, G)`. -/
private theorem lemma47i_ring_base_aux_pcoef {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (t : ℝ) (hκ : 0 < κ) (hA : 0 < B.Aflat) (hN : 0 < N)
    (ha : R.a t = R.a0 t) (l : ℕ) :
    B.sigma κ * R.a t / (B.nu κ N * l) = Layer.pCoef l (R.xi N t) (B.G t) := by
  rw [ha]
  have hsA : Real.sqrt (κ * B.Aflat) = Real.sqrt κ * Real.sqrt B.Aflat := Real.sqrt_mul hκ.le _
  have hsd : Real.sqrt (κ / B.Aflat) = Real.sqrt κ / Real.sqrt B.Aflat := Real.sqrt_div hκ.le _
  have ha2 : Real.sqrt B.Aflat ^ 2 = B.Aflat := Real.sq_sqrt hA.le
  have hperp : ∀ (c : ℝ) (v : R2), Layer.perp (c • v) = c • Layer.perp v := by
    intro c v; ext i; fin_cases i <;> simp [Layer.perp, e]
  have hxi : R.xi N t = N • R.xiN t := rfl
  unfold Layer.Background.sigma Layer.Background.nu Layer.pCoef NodeRecipeKin.a0 Layer.aCoef
  rw [hsA, hsd, hxi, smul_smul, hperp, real_inner_smul_left, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
  have hxiN : R.xiN t = Layer.xiN R.Xt t := rfl
  rw [← hxiN]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
    by_cases hn : ‖R.xiN t‖ = 0
    · have h0 : R.xiN t = 0 := norm_eq_zero.mp hn
      simp [h0, Layer.perp]
    · field_simp
      rw [ha2]
      ring

/-- Sums of pieces with smooth envelopes supported in the ball of radius `ρ` have the same property.
-/
private theorem lemma47i_ring_base_aux_sumReg (Z : ℕ → Layer.Pres2) (t ρ : ℝ) (n : ℕ)
    (hZ : ∀ i, 1 ≤ i → i ≤ n → ∀ (l : ℕ) (q : Fin 2),
      (ContDiff ℝ ∞ ((Z i).th.g l q t) ∧ tsupport ((Z i).th.g l q t) ⊆ Metric.ball (0 : R2) ρ) ∧
      (ContDiff ℝ ∞ ((Z i).om.g l q t) ∧ tsupport ((Z i).om.g l q t) ⊆ Metric.ball (0 : R2) ρ)) :
    ∀ (l : ℕ) (q : Fin 2),
      (ContDiff ℝ ∞ ((sumTo Z n).th.g l q t) ∧ tsupport ((sumTo Z n).th.g l q t) ⊆
        Metric.ball (0 : R2) ρ) ∧
      (ContDiff ℝ ∞ ((sumTo Z n).om.g l q t) ∧ tsupport ((sumTo Z n).om.g l q t) ⊆
        Metric.ball (0 : R2) ρ) := by
  have hcoef : ∀ (P : Analysis.Pres) (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.g l q t) →
      tsupport (P.g l q t) ⊆ Metric.ball (0 : R2) ρ →
      ContDiff ℝ ∞ (P.coef l q t) ∧ tsupport (P.coef l q t) ⊆ Metric.ball (0 : R2) ρ := by
    intro P l q h1 h2
    rcases Analysis.coef_eq_g_or_eq_zero P l q t with hc | hc <;> rw [hc]
    · exact ⟨h1, h2⟩
    · exact ⟨contDiff_const, by simp⟩
  have hadd : ∀ (f h : R2 → ℝ), ContDiff ℝ ∞ f → tsupport f ⊆ Metric.ball (0 : R2) ρ →
      ContDiff ℝ ∞ h →
      tsupport h ⊆ Metric.ball (0 : R2) ρ →
      ContDiff ℝ ∞ (fun x ↦ f x + h x) ∧ tsupport (fun x ↦ f x + h x) ⊆ Metric.ball (0 : R2) ρ := by
    intro f h hf hfs hh hhs
    exact ⟨hf.add hh, (tsupport_add f h).trans (Set.union_subset hfs hhs)⟩
  induction n with
  | zero =>
    intro l q
    refine ⟨⟨contDiff_const,
        by simp [sumTo, Layer.Pres2.sum, Layer.Pres2.zero, Analysis.Pres.zero]⟩,
      ⟨contDiff_const,
        by simp [sumTo, Layer.Pres2.sum, Layer.Pres2.zero, Analysis.Pres.zero]⟩⟩
  | succ n ih =>
    intro l q
    have ih' := ih (fun i hi hin ↦ hZ i hi (Nat.le_succ_of_le hin)) l q
    have hn := hZ (n + 1) (by omega) le_rfl l q
    obtain ⟨c1, s1⟩ := hcoef _ l q ih'.1.1 ih'.1.2
    obtain ⟨c2, s2⟩ := hcoef _ l q hn.1.1 hn.1.2
    obtain ⟨c3, s3⟩ := hcoef _ l q ih'.2.1 ih'.2.2
    obtain ⟨c4, s4⟩ := hcoef _ l q hn.2.1 hn.2.2
    refine ⟨?_, ?_⟩
    · change ContDiff ℝ ∞ (fun x ↦
          (sumTo Z n).th.coef l q t x + (Z (n + 1)).th.coef l q t x) ∧
        tsupport (fun x ↦ (sumTo Z n).th.coef l q t x + (Z (n + 1)).th.coef l q t x) ⊆ _
      exact hadd _ _ c1 s1 c2 s2
    · change ContDiff ℝ ∞ (fun x ↦
          (sumTo Z n).om.coef l q t x + (Z (n + 1)).om.coef l q t x) ∧
        tsupport (fun x ↦ (sumTo Z n).om.coef l q t x + (Z (n + 1)).om.coef l q t x) ⊆ _
      exact hadd _ _ c3 s3 c4 s4

/-- The realized dot product of the model velocity of `P` with the gradient of `Q` is the advection
of the realized `Q` by the model velocity field of `P`. -/
private theorem lemma47i_ring_base_aux_dot (g : RingGeom) {κ : ℝ} {M : ℕ} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (t γ CX ℓ' : ℝ) (hxc : g.NodeOK (B.xc t))
    (hph : PhaseRegimeRing g (R.X t) M γ CX ℓ') (hN : 1 ≤ N) (P Q : Analysis.Pres)
    (hg : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.g l q t) ∧ tsupport (P.g l q t) ⊆
      Metric.ball (0 : R2) ℓ')
    (hQ : ∀ (l : ℕ) (s : Fin 2), Differentiable ℝ (Q.g l s t)) (x : R2) :
    Layer.realTrig R.X N (Analysis.Pres.dot (fun m ↦ vMpres g B.xc M R.X N P m) (fun m ↦
      Layer.presGrad R.X N m Q)) t x =
      advect (Def46r.vMfun B R N P t) (Layer.realTrig R.X N Q t) x := by
  have hX : Differentiable ℝ (R.X t) := Analysis.R10_propagator_aux1 (R.Xt t)
  rw [(Layer.realTrig_mul R.X N Analysis.Pres.zero Analysis.Pres.zero (fun m ↦
      vMpres g B.xc M R.X N P m)
    (fun m ↦ Layer.presGrad R.X N m Q) t x).2]
  simp only [advect, Fin.sum_univ_two]
  rw [← lemma47i_ring_base_aux_vMreal g R N t γ CX ℓ' hxc hph hN P hg 0 x,
    ← lemma47i_ring_base_aux_vMreal g R N t γ CX ℓ' hxc hph hN P hg 1 x,
    (Layer.realTrig_presGrad R.X N Q t 0 hX hQ x).1,
      (Layer.realTrig_presGrad R.X N Q t 1 hX hQ x).1]

/-- The background swirl gradient paired with the frozen packet velocity is
`-∑ p_l(ξ, G) P_{l,q} sin Φ`. -/
private theorem lemma47i_ring_base_aux_Fr {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (P : Analysis.Pres) (t : ℝ) (x : R2) :
    B.G t 0 * Layer.uFrFun R.X N (R.xi N) P t x 0 + B.G t 1 * Layer.uFrFun R.X N (R.xi N) P t x 1 =
      -∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
        Layer.pCoef l (R.xi N t) (B.G t) * P.g l q t x *
          Real.sin (Layer.Pres2.phase R.X N l q t x) := by
  have h : ∀ l (q : Fin 2),
      B.G t 0 * Layer.uFr (R.xi N t) l (Layer.Pres2.phase R.X N l q t) (P.g l q t) x 0 +
      B.G t 1 * Layer.uFr (R.xi N t) l (Layer.Pres2.phase R.X N l q t) (P.g l q t) x 1 =
      -(Layer.pCoef l (R.xi N t) (B.G t) * P.g l q t x *
        Real.sin (Layer.Pres2.phase R.X N l q t x)) := by
    intro l q
    rw [← inner_uFr_G R N l q (P.g l q t) t x]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Layer.uFrFun, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact h l q

/-- The background swirl and vorticity are differentiable at offsets where `r > 0`. -/
theorem differentiableAt_Th_Om {g : RingGeom} {B : NodeBackground g} (hwf : B.WellFormed) (t : ℝ)
    (ht : t ∈ Icc B.tIn B.τ)
    (x : R2) (hx : x ∈ halfPlaneN g (B.xc t)) :
    DifferentiableAt ℝ (B.Th t) x ∧ DifferentiableAt ℝ (B.Om t) x := by
  have hW : IsOpen (halfPlaneN g (B.xc t)) := by
    have hc : Continuous (fun y : R2 ↦ g.radN (B.xc t) y) := by
      unfold RingGeom.radN RingGeom.rad Ring3D.rr
      fun_prop
    exact isOpen_lt continuous_const hc
  have hThW : ContDiffOn ℝ ∞ (B.Th t) (halfPlaneN g (B.xc t)) := by
    exact hwf.smoothTh.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨ht, hy⟩)
  have hUW : ContDiffOn ℝ ∞ (B.U t) (halfPlaneN g (B.xc t)) := by
    exact hwf.smoothU.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨ht, hy⟩)
  have hOmEq : ∀ y ∈ halfPlaneN g (B.xc t), B.Om t y = curl2 (B.U t) y := by
    exact fun y hy ↦ hwf.Om_eq t ht y hy
  refine ⟨(hThW.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hx), ?_⟩
  have hUk : ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun y ↦ B.U t y k) (halfPlaneN g (B.xc t)) := fun k ↦ by
    fun_prop
  have hpd : ∀ i k : Fin 2, DifferentiableAt ℝ (pd i (fun y ↦ B.U t y k)) x := fun i k ↦ by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ (fun y ↦ B.U t y k)) (halfPlaneN g (B.xc t)) :=
      (hUk k).fderiv_of_isOpen hW (WithTop.coe_le_coe.2 le_top)
    have h2 : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ B.U t y k)) x :=
      (h1.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hx)
    have h3 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun y ↦ B.U t y k) y (e i)) x :=
      ((ContinuousLinearMap.apply ℝ ℝ (e i)).differentiableAt).comp x h2
    exact h3
  have hcurl : DifferentiableAt ℝ (fun y ↦
      pd 0 (fun z ↦ (B.U t z) 1) y - pd 1 (fun z ↦ (B.U t z) 0) y) x :=
    (hpd 0 1).sub (hpd 1 0)
  refine hcurl.congr_of_eventuallyEq ?_
  filter_upwards [hW.mem_nhds hx] with y hy
  rw [hOmEq y hy]
  rfl

/-- The swirl identity of one step: the time derivative of piece `j` against the background and the
earlier pieces equals the force of the step minus the cross advections. -/
private theorem lemma47i_ring_base_aux_idG (Cg : ℝ) (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hH : RecipeHyp p R K Nprev Cg)
    (Z : ℕ → Layer.Pres2) (j : ℕ) (hj : 1 ≤ j) (hL : (Z j).om.L = (Z j).th.L)
    (hZ : ∀ i, 1 ≤ i → i ≤ j → ∀ s ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
      (ContDiff ℝ ∞ ((Z i).th.g l q s) ∧ tsupport ((Z i).th.g l q s) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell)) ∧
      (ContDiff ℝ ∞ ((Z i).om.g l q s) ∧ tsupport ((Z i).om.g l q s) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell)))
    (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) (x : R2) (hx : x ∈ halfPlaneN g (B.xc t)) :
    ∑ l ∈ Finset.range ((Z j).th.L + 1), ∑ q : Fin 2,
        LmodeTh R p.N l q ((Z j).th.g l q t) ((Z j).om.g l q t) t x
      = Def46r.FgG B Kop R p.N Z j t x + Layer.realTrig R.X p.N (Def46r.FtG B R p.N Z j) t x
        - advect (fun y ↦ B.U t y + Def46r.vEx B Kop R p.N (sumTo Z (j - 1)) t y)
            (Layer.Pres2.realTh R.X p.N (Z j) t) x
        - advect (Def46r.vEx B Kop R p.N (Z j) t)
            (fun y ↦ B.Th t y + Layer.Pres2.realTh R.X p.N (sumTo Z j) t y) x := by
  classical
  have hX : Differentiable ℝ (R.X t) := Analysis.R10_propagator_aux1 (R.Xt t)
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hH.gauge.N_ge
  have hNpos : 0 < p.N := by linarith
  have hκ : 0 < κ := hH.gauge.kappa.1
  have hA : 0 < B.Aflat := lt_of_lt_of_le one_pos hH.gauge.Aflat.1
  have hxc : g.NodeOK (B.xc t) := hH.wf.node_ok t ht
  have hph := hH.phase t ht
  have ha : R.a t = R.a0 t := (hH.exact t ht).1
  have hpc : ∀ l : ℕ, B.sigma κ * R.a t / (B.nu κ p.N * l) = Layer.pCoef l (R.xi p.N t) (B.G t) :=
    fun l ↦ lemma47i_ring_base_aux_pcoef R p.N t hκ hA hNpos ha l
  set P := Z j
  have hgPt : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.th.g l q t) ∧
      tsupport (P.th.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
        fun l q ↦ (hZ j hj le_rfl t ht l q).1
  have hgP : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.om.g l q t) ∧
      tsupport (P.om.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
        fun l q ↦ (hZ j hj le_rfl t ht l q).2
  have hSreg := lemma47i_ring_base_aux_sumReg Z t (p.gammaStar * p.ell) j
    (fun i hi hij ↦ hZ i hi hij t ht)
  have hSreg' := lemma47i_ring_base_aux_sumReg Z t (p.gammaStar * p.ell) (j - 1)
    (fun i hi hij ↦ hZ i hi (by omega) t ht)
  have hZd : ∀ (l : ℕ) (q : Fin 2), Differentiable ℝ (P.th.g l q t) := fun l q ↦
    (hgPt l q).1.differentiable (by simp)
  have hSd : ∀ (l : ℕ) (q : Fin 2), Differentiable ℝ ((sumTo Z j).th.g l q t) := fun l q ↦
    (hSreg l q).1.1.differentiable (by simp)
  have hTh : DifferentiableAt ℝ (B.Th t) x := (differentiableAt_Th_Om hH.wf t ht x hx).1
  have hvM : ∀ (m : Fin 2) (y : R2), Def46r.vMfun B R p.N P.om t y m =
      Layer.realTrig R.X p.N (vMpres g B.xc p.M R.X p.N P.om m) t y := fun m y ↦
    lemma47i_ring_base_aux_vMreal g R p.N t _ _ _ hxc hph hN1 P.om hgP m y
  have hvMo : ∀ (m : Fin 2) (y : R2), Def46r.vMfun B R p.N (sumTo Z (j - 1)).om t y m =
      Layer.realTrig R.X p.N (vMpres g B.xc p.M R.X p.N (sumTo Z (j - 1)).om m) t y :=
        fun m y ↦
    lemma47i_ring_base_aux_vMreal g R p.N t _ _ _ hxc hph hN1 _ (fun l q ↦ (hSreg' l q).2) m y
  set N := p.N
  set θ := Layer.Pres2.realTh R.X N P t
  have hθeq : θ = Layer.realTrig R.X N P.th t := rfl
  set Sj := Layer.Pres2.realTh R.X N (sumTo Z j) t
  set uM := Def46r.vMfun B R N P.om t with huM
  set uMo := Def46r.vMfun B R N (sumTo Z (j - 1)).om t
  set A := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    P.th.g l q t x * advect (B.PMU p.M t) (fun y ↦
      Real.sin (Layer.Pres2.phase R.X N l q t y)) x with hA'
  set Bm := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    advect (B.PMU p.M t) (P.th.g l q t) x * Real.sin (Layer.Pres2.phase R.X N l q t x) with hBm
  set B1 := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    advect (B.PMU 1 t) (P.th.g l q t) x * Real.sin (Layer.Pres2.phase R.X N l q t x) with hB1
  set Cp := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    Layer.pCoef l (R.xi N t) (B.G t) * P.om.g l q t x *
      Real.sin (Layer.Pres2.phase R.X N l q t x) with hCp
  set D := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    P.th.g l q t x * (N * l) * R.RX t x * Real.cos (Layer.Pres2.phase R.X N l q t x) with hD
  have hLHS : ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
      LmodeTh R N l q (P.th.g l q t) (P.om.g l q t) t x = -A - B1 + Cp + D := by
    rw [hA', hB1, hCp, hD]
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    unfold LmodeTh
    rw [hpc l]
    ring
  have Ladd : ∀ P' Q' : Analysis.Pres, Layer.realTrig R.X N (Analysis.Pres.add P' Q') t x =
      Layer.realTrig R.X N P' t x + Layer.realTrig R.X N Q' t x :=
    fun P' Q' ↦ (Layer.realTrig_linear R.X N P' Q' (fun _ _ ↦ 0) t x).1
  have Lneg : ∀ P' : Analysis.Pres, Layer.realTrig R.X N (Analysis.Pres.neg P') t x =
      -Layer.realTrig R.X N P' t x :=
    fun P' ↦ (Layer.realTrig_linear R.X N P' P' (fun _ _ ↦ 0) t x).2.1
  have Lsmul : ∀ (a : ℝ → R2 → ℝ) (P' : Analysis.Pres),
      Layer.realTrig R.X N (Analysis.Pres.smulFun a P') t x =
      a t x * Layer.realTrig R.X N P' t x :=
    fun a P' ↦ (Layer.realTrig_linear R.X N P' P' a t x).2.2.1
  have Lpos : ∀ P' : Analysis.Pres, Layer.realTrig R.X N P' t x =
      Layer.realTrig R.X N (Analysis.Pres.Ppos P') t x + Analysis.Pres.P0 P' t x :=
    fun P' ↦ (Layer.realTrig_linear R.X N P' P' (fun _ _ ↦ 0) t x).2.2.2
  have hPMU : advect (B.PMU p.M t) θ x = Bm + A := by
    rw [hθeq, Layer.advect_realTrig R.X N P.th t hX hZd]
  have hgoodTr : Def46r.FgG_transport B R N Z j t x = advect (B.U t) θ x -
      advect (B.PMU p.M t) θ x :=
    (Layer.advect_add_sub_vel _ _ _ _).2
  have hFtTr : Layer.realTrig R.X N (Def46r.FtG_transport B R N Z j) t x = Bm - B1 := by
    unfold Def46r.FtG_transport
    rw [Ladd, Lsmul, Lsmul, Layer.realTrig_presGradCoeff, Layer.realTrig_presGradCoeff, hBm, hB1,
      ← Finset.sum_sub_distrib]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [advect]
    ring
  have hQuad : Layer.realTrig R.X N (Def46r.FtG_quad B R N Z j) t x +
      Def46r.FgG_quad B R N Z j t x =
      advect uM Sj x + advect uMo θ x := by
    unfold Def46r.FtG_quad Def46r.FgG_quad
    rw [← Lpos]
    unfold Def46r.quadG
    rw [Ladd, lemma47i_ring_base_aux_dot g R N t _ _ _ hxc hph hN1 _ _ hgP hSd x,
      lemma47i_ring_base_aux_dot g R N t _ _ _ hxc hph hN1 _ _ (fun l q ↦ (hSreg' l q).2) hZd x]
    rfl
  have hLeakS : Def46r.FgG_leakSelf B Kop R N Z j t x =
      advect (Def46r.vEx B Kop R N P t) Sj x - advect uM Sj x :=
        (Layer.advect_add_sub_vel _ _ _ _).2
  have hLeakO : Def46r.FgG_leakOlder B Kop R N Z j t x =
      advect (Def46r.vEx B Kop R N (sumTo Z (j - 1)) t) θ x - advect uMo θ x :=
    (Layer.advect_add_sub_vel _ _ _ _).2
  have hBrace : Def46r.FgG_brace B Kop R N Z j t x =
      advect (Def46r.vEx B Kop R N P t) (B.Th t) x - advect uM (B.PMTh p.M t) x := rfl
  have hTay : Layer.realTrig R.X N (Def46r.FtG_taylor B R N Z j) t x =
      advect uM (B.PMTh p.M t) x - advect uM (B.PMTh 1 t) x := by
    unfold Def46r.FtG_taylor
    rw [Ladd, Lsmul, Lsmul, ← hvM 0 x, ← hvM 1 x]
    simp only [advect, huM]
    ring
  have hFro : Layer.realTrig R.X N (Def46r.FtG_frozen B R N Z j) t x =
      advect uM (B.PMTh 1 t) x + Cp := by
    unfold Def46r.FtG_frozen wMpres
    rw [Ladd, Lsmul, Lsmul, Ladd, Ladd, Lneg, Lneg, ← hvM 0 x, ← hvM 1 x,
      ← Layer.uFrPres_real R.X N (R.xi N) P.om t 0 x,
        ← Layer.uFrPres_real R.X N (R.xi N) P.om t 1 x]
    have hfr := lemma47i_ring_base_aux_Fr R N P.om t x
    rw [show P.om.L = P.th.L from hL] at hfr
    simp only [advect, Layer.pd_PMTh_one, huM, hCp]
    linarith [hfr]
  have hRX : Def46r.FgG_RX B R N Z j t x = D := by
    simp only [hD, Def46r.FgG_RX]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hFg : Def46r.FgG B Kop R N Z j t x = Def46r.FgG_quad B R N Z j t x +
      Def46r.FgG_leakSelf B Kop R N Z j t x +
      Def46r.FgG_leakOlder B Kop R N Z j t x + Def46r.FgG_brace B Kop R N Z j t x +
      Def46r.FgG_transport B R N Z j t x + Def46r.FgG_RX B R N Z j t x := rfl
  have hFt : Layer.realTrig R.X N (Def46r.FtG B R N Z j) t x =
      Layer.realTrig R.X N (Def46r.FtG_quad B R N Z j) t x +
      Layer.realTrig R.X N (Def46r.FtG_taylor B R N Z j) t x +
        Layer.realTrig R.X N (Def46r.FtG_frozen B R N Z j) t x +
      Layer.realTrig R.X N (Def46r.FtG_transport B R N Z j) t x := by
    unfold Def46r.FtG
    rw [Ladd, Ladd, Ladd]
  have hV : advect (fun y ↦ B.U t y + Def46r.vEx B Kop R N (sumTo Z (j - 1)) t y) θ x
      = advect (B.U t) θ x + advect (Def46r.vEx B Kop R N (sumTo Z (j - 1)) t) θ x :=
    (Layer.advect_add_sub_vel _ _ _ _).1
  have hSc : advect (Def46r.vEx B Kop R N P t) (fun y ↦ B.Th t y + Sj y) x
      = advect (Def46r.vEx B Kop R N P t) (B.Th t) x + advect (Def46r.vEx B Kop R N P t) Sj x := by
    exact (Layer.advect_add_sub_mul _ hTh
      ((Layer.differentiable_realTh R.X N (sumTo Z j) t hX hSd) x)).1
  rw [hLHS, hFg, hFt, hV, hSc]
  linarith [hPMU, hgoodTr, hFtTr, hQuad, hLeakS, hLeakO, hBrace, hTay, hFro, hRX]

/-- A product of presentations with differentiable envelopes has differentiable envelopes. -/
private theorem lemma47i_ring_base_aux_mulD (P Q : Analysis.Pres) (t : ℝ)
    (hP : ∀ (l : ℕ) (s : Fin 2), Differentiable ℝ (P.g l s t))
    (hQ : ∀ (l : ℕ) (s : Fin 2), Differentiable ℝ (Q.g l s t)) :
    ∀ (l : ℕ) (s : Fin 2), Differentiable ℝ ((Analysis.Pres.mul P Q).g l s t) := by
  intro l s
  have h00 := hP; have h01 := hQ
  unfold Analysis.Pres.mul
  dsimp only
  refine Differentiable.fun_sum fun l₁ _ ↦ Differentiable.fun_sum fun l₂ _ ↦ ?_
  have a0 := hP l₁ 0; have a1 := hP l₁ 1; have b0 := hQ l₂ 0; have b1 := hQ l₂ 1
  by_cases hs : s = 0 <;> by_cases h1 : l₁ + l₂ = l <;> by_cases h2 : ((l₁ : ℤ) - l₂).natAbs = l <;>
    simp only [hs, h1, h2, ite_true, ite_false, add_zero, zero_add] <;> fun_prop

/-- With exact coefficients, `σ b ν l = κ_C l ξ_0`. -/
private theorem lemma47i_ring_base_aux_qcoef {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N t : ℝ) (hκ : 0 < κ) (hA : 0 < B.Aflat)
    (hb : κ * R.b t = B.kappaC t * R.b0 t) (l : ℕ) :
    B.sigma κ * R.b t * (B.nu κ N * l) = B.kappaC t * ((l : ℝ) * (R.xi N t) 0) := by
  have hA' : B.Aflat ≠ 0 := hA.ne'
  have h2 : Real.sqrt (κ / B.Aflat) * Real.sqrt (κ * B.Aflat) = κ := by
    rw [← Real.sqrt_mul (div_pos hκ hA).le, show κ / B.Aflat * (κ * B.Aflat) = κ ^ 2 by field_simp,
      Real.sqrt_sq hκ.le]
  have hb0 : R.b0 t = (R.xiN t) 0 := rfl
  have hxi : (R.xi N t) 0 = N * (R.xiN t) 0 := by simp [NodeRecipeKin.xi]
  unfold Layer.Background.sigma Layer.Background.nu
  rw [hxi]
  calc Real.sqrt (κ * B.Aflat) * R.b t * (N * Real.sqrt (κ / B.Aflat) * l)
      = (Real.sqrt (κ / B.Aflat) * Real.sqrt (κ * B.Aflat)) * R.b t * N * l := by ring
    _ = (κ * R.b t) * N * l := by rw [h2]
    _ = (B.kappaC t * R.b0 t) * N * l := by rw [hb]
    _ = B.kappaC t * ((l : ℝ) * (N * (R.xiN t) 0)) := by rw [hb0]; ring

/-- The axial component of the wave vector is `N ∂_z X(0)`. -/
private theorem lemma47i_ring_base_aux_xi0 {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N t : ℝ) : (R.xi N t) 0 = N * pd 0 (R.X t) 0 := by
  have h := (Layer.fderiv_poly_eval_zero_e (R.Xt t)).1
  change (N • R.xiN t) 0 = N * fderiv ℝ (Analysis.Poly.eval (R.Xt t)) 0 (e 0)
  rw [h]; rfl

/-- The vorticity identity of one step, with the stretching and torque terms of the ring. -/
private theorem lemma47i_ring_base_aux_idO (Cg : ℝ) (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hH : RecipeHyp p R K Nprev Cg)
    (Z : ℕ → Layer.Pres2) (j : ℕ) (hj : 1 ≤ j) (hL : (Z j).om.L = (Z j).th.L)
    (hZ : ∀ i, 1 ≤ i → i ≤ j → ∀ s ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
      (ContDiff ℝ ∞ ((Z i).th.g l q s) ∧ tsupport ((Z i).th.g l q s) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell)) ∧
      (ContDiff ℝ ∞ ((Z i).om.g l q s) ∧ tsupport ((Z i).om.g l q s) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell)))
    (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) (x : R2) (hx : x ∈ halfPlaneN g (B.xc t)) :
    ∑ l ∈ Finset.range ((Z j).th.L + 1), ∑ q : Fin 2,
        LmodeOm R p.N l q ((Z j).th.g l q t) ((Z j).om.g l q t) t x
      = Def46r.FgO B Kop R p.N Z j t x + Layer.realTrig R.X p.N (Def46r.FtOTrig B R p.N Z j) t x
        + (stretchFrame g B (fun y ↦ B.U t y + Def46r.vEx B Kop R p.N (sumTo Z (j - 1)) t y
              + Def46r.vEx B Kop R p.N (Z j) t y) t x
              * (B.Om t x + Layer.Pres2.realOm R.X p.N (sumTo Z j) t x)
            - stretchFrame g B (fun y ↦
              B.U t y + Def46r.vEx B Kop R p.N (sumTo Z (j - 1)) t y) t x
              * (B.Om t x + Layer.Pres2.realOm R.X p.N (sumTo Z (j - 1)) t x))
        + (torqueFrame g (B.xc t) (fun y ↦
          B.Th t y + Layer.Pres2.realTh R.X p.N (sumTo Z j) t y) x
            - torqueFrame g (B.xc t) (fun y ↦
              B.Th t y + Layer.Pres2.realTh R.X p.N (sumTo Z (j - 1)) t y) x)
        - advect (fun y ↦ B.U t y + Def46r.vEx B Kop R p.N (sumTo Z (j - 1)) t y)
            (Layer.Pres2.realOm R.X p.N (Z j) t) x
        - advect (Def46r.vEx B Kop R p.N (Z j) t)
            (fun y ↦ B.Om t y + Layer.Pres2.realOm R.X p.N (sumTo Z j) t y) x := by
  classical
  have hX : Differentiable ℝ (R.X t) := Analysis.R10_propagator_aux1 (R.Xt t)
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hH.gauge.N_ge
  have hNpos : 0 < p.N := by linarith
  have hκ : 0 < κ := hH.gauge.kappa.1
  have hA : 0 < B.Aflat := lt_of_lt_of_le one_pos hH.gauge.Aflat.1
  have hxc : g.NodeOK (B.xc t) := hH.wf.node_ok t ht
  have hph := hH.phase t ht
  have hb : κ * R.b t = B.kappaC t * R.b0 t := (hH.exact t ht).2
  have htc : ∀ l : ℕ, B.sigma κ * R.b t * (B.nu κ p.N * l) =
      B.kappaC t * ((l : ℝ) * (R.xi p.N t) 0) :=
    fun l ↦ lemma47i_ring_base_aux_qcoef R p.N t hκ hA hb l
  have hXi0 : (R.xi p.N t) 0 = p.N * pd 0 (R.X t) 0 := lemma47i_ring_base_aux_xi0 R p.N t
  have hrc : 0 < B.rc t := by
    have h1 : |(B.xc t) 1| ≤ ‖B.xc t‖ := by
      have := PiLp.norm_apply_le (B.xc t) 1; rwa [Real.norm_eq_abs] at this
    have h2 : ‖B.xc t‖ ≤ g.R₀ / 2 := hxc
    have h3 := g.R₀_le; have h4 := g.r₀_pos
    change 0 < Ring3D.rr g.r₀ (B.xc t)
    unfold Ring3D.rr
    have := (abs_le.mp h1).1
    linarith
  have hxdot : (nodeVel B.xc t) 1 = B.mu t * B.rc t := by
    have h : g.rc B.xc t ≠ 0 := ne_of_gt hrc
    change (nodeVel B.xc t) 1 = (nodeVel B.xc t) 1 / g.rc B.xc t * g.rc B.xc t
    field_simp
  set P := Z j with hPdef
  have hgPt : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.th.g l q t) ∧
      tsupport (P.th.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
        fun l q ↦ (hZ j hj le_rfl t ht l q).1
  have hgP : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.om.g l q t) ∧
      tsupport (P.om.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
        fun l q ↦ (hZ j hj le_rfl t ht l q).2
  have hSreg := lemma47i_ring_base_aux_sumReg Z t (p.gammaStar * p.ell) j
    (fun i hi hij ↦ hZ i hi hij t ht)
  have hSreg' := lemma47i_ring_base_aux_sumReg Z t (p.gammaStar * p.ell) (j - 1)
    (fun i hi hij ↦ hZ i hi (by omega) t ht)
  have hZd : ∀ (l : ℕ) (q : Fin 2), Differentiable ℝ (P.th.g l q t) := fun l q ↦
    (hgPt l q).1.differentiable (by simp)
  have hZo : ∀ (l : ℕ) (q : Fin 2), Differentiable ℝ (P.om.g l q t) := fun l q ↦
    (hgP l q).1.differentiable (by simp)
  have hSd : ∀ (l : ℕ) (q : Fin 2), Differentiable ℝ ((sumTo Z j).th.g l q t) := fun l q ↦
    (hSreg l q).1.1.differentiable (by simp)
  have hSo : ∀ (l : ℕ) (q : Fin 2), Differentiable ℝ ((sumTo Z j).om.g l q t) := fun l q ↦
    (hSreg l q).2.1.differentiable (by simp)
  have hSd' : ∀ (l : ℕ) (q : Fin 2), Differentiable ℝ ((sumTo Z (j - 1)).th.g l q t) :=
    fun l q ↦
    (hSreg' l q).1.1.differentiable (by simp)
  have hTh : DifferentiableAt ℝ (B.Th t) x := (differentiableAt_Th_Om hH.wf t ht x hx).1
  have hOm : DifferentiableAt ℝ (B.Om t) x := (differentiableAt_Th_Om hH.wf t ht x hx).2
  have hvM : ∀ (m : Fin 2) (y : R2), Def46r.vMfun B R p.N P.om t y m =
      Layer.realTrig R.X p.N (vMpres g B.xc p.M R.X p.N P.om m) t y := fun m y ↦
    lemma47i_ring_base_aux_vMreal g R p.N t _ _ _ hxc hph hN1 P.om hgP m y
  have hvMo : ∀ (m : Fin 2) (y : R2), Def46r.vMfun B R p.N (sumTo Z (j - 1)).om t y m =
      Layer.realTrig R.X p.N (vMpres g B.xc p.M R.X p.N (sumTo Z (j - 1)).om m) t y :=
        fun m y ↦
    lemma47i_ring_base_aux_vMreal g R p.N t _ _ _ hxc hph hN1 _ (fun l q ↦ (hSreg' l q).2) m y
  set N := p.N
  set θ := Layer.Pres2.realTh R.X N P t with hθ
  have hθeq : θ = Layer.realTrig R.X N P.th t := rfl
  set wom := Layer.Pres2.realOm R.X N P t with hwom
  set Sθj := Layer.Pres2.realTh R.X N (sumTo Z j) t with hSθj
  set Sθ' := Layer.Pres2.realTh R.X N (sumTo Z (j - 1)) t with hSθ'
  set Soj := Layer.Pres2.realOm R.X N (sumTo Z j) t with hSoj
  set So' := Layer.Pres2.realOm R.X N (sumTo Z (j - 1)) t with hSo'
  set uM := Def46r.vMfun B R N P.om t with huM
  set uMo := Def46r.vMfun B R N (sumTo Z (j - 1)).om t with huMo
  have hro : ∀ P' : Layer.Pres2, Layer.realTrig R.X N (Layer.omToTrig P'.om) t =
      Layer.Pres2.realOm R.X N P' t :=
    fun P' ↦ funext fun y ↦ ((Layer.realTrig_omToTrig R.X N P' P'.om t y).1).symm
  have hsplit : sumTo Z j = Layer.Pres2.add (sumTo Z (j - 1)) (Z j) := by
    obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    subst hk
    simp only [Nat.add_sub_cancel]
    rfl
  have hSθj_eq : ∀ y, Sθj y = Sθ' y + θ y := fun y ↦ by
    rw [hSθj, hsplit]; exact (Layer.realPres2_linear R.X N _ _ (fun i ↦ Z i) 0 (fun _ ↦ 0) t y).1
  have hSoj_eq : ∀ y, Soj y = So' y + wom y := fun y ↦ by
    rw [hSoj, hsplit]; exact (Layer.realPres2_linear R.X N _ _ (fun i ↦ Z i) 0 (fun _ ↦ 0) t y).2.1
  have hθD : Differentiable ℝ θ := Layer.differentiable_realTh R.X N P t hX hZd
  have hSθjD : Differentiable ℝ Sθj := Layer.differentiable_realTh R.X N _ t hX hSd
  have hSθ'D : Differentiable ℝ Sθ' := Layer.differentiable_realTh R.X N _ t hX hSd'
  have hSojD : Differentiable ℝ Soj := Layer.differentiable_realOm R.X N _ t hX hSo
  have Ladd : ∀ P' Q' : Analysis.Pres, Layer.realTrig R.X N (Analysis.Pres.add P' Q') t x =
      Layer.realTrig R.X N P' t x + Layer.realTrig R.X N Q' t x :=
    fun P' Q' ↦ (Layer.realTrig_linear R.X N P' Q' (fun _ _ ↦ 0) t x).1
  have Lneg : ∀ P' : Analysis.Pres, Layer.realTrig R.X N (Analysis.Pres.neg P') t x =
      -Layer.realTrig R.X N P' t x :=
    fun P' ↦ (Layer.realTrig_linear R.X N P' P' (fun _ _ ↦ 0) t x).2.1
  have Lsmul : ∀ (a : ℝ → R2 → ℝ) (P' : Analysis.Pres),
      Layer.realTrig R.X N (Analysis.Pres.smulFun a P') t x =
      a t x * Layer.realTrig R.X N P' t x :=
    fun a P' ↦ (Layer.realTrig_linear R.X N P' P' a t x).2.2.1
  have Lpos : ∀ P' : Analysis.Pres, Layer.realTrig R.X N P' t x =
      Layer.realTrig R.X N (Analysis.Pres.Ppos P') t x + Analysis.Pres.P0 P' t x :=
    fun P' ↦ (Layer.realTrig_linear R.X N P' P' (fun _ _ ↦ 0) t x).2.2.2
  have Lmul : ∀ P' Q' : Analysis.Pres, Layer.realTrig R.X N (Analysis.Pres.mul P' Q') t x =
      Layer.realTrig R.X N P' t x * Layer.realTrig R.X N Q' t x :=
    fun P' Q' ↦
      (Layer.realTrig_mul R.X N P' Q' (fun _ ↦ Analysis.Pres.zero)
        (fun _ ↦ Analysis.Pres.zero) t x).1
  set A := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    P.om.g l q t x * advect (B.PMU p.M t) (fun y ↦
      Real.cos (Layer.Pres2.phase R.X N l q t y)) x with hA'
  set Bm := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    advect (B.PMU p.M t) (P.om.g l q t) x * Real.cos (Layer.Pres2.phase R.X N l q t x) with hBm
  set B1 := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    advect (B.PMU 1 t) (P.om.g l q t) x * Real.cos (Layer.Pres2.phase R.X N l q t x) with hB1
  set J0 := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    P.th.g l q t x * (N * l * pd 0 (R.X t) 0) * Real.cos (Layer.Pres2.phase R.X N l q t x) with hJ0
  set Jx := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    P.th.g l q t x * (N * l * pd 0 (R.X t) x) * Real.cos (Layer.Pres2.phase R.X N l q t x) with hJx
  set E := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    pd 0 (P.th.g l q t) x * Real.sin (Layer.Pres2.phase R.X N l q t x) with hE
  set D := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    P.om.g l q t x * (N * l) * R.RX t x * Real.sin (Layer.Pres2.phase R.X N l q t x) with hD
  have hwomsum : wom x = ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
      P.om.g l q t x * Real.cos (Layer.Pres2.phase R.X N l q t x) := by
    rw [hwom, ← hL]; rfl
  have hLHS : ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
      LmodeOm R N l q (P.th.g l q t) (P.om.g l q t) t x = -A - B1 + B.kappaC t * J0 +
        B.mu t * wom x - D := by
    rw [hA', hB1, hJ0, hD, hwomsum]
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    unfold LmodeOm
    rw [htc l, hXi0]
    ring
  have hPMU : advect (B.PMU p.M t) wom x = Bm + A := by
    rw [hwom, Layer.advect_realOm R.X N P t hX hZo, hBm, hA', hL]
  have hgoodTr : Def46r.FgO_transport B R N Z j t x =
      advect (B.U t) wom x - advect (B.PMU p.M t) wom x -
        ((B.U t x 1 / B.rad t x - B.PMU p.M t x 1 * B.PMinvR p.M t x) +
          B.mu t * (B.rc t / B.rad t x - B.PMrcOverR p.M t x)) * wom x := by
    unfold Def46r.FgO_transport
    rw [(Layer.advect_add_sub_vel _ _ _ _).2]
  have hPGC : ∀ m : Fin 2, Layer.realTrig R.X N (Layer.presGradCoeff m (Layer.omToTrig P.om)) t x =
      ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
        pd m (P.om.g l q t) x * Real.cos (Layer.Pres2.phase R.X N l q t x) := by
    intro m
    rw [Layer.presGradCoeff_omToTrig,
      show Layer.presGradCoeff m P.om =
        (⟨P.th, Layer.presGradCoeff m P.om⟩ : Layer.Pres2).om from rfl, hro, ← hL]
    rfl
  have hFtTr : Layer.realTrig R.X N (Def46r.FtO_transport B R N Z j) t x = Bm - B1 := by
    unfold Def46r.FtO_transport
    rw [Ladd, Lsmul, Lsmul, hPGC, hPGC, hBm, hB1, ← Finset.sum_sub_distrib]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [advect]
    ring
  have hFtQuad : Layer.realTrig R.X N (Def46r.FtO_quad B R N Z j) t x =
      advect uM Soj x + advect uMo wom x - Analysis.Pres.P0 (Def46r.quadO B R N Z j) t x := by
    have h := Lpos (Def46r.quadO B R N Z j)
    unfold Def46r.FtO_quad
    have hq : Layer.realTrig R.X N (Def46r.quadO B R N Z j) t x =
        advect uM Soj x + advect uMo wom x := by
      unfold Def46r.quadO
      rw [Ladd, lemma47i_ring_base_aux_dot g R N t _ _ _ hxc hph hN1 _ _ hgP
          (Layer.differentiable_omToTrig_coef _ t hSo) x,
        lemma47i_ring_base_aux_dot g R N t _ _ _ hxc hph hN1 _ _ (fun l q ↦ (hSreg' l q).2)
          (Layer.differentiable_omToTrig_coef _ t hZo) x, hro, hro]
    linarith
  have hFtSQ : Layer.realTrig R.X N (Def46r.FtO_stretchQuad B R N Z j) t x =
      -B.PMinvR p.M t x * (uM x 1 * Soj x + uMo x 1 * wom x) -
        Analysis.Pres.P0 (Def46r.stretchQuadO B R N Z j) t x := by
    have h := Lpos (Def46r.stretchQuadO B R N Z j)
    unfold Def46r.FtO_stretchQuad
    have hq : Layer.realTrig R.X N (Def46r.stretchQuadO B R N Z j) t x =
        -B.PMinvR p.M t x * (uM x 1 * Soj x + uMo x 1 * wom x) := by
      unfold Def46r.stretchQuadO
      rw [Lsmul, Ladd, Lmul, Lmul, ← hvM 1 x, ← hvMo 1 x, congrFun (hro (sumTo Z j)) x,
        congrFun (hro P) x]
    linarith
  have hFgQuad : Def46r.FgO_quad B R N Z j t x =
      Analysis.Pres.P0 (Def46r.quadO B R N Z j) t x +
        Analysis.Pres.P0 (Def46r.stretchQuadO B R N Z j) t x := rfl
  have hAdv : Layer.realTrig R.X N (Def46r.FtO_Hline B R N Z j) t x +
      Layer.realTrig R.X N (Def46r.FtO_advTaylor B R N Z j) t x
      = advect uM (B.PMOm p.M t) x - B.PMOmOverR p.M t x * uM x 1 := by
    unfold Def46r.FtO_advTaylor
    rw [Ladd, Lneg]
    unfold Def46r.FtO_advectBg
    rw [Ladd, Ladd, Lsmul, Lsmul, Lsmul, ← hvM 0 x, ← hvM 1 x]
    simp only [advect, huM]
    ring
  have hStV : Layer.realTrig R.X N (Def46r.FtO_stretchV B R N Z j) t x =
      (-(B.PMU p.M t x 1 * B.PMinvR p.M t x) - B.mu t * (B.PMrcOverR p.M t x - 1)) * wom x := by
    unfold Def46r.FtO_stretchV
    rw [Lsmul, congrFun (hro P) x]
  have hJet : Layer.realTrig R.X N (Def46r.FtO_torqueJet B R N Z j) t x =
      -(B.PMkappa p.M t x - B.kappaC t) * Jx := by
    unfold Layer.realTrig Def46r.FtO_torqueJet
    rw [hJx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(Layer.requad_sum_sin R.X N l t x (fun _ ↦ 0) _).1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hCurv : Layer.realTrig R.X N (Def46r.FtO_torqueCurv B R N Z j) t x =
      -(B.kappaC t * (Jx - J0)) := by
    unfold Layer.realTrig Def46r.FtO_torqueCurv
    rw [hJx, hJ0, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(Layer.requad_sum_sin R.X N l t x (fun _ ↦ 0) _).1, ← Finset.sum_sub_distrib,
        Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hEnv : Layer.realTrig R.X N (Def46r.FtO_torqueEnv B R N Z j) t x =
      -(B.PMkappa p.M t x * E) := by
    unfold Layer.realTrig Def46r.FtO_torqueEnv
    rw [hE, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(Layer.requad_sum_sin R.X N l t x _ (fun _ ↦ 0)).2, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hdθ : pd 0 θ x = E + Jx := by
    have h := Layer.advect_realTrig R.X N P.th t hX hZd (fun _ ↦ e 0) x
    have hadv : ∀ f : R2 → ℝ, advect (fun _ ↦ e 0) f x = pd 0 f x := fun f ↦ by simp [advect, e]
    simp only [hadv] at h
    rw [hθeq, h, hE, hJx]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Layer.pd_sin_phase R.X N l q t hX 0 x]
    ring
  have hGz : Layer.realTrig R.X N (Def46r.FtO_gzNodal B R N Z j) t x +
      Layer.realTrig R.X N (Def46r.FtO_gzTaylor B R N Z j) t x
      = -(B.PMgz p.M t x * θ x) := by
    unfold Def46r.FtO_gzNodal Def46r.FtO_gzTaylor
    rw [Lsmul, Lsmul, hθeq]
    ring
  set Bil := Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR3 p.M t x)
    (Layer.presGrad R.X N 0 (Analysis.Pres.mul P.th
      (Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th)))
    with hBil
  have hmulD := lemma47i_ring_base_aux_mulD P.th
    (Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th) t hZd
    (fun l s ↦ by
      change Differentiable ℝ (fun y ↦ (sumTo Z (j - 1)).th.coef l s t y +
          (sumTo Z j).th.coef l s t y)
      exact (Layer.differentiable_coef _ l s t (hSd' l s)).add
          (Layer.differentiable_coef _ l s t (hSd l s)))
  have hprod :
      Layer.realTrig R.X N (Analysis.Pres.mul P.th
        (Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th)) t
      = fun y ↦ θ y * (Sθ' y + Sθj y) := by
    funext y
    rw [(Layer.realTrig_mul R.X N _ _ (fun _ ↦ Analysis.Pres.zero)
        (fun _ ↦ Analysis.Pres.zero) t y).1,
      (Layer.realTrig_linear R.X N _ _ (fun _ _ ↦ 0) t y).1]
    rfl
  have hBilReal : Layer.realTrig R.X N Bil t x =
      -B.PMinvR3 p.M t x * pd 0 (fun y ↦ θ y * (Sθ' y + Sθj y)) x := by
    rw [hBil, Lsmul, ← (Layer.realTrig_presGrad R.X N _ t 0 hX hmulD x).1, hprod]
  have hFtBil : Layer.realTrig R.X N (Def46r.FtO_bilinear B R N Z j) t x =
      -B.PMinvR3 p.M t x * pd 0 (fun y ↦ θ y * (Sθ' y + Sθj y)) x - Analysis.Pres.P0 Bil t x := by
    have h := Lpos Bil
    unfold Def46r.FtO_bilinear
    rw [← hBil]
    linarith [hBilReal]
  have hFgBil : Def46r.FgO_bilinearZero B R N Z j t x = Analysis.Pres.P0 Bil t x := by
    rw [hBil]; rfl
  have hLeakS : Def46r.FgO_leakSelf B Kop R N Z j t x =
      advect (Def46r.vEx B Kop R N P t) Soj x - advect uM Soj x
        - ((Def46r.vEx B Kop R N P t x - uM x) 1 / B.rad t x) * Soj x := by
    unfold Def46r.FgO_leakSelf
    rw [(Layer.advect_add_sub_vel _ _ _ _).2]
    rfl
  have hLeakO : Def46r.FgO_leakOlder B Kop R N Z j t x =
      advect (Def46r.vEx B Kop R N (sumTo Z (j - 1)) t) wom x - advect uMo wom x
        - ((Def46r.vEx B Kop R N (sumTo Z (j - 1)) t x - uMo x) 1 / B.rad t x) * wom x := by
    unfold Def46r.FgO_leakOlder
    rw [(Layer.advect_add_sub_vel _ _ _ _).2]
    rfl
  have hBrace : Def46r.FgO_brace B Kop R N Z j t x =
      (advect (Def46r.vEx B Kop R N P t) (B.Om t) x - (Def46r.vEx B Kop R N P t x) 1 /
        B.rad t x * B.Om t x) -
        (advect uM (B.PMOm p.M t) x - uM x 1 * B.PMOmOverR p.M t x) := rfl
  have hTqRem : Def46r.FgO_torqueRem B R N Z j t x =
      -((B.kappaEffN t x - B.PMkappa p.M t x) * pd 0 θ x) - (B.gzField t x - B.PMgz p.M t x) * θ x -
        ((B.rad t x ^ 3)⁻¹ - B.PMinvR3 p.M t x) * pd 0 (fun y ↦ θ y * (Sθ' y + Sθj y)) x := rfl
  have hStRem : Def46r.FgO_stretchRem B R N Z j t x =
      -(((B.rad t x)⁻¹ - B.PMinvR p.M t x) * (uM x 1 * Soj x + uMo x 1 * wom x)) := rfl
  have hRX : Def46r.FgO_RX B R N Z j t x = -D := by
    rw [hD]
    change -(∑ l ∈ Finset.range ((Z j).om.L + 1), ∑ q : Fin 2,
      (Z j).om.g l q t x * (N * l * R.RX t x) * Real.sin (Layer.Pres2.phase R.X N l q t x)) = _
    rw [hL]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hFg : Def46r.FgO B Kop R N Z j t x = Def46r.FgO_quad B R N Z j t x +
      Def46r.FgO_bilinearZero B R N Z j t x +
      Def46r.FgO_leakSelf B Kop R N Z j t x + Def46r.FgO_leakOlder B Kop R N Z j t x +
      Def46r.FgO_brace B Kop R N Z j t x + Def46r.FgO_transport B R N Z j t x +
      Def46r.FgO_torqueRem B R N Z j t x + Def46r.FgO_stretchRem B R N Z j t x +
        Def46r.FgO_RX B R N Z j t x := rfl
  have hFt : Layer.realTrig R.X N (Def46r.FtOTrig B R N Z j) t x =
      Layer.realTrig R.X N (Def46r.FtO_quad B R N Z j) t x +
        Layer.realTrig R.X N (Def46r.FtO_stretchQuad B R N Z j) t x +
      Layer.realTrig R.X N (Def46r.FtO_Hline B R N Z j) t x +
        Layer.realTrig R.X N (Def46r.FtO_advTaylor B R N Z j) t x +
      Layer.realTrig R.X N (Def46r.FtO_transport B R N Z j) t x +
        Layer.realTrig R.X N (Def46r.FtO_stretchV B R N Z j) t x +
      Layer.realTrig R.X N (Def46r.FtO_torqueJet B R N Z j) t x +
        Layer.realTrig R.X N (Def46r.FtO_torqueCurv B R N Z j) t x +
      Layer.realTrig R.X N (Def46r.FtO_torqueEnv B R N Z j) t x +
        Layer.realTrig R.X N (Def46r.FtO_gzNodal B R N Z j) t x +
      Layer.realTrig R.X N (Def46r.FtO_gzTaylor B R N Z j) t x +
        Layer.realTrig R.X N (Def46r.FtO_bilinear B R N Z j) t x := by
    unfold Def46r.FtOTrig
    rw [Ladd, Ladd, Ladd, Ladd, Ladd, Ladd, Ladd, Ladd, Ladd, Ladd, Ladd]
  have hΔS : stretchFrame g B (fun y ↦ B.U t y + Def46r.vEx B Kop R N (sumTo Z (j - 1)) t y
        + Def46r.vEx B Kop R N P t y) t x * (B.Om t x + Soj x)
      - stretchFrame g B (fun y ↦ B.U t y + Def46r.vEx B Kop R N (sumTo Z (j - 1)) t y) t x *
        (B.Om t x + So' x)
      = ((Def46r.vEx B Kop R N P t x) 1 / B.rad t x) * (B.Om t x + Soj x)
        + ((B.U t x) 1 + (Def46r.vEx B Kop R N (sumTo Z (j - 1)) t x) 1 + B.mu t * B.rc t) /
          B.rad t x * wom x := by
    simp only [stretchFrame, PiLp.add_apply, hxdot, NodeBackground.rad]
    rw [hSoj_eq x]
    ring
  have hadv : ∀ f : R2 → ℝ, advect (fun _ ↦ e 0) f x = pd 0 f x := fun f ↦ by simp [advect, e]
  have hsq : ∀ (F : R2 → ℝ), DifferentiableAt ℝ F x → pd 0 (fun y ↦ F y ^ 2) x =
      2 * F x * pd 0 F x := by
    intro F hF
    have h := (Layer.advect_add_sub_mul (fun _ ↦ e 0) hF hF).2.2
    simp only [hadv] at h
    rw [show (fun y ↦ F y ^ 2) = fun y ↦ F y * F y from funext fun y ↦ sq (F y), h]
    ring
  have hD1 : DifferentiableAt ℝ (fun y ↦ B.Th t y + Sθ' y) x := hTh.add (hSθ'D x)
  have hD2 : DifferentiableAt ℝ (fun y ↦ Sθ' y + θ y) x := (hSθ'D.add hθD) x
  have hD3 : DifferentiableAt ℝ (fun y ↦ Sθ' y + Sθj y) x := (hSθ'D.add hSθjD) x
  have hD4 : DifferentiableAt ℝ (fun y ↦ B.Th t y + (Sθ' y + θ y)) x := hTh.add ((hSθ'D.add hθD) x)
  have hpd1 : pd 0 (fun y ↦ B.Th t y + Sθ' y) x = pd 0 (B.Th t) x + pd 0 Sθ' x := by
    rw [← hadv, ← hadv, ← hadv]; exact (Layer.advect_add_sub_mul _ hTh (hSθ'D x)).1
  have hpd2 : pd 0 (fun y ↦ Sθ' y + θ y) x = pd 0 Sθ' x + pd 0 θ x := by
    rw [← hadv, ← hadv, ← hadv]; exact (Layer.advect_add_sub_mul _ (hSθ'D x) (hθD x)).1
  have hpd4 : pd 0 (fun y ↦ B.Th t y + (Sθ' y + θ y)) x =
      pd 0 (B.Th t) x + (pd 0 Sθ' x + pd 0 θ x) := by
    rw [← hpd2, ← hadv, ← hadv, ← hadv]; exact (Layer.advect_add_sub_mul _ hTh hD2).1
  have hpdSj : pd 0 Sθj x = pd 0 Sθ' x + pd 0 θ x := by
    have e3 : Sθj = fun y ↦ Sθ' y + θ y := funext hSθj_eq
    rw [e3]; exact hpd2
  have hpd3 : pd 0 (fun y ↦ Sθ' y + Sθj y) x = pd 0 Sθ' x + pd 0 Sθj x := by
    rw [← hadv, ← hadv, ← hadv]; exact (Layer.advect_add_sub_mul _ (hSθ'D x) (hSθjD x)).1
  have hpdB : pd 0 (fun y ↦ θ y * (Sθ' y + Sθj y)) x =
      pd 0 θ x * (Sθ' x + Sθj x) + θ x * (pd 0 Sθ' x + pd 0 Sθj x) := by
    rw [← hpd3, ← hadv, ← hadv, ← hadv]; exact (Layer.advect_add_sub_mul _ (hθD x) hD3).2.2
  have hΔT : torqueFrame g (B.xc t) (fun y ↦ B.Th t y + Sθj y) x -
      torqueFrame g (B.xc t) (fun y ↦ B.Th t y + Sθ' y) x
      = (B.rad t x)⁻¹ ^ 3 * (2 * (B.Th t x + (Sθ' x + θ x)) *
        (pd 0 (B.Th t) x + (pd 0 Sθ' x + pd 0 θ x))
          - 2 * (B.Th t x + Sθ' x) * (pd 0 (B.Th t) x + pd 0 Sθ' x)) := by
    simp only [torqueFrame, NodeBackground.rad, hSθj_eq]
    rw [hsq _ hD4, hsq _ hD1, hpd1, hpd4]
    ring
  have hV : advect (fun y ↦ B.U t y + Def46r.vEx B Kop R N (sumTo Z (j - 1)) t y) wom x
      = advect (B.U t) wom x + advect (Def46r.vEx B Kop R N (sumTo Z (j - 1)) t) wom x :=
    (Layer.advect_add_sub_vel _ _ _ _).1
  have hSc : advect (Def46r.vEx B Kop R N P t) (fun y ↦ B.Om t y + Soj y) x
      = advect (Def46r.vEx B Kop R N P t) (B.Om t) x + advect (Def46r.vEx B Kop R N P t) Soj x :=
    (Layer.advect_add_sub_mul _ hOm (hSojD x)).1
  rw [hLHS, hFg, hFt, hΔS, hΔT, hV, hSc, hFtQuad, hFtSQ, hFgQuad, hFtTr, hStV, hJet,
      hCurv, hEnv, hFtBil,
    hFgBil, hLeakS, hLeakO, hBrace, hgoodTr, hTqRem, hStRem, hRX, hPMU, hpdB, hpdSj, hdθ,
      hSθj_eq x, hSoj_eq x]
  simp only [NodeBackground.kappaEffN, NodeBackground.gzField, NodeBackground.rad, PiLp.sub_apply]
  linear_combination -hAdv - hGz

/-- The zero function is an admissible source. -/
theorem admSrc_const_zero (r₀ : ℝ) : Ring3D.AdmSrc r₀ (fun _ : R2 ↦ (0 : ℝ)) := by
  refine ⟨contDiff_const, ?_, ?_⟩
  · exact HasCompactSupport.of_support_subset_isCompact isCompact_empty (by simp)
  · intro y hy
    exact absurd hy (by simp)

/-- The velocity law sends the zero source to the zero velocity. -/
theorem velocity_law_zero {r₀ : ℝ} {K : (R2 → ℝ) → R2 → R2} (hK : Ring3D.KaxiFacts r₀ K) :
    K (fun _ : R2 ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  have h0 := hK.linear (fun _ ↦ 0) (fun _ ↦ 0) 0 0 (admSrc_const_zero r₀)
      (admSrc_const_zero r₀)
  simp only [zero_smul, add_zero] at h0
  exact h0

/-- The ring layer operators are linear in a common scalar factor of the two envelopes. -/
theorem lmode_const_mul_ring {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (N : ℝ) (l : ℕ) (q : Fin 2) (hθ hω : R2 → ℝ) (w t : ℝ) (x : R2) :
    LmodeTh R N l q (fun y ↦ w * hθ y) (fun y ↦ w * hω y) t x = w * LmodeTh R N l q hθ hω t x ∧
    LmodeOm R N l q (fun y ↦ w * hθ y) (fun y ↦ w * hω y) t x = w * LmodeOm R N l q hθ hω t x := by
  simp only [LmodeTh, LmodeOm, BoussinesqBlowup.advect_const_mul]
  constructor <;> ring

/-- The recipe hypotheses give the hypotheses of the first-order equations `FirstOrderHypRing`. -/
theorem firstOrderHypRing_of_recipeHyp (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hH : RecipeHyp p R K Nprev Cg) :
    FirstOrderHypRing R p.N := by
  have hNpos : 0 < p.N := p.N_pos
  have hM1 : 1 ≤ p.M :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by have := p.β_pos; positivity)).ne'
  exact ⟨hH.wf, hH.gauge.kappa.1, lt_of_lt_of_le one_pos hH.gauge.Aflat.1, hNpos, hM1,
    hH.coefSmooth.1.continuousOn, hH.coefSmooth.2.1.continuousOn, hH.coefSmooth.2.2.continuousOn⟩

/-- Lemma 4.7 (i) on the ring at the first level: background plus the first piece solves the swirl
and vorticity equations at the node up to the forces `forceGamThrough` and `forceOmThrough` at level
1, with the ring stretching and torque terms. -/
theorem lemma47i_ring_base (Pr : Layer.Profiles) (Cg : ℝ) :
    ∀ (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ) (Kop : (R2 → ℝ) → R2 → R2), Ring3D.KaxiFacts g.r₀ Kop →
      RecipeHyp p R K Nprev Cg →
      ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ halfPlaneN g (B.xc t),
        HasDerivWithinAt (fun s ↦ gamUpTo Pr p R Nprev 1 s x)
          (forceGamThrough Kop Pr p R Nprev 1 t x
            - advect (fun y ↦ B.U t y + velUpTo Kop Pr p R Nprev 1 t y) (gamUpTo Pr p R Nprev 1 t) x
            - advect (velUpTo Kop Pr p R Nprev 1 t) (B.Th t) x) (Icc B.tIn B.τ) t ∧
        HasDerivWithinAt (fun s ↦ omUpTo Pr p R Nprev 1 s x)
          (forceOmThrough Kop Pr p R Nprev 1 t x
            + (stretchFrame g B (fun y ↦ B.U t y + velUpTo Kop Pr p R Nprev 1 t y) t x *
                  (B.Om t x + omUpTo Pr p R Nprev 1 t x)
                - stretchFrame g B (B.U t) t x * B.Om t x)
            + (torqueFrame g (B.xc t) (fun y ↦ B.Th t y + gamUpTo Pr p R Nprev 1 t y) x
                - torqueFrame g (B.xc t) (B.Th t) x)
            - advect (fun y ↦ B.U t y + velUpTo Kop Pr p R Nprev 1 t y) (omUpTo Pr p R Nprev 1 t) x
            - advect (velUpTo Kop Pr p R Nprev 1 t) (B.Om t) x) (Icc B.tIn B.τ) t := by
  intro p κ g B R K Nprev Kop hK hH t ht x hx
  have hwf := hH.wf
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  have hL43 := firstOrderHypRing_of_recipeHyp p R K Nprev Cg hH
  set Q₀ : Layer.Pres2 := Layer.solOp R p.N B.tIn (seedMode Pr p)
  set w : ℝ → ℝ := ramp Pr B Nprev
  set Z : ℕ → Layer.Pres2 := pieceFam Pr p R Nprev 1
  have hpiece1 : piece Pr p R Nprev 1 = Layer.Pres2.smulTime w Q₀ := by rfl
  have hZ1 : Z 1 = piece Pr p R Nprev 1 := rfl
  have hsum0 : sumTo Z 0 = Layer.Pres2.zero := rfl
  have hsm : ∀ l q, ContDiff ℝ ∞ ((seedMode Pr p).th.coef l q B.tIn) ∧
      ContDiff ℝ ∞ ((seedMode Pr p).om.coef l q B.tIn) := by
    intro l q
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ -(p.thetaSeed * Pr.f (p.ell⁻¹ • x))) :=
      (contDiff_const.mul (Pr.hf.smooth.smooth.comp (contDiff_const_smul _))).neg
    constructor
    · rcases Analysis.coef_eq_g_or_eq_zero (seedMode Pr p).th l q
          B.tIn with hc | hc <;> rw [hc]
      · by_cases h : l = 1 ∧ q = 0
        · have : (seedMode Pr p).th.g l q B.tIn = fun x ↦ -(p.thetaSeed * Pr.f (p.ell⁻¹ • x)) := by
            funext y; simp [BoussinesqBlowup.Layer.seedMode, h]
          rw [this]; exact hf
        · have : (seedMode Pr p).th.g l q B.tIn = fun _ ↦
              0 := by funext y; simp [BoussinesqBlowup.Layer.seedMode, h]
          rw [this]; exact contDiff_const
      · exact contDiff_const
    · rcases Analysis.coef_eq_g_or_eq_zero (seedMode Pr p).om l q
          B.tIn with hc | hc <;> rw [hc]
      · exact contDiff_const
      · exact contDiff_const
  have h0 : ∀ q, (seedMode Pr p).th.coef 0 q B.tIn = 0 ∧ (seedMode Pr p).om.coef 0 q B.tIn = 0 := by
    intro q
    constructor
    · funext y; simp [Analysis.Pres.coef, BoussinesqBlowup.Layer.seedMode]
    · funext y; simp [Analysis.Pres.coef, BoussinesqBlowup.Layer.seedMode, Analysis.Pres.zero]
  obtain ⟨hDθ, hDω⟩ := solOp_hasDerivWithinAt R p.N hL43 (seedMode Pr p) B.tIn htIn hsm h0 t ht x
  have hLseed : max (seedMode Pr p).th.L (seedMode Pr p).om.L + 1 = (Z 1).th.L + 1 := by rfl
  rw [hLseed] at hDθ hDω
  have hramp : HasDerivWithinAt w (rampDeriv Pr B Nprev t) (Icc B.tIn B.τ) t :=
    (Layer.ramp_hasDerivAt Pr B.toBackground Nprev t).2.hasDerivWithinAt
  have hgθ : ∀ l q, (Z 1).th.g l q t = fun y ↦ w t * (Q₀).th.g l q t y := by
    intro l q; rw [hZ1, hpiece1]; rfl
  have hgω : ∀ l q, (Z 1).om.g l q t = fun y ↦ w t * (Q₀).om.g l q t y := by
    intro l q; rw [hZ1, hpiece1]; rfl
  have hscaleTh : ∑ l ∈ Finset.range ((Z 1).th.L + 1), ∑ q : Fin 2,
      LmodeTh R p.N l q ((Z 1).th.g l q t) ((Z 1).om.g l q t) t x =
      w t * ∑ l ∈ Finset.range ((Z 1).th.L + 1), ∑ q : Fin 2,
        LmodeTh R p.N l q (Q₀.th.g l q t) (Q₀.om.g l q t) t x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hgθ, hgω, (lmode_const_mul_ring R p.N l q _ _ (w t) t x).1]
  have hscaleOm : ∑ l ∈ Finset.range ((Z 1).th.L + 1), ∑ q : Fin 2,
      LmodeOm R p.N l q ((Z 1).th.g l q t) ((Z 1).om.g l q t) t x =
      w t * ∑ l ∈ Finset.range ((Z 1).th.L + 1), ∑ q : Fin 2,
        LmodeOm R p.N l q (Q₀.th.g l q t) (Q₀.om.g l q t) t x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hgθ, hgω, (lmode_const_mul_ring R p.N l q _ _ (w t) t x).2]
  have hZreg : ∀ i, 1 ≤ i → i ≤ 1 → ∀ s ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
      (ContDiff ℝ ∞ ((Z i).th.g l q s) ∧ tsupport ((Z i).th.g l q s) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell)) ∧
      (ContDiff ℝ ∞ ((Z i).om.g l q s) ∧ tsupport ((Z i).om.g l q s) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell)) := by
    intro i hi1 hi2 s hs l q
    obtain rfl : i = 1 := le_antisymm hi2 hi1
    have hsm1 := piece_smooth_ring Pr p.β Cg p rfl R K Nprev hH 1 le_rfl s hs l q
    obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH s hs
    obtain ⟨h1, h2, -, -⟩ := hsp 1 le_rfl l q
    rw [hZ1]
    exact ⟨⟨hsm1.1.1, h1.trans hball⟩, ⟨hsm1.2.1.1, h2.trans hball⟩⟩
  have hLeq : (Z 1).om.L = (Z 1).th.L := by rw [hZ1, hpiece1]; rfl
  have idG := lemma47i_ring_base_aux_idG Cg p R K Nprev Kop hH Z 1 le_rfl hLeq hZreg t ht x hx
  have idO := lemma47i_ring_base_aux_idO Cg p R K Nprev Kop hH Z 1 le_rfl hLeq hZreg t ht x hx
  have hzTh : Layer.Pres2.realTh R.X p.N Layer.Pres2.zero t = fun _ ↦ 0 := by
    funext y; simp [Layer.Pres2.realTh, Layer.Pres2.zero, Analysis.Pres.zero]
  have hzOm : Layer.Pres2.realOm R.X p.N Layer.Pres2.zero t = fun _ ↦ 0 := by
    funext y; simp [Layer.Pres2.realOm, Layer.Pres2.zero, Analysis.Pres.zero]
  have hv0 : Def46r.vEx B Kop R p.N Layer.Pres2.zero t = fun _ ↦ 0 := by
    funext y
    simp only [Def46r.vEx, KN, hzOm]
    rw [velocity_law_zero hK]
  have hsum1th : Layer.Pres2.realTh R.X p.N (sumTo Z 1) t =
      Layer.Pres2.realTh R.X p.N (Z 1) t := by
    funext y
    have :=
      (Layer.realPres2_linear R.X p.N Layer.Pres2.zero Layer.Pres2.zero
          (fun i ↦ Z (i + 1)) 1 w t y).2.2.2.2.1
    simpa [sumTo] using this
  have hsum1om : Layer.Pres2.realOm R.X p.N (sumTo Z 1) t =
      Layer.Pres2.realOm R.X p.N (Z 1) t := by
    funext y
    have :=
      (Layer.realPres2_linear R.X p.N Layer.Pres2.zero Layer.Pres2.zero
          (fun i ↦ Z (i + 1)) 1 w t y).2.2.2.2.2.1
    simpa [sumTo] using this
  have hθ1 : gamUpTo Pr p R Nprev 1 t = Layer.Pres2.realTh R.X p.N (Z 1) t := by
    funext y; simp [gamUpTo, hZ1]
  have hω1 : omUpTo Pr p R Nprev 1 t = Layer.Pres2.realOm R.X p.N (Z 1) t := by
    funext y; simp [omUpTo, hZ1]
  have hu1 : velUpTo Kop Pr p R Nprev 1 t = Def46r.vEx B Kop R p.N (Z 1) t := by
    funext y; simp [velUpTo, Def46r.vEx, hZ1]
  have hU0 : (fun y ↦ B.U t y + Def46r.vEx B Kop R p.N (sumTo Z (1 - 1)) t y) = B.U t := by
    funext y; rw [show (1 - 1 : ℕ) = 0 from rfl, hsum0, hv0]; simp
  have hXd : Differentiable ℝ (R.X t) := Analysis.R10_propagator_aux1 (R.Xt t)
  have hThd : DifferentiableAt ℝ (B.Th t) x := (differentiableAt_Th_Om hwf t ht x hx).1
  have hΓ1d : Differentiable ℝ (Layer.Pres2.realTh R.X p.N (Z 1) t) :=
    Layer.differentiable_realTh R.X p.N (Z 1) t hXd
      (fun l q ↦ (hZreg 1 le_rfl le_rfl t ht l q).1.1.differentiable (by simp))
  have hω1d : Differentiable ℝ (Layer.Pres2.realOm R.X p.N (Z 1) t) :=
    Layer.differentiable_realOm R.X p.N (Z 1) t hXd
      (fun l q ↦ (hZreg 1 le_rfl le_rfl t ht l q).2.1.differentiable (by simp))
  have hF0 : FgoodG Kop Pr p R Nprev 0 t x =
      rampDeriv Pr B Nprev t * Layer.Pres2.realTh R.X p.N Q₀ t x := by
    simp only [FgoodG, ite_true, insertionForce]
    exact (Layer.realPres2_linear R.X p.N Q₀ Q₀ (fun i ↦ Z (i + 1)) 1
        (rampDeriv Pr B Nprev) t x).2.2.2.2.2.2.1
  have hF1 : FgoodG Kop Pr p R Nprev 1 t x = Def46r.FgG B Kop R p.N Z 1 t x := by rfl
  have hFt : Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev 1) t x =
      Layer.realTrig R.X p.N (Def46r.FtG B R p.N Z 1) t x := rfl
  have hforce : forceGamThrough Kop Pr p R Nprev 1 t x =
      rampDeriv Pr B Nprev t * Layer.Pres2.realTh R.X p.N Q₀ t x
      + Def46r.FgG B Kop R p.N Z 1 t x + Layer.realTrig R.X p.N (Def46r.FtG B R p.N Z 1) t x := by
    simp [forceGamThrough, Finset.sum_range_succ, hF0, hF1, hFt]
  have hθfun : (fun s ↦ gamUpTo Pr p R Nprev 1 s x) = fun s ↦
      w s * Layer.Pres2.realTh R.X p.N Q₀ s x := by
    funext s
    simp only [gamUpTo, Finset.sum_range_one, zero_add, hpiece1]
    exact (Layer.realPres2_linear R.X p.N Q₀ Q₀ (fun i ↦ Z (i + 1)) 1 w s x).2.2.2.2.2.2.1
  have hOmd : DifferentiableAt ℝ (B.Om t) x := (differentiableAt_Th_Om hwf t ht x hx).2
  have hF0o : FgoodO Kop Pr p R Nprev 0 t x =
      rampDeriv Pr B Nprev t * Layer.Pres2.realOm R.X p.N Q₀ t x := by
    simp only [FgoodO, ite_true, insertionForce]
    exact (Layer.realPres2_linear R.X p.N Q₀ Q₀ (fun i ↦ Z (i + 1)) 1
        (rampDeriv Pr B Nprev) t x).2.2.2.2.2.2.2
  have hF1o : FgoodO Kop Pr p R Nprev 1 t x = Def46r.FgO B Kop R p.N Z 1 t x := by rfl
  have hFto : Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev 1) t x =
      Layer.realTrig R.X p.N (Def46r.FtOTrig B R p.N Z 1) t x :=
    (Layer.realTrig_omToTrig R.X p.N (Ftilde Pr p R Nprev 1) (Def46r.FtOTrig B R p.N Z 1) t x).2
  have hforceO : forceOmThrough Kop Pr p R Nprev 1 t x =
      rampDeriv Pr B Nprev t * Layer.Pres2.realOm R.X p.N Q₀ t x
      + Def46r.FgO B Kop R p.N Z 1 t x +
        Layer.realTrig R.X p.N (Def46r.FtOTrig B R p.N Z 1) t x := by
    simp [forceOmThrough, Finset.sum_range_succ, hF0o, hF1o, hFto]
  have hωfun : (fun s ↦ omUpTo Pr p R Nprev 1 s x) = fun s ↦
      w s * Layer.Pres2.realOm R.X p.N Q₀ s x := by
    funext s
    simp only [omUpTo, Finset.sum_range_one, zero_add, hpiece1]
    exact (Layer.realPres2_linear R.X p.N Q₀ Q₀ (fun i ↦ Z (i + 1)) 1 w s x).2.2.2.2.2.2.2
  constructor
  · rw [hθfun]
    have hd := hramp.mul hDθ
    refine hd.congr_deriv ?_
    rw [hforce, hθ1, hu1, (Layer.advect_add_sub_vel _ _ _ x).1, ← hscaleTh, idG, hU0, hsum1th,
      (Layer.advect_add_sub_mul _ hThd hΓ1d.differentiableAt).1]
    ring
  · rw [hωfun]
    have hd := hramp.mul hDω
    refine hd.congr_deriv ?_
    have idO' := idO
    rw [show (1 - 1 : ℕ) = 0 from rfl, hsum0, hv0, hzOm, hzTh, hsum1om, hsum1th] at idO'
    simp only [add_zero] at idO'
    rw [hforceO, hω1, hθ1, hu1, ← hscaleOm, idO', (Layer.advect_add_sub_vel _ _ _ x).1,
      (Layer.advect_add_sub_mul _ hOmd hω1d.differentiableAt).1]
    ring

/-- Admissible sources are closed under addition. -/
theorem admSrc_add (r₀ : ℝ) (f g : R2 → ℝ) (hf : Ring3D.AdmSrc r₀ f)
    (hg : Ring3D.AdmSrc r₀ g) : Ring3D.AdmSrc r₀ (fun y ↦ f y + g y) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  exact (tsupport_add f g).trans (Set.union_subset hf.2.2 hg.2.2)

/-- A finite sum of admissible sources is admissible, and the recentred velocity law of the sum is
the sum of the velocities. -/
theorem KN_sum_range {r₀ : ℝ} (K : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts r₀ K)
    (xc : R2) (n : ℕ) (f : ℕ → R2 → ℝ) (hf : ∀ i < n, Ring3D.AdmSrc r₀ (fun y ↦ f i (y - xc))) :
    Ring3D.AdmSrc r₀ (fun y ↦ ∑ i ∈ Finset.range n, f i (y - xc)) ∧
    KN K xc (fun y ↦ ∑ i ∈ Finset.range n, f i y) = fun x ↦ ∑ i ∈ Finset.range n,
      KN K xc (f i) x := by
  induction n with
  | zero =>
    refine ⟨by simpa using admSrc_const_zero r₀, ?_⟩
    funext x
    have h0 := hK.linear (fun _ ↦ 0) (fun _ ↦ 0) 0 0
      (admSrc_const_zero r₀) (admSrc_const_zero r₀)
    simp only [zero_smul, add_zero] at h0
    have h0' : K (fun _ : R2 ↦ (0 : ℝ)) = 0 := h0
    simp only [KN, Finset.range_zero, Finset.sum_empty]
    rw [h0']
    rfl
  | succ n ih =>
    have hfn : Ring3D.AdmSrc r₀ (fun y ↦ f n (y - xc)) := hf n (Nat.lt_succ_self n)
    obtain ⟨hS, hK'⟩ := ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))
    refine ⟨?_, ?_⟩
    · have := admSrc_add r₀ _ _ hS hfn
      simpa [Finset.sum_range_succ] using this
    · funext x
      have hlin := hK.linear _ _ 1 1 hS hfn
      simp only [one_smul] at hlin
      simp only [Finset.sum_range_succ]
      rw [← congrFun hK' x]
      simp only [KN]
      have e : (fun y ↦ ∑ i ∈ Finset.range n, f i (y - xc) + f n (y - xc))
          = (fun y ↦ ∑ i ∈ Finset.range n, f i (y - xc)) + fun y ↦ f n (y - xc) := rfl
      rw [e, hlin]
      rfl

/-- The vorticity identity of the inductive step from level `J` to `J + 1`. -/
theorem lemma47i_ring_step_s_asm_2_aux_id (Cg : ℝ) (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hH : RecipeHyp p R K Nprev Cg)
    (Z : ℕ → Layer.Pres2) (j : ℕ) (hj : 1 ≤ j) (hL : (Z j).om.L = (Z j).th.L)
    (hZ : ∀ i, 1 ≤ i → i ≤ j → ∀ s ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
      (ContDiff ℝ ∞ ((Z i).th.g l q s) ∧ tsupport ((Z i).th.g l q s) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell)) ∧
      (ContDiff ℝ ∞ ((Z i).om.g l q s) ∧ tsupport ((Z i).om.g l q s) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell)))
    (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) (x : R2) (hx : x ∈ halfPlaneN g (B.xc t)) :
    (∑ l ∈ Finset.range ((Z j).th.L + 1), ∑ q : Fin 2,
        LmodeTh R p.N l q ((Z j).th.g l q t) ((Z j).om.g l q t) t x
      = Def46r.FgG B Kop R p.N Z j t x + Layer.realTrig R.X p.N (Def46r.FtG B R p.N Z j) t x
        - advect (fun y ↦ B.U t y + Def46r.vEx B Kop R p.N (sumTo Z (j - 1)) t y)
            (Layer.Pres2.realTh R.X p.N (Z j) t) x
        - advect (Def46r.vEx B Kop R p.N (Z j) t)
            (fun y ↦ B.Th t y + Layer.Pres2.realTh R.X p.N (sumTo Z j) t y) x) ∧
    (∑ l ∈ Finset.range ((Z j).th.L + 1), ∑ q : Fin 2,
        LmodeOm R p.N l q ((Z j).th.g l q t) ((Z j).om.g l q t) t x
      = Def46r.FgO B Kop R p.N Z j t x + Layer.realTrig R.X p.N (Def46r.FtOTrig B R p.N Z j) t x
        + (stretchFrame g B (fun y ↦ B.U t y + Def46r.vEx B Kop R p.N (sumTo Z (j - 1)) t y
              + Def46r.vEx B Kop R p.N (Z j) t y) t x
              * (B.Om t x + Layer.Pres2.realOm R.X p.N (sumTo Z j) t x)
            - stretchFrame g B (fun y ↦
              B.U t y + Def46r.vEx B Kop R p.N (sumTo Z (j - 1)) t y) t x
              * (B.Om t x + Layer.Pres2.realOm R.X p.N (sumTo Z (j - 1)) t x))
        + (torqueFrame g (B.xc t) (fun y ↦
          B.Th t y + Layer.Pres2.realTh R.X p.N (sumTo Z j) t y) x
            - torqueFrame g (B.xc t) (fun y ↦
              B.Th t y + Layer.Pres2.realTh R.X p.N (sumTo Z (j - 1)) t y) x)
        - advect (fun y ↦ B.U t y + Def46r.vEx B Kop R p.N (sumTo Z (j - 1)) t y)
            (Layer.Pres2.realOm R.X p.N (Z j) t) x
        - advect (Def46r.vEx B Kop R p.N (Z j) t)
            (fun y ↦ B.Om t y + Layer.Pres2.realOm R.X p.N (sumTo Z j) t y) x) := by
  exact ⟨lemma47i_ring_base_aux_idG Cg p R K Nprev Kop hH Z j hj hL hZ t ht x hx,
    lemma47i_ring_base_aux_idO Cg p R K Nprev Kop hH Z j hj hL hZ t ht x hx⟩

end Layer
end Ring
end EulerBlowup
