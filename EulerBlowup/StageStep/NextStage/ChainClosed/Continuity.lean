/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates
import EulerBlowup.StageStep.NextStage.CentreRows.GrowingNode
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.StageStep.NextStage.RecipeRow
import CAS.CEGA

/-!
# Continuity along a run and the closed half of the chain step

The node and jet quantities are continuous along a regular run (`Lnode_quantities_continuousOn`,
`Ljets_quantities_continuousOn`), and so are the wave vectors of the layers
(`chainR_closed_aux_xiN_cont`). So if the carried facts hold on `[t k, ts)`, the stage conditions,
the node and jet bounds of every layer and the H1 and H2 bounds of the child hold at `ts`
(`chainR_closed`). `row9_jets_at` gives row 9, the site jet bounds `SiteJetBoundsRing` of a layer
with errors `epsJRing Cε`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

/-- If `G` is `C^∞` in time and space on `I × Ω` with `Ω` open, so is each iterated space derivative
`D^j (G z.1) z.2`. -/
private theorem Lnode_quantities_continuousOn_s_cyl_7_aux_iter {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (I : Set ℝ) (Ω : Set R2) (hΩ : IsOpen Ω)
    (G : ℝ → R2 → X) (hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (I ×ˢ Ω)) :
    ∀ j : ℕ, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ iteratedFDeriv ℝ j (G z.1) z.2) (I ×ˢ Ω) := by
  intro j
  induction j with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ R2 X).symm.contDiff.comp_contDiffOn hG
  | succ j ih =>
    have h1 := nbg_regular_along_run_s_cyl_7_aux_fderiv I Ω hΩ (fun u ↦ iteratedFDeriv ℝ j (G u)) ih
    have h2 :=
      (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (j + 1) ↦ R2) X).symm.contDiff.comp_contDiffOn h1
    exact h2.congr (fun z _ ↦ rfl)

/-- Evaluating the iterated space derivatives of such a `G` along a continuous path in `Ω` gives a
continuous function of time. -/
private theorem Lnode_quantities_continuousOn_s_cyl_7_aux_path {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (I : Set ℝ) (Ω : Set R2) (hΩ : IsOpen Ω)
    (G : ℝ → R2 → X) (hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (I ×ˢ Ω)) (γ : ℝ → R2)
    (hγ : ContinuousOn γ I)
    (hγΩ : ∀ u ∈ I, γ u ∈ Ω) (j : ℕ) : ContinuousOn (fun u ↦ iteratedFDeriv ℝ j (G u) (γ u)) I := by
  have h := (Lnode_quantities_continuousOn_s_cyl_7_aux_iter I Ω hΩ G hG j).continuousOn
  have hmap : MapsTo (fun u ↦ ((u, γ u) : ℝ × R2)) I (I ×ˢ Ω) := fun u hu ↦ ⟨hu, hγΩ u hu⟩
  exact h.comp (continuousOn_id.prodMk hγ) hmap

/-- For `‖a‖ ≤ R₀ / 2` and `x 1 > -r₀ / 2`, the point `x` lies in the half-plane at `a` and `a + x`
in the half-plane at the origin. -/
theorem Lnode_quantities_continuousOn_s_cyl_7_aux_slab (g : RingGeom) (a x : R2)
    (ha : ‖a‖ ≤ g.R₀ / 2) (hx : -(g.r₀ / 2) < x 1) :
    x ∈ Layer.halfPlaneN g a ∧ a + x ∈ Layer.halfPlaneN g 0 := by
  have h1 : |a 1| ≤ ‖a‖ := by
    have h := PiLp.norm_apply_le a 1
    rwa [Real.norm_eq_abs] at h
  have hR := g.R₀_le
  have hr := g.r₀_pos
  have hlo := (abs_le.mp h1).1
  constructor
  · change 0 < g.r₀ + (a + x) 1
    rw [PiLp.add_apply]; linarith
  · change 0 < g.r₀ + ((0 : R2) + (a + x)) 1
    rw [zero_add, PiLp.add_apply]; linarith

/-- Continuity of the jet quantities along a regular run: for layer `m` the derivatives at the
centre of `Wlt m u`, `GamFlat m u` and the frame velocity `Vtil m u` are continuous in `u` on
`[tIn m, τ]`, and so is the second derivative of the phase `X m u` for `m ≥ 1`. -/
private theorem Ljets_quantities_continuousOn {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g)
    (T T' : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (βnext Λnext aPrevNext t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (m : ℕ) (hm : m ≤ k + 1) (τ : ℝ) (hτ : τ ∈ Icc (T'.pl.tIn m) t₁)
    (hord : ∀ i, i ≤ m + 1 → 0 ≤ T'.pl.tIn i ∧ (i ≤ m → T'.pl.tIn i ≤ T'.pl.tIn m) ∧
      T'.pl.tIn m ≤ T'.pl.tIn (m + 1)) :
    (∀ j : ℕ, ContinuousOn (fun u ↦ iteratedFDeriv ℝ j (T'.Wlt m u) 0) (Icc (T'.pl.tIn m) τ) ∧
        ContinuousOn (fun u ↦ iteratedFDeriv ℝ j (T'.GamFlat m u) 0) (Icc (T'.pl.tIn m) τ) ∧
        ∀ i : Fin 2, ContinuousOn (fun u ↦ iteratedFDeriv ℝ j (fun x ↦ T'.Vtil m u x i) 0)
          (Icc (T'.pl.tIn m) τ)) ∧
      (1 ≤ m → ContinuousOn (fun u ↦ iteratedFDeriv ℝ 2 (T'.pl.X m u) 0)
        (Icc (T'.pl.tIn m) τ)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, hkin, -⟩ := hrun
  have hsite : ∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ g.R₀ / 2 := hreg.siteOK
  have htIn0 : 0 ≤ T'.pl.tIn m := (hord m (Nat.le_succ m)).1
  have htInMono : ∀ i, i ≤ m → T'.pl.tIn i ≤ T'.pl.tIn m :=
    fun i hi ↦ ((hord i (hi.trans (Nat.le_succ m))).2.1 hi)
  set I := Icc (T'.pl.tIn m) τ
  have hI0 : I ⊆ Icc 0 t₁ := Icc_subset_Icc htIn0 hτ.2
  have hIt : I ⊆ Icc (T'.pl.tIn m) t₁ := Icc_subset_Icc le_rfl hτ.2
  have hIi : ∀ i, i ≤ m → I ⊆ Icc (T'.pl.tIn i) t₁ := fun i hi ↦ Icc_subset_Icc (htInMono i hi) hτ.2
  set Ω : Set R2 := {x | -(g.r₀ / 2) < x 1}
  have hΩ : IsOpen Ω :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have h0Ω : (0 : R2) ∈ Ω := by
    change -(g.r₀ / 2) < (0 : R2) 1
    simp only [Fin.isValue, PiLp.zero_apply, Left.neg_neg_iff, Nat.ofNat_pos,
        div_pos_iff_of_pos_right]; exact g.r₀_pos
  have hsite' : ∀ u ∈ I, ‖T'.xc u‖ ≤ g.R₀ / 2 := fun u hu ↦ hsite u (hI0 hu)
  have hshift : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ ((p.1, T'.xc p.1 + p.2) : ℝ × R2))
      (I ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T'.xc p.1) (I ×ˢ univ) :=
      (hreg.site.mono hI0).comp contDiffOn_fst (fun p hp ↦ hp.1)
    exact contDiffOn_fst.prodMk (h1.add contDiffOn_snd)
  have hshift_maps : MapsTo (fun p : ℝ × R2 ↦ ((p.1, T'.xc p.1 + p.2) : ℝ × R2)) (I ×ˢ univ)
      (Icc 0 t₁ ×ˢ univ) :=
    fun p hp ↦ ⟨hI0 hp.1, mem_univ _⟩
  have hshift_mapsΩ : MapsTo (fun p : ℝ × R2 ↦ ((p.1, T'.xc p.1 + p.2) : ℝ × R2)) (I ×ˢ Ω)
      {z : ℝ × R2 | z.1 ∈ Icc 0 t₁ ∧ z.2 ∈ Layer.halfPlaneN g 0} :=
    fun p hp ↦
      ⟨hI0 hp.1, (Lnode_quantities_continuousOn_s_cyl_7_aux_slab g _ _ (hsite' p.1 hp.1) hp.2).2⟩
  have hW : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T'.Wlt m p.1 p.2) (I ×ˢ Ω) := by
    have h0 : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T'.omStS p.1 p.2) (I ×ˢ univ) :=
      hreg.omSt.comp hshift hshift_maps
    have hs : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦
        ∑ i ∈ Finset.range m, T'.pl.omL i p.1 p.2) (I ×ˢ univ) :=
      ContDiffOn.sum fun i hi ↦ (hreg.omL i ((Finset.mem_range.mp hi).le.trans hm)).mono
        (prod_mono (hIi i (Finset.mem_range.mp hi).le) subset_rfl)
    exact (h0.add hs).mono (prod_mono subset_rfl (subset_univ _))
  have hG : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T'.GamFlat m p.1 p.2) (I ×ˢ Ω) := by
    have h0 : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T'.GamBarS p.1 p.2) (I ×ˢ univ) :=
      (hreg.gamBar.comp_contDiffOn (contDiffOn_snd.comp hshift hshift_maps))
    have hs : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦
        ∑ i ∈ Finset.range m, T'.pl.θL i p.1 p.2) (I ×ˢ univ) :=
      ContDiffOn.sum fun i hi ↦ (hreg.thL i ((Finset.mem_range.mp hi).le.trans hm)).mono
        (prod_mono (hIi i (Finset.mem_range.mp hi).le) subset_rfl)
    exact (h0.add hs).mono (prod_mono subset_rfl (subset_univ _))
  have hV : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T'.Vlt m p.1 p.2) (I ×ˢ Ω) := by
    have h0 : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T'.vStS p.1 p.2) (I ×ˢ Ω) :=
      hreg.vSt.comp (hshift.mono (prod_mono subset_rfl (subset_univ _))) hshift_mapsΩ
    have hs : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ ∑ i ∈ Finset.range m, T'.pl.uL i p.1 p.2) (I ×ˢ Ω) :=
      ContDiffOn.sum fun i hi ↦ (hreg.uL i ((Finset.mem_range.mp hi).le.trans hm)).mono (fun p hp ↦
        ⟨hIi i (Finset.mem_range.mp hi).le hp.1,
          (Lnode_quantities_continuousOn_s_cyl_7_aux_slab g _ _ (hsite' p.1 hp.1) hp.2).1⟩)
    exact h0.add hs
  refine ⟨fun j ↦ ?_, ?_⟩
  · refine ⟨Lnode_quantities_continuousOn_s_cyl_7_aux_path I Ω hΩ _ hW (fun _ ↦ 0)
        continuousOn_const (fun _ _ ↦ h0Ω) j,
      Lnode_quantities_continuousOn_s_cyl_7_aux_path I Ω hΩ _ hG (fun _ ↦ 0) continuousOn_const
        (fun _ _ ↦ h0Ω) j, ?_⟩
    intro i
    have hVi : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T'.Vlt m p.1 p.2 i) (I ×ˢ Ω) :=
      ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hV).congr (fun p _ ↦ rfl)
    have hVj := Lnode_quantities_continuousOn_s_cyl_7_aux_path I Ω hΩ (fun u x ↦ T'.Vlt m u x i) hVi
        (fun _ ↦ 0) continuousOn_const (fun _ _ ↦ h0Ω) j
    have hslice : ∀ u ∈ I, ContDiffAt ℝ ∞ (fun x ↦ T'.Vlt m u x i) 0 := by
      intro u hu
      have h : ContDiffOn ℝ ∞ (fun x ↦ T'.Vlt m u x i) Ω :=
        hVi.comp (contDiffOn_const.prodMk contDiffOn_id) (fun x hx ↦ ⟨hu, hx⟩)
      exact (h 0 h0Ω).contDiffAt (hΩ.mem_nhds h0Ω)
    have heq : ∀ u ∈ I, iteratedFDeriv ℝ j (fun x ↦ T'.Vtil m u x i) 0 =
        iteratedFDeriv ℝ j (fun x ↦ T'.Vlt m u x i) 0 -
          iteratedFDeriv ℝ j (fun _ : R2 ↦ T'.xcDot u i) 0 := by
      intro u hu
      have e : (fun x ↦ T'.Vtil m u x i) = (fun x ↦ T'.Vlt m u x i) -
          (fun _ : R2 ↦ T'.xcDot u i) := by
        rfl
      rw [e, iteratedFDeriv_sub_apply
          ((hslice u hu).of_le (by exact_mod_cast le_top)) contDiffAt_const]
    have hci : ContinuousOn (fun u ↦ T'.xcDot u i) I :=
      ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).continuous.comp_continuousOn
        (hkin.centre_cont.mono hI0))
    have hc : ContinuousOn (fun u ↦ iteratedFDeriv ℝ j (fun _ : R2 ↦ T'.xcDot u i) (0 : R2)) I := by
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        simp only [iteratedFDeriv_zero_eq_comp, Function.comp]
        exact (continuousMultilinearCurryFin0 ℝ R2 ℝ).symm.continuous.comp_continuousOn hci
      · have e : ∀ u, iteratedFDeriv ℝ j (fun _ : R2 ↦ T'.xcDot u i) (0 : R2) = 0 := fun u ↦ by
          rw [iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hj)]; rfl
        simp only [e]; exact continuousOn_const
    exact (hVj.sub hc).congr heq
  · intro hm1
    obtain ⟨R, hKin, -⟩ := hreal m hm1 hm
    have hXt : ContinuousOn R.Xt I :=
      fun t ht ↦ ((R.phase.solves t (hIt ht)).continuousWithinAt).mono hIt
    have hmon : ∀ ij : Analysis.Idx (T'.pl.P m).M,
        ContDiff ℝ ∞ (fun x : R2 ↦ Analysis.monom ij.val.1 ij.val.2 x) := fun ij ↦ by
      have h := Analysis.const_mul_monom_contDiff ij.val.1 ij.val.2 1
      simp only [one_mul] at h
      exact h
    have key : ∀ u ∈ I, iteratedFDeriv ℝ 2 (T'.pl.X m u) 0 =
        ∑ ij : Analysis.Idx (T'.pl.P m).M,
          (R.Xt u ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) •
          iteratedFDeriv ℝ 2 (fun x : R2 ↦ Analysis.monom ij.val.1 ij.val.2 x) 0 := by
      intro u hu
      have e : T'.pl.X m u = Analysis.Poly.eval (R.Xt u) := by
        funext x; exact (hKin.X_eq u (hIt hu) x).symm
      rw [e, Analysis.D3_2_equiv_aux1]
      rw [iteratedFDeriv_fun_sum_apply (fun ij _ ↦
          (contDiff_infty.mp (contDiff_const.mul (hmon ij)) 2).contDiffAt)]
      refine Finset.sum_congr rfl (fun ij _ ↦ ?_)
      have e2 :
          (fun x : R2 ↦ R.Xt u ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ)) *
            Analysis.monom ij.val.1 ij.val.2 x) =
          fun x ↦ (R.Xt u ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) •
            Analysis.monom ij.val.1 ij.val.2 x := by
        rfl
      rw [e2, iteratedFDeriv_const_smul_apply' ((contDiff_infty.mp (hmon ij) 2).contDiffAt)]
    have hc : ContinuousOn (fun u ↦ ∑ ij : Analysis.Idx (T'.pl.P m).M,
        (R.Xt u ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) •
          iteratedFDeriv ℝ 2 (fun x : R2 ↦ Analysis.monom ij.val.1 ij.val.2 x) 0) I :=
      continuousOn_finsetSum _ fun ij _ ↦
        (((continuous_apply ij).comp_continuousOn hXt).div_const _).smul continuousOn_const
    exact hc.congr key

/-- Continuity of the node quantities along a regular run: the jet quantities of
`Ljets_quantities_continuousOn`, the separations, `Nprime`, the node offsets and the total drift of
the centre are continuous on the life of each layer. -/
theorem Lnode_quantities_continuousOn {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g)
    (T T' : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (βnext Λnext aPrevNext t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (m : ℕ) (hm : m ≤ k + 1) (τ : ℝ) (hτ : τ ∈ Icc (T'.pl.tIn m) t₁)
    (hord : ∀ i, i ≤ m + 1 → 0 ≤ T'.pl.tIn i ∧ (i ≤ m → T'.pl.tIn i ≤ T'.pl.tIn m) ∧
      T'.pl.tIn m ≤ T'.pl.tIn (m + 1))
    (hxi : ContinuousOn (T'.pl.xi m) (Icc (T'.pl.tIn m) τ))
    (hxi0 : ∀ u ∈ Icc (T'.pl.tIn m) τ, T'.pl.xi m u ≠ 0) :
    ContinuousOn (fun u ↦ T'.vNode m u) (Icc (T'.pl.tIn m) τ) ∧
      (ContDiffOn ℝ 1 (T'.node (m + 1)) (Icc (T'.pl.tIn (m + 1)) τ) →
        ContinuousOn (fun u ↦ T'.sepVec m u) (Icc (T'.pl.tIn (m + 1)) τ) ∧
          ContinuousOn (fun u ↦ T'.sepPerp m u) (Icc (T'.pl.tIn (m + 1)) τ)) ∧
      ContinuousOn (fun u ↦ T'.Nprime m u) (Icc (T'.pl.tIn m) τ) ∧
      ContinuousOn (fun u ↦ T'.nodeRel m u) (Icc (T'.pl.tIn m) τ) ∧
      (∀ j : ℕ, ContinuousOn (fun u ↦ iteratedFDeriv ℝ j (T'.Wlt m u) 0) (Icc (T'.pl.tIn m) τ) ∧
        ContinuousOn (fun u ↦ iteratedFDeriv ℝ j (T'.GamFlat m u) 0) (Icc (T'.pl.tIn m) τ) ∧
        ∀ i : Fin 2, ContinuousOn (fun u ↦ iteratedFDeriv ℝ j (fun x ↦ T'.Vtil m u x i) 0)
          (Icc (T'.pl.tIn m) τ)) ∧
      (1 ≤ m → ContinuousOn (fun u ↦ iteratedFDeriv ℝ 2 (T'.pl.X m u) 0) (Icc (T'.pl.tIn m) τ)) ∧
      ContinuousOn (fun u ↦ T'.dTot 0 u) (Icc 0 τ) := by
  obtain ⟨hjets, hX⟩ :=
    Ljets_quantities_continuousOn K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun
      hreg m hm τ hτ hord
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hkin, -⟩ := hrun
  have hsite : ∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ g.R₀ / 2 := hreg.siteOK
  have htIn0 : 0 ≤ T'.pl.tIn m := (hord m (Nat.le_succ m)).1
  have htInSucc : T'.pl.tIn m ≤ T'.pl.tIn (m + 1) := (hord m (Nat.le_succ m)).2.2
  set I := Icc (T'.pl.tIn m) τ
  have hI0 : I ⊆ Icc 0 t₁ := Icc_subset_Icc htIn0 hτ.2
  have hIt : I ⊆ Icc (T'.pl.tIn m) t₁ := Icc_subset_Icc le_rfl hτ.2
  have hsite' : ∀ u ∈ I, ‖T'.xc u‖ ≤ g.R₀ / 2 := fun u hu ↦ hsite u (hI0 hu)
  have hxc : ContinuousOn T'.xc I := hreg.site.continuousOn.mono hI0
  have hnode : ContinuousOn (T'.node m) I := (hreg.nodes m hm).continuousOn.mono hIt
  have hrel : ContinuousOn (T'.nodeRel m) I := by
    have h := hnode.sub hxc
    exact h
  have hrelΩ : ∀ u ∈ I, T'.nodeRel m u ∈ {x : R2 | -(g.r₀ / 2) < x 1} := by
    intro u hu
    have h1 : |T'.node m u 1| ≤ ‖T'.node m u‖ := by
      have h := PiLp.norm_apply_le (T'.node m u) 1
      rwa [Real.norm_eq_abs] at h
    have h2 : |T'.xc u 1| ≤ ‖T'.xc u‖ := by
      have h := PiLp.norm_apply_le (T'.xc u) 1
      rwa [Real.norm_eq_abs] at h
    have h3 := hreg.nodesOK m hm u (hIt hu)
    have h4 := hsite' u hu
    have hR := g.R₀_le
    have hr := g.r₀_pos
    change -(g.r₀ / 2) < (T'.node m u - T'.xc u) 1
    rw [PiLp.sub_apply]
    have := (abs_le.mp h1).1; have := (abs_le.mp h2).2
    linarith
  refine ⟨?_, ?_, hxi.norm, hrel, hjets, hX, ?_⟩
  · exact (hreg.uL m hm).continuousOn.comp (continuousOn_id.prodMk hrel)
      (fun u hu ↦
        ⟨hIt hu,
          (Lnode_quantities_continuousOn_s_cyl_7_aux_slab g _ _ (hsite' u hu) (hrelΩ u hu)).1⟩)
  · intro hnext
    have hsub : Icc (T'.pl.tIn (m + 1)) τ ⊆ I := Icc_subset_Icc htInSucc le_rfl
    have hsep : ContinuousOn (fun u ↦ T'.sepVec m u) (Icc (T'.pl.tIn (m + 1)) τ) :=
      hnext.continuousOn.sub (hnode.mono hsub)
    refine ⟨hsep, ?_⟩
    have hN : ContinuousOn (fun u ↦ T'.Nprime m u) I := hxi.norm
    have hNinv : ContinuousOn (fun u ↦ (T'.Nprime m u)⁻¹) I :=
      hN.inv₀ (fun u hu ↦ (norm_ne_zero_iff.mpr (hxi0 u hu)))
    have hhat : ContinuousOn (fun u ↦ T'.xiHat m u) I := hNinv.smul hxi
    exact (hhat.mono hsub).inner hsep
  · rcases lt_or_ge τ 0 with ht | ht
    · rw [Icc_eq_empty (not_le.mpr ht)]; exact continuousOn_empty _
    have hint : IntervalIntegrable (fun v ↦ ‖T'.xcDot v‖) MeasureTheory.volume 0 τ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ht]; exact (hkin.centre_cont.mono (Icc_subset_Icc le_rfl hτ.2)).norm
    have h := intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
    rw [Set.uIcc_of_le ht] at h
    exact h.congr (fun u _ ↦ rfl)

/-- A continuous nonzero wave vector gives continuous `xiN`, `‖xi‖` and `zc`. -/
private theorem chainR_closed_aux_xi_cont {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Tr : TowerData g κc Pr)
    (m : ℕ) (hm : m ≠ 0)
    {I : Set ℝ} (hxi : ContinuousOn (fun u ↦ Tr.pl.xi m u) I) :
    ContinuousOn (Tr.pl.xiN m) I ∧ ContinuousOn (fun u ↦ ‖Tr.pl.xi m u‖) I ∧
    ContinuousOn (Tr.pl.zc m) I := by
  have hN : 0 < Tr.pl.N m := by unfold Tower.TowerData.N; rw [ite_eq_right hm]; exact Real.exp_pos _
  have hxiN : ContinuousOn (Tr.pl.xiN m) I := by
    have heq : Tr.pl.xiN m = fun u ↦ (Tr.pl.N m)⁻¹ • Tr.pl.xi m u := by
      funext u; unfold Tower.TowerData.xi; rw [smul_smul, inv_mul_cancel₀ hN.ne', one_smul]
    rw [heq]; exact hxi.const_smul ((Tr.pl.N m)⁻¹)
  refine ⟨hxiN, hxi.norm, ?_⟩
  have h0 : ContinuousOn (fun u ↦ Tr.pl.xiN m u 0) I :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous).comp_continuousOn hxiN
  have h1 : ContinuousOn (fun u ↦ Tr.pl.xiN m u 1) I :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous).comp_continuousOn hxiN
  have heq : Tr.pl.zc m = fun u ↦ ((Tr.pl.xiN m u 0 : ℝ) : ℂ) + ((Tr.pl.xiN m u 1 : ℝ) : ℂ) *
      Complex.I := by
    funext u; apply Complex.ext <;> simp [Tower.TowerData.zc]
  rw [heq]
  exact (Complex.continuous_ofReal.comp_continuousOn h0).add
    ((Complex.continuous_ofReal.comp_continuousOn h1).mul continuousOn_const)

/-- Along a regular run the wave vectors `xi j` and `xiN j` of the layers `1 ≤ j ≤ k + 1` are
continuous on their lives. -/
private theorem chainR_closed_aux_xiN_cont {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g)
    (T T' : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (βnext Λnext aPrevNext t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k + 1) (hlt : T'.pl.tIn j < t₁) :
    ContinuousOn (T'.pl.xiN j) (Icc (T'.pl.tIn j) t₁) ∧
    ContinuousOn (fun u ↦ T'.pl.xi j u) (Icc (T'.pl.tIn j) t₁) := by
  obtain ⟨hwf, -⟩ := nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁
      hrun hreg j hj1 hjk hlt
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, -, -⟩ := hrun
  obtain ⟨R, hKR, -⟩ := hreal j hj1 hjk
  have hM : 1 ≤ (T'.pl.P j).M := by
    unfold Layer.LayerParams.M
    exact Nat.one_le_ceil_iff.2 (by have := (T'.pl.P j).β_pos; positivity)
  have h := Layer.hasDerivWithinAt_xiN (T'.nbg j t₁) hwf _ hM R.Xt R.phase
  have heq : ∀ s ∈ Icc (T'.pl.tIn j) t₁, T'.pl.xiN j s = Layer.xiN R.Xt s :=
    fun s hs ↦ hKR.xiN_eq s hs
  have hc : ContinuousOn (T'.pl.xiN j) (Icc (T'.pl.tIn j) t₁) := by
    refine ContinuousOn.congr (f := Layer.xiN R.Xt) (fun u hu ↦ (h u hu).continuousWithinAt) heq
  refine ⟨hc, ?_⟩
  have : (fun u ↦ T'.pl.xi j u) = fun u ↦ T'.pl.N j • T'.pl.xiN j u := rfl
  rw [this]; exact hc.const_smul (T'.pl.N j)

/-- The H2 bounds pass to the right endpoint: `H2m m s` on `(lo, ts)` gives `H2m m ts`. -/
private theorem chainR_closed_aux_H2m {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr)
    (m : ℕ) {lo ts t₁ : ℝ}
    (htIn : T'.pl.tIn m = lo) (hlt : lo < ts) (hts : ts ≤ t₁)
    (hPhi : ContinuousOn (fun p : ℝ × ℝ ↦ T'.pl.Phi m p.1 p.2)
      (Icc (T'.pl.tIn m) t₁ ×ˢ Icc (T'.pl.tIn m) t₁))
    (hxi : ContinuousOn (fun u ↦ T'.pl.xi m u) (Icc (T'.pl.tIn m) t₁))
    (hH : ∀ s ∈ Ioo lo ts, T'.pl.H2m m s) : T'.pl.H2m m ts := by
  subst htIn
  set lo := T'.pl.tIn m
  have hcl1 : closure (Ioo lo ts) = Icc lo ts := closure_Ioo hlt.ne
  constructor
  · set A : Set (ℝ × ℝ) := (Icc lo t₁ ×ˢ Icc lo t₁) ∩ (fun p : ℝ × ℝ ↦ ‖T'.pl.Phi m p.1 p.2‖) ⁻¹'
        Iic (10 / T'.pl.psi0 m) with hA
    have hAc : IsClosed A := hPhi.norm.preimage_isClosed_of_isClosed
        (isClosed_Icc.prod isClosed_Icc) isClosed_Iic
    have hin : Ioo lo ts ×ˢ Ioo lo ts ⊆ A := by
      rintro ⟨u, s⟩ ⟨hu, hs⟩
      refine ⟨⟨⟨hu.1.le, hu.2.le.trans hts⟩, ⟨hs.1.le, hs.2.le.trans hts⟩⟩, ?_⟩
      have hs' : max u s ∈ Ioo lo ts := ⟨hu.1.trans_le (le_max_left _ _), max_lt hu.2 hs.2⟩
      exact (hH _ hs').1 s ⟨hs.1.le, le_max_right _ _⟩ u ⟨hu.1.le, le_max_left _ _⟩
    have hcl : Icc lo ts ×ˢ Icc lo ts ⊆ A := by
      have h := closure_minimal hin hAc
      rwa [closure_prod_eq, hcl1] at h
    intro s hs u hu
    have hp := hcl (Set.mk_mem_prod hu hs)
    simp only [hA, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic] at hp
    exact hp.2
  · set B : Set ℝ := Icc lo t₁ ∩
        ((fun u ↦ ‖T'.pl.xi m u‖) ⁻¹' Icc ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.pl.N m)
          (6.5 * T'.pl.N m / T'.pl.psi0 m)) with hB
    have hBc : IsClosed B := hxi.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc
    have hin : Ioo lo ts ⊆ B :=
      fun u hu ↦ ⟨⟨hu.1.le, hu.2.le.trans hts⟩, (hH u hu).2 u ⟨hu.1.le, le_rfl⟩⟩
    have hcl : Icc lo ts ⊆ B := by
      have h := closure_minimal hin hBc
      rwa [hcl1] at h
    intro u hu
    have hp := hcl hu
    simp only [hB, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc] at hp
    exact hp.2

/-- The H1 bounds pass to the right endpoint: `H1m m C s` on `(lo, ts)` gives `H1m m C ts`. -/
private theorem chainR_closed_aux_H1m {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr)
    (m : ℕ) {lo ts t₁ : ℝ} (C : ℝ)
    (htIn : T'.pl.tIn m = lo) (hlt : lo < ts) (hts : ts ≤ t₁)
    (hR : ContinuousOn (fun p : ℝ × ℝ ↦ T'.pl.Rhat m p.1 p.2)
      (Icc (T'.pl.tIn m) t₁ ×ˢ Icc (T'.pl.tIn m) t₁))
    (hH : ∀ s ∈ Ioo lo ts, T'.pl.H1m m C s) : T'.pl.H1m m C ts := by
  subst htIn
  set lo := T'.pl.tIn m
  have hev : Continuous fun L : R2 →L[ℝ] R2 ↦ (L (e 0)) 0 :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous.comp
      (ContinuousLinearMap.apply ℝ R2 (e 0)).continuous
  have hG : ContinuousOn (T'.pl.growth m) (Icc lo t₁) := by
    have h := hR.comp (continuousOn_id.prodMk continuousOn_const) (fun u (hu : u ∈ Icc lo t₁) ↦
        Set.mk_mem_prod hu ⟨le_rfl, hlt.le.trans hts⟩)
    exact (hev.comp_continuousOn h).congr (fun u _ ↦ rfl)
  have key : ∀ s u, lo ≤ s → s ≤ u → u < ts → ‖T'.pl.Rhat m u s‖ * T'.pl.growth m s ≤
      C * T'.pl.growth m u := by
    intro s u hs hsu hu
    have hs' : (u + ts) / 2 ∈ Ioo lo ts := ⟨by linarith, by linarith⟩
    exact (hH _ hs') s ⟨hs, by linarith⟩ u ⟨hsu, by linarith⟩
  intro s hs u hu
  rcases lt_or_eq_of_le hu.2 with hults | hueq
  · exact key s u hs.1 hu.1 hults
  subst hueq
  rcases lt_or_eq_of_le hs.2 with hslt | hseq
  · have hf : ContinuousWithinAt (fun u' ↦ ‖T'.pl.Rhat m u' s‖ * T'.pl.growth m s) (Icc s u) u := by
      have h1 : ContinuousOn (fun u' ↦ T'.pl.Rhat m u' s) (Icc s u) :=
        hR.comp (continuousOn_id.prodMk continuousOn_const)
          (fun u' (hu' : u' ∈ Icc s u) ↦
            Set.mk_mem_prod ⟨hs.1.trans hu'.1, hu'.2.trans hts⟩ ⟨hs.1, hs.2.trans hts⟩)
      exact ((h1.norm.mul continuousOn_const) u ⟨hslt.le, le_rfl⟩)
    have hg : ContinuousWithinAt (fun u' ↦ C * T'.pl.growth m u') (Icc s u) u :=
      ((continuousOn_const.mul (hG.mono (Icc_subset_Icc hs.1 hts))) u ⟨hslt.le, le_rfl⟩)
    exact Tower.chain_closed_aux_le_of_Ico₂ (f := fun u' ↦ ‖T'.pl.Rhat m u' s‖ * T'.pl.growth m s)
        (g := fun u' ↦ C * T'.pl.growth m u')
      hslt hf hg (fun u' hu' ↦ key s u' hs.1 hu'.1 hu'.2)
  · subst hseq
    have hdiag : ContinuousOn (fun u' ↦ T'.pl.Rhat m u' u') (Icc lo s) :=
      hR.comp (continuousOn_id.prodMk continuousOn_id) (fun u' (hu' : u' ∈ Icc lo s) ↦
        Set.mk_mem_prod ⟨hu'.1, hu'.2.trans hts⟩ ⟨hu'.1, hu'.2.trans hts⟩)
    have hGs := hG.mono (Icc_subset_Icc le_rfl hts)
    have hf : ContinuousWithinAt (fun u' ↦ ‖T'.pl.Rhat m u' u'‖ * T'.pl.growth m u') (Icc lo s) s :=
      (hdiag.norm.mul hGs) s ⟨hlt.le, le_rfl⟩
    have hg : ContinuousWithinAt (fun u' ↦ C * T'.pl.growth m u') (Icc lo s) s :=
      (continuousOn_const.mul hGs) s ⟨hlt.le, le_rfl⟩
    exact Tower.chain_closed_aux_le_of_Ico₂ (f := fun u' ↦ ‖T'.pl.Rhat m u' u'‖ * T'.pl.growth m u')
        (g := fun u' ↦ C * T'.pl.growth m u')
      hlt hf hg (fun u' hu' ↦ key u' u' hu'.1 le_rfl hu'.2)

/-- A row bound `|⟨w s, F s v⟩| ≤ C ‖v‖` on `(lo, ts)` passes to `ts`. -/
private theorem chainR_closed_aux_row {lo ts : ℝ} (hlt : lo < ts) (F : ℝ → (R2 →L[ℝ] R2))
    (w : ℝ → R2) (C : ℝ)
    (hF : ContinuousWithinAt F (Icc lo ts) ts) (hw : ContinuousWithinAt w (Icc lo ts) ts)
    (h : ∀ s ∈ Ioo lo ts, ∀ v : R2, |inner ℝ (w s) (F s v)| ≤ C * ‖v‖) :
      ∀ v : R2, |inner ℝ (w ts) (F ts v)| ≤ C * ‖v‖ := by
  intro v
  have hFv : ContinuousWithinAt (fun s ↦ F s v) (Icc lo ts) ts :=
    ((ContinuousLinearMap.apply ℝ R2 v).continuous.continuousAt).comp_continuousWithinAt hF
  have hf : ContinuousWithinAt (fun s ↦ |inner ℝ (w s) (F s v)|) (Icc lo ts) ts :=
    (hw.inner hFv).abs
  have hmid : ∀ s ∈ Ico ((lo + ts) / 2) ts, |inner ℝ (w s) (F s v)| ≤ C * ‖v‖ :=
    fun s hs ↦ h s ⟨by linarith [hs.1], hs.2⟩ v
  exact Tower.chain_closed_aux_le_of_Ico (f := fun s ↦ |inner ℝ (w s) (F s v)|) (by linarith)
    (hf.mono (Icc_subset_Icc (by linarith) le_rfl)) hmid

/-- The closed half of the ring chain step. If the carried facts hold at `t k` and on `[t k, ts)`,
then at `ts` the stage conditions hold, every layer satisfies its node and jet bounds with the
letter `Cn`, the base node and jets and the total drift are bounded, and for `ts > t k` the child
has its H1 and H2 bounds and the lever normal row of the parent holds with constant
`2 N k ^ (-(1 - 6β) - 5β/4) sigmaFlat k`. -/
theorem chainR_closed {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts)
    (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
    (t₁ : ℝ) (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hreg : T'.RunRegular k t₁)
    (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hpark : StageCarried Cn T T' k (T.pl.t k))
    (hweak : ∀ s ∈ Ico (T.pl.t k) ts, StageCarried Cn T T' k s) :
    Tower.StageCond T.pl T'.pl k ts ∧
      (∀ m, 1 ≤ m → m ≤ k → T'.Lnode Cn m (T'.pl.tIn m) ts) ∧
      (∀ u ∈ Icc (T'.pl.tIn (k + 1)) ts, ‖T'.nodeRel (k + 1) u‖ ≤
        T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) ∧
      (∀ m, 1 ≤ m → m ≤ k + 1 → (m ≤ k ∨ T'.pl.tIn m < ts) → T'.Ljets Cn m (T'.pl.tIn m) ts) ∧
      T'.Lnode0 Cn 0 ts ∧ T'.LjetsBase Cn 0 ts ∧
      T'.dTot 0 ts ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ∧
      (T.pl.t k < ts → T'.pl.H2m (k + 1) ts) ∧
      (T.pl.t k < ts → T'.pl.H1m (k + 1) (1000 / T'.pl.psi0 (k + 1) ^ 2) ts) ∧
      (T.pl.t k < ts → ∀ v : R2,
        |inner ℝ (Tower.unitVec (T'.pl.xi k ts))
          ((fderiv ℝ (T'.pl.uL k ts) 0 -
            (T'.conjFactor k ts * T'.pl.Omega k ts) •
              ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi k ts)))
                (perp (Tower.unitVec (T'.pl.xi k ts)))) v)| ≤
        2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) *
            T'.pl.sigmaFlat k * ‖v‖) := by
  rcases eq_or_lt_of_le hts.1 with heq | hlt
  · rw [← heq]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hpark
    exact ⟨h1.1, h2, h3, fun m hm hmk hor ↦ h4 m hm hmk hor, h5, h6, h7, fun h ↦
        absurd h (lt_irrefl _),
      fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  have hrun' := hrun
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, -, hdiff, -, hkc, -, -, -, -, -⟩ := hrun'
  have hk1 : 1 ≤ k := hD.hk
  have hSR := hD.state.1
  have ht' : ∀ m, m ≤ k → T'.pl.t m = T.pl.t m := fun m hm ↦ (hA.pl.times m hm).1
  have hmonoT : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    (hSR.t_mono.le_iff_le (by simpa using hij.trans hjk) (by simpa using hjk)).2 hij
  have hle_tk : ∀ m, m ≤ k → T'.pl.t m ≤ T.pl.t k := fun m hm ↦ by
    rw [ht' m hm]; exact hmonoT m k hm le_rfl
  have htIn_le : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ T.pl.t k := fun m hm ↦ hle_tk (m - 1) (by omega)
  have h0tk : 0 ≤ T.pl.t k := by rw [← hSR.t_zero]; exact hmonoT 0 k (Nat.zero_le _) le_rfl
  have hts1 : T.pl.t k ≤ t₁ := hts.1.trans hts.2
  have hS' : T'.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k :=
    stateR_transport _ (PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b) Cn T T' k hA hD.state
  obtain ⟨hψ0, hψS, hψr, -⟩ := schedule_sizes_ring _ T' Cn k hS'
  have hψpos : ∀ m, 1 ≤ m → m ≤ k → 0 < T'.pl.psi0 m ∧ T'.pl.psi0 m ≤ 0.0069 := fun m hm hmk ↦
    ⟨(hψ0 m hm hmk).1, (hψ0 m hm hmk).2.1⟩
  have hconts : ∀ m, 1 ≤ m → m ≤ k →
      ContinuousWithinAt (T'.pl.Agrad m) (Icc (T.pl.t k) ts) ts ∧
      ContinuousWithinAt (T'.pl.Omega m) (Icc (T.pl.t k) ts) ts ∧
      ContinuousWithinAt (T'.pl.clock m) (Icc (T.pl.t k) ts) ts ∧
      ContinuousWithinAt (fun u ↦ ‖T'.pl.xi m u‖) (Icc (T.pl.t k) ts) ts ∧
      ContinuousWithinAt (T'.pl.zc m) (Icc (T.pl.t k) ts) ts ∧
      ContinuousWithinAt (T'.pl.Theta m) (Icc (T.pl.t k) ts) ts ∧
      (∀ v ∈ Icc (T'.pl.tIn m) ts,
        ContinuousWithinAt (fun u ↦ ‖T'.pl.Phi m u v‖) (Icc (T.pl.t k) ts) ts ∧
        ContinuousWithinAt (fun u ↦ ‖T'.pl.Phi m v u‖) (Icc (T.pl.t k) ts) ts) := by
    intro m hm hmk
    have hI : T'.pl.tIn m ≤ T.pl.t k := htIn_le m (by omega)
    have hsub : Icc (T.pl.t k) ts ⊆ Icc (T'.pl.tIn m) t₁ := Icc_subset_Icc hI hts.2
    have hmem : ts ∈ Icc (T'.pl.tIn m) t₁ := ⟨hI.trans hts.1, hts.2⟩
    have cw : ∀ {β : Type} [TopologicalSpace β] {f : ℝ → β}, ContinuousOn f (Icc (T'.pl.tIn m) t₁) →
        ContinuousWithinAt f (Icc (T.pl.t k) ts) ts := fun hf ↦ (hf ts hmem).mono hsub
    obtain ⟨hΦj, hRj, -⟩ := hkc m hm (by omega)
    obtain ⟨-, -, hΘ, hΩ, hcl⟩ :=
      Tower.chain_closed_aux_red_cont T'.pl m (by omega) (hI.trans hts1) hRj
    have htInlt : T'.pl.tIn m < t₁ := lt_of_le_of_lt hI (hlt.trans_le hts.2)
    have hxi :=
      (chainR_closed_aux_xiN_cont K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg m
          hm (by omega) htInlt).2
    obtain ⟨_, hnorm, hzc⟩ := chainR_closed_aux_xi_cont T' m (by omega) hxi
    have hAg : ContinuousOn (T'.pl.Agrad m) (Icc (T'.pl.tIn m) t₁) := by
      have hfun : T'.pl.Agrad m = fun u ↦ |T'.pl.Theta m u| * ‖T'.pl.xi m u‖ := rfl
      rw [hfun]; exact (continuous_abs.comp_continuousOn hΘ).mul hnorm
    refine ⟨cw hAg, cw hΩ, cw hcl, cw hnorm, cw hzc, cw hΘ, fun v hv ↦ ?_⟩
    obtain ⟨h1, h2⟩ := Tower.chain_closed_aux_slices hΦj (v := v) ⟨hv.1, hv.2.trans hts.2⟩
    exact ⟨cw h1, cw h2⟩
  have hψc : ContinuousOn T'.pl.ψ (Icc 0 ts) :=
    hdiff.continuousOn.mono (Icc_subset_Icc le_rfl hts.2)
  obtain ⟨hξ0, _, hA0, hΩ0, hc0, hzc0, hzc0ne⟩ :=
    Tower.chain_closed_aux_base_cont T'.pl (h0tk.trans hts.1) hψc
  have cw0 : ∀ {β : Type} [TopologicalSpace β] {f : ℝ → β}, ContinuousOn f (Icc 0 ts) →
      ContinuousWithinAt f (Icc (T.pl.t k) ts) ts :=
        fun hf ↦ (hf ts ⟨h0tk.trans hts.1, le_rfl⟩).mono (Icc_subset_Icc h0tk le_rfl)
  have hB1 : (1 : ℝ) / 4 + ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T'.pl.psi0Sched j < 1 := by
    have hsum : ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T'.pl.psi0Sched j ≤
        2 * (2 * T'.pl.psi0Sched 1) := by
      set a : ℕ → ℝ := fun j ↦ if 1 ≤ j ∧ j ≤ k + 1 then 2 * T'.pl.psi0Sched j else 0 with ha
      have ha0 : ∀ j, 1 ≤ j → 0 ≤ a j := fun j _ ↦ by
        by_cases hc : 1 ≤ j ∧ j ≤ k + 1
        · simp only [ha, hc, and_self, ite_true]; exact mul_nonneg (by norm_num)
              (hψS j hc.1 hc.2).1.le
        · simp only [ha, hc, ite_false]; exact le_rfl
      have har : ∀ j, 1 ≤ j → a (j + 1) ≤ (1 / 2) * a j := fun j hj ↦ by
        by_cases hc : j + 1 ≤ k + 1
        · have hc1 : (1 ≤ j + 1 ∧ j + 1 ≤ k + 1) := ⟨by omega, hc⟩
          have hc2 : (1 ≤ j ∧ j ≤ k + 1) := ⟨hj, by omega⟩
          simp only [ha, hc1, hc2, and_self, ite_true]
          have := hψr j hj (by omega)
          nlinarith [(hψS j hj (by omega)).1]
        · have hc1 : ¬ (1 ≤ j + 1 ∧ j + 1 ≤ k + 1) := fun h' ↦ hc h'.2
          simp only [ha, hc1, ite_false]
          exact mul_nonneg (by norm_num) (ha0 j hj)
      have h := Tower.chain_closed_aux_geom a ha0 har (k + 1)
      have hre : ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T'.pl.psi0Sched j =
          ∑ j ∈ Finset.Icc 1 (k + 1), a j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_Icc] at hj; simp [ha, hj.1, hj.2]
      rw [hre]
      refine h.trans ?_
      have ha1 : a 1 = 2 * T'.pl.psi0Sched 1 := by simp [ha, show 1 ≤ k + 1 from by omega]
      have hak : 0 ≤ a (k + 1) := ha0 (k + 1) (by omega)
      simp only [Nat.succ_ne_zero, ite_false, mul_one]
      linarith
    have h1 := (hψS 1 le_rfl (by omega)).2
    linarith
  have hsupI : ∀ u ∈ Ico (T.pl.t k) ts, |T'.pl.ψ u| ≤ 1 / 4 + ∑ j ∈ Finset.Icc 1 (k + 1),
      2 * T'.pl.psi0Sched j :=
    Tower.chain_closed_aux_of_weak hlt fun s' hs' ↦ ((hweak s' hs').1.1).2.2.2.2.2
  have hsupts : |T'.pl.ψ ts| ≤ 1 / 4 + ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T'.pl.psi0Sched j :=
    Tower.chain_closed_aux_le_of_Ico (f := fun u ↦ |T'.pl.ψ u|) hlt
      (continuous_abs.continuousAt.comp_continuousWithinAt (cw0 hψc)) hsupI
  have hsup : ∀ u ∈ Icc (T.pl.t k) ts, |T'.pl.ψ u| ≤ 1 / 4 + ∑ j ∈ Finset.Icc 1 (k + 1),
      2 * T'.pl.psi0Sched j :=
    Tower.chain_closed_aux_Icc_of_Ico hsupI hsupts
  have hmargin : ∀ u ∈ Icc (T.pl.t k) ts, |T'.pl.ψ u| < 1 := fun u hu ↦ (hsup u hu).trans_lt hB1
  have htilt0 : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.tauTilt 0 u = T'.pl.ψ u := fun u hu ↦ by
    have hm := hmargin u hu
    exact Tower.chain_closed_aux_base_tilt T'.pl u ⟨by linarith [(abs_lt.1 hm).1, Real.pi_gt_three],
        by linarith [(abs_lt.1 hm).2, Real.pi_gt_three]⟩
  have hL : ∀ m, 1 ≤ m → m ≤ k → T'.pl.IntervalL m (T'.pl.tIn m) ts := fun m hm hmk ↦
    Tower.chain_closed_aux_L_at T'.pl m (htIn_le m (by omega)) hlt (hle_tk m hmk)
      (fun s' hs' ↦ (((hweak s' hs').1.1).2.2.1 m hm hmk).1) (hconts m hm hmk).1
        (hconts m hm hmk).2.1
      (hconts m hm hmk).2.2.2.1 (hconts m hm hmk).2.2.2.2.2.2
  have hApos : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t k) ts, 0 < T'.pl.Agrad m u :=
    fun m hm hmk u hu ↦ by
    have h :=
      ((hL m hm hmk).A_window u ⟨(htIn_le m (by omega)).trans hu.1, hu.2⟩
          ((hle_tk m hmk).trans hu.1)).1
    have hfl := hS'.1.Aflat_pos m hmk
    linarith
  have hzcne : ∀ m, m ≤ k → ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.zc m u ≠ 0 := by
    intro m hmk u hu
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; exact hzc0ne u
    · refine TowerEstimates.TowerData.angle_rates_aux_zc_ne T'.pl m u fun hz ↦ ?_
      have hA := hApos m hpos hmk u hu
      have : T'.pl.Agrad m u = 0 := by
        change |T'.pl.Theta m u| * ‖T'.pl.xi m u‖ = 0
        have : T'.pl.xi m u = 0 := by change T'.pl.N m • T'.pl.xiN m u = 0; rw [hz, smul_zero]
        rw [this, norm_zero, mul_zero]
      linarith
  have hzcc : ∀ m, m ≤ k → ContinuousWithinAt (T'.pl.zc m) (Icc (T.pl.t k) ts) ts := fun m hmk ↦ by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; exact cw0 hzc0
    · exact (hconts m hpos hmk).2.2.2.2.1
  have hpi1 : (0.312 : ℝ) * 0.0069 < Real.pi := by linarith [Real.pi_gt_three]
  have hδ : ∀ m, m + 1 ≤ k → ContinuousWithinAt (T'.pl.delta m) (Icc (T.pl.t k) ts) ts ∧
      T'.pl.delta m ts ∈ Icc (0.1538 * T'.pl.psi0 (m + 1)) (0.312 * T'.pl.psi0 (m + 1)) := by
    intro m hmk
    obtain ⟨hp, hle⟩ := hψpos (m + 1) (by omega) hmk
    have hwin' : ∀ u ∈ Ico (T.pl.t k) ts,
        Complex.arg (T'.pl.zc m u * (starRingEnd ℂ) (T'.pl.zc (m + 1) u)) ∈
          Icc (0.1538 * T'.pl.psi0 (m + 1)) (0.312 * T'.pl.psi0 (m + 1)) := by
      intro u hu
      have hguard : T'.pl.t (m + 1) ≤ u := (hle_tk (m + 1) hmk).trans hu.1
      have huI : u ∈ Icc (T'.pl.tIn m) u := ⟨(htIn_le m (by omega)).trans hu.1, le_rfl⟩
      rcases Nat.lt_or_ge (m + 1) k with hlt' | hge
      · exact (((hweak u hu).1.1).1 m (by omega)).angle u huI hguard
      · exact (((hweak u hu).1.1).2.1 m (by omega)).angle u huI hguard
    have hw : ContinuousWithinAt (fun u ↦ T'.pl.zc m u * (starRingEnd ℂ) (T'.pl.zc (m + 1) u))
        (Icc (T.pl.t k) ts) ts :=
      (hzcc m (by omega)).mul
        (Complex.continuous_conj.continuousAt.comp_continuousWithinAt (hzcc (m + 1) hmk))
    have hne : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.zc m u * (starRingEnd ℂ) (T'.pl.zc (m + 1) u) ≠
        0 := fun u hu ↦
      mul_ne_zero (hzcne m (by omega) u hu) ((map_ne_zero _).2 (hzcne (m + 1) hmk u hu))
    obtain ⟨-, hc, hv⟩ := Tower.chain_closed_aux_arg hlt hw hne
      (by rw [abs_of_nonneg (by positivity)]; nlinarith [Real.pi_gt_three])
      (by rw [abs_of_nonneg (by positivity)]; nlinarith [Real.pi_gt_three]) hwin'
    exact ⟨hc, hv⟩
  have hτ : ∀ m, 1 ≤ m → m + 1 ≤ k → ContinuousWithinAt (T'.pl.tauTilt m) (Icc (T.pl.t k) ts) ts ∧
      T'.pl.tauTilt m ts ∈ Icc 0 (0.312 * T'.pl.psi0 (m + 1)) := by
    intro m hm hmk
    obtain ⟨hp, hle⟩ := hψpos (m + 1) (by omega) hmk
    have hwin' : ∀ u ∈ Ico (T.pl.t k) ts, Complex.arg (T'.pl.zc m u * (starRingEnd ℂ) Complex.I) ∈
        Icc 0 (0.312 * T'.pl.psi0 (m + 1)) := by
      intro u hu
      exact ((((hweak u hu).1.1).2.2.1 m hm (by omega)).2 hmk).tilt u
          ⟨(hmonoT (m + 1) k hmk le_rfl).trans hu.1, le_rfl⟩
    have hw : ContinuousWithinAt (fun u ↦ T'.pl.zc m u * (starRingEnd ℂ) Complex.I)
        (Icc (T.pl.t k) ts) ts :=
      (hzcc m (by omega)).mul continuousWithinAt_const
    have hne : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.zc m u * (starRingEnd ℂ) Complex.I ≠ 0 := fun u hu ↦
      mul_ne_zero (hzcne m (by omega) u hu) (by simp [Complex.I_ne_zero])
    obtain ⟨-, hc, hv⟩ := Tower.chain_closed_aux_arg hlt hw hne (by simp [Real.pi_pos])
      (by rw [abs_of_nonneg (by positivity)]; nlinarith [Real.pi_gt_three]) hwin'
    exact ⟨hc, hv⟩
  have hcore : ∀ m, m + 1 ≤ k → (∀ s' ∈ Ico (T.pl.t k) ts, T'.pl.WindowsBcore m (T'.pl.tIn m) s') →
      T'.pl.WindowsBcore m (T'.pl.tIn m) ts := by
    intro m hmk hw
    obtain ⟨hp, -⟩ := hψpos (m + 1) (by omega) hmk
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      refine Tower.chain_closed_aux_core_at T'.pl 0 (htIn_le 0 (by omega)) hlt (hle_tk 1 hmk)
          (hle_tk 0 (by omega))
        (htIn_le 0 (by omega)) hp.le hw (cw0 hc0) (cw0 hA0) (hδ 0 hmk).1 (fun hIco ↦ ?_)
          (fun h ↦ absurd h (by omega))
      rw [htilt0 ts ⟨hlt.le, le_rfl⟩]
      exact Tower.chain_closed_aux_le_of_Ico (f := T'.pl.ψ) hlt (cw0 hψc) fun u hu ↦ by
        rw [← htilt0 u (Ico_subset_Icc_self hu)]; exact hIco u hu
    · exact Tower.chain_closed_aux_core_at T'.pl m (htIn_le m (by omega)) hlt (hle_tk (m + 1) hmk)
          (hle_tk m (by omega))
        (htIn_le m (by omega)) hp.le hw (hconts m hpos (by omega)).2.2.1
          (hconts m hpos (by omega)).1 (hδ m hmk).1
        (fun _ ↦ (hτ m hpos hmk).2.2) (fun _ ↦ (hconts m hpos (by omega)).2.2.2.2.2.2)
  have hCond : Tower.StageCond T.pl T'.pl k ts := by
    refine ⟨fun m hm2 ↦ ?_, fun m hm1 ↦ hcore m (by omega) fun s' hs' ↦
        ((hweak s' hs').1.1).2.1 m hm1,
      fun m hm hmk ↦ ⟨hL m hm hmk, fun hmk' ↦ ?_⟩, ?_, ?_, hsup⟩
    · have hc := hcore m (by omega) fun s' hs' ↦ (((hweak s' hs').1.1).1 m hm2).toWindowsBcore
      refine ⟨hc, ?_⟩
      have hpt : ∀ u ∈ Ico (T'.pl.tIn m) ts, T'.pl.t (m + 2) ≤ u →
          0.49 * T'.pl.rho (m + 1) ^ (1 / 3 : ℝ) ≤ T'.pl.delta m u / T'.pl.delta (m + 1) u :=
        Tower.chain_closed_aux_of_weak hlt fun s' hs' ↦ (((hweak s' hs').1.1).1 m hm2).ratio
      refine Tower.chain_closed_aux_Icc_of_Ico hpt fun _ ↦ ?_
      have hne : T'.pl.delta (m + 1) ts ≠ 0 := by
        have h := (hδ (m + 1) hm2).2.1
        have hp := (hψpos (m + 2) (by omega) hm2).1
        nlinarith
      exact Tower.chain_closed_aux_ge_of_Ico (f := fun u ↦
          T'.pl.delta m u / T'.pl.delta (m + 1) u) hlt
        ((hδ m (by omega)).1.div (hδ (m + 1) hm2).1 hne)
        fun u hu ↦ hpt u ⟨(htIn_le m (by omega)).trans hu.1, hu.2⟩ ((hle_tk (m + 2) hm2).trans hu.1)
    · have hlo : T.pl.t (m + 1) ≤ T.pl.t k := hmonoT (m + 1) k hmk' le_rfl
      exact Tower.chain_closed_aux_ab_at T'.pl m hlo hlt (fun s' hs' ↦
          (((hweak s' hs').1.1).2.2.1 m hm hmk).2 hmk') (hτ m hm hmk').1
    · have hpt : ∀ u ∈ Ico (T.pl.t k) ts, -(1e-6 * T.pl.sigmaFlat k) ≤ T'.pl.Omega k u :=
        Tower.chain_closed_aux_of_weak hlt fun s' hs' ↦ ((hweak s' hs').1.1).2.2.2.1
      exact Tower.chain_closed_aux_Icc_of_Ico hpt
          (Tower.chain_closed_aux_ge_of_Ico (f := T'.pl.Omega k) hlt (hconts k hk1 le_rfl).2.1 hpt)
    · have hpt : ∀ u ∈ Ico (T.pl.t k) ts, Real.exp (-(1e-6 : ℝ)) ≤ T'.pl.Agrad k u / T'.pl.Aflat k ∧
          T'.pl.Agrad k u / T'.pl.Aflat k ≤ Real.exp 0.123 :=
        Tower.chain_closed_aux_of_weak hlt fun s' hs' ↦ ((hweak s' hs').1.1).2.2.2.2.1
      exact Tower.chain_closed_aux_Icc_of_Ico hpt
          (Tower.chain_closed_aux_mem_Icc_of_Ico (f := fun u ↦
          T'.pl.Agrad k u / T'.pl.Aflat k) hlt
        ((hconts k hk1 le_rfl).1.div_const _) hpt)
  have hrun'' := hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hNK, -⟩ := hrun''
  have hxcC : ContinuousOn T'.xc (Icc 0 t₁) := hreg.site.continuousOn
  have htIn0 : T'.pl.tIn 0 = 0 := by
    change T'.pl.t (0 - 1) = 0; rw [show (0 : ℕ) - 1 = 0 from rfl, ht' 0 (by omega), hSR.t_zero]
  have hN0 : 0 < T'.pl.N 0 := by
    unfold Tower.TowerData.N; rw [ite_eq_left rfl]; exact T'.pl.base.N0_pos
  have hxi0 : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) ts, T'.pl.xi m u ≠ 0 := by
    intro m hm hmk u hu
    have hNm : 0 < T'.pl.N m := by
      unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]; exact Real.exp_pos _
    rcases le_or_gt u (T.pl.t k) with h1 | h1
    · obtain ⟨R, hKR, -, Kc', hRH, -⟩ := (hS'.2.recipes m hm hmk).1
      have huI : u ∈ Icc (T'.pl.tIn m) (T'.pl.t k) := ⟨hu.1, by rw [ht' k le_rfl]; exact h1⟩
      have hs := (hRH.stretch u huI).1
      have hx : T'.pl.xiN m u = R.xiN u := hKR.xiN_eq u huI
      intro h0
      have : T'.pl.xiN m u = 0 := by
        have := congrArg (fun v ↦ (T'.pl.N m)⁻¹ • v) h0
        simpa [Tower.TowerData.xi, smul_smul, inv_mul_cancel₀ hNm.ne'] using this
      rw [← hx, this, norm_zero] at hs
      linarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) (-(1/2 : ℝ))]
    · intro h0
      have hA := hApos m hm hmk u ⟨h1.le, hu.2⟩
      have : T'.pl.Agrad m u = 0 := by
        change |T'.pl.Theta m u| * ‖T'.pl.xi m u‖ = 0
        rw [h0, norm_zero, mul_zero]
      linarith
  have hord : ∀ m, m ≤ k → ∀ i, i ≤ m + 1 → 0 ≤ T'.pl.tIn i ∧ (i ≤ m → T'.pl.tIn i ≤ T'.pl.tIn m) ∧
      T'.pl.tIn m ≤ T'.pl.tIn (m + 1) :=
    fun m hm i hi ↦ ⟨hreg.tIn_nonneg i (by omega), fun him ↦ hreg.tIn_mono i m him (by omega),
      hreg.tIn_mono m (m + 1) (by omega) (by omega)⟩
  have hordK : ∀ i, i ≤ k + 1 + 1 → 0 ≤ T'.pl.tIn i ∧
      (i ≤ k + 1 → T'.pl.tIn i ≤ T'.pl.tIn (k + 1)) ∧ T'.pl.tIn (k + 1) ≤
      T'.pl.tIn (k + 1 + 1) := by
    have htn : T'.pl.tIn (k + 1) ≤ T'.pl.tIn (k + 1 + 1) := by
      change T'.pl.t (k + 1 - 1) ≤ T'.pl.t (k + 1 + 1 - 1)
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel]; exact hreg.t_next.le
    intro i hi
    refine ⟨?_, fun him ↦ hreg.tIn_mono i (k + 1) him le_rfl, htn⟩
    rcases Nat.lt_or_ge i (k + 2) with h | h
    · exact hreg.tIn_nonneg i (by omega)
    · have : i = k + 1 + 1 := by omega
      subst this; exact (hreg.tIn_nonneg (k + 1) le_rfl).trans htn
  have htsI : ∀ m, m ≤ k + 1 → ts ∈ Icc (T'.pl.tIn m) t₁ :=
    fun m hm ↦ ⟨(htIn_le m hm).trans hts.1, hts.2⟩
  have htInlt' : ∀ m, m ≤ k + 1 → T'.pl.tIn m < ts := fun m hm ↦ lt_of_le_of_lt (htIn_le m hm) hlt
  have hLjc : ∀ m, m ≤ k + 1 →
      (∀ j : ℕ, ContinuousOn (fun u ↦ iteratedFDeriv ℝ j (T'.Wlt m u) 0) (Icc (T'.pl.tIn m) ts) ∧
      ContinuousOn (fun u ↦ iteratedFDeriv ℝ j (T'.GamFlat m u) 0) (Icc (T'.pl.tIn m) ts) ∧
      ∀ i : Fin 2, ContinuousOn (fun u ↦ iteratedFDeriv ℝ j (fun x ↦ T'.Vtil m u x i) 0)
        (Icc (T'.pl.tIn m) ts)) ∧
      (1 ≤ m → ContinuousOn (fun u ↦ iteratedFDeriv ℝ 2 (T'.pl.X m u) 0)
        (Icc (T'.pl.tIn m) ts)) := by
    intro m hm
    rcases Nat.lt_or_ge m (k + 1) with h | h
    · exact Ljets_quantities_continuousOn K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg
          m hm ts (htsI m hm) (hord m (by omega))
    · have : m = k + 1 := by omega
      subst this
      exact Ljets_quantities_continuousOn K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg
          (k + 1) le_rfl ts (htsI _ le_rfl) hordK
  have hLq : ∀ m, m ≤ k → (m = 0 ∨ 1 ≤ m) →
      ContinuousOn (fun u ↦ T'.vNode m u) (Icc (T'.pl.tIn m) ts) ∧
      (ContinuousOn (fun u ↦ T'.sepVec m u) (Icc (T'.pl.tIn (m + 1)) ts) ∧
        ContinuousOn (fun u ↦ T'.sepPerp m u) (Icc (T'.pl.tIn (m + 1)) ts)) ∧
      ContinuousOn (fun u ↦ T'.Nprime m u) (Icc (T'.pl.tIn m) ts) ∧
      ContinuousOn (fun u ↦ T'.nodeRel m u) (Icc (T'.pl.tIn m) ts) ∧
      (1 ≤ m → ContinuousOn (fun u ↦ iteratedFDeriv ℝ 2 (T'.pl.X m u) 0) (Icc (T'.pl.tIn m) ts)) ∧
      ContinuousOn (fun u ↦ T'.dTot 0 u) (Icc 0 ts) ∧
      ContinuousOn (fun u ↦ T'.xiHat m u) (Icc (T'.pl.tIn m) ts) := by
    intro m hmk hm01
    have hxim : ContinuousOn (T'.pl.xi m) (Icc (T'.pl.tIn m) ts) ∧ ∀ u ∈ Icc (T'.pl.tIn m) ts,
        T'.pl.xi m u ≠ 0 := by
      rcases hm01 with h0 | h1
      · subst h0
        have hc : ContinuousOn (T'.pl.xi 0) (Icc (T'.pl.tIn 0) ts) := by
          rw [htIn0]
          have : T'.pl.xi 0 = fun u ↦ T'.pl.N 0 • T'.pl.xiN 0 u := rfl
          rw [this]; exact hξ0.const_smul (T'.pl.N 0)
        refine ⟨hc, fun u _ h0' ↦ ?_⟩
        have h1 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T'.pl u).1
        have : ‖T'.pl.xi 0 u‖ = T'.pl.N 0 := by
          change ‖T'.pl.N 0 • T'.pl.xiN 0 u‖ = _
          rw [norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_pos hN0]
        rw [h0', norm_zero] at this
        linarith
      · exact ⟨(chainR_closed_aux_xiN_cont K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun
            hreg m h1 (by omega) (lt_of_lt_of_le (htInlt' m (by omega)) hts.2)).2.mono
          (Icc_subset_Icc le_rfl hts.2), hxi0 m h1 hmk⟩
    obtain ⟨hv, hsepF, hNp, hnr, -, hcurv, hdT⟩ :=
      Lnode_quantities_continuousOn K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg m
      (by omega) ts (htsI m (by omega)) (hord m hmk) hxim.1 hxim.2
    have hsep := hsepF ((hNK.nodes_C1 (m + 1) (by omega)).mono (Icc_subset_Icc le_rfl hts.2))
    have hNp0 : ∀ u ∈ Icc (T'.pl.tIn m) ts, T'.Nprime m u ≠ 0 :=
      fun u hu ↦ norm_ne_zero_iff.2 (hxim.2 u hu)
    have hxh : ContinuousOn (fun u ↦ T'.xiHat m u) (Icc (T'.pl.tIn m) ts) :=
      (hNp.inv₀ hNp0).smul hxim.1
    exact ⟨hv, hsep, hNp, hnr, hcurv, hdT, hxh⟩
  have cl : ∀ {f : ℝ → ℝ} {lo C : ℝ}, lo ≤ T.pl.t k → ContinuousWithinAt f (Icc lo ts) ts →
      (∀ s' ∈ Ico (T.pl.t k) ts, ∀ u ∈ Icc lo s', f u ≤ C) → ∀ u ∈ Icc lo ts, f u ≤ C := by
    intro f lo C hlo hf h
    have hpt := Tower.chain_closed_aux_of_weak hlt h
    exact Tower.chain_closed_aux_Icc_of_Ico hpt
        (Tower.chain_closed_aux_le_of_Ico (lt_of_le_of_lt hlo hlt) hf hpt)
  have hLnode : ∀ m, 1 ≤ m → m ≤ k → T'.Lnode Cn m (T'.pl.tIn m) ts := by
    intro m hm hmk
    obtain ⟨hv, ⟨hsv, hsp⟩, hNp, hnr, -, -, hxh⟩ := hLq m hmk (Or.inr hm)
    have hlo := htIn_le m (by omega)
    have hlo1 := htIn_le (m + 1) (by omega)
    have htm : T'.pl.t m ≤ T.pl.t k := hle_tk m hmk
    have cwn : ContinuousWithinAt (fun u ↦ ‖T'.vNode m u‖) (Icc (T'.pl.tIn m) ts) ts :=
      (hv.norm) ts ⟨hlo.trans hts.1, le_rfl⟩
    have cwi : ContinuousWithinAt (fun u ↦ |inner ℝ (T'.xiHat m u) (T'.vNode m u)|)
        (Icc (T'.pl.tIn m) ts) ts :=
      ((hxh.inner hv) ts ⟨hlo.trans hts.1, le_rfl⟩).abs
    have cws : ContinuousWithinAt (fun u ↦ T'.Nprime m u * |T'.sepPerp m u|)
        (Icc (T'.pl.tIn (m + 1)) ts) ts :=
      ((hNp.mono (Icc_subset_Icc (hreg.tIn_mono m (m + 1) (by omega) (by omega)) le_rfl)).mul
        hsp.abs) ts ⟨hlo1.trans hts.1, le_rfl⟩
    have cwv : ContinuousWithinAt (fun u ↦ ‖T'.sepVec m u‖) (Icc (T'.pl.tIn (m + 1)) ts) ts :=
      (hsv.norm) ts ⟨hlo1.trans hts.1, le_rfl⟩
    refine ⟨fun _ ↦ cl hlo cwn fun s' hs' ↦ ((hweak s' hs').2.1 m hm hmk).vel (htm.trans hs'.1),
      fun _ ↦ cl hlo cwi fun s' hs' ↦ ((hweak s' hs').2.1 m hm hmk).vel_normal (htm.trans hs'.1),
      fun _ ↦ cl hlo cwi fun s' hs' ↦
        ((hweak s' hs').2.1 m hm hmk).vel_normal_fine (htm.trans hs'.1), ?_, ?_,
      cl hlo ((hnr.norm) ts ⟨hlo.trans hts.1, le_rfl⟩) fun s' hs' ↦
        ((hweak s' hs').2.1 m hm hmk).dist⟩
    · intro u hu hu1
      exact cl (f := fun u ↦ T'.Nprime m u * |T'.sepPerp m u|) hlo1 cws
        (fun s' hs' v hv ↦ ((hweak s' hs').2.1 m hm hmk).sep_normal v
          ⟨(hreg.tIn_mono m (m + 1) (by omega) (by omega)).trans hv.1, hv.2⟩ hv.1)
        u ⟨hu1, hu.2⟩
    · intro u hu hu1
      exact cl (f := fun u ↦ ‖T'.sepVec m u‖) hlo1 cwv
        (fun s' hs' v hv ↦ ((hweak s' hs').2.1 m hm hmk).sep v
          ⟨(hreg.tIn_mono m (m + 1) (by omega) (by omega)).trans hv.1, hv.2⟩ hv.1)
        u ⟨hu1, hu.2⟩
  have hgrow : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) ts,
      ‖T'.nodeRel (k + 1) u‖ ≤ T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) *
        T'.gaugeL Cn (k + 1) := by
    have hlo := htIn_le (k + 1) le_rfl
    have hc : ContinuousOn (fun u ↦ T'.nodeRel (k + 1) u) (Icc (T'.pl.tIn (k + 1)) ts) :=
      ((hNK.nodes_C1 (k + 1) le_rfl).continuousOn.mono (Icc_subset_Icc le_rfl hts.2)).sub
        (hxcC.mono (Icc_subset_Icc (hreg.tIn_nonneg (k + 1) le_rfl) hts.2))
    exact cl hlo ((hc.norm) ts ⟨hlo.trans hts.1, le_rfl⟩) fun s' hs' ↦ (hweak s' hs').2.2.1
  have hLjets : ∀ m, 1 ≤ m → m ≤ k + 1 → (m ≤ k ∨ T'.pl.tIn m < ts) →
      T'.Ljets Cn m (T'.pl.tIn m) ts := by
    intro m hm hmk hor
    have hlo := htIn_le m hmk
    obtain ⟨hj, hcurvK⟩ := hLjc m hmk
    have hpt : ∀ u ∈ Ico (T'.pl.tIn m) ts,
        T'.Ljets Cn m (T'.pl.tIn m) ((max u (T.pl.t k) + ts) / 2) ∧
        u ≤ (max u (T.pl.t k) + ts) / 2 := by
      intro u hu
      have hmax : max u (T.pl.t k) < ts := max_lt hu.2 hlt
      have hs' : (max u (T.pl.t k) + ts) / 2 ∈ Ico (T.pl.t k) ts :=
        ⟨by linarith [le_max_right u (T.pl.t k)], by linarith⟩
      have hor' : m ≤ k ∨ T'.pl.tIn m < (max u (T.pl.t k) + ts) / 2 := by
        rcases hor with h | _
        · exact Or.inl h
        · exact Or.inr (by linarith [le_max_left u (T.pl.t k), hu.1])
      exact ⟨(hweak _ hs').2.2.2.1 m hm hmk hor', by linarith [le_max_left u (T.pl.t k)]⟩
    have clj : ∀ {f : ℝ → ℝ} {C : ℝ}, ContinuousWithinAt f (Icc (T'.pl.tIn m) ts) ts →
        (∀ u ∈ Ico (T'.pl.tIn m) ts, f u ≤ C) → ∀ u ∈ Icc (T'.pl.tIn m) ts, f u ≤ C := fun hf h ↦
      Tower.chain_closed_aux_Icc_of_Ico h (Tower.chain_closed_aux_le_of_Ico (htInlt' m hmk) hf h)
    have hmem : ts ∈ Icc (T'.pl.tIn m) ts := ⟨hlo.trans hts.1, le_rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu j hjM
      exact clj ((hj j).1.norm ts hmem) (fun v hv ↦ by
        obtain ⟨hL, hvle⟩ := hpt v hv; exact hL.vort v ⟨hv.1, hvle⟩ j hjM) u hu
    · intro u hu j hjM
      exact clj ((hj j).2.1.norm ts hmem) (fun v hv ↦ by
        obtain ⟨hL, hvle⟩ := hpt v hv; exact hL.swirl v ⟨hv.1, hvle⟩ j hjM) u hu
    · intro u hu j hjM i
      exact clj (((hj j).2.2 i).norm ts hmem) (fun v hv ↦ by
        obtain ⟨hL, hvle⟩ := hpt v hv; exact hL.vel v ⟨hv.1, hvle⟩ j hjM i) u hu
    · intro u hu
      exact clj ((hcurvK hm).norm ts hmem) (fun v hv ↦ by
        obtain ⟨hL, hvle⟩ := hpt v hv; exact hL.curv v ⟨hv.1, hvle⟩) u hu
  obtain ⟨hv0', ⟨hsv0, -⟩, -, hnr0', -, hdT, -⟩ := hLq 0 (by omega) (Or.inl rfl)
  have hv0 : ContinuousOn (fun u ↦ T'.vNode 0 u) (Icc 0 ts) := by rw [← htIn0]; exact hv0'
  have hnr0 : ContinuousOn (fun u ↦ T'.nodeRel 0 u) (Icc 0 ts) := by rw [← htIn0]; exact hnr0'
  have hlo0 : (0 : ℝ) ≤ T.pl.t k := h0tk
  have hlo01 : T'.pl.tIn 1 ≤ T.pl.t k := htIn_le 1 (by omega)
  have hmem0 : ts ∈ Icc (0 : ℝ) ts := ⟨h0tk.trans hts.1, le_rfl⟩
  have hΩ0c : ContinuousWithinAt (fun u ↦
      |T'.pl.Om0 u| * (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3)) (Icc 0 ts) ts := by
    have h : ContinuousOn (fun u ↦ T'.pl.Om0 u) (Icc 0 ts) :=
      hΩ0.congr (fun u _ ↦ by simp [Tower.TowerData.Omega])
    exact ((h.abs.mul continuousOn_const) ts ⟨h0tk.trans hts.1, le_rfl⟩)
  have hLnode0 : T'.Lnode0 Cn 0 ts := by
    refine ⟨?_, ?_, ?_⟩
    · have hpt : ∀ u ∈ Ico (0 : ℝ) ts, ‖T'.vNode 0 u‖ ≤
          |T'.pl.Om0 u| * (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3) :=
        Tower.chain_closed_aux_of_weak hlt fun s' hs' ↦ (hweak s' hs').2.2.2.2.1.vel
      exact Tower.chain_closed_aux_Icc_of_Ico hpt
          (Tower.chain_closed_aux_le_of_Ico₂ (h0tk.trans_lt hlt) ((hv0.norm) ts hmem0) hΩ0c hpt)
    · intro u hu hu1
      exact cl (f := fun u ↦ ‖T'.sepVec 0 u‖) hlo01 ((hsv0.norm) ts ⟨hlo01.trans hts.1, le_rfl⟩)
        (fun s' hs' v hv ↦ (hweak s' hs').2.2.2.2.1.sep v
          ⟨(hreg.tIn_nonneg 1 (by omega)).trans hv.1, hv.2⟩ hv.1) u ⟨hu1, hu.2⟩
    · exact cl hlo0 ((hnr0.norm) ts hmem0) fun s' hs' ↦ (hweak s' hs').2.2.2.2.1.dist
  have hLjB : T'.LjetsBase Cn 0 ts := by
    intro u hu j hjM
    have hj : ∀ j : ℕ, ContinuousOn (fun u ↦ iteratedFDeriv ℝ j (T'.Wlt 0 u) 0) (Icc 0 ts) ∧
        ContinuousOn (fun u ↦ iteratedFDeriv ℝ j (T'.GamFlat 0 u) 0) (Icc 0 ts) ∧
        ∀ i : Fin 2, ContinuousOn (fun u ↦ iteratedFDeriv ℝ j (fun x ↦ T'.Vtil 0 u x i) 0)
          (Icc 0 ts) := by
      rw [← htIn0]; exact (hLjc 0 (by omega)).1
    have clj : ∀ {f : ℝ → ℝ} {C : ℝ}, ContinuousWithinAt f (Icc 0 ts) ts →
        (∀ u ∈ Ico (0 : ℝ) ts, f u ≤ C) → ∀ u ∈ Icc (0 : ℝ) ts, f u ≤ C := fun hf h ↦
      Tower.chain_closed_aux_Icc_of_Ico h
        (Tower.chain_closed_aux_le_of_Ico (h0tk.trans_lt hlt) hf h)
    have hptB : ∀ v ∈ Ico (0 : ℝ) ts, T'.LjetsBase Cn 0 (max v (T.pl.t k)) ∧
        v ≤ max v (T.pl.t k) := fun v hv ↦
      ⟨(hweak _ ⟨le_max_right _ _, max_lt hv.2 hlt⟩).2.2.2.2.2.1, le_max_left _ _⟩
    refine ⟨clj ((hj j).1.norm ts hmem0) (fun v hv ↦
        ((hptB v hv).1 v ⟨hv.1, (hptB v hv).2⟩ j hjM).1) u hu,
      clj ((hj j).2.1.norm ts hmem0) (fun v hv ↦
        ((hptB v hv).1 v ⟨hv.1, (hptB v hv).2⟩ j hjM).2.1) u hu,
      fun i ↦ clj (((hj j).2.2 i).norm ts hmem0) (fun v hv ↦
        ((hptB v hv).1 v ⟨hv.1, (hptB v hv).2⟩ j hjM).2.2 i) u hu⟩
  have hdTot : T'.dTot 0 ts ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 := by
    have hpt : ∀ u ∈ Ico (T.pl.t k) ts, T'.dTot 0 u ≤
        T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 :=
      fun u hu ↦ (hweak u hu).2.2.2.2.2.2.1
    exact Tower.chain_closed_aux_le_of_Ico hlt
        ((hdT ts ⟨h0tk.trans hts.1, le_rfl⟩).mono (Icc_subset_Icc h0tk le_rfl)) hpt
  have htInK : T'.pl.tIn (k + 1) = T.pl.t k := by
    change T'.pl.t (k + 1 - 1) = _; rw [Nat.add_sub_cancel, ht' k le_rfl]
  have hxiK : ContinuousOn (fun u ↦ T'.pl.xi (k + 1) u) (Icc (T'.pl.tIn (k + 1)) t₁) :=
    (chainR_closed_aux_xiN_cont K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg (k + 1)
      (by omega) le_rfl
      (lt_of_lt_of_le (htInlt' (k + 1) le_rfl) hts.2)).2
  have hH2 : T'.pl.H2m (k + 1) ts :=
    chainR_closed_aux_H2m T' (k + 1) htInK hlt hts.2 (hkc (k + 1) (by omega) le_rfl).1 hxiK
      (fun s hs ↦ (hweak s ⟨hs.1.le, hs.2⟩).2.2.2.2.2.2.2.2.1 hs.1)
  have hH1 : T'.pl.H1m (k + 1) (1000 / T'.pl.psi0 (k + 1) ^ 2) ts :=
    chainR_closed_aux_H1m T' (k + 1) (1000 / T'.pl.psi0 (k + 1) ^ 2) htInK hlt hts.2
      (hkc (k + 1) (by omega) le_rfl).2.1
      (fun s hs ↦ (hweak s ⟨hs.1.le, hs.2⟩).2.2.2.2.2.2.2.2.2.1 hs.1)
  have hmemk : ts ∈ Icc (T'.pl.tIn k) t₁ := ⟨(htIn_le k (by omega)).trans hts.1, hts.2⟩
  have hsubk : Icc (T.pl.t k) ts ⊆ Icc (T'.pl.tIn k) t₁ :=
    Icc_subset_Icc (htIn_le k (by omega)) hts.2
  have hxik : ContinuousOn (fun u ↦ T'.pl.xi k u) (Icc (T'.pl.tIn k) t₁) :=
    (chainR_closed_aux_xiN_cont K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg
      k hk1 (by omega)
      (lt_of_lt_of_le (htInlt' k (by omega)) hts.2)).2
  have huv : ContinuousWithinAt (fun s ↦ Tower.unitVec (T'.pl.xi k s)) (Icc (T.pl.t k) ts) ts := by
    have hx : ContinuousWithinAt (fun s ↦ T'.pl.xi k s) (Icc (T.pl.t k) ts) ts :=
      (hxik ts hmemk).mono hsubk
    have hn : ContinuousWithinAt (fun s ↦ 1 / ‖T'.pl.xi k s‖) (Icc (T.pl.t k) ts) ts :=
      continuousWithinAt_const.div hx.norm
        (norm_ne_zero_iff.2 (hxi0 k hk1 le_rfl ts ⟨hmemk.1, le_rfl⟩))
    change ContinuousWithinAt (fun s ↦ (1 / ‖T'.pl.xi k s‖) • T'.pl.xi k s) (Icc (T.pl.t k) ts) ts
    exact hn.smul hx
  have hgradk : ContinuousWithinAt (fun s ↦ fderiv ℝ (T'.pl.uL k s) 0) (Icc (T.pl.t k) ts) ts := by
    have hΩo : IsOpen {x : R2 | -(g.r₀ / 2) < x 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
    have h0Ω : (0 : R2) ∈ {x : R2 | -(g.r₀ / 2) < x 1} := by
      change -(g.r₀ / 2) < (0 : R2) 1
      simp only [Fin.isValue, PiLp.zero_apply, Left.neg_neg_iff, Nat.ofNat_pos,
          div_pos_iff_of_pos_right]; exact g.r₀_pos
    have hG : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T'.pl.uL k p.1 p.2)
        (Icc (T'.pl.tIn k) t₁ ×ˢ {x : R2 | -(g.r₀ / 2) < x 1}) :=
      (hreg.uL k (by omega)).mono (fun p hp ↦
        ⟨hp.1, (Lnode_quantities_continuousOn_s_cyl_7_aux_slab g _ _
        (hreg.siteOK p.1 ⟨(hreg.tIn_nonneg k (by omega)).trans hp.1.1, hp.1.2⟩) hp.2).1⟩)
    have hF :=
      (nbg_regular_along_run_s_cyl_7_aux_fderiv (Icc (T'.pl.tIn k) t₁) _ hΩo
          (fun s x ↦ T'.pl.uL k s x) hG).continuousOn
    have hc : ContinuousOn (fun s ↦ fderiv ℝ (T'.pl.uL k s) 0) (Icc (T'.pl.tIn k) t₁) :=
      hF.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs ↦ ⟨hs, h0Ω⟩)
    exact (hc ts hmemk).mono hsubk
  have hconjk : ContinuousWithinAt (fun s ↦ T'.conjFactor k s) (Icc (T.pl.t k) ts) ts := by
    have hn : ContinuousOn (T'.node k) (Icc (T'.pl.tIn k) t₁) :=
      (hNK.nodes_C1 k (by omega)).continuousOn
    have hrc : Continuous fun x : R2 ↦ g.rad x := by
      change Continuous fun x : R2 ↦ g.r₀ + x 1
      fun_prop
    have hr : ContinuousOn (fun s ↦ g.rad (T'.node k s) / g.rad (T'.node k (T'.pl.tIn k)))
        (Icc (T'.pl.tIn k) t₁) :=
      (hrc.comp_continuousOn hn).div_const _
    exact (hr ts hmemk).mono hsubk
  have hPcont : Continuous fun u : R2 ↦ ContinuousLinearMap.smulRight (innerSL ℝ u) (perp u) :=
    isBoundedBilinearMap_smulRight.continuous.comp
      ((innerSL ℝ).continuous.prodMk Tower.frame2D_facts_aux_perp_continuous)
  have hFrow : ContinuousWithinAt (fun s ↦ fderiv ℝ (T'.pl.uL k s) 0 -
      (T'.conjFactor k s * T'.pl.Omega k s) • ContinuousLinearMap.smulRight
        (innerSL ℝ (Tower.unitVec (T'.pl.xi k s))) (perp (Tower.unitVec (T'.pl.xi k s))))
      (Icc (T.pl.t k) ts) ts :=
    hgradk.sub ((hconjk.mul (hconts k hk1 le_rfl).2.1).smul
      (hPcont.continuousAt.comp_continuousWithinAt huv))
  have hrow :=
    chainR_closed_aux_row hlt _ _
        (2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) * T'.pl.sigmaFlat k)
    hFrow huv (fun s hs v ↦ (hweak s ⟨hs.1.le, hs.2⟩).2.2.2.2.2.2.2.2.2.2 hs.1 v)
  exact ⟨hCond, hLnode, hgrow, hLjets, hLnode0, hLjB, hdTot, fun _ ↦ hH2, fun _ ↦ hH1, fun _ ↦ hrow⟩

section Rows

open PDE
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ ts : ℝ)
  (m : ℕ)

/-- Comparison step of row 9: `|θ| ≤ K park` with `park = N ^ (-1 + β)` and `K ≤ 16 M G` give
`N √(κ / A4) |θ| ≤ M N ^ (β/2) G √(κ Af)`, and `√(κ A4) ≤ G √(κ Af)`. -/
private theorem pdeR_row9_jets_s_pot_3_aux_cmpK {κ : ℝ} (hκ : 0 < κ) {A4 G N β θ Af park K M : ℝ}
    (hA4 : 1 ≤ A4 ∧ A4 ≤ G) (hN : 0 < N) (hAf : 256 * N ^ β ≤ Af) (hAf1 : 1 ≤ Af)
    (hθle : |θ| ≤ K * park) (hpark : park = N ^ (-1 + β)) (hM : 0 ≤ M) (hKMG : K ≤ 16 * M * G) :
    N * Real.sqrt (κ / A4) * |θ| ≤ M * (N ^ (β / 2) * G * Real.sqrt (κ * Af)) ∧
      Real.sqrt (κ * A4) ≤ G * Real.sqrt (κ * Af) := by
  obtain ⟨hA41, hA4G⟩ := hA4
  have hG1 : 1 ≤ G := hA41.trans hA4G
  have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have hsA : 1 ≤ Real.sqrt Af := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hAf1
  constructor
  · have hpark0 : 0 ≤ park := by rw [hpark]; exact Real.rpow_nonneg hN.le _
    have h1 : Real.sqrt (κ / A4) ≤ Real.sqrt κ := Real.sqrt_le_sqrt (div_le_self hκ.le hA41)
    have hNb : Real.sqrt (N ^ β) = N ^ (β / 2) := by cas
    have h2 : 16 * N ^ (β / 2) * Real.sqrt κ ≤ Real.sqrt (κ * Af) := by
      rw [Real.sqrt_mul hκ.le]
      have : Real.sqrt (256 * N ^ β) ≤ Real.sqrt Af := Real.sqrt_le_sqrt hAf
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 256 =
          16 by rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], hNb] at this
      nlinarith [hsk]
    have hNβ : N * park = N ^ β := by
      rw [hpark, show N * N ^ (-1 + β) =
          N ^ (1 : ℝ) * N ^ (-1 + β) by rw [Real.rpow_one], ← Real.rpow_add hN]
      ring_nf
    have hNβ2 : N ^ β = N ^ (β / 2) * N ^ (β / 2) := by rw [← Real.rpow_add hN]; ring_nf
    have hθ' : |θ| ≤ 16 * M * G * park := hθle.trans (mul_le_mul_of_nonneg_right hKMG hpark0)
    calc N * Real.sqrt (κ / A4) * |θ| ≤ N * Real.sqrt κ * (16 * M * G * park) := by gcongr
      _ = M * G * N ^ β * (16 * Real.sqrt κ) := by rw [← hNβ]; ring
      _ = M * (N ^ (β / 2) * G * (16 * N ^ (β / 2) * Real.sqrt κ)) := by rw [hNβ2]; ring
      _ ≤ M * (N ^ (β / 2) * G * Real.sqrt (κ * Af)) := by gcongr
  · have h1 : Real.sqrt (κ * A4) ≤ Real.sqrt (κ * G) := Real.sqrt_le_sqrt (by nlinarith [hκ.le])
    have h2 : Real.sqrt (κ * G) = Real.sqrt κ * Real.sqrt G := Real.sqrt_mul hκ.le G
    have h3 : Real.sqrt G ≤ G := by cas
    have h4 : Real.sqrt κ ≤ Real.sqrt (κ * Af) := by rw [Real.sqrt_mul hκ.le]; nlinarith [hsk]
    calc Real.sqrt (κ * A4) ≤ Real.sqrt κ * Real.sqrt G := h1.trans h2.le
      _ ≤ Real.sqrt (κ * Af) * G := by gcongr
      _ = G * Real.sqrt (κ * Af) := by ring

/-- Gauge bounds for row 9 at layer `m`: `nu · |Theta m| ≤ N m ^ (β/2) gaugeJ Cr m · sigmaFlat m`
and the node rate `σ ≤ gaugeJ Cr m · sigmaFlat m`. -/
theorem pdeR_row9_jets_s_pot_10_aux_gauges {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T' : Tower.TowerData g κc Pr)
    (Cr : ℝ → ℝ) (m : ℕ) (ts : ℝ) (hm1 : 1 ≤ m)
    (R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m ts)) (hKin : T'.IsKinOnRing m ts R)
    (hAmp : Layer.AmpBound (T'.pl.P m) R)
    {Kc' : Layer.S4Const} {Nprev : ℝ}
    (hG : Layer.GaugeHyp κc (T'.pl.P m) (T'.nbg m ts).toBackground Kc' Nprev (Cr (T'.pl.P m).β))
    (hNm : T'.pl.N m = (T'.pl.P m).N) (htIn : T'.pl.tIn m ≤ T'.pl.t m) (htm : T'.pl.t m ≤ ts)
    (hNprev : 0 < T'.pl.N (m - 1)) (hramp : T'.pl.tIn m + (T'.pl.N (m - 1))⁻¹ ≤ T'.pl.t m)
    (hbirth : Real.exp (T'.pl.P m).Λ ≤ T'.pl.growth m (T'.pl.t m))
    (hW3 : 3.2 ≤ T'.pl.psi0 m * ‖T'.pl.xiN m (T'.pl.t m)‖)
    (hG4 : 4 ≤ T'.pl.gaugeJ Cr m) :
    (T'.nbg m ts).nu κc (T'.pl.N m) * |T'.pl.Theta m ts| ≤
        T'.pl.N m ^ ((T'.pl.P m).β / 2) * T'.pl.gaugeJ Cr m * T'.pl.sigmaFlat m ∧
      (T'.nbg m ts).sigma κc ≤ T'.pl.gaugeJ Cr m * T'.pl.sigmaFlat m := by
  have hκ : 0 < κc := hG.kappa.1
  have hNpos : 0 < T'.pl.N m := by rw [hNm]; unfold Layer.LayerParams.N; exact Real.exp_pos _
  have hN1 : 1 ≤ T'.pl.N m := by
    rw [hNm]; exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hβpos : 0 < (T'.pl.P m).β := (T'.pl.P m).β_pos
  have hmne : m ≠ 0 := by omega
  have hrampv : ∀ t', T'.pl.t m ≤ t' → T'.pl.ramp m t' = 1 := by
    intro t' ht'
    change Pr.wb (T'.pl.N (m - 1) * (t' - T'.pl.tIn m)) = 1
    apply Pr.hw.one
    have h1 : (T'.pl.N (m - 1))⁻¹ ≤ t' - T'.pl.tIn m := by linarith
    calc (1 : ℝ) = T'.pl.N (m - 1) * (T'.pl.N (m - 1))⁻¹ := by field_simp
      _ ≤ T'.pl.N (m - 1) * (t' - T'.pl.tIn m) := mul_le_mul_of_nonneg_left h1 hNprev.le
  have hgr := K0h_growth_eq T' m ts R hKin
  have hts_mem : ts ∈ Icc (T'.pl.tIn m) ts := ⟨htIn.trans htm, le_rfl⟩
  obtain ⟨hg0, hg2'⟩ := hAmp ts (show ts ∈ Icc (T'.nbg m ts).tIn (T'.nbg m ts).τ from hts_mem)
  have hparkpos : 0 ≤ (T'.pl.P m).thetaPark := by
    unfold Layer.LayerParams.thetaPark; exact Real.rpow_nonneg (by rw [← hNm]; exact hNpos.le) _
  have hg2 : R.growth ts * (T'.pl.P m).thetaSeed ≤ 64 * (T'.pl.P m).thetaPark := by linarith
  have hseedpos : 0 < (T'.pl.P m).thetaSeed := (T'.pl.P m).thetaSeed_pos
  have hΘfun : ∀ t', T'.pl.Theta m t' =
      Tower.TowerData.sgnAmp * (T'.pl.ramp m t' * (T'.pl.P m).thetaSeed * T'.pl.growth m t') := by
    intro t'; simp [Tower.TowerData.Theta, hmne]
  have hθle : |T'.pl.Theta m ts| ≤ 64 * (T'.pl.P m).thetaPark := by
    rw [hΘfun, hrampv ts htm, (hgr ts hts_mem).1, Tower.TowerData.sgnAmp, abs_mul, abs_neg, abs_one,
        one_mul, one_mul,
      abs_of_nonneg (mul_nonneg hseedpos.le hg0)]
    calc (T'.pl.P m).thetaSeed * R.growth ts = R.growth ts * (T'.pl.P m).thetaSeed := by ring
      _ ≤ 64 * (T'.pl.P m).thetaPark := hg2
  have hmb : ((T'.pl.P m).m0 : ℝ) + (T'.pl.P m).β ≠ 0 := by positivity
  have hexpΛ : Real.exp (T'.pl.P m).Λ = T'.pl.N m ^ (((T'.pl.P m).m0 : ℝ) + (T'.pl.P m).β) := by
    rw [hNm]; unfold Layer.LayerParams.N
    rw [← Real.exp_mul]; congr 1; field_simp
  have hseedexp : (T'.pl.P m).thetaSeed * Real.exp (T'.pl.P m).Λ =
      T'.pl.N m ^ (-1 + (T'.pl.P m).β) := by
    rw [hexpΛ]
    unfold Layer.LayerParams.thetaSeed
    rw [← hNm, ← Real.rpow_add hNpos]; congr 1; ring
  have hseedG : T'.pl.N m ^ (-1 + (T'.pl.P m).β) ≤
      (T'.pl.P m).thetaSeed * T'.pl.growth m (T'.pl.t m) := by
    nlinarith
  have hgm0 : 0 ≤ T'.pl.growth m (T'.pl.t m) := (Real.exp_pos _).le.trans hbirth
  have hΘm : T'.pl.N m ^ (-1 + (T'.pl.P m).β) ≤ |T'.pl.Theta m (T'.pl.t m)| := by
    rw [hΘfun, hrampv _ le_rfl, one_mul, Tower.TowerData.sgnAmp, abs_mul, abs_neg, abs_one, one_mul,
      abs_of_nonneg (mul_nonneg hseedpos.le hgm0)]
    exact hseedG
  have hAflat1 : T'.pl.N m ^ (T'.pl.P m).β * ‖T'.pl.xiN m (T'.pl.t m)‖ ≤ T'.pl.Aflat m := by
    change _ ≤ |T'.pl.Theta m (T'.pl.t m)| * ‖T'.pl.N m • T'.pl.xiN m (T'.pl.t m)‖
    rw [norm_smul, Real.norm_of_nonneg hNpos.le]
    have e1 : T'.pl.N m ^ (-1 + (T'.pl.P m).β) * T'.pl.N m = T'.pl.N m ^ (T'.pl.P m).β := by
      rw [mul_comm, ← Real.rpow_one_add' hNpos.le (by linarith)]; congr 1; ring
    calc T'.pl.N m ^ (T'.pl.P m).β * ‖T'.pl.xiN m (T'.pl.t m)‖
        = T'.pl.N m ^ (-1 + (T'.pl.P m).β) * (T'.pl.N m * ‖T'.pl.xiN m (T'.pl.t m)‖) := by
          rw [← e1]; ring
      _ ≤ |T'.pl.Theta m (T'.pl.t m)| * (T'.pl.N m * ‖T'.pl.xiN m (T'.pl.t m)‖) :=
          mul_le_mul_of_nonneg_right hΘm (by positivity)
  have hψle : T'.pl.psi0 m ≤ 0.01 := by unfold Tower.TowerData.psi0; exact hG.psi0_le
  have hψpos : 0 < T'.pl.psi0 m := by unfold Tower.TowerData.psi0; exact hG.psi0_pos
  have hAf : 256 * T'.pl.N m ^ (T'.pl.P m).β ≤ T'.pl.Aflat m := by
    nlinarith [Real.rpow_nonneg hNpos.le (T'.pl.P m).β, hAflat1]
  have hAf1 : 1 ≤ T'.pl.Aflat m := by
    have : 1 ≤ T'.pl.N m ^ (T'.pl.P m).β := Real.one_le_rpow hN1 hβpos.le
    nlinarith
  have hgauge : (T'.pl.P m).gauge (Cr (T'.pl.P m).β) = T'.pl.gaugeJ Cr m := by
    unfold Layer.LayerParams.gauge Tower.TowerData.gaugeJ; rw [hNm]
  have hA4 : 1 ≤ (T'.nbg m ts).Aflat ∧ (T'.nbg m ts).Aflat ≤ T'.pl.gaugeJ Cr m := by
    rw [← hgauge]; exact hG.Aflat
  obtain ⟨hc1, hc2⟩ := pdeR_row9_jets_s_pot_3_aux_cmpK (θ := T'.pl.Theta m ts) (K := 64)
      (M := 1) hκ hA4 hNpos hAf hAf1 hθle
    (by rw [hNm]; rfl : (T'.pl.P m).thetaPark = T'.pl.N m ^ (-1 + (T'.pl.P m).β)) zero_le_one
    (by have := hG4; rw [← hgauge] at this; linarith)
  rw [one_mul] at hc1
  constructor
  · unfold Layer.Background.nu Tower.TowerData.sigmaFlat; exact hc1
  · unfold Layer.Background.sigma Tower.TowerData.sigmaFlat; exact hc2

/-- Row 9: when `En ≤ Cg` on gauges and `psi0 m ‖xiN m (t m)‖ ≥ 3.2`, layer `m` satisfies the site
jet bounds `SiteJetBoundsRing` with errors `epsJRing Cε` at time `s`. -/
theorem row9_jets_at
    (hR1 : R1primeRowRing g κc Pr K hK χ₀ hχ Cr Cε Nrow)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hreg : T'.RunRegular k t₁)
    (m : ℕ) (s : ℝ) (hm1 : 1 ≤ m) (hmk : m ≤ k + 1) (hst₁ : s ≤ t₁)
    (hst : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr m s)
    (hsz : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr m s)
    (hnode : T'.LnodeGrow En m (T'.pl.tIn m) s)
    (hNrow : Nrow (T'.pl.P m).β ≤ T'.pl.N m) (hNprev : 0 < T'.pl.N (m - 1))
    (hCr1 : 1 ≤ Cr (T'.pl.P m).β)
    (hlog4 : 4 ≤ Real.log (T'.pl.N m))
    (Cg : ℝ → ℝ) (hCrCg : ∀ β, Cr β ≤ Cg β) (hhalf : T'.gaugeL En m ≤ T'.gaugeL Cg m)
    (hslack : T'.gaugeL Cg m ≤ T'.pl.N m ^ ((T'.pl.P m).β / 4))
    (hramp : T'.pl.tIn m + (T'.pl.N (m - 1))⁻¹ ≤ T'.pl.t m) (htm : T'.pl.t m ≤ s)
    (hL : T'.LandedR m)
    (hins1 : T'.node (m + 1) s = T'.xc s)
    (hcore : ∀ u ∈ Icc (T'.pl.tIn m) s, HasFDerivAt T'.GamBar (0 : R2 →L[ℝ] ℝ) (T'.xc u))
    (hins : T'.node m (T'.pl.tIn m) = T'.xc (T'.pl.tIn m))
    (hOm : |T'.pl.Omega m s| ≤ 3.3 * T'.pl.sigmaFlat m)
    (hbirth : Real.exp (T'.pl.P m).Λ ≤ T'.pl.growth m (T'.pl.t m))
    (hW3 : 3.2 ≤ T'.pl.psi0 m * ‖T'.pl.xiN m (T'.pl.t m)‖) :
    SiteJetBoundsRing T' (T'.epsJRing Cε) m s := by
  have hβpos : 0 < (T'.pl.P m).β := (T'.pl.P m).β_pos
  have hβle : (T'.pl.P m).β ≤ 1 / 80 := (T'.pl.P m).β_le
  have hm0 : m ≠ 0 := by omega
  have hNm : T'.pl.N m = (T'.pl.P m).N := by simp [Tower.TowerData.N, hm0]
  have hNpos : 0 < T'.pl.N m := by rw [hNm]; unfold Layer.LayerParams.N; exact Real.exp_pos _
  obtain ⟨R, hKin, hAmp, Kc', hRH, hGl, hDress⟩ :
      ∃ R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m s), T'.IsKinOnRing m s R ∧
      Layer.AmpBound (T'.pl.P m) R ∧
        ∃ Kc' : Layer.S4Const, Layer.RecipeHyp (T'.pl.P m) R Kc' (T'.pl.N (m - 1))
          (Cr (T'.pl.P m).β) ∧
          Layer.S4GlobalHypRing (T'.nbg m s) (T'.pl.P m) Kc' ∧ ∃ ε : ℝ, ε ≤ 1e-5 ∧
          Layer.DressHyp R ε := hst
  have hsz' : T'.StageSizesAtRing K hK χ₀ hχ Cr m s := hsz
  have hN1 : 1 ≤ T'.pl.N m := by
    rw [hNm]; exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hRH.gauge.N_ge
  have htInm : T'.pl.tIn m ≤ T'.pl.t m :=
    le_trans (by have := inv_nonneg.mpr hNprev.le; linarith) hramp
  have hramp' : T'.pl.tIn m + (T'.pl.N (m - 1))⁻¹ ≤ s := hramp.trans htm
  have htIn : T'.pl.tIn m ≤ s := htInm.trans htm
  have hconj : Real.exp ((T'.nbg m s).imu s) = T'.conjFactor m s :=
    (conjFactor_eq_exp_imu K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg m hmk s
      ⟨htIn, hst₁⟩ s ⟨htIn, le_rfl⟩).symm
  have hsI : s ∈ Icc (T'.pl.tIn m) s := ⟨htIn, le_rfl⟩
  have hκ : 0 < κc := hRH.gauge.kappa.1
  obtain ⟨R', hKin', -, -, -, -, hθ', hω', hu', -⟩ := hsz'
  have hcong := layerR_congr_of_isKinOnRing K T' m s (T'.pl.N (m - 1)) χ₀ R R' hKin hKin'
  have hθ : ∀ x, T'.pl.θL m s x =
      Layer.gamLayer Pr (T'.pl.P m) R (T'.pl.N (m - 1)) s (x - T'.nodeRel m s) := fun x ↦ by
    rw [hθ' s hsI x, ← (hcong s hsI (x - T'.nodeRel m s)).1]
  have hu : ∀ x, T'.pl.uL m s x =
      Layer.vLayer K Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀ s (x - T'.nodeRel m s) := fun x ↦ by
    rw [hu' s hsI x, ← (hcong s hsI (x - T'.nodeRel m s)).2.2.1]
  have hω : ∀ x, T'.pl.omL m s x =
      Layer.omegaLayerR Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀ s (x - T'.nodeRel m s) := fun x ↦ by
    rw [hω' s hsI x, ← (hcong s hsI (x - T'.nodeRel m s)).2.1]
  have hβ' : T'.betaL m = (T'.pl.P m).β := rfl
  have hg0 : 0 ≤ T'.gaugeL En m := by
    unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge
    exact Real.rpow_nonneg (Real.log_nonneg
        (le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hRH.gauge.N_ge)) _
  have hpow : ∀ a : ℝ, 0 ≤ T'.pl.N m ^ a := fun a ↦ Real.rpow_nonneg hNpos.le _
  have hnodeRel : ‖T'.nodeRel m s‖ ≤ T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by
    have hd := hnode.dist s hsI
    rw [hβ'] at hd
    calc ‖T'.nodeRel m s‖ ≤ T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL En m := hd
      _ ≤ T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.pl.N m ^ ((T'.pl.P m).β / 4) :=
          mul_le_mul_of_nonneg_left (hhalf.trans hslack) (hpow _)
      _ = T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by rw [← Real.rpow_add hNpos]; ring_nf
  have hG4 : 4 ≤ T'.pl.gaugeJ Cr m := by
    have hgJ : T'.pl.gaugeJ Cr m = Real.log (T'.pl.N m) ^ Cr (T'.pl.P m).β := by rfl
    rw [hgJ]
    calc (4 : ℝ) ≤ Real.log (T'.pl.N m) := hlog4
      _ = Real.log (T'.pl.N m) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.log (T'.pl.N m) ^ Cr (T'.pl.P m).β :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hCr1
  obtain ⟨hνΘ, hσg⟩ := pdeR_row9_jets_s_pot_10_aux_gauges T' Cr m s hm1 R hKin hAmp hRH.gauge hNm
      htInm htm hNprev hramp hbirth hW3 hG4
  have hmono : ∀ {a x : ℝ}, x ≤ T'.pl.N m ^ a * T'.gaugeL En m → 0 ≤ T'.pl.N m ^ a →
      x ≤ T'.pl.N m ^ a * T'.gaugeL Cg m :=
    fun h ha ↦ h.trans (mul_le_mul_of_nonneg_left hhalf ha)
  have hmonoσ : ∀ {a x : ℝ}, x ≤ T'.pl.sigmaFlat m * T'.pl.N m ^ a * T'.gaugeL En m →
      x ≤ T'.pl.sigmaFlat m * T'.pl.N m ^ a * T'.gaugeL Cg m :=
    fun h ↦ h.trans (mul_le_mul_of_nonneg_left hhalf (mul_nonneg (Real.sqrt_nonneg _) (hpow _)))
  have hsepV : T'.sepVec m s = -T'.nodeRel m s := by
    unfold Tower.TowerData.sepVec Tower.TowerData.nodeRel; rw [hins1]; abel
  have hLn : T'.Lnode Cg m s s :=
    { vel := fun htm' u hu ↦ by
        have hus : u = s := le_antisymm hu.2 hu.1
        rw [hus]
        exact hmonoσ (hnode.vel hL htm' s hsI)
      vel_normal := fun htm' u hu ↦ by
        have hus : u = s := le_antisymm hu.2 hu.1
        rw [hus]
        exact hmonoσ (hnode.vel_normal hL htm' s hsI)
      vel_normal_fine := fun htm' u hu ↦ by
        have hus : u = s := le_antisymm hu.2 hu.1
        rw [hus]
        exact hmonoσ (hnode.vel_normal_fine hL htm' s hsI)
      sep_normal := fun u hu _ ↦ by
        have hus : u = s := le_antisymm hu.2 hu.1
        rw [hus]
        have hph := hnode.phase htm s hsI
        rw [hβ'] at hph ⊢
        have hNp : T'.Nprime m s * |T'.sepPerp m s| =
            |inner ℝ (T'.pl.xi m s) (T'.nodeRel m s)| := by
          unfold Tower.TowerData.sepPerp Tower.TowerData.xiHat Tower.TowerData.Nprime
          rw [hsepV, inner_neg_right, abs_neg, real_inner_smul_left, abs_mul, abs_inv,
              abs_of_nonneg (norm_nonneg _)]
          by_cases h0 : ‖T'.pl.xi m s‖ = 0
          · have : T'.pl.xi m s = 0 := norm_eq_zero.1 h0
            simp [this]
          · field_simp
        rw [hNp]
        refine (hph.trans ?_)
        have h1 : T'.pl.N m ^ (-1 + (T'.pl.P m).β) ≤ T'.pl.N m ^ (-1 + 3 / 2 * (T'.pl.P m).β) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        exact (mul_le_mul_of_nonneg_right h1 hg0).trans (mul_le_mul_of_nonneg_left hhalf (hpow _))
      sep := fun u hu _ ↦ by
        have hus : u = s := le_antisymm hu.2 hu.1
        rw [hus]
        rw [hsepV, norm_neg, hβ']
        have hd := hnode.dist s hsI
        rw [hβ'] at hd
        exact hmono hd (hpow _)
      dist := fun u hu ↦ by
        have hus : u = s := le_antisymm hu.2 hu.1
        rw [hus]
        have hd := hnode.dist s hsI
        exact hmono hd (hpow _) }
  exact hR1 T' Cg m s s R Kc' hm1 hβpos hβle hNrow hNprev hCrCg hslack hsI hramp' hKin
      hRH hGl hAmp hsz
    hDress hcore hins hnodeRel hconj hθ hu hω htm hOm hνΘ hσg hLn

/-- For a smooth function, `cnorm n g ≤ M` gives `‖D^n g x‖ ≤ 2^n M` at every point. -/
theorem chainR_pde_layer_aux_stJ_s_for_2_aux_bridge (n : ℕ) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (M : ℝ) (hM : 0 ≤ M)
    (hb : Analysis.cnorm n g ≤ ENNReal.ofReal M) (x : R2) : ‖iteratedFDeriv ℝ n g x‖ ≤ 2 ^ n * M :=
  pdeR_row12_Ljets_s_pr_1_aux_bridge_local isOpen_univ n (hg.of_le (mod_cast le_top)).contDiffOn hM
    ((Analysis.cnormOn_univ n g).trans_le hb) x (mem_univ x)

/-- Translating a compactly supported `C^j` function keeps its `C^j` norm finite and does not
increase `cn j`. -/
theorem chainR_pde_layer_aux_stJ_s_for_2_aux_cn_shift (a : R2) (h : R2 → ℝ) (j : ℕ)
    (hh : ContDiff ℝ j h)
    (hc : HasCompactSupport h) :
    Analysis.cnorm j (fun y ↦ h (a + y)) ≠ ⊤ ∧ Analysis.cn j (fun y ↦ h (a + y)) ≤
      Analysis.cn j h := by
  have hle : Analysis.cnorm j (fun y ↦ h (a + y)) ≤ Analysis.cnorm j h := by
    unfold Analysis.cnorm
    refine iSup₂_le fun w hw ↦ iSup_le fun x ↦ ?_
    rw [Layer.iteratedPartialDeriv_comp_const_add]
    exact le_iSup₂_of_le w hw (le_iSup_of_le (a + x) le_rfl)
  have htop : Analysis.cnorm j h ≠ ⊤ := (Analysis.cnorm_lt_top hh hc).ne
  refine ⟨ne_top_of_le_ne_top htop hle, ?_⟩
  unfold Analysis.cn
  exact ENNReal.toReal_mono htop hle

/-- A partial derivative of a smooth compactly supported function is smooth and compactly supported,
with `cn j (∂ f) ≤ cn (j + 1) f`. -/
theorem chainR_pde_layer_aux_stJ_s_for_2_aux_cn_pd (k : Fin 2) (f : R2 → ℝ) (j : ℕ)
    (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (∂[k] f) ∧ HasCompactSupport (∂[k] f) ∧
      Analysis.cnorm j (∂[k] f) ≠ ⊤ ∧ Analysis.cn j (∂[k] f) ≤ Analysis.cn (j + 1) f := by
  have hpd : ∂[k] f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ)) := rfl
  have hsm : ContDiff ℝ ∞ (∂[k] f) := by
    rw [hpd]; exact (hf.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const
  have hcs : HasCompactSupport (∂[k] f) := by
    rw [hpd]; exact hc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single k (1 : ℝ))
  have htop : Analysis.cnorm j (∂[k] f) ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hsm.of_le (by exact_mod_cast le_top)) hcs).ne
  have htop1 : Analysis.cnorm (j + 1) f ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hf.of_le (by exact_mod_cast le_top)) hc).ne
  refine ⟨hsm, hcs, htop, ?_⟩
  refine Analysis.cn_le_of_forall_le (Analysis.cn_nonneg _ _) fun w hw x ↦ ?_
  have heq : iteratedPartialDeriv w (∂[k] f) = iteratedPartialDeriv (w ++ [k]) f := by
    rw [Analysis.iterPartial_append]; rfl
  rw [heq]
  exact Analysis.abs_iterPartial_le_cn htop1 _ (by simp [hw]) x

end Rows
end Tower
end EulerBlowup.Ring
