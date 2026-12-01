/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Evolution.Parity
import Mathlib.Analysis.Calculus.ContDiff.WithLp

public import BoussinesqBlowup.Original.StageStep.NextStage.StageHyps
import CAS.CEGA
import BoussinesqBlowup.Original.Lit.PotentialTheory

/-!
# Well formedness passes up the tower

`wf_step` shows that well formedness passes up the tower: if the background of layer `i` is well
formed and layer `i` is realised by a recipe with the stage hypotheses, the background of the next
layer is well formed. On the way, the vorticity of a layer under the stage hypotheses has compact
support (`wf_step_aux_omega_compact`), and curl and divergence are additive
(`wf_base_aux_curl_div_add`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- Curl and divergence are additive. -/
theorem wf_base_aux_curl_div_add (f g : R2 → R2) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : R2) :
    curl2 (fun y ↦ f y + g y) x = curl2 f x + curl2 g x ∧ div2 (fun y ↦ f y + g y) x =
      div2 f x + div2 g x := by
  have hfi : ∀ i : Fin 2, Differentiable ℝ (fun y ↦ (f y) i) := fun i y ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp y (hf y)
  have hgi : ∀ i : Fin 2, Differentiable ℝ (fun y ↦ (g y) i) := fun i y ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp y (hg y)
  have hpd : ∀ i j : Fin 2, pd j (fun y ↦ (f y + g y) i) x = pd j (fun y ↦ (f y) i) x +
      pd j (fun y ↦ (g y) i) x := by
    intro i j
    change fderiv ℝ (fun y ↦ (f y + g y) i) x (e j) = _
    rw [show (fun y ↦ (f y + g y) i) = (fun y ↦ (f y) i) + fun y ↦ (g y) i from by funext y; simp,
      fderiv_add (hfi i x) (hgi i x)]
    rfl
  unfold curl2 div2
  rw [hpd 1 0, hpd 0 1, hpd 0 0, hpd 1 1]
  constructor <;> ring

/-- Under the stage hypotheses the vorticity of a layer has compact support. -/
private theorem wf_step_aux_omega_compact (Pr : Profiles) (p : LayerParams) {κ : ℝ} {M : ℕ}
    {B : Background}
    (R : RecipeKin κ M B)
    (K : S4Const) (Nprev : ℝ) (hH : S4Hyp R p K) :
    ∀ t ∈ Icc B.tIn B.τ, HasCompactSupport (Layer.omegaLayer Pr p R Nprev t) := by
  intro t ht
  obtain ⟨hj, hseed⟩ := Layer.layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht
  set Kc : Set R2 := Metric.closedBall (0 : R2) (p.gammaStar * p.ell) ∪ tsupport Pr.χc
  have hKcomp : IsCompact Kc := (isCompact_closedBall _ _).union Pr.hχc.compact
  have hzero : ∀ x, x ∉ Kc → Layer.omegaLayer Pr p R Nprev t x = 0 := by
    intro x hx
    have hx1 : x ∉ seedSupp Pr p R t :=
      fun h ↦ hx (Or.inl (Metric.ball_subset_closedBall (hseed h)))
    have hx2 : x ∉ tsupport Pr.χc := fun h ↦ hx (Or.inr h)
    have hpieces : Layer.omegaPieces Pr p R Nprev t x = 0 := by
      unfold Layer.omegaPieces
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0; simp [Layer.piece, Layer.pieceFam, Pres2.realOm, Pres2.zero, Analysis.Pres.zero]
      · unfold Pres2.realOm
        refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
        have hg : (Layer.piece Pr p R Nprev j).om.g l q t x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hx1 ((hj j hpos l q).2.1 h)
        rw [hg, zero_mul]
    unfold Layer.omegaLayer
    rw [hpieces, image_eq_zero_of_notMem_tsupport hx2, mul_zero, add_zero]
  exact IsCompact.of_isClosed_subset hKcomp (isClosed_tsupport _)
    (closure_minimal (fun x hx ↦ by_contra fun h' ↦ hx (hzero x h')) (hKcomp.isClosed))

/-- Well formedness passes up the tower: if the background of layer `i` is well formed and layer `i`
is realised by a recipe with the stage hypotheses, the background of layer `i + 1` is well formed.
-/
theorem wf_step {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (T' : TowerData κ Pr) (i : ℕ)
    (τ : ℝ) (hτ : T'.tIn (i + 1) < τ) (hmono : T'.tIn i ≤ T'.tIn (i + 1))
    (hwf : (T'.bg i τ).WellFormed) (R : RecipeKin κ (T'.P i).M (T'.bg i τ)) (K : S4Const)
    (hS4 : S4Hyp R (T'.P i) K)
    (hG : GaugeHyp κ (T'.P i) (T'.bg i τ) K (T'.N (i - 1)) (Cg (T'.P i).β))
    (hamp : Layer.AmpBound (T'.P i) R)
    (hreal : ∀ t' ∈ Icc (T'.tIn i) τ, ∀ x,
      T'.θL i t' x = Layer.thetaLayer Pr (T'.P i) R (T'.N (i - 1)) t' x ∧
      T'.omL i t' x = Layer.omegaLayer Pr (T'.P i) R (T'.N (i - 1)) t' x ∧
      T'.uL i t' x = Layer.uLayer Pr (T'.P i) R (T'.N (i - 1)) t' x)
    (hNu : Layer.NthrUniform Pr (T'.P i).β (Cg (T'.P i).β) ≤ (T'.P i).N) :
    (T'.bg (i + 1) τ).WellFormed := by
  have hP := Lit.potential_theory_R2
  obtain ⟨-, hθs, hωs, hus⟩ :=
    Layer.nthrUniform_spec Pr (T'.P i).β (Cg (T'.P i).β) (T'.P i) rfl hNu R K
        (T'.N (i - 1)) hG hS4 hamp
  have hpar := BoussinesqBlowup.Evolution.layer_parity Pr (T'.P i) R K (T'.N (i - 1)) hS4
  have hωc : ∀ t ∈ Icc (T'.tIn i) τ,
      ContDiff ℝ ∞ (Layer.omegaLayer Pr (T'.P i) R (T'.N (i - 1)) t) := by
    intro t ht
    have hsl : ContDiff ℝ ∞ (fun x ↦ if (T'.bg i τ).tIn ≤
        t then Layer.omegaLayer Pr (T'.P i) R (T'.N (i - 1)) t x else 0) :=
      contDiff_time_slice (g := fun t x ↦ if (T'.bg i τ).tIn ≤
        t then Layer.omegaLayer Pr (T'.P i) R (T'.N (i - 1)) t x else 0)
        (S := Iic τ) hωs (t := t) ht.2
    have e : (fun x ↦ if (T'.bg i τ).tIn ≤
        t then Layer.omegaLayer Pr (T'.P i) R (T'.N (i - 1)) t x else 0) =
        Layer.omegaLayer Pr (T'.P i) R (T'.N (i - 1)) t := by
      funext x; exact ite_eq_left ht.1
    rw [e] at hsl
    exact hsl
  have hωK : ∀ t ∈ Icc (T'.tIn i) τ,
      HasCompactSupport (Layer.omegaLayer Pr (T'.P i) R (T'.N (i - 1)) t) :=
    wf_step_aux_omega_compact Pr (T'.P i) R K (T'.N (i - 1)) hS4
  have huc : ∀ t ∈ Icc (T'.tIn i) τ, ContDiff ℝ ∞ (Layer.uLayer Pr (T'.P i) R (T'.N (i - 1)) t) :=
    fun t ht ↦
    biotSavart_contDiff hP _ (hωc t ht) (hωK t ht)
  have hUc : ∀ t ∈ Icc (T'.tIn i) τ, ContDiff ℝ ∞ ((T'.bg i τ).U t) := by
    intro t ht
    rw [contDiff_euclidean]
    intro q
    have h := hwf.smoothU
    have hq : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (T'.bg i τ).U z.1 z.2 q)
        (Icc (T'.bg i τ).tIn (T'.bg i τ).τ ×ˢ univ) := by
      fun_prop
    exact contDiff_time_slice (g := fun t x ↦ (T'.bg i τ).U t x q) hq ⟨ht.1, ht.2⟩
  have EU : ∀ t x, (T'.bg (i + 1) τ).U t x = (T'.bg i τ).U t x + T'.uL i (min t τ) x := by
    intro t x
    change T'.Ult (i + 1) (min t τ) x = T'.Ult i (min t τ) x + T'.uL i (min t τ) x
    unfold TowerData.Ult; rw [Finset.sum_range_succ]; abel
  have ETh : ∀ t x, (T'.bg (i + 1) τ).Th t x = (T'.bg i τ).Th t x + T'.θL i (min t τ) x := by
    intro t x
    change T'.Thlt (i + 1) (min t τ) x = T'.Thlt i (min t τ) x + T'.θL i (min t τ) x
    unfold TowerData.Thlt; rw [Finset.sum_range_succ]
  have EOm : ∀ t x, (T'.bg (i + 1) τ).Om t x = (T'.bg i τ).Om t x + T'.omL i (min t τ) x := by
    intro t x
    change T'.Omlt (i + 1) (min t τ) x = T'.Omlt i (min t τ) x + T'.omL i (min t τ) x
    unfold TowerData.Omlt; rw [Finset.sum_range_succ]; ring
  have hsubI : Icc (T'.tIn (i + 1)) τ ⊆ Icc (T'.tIn i) τ := Icc_subset_Icc_left hmono
  have hsubP : Icc (T'.tIn (i + 1)) τ ×ˢ (univ : Set R2) ⊆
      Icc (T'.bg i τ).tIn (T'.bg i τ).τ ×ˢ univ :=
    prod_mono hsubI subset_rfl
  have hsubQ : Icc (T'.tIn (i + 1)) τ ×ˢ (univ : Set R2) ⊆ Iic (T'.bg i τ).τ ×ˢ univ :=
    prod_mono (fun t ht ↦ ht.2) subset_rfl
  refine ⟨hτ, ?_, ?_, hwf.smoothψ.mono hsubI, ?_, ?_, ?_, ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (T'.bg i τ).U z.1 z.2)
        (Icc (T'.tIn (i + 1)) τ ×ˢ univ) :=
      hwf.smoothU.mono hsubP
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Layer.uLayer Pr (T'.P i) R (T'.N (i - 1)) z.1 z.2)
        (Icc (T'.tIn (i + 1)) τ ×ˢ univ) := by
      rw [contDiffOn_euclidean]
      intro q
      refine ((hus q).mono hsubQ).congr (fun z hz ↦ ?_)
      have hz1 : (T'.bg i τ).tIn ≤ z.1 := hmono.trans (mem_prod.mp hz).1.1
      simp only [ite_eq_left hz1]
    refine (h1.add h2).congr (fun z hz ↦ ?_)
    have hz' := (mem_prod.mp hz).1
    change (T'.bg (i + 1) τ).U z.1 z.2 = (T'.bg i τ).U z.1 z.2 +
        Layer.uLayer Pr (T'.P i) R (T'.N (i - 1)) z.1 z.2
    rw [EU, min_eq_left hz'.2, (hreal z.1 ⟨hmono.trans hz'.1, hz'.2⟩ z.2).2.2]
  · have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (T'.bg i τ).Th z.1 z.2)
        (Icc (T'.tIn (i + 1)) τ ×ˢ univ) :=
      hwf.smoothTh.mono hsubP
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        Layer.thetaLayer Pr (T'.P i) R (T'.N (i - 1)) z.1 z.2)
        (Icc (T'.tIn (i + 1)) τ ×ˢ univ) := by
      refine (hθs.mono hsubQ).congr (fun z hz ↦ ?_)
      have hz1 : (T'.bg i τ).tIn ≤ z.1 := hmono.trans (mem_prod.mp hz).1.1
      simp only [ite_eq_left hz1]
    refine (h1.add h2).congr (fun z hz ↦ ?_)
    have hz' := (mem_prod.mp hz).1
    change (T'.bg (i + 1) τ).Th z.1 z.2 = (T'.bg i τ).Th z.1 z.2 +
        Layer.thetaLayer Pr (T'.P i) R (T'.N (i - 1)) z.1 z.2
    rw [ETh, min_eq_left hz'.2, (hreal z.1 ⟨hmono.trans hz'.1, hz'.2⟩ z.2).1]
  · intro t ht x
    have ht' : t ∈ Icc (T'.tIn i) τ := hsubI ht
    rw [EU, EU, min_eq_left (show t ≤ τ from ht.2), hwf.oddU t ht' x, (hreal t ht' (-x)).2.2,
        (hreal t ht' x).2.2, (hpar t ht').2.2 x]
    abel
  · intro t ht x
    have ht' : t ∈ Icc (T'.tIn i) τ := hsubI ht
    rw [ETh, ETh, min_eq_left (show t ≤ τ from ht.2), hwf.oddTh t ht' x, (hreal t ht' (-x)).1,
        (hreal t ht' x).1, (hpar t ht').1 x]
    ring
  · intro t ht x
    have ht' : t ∈ Icc (T'.tIn i) τ := hsubI ht
    have hUfun : (T'.bg (i + 1) τ).U t = fun y ↦
        (T'.bg i τ).U t y + Layer.uLayer Pr (T'.P i) R (T'.N (i - 1)) t y := by
      grind
    have hdU : Differentiable ℝ ((T'.bg i τ).U t) := (hUc t ht').differentiable (by simp)
    have hdu : Differentiable ℝ (Layer.uLayer Pr (T'.P i) R (T'.N (i - 1)) t) :=
      (huc t ht').differentiable (by simp)
    rw [EOm, min_eq_left (show t ≤ τ from ht.2), (hreal t ht' x).2.1, hUfun,
        (wf_base_aux_curl_div_add _ _ hdU hdu x).1, ← hwf.Om_eq t ht' x]
    congr 1
    exact (biotSavart_curl hP _ (hωc t ht') (hωK t ht') x).symm
  · intro t ht x
    have ht' : t ∈ Icc (T'.tIn i) τ := hsubI ht
    have hUfun : (T'.bg (i + 1) τ).U t = fun y ↦
        (T'.bg i τ).U t y + Layer.uLayer Pr (T'.P i) R (T'.N (i - 1)) t y := by
      grind
    have hdU : Differentiable ℝ ((T'.bg i τ).U t) := (hUc t ht').differentiable (by simp)
    have hdu : Differentiable ℝ (Layer.uLayer Pr (T'.P i) R (T'.N (i - 1)) t) :=
      (huc t ht').differentiable (by simp)
    rw [hUfun, (wf_base_aux_curl_div_add _ _ hdU hdu x).2, hwf.divFree t ht' x, zero_add]
    exact biotSavart_div hP _ (hωc t ht') (hωK t ht') x

end Tower
end BoussinesqBlowup
