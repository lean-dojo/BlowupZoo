/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import PDE.FDeriv.PartialDeriv.WithinExtension

public import BoussinesqBlowup.Layer.TimeRates.NodesA.Amplitudes

/-!
# Node rows: time derivatives of jets at the origin

The force of a layer must be smooth in time as well as in space, and the site readouts need the
time derivatives of the layer's jets at the origin, the node. Node rows gain powers when the jets
vanish to some order (`nodeRows_vanish`, `nodeRows_vanish_parity`, `nodeRows_gain`). For the layer
itself this gives the node rows of Taylor polynomials (`nodeRows_taylorFam`), of the phase gradient
and of `1/|∇X|²` at the node (`nodeRows_dX_recipe_split`, `nodeRows_gradSqInv_recipe_split`,
`nodeRows_dX_node_split`), of the background Taylor parts (`nodeRows_bgSplit`) and of the error
terms of the pieces (`nodeRowsFt_*`). These feed the time derivatives of the force in the chapter
"A force that stays smooth".

The calculus of node rows is in `BoussinesqBlowup.Layer.TimeRates.NodesA.Calculus`, and the node
rows of the amplitudes `parA` and of the operations on presentations are in
`BoussinesqBlowup.Layer.TimeRates.NodesA.Amplitudes`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- A spatial partial derivative of a jointly smooth function on `[a, b] × ℝ²` is jointly smooth. -/
private theorem nodeRows_taylorFam_aux_pd_univ {a b : ℝ} (hab : a < b) {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc a b ×ˢ univ)) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∂[i] (g z.1) z.2) (Icc a b ×ˢ univ) :=
  contDiffOn_partialDeriv_slice hab isOpen_univ hg i

/-- Node rows of the Taylor polynomial of degree `M` of a jointly smooth `h`, from `C^k` bounds on
the ball of radius 2 of its time derivatives. -/
private theorem nodeRows_taylorFam {a b : ℝ} (hab : a < b) {h : ℝ → R2 → ℝ}
    (hh : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ h z.1 z.2) (Icc a b ×ˢ univ)) (M : ℕ) {jm : ℕ}
    {B : ℕ → ℕ → ℝ}
    (hB0 : ∀ j k, 0 ≤ B j k)
    (hb : ∀ i ≤ jm, ∀ t ∈ Icc a b, ∀ k ≤ M,
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦
        iteratedDerivWithin i (fun s ↦ h s x) (Icc a b) t) ≤
        ENNReal.ofReal (B i k))
    (mt : ℕ) : NodeTimeRows (Icc a b) (fun t x ↦ Analysis.taylorTrunc M (h t) x) jm mt
      (fun j m _ ↦ B j m) := by
  have hU := uniqueDiffOn_Icc hab
  have hfam : (fun t x ↦ Analysis.taylorTrunc M (h t) x) = fun t x ↦
      Analysis.Poly.eval (Analysis.jet M (h t)) x := by
    funext t x; rw [Analysis.D3_1_eval_jet]
  rw [hfam]
  have hh1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ h z.1 z.2) (Icc a b ×ˢ Metric.ball 0 1) :=
    hh.mono (Set.prod_mono le_rfl (subset_univ _))
  have hcoord : ∀ ij : Analysis.Idx M,
      ContDiffOn ℝ ∞ (fun t ↦ Analysis.jet M (h t) ij) (Icc a b) := by
    intro ij
    change ContDiffOn ℝ ∞ (fun t ↦
        iteratedPartialDeriv (List.replicate ij.val.1 (0 : Fin 2) ++
          List.replicate ij.val.2 (1 : Fin 2)) (h t) 0) (Icc a b)
    exact nodeRows_smooth_aux_node hab one_pos hh1 _
  have hXt : ContDiffOn ℝ ∞ (fun t ↦ Analysis.jet M (h t)) (Icc a b) := contDiffOn_pi.2 hcoord
  refine nodeRows_poly hab (fun t ↦ Analysis.jet M (h t)) hXt (A := fun j m _ ↦ B j m)
      (fun j m _ ↦ hB0 j m) ?_ mt
  intro j' hj' t ht ij
  set w₀ : List (Fin 2) := List.replicate ij.val.1 (0 : Fin 2) ++
      List.replicate ij.val.2 (1 : Fin 2) with hw₀
  have hlen : w₀.length = (ij.val.1 : ℕ) + (ij.val.2 : ℕ) := by simp [hw₀]
  have hproj : iteratedDerivWithin j' (fun t ↦ Analysis.jet M (h t)) (Icc a b) t ij =
      iteratedDerivWithin j' (fun s ↦ iteratedPartialDeriv w₀ (h s) 0) (Icc a b) t := by
    have hXt' : ContDiffWithinAt ℝ (j' : ℕ) (fun t ↦ Analysis.jet M (h t)) (Icc a b) t :=
      (hXt t ht).of_le (by exact_mod_cast le_top)
    have h := timeRows_Xt_aux_clm (ContinuousLinearMap.proj ij : Analysis.Poly M →L[ℝ] ℝ) hXt' hU ht
    rw [ContinuousLinearMap.proj_apply] at h
    rw [← h]
    rfl
  rw [hproj, timeRows_Xt_aux_comm hab w₀ _ hh j' t ht 0]
  have hdeg : (ij.val.1 : ℕ) + (ij.val.2 : ℕ) ≤ M := ij.property
  have hcn := hb j' hj' t ht _ hdeg
  have := BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn (hB0 _ _) hcn w₀ hlen.le 0
      (Metric.mem_ball_self (by norm_num))
  exact this

/-- A smooth function of time with derivative bounds `γ` has node rows `γ j` in every space
order. -/
theorem nodeRows_timeDep {a b : ℝ} {f : ℝ → ℝ} {jm : ℕ} {γ : ℕ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc a b))
    (hγ : ∀ j' ≤ jm, ∀ t ∈ Icc a b, |iteratedDerivWithin j' f (Icc a b) t| ≤ γ j' t)
    (hγ0 : ∀ j t, 0 ≤ γ j t) (mt : ℕ) :
    NodeTimeRows (Icc a b) (fun t _ ↦ f t) jm mt (fun j _ t ↦ γ j t) := by
  refine ⟨⟨1, one_pos, hf.comp contDiffOn_fst fun z hz ↦ hz.1⟩, fun w hw j' hj' t ht ↦ ?_⟩
  rcases w with _ | ⟨i, w⟩
  · exact hγ j' hj' t ht
  · have h0 : (fun s : ℝ ↦ iteratedPartialDeriv (i :: w) (fun _ : R2 ↦ f s) 0) = fun _ ↦ 0 := by
      funext s; rw [Evolution.cnormOn_const_le_aux (f s) i w]
    rw [h0]
    simp only [iteratedDerivWithin_const, ite_self, abs_zero]
    exact hγ0 _ _

/-- A multi index of degree 1 picks a component of the linear coefficient vector. -/
theorem nodeRows_dX_recipe_aux_idx {M : ℕ} (ij : Analysis.Idx M)
    (h : (ij.val.1 : ℕ) + (ij.val.2 : ℕ) = 1) :
    ∃ k : Fin 2, ∀ G : Analysis.Poly M, G ij = Analysis.Poly.linVec G k := by
  obtain ⟨⟨a, b⟩, hab⟩ := ij
  simp only at h
  have hM : 1 ≤ M := by omega
  by_cases ha : (a : ℕ) = 1
  · refine ⟨0, fun G ↦ ?_⟩
    have hidx : (⟨(a, b), hab⟩ : Analysis.Idx M) =
        ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simpa using hM⟩ := by
      grind
    rw [hidx]; simp [Analysis.Poly.linVec, Analysis.Poly.coeff, hM]
  · refine ⟨1, fun G ↦ ?_⟩
    have hidx : (⟨(a, b), hab⟩ : Analysis.Idx M) =
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simpa using hM⟩ := by
      grind
    rw [hidx]; simp [Analysis.Poly.linVec, Analysis.Poly.coeff, hM]

/-- At the node: `∇X(t)(0) = ξ_N(t)`, `|∇X(0)|² = |ξ_N|²`, `ξ_N ≠ 0`, and the phase is odd. -/
theorem nodeFacts_X {κ : ℝ} {B : Background} (p : LayerParams) (R : RecipeKin κ p.M B) (K : S4Const)
    (hH : S4Hyp R p K) :
    ∀ t ∈ Icc B.tIn B.τ, (∀ d : Fin 2, pd d (R.X t) 0 = R.xiN t d) ∧
    gradSq (R.X t) 0 = ‖R.xiN t‖ ^ 2 ∧ 0 < ‖R.xiN t‖ ∧
      ∀ x : R2, R.X t (-x) = -R.X t x := by
  intro t ht
  have h1 := fderiv_poly_eval_zero_e (R.Xt t)
  have e0 : pd 0 (R.X t) 0 = R.xiN t 0 := h1.1
  have e1 : pd 1 (R.X t) 0 = R.xiN t 1 := h1.2
  refine ⟨fun d ↦ ?_, ?_, ?_, X_neg R hH.wf t ht⟩
  · fin_cases d
    · exact e0
    · exact e1
  · unfold gradSq; rw [e0, e1, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  · exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).trans_le (hH.stretch t ht).1

/-- Node rows with zero bound in the orders `m` where a property `V m` makes all jets of that order
vanish. -/
theorem nodeRows_vanish {a b : ℝ} {g : ℝ → R2 → ℝ} {jm mt : ℕ} {A : ℕ → ℕ → ℝ → ℝ}
    (hg : NodeTimeRows (Icc a b) g jm mt A) (V : ℕ → Prop) [DecidablePred V]
    (hz : ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ mt → V w.length →
      iteratedPartialDeriv w (g t) 0 = 0) :
    NodeTimeRows (Icc a b) g jm mt (fun j m t ↦ if V m then 0 else A j m t) := by
  refine ⟨hg.1, fun w hw j' hj' t ht ↦ ?_⟩
  by_cases hV : V w.length
  · change |iteratedDerivWithin j' (fun s ↦ iteratedPartialDeriv w (g s) 0) (Icc a b) t| ≤
        if V w.length then 0 else A j' w.length t
    rw [ite_eq_left hV]
    have h0 : EqOn (fun s ↦ iteratedPartialDeriv w (g s) 0) (fun _ ↦ (0 : ℝ)) (Icc a b) :=
      fun s hs ↦ hz s hs w hw hV
    rw [iteratedDerivWithin_congr h0 ht, iteratedDerivWithin_const]
    simp
  · change |iteratedDerivWithin j' (fun s ↦ iteratedPartialDeriv w (g s) 0) (Icc a b) t| ≤
        if V w.length then 0 else A j' w.length t
    rw [ite_eq_right hV]; exact hg.2 w hw j' hj' t ht

/-- For `g(-y) = ε g(y)` the jets of order `m` with `(-1) ^ m ε ≠ 1` vanish, so the node row bound
can be set to zero there. -/
theorem nodeRows_vanish_parity {a b : ℝ} {g : ℝ → R2 → ℝ} {jm mt : ℕ} {A : ℕ → ℕ → ℝ → ℝ}
    (hg : NodeTimeRows (Icc a b) g jm mt A) {ε : ℝ}
    (hpar : ∀ t ∈ Icc a b, ∀ y, g t (-y) = ε * g t y) :
    NodeTimeRows (Icc a b) g jm mt (fun j m t ↦ if (-1 : ℝ) ^ m * ε ≠ 1 then 0 else A j m t) := by
  classical
  refine nodeRows_vanish hg _ fun t ht w _ hV ↦ ?_
  have h := iteratedPartialDeriv_comp_neg_of_parity (hpar t ht) w 0
  rw [neg_zero] at h
  have h2 : (1 - (-1 : ℝ) ^ w.length * ε) * iteratedPartialDeriv w (g t) 0 = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (by linarith : (-1 : ℝ) ^ w.length * ε = 1) hV
  · exact h3

/-- Node rows that vanish below order `v` gain the factor `(Pg/Λ) ^ v` when the rate is raised from
`Pg` to `Λ`. -/
theorem nodeRows_gain {J : Set ℝ} {g : ℝ → R2 → ℝ} {jm mt : ℕ} {c : ℝ} (hc : 1 ≤ c) {a : ℝ → ℝ}
    (ha : ∀ t, 0 ≤ a t)
    {Pg Λ R₁ R : ℝ} (v : ℕ) (hPg : 0 ≤ Pg) (hPgΛ : Pg ≤ Λ) (hΛ : 0 < Λ) (hR1 : 0 ≤ R₁)
    (hR1' : R₁ ≤ R)
    (hg : NodeTimeRows J g jm mt (fun j m t ↦
      if v ≤ m then a t * Pg ^ m * (rowG c j * R₁ ^ j) else 0)) :
    NodeTimeRows J g jm mt (fun j m t ↦ (a t * (Pg / Λ) ^ v) * Λ ^ m * (rowG c j * R ^ j)) := by
  refine nodeRows_mono hg le_rfl le_rfl fun j _ m _ t _ ↦ ?_
  have hrow : 0 ≤ rowG c j := by unfold rowG; positivity
  split_ifs with hv
  · have h1 : Pg ^ m ≤ (Pg / Λ) ^ v * Λ ^ m := by
      have hΛv : Λ ^ v ≠ 0 := pow_ne_zero _ hΛ.ne'
      have hΛm : Λ ^ m = Λ ^ v * Λ ^ (m - v) := (pow_mul_pow_sub Λ hv).symm
      have hPm : Pg ^ m = Pg ^ v * Pg ^ (m - v) := (pow_mul_pow_sub Pg hv).symm
      have heq : (Pg / Λ) ^ v * Λ ^ m = Pg ^ v * Λ ^ (m - v) := by
        rw [hΛm, div_pow, div_mul_eq_mul_div, div_eq_iff hΛv]; ring
      rw [heq, hPm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPg hPgΛ _) (by positivity)
    have h2 : R₁ ^ j ≤ R ^ j := pow_le_pow_left₀ hR1 hR1' j
    calc a t * Pg ^ m * (rowG c j * R₁ ^ j) ≤
          a t * ((Pg / Λ) ^ v * Λ ^ m) * (rowG c j * R ^ j) := by
          gcongr
          · exact mul_nonneg (ha t) (by positivity)
          · exact ha t
      _ = _ := by ring
  · have := ha t; have hR : 0 ≤ R := hR1.trans hR1'; unfold rowG; positivity

/-- Node rows of a product where the first factor vanishes below order `v`: the product keeps the
gain `(Pg/Λ) ^ v`. -/
theorem nodeRows_mul_gain {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c)
    {f g : ℝ → R2 → ℝ} {jm mt : ℕ}
    {af ag : ℝ → ℝ} (haf : ∀ t, 0 ≤ af t) (hag : ∀ t, 0 ≤ ag t) {Pg Λ₂ Λ R₁ R₂ R : ℝ} (v : ℕ)
    (hPg : 0 ≤ Pg) (hPgΛ : Pg ≤ Λ) (hΛ2 : 0 ≤ Λ₂) (hΛ2' : Λ₂ ≤ Λ) (hΛ : 0 < Λ)
    (hR1 : 0 ≤ R₁) (hR1' : R₁ ≤ R) (hR2 : 0 ≤ R₂) (hR2' : R₂ ≤ R)
    (hf : NodeTimeRows (Icc a b) f jm mt (fun j m t ↦
      if v ≤ m then af t * Pg ^ m * (rowG c j * R₁ ^ j) else 0))
    (hg : NodeTimeRows (Icc a b) g jm mt (fun j m t ↦ ag t * Λ₂ ^ m * (rowG c j * R₂ ^ j))) :
    NodeTimeRows (Icc a b) (fun t x ↦ f t x * g t x) jm mt
      (fun j m t ↦ (3 * c ^ 6 * ((af t * (Pg / Λ) ^ v) * ag t)) * (2 * Λ) ^
        m * (rowG c j * R ^ j)) := by
  have hc1 : 1 ≤ c := by linarith
  have hR : 0 ≤ R := hR1.trans hR1'
  have hf' := nodeRows_gain hc1 haf v hPg hPgΛ hΛ hR1 hR1' hf
  have hg' : NodeTimeRows (Icc a b) g jm mt (fun j m t ↦ ag t * Λ₂ ^ m * (rowG c j * R ^ j)) := by
    refine nodeRows_mono hg le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    have : 0 ≤ ag t * Λ₂ ^ m * rowG c j := by have := hag t; unfold rowG; positivity
    calc ag t * Λ₂ ^ m * (rowG c j * R₂ ^ j) = (ag t * Λ₂ ^ m * rowG c j) * R₂ ^ j := by ring
      _ ≤ (ag t * Λ₂ ^ m * rowG c j) * R ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR2 hR2' j) this
      _ = _ := by ring
  exact nodeRows_parT_step_aux_mul hab hc (fun t ↦ mul_nonneg (haf t) (by positivity)) hag hΛ.le
      le_rfl hΛ2 hΛ2' hR hf' hg'

/-- Node rows of `∂ᵢ (eval (Xt t))` from split bounds on the time derivatives of the coefficients:
size `|ξ_N|`, rates `2 MX Pg` in space and `R` in time. -/
theorem nodeRows_dX_split {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) {M : ℕ}
    (Xt : ℝ → Analysis.Poly M)
    (hXt : ContDiffOn ℝ ∞ Xt (Icc a b)) {jm : ℕ} {R Pg MX : ℝ} (hR : 0 ≤ R)
    (hPg : 0 ≤ Pg) (hMX : 1 ≤ MX)
    (hξ : ∀ t ∈ Icc a b, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Analysis.Poly.linVec (Xt t)‖)
    (h1 : ∀ j' ≤ jm, ∀ t ∈ Icc a b, ∀ ij : Analysis.Idx M, (ij.val.1 : ℕ) + (ij.val.2 : ℕ) = 1 →
      |iteratedDerivWithin j' Xt (Icc a b) t ij| ≤
          rowG c j' * R ^ j' * ‖Analysis.Poly.linVec (Xt t)‖)
    (hd : ∀ j' ≤ jm, ∀ t ∈ Icc a b, ∀ ij : Analysis.Idx M, 2 ≤ (ij.val.1 : ℕ) + (ij.val.2 : ℕ) →
      |iteratedDerivWithin j' Xt (Icc a b) t ij| ≤
          rowG c j' * R ^ j' * Pg ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) * MX)
    (h0 : ∀ j' ≤ jm, ∀ t ∈ Icc a b, ∀ ij : Analysis.Idx M, (ij.val.1 : ℕ) + (ij.val.2 : ℕ) = 0 →
      |iteratedDerivWithin j' Xt (Icc a b) t ij| ≤ rowG c j' * R ^ j' * MX)
    (mt : ℕ) (i : Fin 2) :
    NodeTimeRows (Icc a b) (fun t x ↦ pd i (Analysis.Poly.eval (Xt t)) x) jm mt
      (fun j m t ↦ ‖Analysis.Poly.linVec (Xt t)‖ * (2 * MX * Pg) ^ m * (rowG c j * R ^ j)) := by
  have hhalf : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
  set A : ℕ → ℕ → ℝ → ℝ := fun j d t ↦
    if d =
      1 then
      rowG c j * R ^ j * ‖Analysis.Poly.linVec (Xt t)‖ else
          rowG c j * R ^ j * Pg ^ (d - 1) * MX with hA
  have hA0 : ∀ j d t, 0 ≤ A j d t := by
    intro j d t; simp only [hA]; unfold rowG; split_ifs <;> positivity
  have hAX : ∀ j' ≤ jm, ∀ t ∈ Icc a b, ∀ ij : Analysis.Idx M,
      |iteratedDerivWithin j' Xt (Icc a b) t ij| ≤ A j' ((ij.val.1 : ℕ) + (ij.val.2 : ℕ)) t := by
    intro j' hj' t ht ij
    simp only [hA]
    split_ifs with hdeg
    · exact h1 j' hj' t ht ij hdeg
    · rcases Nat.lt_or_ge ((ij.val.1 : ℕ) + (ij.val.2 : ℕ)) 2 with hlt | hge
      · have h00 : (ij.val.1 : ℕ) + (ij.val.2 : ℕ) = 0 := by omega
        rw [h00]; simpa using h0 j' hj' t ht ij h00
      · exact hd j' hj' t ht ij hge
  have hX := nodeRows_poly hab Xt hXt hA0 hAX (mt + 1)
  have hpd := nodeRows_pd hab hX i
  refine nodeRows_mono hpd le_rfl le_rfl fun j _ m _ t ht ↦ ?_
  have hξt := (hhalf.trans (hξ t ht))
  simp only [hA]
  split_ifs with hm
  · have hm0 : m = 0 := by omega
    subst hm0
    simp only [pow_zero, mul_one]
    exact le_of_eq (by ring)
  · have hm1 : 1 ≤ m := by omega
    have hMXL : Pg ^ (m + 1 - 1) * MX ≤ ‖Analysis.Poly.linVec (Xt t)‖ * (2 * MX * Pg) ^ m := by
      rw [Nat.add_sub_cancel, mul_pow, mul_pow]
      have h2m : (1 : ℝ) ≤ 2 ^ m / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        calc (1 : ℝ) * 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm1
      have hMXm : MX ≤ MX ^ m := le_self_pow₀ hMX (by omega)
      have hP0 : 0 ≤ Pg ^ m := by positivity
      calc Pg ^ m * MX = (1 / 2) * (2 * MX) * Pg ^ m := by ring
        _ ≤ ‖Analysis.Poly.linVec (Xt t)‖ * (2 ^ m * MX ^ m) * Pg ^ m := by
            refine mul_le_mul_of_nonneg_right ?_ hP0
            refine mul_le_mul hξt ?_ (by positivity) (norm_nonneg _)
            calc 2 * MX = 2 * MX * 1 := by ring
              _ ≤ 2 * MX ^ m * (2 ^ m / 2) := by gcongr
              _ = 2 ^ m * MX ^ m := by ring
        _ = _ := by ring
    have hrow : 0 ≤ rowG c j * R ^ j := by unfold rowG; positivity
    calc rowG c j * R ^ j * Pg ^ (m + 1 - 1) * MX =
          (Pg ^ (m + 1 - 1) * MX) * (rowG c j * R ^ j) := by ring
      _ ≤ (‖Analysis.Poly.linVec (Xt t)‖ * (2 * MX * Pg) ^ m) * (rowG c j * R ^ j) :=
        mul_le_mul_of_nonneg_right hMXL hrow
      _ = _ := by ring

/-- Node rows of the phase gradient of a layer. Above a threshold and after the ramp, `R.Xt` and
`ξ_N` are smooth, their time derivatives on `[t₁, τ]` agree with those on the stage,
`‖∂ₜ^j' ξ_N‖ ≤ rowG c j' L ^ j' |ξ_N|`, and `∂_d X` has node rows
`|ξ_N| (2 MX K.P) ^ m rowG c j (L + K.P²) ^ j`. -/
theorem nodeRows_dX_recipe_split (Pr : Profiles) (β Cg : ℝ) :
    ∃ c : ℝ, 2 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K i L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (MX : ℝ), (∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX) → 1 ≤ MX →
      ContDiffOn ℝ ∞ R.Xt (Icc t₁ B.τ) ∧ ContDiffOn ℝ ∞ (fun s ↦ R.xiN s) (Icc t₁ B.τ) ∧
      (∀ (j' : ℕ), ∀ t ∈ Icc t₁ B.τ,
        iteratedDerivWithin j' R.Xt (Icc t₁ B.τ) t =
          iteratedDerivWithin j' R.Xt (Icc B.tIn B.τ) t) ∧
      (∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc t₁ B.τ) t‖ ≤
          rowG c j' * L ^ j' * ‖R.xiN t‖) ∧
      ∀ (mt : ℕ) (d : Fin 2), NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (R.X t) x) (i + 1) mt
        (fun j m t ↦ ‖R.xiN t‖ * (2 * MX * K.P) ^ m * (rowG c j * (L + K.P ^ 2) ^ j)) := by
  obtain ⟨c₁, hc₁, N₁, hT⟩ := timeRows_Xt_split β Cg
  obtain ⟨c₀, _, N₀, hT0⟩ := timeRows_Xt β Cg
  obtain ⟨c₂, hc₂, hS⟩ := timeRows_siteAmps Pr
  obtain ⟨N₂, hS2⟩ := hS β Cg
  refine ⟨max (max c₁ c₂) 2, le_max_right _ _, max (max N₁ N₂) N₀, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB MX hMX hMX1
  set c := max (max c₁ c₂) 2
  have hc1c : c₁ ≤ c := (le_max_left _ _).trans (le_max_left _ _)
  have hc2c : c₂ ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  have hc2 : (2 : ℝ) ≤ c := le_max_right _ _
  have hN1 : N₁ ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN
  have hN2 : N₂ ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN
  have hN0 : N₀ ≤ p.N := (le_max_right _ _).trans hpN
  have hXrows := hT p hpβ hN1 R K Nprev hG hH hA i L hBT MX hMX
  obtain ⟨hXsm, -⟩ := hT0 p hpβ hN0 R K Nprev hG hH hA i L hBT MX hMX
  obtain ⟨⟨hξC, -⟩, hSrows⟩ := hS2 p hpβ hN2 R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hU := uniqueDiffOn_Icc ht₁τ
  have hUe := uniqueDiffOn_Icc (lt_of_le_of_lt ht₁' ht₁τ)
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hG.N_ge
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hrow1 : ∀ n, rowG c₁ n ≤ rowG c n := fun n ↦ pow_le_pow_left₀ (by linarith) hc1c _
  have hrow2 : ∀ n, rowG c₂ n ≤ rowG c n := fun n ↦ pow_le_pow_left₀ (by linarith) hc2c _
  have hXsm' : ContDiffOn ℝ ∞ R.Xt (Icc t₁ B.τ) := hXsm.mono hera
  have hres : ∀ (j' : ℕ), ∀ t ∈ Icc t₁ B.τ,
      iteratedDerivWithin j' R.Xt (Icc t₁ B.τ) t =
        iteratedDerivWithin j' R.Xt (Icc B.tIn B.τ) t := by
    intro j' t ht
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_subset hera hU hUe (hXsm.of_le (hle j')) ht]
  have hfunN : (fun s ↦ R.xiN s) = fun y ↦ (p.N⁻¹ • ContinuousLinearMap.id ℝ R2) (R.xi p.N y) := by
    funext s
    rw [smul_apply, ContinuousLinearMap.id_apply]
    change R.xiN s = p.N⁻¹ • (p.N • R.xiN s)
    rw [smul_smul, inv_mul_cancel₀ hNpos.ne', one_smul]
  have hxiC : ContDiffOn ℝ ∞ (fun s ↦ R.xiN s) (Icc t₁ B.τ) := by
    rw [hfunN]; exact (p.N⁻¹ • ContinuousLinearMap.id ℝ R2).contDiff.comp_contDiffOn hξC
  have hxi : ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
      ‖iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc t₁ B.τ) t‖ ≤
        rowG c j' * L ^ j' * ‖R.xiN t‖ := by
    intro j' hj' t ht
    have h1 := (hSrows j' hj' t ht).1
    have hξ' : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ R.xi p.N s) (Icc t₁ B.τ) t :=
      (hξC t ht).of_le (hle j')
    have h2 := timeRows_Xt_aux_clm (p.N⁻¹ • ContinuousLinearMap.id ℝ R2) hξ' hU ht
    rw [hfunN, h2, smul_apply, ContinuousLinearMap.id_apply, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos hNpos]
    have hxin : ‖R.xi p.N t‖ = p.N * ‖R.xiN t‖ := by
      change ‖p.N • R.xiN t‖ = _; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
    rw [hxin] at h1
    calc p.N⁻¹ * ‖iteratedDerivWithin j' (fun s ↦ R.xi p.N s) (Icc t₁ B.τ) t‖
        ≤ p.N⁻¹ * (rowG c₂ j' * L ^ j' * (p.N * ‖R.xiN t‖)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = rowG c₂ j' * L ^ j' * ‖R.xiN t‖ := by field_simp
      _ ≤ rowG c j' * L ^ j' * ‖R.xiN t‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hrow2 j') (by positivity))
            (norm_nonneg _)
  have hstretch : ∀ t ∈ Icc t₁ B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Analysis.Poly.linVec (R.Xt t)‖ :=
    fun t ht ↦ (hH.stretch t (hera ht)).1
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hLP : ∀ j' : ℕ, L ^ j' ≤ (L + K.P ^ 2) ^ j' := fun j' ↦
    pow_le_pow_left₀ hL0 (le_add_of_nonneg_right (by positivity)) j'
  have h1 : ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ, ∀ ij : Analysis.Idx p.M,
      (ij.val.1 : ℕ) + (ij.val.2 : ℕ) = 1 →
      |iteratedDerivWithin j' R.Xt (Icc t₁ B.τ) t ij| ≤
          rowG c j' * (L + K.P ^ 2) ^ j' * ‖Analysis.Poly.linVec (R.Xt t)‖ := by
    intro j' hj' t ht ij hij
    have hXt' : ContDiffWithinAt ℝ (j' : ℕ) R.Xt (Icc t₁ B.τ) t := (hXsm' t ht).of_le (hle j')
    have hproj : iteratedDerivWithin j' (fun s ↦ R.Xt s ij) (Icc t₁ B.τ) t =
        iteratedDerivWithin j' R.Xt (Icc t₁ B.τ) t ij :=
      timeRows_Xt_aux_clm (ContinuousLinearMap.proj ij : Analysis.Poly p.M →L[ℝ] ℝ) hXt' hU ht
    obtain ⟨k, hk⟩ := nodeRows_dX_recipe_aux_idx ij hij
    have hξ' : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ R.xiN s) (Icc t₁ B.τ) t :=
      (hxiC t ht).of_le (hle j')
    have hcomp := timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k) hξ' hU ht
    have hcomp' : iteratedDerivWithin j' (fun s ↦ R.xiN s k) (Icc t₁ B.τ) t =
        (iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc t₁ B.τ) t) k := hcomp
    have hfun : (fun s ↦ R.Xt s ij) = fun s ↦ R.xiN s k := funext fun s ↦ hk (R.Xt s)
    rw [← hproj, hfun, hcomp', ← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ k).trans ((hxi j' hj' t ht).trans ?_)
    exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hLP j') (by unfold rowG; positivity)) (norm_nonneg _)
  have hd : ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ, ∀ ij : Analysis.Idx p.M, 2 ≤
      (ij.val.1 : ℕ) + (ij.val.2 : ℕ) →
      |iteratedDerivWithin j' R.Xt (Icc t₁ B.τ) t ij| ≤
        rowG c j' * (L + K.P ^ 2) ^ j' * K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) * MX := by
    intro j' hj' t ht ij _
    rw [hres j' t ht]
    refine (hXrows j' hj' t (hera ht) ij).trans ?_
    have h0 : 0 ≤ (L + K.P ^ 2) ^ j' * K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) -
        1) * MX := by positivity
    calc rowG c₁ j' * (L + K.P ^ 2) ^ j' * K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) * MX
        = rowG c₁ j' * ((L + K.P ^ 2) ^ j' * K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) * MX) := by
          ring
      _ ≤ rowG c j' * ((L + K.P ^ 2) ^ j' * K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) * MX) :=
          mul_le_mul_of_nonneg_right (hrow1 j') h0
      _ = _ := by ring
  have h0 : ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ, ∀ ij : Analysis.Idx p.M,
      (ij.val.1 : ℕ) + (ij.val.2 : ℕ) = 0 →
      |iteratedDerivWithin j' R.Xt (Icc t₁ B.τ) t ij| ≤ rowG c j' * (L + K.P ^ 2) ^ j' * MX := by
    intro j' hj' t ht ij hij
    rw [hres j' t ht]
    have h := hXrows j' hj' t (hera ht) ij
    rw [hij] at h
    simp only [zero_tsub, pow_zero, mul_one] at h
    refine h.trans ?_
    have h0' : 0 ≤ (L + K.P ^ 2) ^ j' * MX := by positivity
    calc rowG c₁ j' * (L + K.P ^ 2) ^ j' * MX = rowG c₁ j' * ((L + K.P ^ 2) ^ j' * MX) := by ring
      _ ≤ rowG c j' * ((L + K.P ^ 2) ^ j' * MX) := mul_le_mul_of_nonneg_right (hrow1 j') h0'
      _ = _ := by ring
  refine ⟨hXsm', hxiC, hres, hxi, fun mt d ↦ ?_⟩
  exact nodeRows_dX_split ht₁τ hc2 R.Xt hXsm' (by positivity) hP0 hMX1 hstretch h1 hd h0 mt d

/-- Node rows of `(N² |∇(l X)|²)⁻¹` for a layer, of size `(N² l² |ξ_N|²)⁻¹` with rates
`432 c¹⁸ 4 ^ mt 2 MX K.P` in space and `18 c¹² (L + K.P²)` in time. -/
theorem nodeRows_gradSqInv_recipe_split (Pr : Profiles) (β Cg : ℝ) :
    ∃ c : ℝ, 2 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K i L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (MX : ℝ), (∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX) → 1 ≤ MX →
      (∀ t ∈ Icc t₁ B.τ, gradSq (R.X t) 0 = ‖R.xiN t‖ ^ 2 ∧ 0 < ‖R.xiN t‖) ∧
      (∀ t ∈ Icc t₁ B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
        gradSq (R.X t) x ≠ 0) ∧
      ∀ (l : ℕ), 1 ≤ l → ∀ (mt : ℕ),
        NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
          (p.N ^ 2 * gradSq (fun y ↦ (l : ℝ) * R.X t y) x)⁻¹) (i + 1) mt
          (fun j m t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ *
            (432 * c ^ 18 * 4 ^ mt * (2 * MX * K.P)) ^ m *
            (rowG c j * (18 * c ^ 12 * (L + K.P ^ 2)) ^ j)) := by
  obtain ⟨c, hc2, N₁, hD⟩ := nodeRows_dX_recipe_split Pr β Cg
  obtain ⟨N₂, hPh⟩ := phaseHyp_of_gaugeHyp β Cg
  refine ⟨c, hc2, max N₁ N₂, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB MX hMX hMX1
  have hN1 : N₁ ≤ p.N := (le_max_left _ _).trans hpN
  have hN2 : N₂ ≤ p.N := (le_max_right _ _).trans hpN
  obtain ⟨-, -, -, -, hdX⟩ :=
    hD p hpβ hN1 R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB MX hMX hMX1
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hG.N_ge
  have hPhase := fun t (ht : t ∈ Icc t₁ B.τ) ↦ hPh p hpβ hN2 R K Nprev hG hH t (hera ht)
  have hXd : ∀ t x, DifferentiableAt ℝ (R.X t) x := fun t x ↦
    show DifferentiableAt ℝ (Analysis.Poly.eval (R.Xt t))
      x from Analysis.R10_propagator_aux1 (R.Xt t) x
  have hgs : ∀ t, gradSq (R.X t) 0 = ‖R.xiN t‖ ^ 2 := by
    intro t
    have h1 := fderiv_poly_eval_zero_e (R.Xt t)
    have e0 : pd 0 (R.X t) 0 = R.xiN t 0 := h1.1
    have e1 : pd 1 (R.X t) 0 = R.xiN t 1 := h1.2
    unfold gradSq
    rw [e0, e1, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hstretch : ∀ t ∈ Icc t₁ B.τ, 0 < ‖R.xiN t‖ := fun t ht ↦
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).trans_le (hH.stretch t (hera ht)).1
  have hne : ∀ t ∈ Icc t₁ B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
      gradSq (R.X t) x ≠ 0 := by
    intro t ht x hx
    have hband :=
      (hx_grad_band_X (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) (hPhase t ht) x hx).1
    have hgn : ‖gradV (R.X t) x‖ = gradSize (R.X t) x := by
      unfold gradSize; rw [fderiv_eq_innerSL_gradV, innerSL_apply_norm]
    have hsq : gradSq (R.X t) x = ‖gradV (R.X t) x‖ ^ 2 := by
      rw [gradV, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      unfold gradSq
      simp [e]
    rw [hsq, hgn]
    exact pow_ne_zero 2 (by linarith : 0 < gradSize (R.X t) x).ne'
  refine ⟨fun t ht ↦ ⟨hgs t, hstretch t ht⟩, hne, fun l hl mt ↦ ?_⟩
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hl)
  have hP1 : 1 ≤ K.P := K.P_one
  have hΛ : (1 : ℝ) ≤ 2 * MX * K.P := by nlinarith
  have hLP0 : (0 : ℝ) ≤ L + K.P ^ 2 := by positivity
  have hρ : (0 : ℝ) < 2 * (p.gammaStar * p.ell) := by
    have := (hPhase t₁ ⟨le_rfl, ht₁τ.le⟩).ℓ'_pos
    linarith
  have h := nodeRows_gradSqInv ht₁τ hc2 (X := R.X) (l := (l : ℝ)) (N := p.N)
      (ax := fun t ↦ ‖R.xiN t‖) (mt := mt)
    hl0 hNpos hLP0 hΛ (fun t ↦ norm_nonneg _) (fun d ↦ hdX mt d) (fun t _ ↦ (hgs t).symm.le)
    (fun t ht ↦ by rw [hgs t]; exact pow_pos (hstretch t ht) 2) hρ (fun t _ x _ ↦ hXd t x) hne
  exact nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ by rw [hgs t]

/-- The phase gradient at the node and its deviation: the wave vector component `ξ_N d` has node
rows only in order 0, and `∂_d X - ξ_N d` has node rows that vanish in orders `m ≤ 1`. -/
theorem nodeRows_dX_node_split (Pr : Profiles) (β Cg : ℝ) :
    ∃ c : ℝ, 2 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K i L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (MX : ℝ), (∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX) → 1 ≤ MX → ∀ (mt : ℕ) (d : Fin 2),
      NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ R.xiN t d) (i + 1) mt
          (fun j m t ↦ if m = 0 then ‖R.xiN t‖ * (rowG c j * L ^ j) else 0) ∧
      NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (R.X t) x - R.xiN t d) (i + 1) mt
          (fun j m _ ↦ if 2 ≤ m then MX * K.P ^ m * (rowG c j * (L + K.P ^ 2) ^ j) else 0) := by
  obtain ⟨c, hc2, N₁, hD⟩ := nodeRows_dX_recipe_split Pr β Cg
  obtain ⟨c₁, hc₁, N₂, hT⟩ := timeRows_Xt_split β Cg
  refine ⟨max c c₁, hc2.trans (le_max_left _ _), max N₁ N₂, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB MX hMX hMX1 mt d
  set c' := max c c₁
  have hcc : c ≤ c' := le_max_left _ _
  have hc1c : c₁ ≤ c' := le_max_right _ _
  have hN1 : N₁ ≤ p.N := (le_max_left _ _).trans hpN
  have hN2 : N₂ ≤ p.N := (le_max_right _ _).trans hpN
  obtain ⟨hXsm', hxiC, hres, hxi, -⟩ :=
    hD p hpβ hN1 R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB MX hMX hMX1
  have hXrows := hT p hpβ hN2 R K Nprev hG hH hA i L hBT MX hMX
  have hwf := hH.wf
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hU := uniqueDiffOn_Icc ht₁τ
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hrow : ∀ n, rowG c n ≤ rowG c' n := fun n ↦ pow_le_pow_left₀ (by linarith) hcc _
  have hrow1 : ∀ n, rowG c₁ n ≤ rowG c' n := fun n ↦ pow_le_pow_left₀ (by linarith) hc1c _
  have hξ' : ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
      |iteratedDerivWithin j' (fun s ↦ R.xiN s d) (Icc t₁ B.τ) t| ≤
          rowG c' j' * L ^ j' * ‖R.xiN t‖ := by
    intro j' hj' t ht
    have hξC : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ R.xiN s) (Icc t₁ B.τ) t :=
      (hxiC t ht).of_le (hle j')
    have hcomp := timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) d) hξC hU ht
    have hcomp' : iteratedDerivWithin j' (fun s ↦ R.xiN s d) (Icc t₁ B.τ) t =
        (iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc t₁ B.τ) t) d := hcomp
    rw [hcomp', ← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ d).trans ((hxi j' hj' t ht).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hrow j') (by positivity))
        (norm_nonneg _)
  have hxiCd : ContDiffOn ℝ ∞ (fun s ↦ R.xiN s d) (Icc t₁ B.τ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) d).contDiff.comp_contDiffOn hxiC
  have hξfam0 := nodeRows_timeDep hxiCd hξ' (fun j t ↦ by unfold rowG; positivity) mt
  have hξfam : NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ R.xiN t d) (i + 1) mt
      (fun j m t ↦ if m = 0 then ‖R.xiN t‖ * (rowG c' j * L ^ j) else 0) := by
    have hv := nodeRows_vanish hξfam0 (fun m ↦ ¬ m = 0) fun t _ w _ hV ↦ by
      rcases w with _ | ⟨i', w'⟩
      · exact absurd rfl hV
      · exact congrFun (BoussinesqBlowup.Evolution.cnormOn_const_le_aux (R.xiN t d) i' w') 0
    refine nodeRows_mono hv le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    by_cases hm : m = 0
    · rw [ite_eq_right (by simpa using hm), ite_eq_left hm]; exact le_of_eq (by ring)
    · rw [ite_eq_left hm, ite_eq_right hm]
  set A : ℕ → ℕ → ℝ → ℝ := fun j deg _ ↦
      rowG c' j * (L + K.P ^ 2) ^ j * K.P ^ (deg - 1) * MX with hA
  have hA0 : ∀ j deg t, 0 ≤ A j deg t := fun j deg t ↦ by simp only [hA]; unfold rowG; positivity
  have hAX : ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ, ∀ ij : Analysis.Idx p.M,
      |iteratedDerivWithin j' R.Xt (Icc t₁ B.τ) t ij| ≤ A j' ((ij.val.1 : ℕ) + (ij.val.2 :
          ℕ)) t := by
    intro j' hj' t ht ij
    rw [hres j' t ht]
    refine (hXrows j' hj' t (hera ht) ij).trans ?_
    simp only [hA]
    have h0 : 0 ≤ (L + K.P ^ 2) ^ j' * K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) -
        1) * MX := by positivity
    calc rowG c₁ j' * (L + K.P ^ 2) ^ j' * K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) * MX
        = rowG c₁ j' * ((L + K.P ^ 2) ^ j' * K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) * MX) := by
          ring
      _ ≤ rowG c' j' * ((L + K.P ^ 2) ^ j' * K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) * MX) :=
          mul_le_mul_of_nonneg_right (hrow1 j') h0
      _ = _ := by ring
  have hX := nodeRows_poly ht₁τ R.Xt hXsm' hA0 hAX (mt + 1)
  have hpd := nodeRows_pd ht₁τ hX d
  have hsum := nodeRows_add ht₁τ hpd (nodeRows_const_mul ht₁τ hξfam (-1))
  have hfam0 : NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (R.X t) x - R.xiN t d) (i + 1) mt
      (fun j m t ↦ A j (m + 1) t +
        |(-1 : ℝ)| * (if m = 0 then ‖R.xiN t‖ * (rowG c' j * L ^ j) else 0)) :=
    nodeRows_sum_aux_congr hsum fun t x ↦ by
      rw [neg_one_mul, ← sub_eq_add_neg]; rfl
  have hv := nodeRows_vanish hfam0 (fun m ↦ m < 2) fun t ht w _ hV ↦ by
    have hV' : w.length < 2 := hV
    have hev := Xt_homog_even_eq_zero R hwf t (hera ht) 2 (by norm_num)
    rcases w with _ | ⟨i', w'⟩
    · change pd d (R.X t) 0 - R.xiN t d = 0
      rw [sub_eq_zero]
      have h1 := fderiv_poly_eval_zero_e (R.Xt t)
      fin_cases d
      · exact h1.1
      · exact h1.2
    · have hw' : w' = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at hV'; omega)
      subst hw'
      change iteratedPartialDeriv [i'] (fun x ↦ pd d (R.X t) x - R.xiN t d) 0 = 0
      have hsm : ContDiffOn ℝ ∞ (iteratedPartialDeriv [d] (Analysis.Poly.eval (R.Xt t))) univ :=
        (contDiff_top_iteratedPartialDeriv (Analysis.D3_2_equiv_aux2 (R.Xt t)) [d]).contDiffOn
      have hfun : (fun x ↦ pd d (R.X t) x - R.xiN t d) =
          fun x ↦ iteratedPartialDeriv [d] (Analysis.Poly.eval (R.Xt t)) x -
            (fun _ : R2 ↦ R.xiN t d) x := rfl
      rw [hfun, BoussinesqBlowup.Evolution.cnormOn_sub_le_aux_eq isOpen_univ hsm
          contDiffOn_const [i'] (mem_univ 0)]
      change iteratedPartialDeriv [i', d] (Analysis.Poly.eval (R.Xt t)) 0 -
          iteratedPartialDeriv (i' :: []) (fun _ : R2 ↦ R.xiN t d) 0 = 0
      rw [congrFun (BoussinesqBlowup.Evolution.cnormOn_const_le_aux (R.xiN t d) i' []) 0, sub_zero,
          nodeRows_poly_aux_jet]
      refine Finset.sum_eq_zero fun ij _ ↦ ?_
      split_ifs with h
      · have hdeg : (ij.val.1 : ℕ) + (ij.val.2 : ℕ) = 2 := by
          have := PDE.count_zero_add_count_one [i', d]
          rw [h.1, h.2] at this; simpa using this
        have hh := congrFun hev ij
        simp only [Analysis.Poly.homog, hdeg] at hh
        simpa using hh
      · rfl
  refine ⟨hξfam, nodeRows_mono hv le_rfl le_rfl fun j _ m _ t _ ↦ ?_⟩
  by_cases hm : 2 ≤ m
  · rw [ite_eq_right (by omega), ite_eq_left hm, ite_eq_right (by omega)]
    simp only [hA, Nat.add_sub_cancel, mul_zero, add_zero]
    exact le_of_eq (by ring)
  · rw [ite_eq_left (by omega), ite_eq_right hm]

/-- Each slice of a function jointly smooth on `[a, b] × ℝ²` is smooth. -/
theorem nodeRows_bgSplit_aux_slice {a b : ℝ} {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc a b ×ˢ univ)) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ContDiffOn ℝ ∞ (g t) univ :=
  hg.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y (_ : y ∈ (univ : Set R2)) ↦
    (⟨ht, mem_univ y⟩ : (t, y) ∈ Icc a b ×ˢ univ))

/-- At the origin, the first partial derivatives of Taylor polynomials of degree `k ≥ 1` are those
of degree 1. -/
theorem nodeRows_bgSplit_aux_pd1 (k : ℕ) (hk : 1 ≤ k) (g : R2 → ℝ) (i : Fin 2) :
    pd i (Analysis.taylorTrunc k g) 0 = pd i (Analysis.taylorTrunc 1 g) 0 := by
  rw [← Analysis.D3_1_eval_jet k g, ← Analysis.D3_1_eval_jet 1 g]
  fin_cases i
  · change fderiv ℝ (Analysis.Poly.eval (Analysis.jet k g)) 0 (e 0) =
        fderiv ℝ (Analysis.Poly.eval (Analysis.jet 1 g)) 0 (e 0)
    rw [(fderiv_poly_eval_zero_e _).1, (fderiv_poly_eval_zero_e _).1]
    simp [Analysis.Poly.linVec, Analysis.Poly.coeff, Analysis.jet, hk]
  · change fderiv ℝ (Analysis.Poly.eval (Analysis.jet k g)) 0 (e 1) =
        fderiv ℝ (Analysis.Poly.eval (Analysis.jet 1 g)) 0 (e 1)
    rw [(fderiv_poly_eval_zero_e _).2, (fderiv_poly_eval_zero_e _).2]
    simp [Analysis.Poly.linVec, Analysis.Poly.coeff, Analysis.jet, hk]

/-- Taylor polynomials are smooth. -/
theorem nodeRows_bgSplit_aux_tsmooth (k : ℕ) (g : R2 → ℝ) :
    ContDiffOn ℝ ∞ (Analysis.taylorTrunc k g) univ := by
  rw [← Analysis.D3_1_eval_jet k g]; exact (Analysis.D3_2_equiv_aux2 _).contDiffOn

/-- Node rows of the background at the node after `t₁`: `∂_d (jet_M Th - jet_1 Th)` and
`∂_d jet_M Om` have node rows vanishing in order 0, `jet_M U - jet_1 U` has node rows vanishing in
orders `m ≤ 1`, all of size a power of `K.P` times `K.P ^ m rowG c j L ^ j`, and `G d` has node
rows `K.P² rowG c j L ^ j` in order 0 only. -/
theorem nodeRows_bgSplit {κ : ℝ} {B : Background} (p : LayerParams)
    (R : RecipeKin κ p.M B) (K : S4Const)
    (hH : S4Hyp R p K) {i : ℕ} {L : ℝ} (hBT : BgTimeData κ p B K i L) {t₁ : ℝ} (ht₁ : B.tIn ≤ t₁)
    (ht₁τ : t₁ < B.τ)
    {c : ℝ} (hc : 1 ≤ c) (mt : ℕ) (d : Fin 2) :
    NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (B.PMTh p.M t) x - pd d (B.PMTh 1 t) x) i mt
        (fun j m _ ↦ if 1 ≤ m then 2 * K.P ^ 2 * K.P ^ m * (rowG c j * L ^ j) else 0) ∧
      NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMU p.M t x d - B.PMU 1 t x d) i mt
        (fun j m _ ↦ if 2 ≤ m then 2 * K.P * K.P ^ m * (rowG c j * L ^ j) else 0) ∧
      NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (B.PMOm p.M t) x) i mt
        (fun j m _ ↦ if 1 ≤ m then 2 * K.P ^ 3 * K.P ^ m * (rowG c j * L ^ j) else 0) ∧
      NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.G t d) i mt (fun j m _ ↦
        if m = 0 then K.P ^ 2 * (rowG c j * L ^ j) else 0) := by
  have hwf := hH.wf
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hP1 : 1 ≤ K.P := K.P_one
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hM1 : 1 ≤ p.M := by
    have h80 := p.β_le; have hβ := p.β_pos
    have : (1 : ℝ) ≤ 1 / p.β ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    exact Nat.one_le_iff_ne_zero.2
        (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (lt_of_lt_of_le one_pos this)))
  have hMk : p.M + 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by nlinarith
  have h1k : 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by nlinarith
  have hrow : ∀ j, (1 : ℝ) ≤ rowG c j := fun j ↦ one_le_pow₀ hc
  have hpar := fun t (ht : t ∈ Icc t₁ B.τ) ↦ background_jet_parity (B := B) hwf (hera ht)
  have hshape : ∀ (j m a : ℕ) (n : ℝ), 0 ≤ n → n * (K.P ^ (m + a) * L ^ j) ≤
      n * K.P ^ a * K.P ^ m * (rowG c j * L ^ j) := by
    intro j m a n hn
    have h3 : L ^ j ≤ rowG c j * L ^ j := le_mul_of_one_le_left (by positivity) (hrow j)
    calc n * (K.P ^ (m + a) * L ^ j) = (n * K.P ^ a * K.P ^ m) * L ^ j := by rw [pow_add]; ring
      _ ≤ (n * K.P ^ a * K.P ^ m) * (rowG c j * L ^ j) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
  have hThB : ∀ M' ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2), ∀ mt',
      NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ Analysis.taylorTrunc M' (B.Th t) x) i mt' (fun j m _ ↦
        K.P ^ (m + 1) * L ^ j) := by
    intro M' hM' mt'
    exact nodeRows_taylorFam hab hwf.smoothTh M' (B := fun j k ↦ K.P ^ (k + 1) * L ^ j)
        (fun j k ↦ by positivity)
      (fun i' hi' t ht k hk ↦ hBT.dtTh' i' hi' t ht k (hk.trans hM')) mt'
  have hThd : ∀ M' ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
      NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (B.PMTh M' t) x) i mt (fun j m _ ↦
        K.P ^ (m + 2) * L ^ j) := by
    intro M' hM'
    have h := nodeRows_restrict ht₁τ ht₁ le_rfl (nodeRows_pd hab (hThB M' hM' (mt + 1)) d)
    exact nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring_nf)
  have hTh0 : NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (B.PMTh p.M t) x - pd d (B.PMTh 1 t) x) i mt
      (fun j m _ ↦ 2 * (K.P ^ (m + 2) * L ^ j)) := by
    have h := nodeRows_add ht₁τ (hThd p.M (by omega)) (nodeRows_const_mul ht₁τ (hThd 1 h1k) (-1))
    refine nodeRows_mono (nodeRows_sum_aux_congr h fun t x ↦ by ring) le_rfl le_rfl
        fun j _ m _ t _ ↦ le_of_eq ?_
    show K.P ^ (m + 2) * L ^ j + |(-1 : ℝ)| * (K.P ^ (m + 2) * L ^ j) = _
    rw [abs_neg, abs_one]; ring
  have hTh : NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (B.PMTh p.M t) x - pd d (B.PMTh 1 t) x) i mt
      (fun j m _ ↦ if 1 ≤ m then 2 * K.P ^ 2 * K.P ^ m * (rowG c j * L ^ j) else 0) := by
    have hv := nodeRows_vanish hTh0 (fun m ↦ m < 1) fun t _ w _ hV ↦ by
      have hV' : w.length < 1 := hV
      have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hw
      change pd d (B.PMTh p.M t) 0 - pd d (B.PMTh 1 t) 0 = 0
      unfold Background.PMTh
      rw [nodeRows_bgSplit_aux_pd1 p.M hM1 (B.Th t) d, sub_self]
    refine nodeRows_mono hv le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    by_cases hm : 1 ≤ m
    · rw [ite_eq_right (by omega), ite_eq_left hm]; exact hshape j m 2 2 (by norm_num)
    · rw [ite_eq_left (by omega), ite_eq_right hm]
  have hsmc : ∀ c' : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 c') (Icc B.tIn B.τ ×ˢ univ) := fun c' ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c').contDiff.comp_contDiffOn hwf.smoothU
  have hPMU : ∀ (k : ℕ) (t : ℝ) (x : R2), B.PMU k t x d =
      Analysis.taylorTrunc k (fun y ↦ B.U t y d) x := by
    intro k t x
    fin_cases d <;> simp [Background.PMU, Analysis.taylorTruncVec]
  have hUB : ∀ M' ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
      NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMU M' t x d) i mt (fun j m _ ↦
        K.P ^ (m + 1) * L ^ j) := by
    intro M' hM'
    have h :=
      nodeRows_restrict ht₁τ ht₁ le_rfl (nodeRows_taylorFam hab (h := fun t y ↦ B.U t y d) (hsmc d)
          M' (B := fun j k ↦ K.P ^ (k + 1) * L ^ j)
      (fun j k ↦ by positivity) (fun i' hi' t ht k hk ↦ hBT.dtU' i' hi' t ht d k (hk.trans hM')) mt)
    exact nodeRows_congr h one_pos fun t _ x _ ↦ (hPMU M' t x).symm
  have hU0 : NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMU p.M t x d - B.PMU 1 t x d) i mt
      (fun j m _ ↦ 2 * (K.P ^ (m + 1) * L ^ j)) := by
    have h := nodeRows_add ht₁τ (hUB p.M (by omega)) (nodeRows_const_mul ht₁τ (hUB 1 h1k) (-1))
    refine nodeRows_mono (nodeRows_sum_aux_congr h fun t x ↦ by ring) le_rfl le_rfl
        fun j _ m _ t _ ↦ le_of_eq ?_
    show K.P ^ (m + 1) * L ^ j + |(-1 : ℝ)| * (K.P ^ (m + 1) * L ^ j) = _
    rw [abs_neg, abs_one]; ring
  have hU : NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMU p.M t x d - B.PMU 1 t x d) i mt
      (fun j m _ ↦ if 2 ≤ m then 2 * K.P * K.P ^ m * (rowG c j * L ^ j) else 0) := by
    have hv := nodeRows_vanish hU0 (fun m ↦ m < 2) fun t ht w _ hV ↦ by
      have hV' : w.length < 2 := hV
      have hodd : ∀ y, (fun x ↦ B.PMU p.M t x d - B.PMU 1 t x d) (-y) =
          (-1) * (fun x ↦ B.PMU p.M t x d - B.PMU 1 t x d) y := by
        grind
      rcases w with _ | ⟨i', w'⟩
      · have h := hodd 0
        rw [neg_zero] at h
        change B.PMU p.M t 0 d - B.PMU 1 t 0 d = 0
        linarith
      · have hw' : w' = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at hV'; omega)
        subst hw'
        change iteratedPartialDeriv [i'] (fun x ↦ B.PMU p.M t x d - B.PMU 1 t x d) 0 = 0
        have hfun : (fun x ↦ B.PMU p.M t x d - B.PMU 1 t x d) =
            fun x ↦ Analysis.taylorTrunc p.M (fun y ↦ B.U t y d) x -
              Analysis.taylorTrunc 1 (fun y ↦ B.U t y d) x := by
          grind
        rw [hfun]
        have hsub := BoussinesqBlowup.Evolution.cnormOn_sub_le_aux_eq isOpen_univ
            (nodeRows_bgSplit_aux_tsmooth p.M (fun y ↦ B.U t y d))
          (nodeRows_bgSplit_aux_tsmooth 1 (fun y ↦ B.U t y d)) [i'] (mem_univ 0)
        rw [hsub]
        change pd i' (Analysis.taylorTrunc p.M (fun y ↦ B.U t y d)) 0 -
            pd i' (Analysis.taylorTrunc 1 (fun y ↦ B.U t y d)) 0 = 0
        rw [nodeRows_bgSplit_aux_pd1 p.M hM1 _ i', sub_self]
    refine nodeRows_mono hv le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    by_cases hm : 2 ≤ m
    · rw [ite_eq_right (by omega), ite_eq_left hm]
      have h := hshape j m 1 2 (by norm_num)
      rwa [pow_one] at h
    · rw [ite_eq_left (by omega), ite_eq_right hm]
  have hpd : ∀ (c' dd : Fin 2), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd dd (fun y ↦ B.U z.1 y c') z.2)
      (Icc B.tIn B.τ ×ˢ univ) :=
    fun c' dd ↦ nodeRows_taylorFam_aux_pd_univ hab (g := fun t y ↦ B.U t y c') (hsmc c') dd
  have hpdB : ∀ (c' dd : Fin 2), ∀ M' ≤ p.M, ∀ mt',
      NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦
        Analysis.taylorTrunc M' (fun y ↦ pd dd (fun y ↦ B.U t y c') y) x) i mt'
        (fun j m _ ↦ K.P ^ (m + 2) * L ^ j) := by
    intro c' dd M' hM' mt'
    refine nodeRows_taylorFam hab (h := fun t x ↦ pd dd (fun y ↦ B.U t y c') x) (hpd c' dd) M'
      (B := fun j k ↦ K.P ^ (k + 2) * L ^ j) (fun j k ↦ by positivity)
        (fun i' hi' t ht k hk ↦ ?_) mt'
    have hcomm :
        (fun x ↦ iteratedDerivWithin i' (fun s ↦ pd dd (fun y ↦ B.U s y c') x) (Icc B.tIn B.τ) t) =
        ∂[dd] (fun y ↦ iteratedDerivWithin i' (fun s ↦ B.U s y c') (Icc B.tIn B.τ) t) :=
      funext fun x ↦ timeRows_Xt_aux_comm hab [dd] (fun t y ↦ B.U t y c')
        (hsmc c') i' t ht x
    rw [hcomm]
    refine (BoussinesqBlowup.Evolution.cnormOn_partialDeriv_le k _ dd).trans ?_
    have h := hBT.dtU' i' hi' t ht c' (k + 1) (by omega)
    have e' : K.P ^ (k + 1 + 1) * L ^ i' = K.P ^ (k + 2) * L ^ i' := by ring
    rw [e'] at h
    exact h
  have hsl : ∀ (c' dd : Fin 2), ∀ t ∈ Icc B.tIn B.τ,
      ContDiffOn ℝ ∞ (fun y ↦ pd dd (fun y ↦ B.U t y c') y) univ :=
    fun c' dd t ht ↦ nodeRows_bgSplit_aux_slice (g := fun t y ↦
      pd dd (fun y ↦ B.U t y c') y) (hpd c' dd) ht
  have hlin : ∀ t ∈ Icc B.tIn B.τ, ∀ x, Analysis.taylorTrunc p.M (B.Om t) x =
      Analysis.taylorTrunc p.M (fun y ↦ pd 0 (fun y ↦ B.U t y 1) y) x -
        Analysis.taylorTrunc p.M (fun y ↦ pd 1 (fun y ↦ B.U t y 0) y) x := by
    intro t ht x
    have hO : B.Om t = fun y ↦ pd 0 (fun y ↦ B.U t y 1) y - pd 1 (fun y ↦ B.U t y 0) y :=
      funext fun y ↦ hwf.Om_eq t ht y
    rw [hO]
    unfold Analysis.taylorTrunc Analysis.mixedPartial
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [BoussinesqBlowup.Evolution.cnormOn_sub_le_aux_eq isOpen_univ (hsl 1 0 t ht)
        (hsl 0 1 t ht) _ (mem_univ _)]
    ring
  have hOmM : NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦
      Analysis.taylorTrunc p.M (fun y ↦ pd 0 (fun y ↦ B.U t y 1) y) x -
      Analysis.taylorTrunc p.M (fun y ↦ pd 1 (fun y ↦ B.U t y 0) y) x) i (mt + 1) (fun j m _ ↦
        2 * (K.P ^ (m + 2) * L ^ j)) := by
    have h := nodeRows_add hab (hpdB 1 0 p.M le_rfl (mt + 1))
        (nodeRows_const_mul hab (hpdB 0 1 p.M le_rfl (mt + 1)) (-1))
    refine nodeRows_mono (nodeRows_sum_aux_congr h fun t x ↦ by ring) le_rfl le_rfl
        fun j _ m _ t _ ↦ le_of_eq ?_
    show K.P ^ (m + 2) * L ^ j + |(-1 : ℝ)| * (K.P ^ (m + 2) * L ^ j) = _
    rw [abs_neg, abs_one]; ring
  have hOm0 : NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (B.PMOm p.M t) x) i mt (fun j m _ ↦
      2 * (K.P ^ (m + 3) * L ^ j)) := by
    have h := nodeRows_restrict ht₁τ ht₁ le_rfl (nodeRows_pd hab hOmM d)
    have h' := nodeRows_congr h one_pos (g := fun t x ↦ pd d (B.PMOm p.M t) x) fun t ht x _ ↦ by
      have hfun : B.PMOm p.M t = fun x ↦
          Analysis.taylorTrunc p.M (fun y ↦ pd 0 (fun y ↦ B.U t y 1) y) x -
          Analysis.taylorTrunc p.M (fun y ↦ pd 1 (fun y ↦ B.U t y 0) y) x :=
            funext (hlin t (hera ht))
      rw [hfun]
    exact nodeRows_mono h' le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring_nf)
  have hOm : NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (B.PMOm p.M t) x) i mt
      (fun j m _ ↦ if 1 ≤ m then 2 * K.P ^ 3 * K.P ^ m * (rowG c j * L ^ j) else 0) := by
    have hv := nodeRows_vanish hOm0 (fun m ↦ m < 1) fun t ht w _ hV ↦ by
      have hV' : w.length < 1 := hV
      have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hw
      have h := (hpar t ht).2.2 p.M d 0
      rw [neg_zero] at h
      change pd d (B.PMOm p.M t) 0 = 0
      linarith
    refine nodeRows_mono hv le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    by_cases hm : 1 ≤ m
    · rw [ite_eq_right (by omega), ite_eq_left hm]; exact hshape j m 3 2 (by norm_num)
    · rw [ite_eq_left (by omega), ite_eq_right hm]
  have hGdef : ∀ t, B.G t d = pd d (B.Th t) 0 := fun t ↦ by
    fin_cases d <;> simp [Background.G, e]
  have hGfun : FunTimeRows (Icc B.tIn B.τ) (fun s ↦ B.G s d) i (fun j ↦ K.P ^ 2 * L ^ j) := by
    refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) d).contDiff.comp_contDiffOn hBT.smoothG,
        fun j' hj' t ht ↦ ?_⟩
    have hfun : (fun s ↦ B.G s d) = fun s ↦ iteratedPartialDeriv [d] (B.Th s) 0 :=
      funext fun s ↦ hGdef s
    rw [hfun, timeRows_Xt_aux_comm hab [d] _ hwf.smoothTh j' t ht 0, Real.norm_eq_abs]
    have h := hBT.dtTh' j' hj' t ht 1 h1k
    exact BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn (by positivity) h [d] (by simp) 0
        (Metric.mem_ball_self (by norm_num))
  have hGd : NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.G t d) i mt (fun j m _ ↦
      if m = 0 then K.P ^ 2 * (rowG c j * L ^ j) else 0) := by
    have h := nodeRows_restrict ht₁τ ht₁ le_rfl (nodeRows_time hGfun mt)
    refine nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    split_ifs with hm
    · have h3 : L ^ j ≤ rowG c j * L ^ j := le_mul_of_one_le_left (by positivity) (hrow j)
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    · exact le_rfl
  exact ⟨hTh, hU, hOm, hGd⟩

/-- Node rows of the Taylor temperature row `FtTh_taylor` of piece `j`, from node rows of its model
velocity and of the background Taylor parts. -/
theorem nodeRowsFt_taylorTh {κ : ℝ} {B : Background} (p : LayerParams)
    (R : RecipeKin κ p.M B) (K : S4Const)
    (hH : S4Hyp R p K) {i : ℕ} {L : ℝ} (hBT : BgTimeData κ p B K i L) {t₁ : ℝ} (ht₁ : B.tIn ≤ t₁)
    (ht₁τ : t₁ < B.τ)
    {c : ℝ} (hc : 2 ≤ c) (N : ℝ) (Z : ℕ → Pres2) (j l : ℕ) (s : Fin 2) {jm mt : ℕ} (hjm : jm ≤ i)
    {aU : ℝ → ℝ} (haU : ∀ t, 0 ≤ aU t) {Λ₂ Λ Θ₂ Θ : ℝ} (hPΛ : K.P ≤ Λ) (hΛ2 : 0 ≤ Λ₂)
    (hΛ2' : Λ₂ ≤ Λ)
    (hLΘ : L ≤ Θ) (hΘ2 : 0 ≤ Θ₂) (hΘ2' : Θ₂ ≤ Θ)
    (hU : ∀ d : Fin 2, NodeTimeRows (Icc t₁ B.τ) ((uMpres p.M R.X N (Z j).om d).g l s) jm mt
      (fun n m t ↦ aU t * Λ₂ ^ m * (rowG c n * Θ₂ ^ n))) :
    NodeTimeRows (Icc t₁ B.τ) ((Def46.FtTh_taylor R N Z j).g l s) jm mt
      (fun n m t ↦ (2 * (3 * c ^ 6 * ((2 * K.P ^ 2 * (K.P / Λ) ^ 1) * aU t))) * (2 * Λ) ^
        m * (rowG c n * Θ ^ n)) := by
  have hc1 : 1 ≤ c := by linarith
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hΛ : 0 < Λ := lt_of_lt_of_le (zero_lt_one.trans_le K.P_one) hPΛ
  have hL0 : 0 ≤ L := hP0.trans hBT.P_le
  have hterm : ∀ d : Fin 2, NodeTimeRows (Icc t₁ B.τ)
      ((Analysis.Pres.smulFun (fun t x ↦ pd d (B.PMTh p.M t) x - pd d (B.PMTh 1 t) x)
        (uMpres p.M R.X N (Z j).om d)).g l s) jm mt
      (fun n m t ↦ (3 * c ^ 6 * ((2 * K.P ^ 2 * (K.P / Λ) ^ 1) * aU t)) * (2 * Λ) ^
        m * (rowG c n * Θ ^ n)) := by
    intro d
    have hbg := nodeRows_mono (nodeRows_bgSplit p R K hH hBT ht₁ ht₁τ hc1 mt d).1 hjm le_rfl
        (fun _ _ _ _ _ _ ↦ le_rfl)
    have hbg' := nodeRows_gain hc1 (a := fun _ ↦ 2 * K.P ^ 2) (fun _ ↦ by positivity) 1 hP0
        hPΛ hΛ hL0 hLΘ hbg
    exact nodeRows_smulFun ht₁τ hc _ _ l s (fun _ ↦ by positivity) haU hΛ.le le_rfl hΛ2 hΛ2'
        (hL0.trans hLΘ) le_rfl hΘ2 hΘ2'
      hbg' (hU d)
  exact nodeRows_mono (nodeRows_presAdd ht₁τ _ _ l s (hterm 0) (hterm 1)) le_rfl le_rfl
      fun n _ m _ t _ ↦ le_of_eq (by ring)

/-- Node rows of the transport temperature row `FtTh_transport` of piece `j`, from node rows of its
coefficients and of the background velocity beyond its linear part. -/
theorem nodeRowsFt_transportTh {κ : ℝ} {B : Background} (p : LayerParams)
    (R : RecipeKin κ p.M B) (K : S4Const)
    (hH : S4Hyp R p K) {i : ℕ} {L : ℝ} (hBT : BgTimeData κ p B K i L) {t₁ : ℝ} (ht₁ : B.tIn ≤ t₁)
    (ht₁τ : t₁ < B.τ)
    {c : ℝ} (hc : 2 ≤ c) (N : ℝ) (Z : ℕ → Pres2) (j l : ℕ) (s : Fin 2) {jm mt : ℕ} (hjm : jm ≤ i)
    {aZ : ℝ → ℝ} (haZ : ∀ t, 0 ≤ aZ t) {Λ₂ Λ Θ₂ Θ : ℝ} (hPΛ : K.P ≤ Λ) (hΛ2 : 0 ≤ Λ₂)
    (hΛ2' : Λ₂ ≤ Λ)
    (hLΘ : L ≤ Θ) (hΘ2 : 0 ≤ Θ₂) (hΘ2' : Θ₂ ≤ Θ)
    (hZ : NodeTimeRows (Icc t₁ B.τ) ((Z j).th.g l s) jm (mt + 1) (fun n m t ↦
      aZ t * Λ₂ ^ m * (rowG c n * Θ₂ ^ n))) :
    NodeTimeRows (Icc t₁ B.τ) ((Def46.FtTh_transport R N Z j).g l s) jm mt
      (fun n m t ↦ (2 * (3 * c ^ 6 * ((2 * K.P * (K.P / Λ) ^ 2) * (aZ t * Λ₂)))) * (2 * Λ) ^
        m * (rowG c n * Θ ^ n)) := by
  have hc1 : 1 ≤ c := by linarith
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hΛ : 0 < Λ := lt_of_lt_of_le (zero_lt_one.trans_le K.P_one) hPΛ
  have hL0 : 0 ≤ L := hP0.trans hBT.P_le
  have hgrad : ∀ d : Fin 2, NodeTimeRows (Icc t₁ B.τ) ((presGradCoeff d (Z j).th).g l s) jm mt
      (fun n m t ↦ (aZ t * Λ₂) * Λ₂ ^ m * (rowG c n * Θ₂ ^ n)) := fun d ↦
    nodeRows_mono (nodeRows_presGradCoeff ht₁τ d _ l s hZ) le_rfl le_rfl fun n _ m _ t _ ↦
      le_of_eq (by ring)
  have hterm : ∀ d : Fin 2, NodeTimeRows (Icc t₁ B.τ)
      ((Analysis.Pres.smulFun (fun t x ↦ B.PMU p.M t x d - B.PMU 1 t x d)
        (presGradCoeff d (Z j).th)).g l s) jm mt
      (fun n m t ↦ (3 * c ^ 6 * ((2 * K.P * (K.P / Λ) ^ 2) * (aZ t * Λ₂))) * (2 * Λ) ^
        m * (rowG c n * Θ ^ n)) := by
    intro d
    have hbg := nodeRows_mono (nodeRows_bgSplit p R K hH hBT ht₁ ht₁τ hc1 mt d).2.1 hjm le_rfl
        (fun _ _ _ _ _ _ ↦ le_rfl)
    have hbg' := nodeRows_gain hc1 (a := fun _ ↦ 2 * K.P) (fun _ ↦ by positivity) 2 hP0
        hPΛ hΛ hL0 hLΘ hbg
    exact nodeRows_smulFun ht₁τ hc _ _ l s (fun _ ↦ by positivity) (fun t ↦ mul_nonneg (haZ t) hΛ2)
        hΛ.le le_rfl hΛ2 hΛ2'
      (hL0.trans hLΘ) le_rfl hΘ2 hΘ2' hbg' (hgrad d)
  exact nodeRows_mono (nodeRows_presAdd ht₁τ _ _ l s (hterm 0) (hterm 1)) le_rfl le_rfl
      fun n _ m _ t _ ↦ le_of_eq (by ring)

/-- Node rows of the Taylor vorticity row `FtOm_taylor` of piece `j`. -/
theorem nodeRowsFt_taylorOm {κ : ℝ} {B : Background} (p : LayerParams)
    (R : RecipeKin κ p.M B) (K : S4Const)
    (hH : S4Hyp R p K) {i : ℕ} {L : ℝ} (hBT : BgTimeData κ p B K i L) {t₁ : ℝ} (ht₁ : B.tIn ≤ t₁)
    (ht₁τ : t₁ < B.τ)
    {c : ℝ} (hc : 2 ≤ c) (N : ℝ) (Z : ℕ → Pres2) (j l : ℕ) (s : Fin 2) {jm mt : ℕ} (hjm : jm ≤ i)
    {aU : ℝ → ℝ} (haU : ∀ t, 0 ≤ aU t) {Λ₂ Λ Θ₂ Θ : ℝ} (hPΛ : K.P ≤ Λ) (hΛ2 : 0 ≤ Λ₂)
    (hΛ2' : Λ₂ ≤ Λ)
    (hLΘ : L ≤ Θ) (hΘ2 : 0 ≤ Θ₂) (hΘ2' : Θ₂ ≤ Θ)
    (hU : ∀ d : Fin 2, NodeTimeRows (Icc t₁ B.τ) ((uMpres p.M R.X N (Z j).om d).g l s) jm mt
      (fun n m t ↦ aU t * Λ₂ ^ m * (rowG c n * Θ₂ ^ n))) :
    NodeTimeRows (Icc t₁ B.τ) ((Def46.FtOm_taylor R N Z j).g l s) jm mt
      (fun n m t ↦ (2 * (3 * c ^ 6 * ((2 * K.P ^ 3 * (K.P / Λ) ^ 1) * aU t))) * (2 * Λ) ^
        m * (rowG c n * Θ ^ n)) := by
  have hc1 : 1 ≤ c := by linarith
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hΛ : 0 < Λ := lt_of_lt_of_le (zero_lt_one.trans_le K.P_one) hPΛ
  have hL0 : 0 ≤ L := hP0.trans hBT.P_le
  have hterm : ∀ d : Fin 2, NodeTimeRows (Icc t₁ B.τ)
      ((Analysis.Pres.smulFun (fun t x ↦ pd d (B.PMOm p.M t) x)
        (uMpres p.M R.X N (Z j).om d)).g l s) jm mt
      (fun n m t ↦ (3 * c ^ 6 * ((2 * K.P ^ 3 * (K.P / Λ) ^ 1) * aU t)) * (2 * Λ) ^
        m * (rowG c n * Θ ^ n)) := by
    intro d
    have hbg := nodeRows_mono (nodeRows_bgSplit p R K hH hBT ht₁ ht₁τ hc1 mt d).2.2.1 hjm le_rfl
        (fun _ _ _ _ _ _ ↦ le_rfl)
    have hbg' := nodeRows_gain hc1 (a := fun _ ↦ 2 * K.P ^ 3) (fun _ ↦ by positivity) 1 hP0
        hPΛ hΛ hL0 hLΘ hbg
    exact nodeRows_smulFun ht₁τ hc _ _ l s (fun _ ↦ by positivity) haU hΛ.le le_rfl hΛ2 hΛ2'
        (hL0.trans hLΘ) le_rfl hΘ2 hΘ2'
      hbg' (hU d)
  exact nodeRows_mono (nodeRows_presAdd ht₁τ _ _ l s (hterm 0) (hterm 1)) le_rfl le_rfl
      fun n _ m _ t _ ↦ le_of_eq (by ring)

/-- Node rows of the transport vorticity row `FtOm_transport` of piece `j`. -/
theorem nodeRowsFt_transportOm {κ : ℝ} {B : Background} (p : LayerParams)
    (R : RecipeKin κ p.M B) (K : S4Const)
    (hH : S4Hyp R p K) {i : ℕ} {L : ℝ} (hBT : BgTimeData κ p B K i L) {t₁ : ℝ} (ht₁ : B.tIn ≤ t₁)
    (ht₁τ : t₁ < B.τ)
    {c : ℝ} (hc : 2 ≤ c) (N : ℝ) (Z : ℕ → Pres2) (j l : ℕ) (s : Fin 2) {jm mt : ℕ} (hjm : jm ≤ i)
    {aZ : ℝ → ℝ} (haZ : ∀ t, 0 ≤ aZ t) {Λ₂ Λ Θ₂ Θ : ℝ} (hPΛ : K.P ≤ Λ) (hΛ2 : 0 ≤ Λ₂)
    (hΛ2' : Λ₂ ≤ Λ)
    (hLΘ : L ≤ Θ) (hΘ2 : 0 ≤ Θ₂) (hΘ2' : Θ₂ ≤ Θ)
    (hZ : ∀ q : Fin 2, NodeTimeRows (Icc t₁ B.τ) ((Z j).om.g l q) jm (mt + 1) (fun n m t ↦
      aZ t * Λ₂ ^ m * (rowG c n * Θ₂ ^ n))) :
    NodeTimeRows (Icc t₁ B.τ) ((Def46.FtOm_transport R N Z j).g l s) jm mt
      (fun n m t ↦ (2 * (3 * c ^ 6 * ((2 * K.P * (K.P / Λ) ^ 2) * (aZ t * Λ₂)))) * (2 * Λ) ^
        m * (rowG c n * Θ ^ n)) :=
  nodeRowsFt_transportTh p R K hH hBT ht₁ ht₁τ hc N (fun i ↦ ⟨omToTrig (Z i).om, (Z i).om⟩) j l s
    hjm haZ hPΛ hΛ2
    hΛ2' hLΘ hΘ2 hΘ2' (nodeRows_omToTrig ht₁τ _ l s (hZ 0) (hZ 1))

/-- Node rows of the curvature torque `FtOm_torqueCurv` of piece `j`, from node rows of
`∂₀X - ∂₀X(0)`, which vanish in orders `m ≤ 1`, and of the coefficients. -/
theorem nodeRowsFt_torqueCurv {a b κ : ℝ} (hab : a < b) {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) {c : ℝ} (hc : 2 ≤ c)
    (N : ℝ) (Z : ℕ → Pres2) (j l : ℕ) (s : Fin 2) {jm mt : ℕ} {aZ : ℝ → ℝ} (haZ : ∀ t, 0 ≤ aZ t)
    {aX PX Λ₂ Λ Θ₁ Θ₂ Θ : ℝ}
    (haX : 0 ≤ aX) (hPX : 0 ≤ PX) (hPXΛ : PX ≤ Λ) (hΛ2 : 0 ≤ Λ₂) (hΛ2' : Λ₂ ≤ Λ) (hΛ : 0 < Λ)
    (hΘ1 : 0 ≤ Θ₁) (hΘ1' : Θ₁ ≤ Θ) (hΘ2 : 0 ≤ Θ₂) (hΘ2' : Θ₂ ≤ Θ)
    (hX : NodeTimeRows (Icc a b) (fun t x ↦ pd 0 (R.X t) x - pd 0 (R.X t) 0) jm mt
      (fun n m _ ↦ if 2 ≤ m then aX * PX ^ m * (rowG c n * Θ₁ ^ n) else 0))
    (hZ : ∀ q : Fin 2, NodeTimeRows (Icc a b) ((Z j).th.g l q) jm mt (fun n m t ↦
      aZ t * Λ₂ ^ m * (rowG c n * Θ₂ ^ n))) :
    NodeTimeRows (Icc a b) ((Def46.FtOm_torqueCurv R N Z j).g l s) jm mt
      (fun n m t ↦ (2 * (|-(κ * (N * l))| * (3 * c ^ 6 * ((aX * (PX / Λ) ^ 2) * aZ t)))) * (2 * Λ) ^
        m * (rowG c n * Θ ^ n)) := by
  have hprod : ∀ q : Fin 2, NodeTimeRows (Icc a b)
      (fun t x ↦ -(κ * ((Z j).th.g l q t x * (N * l * (pd 0 (R.X t) x - pd 0 (R.X t) 0))))) jm mt
      (fun n m t ↦ |-(κ * (N * l))| *
        ((3 * c ^ 6 * ((aX * (PX / Λ) ^ 2) * aZ t)) * (2 * Λ) ^ m * (rowG c n * Θ ^ n))) := by
    intro q
    have h := nodeRows_mul_gain hab hc (af := fun _ ↦ aX) (fun _ ↦ haX) haZ 2 hPX hPXΛ hΛ2 hΛ2' hΛ
        hΘ1 hΘ1' hΘ2 hΘ2' hX (hZ q)
    have h' := nodeRows_const_mul hab h (-(κ * (N * l)))
    exact nodeRows_sum_aux_congr h' fun t x ↦ by ring
  have hzero : NodeTimeRows (Icc a b) (fun _ _ ↦ (0 : ℝ)) jm mt
      (fun n m t ↦ |-(κ * (N * l))| *
        ((3 * c ^ 6 * ((aX * (PX / Λ) ^ 2) * aZ t)) * (2 * Λ) ^ m * (rowG c n * Θ ^ n))) :=
    nodeRows_zero_le _ fun n _ m _ t _ ↦ by
      have := haZ t; have hΘ : 0 ≤ Θ := hΘ1.trans hΘ1'; unfold rowG; positivity
  have hq : ∀ q : Fin 2, NodeTimeRows (Icc a b)
      (fun t x ↦
        requad q 0 (-(κ * ((Z j).th.g l q t x * (N * l * (pd 0 (R.X t) x - pd 0 (R.X t) 0))))) s)
        jm mt
      (fun n m t ↦ |-(κ * (N * l))| *
        ((3 * c ^ 6 * ((aX * (PX / Λ) ^ 2) * aZ t)) * (2 * Λ) ^ m * (rowG c n * Θ ^ n))) :=
    fun q ↦ nodeRows_requad hab q s hzero (hprod q)
  have hsum := nodeRows_sum_const hab (Finset.univ : Finset (Fin 2)) (fun q _ ↦ hq q)
  refine nodeRows_mono hsum le_rfl le_rfl fun n _ m _ t _ ↦ le_of_eq ?_
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  ring

/-- Node rows of the envelope torque `FtOm_torqueEnv` of piece `j`: size `2 |κ| aZ Λ₂`, from node
rows of the temperature coefficients up to order `mt + 1`. -/
theorem nodeRowsFt_torqueEnv {a b κ : ℝ} (hab : a < b) {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) {c : ℝ} (hc : 2 ≤ c)
    (N : ℝ) (Z : ℕ → Pres2) (j l : ℕ) (s : Fin 2) {jm mt : ℕ} {aZ : ℝ → ℝ}
    (haZ : ∀ t, 0 ≤ aZ t) {Λ₂ Θ₂ : ℝ}
    (hΛ2 : 0 ≤ Λ₂) (hΘ2 : 0 ≤ Θ₂)
    (hZ : ∀ q : Fin 2, NodeTimeRows (Icc a b) ((Z j).th.g l q) jm (mt + 1) (fun n m t ↦
      aZ t * Λ₂ ^ m * (rowG c n * Θ₂ ^ n))) :
    NodeTimeRows (Icc a b) ((Def46.FtOm_torqueEnv R N Z j).g l s) jm mt
      (fun n m t ↦ (2 * (|-κ| * (aZ t * Λ₂))) * Λ₂ ^ m * (rowG c n * Θ₂ ^ n)) := by
  have hpd : ∀ q : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦ -(κ * pd 0 ((Z j).th.g l q t) x)) jm mt
      (fun n m t ↦ |-κ| * ((aZ t * Λ₂) * Λ₂ ^ m * (rowG c n * Θ₂ ^ n))) := by
    intro q
    have h := nodeRows_pd hab (hZ q) 0
    have h' : NodeTimeRows (Icc a b) (fun t x ↦ pd 0 ((Z j).th.g l q t) x) jm mt
        (fun n m t ↦ (aZ t * Λ₂) * Λ₂ ^ m * (rowG c n * Θ₂ ^ n)) :=
      nodeRows_mono h le_rfl le_rfl fun n _ m _ t _ ↦ le_of_eq (by ring)
    exact nodeRows_sum_aux_congr (nodeRows_const_mul hab h' (-κ)) fun t x ↦ by ring
  have hzero : NodeTimeRows (Icc a b) (fun _ _ ↦ (0 : ℝ)) jm mt
      (fun n m t ↦ |-κ| * ((aZ t * Λ₂) * Λ₂ ^ m * (rowG c n * Θ₂ ^ n))) :=
    nodeRows_zero_le _ fun n _ m _ t _ ↦ by have := haZ t; unfold rowG; positivity
  have hq : ∀ q : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦
      requad q (-(κ * pd 0 ((Z j).th.g l q t) x)) 0 s) jm mt
      (fun n m t ↦ |-κ| * ((aZ t * Λ₂) * Λ₂ ^ m * (rowG c n * Θ₂ ^ n))) :=
    fun q ↦ nodeRows_requad hab q s (hpd q) hzero
  have hsum := nodeRows_sum_const hab (Finset.univ : Finset (Fin 2)) (fun q _ ↦ hq q)
  refine nodeRows_mono hsum le_rfl le_rfl fun n _ m _ t _ ↦ le_of_eq ?_
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  ring

end Layer
end BoussinesqBlowup
