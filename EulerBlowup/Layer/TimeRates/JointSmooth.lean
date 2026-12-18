/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Layer.TimeRates.Core.Propagator
import BoussinesqBlowup.Layer.TimeRates.NodesA.Amplitudes

public import EulerBlowup.Layer.TimeRates.JointSmooth.Layer
public import BoussinesqBlowup.Layer.TimeRates.NodesA.Calculus

/-!
# Node time rows of the radial weights

We define when a swirl time row holds (`TimeRowHoldsGamma`) and prove that the radial weights
`1 / r`, `r_c / r`, `1 / r³` and their Taylor polynomials have node time rows
(`nodeRows_weights_ring`). We also write out the real part of the amplitude recursion
(`nodeRows_vM_recipe_ring_aux_recursionR`). The joint smoothness of the layer and the time rows of
the phase are in `EulerBlowup.Layer.TimeRates.JointSmooth.Layer`.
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

/-- Swirl time row `r` holds: for every mode the `n`-th time derivative of the row source has `C^m`
norm at most `trowRhsTh`. -/
@[expose] def TimeRowHoldsGamma (srcΓ : RowGamma → Analysis.Pres) (p : Layer.LayerParams) (κ : ℝ)
    (B : NodeBackground g)
    (R : NodeRecipeKin κ p.M B) (C Ltot : ℝ) (j n m : ℕ) (r : RowGamma) (a : ℝ) : Prop :=
  ∀ (l' : ℕ) (q : Fin 2), Layer.EnvSmooth (Icc B.tIn B.τ) ((srcΓ r).g l' q) ∧
    ∀ t ∈ Icc B.tIn B.τ,
      Analysis.cnorm m (fun x ↦
        iteratedDerivWithin n (fun s ↦ (srcΓ r).g l' q s x) (Icc B.tIn B.τ) t) ≤
        trowRhsTh p κ B R C Ltot j n m t a

/-- Node time rows pass to Taylor truncations, keeping the jets of order at most `M`. -/
theorem nodeRows_taylorTrunc_aux {a b : ℝ} (hab : a < b) {h : ℝ → R2 → ℝ} {jm mt : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ}
    (hh : Layer.NodeTimeRows (Icc a b) h jm mt A) (hA0 : ∀ j m t, 0 ≤ A j m t) (M : ℕ)
    (hM : M ≤ mt) (mt' : ℕ) :
    Layer.NodeTimeRows (Icc a b) (fun t x ↦ Analysis.taylorTrunc M (h t) x) jm mt' (fun j m t ↦
      if m ≤ M then A j m t else 0) := by
  have hU := uniqueDiffOn_Icc hab
  have hfam : (fun t x ↦ Analysis.taylorTrunc M (h t) x) = fun t x ↦
      Analysis.Poly.eval (Analysis.jet M (h t)) x := by
    funext t x; rw [Analysis.D3_1_eval_jet]
  rw [hfam]
  obtain ⟨ρ, hρ, hsm⟩ := hh.1
  have hcoord : ∀ ij : Analysis.Idx M,
      ContDiffOn ℝ ∞ (fun t ↦ Analysis.jet M (h t) ij) (Icc a b) := by
    intro ij
    change ContDiffOn ℝ ∞ (fun t ↦
        iteratedPartialDeriv (List.replicate ij.val.1 (0 : Fin 2) ++
          List.replicate ij.val.2 (1 : Fin 2)) (h t) 0) (Icc a b)
    exact Layer.nodeRows_smooth_aux_node hab hρ hsm _
  have hXt : ContDiffOn ℝ ∞ (fun t ↦ Analysis.jet M (h t)) (Icc a b) := contDiffOn_pi.2 hcoord
  refine Layer.nodeRows_poly hab (fun t ↦ Analysis.jet M (h t)) hXt (A := fun j m t ↦
      if m ≤ M then A j m t else 0)
    (fun j m t ↦ by split_ifs; exacts [hA0 j m t, le_rfl]) ?_ mt'
  intro j' hj' t ht ij
  set w₀ : List (Fin 2) := List.replicate ij.val.1 (0 : Fin 2) ++
      List.replicate ij.val.2 (1 : Fin 2) with hw₀
  have hlen : w₀.length = (ij.val.1 : ℕ) + (ij.val.2 : ℕ) := by simp [hw₀]
  have hproj : iteratedDerivWithin j' (fun t ↦ Analysis.jet M (h t)) (Icc a b) t ij =
      iteratedDerivWithin j' (fun s ↦ iteratedPartialDeriv w₀ (h s) 0) (Icc a b) t := by
    have hXt' : ContDiffWithinAt ℝ (j' : ℕ) (fun t ↦ Analysis.jet M (h t)) (Icc a b) t :=
      (hXt t ht).of_le (by exact_mod_cast le_top)
    have h :=
      Layer.timeRows_Xt_aux_clm (ContinuousLinearMap.proj ij : Analysis.Poly M →L[ℝ] ℝ) hXt' hU ht
    rw [ContinuousLinearMap.proj_apply] at h
    rw [← h]
    rfl
  have hdeg : (ij.val.1 : ℕ) + (ij.val.2 : ℕ) ≤ M := ij.property
  rw [hproj, ite_eq_left hdeg, ← hlen]
  exact hh.2 w₀ (by omega) j' hj' t ht

/-- Time rows of the node radius `r_c`: `(r₀ + R₀ + 1) rowG c j L ^ j`. -/
private theorem nodeRows_weights_rc_aux {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g}
    (K : Layer.S4Const)
    {i : ℕ} {L : ℝ}
    (hwf : B.WellFormed) (hBT : BgTimeDataRing κ p B K i L) (hL1 : 1 ≤ L) (hPL : K.P ≤ L) {t₁ : ℝ}
    (ht₁ : B.tIn ≤ t₁)
    (ht₁τ : t₁ < B.τ) {c : ℝ} (hc : 2 ≤ c) :
    Layer.FunTimeRows (Icc t₁ B.τ) (fun t ↦ B.rc t) (i + 1) (fun j ↦
      (g.r₀ + g.R₀ + 1) * (Layer.rowG c j * L ^ j)) := by
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁
  have hr0 := g.r₀_pos
  have hR0 := g.R₀_pos
  have hc1 : 1 ≤ c := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hxc : ContDiffOn ℝ ∞ B.xc (Icc t₁ B.τ) := hwf.smoothxc.mono hera
  have hx1 : ContDiffOn ℝ ∞ (fun t ↦ B.xc t 1) (Icc t₁ B.τ) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hxc
  have hrc : (fun t ↦ B.rc t) = fun t ↦ g.r₀ + B.xc t 1 := by rfl
  have hrowG : ∀ j, 1 ≤ Layer.rowG c j := fun j ↦ one_le_pow₀ hc1
  rw [hrc]
  refine ⟨contDiffOn_const.add hx1, fun j' hj' t ht ↦ ?_⟩
  have hU := uniqueDiffOn_Icc ht₁τ
  rcases Nat.eq_zero_or_pos j' with h0 | hpos
  · subst h0
    simp only [iteratedDerivWithin_zero, Real.norm_eq_abs, pow_zero, mul_one]
    have hn : ‖B.xc t‖ ≤ g.R₀ / 2 := hwf.node_ok t (hera ht)
    have h1 : |B.xc t 1| ≤ ‖B.xc t‖ := by
      have := PiLp.norm_apply_le (B.xc t) 1; rwa [Real.norm_eq_abs] at this
    have := abs_le.mp (h1.trans hn)
    rw [abs_le]; constructor <;> nlinarith [hrowG 0]
  · have hca : iteratedDerivWithin j' (fun t ↦ g.r₀ + B.xc t 1) (Icc t₁ B.τ) t =
        iteratedDerivWithin j' (fun t ↦ B.xc t 1) (Icc t₁ B.τ) t := by
      rw [iteratedDerivWithin_const_add hpos]
    have hproj : iteratedDerivWithin j' (fun t ↦ B.xc t 1) (Icc t₁ B.τ) t =
        (iteratedDerivWithin j' B.xc (Icc t₁ B.τ) t) 1 := by
      have hx' : ContDiffWithinAt ℝ (j' : ℕ) B.xc (Icc t₁ B.τ) t :=
        (hxc t ht).of_le (by exact_mod_cast le_top)
      exact Layer.timeRows_Xt_aux_clm (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) hx' hU ht
    rw [hca, hproj, Real.norm_eq_abs]
    have h1 : |(iteratedDerivWithin j' B.xc (Icc t₁ B.τ) t) 1| ≤
        ‖iteratedDerivWithin j' B.xc (Icc t₁ B.τ) t‖ := by
      have := PiLp.norm_apply_le (iteratedDerivWithin j' B.xc (Icc t₁ B.τ) t) 1;
          rwa [Real.norm_eq_abs] at this
    refine h1.trans ?_
    rw [Layer.timeRows_solOp_aux_sub ht₁ ht₁τ hwf.smoothxc j' ht]
    obtain ⟨i', rfl⟩ : ∃ i', j' = i' + 1 := ⟨j' - 1, by omega⟩
    have hb := hBT.dtXc i' (by omega) t (hera ht)
    refine hb.trans ?_
    have hKL : K.P * L ^ i' ≤ L ^ (i' + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg hL0 i', Layer.S4Const.P_one K]
    refine hKL.trans ?_
    have : (1 : ℝ) * (1 * L ^ (i' + 1)) ≤
        (g.r₀ + g.R₀ + 1) * (Layer.rowG c (i' + 1) * L ^ (i' + 1)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (hrowG _) (by positivity))
        (by positivity) (by positivity)
    linarith

/-- Node time rows of the radial coordinate. -/
private theorem nodeRows_weights_coord_aux {a b : ℝ} (jm mt : ℕ) :
    Layer.NodeTimeRows (Icc a b) (fun (_ : ℝ) (x : R2) ↦ x 1) jm mt (fun _ _ _ ↦ 1) := by
  refine ⟨⟨1, one_pos,
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn⟩,
    fun w _ j' hj' t _ ↦ ?_⟩
  have key : ∀ w : List (Fin 2), (iteratedPartialDeriv w (fun x : R2 ↦ x 1) = fun x : R2 ↦ x 1) ∨
      ∃ cst : ℝ, |cst| ≤ 1 ∧ iteratedPartialDeriv w (fun x : R2 ↦ x 1) = fun _ ↦ cst := by
    intro w
    induction w with
    | nil => exact Or.inl rfl
    | cons k w ih =>
      right
      rcases ih with h | ⟨cst, _, h⟩
      · refine ⟨(e k : R2) 1, ?_, ?_⟩
        · fin_cases k <;> simp [e]
        · change ∂[k] (iteratedPartialDeriv w fun x : R2 ↦ x 1) = _
          rw [h]; funext x
          change fderiv ℝ (fun x : R2 ↦ x 1) x (e k) = _
          rw [show (fun x : R2 ↦ x 1) = (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) from rfl,
              ContinuousLinearMap.fderiv]
          rfl
      · refine ⟨0, by norm_num, ?_⟩
        change ∂[k] (iteratedPartialDeriv w fun x : R2 ↦ x 1) = _
        rw [h]; funext x
        change fderiv ℝ (fun _ : R2 ↦ cst) x (e k) = 0
        simp
  have hval : ∃ cst : ℝ, |cst| ≤ 1 ∧ (fun _ : ℝ ↦ iteratedPartialDeriv w (fun x : R2 ↦ x 1) 0) =
      fun _ ↦ cst := by
    rcases key w with h | ⟨cst, hcst, h⟩
    · exact ⟨0, by norm_num, by funext s; rw [h]; rfl⟩
    · exact ⟨cst, hcst, by funext s; rw [h]⟩
  obtain ⟨cst, hcst, hfun⟩ := hval
  rw [hfun]
  rcases Nat.eq_zero_or_pos j' with h0 | hpos
  · subst h0; simpa using hcst
  · rw [iteratedDerivWithin_const]; simp [hpos.ne']

/-- Node time rows of the radius `r` at offsets. -/
private theorem nodeRows_weights_rad_aux {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g}
    (K : Layer.S4Const) {i : ℕ} {L : ℝ}
    (hwf : B.WellFormed) (hBT : BgTimeDataRing κ p B K i L) (hL1 : 1 ≤ L) (hPL : K.P ≤ L) {t₁ : ℝ}
    (ht₁ : B.tIn ≤ t₁)
    (ht₁τ : t₁ < B.τ) {c : ℝ} (hc : 2 ≤ c) (mt : ℕ) :
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.rad t x) (i + 1) mt (fun j m _ ↦
      (g.r₀ + g.R₀ + 2) * 1 ^ m * (Layer.rowG c j * L ^ j)) := by
  have hc1 : 1 ≤ c := by linarith
  have hr0 := g.r₀_pos
  have hR0 := g.R₀_pos
  have hrowG : ∀ j, 1 ≤ Layer.rowG c j := fun j ↦ one_le_pow₀ hc1
  have hL : ∀ j, (1 : ℝ) ≤ L ^ j := fun j ↦ one_le_pow₀ hL1
  have hrad : (fun t x ↦ B.rad t x) = fun t x ↦ B.rc t + x 1 := by
    funext t x
    simp only [NodeBackground.rad, NodeBackground.rc, RingGeom.radN, RingGeom.rc, RingGeom.rad,
        Ring3D.rr, PiLp.add_apply]
    ring
  rw [hrad]
  have h1 := Layer.nodeRows_time (nodeRows_weights_rc_aux p K hwf hBT hL1 hPL ht₁ ht₁τ hc) mt
  refine Layer.nodeRows_mono (Layer.nodeRows_add ht₁τ h1 (nodeRows_weights_coord_aux (i + 1) mt))
      le_rfl le_rfl
    fun j _ m _ t _ ↦ ?_
  have hG := hrowG j; have hLj := hL j
  have hprod : 1 ≤ Layer.rowG c j * L ^ j := one_le_mul_of_one_le_of_one_le hG hLj
  rw [one_pow, mul_one]
  split_ifs <;> nlinarith

/-- Node time rows of the inverse radius `1 / r`. -/
theorem nodeRows_weights_inv_aux {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g}
    (K : Layer.S4Const) {i : ℕ} {L : ℝ}
    (hwf : B.WellFormed) (hBT : BgTimeDataRing κ p B K i L) (hL1 : 1 ≤ L) (hPL : K.P ≤ L) {t₁ : ℝ}
    (ht₁ : B.tIn ≤ t₁)
    (ht₁τ : t₁ < B.τ) {c : ℝ} (hc : 2 ≤ c) (mt : ℕ) :
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (B.rad t x)⁻¹) (i + 1) mt
      (fun j m _ ↦ (g.r₀ / 2)⁻¹ * (36 * c ^ 12 * (2 * (g.r₀ + g.R₀ + 2) / g.r₀) * 4 ^ mt * 1) ^ m *
        (Layer.rowG c j * (3 * c ^ 6 * (2 * (g.r₀ + g.R₀ + 2) / g.r₀) * L) ^ j)) := by
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁
  have hr0 := g.r₀_pos
  have hR0 := g.R₀_pos
  have hRr := g.R₀_le
  have hL0 : 0 ≤ L := by linarith
  have hD := nodeRows_weights_rad_aux p K hwf hBT hL1 hPL ht₁ ht₁τ hc mt
  have hrad : ∀ t x, B.rad t x = g.r₀ + B.xc t 1 + x 1 := by
    intro t x
    simp only [NodeBackground.rad, RingGeom.radN, RingGeom.rad, Ring3D.rr, PiLp.add_apply]; ring
  have hxc1 : ∀ t ∈ Icc B.tIn B.τ, |B.xc t 1| ≤ g.R₀ / 2 := by
    intro t ht
    have h1 : |B.xc t 1| ≤ ‖B.xc t‖ := by
      have := PiLp.norm_apply_le (B.xc t) 1; rwa [Real.norm_eq_abs] at this
    exact h1.trans (hwf.node_ok t ht)
  have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.rad z.1 z.2)
      (Icc t₁ B.τ ×ˢ Metric.ball 0 (g.R₀ / 2)) := by
    have h1 : (fun z : ℝ × R2 ↦ B.rad z.1 z.2) = fun z ↦ g.r₀ + B.xc z.1 1 + z.2 1 := by
      funext z; rw [hrad]
    rw [h1]
    have hx : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.xc z.1 1)
        (Icc t₁ B.τ ×ˢ Metric.ball 0 (g.R₀ / 2)) :=
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (hwf.smoothxc.mono hera)).comp
        contDiffOn_fst fun z hz ↦ hz.1
    exact (contDiffOn_const.add hx).add
        (((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn)
  have hne : ∀ t ∈ Icc t₁ B.τ, ∀ x ∈ Metric.ball (0 : R2) (g.R₀ / 2), B.rad t x ≠ 0 := by
    intro t ht x hx
    rw [hrad]
    have h1 := abs_le.mp (hxc1 t (hera ht))
    have h2 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; rwa [Real.norm_eq_abs] at this
    have h3 : ‖x‖ < g.R₀ / 2 := by rwa [Metric.mem_ball, dist_zero_right] at hx
    have := abs_le.mp (h2.trans h3.le)
    linarith
  have hδ : ∀ t ∈ Icc t₁ B.τ, 0 < g.r₀ / 2 ∧ g.r₀ / 2 ≤ |B.rad t 0| := by
    intro t ht
    refine ⟨by positivity, ?_⟩
    rw [hrad]
    have h1 := abs_le.mp (hxc1 t (hera ht))
    rw [abs_of_pos (by simp; linarith)]
    simp; linarith
  have hκ : 1 ≤ 2 * (g.r₀ + g.R₀ + 2) / g.r₀ := by rw [le_div_iff₀ hr0]; linarith
  have hd : ∀ t ∈ Icc t₁ B.τ, (g.r₀ + g.R₀ + 2) ≤ 2 * (g.r₀ + g.R₀ + 2) / g.r₀ * (g.r₀ / 2) := by
    intro t _; rw [div_mul_div_comm]; field_simp; linarith
  exact Layer.nodeRows_inv_shp ht₁τ hc (d := fun _ ↦ g.r₀ + g.R₀ + 2)
      (δ := fun _ ↦ g.r₀ / 2) le_rfl hL0 hκ hD
    (by positivity) hsm hne hδ hd (fun _ ↦ by positivity) (fun _ ↦ by positivity)

/-- A field vanishing at the node keeps its node time rows with the order-0 row set to zero. -/
theorem nodeRows_weights_vanish0_aux {a b : ℝ} {f : ℝ → R2 → ℝ} {jm mt : ℕ} {A : ℕ → ℕ → ℝ → ℝ}
    (hf : Layer.NodeTimeRows (Icc a b) f jm mt A) (h0 : ∀ t ∈ Icc a b, f t 0 = 0) :
    Layer.NodeTimeRows (Icc a b) f jm mt (fun j m t ↦ if 1 ≤ m then A j m t else 0) := by
  refine ⟨hf.1, fun w hw j' hj' t ht ↦ ?_⟩
  rcases w with _ | ⟨k, w⟩
  · have hz : ∀ s ∈ Icc a b, (fun s ↦ iteratedPartialDeriv [] (f s) 0) s =
        (fun _ ↦ (0 : ℝ)) s := fun s hs ↦ h0 s hs
    rw [iteratedDerivWithin_congr hz ht, iteratedDerivWithin_const]
    simp
  · have := hf.2 (k :: w) hw j' hj' t ht
    simp only [List.length_cons, Nat.succ_le_iff, Nat.zero_lt_succ, ite_true] at this ⊢
    simpa using this

/-- Node time rows of the ratio `r_c / r`. -/
theorem nodeRows_weights_prod_aux {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g}
    (K : Layer.S4Const) {i : ℕ} {L : ℝ}
    (hwf : B.WellFormed) (hBT : BgTimeDataRing κ p B K i L) (hL1 : 1 ≤ L) (hPL : K.P ≤ L) {t₁ : ℝ}
    (ht₁ : B.tIn ≤ t₁)
    (ht₁τ : t₁ < B.τ) {c : ℝ} (hc : 2 ≤ c) (mt : ℕ) :
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (B.rad t x ^ 3)⁻¹) (i + 1) mt
      (fun j m _ ↦ (3 * c ^ 6 * (3 * c ^ 6 * ((g.r₀ / 2)⁻¹ * (g.r₀ / 2)⁻¹) * (g.r₀ / 2)⁻¹)) *
        (2 * (2 * (36 * c ^ 12 * (2 * (g.r₀ + g.R₀ + 2) / g.r₀) * 4 ^ mt * 1))) ^ m *
        (Layer.rowG c j * (3 * c ^ 6 * (2 * (g.r₀ + g.R₀ + 2) / g.r₀) * L) ^ j)) ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.rc t / B.rad t x) (i + 1) mt
      (fun j m _ ↦ (3 * c ^ 6 * ((g.r₀ + g.R₀ + 1) * (g.r₀ / 2)⁻¹)) *
        (2 * (36 * c ^ 12 * (2 * (g.r₀ + g.R₀ + 2) / g.r₀) * 4 ^ mt * 1)) ^ m *
        (Layer.rowG c j * (3 * c ^ 6 * (2 * (g.r₀ + g.R₀ + 2) / g.r₀) * L) ^ j)) := by
  have hr0 := g.r₀_pos
  have hR0 := g.R₀_pos
  have hL0 : 0 ≤ L := by linarith
  have hc1 : 1 ≤ c := by linarith
  set κ₀ : ℝ := 2 * (g.r₀ + g.R₀ + 2) / g.r₀ with hκ₀
  set W : ℝ := 36 * c ^ 12 * κ₀ * 4 ^ mt * 1 with hW
  set θ : ℝ := 3 * c ^ 6 * κ₀ with hθ
  have hκ1 : 1 ≤ κ₀ := by rw [hκ₀, le_div_iff₀ hr0]; linarith
  have hW0 : 0 ≤ W := by positivity
  have hθ1 : 1 ≤ θ := by
    rw [hθ]; have : (1 : ℝ) ≤ c ^ 6 := one_le_pow₀ hc1; nlinarith
  have hinv := nodeRows_weights_inv_aux p K hwf hBT hL1 hPL ht₁ ht₁τ hc mt
  have hinv' : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (B.rad t x)⁻¹) (i + 1) mt
      (fun j m _ ↦ (g.r₀ / 2)⁻¹ * W ^ m * (Layer.rowG c j * (θ * L) ^ j)) := by omega
  have hδ0 : 0 ≤ (g.r₀ / 2)⁻¹ := by positivity
  constructor
  · have h2 := Layer.nodeRows_shp_mul ht₁τ hc (fun _ ↦ hδ0) (fun _ ↦ hδ0) hW0 le_rfl hW0 le_rfl
        (by positivity) le_rfl
      (by positivity) le_rfl hinv' hinv'
    have h2W : 0 ≤ 2 * W := by positivity
    have h3 := Layer.nodeRows_shp_mul ht₁τ hc (fun _ ↦ by positivity) (fun _ ↦ hδ0) h2W le_rfl
        hW0 (by linarith)
      (by positivity) le_rfl (by positivity) le_rfl h2 hinv'
    have heq : (fun t x ↦ (B.rad t x ^ 3)⁻¹) = fun t x ↦
        (B.rad t x)⁻¹ * (B.rad t x)⁻¹ * (B.rad t x)⁻¹ := by
      grind
    rw [heq]
    refine Layer.nodeRows_mono h3 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
    rw [hW, hθ]
  · have hrc := Layer.nodeRows_time (nodeRows_weights_rc_aux p K hwf hBT hL1 hPL ht₁ ht₁τ hc) mt
    have hrc' : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.rc t) (i + 1) mt
        (fun j m _ ↦ (g.r₀ + g.R₀ + 1) * W ^ m * (Layer.rowG c j * (θ * L) ^ j)) := by
      refine Layer.nodeRows_mono hrc le_rfl le_rfl fun j _ m _ t _ ↦ ?_
      have hG : 0 ≤ Layer.rowG c j := by unfold Layer.rowG; positivity
      have hθL : L ^ j ≤ (θ * L) ^ j := pow_le_pow_left₀ hL0 (le_mul_of_one_le_left hL0 hθ1) j
      have hW1 : (1 : ℝ) ≤ W := by
        rw [hW, mul_one]
        have h12 : (1 : ℝ) ≤ c ^ 12 := one_le_pow₀ hc1
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by nlinarith) hκ1)
            (one_le_pow₀ (by norm_num))
      have hWm : (1 : ℝ) ≤ W ^ m := one_le_pow₀ hW1
      split_ifs
      · calc (g.r₀ + g.R₀ + 1) * (Layer.rowG c j * L ^ j) ≤
              (g.r₀ + g.R₀ + 1) * (Layer.rowG c j * (θ * L) ^ j) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθL hG) (by positivity)
          _ = (g.r₀ + g.R₀ + 1) * 1 * (Layer.rowG c j * (θ * L) ^ j) := by ring
          _ ≤ (g.r₀ + g.R₀ + 1) * W ^ m * (Layer.rowG c j * (θ * L) ^ j) := by gcongr
      · positivity
    have h2 := Layer.nodeRows_shp_mul ht₁τ hc (fun _ ↦ by positivity) (fun _ ↦ hδ0) hW0 le_rfl hW0
        le_rfl (by positivity) le_rfl
      (by positivity) le_rfl hrc' hinv'
    have heq : (fun t x ↦ B.rc t / B.rad t x) = fun t x ↦ B.rc t * (B.rad t x)⁻¹ := by rfl
    rw [heq]
    refine Layer.nodeRows_mono h2 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
    rw [hW, hθ]

/-- Node time rows of the radial weights at the node: `1 / r`, `r_c / r`, `1 / r³` and their Taylor
polynomials have node time rows `c ^ k (c ^ k) ^ m rowG (c ^ k) j (c ^ k L) ^ j`. -/
theorem nodeRows_weights_ring (g : RingGeom) (β Cg : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ c₀ : ℝ, 2 ≤ c₀ ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (c : ℝ), c₀ ≤ c → ∀ (jm : ℕ), jm ≤ i + 1 →
      ∀ (mt : ℕ), mt ≤ 4 * p.M + 4 + p.M * (2 * p.M + 2) →
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMinvR p.M t x) jm mt
          (fun j m _ ↦ (c ^ k) * (c ^ k) ^ m * (Layer.rowG (c ^ k) j * (c ^ k * L) ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMrcOverR p.M t x - 1) jm mt
          (fun j m _ ↦
            if 1 ≤ m then (c ^ k) * (c ^ k) ^ m * (Layer.rowG (c ^ k) j * (c ^ k * L) ^ j) else 0) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMinvR3 p.M t x) jm mt
          (fun j m _ ↦ (c ^ k) * (c ^ k) ^ m * (Layer.rowG (c ^ k) j * (c ^ k * L) ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (B.rad t x)⁻¹) jm mt
          (fun j m _ ↦ (c ^ k) * (c ^ k) ^ m * (Layer.rowG (c ^ k) j * (c ^ k * L) ^ j)) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, 2, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  have hr0 := g.r₀_pos
  have hR0 := g.R₀_pos
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨mtW, hmtW⟩ : ∃ mtW : ℕ, mtW = 4 * M₀ + 4 + M₀ * (2 * M₀ + 2) := ⟨_, rfl⟩
  set κ₀ : ℝ := 2 * (g.r₀ + g.R₀ + 2) / g.r₀ with hκ₀
  have hκ1 : 1 ≤ κ₀ := by rw [hκ₀, le_div_iff₀ hr0]; linarith
  set Q : ℝ := 9 * ((g.r₀ / 2)⁻¹) ^ 3 + 3 * (g.r₀ + g.R₀ + 1) * (g.r₀ / 2)⁻¹ + (g.r₀ / 2)⁻¹ +
      144 * κ₀ * 4 ^ mtW + 3 * κ₀ with hQ
  have hδ0 : 0 ≤ (g.r₀ / 2)⁻¹ := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, k₁ = Nat.ceil Q + 1 := ⟨_, rfl⟩
  have hQk : Q ≤ 2 ^ k₁ := by
    have h1 : Q ≤ Nat.ceil Q := Nat.le_ceil Q
    have h2 : ((Nat.ceil Q : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil Q) := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    have h3 : (2 : ℝ) ^ (Nat.ceil Q) ≤ 2 ^ k₁ := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  refine ⟨12 + k₁, by omega, 2, le_rfl, 0, ?_⟩
  intro p hpβ _ κ B R K Nprev hRH _ i L hBT hPL t₁ bbar ht₁ ht₁τ _ c hc jm hjm mt hmt
  have hM : p.M = M₀ := by rw [hM₀]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  have hmt' : mt ≤ mtW := by rw [hmtW, ← hM]; exact hmt
  have hMmt : p.M ≤ mtW := by rw [hmtW, ← hM]; nlinarith
  have hwf := hRH.wf
  have hNp : 0 < Nprev := zero_lt_one.trans_le hRH.gauge.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hP1 : 1 ≤ K.P := Layer.S4Const.P_one K
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := by linarith
  have hc1 : 1 ≤ c := by linarith
  set ck : ℝ := c ^ (12 + k₁) with hck
  have hc12 : (1 : ℝ) ≤ c ^ 12 := one_le_pow₀ hc1
  have h2k : (2 : ℝ) ^ k₁ ≤ c ^ k₁ := pow_le_pow_left₀ (by norm_num) hc k₁
  have hckQ : c ^ 12 * Q ≤ ck := by
    rw [hck, pow_add]; exact mul_le_mul_of_nonneg_left (hQk.trans h2k) (by positivity)
  have hQck : Q ≤ ck := le_trans (by nlinarith) hckQ
  have hcck : c ≤ ck := by rw [hck]; exact le_self_pow₀ hc1 (by omega)
  have hs1 : 0 ≤ 9 * ((g.r₀ / 2)⁻¹) ^ 3 := by positivity
  have hs2 : 0 ≤ 3 * (g.r₀ + g.R₀ + 1) * (g.r₀ / 2)⁻¹ := by positivity
  have hs4 : 0 ≤ 144 * κ₀ * 4 ^ mtW := by positivity
  have hQ1 : 9 * ((g.r₀ / 2)⁻¹) ^ 3 ≤ Q := by rw [hQ]; linarith
  have hQ2 : 3 * (g.r₀ + g.R₀ + 1) * (g.r₀ / 2)⁻¹ ≤ Q := by rw [hQ]; linarith
  have hQ3 : (g.r₀ / 2)⁻¹ ≤ Q := by rw [hQ]; linarith
  have hQ4 : 144 * κ₀ * 4 ^ mtW ≤ Q := by rw [hQ]; linarith
  have hQ5 : 3 * κ₀ ≤ Q := by rw [hQ]; linarith
  have hgrad : ∀ mt₀, mt₀ ≤ mtW → ∀ (a : ℝ), 0 ≤ a → a ≤ 4 →
      a * (36 * c ^ 12 * κ₀ * 4 ^ mt₀ * 1) ≤ ck := by
    intro mt₀ hmt₀ a _ ha4
    have h4' : (4 : ℝ) ^ mt₀ ≤ 4 ^ mtW := pow_le_pow_right₀ (by norm_num) hmt₀
    calc a * (36 * c ^ 12 * κ₀ * 4 ^ mt₀ * 1) ≤ 4 * (36 * c ^ 12 * κ₀ * 4 ^ mtW * 1) := by
          gcongr
      _ = c ^ 12 * (144 * κ₀ * 4 ^ mtW) := by ring
      _ ≤ c ^ 12 * Q := mul_le_mul_of_nonneg_left hQ4 (by positivity)
      _ ≤ ck := hckQ
  have hrate : 3 * c ^ 6 * κ₀ * L ≤ ck * L := by
    refine mul_le_mul_of_nonneg_right ?_ hL0
    have hc6 : c ^ 6 ≤ c ^ 12 := pow_le_pow_right₀ hc1 (by norm_num)
    calc 3 * c ^ 6 * κ₀ = c ^ 6 * (3 * κ₀) := by ring
      _ ≤ c ^ 12 * Q := mul_le_mul hc6 hQ5 (by positivity) (by positivity)
      _ ≤ ck := hckQ
  have hrowG : ∀ j, Layer.rowG c j ≤ Layer.rowG ck j :=
    fun j ↦ Layer.timeRows_solOp_aux_rowG_mono hc1 hcck j
  have hG0 : ∀ j, 0 ≤ Layer.rowG c j := fun j ↦ by unfold Layer.rowG; positivity
  have hGk0 : ∀ j, 0 ≤ Layer.rowG ck j := fun j ↦ by unfold Layer.rowG; positivity
  have dom : ∀ (a Λ R : ℝ) (j m : ℕ), 0 ≤ a → a ≤ ck → 0 ≤ Λ → Λ ≤ ck → 0 ≤ R → R ≤ ck * L →
      a * Λ ^ m * (Layer.rowG c j * R ^ j) ≤ ck * ck ^ m * (Layer.rowG ck j * (ck * L) ^ j) := by
    intro a Λ R j m _ ha hΛ0 hΛ hR0 hR
    have h1 : a * Λ ^ m ≤ ck * ck ^ m :=
      mul_le_mul ha (pow_le_pow_left₀ hΛ0 hΛ m) (by positivity) (by positivity)
    have h2 : Layer.rowG c j * R ^ j ≤ Layer.rowG ck j * (ck * L) ^ j :=
      mul_le_mul (hrowG j) (pow_le_pow_left₀ hR0 hR j) (by positivity) (hGk0 j)
    exact mul_le_mul h1 h2 (by have := hG0 j; positivity) (by positivity)
  have hinv := nodeRows_weights_inv_aux p K hwf hBT hL1 hPL ht₁' ht₁τ hc
  obtain ⟨hinv3, hrc⟩ := nodeRows_weights_prod_aux p K hwf hBT hL1 hPL ht₁' ht₁τ hc p.M
  have hinvM := hinv p.M
  have hinvmt := hinv mt
  simp only [← hκ₀] at hinvM hinv3 hrc hinvmt
  have hW1 : 36 * c ^ 12 * κ₀ * 4 ^ p.M * 1 ≤ ck := by
    have := hgrad p.M hMmt 1 zero_le_one (by norm_num); linarith
  have hW2 : 2 * (36 * c ^ 12 * κ₀ * 4 ^ p.M * 1) ≤ ck := by
    have := hgrad p.M hMmt 2 (by norm_num) (by norm_num); linarith
  have hW4 : 2 * (2 * (36 * c ^ 12 * κ₀ * 4 ^ p.M * 1)) ≤ ck := by
    have := hgrad p.M hMmt 4 (by norm_num) le_rfl; linarith
  have hWmt : 36 * c ^ 12 * κ₀ * 4 ^ mt * 1 ≤ ck := by
    have := hgrad mt hmt' 1 zero_le_one (by norm_num); linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hT := nodeRows_taylorTrunc_aux ht₁τ hinvM
        (fun j _ _ ↦ by have := hG0 j; positivity) p.M le_rfl mt
    refine Layer.nodeRows_mono hT hjm le_rfl fun j _ m _ t _ ↦ ?_
    split_ifs
    · exact dom _ _ _ j m hδ0 (hQ3.trans hQck) (by positivity) hW1 (by positivity) hrate
    · have := hGk0 j; positivity
  · have hT := nodeRows_taylorTrunc_aux ht₁τ hrc
        (fun j _ _ ↦ by have := hG0 j; positivity) p.M le_rfl mt
    have hsub : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ B.PMrcOverR p.M t x - 1) (i + 1) mt
        (fun j m _ ↦ (if m ≤ p.M then (3 * c ^ 6 * ((g.r₀ + g.R₀ + 1) * (g.r₀ / 2)⁻¹)) *
          (2 * (36 * c ^ 12 * κ₀ * 4 ^ p.M * 1)) ^ m *
            (Layer.rowG c j * (3 * c ^ 6 * κ₀ * L) ^ j) else 0) +
          (if m = 0 then 1 * (Layer.rowG c j * L ^ j) else 0)) := by
      have hone : Layer.FunTimeRows (Icc t₁ B.τ) (fun _ : ℝ ↦ (-1 : ℝ)) (i + 1) (fun j ↦
          1 * (Layer.rowG c j * L ^ j)) := by
        refine ⟨contDiffOn_const, fun j' _ t _ ↦ ?_⟩
        have hG1 : (1 : ℝ) ≤ Layer.rowG c j' * L ^ j' :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) (one_le_pow₀ hL1)
        rcases Nat.eq_zero_or_pos j' with h0 | hpos
        · subst h0; simp; linarith
        · rw [iteratedDerivWithin_const]; simp [hpos.ne']; linarith
      have hadd := Layer.nodeRows_add ht₁τ hT (Layer.nodeRows_time hone mt)
      have heq : (fun t x ↦ B.PMrcOverR p.M t x - 1) = fun t x ↦
          Analysis.taylorTrunc p.M (fun x ↦ B.rc t / B.rad t x) x + (-1 : ℝ) := by
        rfl
      rw [heq]; exact hadd
    have h0 : ∀ t ∈ Icc t₁ B.τ, B.PMrcOverR p.M t 0 - 1 = 0 := by
      intro t ht
      have hrc0 : B.rad t 0 = B.rc t := by
        simp only [NodeBackground.rad, NodeBackground.rc, RingGeom.radN, RingGeom.rc, add_zero]
      have hrcpos : 0 < B.rc t := by
        have h1 : |B.xc t 1| ≤ ‖B.xc t‖ := by
          have := PiLp.norm_apply_le (B.xc t) 1; rwa [Real.norm_eq_abs] at this
        have h2 := abs_le.mp (h1.trans (hwf.node_ok t (Icc_subset_Icc_left ht₁' ht)))
        simp only [NodeBackground.rc, RingGeom.rc, RingGeom.rad, Ring3D.rr]; linarith [g.R₀_le]
      change Analysis.taylorTrunc p.M (fun x ↦ B.rc t / B.rad t x) 0 - 1 = 0
      rw [node_column_ring_s_cyl_2_aux_tT0, hrc0, div_self hrcpos.ne', sub_self]
    have hv := nodeRows_weights_vanish0_aux hsub h0
    refine Layer.nodeRows_mono hv hjm le_rfl fun j _ m _ t _ ↦ ?_
    by_cases hm1 : 1 ≤ m
    · rw [ite_eq_left hm1, ite_eq_left hm1, ite_eq_right (show ¬ (m = 0) by omega)]
      split_ifs
      · rw [add_zero]
        refine dom _ _ _ j m (by positivity) ?_ (by positivity) hW2 (by positivity) hrate
        calc 3 * c ^ 6 * ((g.r₀ + g.R₀ + 1) * (g.r₀ / 2)⁻¹) =
              c ^ 6 * (3 * (g.r₀ + g.R₀ + 1) * (g.r₀ / 2)⁻¹) := by ring
          _ ≤ c ^ 12 * Q := mul_le_mul (pow_le_pow_right₀ hc1 (by norm_num)) hQ2 (by positivity)
              (by positivity)
          _ ≤ ck := hckQ
      · simp only [add_zero]; have := hGk0 j; positivity
    · rw [ite_eq_right hm1, ite_eq_right hm1]
  · have hT := nodeRows_taylorTrunc_aux ht₁τ hinv3
        (fun j _ _ ↦ by have := hG0 j; positivity) p.M le_rfl mt
    refine Layer.nodeRows_mono hT hjm le_rfl fun j _ m _ t _ ↦ ?_
    split_ifs
    · refine dom _ _ _ j m (by positivity) ?_ (by positivity) hW4 (by positivity) hrate
      calc 3 * c ^ 6 * (3 * c ^ 6 * ((g.r₀ / 2)⁻¹ * (g.r₀ / 2)⁻¹) * (g.r₀ / 2)⁻¹) =
            c ^ 12 * (9 * ((g.r₀ / 2)⁻¹) ^ 3) := by ring
        _ ≤ c ^ 12 * Q := mul_le_mul_of_nonneg_left hQ1 (by positivity)
        _ ≤ ck := hckQ
    · have := hGk0 j; positivity
  · refine Layer.nodeRows_mono hinvmt hjm le_rfl fun j _ m _ t _ ↦ ?_
    exact dom _ _ _ j m hδ0 (hQ3.trans hQck) (by positivity) hWmt (by positivity) hrate

/-- Function time rows on a window restrict to a subwindow. -/
theorem funRows_restrict_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a a' b : ℝ}
    (hab : a' < b) (haa : a ≤ a') {jm : ℕ} {γ : ℕ → ℝ} (hf : Layer.FunTimeRows (Icc a b) f jm γ) :
    Layer.FunTimeRows (Icc a' b) f jm γ := by
  refine ⟨hf.1.mono (Icc_subset_Icc_left haa), fun j' hj' t ht ↦ ?_⟩
  rw [Layer.timeRows_solOp_aux_sub haa hab hf.1 j' ht]
  exact hf.2 j' hj' t (Icc_subset_Icc_left haa ht)

/-- The amplitude terms are smooth on an open set where `N² |∇φ|²` and `r` do not vanish. -/
private theorem nodeRows_vM_recipe_ring_aux_aRing_smooth {S : Set R2} (hS : IsOpen S)
    (rg : RingGeom)
    (xc : R2) (N : ℝ)
    {φ g : R2 → ℝ} (hφ : ContDiffOn ℝ ∞ φ S) (hg : ContDiffOn ℝ ∞ g S)
    (hne : ∀ x ∈ S, N ^ 2 * Layer.gradSq φ x ≠ 0)
    (hr : ∀ x ∈ S, rg.radN xc x ≠ 0) : ∀ k, ContDiffOn ℝ ∞ (aRing rg xc N φ g k) S := by
  have hpd : ∀ i, ContDiffOn ℝ ∞ (pd i φ) S := fun i ↦ Evolution.cnormOn_add_le_aux_smooth hS hφ [i]
  have hD : ContDiffOn ℝ ∞ (fun x ↦ (((N ^ 2 * Layer.gradSq φ x : ℝ)) : ℂ)) S := by
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul ?_)
    unfold Layer.gradSq
    exact ((hpd 0).pow 2).add ((hpd 1).pow 2)
  have hDne : ∀ x ∈ S, (((N ^ 2 * Layer.gradSq φ x : ℝ)) : ℂ) ≠ 0 := fun x hx ↦ by
    rw [Complex.ofReal_ne_zero]; exact hne x hx
  have hinv : ContDiffOn ℝ ∞ (fun x ↦ ((((N ^ 2 * Layer.gradSq φ x : ℝ)) : ℂ))⁻¹) S := hD.inv hDne
  obtain ⟨hrad, -⟩ := contDiff_radN_affine rg xc
  have hrinv : ContDiffOn ℝ ∞ (fun x ↦ (((rg.radN xc x)⁻¹ : ℝ) : ℂ)) S :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hrad.contDiffOn.inv hr)
  intro k
  induction k with
  | zero =>
    have h : ContDiffOn ℝ ∞ (fun x ↦
        ((rg.radN xc x * g x : ℝ) : ℂ) / ((N ^ 2 * Layer.gradSq φ x : ℝ) : ℂ)) S :=
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hrad.contDiffOn.mul hg)).mul hinv).congr
        fun y _ ↦ by
        rfl
    exact h
  | succ k ih =>
    have hlapr : ContDiffOn ℝ ∞ (fun x ↦ Layer.lap φ x) S := by
      unfold Layer.lap
      exact (Evolution.cnormOn_add_le_aux_smooth hS (hpd 0) [0]).add
          (Evolution.cnormOn_add_le_aux_smooth hS (hpd 1) [1])
    have hlapφ : ContDiffOn ℝ ∞ (fun x ↦ (Layer.lap φ x : ℂ)) S :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hlapr
    have h0 := Layer.parA_node_recursion_aux_pdC_smooth hS ih 0
    have h1 := Layer.parA_node_recursion_aux_pdC_smooth hS ih 1
    have hφ1 : ContDiffOn ℝ ∞ (fun x ↦ (pd 1 φ x : ℂ)) S :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (hpd 1)
    have hT : ContDiffOn ℝ ∞ (Layer.parT N φ (aRing rg xc N φ g k)) S := by
      unfold Layer.parT Layer.lapC
      have h00 := Layer.parA_node_recursion_aux_pdC_smooth hS h0 0
      have h11 := Layer.parA_node_recursion_aux_pdC_smooth hS h1 1
      have hφ0 : ContDiffOn ℝ ∞ (fun x ↦ (pd 0 φ x : ℂ)) S :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn (hpd 0)
      exact ((h00.add h11).add (contDiffOn_const.mul ((hφ0.mul h0).add (hφ1.mul h1)))).add
        ((contDiffOn_const.mul ih).mul hlapφ)
    have hTL : ContDiffOn ℝ ∞ (TLop rg xc N φ (aRing rg xc N φ g k)) S := by
      unfold TLop
      exact hT.sub (hrinv.mul (h1.add ((contDiffOn_const.mul hφ1).mul ih)))
    have h : ContDiffOn ℝ ∞ (fun x ↦
        TLop rg xc N φ (aRing rg xc N φ g k) x / ((N ^ 2 * Layer.gradSq φ x : ℝ) : ℂ)) S :=
      (hTL.mul hinv).congr fun y _ ↦ by rw [div_eq_mul_inv]
    exact h

/-- The real part of the amplitude recursion written out: `Re a_{k+1}` in terms of the derivatives
of `a_k`, the phase and the curvature term. -/
theorem nodeRows_vM_recipe_ring_aux_recursionR {S : Set R2} (hS : IsOpen S) (rg : RingGeom)
    (xc : R2) (N : ℝ)
    {φ g : R2 → ℝ} (hφ : ContDiffOn ℝ ∞ φ S) (hg : ContDiffOn ℝ ∞ g S)
    (hne : ∀ x ∈ S, N ^ 2 * Layer.gradSq φ x ≠ 0)
    (hr : ∀ x ∈ S, rg.radN xc x ≠ 0) {x : R2} (hx : x ∈ S) (k : ℕ) :
    (aRing rg xc N φ g 0 x).re = rg.radN xc x * g x * (N ^ 2 * Layer.gradSq φ x)⁻¹ ∧
    (aRing rg xc N φ g 0 x).im = 0 ∧
    (aRing rg xc N φ g (k + 1) x).re =
      ((Layer.lap (fun y ↦ (aRing rg xc N φ g k y).re) x
        - 2 * N * (pd 0 φ x * pd 0 (fun y ↦ (aRing rg xc N φ g k y).im) x
          + pd 1 φ x * pd 1 (fun y ↦ (aRing rg xc N φ g k y).im) x)
        - N * (aRing rg xc N φ g k x).im * Layer.lap φ x)
        - (rg.radN xc x)⁻¹ * (pd 1 (fun y ↦ (aRing rg xc N φ g k y).re) x -
          N * pd 1 φ x * (aRing rg xc N φ g k x).im))
        * (N ^ 2 * Layer.gradSq φ x)⁻¹ ∧
    (aRing rg xc N φ g (k + 1) x).im =
      ((Layer.lap (fun y ↦ (aRing rg xc N φ g k y).im) x
        + 2 * N * (pd 0 φ x * pd 0 (fun y ↦ (aRing rg xc N φ g k y).re) x
          + pd 1 φ x * pd 1 (fun y ↦ (aRing rg xc N φ g k y).re) x)
        + N * (aRing rg xc N φ g k x).re * Layer.lap φ x)
        - (rg.radN xc x)⁻¹ * (pd 1 (fun y ↦ (aRing rg xc N φ g k y).im) x +
          N * pd 1 φ x * (aRing rg xc N φ g k x).re))
        * (N ^ 2 * Layer.gradSq φ x)⁻¹ := by
  have hk := nodeRows_vM_recipe_ring_aux_aRing_smooth hS rg xc N hφ hg hne hr k
  have hkd : DifferentiableAt ℝ (aRing rg xc N φ g k) x :=
    (hk.differentiableOn (by simp) x hx).differentiableAt (hS.mem_nhds hx)
  obtain ⟨r00, i00⟩ := Layer.parA_node_recursion_aux_re_pdC2 hS hk 0 0 hx
  obtain ⟨r11, i11⟩ := Layer.parA_node_recursion_aux_re_pdC2 hS hk 1 1 hx
  obtain ⟨r0, i0⟩ := Layer.piece_smooth_auxReIm hkd 0
  obtain ⟨r1, i1⟩ := Layer.piece_smooth_auxReIm hkd 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (((rg.radN xc x * g x : ℝ) : ℂ) / ((N ^ 2 * Layer.gradSq φ x : ℝ) : ℂ)).re = _
    rw [← Complex.ofReal_div, Complex.ofReal_re, div_eq_mul_inv]
  · change (((rg.radN xc x * g x : ℝ) : ℂ) / ((N ^ 2 * Layer.gradSq φ x : ℝ) : ℂ)).im = 0
    rw [← Complex.ofReal_div, Complex.ofReal_im]
  · change (TLop rg xc N φ (aRing rg xc N φ g k) x / ((N ^ 2 * Layer.gradSq φ x : ℝ) : ℂ)).re = _
    rw [Complex.div_ofReal_re, div_eq_mul_inv]
    congr 1
    unfold TLop Layer.parT Layer.lapC Layer.lap
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, r00, r11, r0, r1, i0, i1,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  · change (TLop rg xc N φ (aRing rg xc N φ g k) x / ((N ^ 2 * Layer.gradSq φ x : ℝ) : ℂ)).im = _
    rw [Complex.div_ofReal_im, div_eq_mul_inv]
    congr 1
    unfold TLop Layer.parT Layer.lapC Layer.lap
    simp only [Complex.add_re, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, i00, i11, r0, r1, i0, i1,
      Complex.re_ofNat, Complex.im_ofNat]
    ring

end Layer
end Ring
end EulerBlowup
