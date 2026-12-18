/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.TangentCone.Prod
import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.TimeIntegral
import BoussinesqBlowup.Basic
import BoussinesqBlowup.Kit.SmoothODE
import Mathlib.Analysis.Calculus.Deriv.Prod

public import BoussinesqBlowup.Layer.TimeRates.NodesB.ErrorRows
import CAS.CEGA

/-!
# Node jets through the propagator and the Duhamel integral

Defines the node jets of an evolved piece and of a Duhamel term, `LayerKin.solOpNodeVec` and
`LayerKin.duhamelNodeVec`, and shows that they are the propagated transported jets and their time
integrals (`LayerKin.iterPartial_solOp`, `LayerKin.iterPartial_duhamel`). Bounds on the generator
give time rows for them (`LayerKin.duhamelNodeVec_timeRows`, `nodeRows_duhamel`), which yield the
node rows of the main piece (`nodeRows_mainPiece`) and of the Duhamel term of a source after the
ramp (`nodeRows_nextPiece`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- The node jets of the data of harmonic `l` and slot `q` at time `s`, carried to time `t` by the
label flow: the vector of `∂^w` at the origin of the temperature coefficient of `H` at time `s`
composed with `Φ(s, t)`, and of the vorticity coefficient composed with `Φ(s, t)` and divided by
`νl`. -/
def LayerKin.solOpNodeVec (K : LayerKin) (νl : ℝ) (H : Pres2) (l : ℕ) (q : Fin 2)
    (w : List (Fin 2)) (s t : ℝ) : R2 :=
  (iteratedPartialDeriv w (fun x ↦ H.th.coef l q s (K.Phi s t x)) 0) • e 0 +
    (iteratedPartialDeriv w (fun x ↦ H.om.coef l q s (K.Phi s t x) / νl) 0) • e 1

/-- The node jets of the Duhamel term at time `t`: `∫_(t_in)^t R̂(t, s)` applied to the transported
jets `solOpNodeVec` of the data at time `s`. -/
@[expose] def LayerKin.duhamelNodeVec (K : LayerKin) (νl : ℝ) (H : Pres2) (l : ℕ) (q : Fin 2)
    (w : List (Fin 2)) (t : ℝ) : R2 :=
  ∫ s in K.B.tIn..t, K.Rhat t s (K.solOpNodeVec νl H l q w s t)

/-- The node jets of the solution operator are the propagator applied to the transported jets. -/
private theorem LayerKin.iterPartial_solOp (K : LayerKin) (N s : ℝ) (H : Pres2) (l : ℕ) (q : Fin 2)
    (hθ : ContDiff ℝ ∞ (H.th.coef l q s)) (hω : ContDiff ℝ ∞ (H.om.coef l q s))
    (w : List (Fin 2)) (t : ℝ) :
    iteratedPartialDeriv w ((K.solOp N s H).th.g l q t) 0 =
      K.Rhat t s (K.solOpNodeVec (K.B.nu K.κ N * l) H l q w s t) 0 ∧
    iteratedPartialDeriv w ((K.solOp N s H).om.g l q t) 0 =
      (K.B.nu K.κ N * l) * K.Rhat t s (K.solOpNodeVec (K.B.nu K.κ N * l) H l q w s t) 1 := by
  set νl := K.B.nu K.κ N * l
  set a : R2 → ℝ := fun x ↦ H.th.coef l q s (K.Phi s t x)
  set b : R2 → ℝ := fun x ↦ H.om.coef l q s (K.Phi s t x) / νl
  have haC : ContDiff ℝ (w.length : ℕ) a :=
    (hθ.comp (K.Phi s t).contDiff).of_le (by exact_mod_cast le_top)
  have hbC : ContDiff ℝ (w.length : ℕ) b :=
    ((hω.comp (K.Phi s t).contDiff).div_const νl).of_le (by exact_mod_cast le_top)
  have hexp : ∀ (k : Fin 2) (u v : ℝ), K.Rhat t s (u • e 0 + v • e 1) k = (K.Rhat t s (e 0)) k * u +
      (K.Rhat t s (e 1)) k * v := by
    intro k u v
    rw [map_add, map_smul, map_smul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hth' : (K.solOp N s H).th.g l q t = fun x ↦
      (K.Rhat t s (e 0)) 0 * a x + (K.Rhat t s (e 1)) 0 * b x := by
    funext x
    change (K.solOpPair νl (H.th.coef l q s) (H.om.coef l q s) s t).1 x = _
    simp only [LayerKin.solOpPair, LayerKin.backLabel]
    exact hexp 0 _ _
  have hom' : (K.solOp N s H).om.g l q t = fun x ↦
      νl * ((K.Rhat t s (e 0)) 1 * a x + (K.Rhat t s (e 1)) 1 * b x) := by
    funext x
    change (K.solOpPair νl (H.th.coef l q s) (H.om.coef l q s) s t).2 x = _
    simp only [LayerKin.solOpPair, LayerKin.backLabel]
    rw [hexp 1]
  have hlin : ∀ c₀ c₁ : ℝ, iteratedPartialDeriv w (fun x ↦ c₀ * a x + c₁ * b x) 0 =
      c₀ * iteratedPartialDeriv w a 0 + c₁ * iteratedPartialDeriv w b 0 := by
    intro c₀ c₁
    rw [Analysis.iterPartial_add (contDiff_const.mul haC) (contDiff_const.mul hbC) w le_rfl]
    simp only [Analysis.iterPartial_const_mul]
  refine ⟨?_, ?_⟩
  · rw [hth', hlin, LayerKin.solOpNodeVec, hexp 0]
  · have hc := congrFun (Analysis.iterPartial_const_mul νl
      (fun y ↦ (K.Rhat t s (e 0)) 1 * a y + (K.Rhat t s (e 1)) 1 * b y) w) 0
    beta_reduce at hc
    rw [hom', hc, hlin, LayerKin.solOpNodeVec, hexp 1]

/-- A bound on the transported jets of the data. -/
private theorem LayerKin.norm_solOpNodeVec_le (K : LayerKin) (νl : ℝ) (H : Pres2) (l : ℕ)
    (q : Fin 2) (w : List (Fin 2)) (s t : ℝ) (hθ : ContDiff ℝ ∞ (H.th.coef l q s))
    (hω : ContDiff ℝ ∞ (H.om.coef l q s))
    (Sθ Sω : ℝ) (hSθ : ∀ c : Fin w.length → Fin 2,
      |iteratedPartialDeriv (List.ofFn c) (H.th.coef l q s) 0| ≤ Sθ)
    (hSω : ∀ c : Fin w.length → Fin 2,
      |iteratedPartialDeriv (List.ofFn c) (H.om.coef l q s) 0| ≤ Sω) :
    ‖K.solOpNodeVec νl H l q w s t‖ ≤ (2 * ‖K.Phi s t‖) ^ w.length * (Sθ + |νl|⁻¹ * Sω) := by
  set L := K.Phi s t
  have hm : ∀ (f : R2 → ℝ), ContDiff ℝ ∞ f → ∀ S : ℝ,
      (∀ c : Fin w.length → Fin 2, |iteratedPartialDeriv (List.ofFn c) f 0| ≤ S) →
      |iteratedPartialDeriv w (fun x ↦ f (L x)) 0| ≤ (2 * ‖L‖) ^ w.length * S := by
    intro f hf S hS
    have hfn : ContDiff ℝ (w.length : ℕ) f := hf.of_le (by exact_mod_cast le_top)
    rw [nodeJet_transport_aux_iter L f hfn w le_rfl 0, map_zero]
    have hent : ∀ (i : Fin w.length) (k : Fin 2), |(L (e (w.get i))) k| ≤ ‖L‖ := fun i k ↦ by
      have h1 := PiLp.norm_apply_le (L (e (w.get i))) k
      rw [Real.norm_eq_abs] at h1
      refine h1.trans ((L.le_opNorm _).trans ?_)
      have h3 : ‖(e (w.get i) : R2)‖ = 1 := by simp [e]
      rw [h3, mul_one]
    have hterm : ∀ c : Fin w.length → Fin 2,
        |(∏ i, (L (e (w.get i))) (c i)) * iteratedPartialDeriv (List.ofFn c) f 0| ≤
            ‖L‖ ^ w.length * S := by
      intro c
      rw [abs_mul, Finset.abs_prod]
      refine mul_le_mul ?_ (hS c) (abs_nonneg _) (by positivity)
      calc ∏ i, |(L (e (w.get i))) (c i)| ≤ ∏ _i : Fin w.length, ‖L‖ :=
            Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ hent i (c i))
        _ = ‖L‖ ^ w.length := by simp
    calc |∑ c : Fin w.length →
          Fin 2, (∏ i, (L (e (w.get i))) (c i)) * iteratedPartialDeriv (List.ofFn c) f 0|
        ≤ ∑ c : Fin w.length → Fin 2,
          |(∏ i, (L (e (w.get i))) (c i)) * iteratedPartialDeriv (List.ofFn c) f 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c : Fin w.length → Fin 2, ‖L‖ ^ w.length * S := Finset.sum_le_sum fun c _ ↦ hterm c
      _ = (2 * ‖L‖) ^ w.length * S := by cas
  have hA := hm (H.th.coef l q s) hθ Sθ hSθ
  have hBfun : (fun x ↦ H.om.coef l q s (L x) / νl) = fun x ↦ νl⁻¹ * H.om.coef l q s (L x) := by
    grind
  have hB : |iteratedPartialDeriv w (fun x ↦ H.om.coef l q s (L x) / νl) 0| ≤
      |νl|⁻¹ * ((2 * ‖L‖) ^ w.length * Sω) := by
    rw [hBfun, Analysis.iterPartial_const_mul, abs_mul, abs_inv]
    exact mul_le_mul_of_nonneg_left (hm (H.om.coef l q s) hω Sω hSω) (by positivity)
  have he0 : ‖(e 0 : R2)‖ = 1 := by simp [e]
  have he1 : ‖(e 1 : R2)‖ = 1 := by simp [e]
  unfold LayerKin.solOpNodeVec
  calc ‖(iteratedPartialDeriv w (fun x ↦ H.th.coef l q s (L x)) 0) • (e 0 : R2) +
          (iteratedPartialDeriv w (fun x ↦ H.om.coef l q s (L x) / νl) 0) • e 1‖
      ≤ ‖(iteratedPartialDeriv w (fun x ↦ H.th.coef l q s (L x)) 0) • (e 0 : R2)‖ +
          ‖(iteratedPartialDeriv w (fun x ↦ H.om.coef l q s (L x) / νl) 0) • (e 1 : R2)‖ :=
            norm_add_le _ _
    _ = |iteratedPartialDeriv w (fun x ↦ H.th.coef l q s (L x)) 0| +
          |iteratedPartialDeriv w (fun x ↦ H.om.coef l q s (L x) / νl) 0| := by
        rw [norm_smul, norm_smul, he0, he1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (2 * ‖L‖) ^ w.length * Sθ + |νl|⁻¹ * ((2 * ‖L‖) ^ w.length * Sω) := add_le_add hA hB
    _ = (2 * ‖L‖) ^ w.length * (Sθ + |νl|⁻¹ * Sω) := by ring

/-- Space derivatives of a jointly smooth family `g a x` stay jointly smooth in the parameter `a`
and the point. -/
private theorem duhamel_nodeJets_aux_iter {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {A : Set α}
    (hA : UniqueDiffOn ℝ A) {g : α → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : α × R2 ↦ g z.1 z.2) (A ×ˢ univ)) :
    ∀ w : List (Fin 2), ContDiffOn ℝ ∞ (fun z : α × R2 ↦
      iteratedPartialDeriv w (g z.1) z.2) (A ×ˢ univ)
  | [] => hg
  | i :: w =>
      piece_jointSmooth_auxJ_pderiv hA i (g := fun a ↦
        iteratedPartialDeriv w (g a)) (duhamel_nodeJets_aux_iter hA hg w)

/-- The jets `∂^w (g a)(0)` at the node of a jointly smooth family are smooth in the parameter
`a`. -/
private theorem duhamel_nodeJets_aux_node {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {A : Set α}
    (hA : UniqueDiffOn ℝ A) {g : α → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : α × R2 ↦ g z.1 z.2) (A ×ˢ univ))
    (w : List (Fin 2)) : ContDiffOn ℝ ∞ (fun a ↦ iteratedPartialDeriv w (g a) 0) A :=
  (duhamel_nodeJets_aux_iter hA hg w).comp (contDiffOn_id.prodMk contDiffOn_const) fun _a ha ↦
    ⟨ha, mem_univ _⟩

/-- Each slice `g a` of a jointly smooth family is smooth. -/
private theorem duhamel_nodeJets_aux_slice {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {A : Set α}
    {g : α → R2 → ℝ} (hg : ContDiffOn ℝ ∞ (fun z : α × R2 ↦ g z.1 z.2) (A ×ˢ univ))
    {a : α} (ha : a ∈ A) :
    ContDiff ℝ ∞ (g a) := by
  rw [← contDiffOn_univ]
  exact hg.comp (contDiffOn_const.prodMk contDiffOn_id) fun x _ ↦ ⟨ha, mem_univ _⟩

/-- Data composed with the label flow stays jointly smooth. -/
private theorem LayerKin.contDiffOn_coef_comp_Phi (K : LayerKin)
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K.Phi p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
    {h : ℝ → R2 → ℝ} (hh : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ h z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ))
    (c : ℝ) :
    ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × R2 ↦ h z.1.2 (K.Phi z.1.2 z.1.1 z.2) / c)
      ((Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) ×ˢ univ) := by
  have hΦ' : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × R2 ↦ K.Phi z.1.2 z.1.1)
      ((Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) ×ˢ univ) :=
    hΦ.comp ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_fst)).contDiffOn
      fun z hz ↦ ⟨hz.1.2, hz.1.1⟩
  have hmap : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × R2 ↦ ((z.1.2, K.Phi z.1.2 z.1.1 z.2) : ℝ × R2))
      ((Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) ×ˢ univ) :=
    (contDiff_snd.comp contDiff_fst).contDiffOn.prodMk (hΦ'.clm_apply contDiff_snd.contDiffOn)
  exact (hh.comp hmap fun z hz ↦ ⟨hz.1.2, mem_univ _⟩).div_const c

/-- The transported jets and their propagation are jointly smooth in both times. -/
private theorem LayerKin.contDiffOn_solOpNodeVec (K : LayerKin) (hτ : K.B.tIn < K.B.τ)
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K.Phi p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
    (hRh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K.Rhat p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
    (νl : ℝ) (H : Pres2) (l : ℕ) (q : Fin 2)
    (hth : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.th.coef l q z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ))
    (hom : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.om.coef l q z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ))
    (w : List (Fin 2)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ K.solOpNodeVec νl H l q w z.2 z.1)
      (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ K.Rhat z.1 z.2 (K.solOpNodeVec νl H l q w z.2 z.1))
      (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) := by
  have hU : UniqueDiffOn ℝ (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) :=
    (uniqueDiffOn_Icc hτ).prod (uniqueDiffOn_Icc hτ)
  have ha := duhamel_nodeJets_aux_node hU (g := fun z x ↦ H.th.coef l q z.2 (K.Phi z.2 z.1 x) / 1)
    (K.contDiffOn_coef_comp_Phi hΦ hth 1) w
  have hb := duhamel_nodeJets_aux_node hU (g := fun z x ↦ H.om.coef l q z.2 (K.Phi z.2 z.1 x) / νl)
    (K.contDiffOn_coef_comp_Phi hΦ hom νl) w
  simp only [div_one] at ha
  have hV : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ K.solOpNodeVec νl H l q w z.2 z.1)
      (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) :=
    (ha.smul contDiffOn_const).add (hb.smul contDiffOn_const)
  exact ⟨hV, hRh.clm_apply hV⟩

/-- Differentiation under the time integral: for `φ` jointly smooth on `[a, b] × R2` and
`t ∈ [a, b]`, the map `x ↦ ∫_a^t φ(s, x) ds` has derivative `∫_a^t Dφ(s)(x₀) ds` at `x₀`, and the
integrand is integrable. -/
private theorem duhamel_nodeJets_aux_hasFDerivAt {φ : ℝ → R2 → ℝ} {a b : ℝ}
    (hφ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ φ z.1 z.2) (Icc a b ×ˢ univ)) {t : ℝ}
    (ht : t ∈ Icc a b) (x₀ : R2) :
    IntervalIntegrable (fun s ↦ fderiv ℝ (φ s) x₀) volume a t ∧
      HasFDerivAt (fun x ↦ ∫ s in a..t, φ s x) (∫ s in a..t, fderiv ℝ (φ s) x₀) x₀ :=
  Evolution.hasFDerivAt_intervalIntegral_of_continuousOn hφ.continuousOn
    (Kit.fderiv_slice_contDiffOn φ a b hφ).2.continuousOn
    (fun s hs x ↦ ((Kit.fderiv_slice_contDiffOn φ a b hφ).1 s hs x).differentiableAt) ht x₀

/-- Space derivatives commute with the time integral: `∂^w ∫_a^t φ(s, ·) ds = ∫_a^t ∂^w φ(s, ·) ds`
for `φ` jointly smooth. -/
private theorem duhamel_nodeJets_aux_swap {a b : ℝ} {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ (w : List (Fin 2)) {φ : ℝ → R2 → ℝ},
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ φ z.1 z.2) (Icc a b ×ˢ univ) →
      ∀ x : R2, iteratedPartialDeriv w (fun y ↦ ∫ s in a..t, φ s y) x = ∫ s in a..t,
        iteratedPartialDeriv w (φ s) x
  | [], _, _, _ => rfl
  | i :: w, φ, hφ, x => by
    have hφ' := (Kit.iterPartial_slice_contDiffOn φ a b hφ w).1
    have hfun : (iteratedPartialDeriv w fun y ↦ ∫ s in a..t, φ s y) = fun y ↦
        ∫ s in a..t, iteratedPartialDeriv w (φ s) y :=
      funext fun y ↦ duhamel_nodeJets_aux_swap ht w hφ y
    change ∂[i] (iteratedPartialDeriv w fun y ↦ ∫ s in a..t, φ s y) x =
      ∫ s in a..t, ∂[i] (iteratedPartialDeriv w (φ s)) x
    rw [hfun]
    obtain ⟨hint, hderiv⟩ := duhamel_nodeJets_aux_hasFDerivAt (φ := fun s ↦
        iteratedPartialDeriv w (φ s)) hφ' ht x
    unfold PDE.partialDeriv
    rw [hderiv.fderiv]
    have :=
      (ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single i (1 : ℝ))).intervalIntegral_comp_comm hint
    simpa using this.symm

/-- The node jets of the Duhamel term are the integrals of the propagated jets. -/
private theorem LayerKin.iterPartial_duhamel (K : LayerKin) (hτ : K.B.tIn < K.B.τ)
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K.Phi p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
    (hRh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K.Rhat p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
    (N : ℝ) (H : Pres2)
    (hth : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.th.g l sl z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ))
    (hom : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.om.g l sl z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ))
    (l : ℕ) (q : Fin 2) (w : List (Fin 2)) :
    ∀ t ∈ Icc K.B.tIn K.B.τ,
      iteratedPartialDeriv w ((K.duhamel N H).th.g l q t) 0 =
        K.duhamelNodeVec (K.B.nu K.κ N * l) H l q w t 0 ∧
      iteratedPartialDeriv w ((K.duhamel N H).om.g l q t) 0 =
        (K.B.nu K.κ N * l) * K.duhamelNodeVec (K.B.nu K.κ N * l) H l q w t 1 := by
  intro t ht
  set νl := K.B.nu K.κ N * l
  obtain ⟨hSθ, hSω⟩ := K.contDiffOn_uncurry_solOp N hΦ hRh (fun l sl ↦ hth l sl)
      (fun l sl ↦ hom l sl) l q
  have hcθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.th.coef l q z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ) :=
    piece_jointSmooth_auxJ_P_coef (fun l sl ↦ hth l sl) l q
  have hcω : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.om.coef l q z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ) :=
    piece_jointSmooth_auxJ_P_coef (fun l sl ↦ hom l sl) l q
  have hslθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (K.solOp N z.1 H).th.g l q t z.2)
      (Icc K.B.tIn K.B.τ ×ˢ univ) :=
    hSθ.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn fun z hz ↦
      ⟨⟨ht, hz.1⟩, mem_univ _⟩
  have hslω : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (K.solOp N z.1 H).om.g l q t z.2)
      (Icc K.B.tIn K.B.τ ×ˢ univ) :=
    hSω.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn fun z hz ↦
      ⟨⟨ht, hz.1⟩, mem_univ _⟩
  obtain ⟨-, hF⟩ := K.contDiffOn_solOpNodeVec hτ hΦ hRh νl H l q hcθ hcω w
  have hFc : ContinuousOn (fun s ↦ K.Rhat t s (K.solOpNodeVec νl H l q w s t))
      (Icc K.B.tIn K.B.τ) :=
    hF.continuousOn.comp (f := fun s : ℝ ↦ (t, s)) (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ ⟨ht, hs⟩
  have hIcc : uIcc K.B.tIn t ⊆ Icc K.B.tIn K.B.τ := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hint : IntervalIntegrable (fun s ↦ K.Rhat t s (K.solOpNodeVec νl H l q w s t))
      volume K.B.tIn t :=
    (hFc.mono hIcc).intervalIntegrable
  have hproj : ∀ k : Fin 2, K.duhamelNodeVec νl H l q w t k = ∫ s in K.B.tIn..t,
      K.Rhat t s (K.solOpNodeVec νl H l q w s t) k := by
    intro k
    have := (EuclideanSpace.proj k : R2 →L[ℝ] ℝ).intervalIntegral_comp_comm hint
    simpa [LayerKin.duhamelNodeVec] using this.symm
  have hpt : ∀ s ∈ uIcc K.B.tIn t,
      iteratedPartialDeriv w ((K.solOp N s H).th.g l q t) 0 =
        K.Rhat t s (K.solOpNodeVec νl H l q w s t) 0 ∧
      iteratedPartialDeriv w ((K.solOp N s H).om.g l q t) 0 =
        νl * K.Rhat t s (K.solOpNodeVec νl H l q w s t) 1 :=
    fun s hs ↦ K.iterPartial_solOp N s H l q (duhamel_nodeJets_aux_slice hcθ (hIcc hs))
      (duhamel_nodeJets_aux_slice hcω (hIcc hs)) w t
  refine ⟨?_, ?_⟩
  · change iteratedPartialDeriv w (fun x ↦ ∫ s in K.B.tIn..t, (K.solOp N s H).th.g l q t x) 0 = _
    rw [duhamel_nodeJets_aux_swap ht w hslθ 0, hproj 0]
    exact intervalIntegral.integral_congr fun s hs ↦ (hpt s hs).1
  · change iteratedPartialDeriv w (fun x ↦ ∫ s in K.B.tIn..t, (K.solOp N s H).om.g l q t x) 0 = _
    rw [duhamel_nodeJets_aux_swap ht w hslω 0, hproj 1, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s hs ↦ (hpt s hs).2

/-- The time derivative of a propagated transported jet. -/
private theorem LayerKin.hasDerivWithinAt_Rhat_solOpNodeVec (K : LayerKin)
    (hD : ContDiffOn ℝ ∞ (fun s ↦ K.B.D s) (Icc K.B.tIn K.B.τ)) (νl : ℝ) (H : Pres2)
    (l : ℕ) (q : Fin 2)
    {s : ℝ} (hs : s ∈ Icc K.B.tIn K.B.τ) (hθ : ContDiff ℝ ∞ (H.th.coef l q s))
    (hω : ContDiff ℝ ∞ (H.om.coef l q s))
    (w : List (Fin 2)) {t : ℝ} (ht : t ∈ Icc K.B.tIn K.B.τ) :
    HasDerivWithinAt (fun τ ↦ K.Rhat τ s (K.solOpNodeVec νl H l q w s τ))
      ((K.A t) (K.Rhat t s (K.solOpNodeVec νl H l q w s t))
        - ∑ i : Fin w.length, ∑ d : Fin 2,
          (K.B.D t (e (w.get i))) d • K.Rhat t s (K.solOpNodeVec νl H l q (w.set i d) s t))
      (Icc K.B.tIn K.B.τ) t := by
  have hω' : ContDiff ℝ ∞ (fun x ↦ H.om.coef l q s x / νl) := hω.div_const νl
  have ha := nodeJet_transport (fun t ↦ K.B.D t) K.B.tIn K.B.τ hD K.Phi K.flow
      (H.th.coef l q s) hθ s hs w t ht
  have hb := nodeJet_transport (fun t ↦ K.B.D t) K.B.tIn K.B.τ hD K.Phi K.flow (fun x ↦
      H.om.coef l q s x / νl) hω' s hs w t ht
  have hV : HasDerivWithinAt (fun τ ↦ K.solOpNodeVec νl H l q w s τ)
      ((-(∑ i : Fin w.length, ∑ c : Fin 2, (K.B.D t (e (w.get i))) c *
          iteratedPartialDeriv (w.set i c) (fun x ↦ H.th.coef l q s (K.Phi s t x)) 0)) • e 0 +
        (-(∑ i : Fin w.length, ∑ c : Fin 2, (K.B.D t (e (w.get i))) c *
          iteratedPartialDeriv (w.set i c) (fun x ↦ H.om.coef l q s (K.Phi s t x) / νl) 0)) • e 1)
      (Icc K.B.tIn K.B.τ) t := (ha.smul_const (e 0)).add (hb.smul_const (e 1))
  have hR := K.prop.eqn s hs t ht
  have hprod := hR.clm_apply hV
  have hlin : K.Rhat t s
      ((-(∑ i : Fin w.length, ∑ c : Fin 2, (K.B.D t (e (w.get i))) c *
          iteratedPartialDeriv (w.set i c) (fun x ↦ H.th.coef l q s (K.Phi s t x)) 0)) • e 0 +
        (-(∑ i : Fin w.length, ∑ c : Fin 2, (K.B.D t (e (w.get i))) c *
          iteratedPartialDeriv (w.set i c) (fun x ↦ H.om.coef l q s (K.Phi s t x) / νl) 0)) • e 1) =
      -∑ i : Fin w.length, ∑ d : Fin 2,
        (K.B.D t (e (w.get i))) d • K.Rhat t s (K.solOpNodeVec νl H l q (w.set i d) s t) := by
    have h1 : ((-(∑ i : Fin w.length, ∑ c : Fin 2, (K.B.D t (e (w.get i))) c *
          iteratedPartialDeriv (w.set i c) (fun x ↦ H.th.coef l q s (K.Phi s t x))
            0)) • (e 0 : R2) +
        (-(∑ i : Fin w.length, ∑ c : Fin 2, (K.B.D t (e (w.get i))) c *
          iteratedPartialDeriv (w.set i c) (fun x ↦ H.om.coef l q s (K.Phi s t x) / νl) 0)) • e 1) =
        -∑ i : Fin w.length, ∑ d : Fin 2,
          (K.B.D t (e (w.get i))) d • K.solOpNodeVec νl H l q (w.set i d) s t := by
      simp only [LayerKin.solOpNodeVec, smul_add, smul_smul, Finset.sum_add_distrib, neg_smul,
          Finset.sum_smul, neg_add]
    rw [h1, map_neg, map_sum]
    simp only [map_sum, map_smul]
  rw [hlin] at hprod
  simpa [sub_eq_add_neg] using hprod

/-- The node jets of the Duhamel term solve a linear system with source. -/
private theorem LayerKin.hasDerivWithinAt_duhamelNodeVec (K : LayerKin) (hτ : K.B.tIn < K.B.τ)
    (hD : ContDiffOn ℝ ∞ (fun s ↦ K.B.D s) (Icc K.B.tIn K.B.τ))
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K.Phi p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
    (hRh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K.Rhat p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
    (νl : ℝ) (H : Pres2) (l : ℕ) (q : Fin 2)
    (hth : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.th.coef l q z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ))
    (hom : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.om.coef l q z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ))
    (w : List (Fin 2)) :
    ∀ t ∈ Icc K.B.tIn K.B.τ,
      HasDerivWithinAt (K.duhamelNodeVec νl H l q w)
        ((K.A t) (K.duhamelNodeVec νl H l q w t)
          - (∑ i : Fin w.length, ∑ d : Fin 2,
            (K.B.D t (e (w.get i))) d • K.duhamelNodeVec νl H l q (w.set i d) t)
          + ((iteratedPartialDeriv w (H.th.coef l q t) 0) • e 0 +
            (iteratedPartialDeriv w (fun x ↦ H.om.coef l q t x / νl) 0) • e 1))
        (Icc K.B.tIn K.B.τ) t := by
  intro t ht
  set J := Icc K.B.tIn K.B.τ
  set SB : R2 →L[ℝ] R2 := K.A t
  set F : List (Fin 2) → ℝ → ℝ → R2 :=
    fun v τ s ↦ K.Rhat τ s (K.solOpNodeVec νl H l q v s τ) with hFdef
  have hFj : ∀ v, ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ F v z.1 z.2) (J ×ˢ J) := fun v ↦
    (K.contDiffOn_solOpNodeVec hτ hΦ hRh νl H l q hth hom v).2
  set T : Set (ℝ × ℝ × ℝ) := J ×ˢ J ×ˢ univ
  have hF3 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ ↦ F w z.1 z.2.1) T :=
    (hFj w).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn fun z hz ↦
      ⟨hz.1, hz.2.1⟩
  have hL := Kit.parametricPrimitive_hasDerivWithinAt_aux0 (X := ℝ)
      (E := R2) K.B.tIn K.B.τ hτ.le (fun τ s _ ↦ F w τ s) hF3 0 t ht
  have hIcc : uIcc K.B.tIn t ⊆ J := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hcontJ : ∀ v, ContinuousOn (fun s ↦ F v t s) J := fun v ↦
    (hFj v).continuousOn.comp (f := fun s : ℝ ↦ (t, s)) (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ show (t, s) ∈ J ×ˢ J from ⟨ht, hs⟩
  have hcont : ∀ v, ContinuousOn (fun s ↦ F v t s) (uIcc K.B.tIn t) := fun v ↦ (hcontJ v).mono hIcc
  have hint : ∀ v, IntervalIntegrable (fun s ↦ F v t s) volume K.B.tIn t :=
    fun v ↦ (hcont v).intervalIntegrable
  have hpart : ∀ s ∈ J, fderivWithin ℝ (fun z : ℝ × ℝ × ℝ ↦ F w z.1 z.2.1) T (t, s, (0 : ℝ))
      ((1 : ℝ), (0 : ℝ), (0 : ℝ)) =
      SB (F w t s)
        - ∑ i : Fin w.length, ∑ d : Fin 2, (K.B.D t (e (w.get i))) d • F (w.set i d) t s := by
    intro s hs
    have hz : ((t, s, (0 : ℝ)) : ℝ × ℝ × ℝ) ∈ T := ⟨ht, hs, mem_univ _⟩
    have hdf : HasFDerivWithinAt (fun z : ℝ × ℝ × ℝ ↦ F w z.1 z.2.1)
        (fderivWithin ℝ (fun z : ℝ × ℝ × ℝ ↦ F w z.1 z.2.1) T (t, s, (0 : ℝ))) T (t, s, (0 : ℝ)) :=
      (hF3.differentiableOn (by simp) _ hz).hasFDerivWithinAt
    have hι : HasDerivWithinAt (fun τ : ℝ ↦ ((τ, s, (0 : ℝ)) : ℝ × ℝ × ℝ))
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) J t :=
      (hasDerivWithinAt_id t J).prodMk
        ((hasDerivWithinAt_const t J s).prodMk (hasDerivWithinAt_const t J (0 : ℝ)))
    have hmaps : MapsTo (fun τ : ℝ ↦ ((τ, s, (0 : ℝ)) : ℝ × ℝ × ℝ)) J T :=
      fun τ hτ' ↦ ⟨hτ', hs, mem_univ _⟩
    have hcomp := hdf.comp_hasDerivWithinAt t hι hmaps
    have hs' := K.hasDerivWithinAt_Rhat_solOpNodeVec hD νl H l q hs
        (duhamel_nodeJets_aux_slice hth hs)
      (duhamel_nodeJets_aux_slice hom hs) w ht
    exact (uniqueDiffOn_Icc hτ t ht).eq_deriv _ hcomp hs'
  have hint1 : IntervalIntegrable (fun s ↦ SB (F w t s)) volume K.B.tIn t :=
    (SB.continuous.comp_continuousOn (hcont w)).intervalIntegrable
  have hcont2 : ∀ i : Fin w.length,
      ContinuousOn (fun s ↦ ∑ d : Fin 2, (K.B.D t (e (w.get i))) d • F (w.set i d) t s)
      (uIcc K.B.tIn t) := fun i ↦ continuousOn_finsetSum _ fun d _ ↦
        continuousOn_const.fun_smul (hcont _)
  have hint3 : IntervalIntegrable (fun s ↦ ∑ i : Fin w.length, ∑ d : Fin 2,
      (K.B.D t (e (w.get i))) d • F (w.set i d) t s)
      volume K.B.tIn t := (continuousOn_finsetSum _ fun i _ ↦ hcont2 i).intervalIntegrable
  have hI : (∫ s in K.B.tIn..t, fderivWithin ℝ (fun z : ℝ × ℝ × ℝ ↦ F w z.1 z.2.1) T (t, s, (0 : ℝ))
      ((1 : ℝ), (0 : ℝ), (0 : ℝ))) =
      SB (K.duhamelNodeVec νl H l q w t)
        - ∑ i : Fin w.length, ∑ d : Fin 2,
          (K.B.D t (e (w.get i))) d • K.duhamelNodeVec νl H l q (w.set i d) t := by
    rw [intervalIntegral.integral_congr fun s hs ↦
        hpart s (hIcc hs), intervalIntegral.integral_sub hint1 hint3,
      SB.intervalIntegral_comp_comm (hint w), intervalIntegral.integral_finsetSum fun i _ ↦
        (hcont2 i).intervalIntegrable]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun d _ ↦
        (continuousOn_const.fun_smul (hcont _)).intervalIntegrable]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    exact intervalIntegral.integral_smul _ _
  have hbd : F w t t = (iteratedPartialDeriv w (H.th.coef l q t) 0) • e 0 +
      (iteratedPartialDeriv w (fun x ↦ H.om.coef l q t x / νl) 0) • e 1 := by
    simp only [hFdef, LayerKin.solOpNodeVec, K.prop.init t ht, K.flow.init t ht,
        ContinuousLinearMap.id_apply]
  have := hL
  rw [hI, hbd] at this
  refine (this.congr_deriv ?_)
  abel

/-- The bound `odeBoundInhom α η M n` increases with the bound `M` on the solution. -/
private theorem duhamelNodeVec_rows_aux_monoM (α η : ℕ → ℝ) {M M' : ℝ} (hα : ∀ i, 0 ≤ α i)
    (hM : M ≤ M') :
    ∀ n, odeBoundInhom α η M n ≤ odeBoundInhom α η M' n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa [odeBoundInhom] using hM
    | succ n =>
      rw [ode_timeRows_inhom_aux_succ, ode_timeRows_inhom_aux_succ]
      refine add_le_add (Finset.sum_le_sum fun a ha ↦ ?_) le_rfl
      have ha' : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      exact mul_le_mul_of_nonneg_left (ih (n - a) (by omega)) (by have := hα a; positivity)

/-- The `n`-th time derivative of `∑_j f_j(s) • Op_j`, with smooth scalar functions `f_j` and fixed
vectors `Op_j`, is `∑_j ∂_t^n f_j • Op_j`. -/
private theorem duhamelNodeVec_rows_aux_sum {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {ι : Type*}
    (u : Finset ι) {a b : ℝ} (hab : a < b) (f : ι → ℝ → ℝ) (Op : ι → G)
    (hf : ∀ j ∈ u, ContDiffOn ℝ ∞ (f j) (Icc a b)) (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    iteratedDerivWithin n (fun s ↦ ∑ j ∈ u, f j s • Op j) (Icc a b) t =
      ∑ j ∈ u, iteratedDerivWithin n (f j) (Icc a b) t • Op j := by
  have hU := uniqueDiffOn_Icc hab
  have hfn : ∀ j ∈ u, ContDiffWithinAt ℝ n (f j) (Icc a b) t := fun j hj ↦
    (hf j hj t ht).of_le (by exact_mod_cast le_top)
  have hfn' : ∀ j ∈ u, ContDiffWithinAt ℝ n (fun s ↦ f j s • Op j) (Icc a b) t := fun j hj ↦
    (hfn j hj).smul contDiffWithinAt_const
  rw [iteratedDerivWithin, iteratedFDerivWithin_fun_sum_apply hU ht hfn', sum_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← iteratedDerivWithin, iteratedDerivWithin_smul_const ht hU (hfn j hj)]

/-- Each matrix entry of the `n`-th time derivative of a smooth family of linear maps is at most the
operator norm of that derivative. -/
private theorem duhamelNodeVec_rows_aux_entry {a b : ℝ} (hab : a < b) (S : ℝ → (R2 →L[ℝ] R2))
    (hS : ContDiffOn ℝ ∞ S (Icc a b))
    (k k' : Fin 2) (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    |iteratedDerivWithin n (fun s ↦ S s (e k') k) (Icc a b) t| ≤
        ‖iteratedDerivWithin n S (Icc a b) t‖ := by
  have hU := uniqueDiffOn_Icc hab
  set Lm : (R2 →L[ℝ] R2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj k : R2 →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ R2 (e k')) with hLm
  have hfun : (fun s ↦ S s (e k') k) = Lm ∘ S := by funext s; simp [hLm]
  have hSn : ContDiffWithinAt ℝ (n : ℕ) S (Icc a b) t := (hS t ht).of_le (by exact_mod_cast le_top)
  have h1 : iteratedDerivWithin n (Lm ∘ S) (Icc a b) t =
      Lm (iteratedDerivWithin n S (Icc a b) t) := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      ContinuousLinearMap.iteratedFDerivWithin_comp_left Lm hSn hU ht le_rfl]
    rfl
  rw [hfun, h1]
  have h2 : Lm (iteratedDerivWithin n S (Icc a b) t) =
      (iteratedDerivWithin n S (Icc a b) t (e k')) k := by simp [hLm]
  rw [h2]
  have h3 := PiLp.norm_apply_le (iteratedDerivWithin n S (Icc a b) t (e k')) k
  rw [Real.norm_eq_abs] at h3
  refine h3.trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  have : ‖(e k' : R2)‖ = 1 := by simp [e]
  rw [this, mul_one]

/-- A time derivative of one coordinate of a smooth function with values in a finite product is that
coordinate of the time derivative. -/
private theorem duhamelNodeVec_rows_aux_pi {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a < b)
    (y : ℝ → ι → ℝ)
    (hy : ContDiffOn ℝ ∞ y (Icc a b)) (p : ι) (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    iteratedDerivWithin n (fun s ↦ y s p) (Icc a b) t = iteratedDerivWithin n y (Icc a b) t p := by
  have hU := uniqueDiffOn_Icc hab
  have hyn : ContDiffWithinAt ℝ (n : ℕ) y (Icc a b) t := (hy t ht).of_le (by exact_mod_cast le_top)
  have h1 : iteratedDerivWithin n ((ContinuousLinearMap.proj p : (ι → ℝ) →L[ℝ] ℝ) ∘ y) (Icc a b) t =
      (ContinuousLinearMap.proj p : (ι → ℝ) →L[ℝ] ℝ) (iteratedDerivWithin n y (Icc a b) t) := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      ContinuousLinearMap.iteratedFDerivWithin_comp_left _ hyn hU ht le_rfl]
    rfl
  exact h1

/-- A time derivative of one coordinate of a smooth curve in `R2` is that coordinate of the time
derivative. -/
theorem duhamelNodeVec_rows_aux_coord {a b : ℝ} (hab : a < b) (Y : ℝ → R2)
    (hY : ContDiffOn ℝ ∞ Y (Icc a b)) (k : Fin 2) (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    iteratedDerivWithin n (fun s ↦ Y s k) (Icc a b) t = iteratedDerivWithin n Y (Icc a b) t k := by
  have hU := uniqueDiffOn_Icc hab
  have hyn : ContDiffWithinAt ℝ (n : ℕ) Y (Icc a b) t := (hY t ht).of_le (by exact_mod_cast le_top)
  have h1 : iteratedDerivWithin n ((EuclideanSpace.proj k : R2 →L[ℝ] ℝ) ∘ Y) (Icc a b) t =
      (EuclideanSpace.proj k : R2 →L[ℝ] ℝ) (iteratedDerivWithin n Y (Icc a b) t) := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      ContinuousLinearMap.iteratedFDerivWithin_comp_left _ hyn hU ht le_rfl]
    rfl
  exact h1

/-- Replacing the letter at position `i` of the word `List.ofFn c` by `d` gives the word of the
updated function `Function.update c i d`. -/
private theorem duhamelNodeVec_rows_aux_set {m : ℕ} (c : Fin m → Fin 2)
    (i : Fin (List.ofFn c).length) (d : Fin 2) :
    (List.ofFn c).set i d = List.ofFn
      (Function.update c (Fin.cast (List.length_ofFn (f := c)) i) d) := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_set, List.getElem_ofFn, Function.update_apply,
        Fin.ext_iff, Fin.val_cast]
    by_cases hij : (i : ℕ) = j
    · simp [hij]
    · have hji : ¬ (j = (i : ℕ)) := fun h ↦ hij h.symm
      simp [hij, hji]

/-- `S v k = ∑_(k') S(e_k') k · v k'`, the entries of a linear map applied to a vector. -/
private theorem duhamelNodeVec_rows_aux_apply (S : R2 →L[ℝ] R2) (v : R2) (k : Fin 2) :
    S v k = ∑ k' : Fin 2, S (e k') k * v k' := by
  conv_lhs => rw [eq_smul_e_add_smul_e v]
  rw [map_add, map_smul, map_smul, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Time rows for the node jets of the Duhamel term from bounds on the generator. -/
theorem LayerKin.duhamelNodeVec_timeRows (K : LayerKin) (hτ : K.B.tIn < K.B.τ)
    (hD : ContDiffOn ℝ ∞ (fun s ↦ K.B.D s) (Icc K.B.tIn K.B.τ))
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K.Phi p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
    (hRh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K.Rhat p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
    (hA : ContDiffOn ℝ ∞ K.A (Icc K.B.tIn K.B.τ))
    (νl : ℝ) (H : Pres2) (l : ℕ) (q : Fin 2)
    (hth : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.th.coef l q z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ))
    (hom : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.om.coef l q z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ))
    {t₁ τ' : ℝ} (ht₁ : K.B.tIn ≤ t₁) (ht₁' : t₁ < τ') (hτ' : τ' ≤ K.B.τ) (jm m : ℕ) (αA αD : ℕ → ℝ)
    (Aθ Aω : ℕ → ℝ → ℝ)
    (Mv : ℝ → ℝ) (hα0 : ∀ n, 0 ≤ αA n ∧ 0 ≤ αD n)
    (hαA : ∀ n ≤ jm, ∀ t ∈ Icc t₁ τ', ‖iteratedDerivWithin n K.A (Icc t₁ τ') t‖ ≤ αA n)
    (hαD : ∀ n ≤ jm, ∀ t ∈ Icc t₁ τ',
      ‖iteratedDerivWithin n (fun s ↦ K.B.D s) (Icc t₁ τ') t‖ ≤ αD n)
    (hAθ : ∀ v : List (Fin 2), v.length = m → ∀ n ≤ jm, ∀ t ∈ Icc t₁ τ',
      |iteratedDerivWithin n (fun s ↦ iteratedPartialDeriv v (H.th.coef l q s) 0)
          (Icc t₁ τ') t| ≤ Aθ n t)
    (hAω : ∀ v : List (Fin 2), v.length = m → ∀ n ≤ jm, ∀ t ∈ Icc t₁ τ',
      |iteratedDerivWithin n (fun s ↦ iteratedPartialDeriv v (H.om.coef l q s) 0)
          (Icc t₁ τ') t| ≤ Aω n t)
    (hMv : ∀ v : List (Fin 2), v.length = m →
          ∀ t ∈ Icc t₁ τ', ‖K.duhamelNodeVec νl H l q v t‖ ≤ Mv t)
    (w : List (Fin 2)) (hw : w.length = m) :
    ContDiffOn ℝ ∞ (K.duhamelNodeVec νl H l q w) (Icc t₁ τ') ∧
      ∀ (k : Fin 2), ∀ j ≤ jm + 1, ∀ t ∈ Icc t₁ τ',
        |iteratedDerivWithin j (fun s ↦ K.duhamelNodeVec νl H l q w s k) (Icc t₁ τ') t| ≤
          odeBoundInhom (fun n ↦ 4 * (αA n + (m : ℝ) * αD n)) (fun n ↦
            Aθ n t + |νl|⁻¹ * Aω n t) (Mv t) j := by
  classical
  subst hw
  set I := Icc t₁ τ'
  set J := Icc K.B.tIn K.B.τ
  have hIJ : I ⊆ J := Icc_subset_Icc ht₁ hτ'
  set SB : ℝ → (R2 →L[ℝ] R2) := fun t ↦ K.A t with hSBdef
  have hSB : ContDiffOn ℝ ∞ SB I := hA.mono hIJ
  have hDI : ContDiffOn ℝ ∞ (fun s ↦ K.B.D s) I := hD.mono hIJ
  set Y : List (Fin 2) → ℝ → R2 := fun v t ↦ K.duhamelNodeVec νl H l q v t with hYdef
  set y : ℝ → ((Fin w.length → Fin 2) × Fin 2 → ℝ) := fun t p ↦ Y (List.ofFn p.1) t p.2 with hydef
  obtain ⟨EB, hEB, hEBn⟩ : ∃ EB : Fin 2 → Fin 2 →
      (((Fin w.length → Fin 2) × Fin 2 → ℝ) →L[ℝ] ((Fin w.length → Fin 2) × Fin 2 → ℝ)),
      (∀ k k' V p, EB k k' V p = if p.2 = k then V (p.1, k') else 0) ∧ ∀ k k', ‖EB k k'‖ ≤ 1 := by
    refine ⟨fun k k' ↦ LinearMap.mkContinuous
      { toFun := fun V p ↦ if p.2 = k then V (p.1, k') else 0
        map_add' := fun V W ↦ by funext p; simp only [Pi.add_apply]; split_ifs <;> simp
        map_smul' := fun r V ↦ by
          funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;>
              simp } 1 (fun V ↦ ?_),
      fun _ _ _ _ ↦ rfl, fun k k' ↦ LinearMap.mkContinuous_norm_le _ zero_le_one _⟩
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg V)).2 fun p ↦ ?_
    change ‖(if p.2 = k then V (p.1, k') else 0 : ℝ)‖ ≤ ‖V‖
    split_ifs
    · exact norm_le_pi_norm V _
    · simp
  obtain ⟨TD, hTD, hTDn⟩ : ∃ TD : Fin w.length → Fin 2 → Fin 2 →
      (((Fin w.length → Fin 2) × Fin 2 → ℝ) →L[ℝ] ((Fin w.length → Fin 2) × Fin 2 → ℝ)),
      (∀ i d d' V p, TD i d d' V p = if p.1 i = d' then V (Function.update p.1 i d, p.2) else 0) ∧
        ∀ i d d', ‖TD i d d'‖ ≤ 1 := by
    refine ⟨fun i d d' ↦ LinearMap.mkContinuous
      { toFun := fun V p ↦ if p.1 i = d' then V (Function.update p.1 i d, p.2) else 0
        map_add' := fun V W ↦ by funext p; simp only [Pi.add_apply]; split_ifs <;> simp
        map_smul' := fun r V ↦ by
          funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;>
              simp } 1 (fun V ↦ ?_),
      fun _ _ _ _ _ ↦ rfl, fun i d d' ↦ LinearMap.mkContinuous_norm_le _ zero_le_one _⟩
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg V)).2 fun p ↦ ?_
    change ‖(if p.1 i = d' then V (Function.update p.1 i d, p.2) else 0 : ℝ)‖ ≤ ‖V‖
    split_ifs
    · exact norm_le_pi_norm V _
    · simp
  set f : (Fin 2 × Fin 2) ⊕ (Fin w.length × Fin 2 × Fin 2) → ℝ → ℝ :=
    Sum.elim (fun kk t ↦ SB t (e kk.1) kk.2) (fun idd t ↦ -(K.B.D t (e idd.2.2) idd.2.1)) with hfdef
  set Op : (Fin 2 × Fin 2) ⊕ (Fin w.length × Fin 2 × Fin 2) →
      (((Fin w.length → Fin 2) × Fin 2 → ℝ) →L[ℝ] ((Fin w.length → Fin 2) × Fin 2 → ℝ)) :=
    Sum.elim (fun kk ↦ EB kk.2 kk.1) (fun idd ↦ TD idd.1 idd.2.1 idd.2.2) with hOpdef
  set A : ℝ → (((Fin w.length → Fin 2) × Fin 2 → ℝ) →L[ℝ] ((Fin w.length → Fin 2) × Fin 2 → ℝ)) :=
    fun t ↦ ∑ j, f j t • Op j with hAdef
  have hf : ∀ j, ContDiffOn ℝ ∞ (f j) I := by
    rintro (⟨k', k⟩ | ⟨i, d, d'⟩)
    · exact (EuclideanSpace.proj k : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
          (hSB.clm_apply contDiffOn_const)
    · exact ((EuclideanSpace.proj d : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
          (hDI.clm_apply contDiffOn_const)).neg
  have hOpn : ∀ j, ‖Op j‖ ≤ 1 := by grind
  have hA : ContDiffOn ℝ ∞ A I := ContDiffOn.sum fun j _ ↦ (hf j).smul contDiffOn_const
  have hAapp : ∀ t V (c : Fin w.length → Fin 2) (k : Fin 2), A t V (c, k) =
      (∑ k' : Fin 2, SB t (e k') k * V (c, k')) -
        ∑ i : Fin w.length, ∑ d : Fin 2, (K.B.D t (e (c i))) d * V (Function.update c i d, k) := by
    intro t V c k
    simp only [hAdef, Fintype.sum_sum_type, hfdef, hOpdef, Sum.elim_inl, Sum.elim_inr,
        Fintype.sum_prod_type,
      add_apply, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hEB, hTD, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, neg_mul, Finset.sum_neg_distrib]
    ring
  have hArow : ∀ n ≤ jm, ∀ t ∈ I, ‖iteratedDerivWithin n A I t‖ ≤
      4 * (αA n + (w.length : ℝ) * αD n) := by
    intro n hn t ht
    rw [hAdef, duhamelNodeVec_rows_aux_sum _ ht₁' f Op (fun j _ ↦ hf j) n ht]
    have hB1 : ∀ kk : Fin 2 × Fin 2, |iteratedDerivWithin n (f (Sum.inl kk)) I t| ≤ αA n := by
      rintro ⟨k', k⟩
      exact (duhamelNodeVec_rows_aux_entry ht₁' SB hSB k k' n ht).trans (hαA n hn t ht)
    have hB2 : ∀ idd : Fin w.length × Fin 2 × Fin 2,
        |iteratedDerivWithin n (f (Sum.inr idd)) I t| ≤ αD n := by
      rintro ⟨i, d, d'⟩
      have hneg : iteratedDerivWithin n (f (Sum.inr (i, d, d'))) I t =
          -iteratedDerivWithin n (fun s ↦ K.B.D s (e d') d) I t := by
        simp only [hfdef, Sum.elim_inr]
        exact iteratedDerivWithin_fun_neg _
      rw [hneg, abs_neg]
      exact (duhamelNodeVec_rows_aux_entry ht₁' (fun s ↦ K.B.D s) hDI d d' n ht).trans
          (hαD n hn t ht)
    calc ‖∑ j, iteratedDerivWithin n (f j) I t • Op j‖
        ≤ ∑ j, ‖iteratedDerivWithin n (f j) I t • Op j‖ := norm_sum_le _ _
      _ ≤ ∑ j, |iteratedDerivWithin n (f j) I t| := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left (hOpn j) (abs_nonneg _)).trans_eq (mul_one _)
      _ = (∑ kk : Fin 2 × Fin 2, |iteratedDerivWithin n (f (Sum.inl kk)) I t|) +
            ∑ idd : Fin w.length × Fin 2 × Fin 2, |iteratedDerivWithin n (f (Sum.inr idd)) I t| :=
          Fintype.sum_sum_type _
      _ ≤ (∑ _kk : Fin 2 × Fin 2, αA n) + ∑ _idd : Fin w.length × Fin 2 × Fin 2, αD n :=
          add_le_add (Finset.sum_le_sum fun kk _ ↦ hB1 kk) (Finset.sum_le_sum fun idd _ ↦ hB2 idd)
      _ = 4 * (αA n + (w.length : ℝ) * αD n) := by cas
  set h : ℝ → ((Fin w.length → Fin 2) × Fin 2 → ℝ) := fun t p ↦
    if p.2 = 0 then iteratedPartialDeriv (List.ofFn p.1) (H.th.coef l q t) 0
    else iteratedPartialDeriv (List.ofFn p.1) (fun x ↦ H.om.coef l q t x / νl) 0 with hhdef
  have hhθ : ∀ v : List (Fin 2),
      ContDiffOn ℝ ∞ (fun t ↦ iteratedPartialDeriv v (H.th.coef l q t) 0) I := fun v ↦
    (duhamel_nodeJets_aux_node (uniqueDiffOn_Icc hτ) hth v).mono hIJ
  have hhω : ∀ v : List (Fin 2),
      ContDiffOn ℝ ∞ (fun t ↦ iteratedPartialDeriv v (fun x ↦ H.om.coef l q t x / νl) 0) I :=
    fun v ↦ (duhamel_nodeJets_aux_node (uniqueDiffOn_Icc hτ) (g := fun t x ↦ H.om.coef l q t x / νl)
      (hom.div_const νl) v).mono hIJ
  have hhp : ∀ p : (Fin w.length → Fin 2) × Fin 2, ContDiffOn ℝ ∞ (fun t ↦ h t p) I := by
    rintro ⟨c, k⟩
    by_cases hk : k = 0
    · simp only [hhdef, hk, ite_true]; exact hhθ _
    · simp only [hhdef, hk, ite_false]; exact hhω _
  have hh : ContDiffOn ℝ ∞ h I := contDiffOn_pi.2 hhp
  have hων : ∀ (v : List (Fin 2)) (t : ℝ),
      iteratedPartialDeriv v (fun x ↦ H.om.coef l q t x / νl) 0 =
      νl⁻¹ * iteratedPartialDeriv v (H.om.coef l q t) 0 := by
    intro v t
    have : (fun x ↦ H.om.coef l q t x / νl) = fun x ↦ νl⁻¹ * H.om.coef l q t x := by
      funext x; rw [div_eq_inv_mul]
    rw [this, Analysis.iterPartial_const_mul]
  have hhrow : ∀ n ≤ jm, ∀ t ∈ I, ‖iteratedDerivWithin n h I t‖ ≤ Aθ n t + |νl|⁻¹ * Aω n t := by
    intro n hn t ht
    have h0θ : 0 ≤ Aθ n t :=
      (abs_nonneg _).trans (hAθ (List.ofFn fun _ : Fin w.length ↦ (0 : Fin 2)) (by simp) n hn t ht)
    have h0ω : 0 ≤ Aω n t :=
      (abs_nonneg _).trans (hAω (List.ofFn fun _ : Fin w.length ↦ (0 : Fin 2)) (by simp) n hn t ht)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
    rintro ⟨c, k⟩
    rw [← duhamelNodeVec_rows_aux_pi ht₁' h hh (c, k) n ht, Real.norm_eq_abs]
    by_cases hk : k = 0
    · simp only [hhdef, hk, ite_true]
      exact (hAθ _ (by simp) n hn t ht).trans (le_add_of_nonneg_right (by positivity))
    · simp only [hhdef, hk, ite_false, hων]
      rw [iteratedDerivWithin_const_mul_field, abs_mul, abs_inv]
      exact (mul_le_mul_of_nonneg_left (hAω _ (by simp) n hn t ht) (by positivity)).trans
        (le_add_of_nonneg_left h0θ)
  have hy : ∀ t ∈ I, HasDerivWithinAt y (A t (y t) + h t) I t := by
    intro t ht
    refine hasDerivWithinAt_pi.2 ?_
    rintro ⟨c, k⟩
    have hYd :=
      (K.hasDerivWithinAt_duhamelNodeVec hτ hD hΦ hRh νl H l q hth hom
          (List.ofFn c) t (hIJ ht)).mono hIJ
    have hk := (EuclideanSpace.proj k : R2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hYd
    have hfun : ((EuclideanSpace.proj k : R2 →L[ℝ] ℝ) ∘ K.duhamelNodeVec νl H l q (List.ofFn c)) =
        fun t ↦ y t (c, k) := by
      rfl
    rw [hfun] at hk
    convert hk using 1
    have hsum : (∑ i : Fin (List.ofFn c).length, ∑ d : Fin 2,
        (K.B.D t (e ((List.ofFn c).get i))) d • K.duhamelNodeVec νl H l q
          ((List.ofFn c).set i d) t) =
        ∑ i : Fin w.length, ∑ d : Fin 2,
          (K.B.D t (e (c i))) d • K.duhamelNodeVec νl H l q
            (List.ofFn (Function.update c i d)) t := by
      refine Fintype.sum_equiv (finCongr (List.length_ofFn (f := c))) _ _ fun i ↦ ?_
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [List.get_ofFn, duhamelNodeVec_rows_aux_set]
      rfl
    have hsrc : ((iteratedPartialDeriv (List.ofFn c) (H.th.coef l q t) 0) • (e 0 : R2) +
        (iteratedPartialDeriv (List.ofFn c) (fun x ↦ H.om.coef l q t x / νl) 0) • (e 1 : R2)) k =
        (if k = 0 then iteratedPartialDeriv (List.ofFn c) (H.th.coef l q t) 0
          else iteratedPartialDeriv (List.ofFn c) (fun x ↦ H.om.coef l q t x / νl) 0) := by
      fin_cases k <;> simp [e]
    rw [Pi.add_apply, hAapp, hsum]
    have hpk : ∀ v : R2, (EuclideanSpace.proj k : R2 →L[ℝ] ℝ) v = v k := fun v ↦ rfl
    rw [hpk, PiLp.add_apply, PiLp.sub_apply, hsrc, duhamelNodeVec_rows_aux_apply (SB t)]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        hydef, hYdef, hhdef,
      hSBdef]
  have hyM : ∀ t ∈ I, ‖y t‖ ≤ Mv t := by
    intro t ht
    have h0 : 0 ≤ Mv t :=
      (norm_nonneg _).trans (hMv (List.ofFn fun _ : Fin w.length ↦ (0 : Fin 2)) (by simp) t ht)
    refine (pi_norm_le_iff_of_nonneg h0).2 ?_
    rintro ⟨c, k⟩
    simp only [hydef, hYdef]
    exact (PiLp.norm_apply_le _ k).trans (hMv _ (by simp) t ht)
  have hα0' : ∀ n, 0 ≤ 4 * (αA n + (w.length : ℝ) * αD n) := fun n ↦ by
    have := (hα0 n).1; have := (hα0 n).2; positivity
  obtain ⟨hyC, hyrow⟩ := ode_timeRows_inhom ht₁' y A h hA hh hy jm
    (fun n ↦ 4 * (αA n + (w.length : ℝ) * αD n)) (fun n t ↦ Aθ n t + |νl|⁻¹ * Aω n t)
    hArow hhrow
  have hwc : List.ofFn w.get = w := List.ofFn_get w
  have hYw : ContDiffOn ℝ ∞ (Y w) I := by
    have h1 : ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun t ↦ Y w t k) I := fun k ↦ by
      have := (contDiffOn_pi.1 hyC) (w.get, k)
      simpa [hydef, hwc] using this
    have h2 : Y w = fun t ↦ (Y w t 0) • e 0 + (Y w t 1) • e 1 :=
      funext fun t ↦ eq_smul_e_add_smul_e _
    rw [h2]
    exact ((h1 0).smul contDiffOn_const).add ((h1 1).smul contDiffOn_const)
  refine ⟨hYw, fun k j hj t ht ↦ ?_⟩
  have hcomp : (fun s ↦ K.duhamelNodeVec νl H l q w s k) = fun s ↦ y s (w.get, k) := by cas
  rw [hcomp, duhamelNodeVec_rows_aux_pi ht₁' y hyC (w.get, k) j ht]
  refine le_trans ?_ ((hyrow j hj t ht).trans ?_)
  · have := norm_le_pi_norm (iteratedDerivWithin j y I t) (w.get, k)
    rwa [Real.norm_eq_abs] at this
  · exact duhamelNodeVec_rows_aux_monoM _ _ hα0' (hyM t ht) j

/-- Node time rows of the Duhamel term from bounds on the generator. -/
theorem LayerKin.nodeTimeRows_duhamel (K : LayerKin) (hτ : K.B.tIn < K.B.τ)
    (hD : ContDiffOn ℝ ∞ (fun s ↦ K.B.D s) (Icc K.B.tIn K.B.τ))
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K.Phi p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
    (hRh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K.Rhat p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
    (hA : ContDiffOn ℝ ∞ K.A (Icc K.B.tIn K.B.τ))
    (N : ℝ) (H : Pres2)
    (hth : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.th.g l sl z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ))
    (hom : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.om.g l sl z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ))
    (l : ℕ) (q : Fin 2) {t₁ τ' : ℝ} (ht₁ : K.B.tIn ≤ t₁) (ht₁' : t₁ < τ') (hτ' : τ' ≤ K.B.τ)
    (jm mt : ℕ) (αA αD : ℕ → ℝ)
    (Aθ Aω : ℕ → ℕ → ℝ → ℝ) (Mv : ℕ → ℝ → ℝ) (hα0 : ∀ n, 0 ≤ αA n ∧ 0 ≤ αD n)
    (hαA : ∀ n ≤ jm, ∀ t ∈ Icc t₁ τ', ‖iteratedDerivWithin n K.A (Icc t₁ τ') t‖ ≤ αA n)
    (hαD : ∀ n ≤ jm, ∀ t ∈ Icc t₁ τ',
      ‖iteratedDerivWithin n (fun s ↦ K.B.D s) (Icc t₁ τ') t‖ ≤ αD n)
    (hHθ : NodeTimeRows (Icc t₁ τ') (fun s x ↦ H.th.coef l q s x) jm mt Aθ)
    (hHω : NodeTimeRows (Icc t₁ τ') (fun s x ↦ H.om.coef l q s x) jm mt Aω)
    (hMv : ∀ v : List (Fin 2), v.length ≤ mt → ∀ t ∈ Icc t₁ τ',
      ‖K.duhamelNodeVec (K.B.nu K.κ N * l) H l q v t‖ ≤ Mv v.length t) :
    NodeTimeRows (Icc t₁ τ') ((K.duhamel N H).th.g l q) (jm + 1) mt
        (fun j m t ↦ odeBoundInhom (fun n ↦ 4 * (αA n + (m : ℝ) * αD n))
          (fun n ↦ Aθ n m t + |K.B.nu K.κ N * l|⁻¹ * Aω n m t) (Mv m t) j) ∧
      NodeTimeRows (Icc t₁ τ') ((K.duhamel N H).om.g l q) (jm + 1) mt
        (fun j m t ↦ |K.B.nu K.κ N * l| * odeBoundInhom (fun n ↦ 4 * (αA n + (m : ℝ) * αD n))
          (fun n ↦ Aθ n m t + |K.B.nu K.κ N * l|⁻¹ * Aω n m t) (Mv m t) j) := by
  set νl := K.B.nu K.κ N * l
  set I := Icc t₁ τ'
  have hIJ : I ⊆ Icc K.B.tIn K.B.τ := Icc_subset_Icc ht₁ hτ'
  obtain ⟨hSθ, hSω⟩ := K.contDiffOn_uncurry_solOp N hΦ hRh (fun l sl ↦ hth l sl)
      (fun l sl ↦ hom l sl) l q
  have hre : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × R2 ↦ (((z.1, z.2.1) : ℝ × ℝ), z.2.2))
      (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ ×ˢ univ) :=
    ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hmaps : MapsTo (fun z : ℝ × ℝ × R2 ↦ (((z.1, z.2.1) : ℝ × ℝ), z.2.2))
      (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ ×ˢ univ)
      ((Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) ×ˢ univ) := fun z hz ↦ ⟨⟨hz.1, hz.2.1⟩, mem_univ _⟩
  have hJθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (K.duhamel N H).th.g l q z.1 z.2)
      (I ×ˢ Metric.ball 0 1) :=
    (Kit.parametricPrimitive_contDiffOn (X := R2) (E := ℝ) K.B.tIn K.B.τ hτ.le
      (fun t s x ↦ (K.solOp N s H).th.g l q t x) (hSθ.comp hre hmaps)).mono (prod_mono hIJ
        (subset_univ _))
  have hJω : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (K.duhamel N H).om.g l q z.1 z.2)
      (I ×ˢ Metric.ball 0 1) :=
    (Kit.parametricPrimitive_contDiffOn (X := R2) (E := ℝ) K.B.tIn K.B.τ hτ.le
      (fun t s x ↦ (K.solOp N s H).om.g l q t x) (hSω.comp hre hmaps)).mono (prod_mono hIJ
        (subset_univ _))
  have hcθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.th.coef l q z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ) :=
    piece_jointSmooth_auxJ_P_coef (fun l sl ↦ hth l sl) l q
  have hcω : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.om.coef l q z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ) :=
    piece_jointSmooth_auxJ_P_coef (fun l sl ↦ hom l sl) l q
  have hnode := fun (w : List (Fin 2)) (s : ℝ) (hs : s ∈ I) ↦
    K.iterPartial_duhamel hτ hΦ hRh N H hth hom l q w s (hIJ hs)
  have hrows : ∀ w : List (Fin 2), w.length ≤ mt → ∀ (k : Fin 2), ∀ j ≤ jm + 1, ∀ t ∈ I,
      |iteratedDerivWithin j (fun s ↦ K.duhamelNodeVec νl H l q w s k) I t| ≤
        odeBoundInhom (fun n ↦ 4 * (αA n + (w.length : ℝ) * αD n))
          (fun n ↦ Aθ n w.length t + |νl|⁻¹ * Aω n w.length t) (Mv w.length t) j := by
    intro w hw
    exact (K.duhamelNodeVec_timeRows hτ hD hΦ hRh hA νl H l q hcθ hcω ht₁ ht₁' hτ' jm w.length αA αD
      (fun n t ↦ Aθ n w.length t) (fun n t ↦ Aω n w.length t) (Mv w.length) hα0 hαA hαD
      (fun v hv n hn t ht ↦ hv ▸ hHθ.2 v (hv ▸ hw) n hn t ht)
      (fun v hv n hn t ht ↦ hv ▸ hHω.2 v (hv ▸ hw) n hn t ht)
      (fun v hv t ht ↦ hv ▸ hMv v (hv ▸ hw) t ht) w rfl).2
  refine ⟨⟨⟨1, one_pos, hJθ⟩, fun w hw j hj t ht ↦ ?_⟩,
      ⟨⟨1, one_pos, hJω⟩, fun w hw j hj t ht ↦ ?_⟩⟩
  · have hcongr : EqOn (fun s ↦ iteratedPartialDeriv w ((K.duhamel N H).th.g l q s) 0)
        (fun s ↦ K.duhamelNodeVec νl H l q w s 0) I := fun s hs ↦ (hnode w s hs).1
    rw [iteratedDerivWithin_congr hcongr ht]
    exact hrows w hw 0 j hj t ht
  · have hcongr : EqOn (fun s ↦ iteratedPartialDeriv w ((K.duhamel N H).om.g l q s) 0)
        (fun s ↦ νl * K.duhamelNodeVec νl H l q w s 1) I := fun s hs ↦ (hnode w s hs).2
    rw [iteratedDerivWithin_congr hcongr ht, iteratedDerivWithin_const_mul_field, abs_mul]
    exact mul_le_mul_of_nonneg_left (hrows w hw 1 j hj t ht) (abs_nonneg _)

/-- Node rows of the Duhamel term of the recipe: `LayerKin.nodeTimeRows_duhamel` for the kinematics
of the recipe, whose generator is `σ` times the amplitude generator, so its bounds `αA` are `|σ|`
times the bounds `αB` on the time derivatives of `ampGen`. One more time derivative than the source
is controlled. -/
private theorem nodeRows_duhamel {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (hτ : B.tIn < B.τ) (hD : ContDiffOn ℝ ∞ (fun s ↦ B.D s) (Icc B.tIn B.τ))
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Phi p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    (hRh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Rhat p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    (hAB : ContDiffOn ℝ ∞ (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ))
    (N : ℝ) (H : Pres2)
    (hth : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.th.g l sl z.1 z.2) (Icc B.tIn B.τ ×ˢ univ))
    (hom : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.om.g l sl z.1 z.2) (Icc B.tIn B.τ ×ˢ univ))
    (l : ℕ) (q : Fin 2) {t₁ τ' : ℝ} (ht₁ : B.tIn ≤ t₁) (ht₁' : t₁ < τ') (hτ' : τ' ≤ B.τ) (jm mt : ℕ)
    (αB αD : ℕ → ℝ)
    (Aθ Aω : ℕ → ℕ → ℝ → ℝ) (Mv : ℕ → ℝ → ℝ) (hα0 : ∀ n, 0 ≤ αB n ∧ 0 ≤ αD n)
    (hαB : ∀ n ≤ jm, ∀ t ∈ Icc t₁ τ',
      ‖iteratedDerivWithin n (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ τ') t‖ ≤ αB n)
    (hαD : ∀ n ≤ jm, ∀ t ∈ Icc t₁ τ', ‖iteratedDerivWithin n (fun s ↦ B.D s) (Icc t₁ τ') t‖ ≤ αD n)
    (hHθ : NodeTimeRows (Icc t₁ τ') (fun s x ↦ H.th.coef l q s x) jm mt Aθ)
    (hHω : NodeTimeRows (Icc t₁ τ') (fun s x ↦ H.om.coef l q s x) jm mt Aω)
    (hMv : ∀ v : List (Fin 2), v.length ≤ mt → ∀ t ∈ Icc t₁ τ',
      ‖R.layerKin.duhamelNodeVec (B.nu κ N * l) H l q v t‖ ≤ Mv v.length t) :
    NodeTimeRows (Icc t₁ τ') ((duhamel R N H).th.g l q) (jm + 1) mt
        (fun j m t ↦ odeBoundInhom (fun n ↦ 4 * (|B.sigma κ| * αB n + (m : ℝ) * αD n))
          (fun n ↦ Aθ n m t + |B.nu κ N * l|⁻¹ * Aω n m t) (Mv m t) j) ∧
      NodeTimeRows (Icc t₁ τ') ((duhamel R N H).om.g l q) (jm + 1) mt
        (fun j m t ↦ |B.nu κ N * l| * odeBoundInhom (fun n ↦
          4 * (|B.sigma κ| * αB n + (m : ℝ) * αD n))
          (fun n ↦ Aθ n m t + |B.nu κ N * l|⁻¹ * Aω n m t) (Mv m t) j) :=
  R.layerKin.nodeTimeRows_duhamel hτ hD hΦ hRh (hAB.const_smul (B.sigma κ)) N H hth hom l q
    ht₁ ht₁' hτ' jm mt
    (fun n ↦ |B.sigma κ| * αB n) αD Aθ Aω Mv (fun n ↦
      ⟨mul_nonneg (abs_nonneg _) (hα0 n).1, (hα0 n).2⟩)
    (fun n hn t ht ↦ by
      have hc : iteratedDerivWithin n R.layerKin.A (Icc t₁ τ') t = B.sigma κ • iteratedDerivWithin n
          (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ τ') t :=
        iteratedDerivWithin_const_smul ht (uniqueDiffOn_Icc ht₁') (B.sigma κ)
          (((hAB.mono (Icc_subset_Icc ht₁ hτ')) t ht).of_le (by exact_mod_cast le_top))
      rw [hc, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hαB n hn t ht) (abs_nonneg _))
    hαD hHθ hHω hMv

/-- Space derivatives of a constant function at the origin: the constant for the empty word and zero
otherwise. -/
private theorem nodeRows_mainPiece_aux_const (c : ℝ) : ∀ w : List (Fin 2),
    iteratedPartialDeriv w (fun _ : R2 ↦ c) 0 = if w = [] then c else 0
  | [] => by simp [iteratedPartialDeriv_word]
  | i :: w => by rw [Evolution.cnormOn_const_le_aux c i w]; simp

/-- Node time rows of the main piece, the seed mode propagated from the insertion time and ramped
in. -/
theorem LayerKin.nodeTimeRows_mainPiece (Pr : Profiles) (p : LayerParams) (K : LayerKin)
    (hτ : K.B.tIn < K.B.τ) (Nprev : ℝ) (hNprev : 0 < Nprev)
    (hΦ : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ K.Phi z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
    (hRh : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ K.Rhat z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
    {t₁ τ' : ℝ} (ht₁ : K.B.tIn + Nprev⁻¹ ≤ t₁) (ht₁' : t₁ < τ') (hτ' : τ' ≤ K.B.τ) (jm mt : ℕ)
    (ρR : ℕ → ℝ → ℝ)
    (hρR : ∀ j ≤ jm, ∀ t ∈ Icc t₁ τ',
      ‖iteratedDerivWithin j (fun s ↦ K.Rhat s K.B.tIn (e 0)) (Icc t₁ τ') t‖ ≤ ρR j t)
    (l : ℕ) (q : Fin 2) :
    NodeTimeRows (Icc t₁ τ')
      ((Pres2.smulTime (ramp Pr K.B Nprev) (K.solOp p.N K.B.tIn (seedMode Pr p))).th.g l q) jm mt
        (fun j m t ↦ if m = 0 ∧ l = 1 ∧ q = 0 then |p.thetaSeed| * ρR j t else 0) ∧
      NodeTimeRows (Icc t₁ τ')
        ((Pres2.smulTime (ramp Pr K.B Nprev) (K.solOp p.N K.B.tIn (seedMode Pr p))).om.g l q) jm mt
        (fun j m t ↦ if m = 0 ∧ l = 1 ∧
          q = 0 then |K.B.nu K.κ p.N * l| * (|p.thetaSeed| * ρR j t) else 0) := by
  set I := Icc t₁ τ'
  set J := Icc K.B.tIn K.B.τ
  set νl := K.B.nu K.κ p.N * l with hνl
  have hN0 : 0 < Nprev⁻¹ := inv_pos.2 hNprev
  have ht₁J : K.B.tIn ≤ t₁ := by linarith
  have hIJ : I ⊆ J := Icc_subset_Icc ht₁J hτ'
  have hf : ContDiff ℝ ∞ Pr.f := Pr.hf.smooth.smooth
  have hprof : ContDiff ℝ ∞ (fun x : R2 ↦ -(p.thetaSeed * Pr.f (p.ell⁻¹ • x))) :=
    (contDiff_const.mul (hf.comp (contDiff_id.const_smul p.ell⁻¹))).neg
  have hseedθ : ∀ s, (seedMode Pr p).th.coef l q s = fun x ↦
      if l = 1 ∧ q = 0 then -(p.thetaSeed * Pr.f (p.ell⁻¹ • x)) else 0 := by
    intro s; funext x
    by_cases h1 : l = 1 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := h1; simp [seedMode, Analysis.Pres.coef]
    · simp only [seedMode, Analysis.Pres.coef, h1, ite_false]; split_ifs <;> rfl
  have hseedω : ∀ s, (seedMode Pr p).om.coef l q s = fun _ ↦ 0 := by
    intro s; funext x
    simp only [seedMode, Analysis.Pres.coef, Analysis.Pres.zero]; split_ifs <;> simp
  have hθs : ContDiff ℝ ∞ ((seedMode Pr p).th.coef l q K.B.tIn) := by
    rw [hseedθ]; by_cases h1 : l = 1 ∧ q = 0
    · simp only [h1, and_self, ite_true]; exact hprof
    · simp only [h1, ite_false]; exact contDiff_const
  have hωs : ContDiff ℝ ∞ ((seedMode Pr p).om.coef l q K.B.tIn) := by
    rw [hseedω]; exact contDiff_const
  have hvec : ∀ (w : List (Fin 2)), ∀ t ∈ J, K.solOpNodeVec νl (seedMode Pr p) l q w K.B.tIn t =
      (if w = [] ∧ (l = 1 ∧ q = 0) then -p.thetaSeed else 0) • e 0 := by
    intro w t _
    have hω0 : iteratedPartialDeriv w (fun x ↦
        (seedMode Pr p).om.coef l q K.B.tIn (K.Phi K.B.tIn t x) / νl) 0 = 0 := by
      have : (fun x ↦ (seedMode Pr p).om.coef l q K.B.tIn (K.Phi K.B.tIn t x) / νl) =
          fun _ ↦ (0 : ℝ) := by
        grind
      rw [this, Analysis.iterPartial_zero]
    have hθ0 : iteratedPartialDeriv w (fun x ↦
        (seedMode Pr p).th.coef l q K.B.tIn (K.Phi K.B.tIn t x)) 0 =
        if w = [] ∧ (l = 1 ∧ q = 0) then -p.thetaSeed else 0 := by
      by_cases h1 : l = 1 ∧ q = 0
      · have hcont : Continuous fun x : R2 ↦ p.ell⁻¹ • K.Phi K.B.tIn t x := by fun_prop
        have hUo :
            IsOpen ((fun x : R2 ↦ p.ell⁻¹ • K.Phi K.B.tIn t x) ⁻¹' Metric.ball (0 : R2) (1 / 2)) :=
          Metric.isOpen_ball.preimage hcont
        have h0U : (0 : R2) ∈ (fun x : R2 ↦ p.ell⁻¹ • K.Phi K.B.tIn t x) ⁻¹' Metric.ball
            (0 : R2) (1 / 2) := by
          norm_num
        have heq : EqOn (fun x ↦ (seedMode Pr p).th.coef l q K.B.tIn (K.Phi K.B.tIn t x))
            (fun _ ↦ -p.thetaSeed)
            ((fun x : R2 ↦ p.ell⁻¹ • K.Phi K.B.tIn t x) ⁻¹' Metric.ball (0 : R2) (1 / 2)) := by
          intro x hx
          have hx' : ‖p.ell⁻¹ • K.Phi K.B.tIn t x‖ ≤ 1 / 2 := (mem_ball_zero_iff.1 hx).le
          change (seedMode Pr p).th.coef l q K.B.tIn (K.Phi K.B.tIn t x) = -p.thetaSeed
          rw [hseedθ]
          simp only [h1, and_self, ite_true]
          rw [Pr.hf.eq_one _ hx', mul_one]
        rw [Evolution.iterPartial_congr hUo heq w h0U, nodeRows_mainPiece_aux_const]
        simp [h1]
      · have : (fun x ↦ (seedMode Pr p).th.coef l q K.B.tIn (K.Phi K.B.tIn t x)) =
            fun _ ↦ (0 : ℝ) := by
          grind
        rw [this, Analysis.iterPartial_zero]
        simp [h1]
    rw [LayerKin.solOpNodeVec, hω0, hθ0, zero_smul, add_zero]
  have hramp : ∀ t ∈ I, ramp Pr K.B Nprev t = 1 := by
    intro t ht
    refine Pr.hw.one _ ?_
    have h1 : Nprev⁻¹ ≤ t - K.B.tIn := by linarith [ht.1]
    have := mul_le_mul_of_nonneg_left h1 hNprev.le
    rwa [mul_inv_cancel₀ hNprev.ne'] at this
  have hsol := fun (w : List (Fin 2)) (t : ℝ) ↦
      K.iterPartial_solOp p.N K.B.tIn (seedMode Pr p) l q hθs hωs w t
  have hmainθ : ∀ (w : List (Fin 2)), ∀ t ∈ I,
      iteratedPartialDeriv w
      ((Pres2.smulTime (ramp Pr K.B Nprev) (K.solOp p.N K.B.tIn (seedMode Pr p))).th.g l q t) 0 =
      (if w = [] ∧ (l = 1 ∧ q = 0) then -p.thetaSeed else 0) * K.Rhat t K.B.tIn (e 0) 0 := by
    intro w t ht
    have hfun : (Pres2.smulTime (ramp Pr K.B Nprev) (K.solOp p.N K.B.tIn (seedMode Pr p))).th.g l q
        t = fun x ↦ ramp Pr K.B Nprev t * (K.solOp p.N K.B.tIn (seedMode Pr p)).th.g l q t x := rfl
    rw [hfun, hramp t ht]
    simp only [one_mul]
    rw [(hsol w t).1, hvec w t (hIJ ht), map_smul, PiLp.smul_apply, smul_eq_mul]
  have hmainω : ∀ (w : List (Fin 2)), ∀ t ∈ I,
      iteratedPartialDeriv w
      ((Pres2.smulTime (ramp Pr K.B Nprev) (K.solOp p.N K.B.tIn (seedMode Pr p))).om.g l q t) 0 =
      νl * ((if w = [] ∧ (l = 1 ∧ q = 0) then -p.thetaSeed else 0) * K.Rhat t K.B.tIn (e 0) 1) := by
    intro w t ht
    have hfun : (Pres2.smulTime (ramp Pr K.B Nprev) (K.solOp p.N K.B.tIn (seedMode Pr p))).om.g l q
        t = fun x ↦ ramp Pr K.B Nprev t * (K.solOp p.N K.B.tIn (seedMode Pr p)).om.g l q t x := rfl
    rw [hfun, hramp t ht]
    simp only [one_mul]
    rw [(hsol w t).2, hvec w t (hIJ ht), map_smul, PiLp.smul_apply, smul_eq_mul]
  have hY : ContDiffOn ℝ ∞ (fun s ↦ K.Rhat s K.B.tIn (e 0)) I :=
    ((hRh.comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hIJ hs, le_rfl, hτ.le⟩).clm_apply
      contDiffOn_const)
  have hcol : ∀ (k : Fin 2), ∀ j ≤ jm, ∀ t ∈ I,
      |iteratedDerivWithin j (fun s ↦ K.Rhat s K.B.tIn (e 0) k) I t| ≤ ρR j t := by
    intro k j hj t ht
    rw [duhamelNodeVec_rows_aux_coord ht₁' (fun s ↦ K.Rhat s K.B.tIn (e 0)) hY k j ht]
    have h1 := PiLp.norm_apply_le (iteratedDerivWithin j (fun s ↦ K.Rhat s K.B.tIn (e 0)) I t) k
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (hρR j hj t ht)
  have hrow : ∀ (k : Fin 2) (w : List (Fin 2)), ∀ j ≤ jm, ∀ t ∈ I,
      |iteratedDerivWithin j (fun s ↦ (if w = [] ∧ (l = 1 ∧ q = 0) then -p.thetaSeed else 0) *
          K.Rhat s K.B.tIn (e 0) k) I t| ≤
        if w.length = 0 ∧ l = 1 ∧ q = 0 then |p.thetaSeed| * ρR j t else 0 := by
    intro k w j hj t ht
    rw [iteratedDerivWithin_const_mul_field, abs_mul]
    have hiff : (w.length = 0 ∧ l = 1 ∧ q = 0) ↔ (w = [] ∧ (l = 1 ∧ q = 0)) := by
      rw [List.length_eq_zero_iff]
    by_cases h1 : w = [] ∧ (l = 1 ∧ q = 0)
    · rw [ite_eq_left h1, ite_eq_left (hiff.2 h1), abs_neg]
      exact mul_le_mul_of_nonneg_left (hcol k j hj t ht) (abs_nonneg _)
    · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hiff.1 h))]; simp
  have hthS : ∀ (l' : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((seedMode Pr p).th.g l' sl)) (J ×ˢ univ) := by
    intro l' sl
    by_cases h1 : l' = 1 ∧ sl = 0
    · have := piece_jointSmooth_auxJ_xonly (A := J)
          (φ := fun x : R2 ↦ -(p.thetaSeed * Pr.f (p.ell⁻¹ • x))) hprof
      simpa [seedMode, h1] using this
    · have := piece_jointSmooth_auxJ_xonly (A := J) (φ := fun _ : R2 ↦ (0 : ℝ)) contDiff_const
      simpa [seedMode, h1] using this
  have homS : ∀ (l' : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((seedMode Pr p).om.g l' sl)) (J ×ˢ univ) := by
    fun_prop [seedMode, Analysis.Pres.zero]
  obtain ⟨hSθ, hSω⟩ := K.contDiffOn_uncurry_solOp p.N hΦ hRh (P := seedMode Pr p) hthS homS l q
  have hrampS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ramp Pr K.B Nprev z.1)
      (I ×ˢ Metric.ball (0 : R2) 1) :=
    ((Pr.hw.smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).comp
      contDiff_fst).contDiffOn
  have hι : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (((z.1, K.B.tIn) : ℝ × ℝ), z.2))
      (I ×ˢ Metric.ball (0 : R2) 1) :=
    ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffOn
  have hιm : MapsTo (fun z : ℝ × R2 ↦ (((z.1, K.B.tIn) : ℝ × ℝ), z.2)) (I ×ˢ Metric.ball (0 : R2) 1)
      ((J ×ˢ J) ×ˢ univ) :=
    fun z hz ↦ ⟨⟨hIJ hz.1, le_rfl, hτ.le⟩, mem_univ _⟩
  have hJθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      (Pres2.smulTime (ramp Pr K.B Nprev) (K.solOp p.N K.B.tIn (seedMode Pr p))).th.g l q z.1 z.2)
      (I ×ˢ Metric.ball 0 1) :=
    hrampS.mul (hSθ.comp hι hιm)
  have hJω : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      (Pres2.smulTime (ramp Pr K.B Nprev) (K.solOp p.N K.B.tIn (seedMode Pr p))).om.g l q z.1 z.2)
      (I ×ˢ Metric.ball 0 1) :=
    hrampS.mul (hSω.comp hι hιm)
  refine ⟨⟨⟨1, one_pos, hJθ⟩, fun w _ j hj t ht ↦ ?_⟩, ⟨⟨1, one_pos, hJω⟩, fun w _ j hj t ht ↦ ?_⟩⟩
  · rw [iteratedDerivWithin_congr (fun s hs ↦ hmainθ w s hs) ht]
    exact hrow 0 w j hj t ht
  · rw [iteratedDerivWithin_congr (fun s hs ↦ hmainω w s hs) ht,
        iteratedDerivWithin_const_mul_field, abs_mul]
    beta_reduce
    by_cases h1 : w.length = 0 ∧ l = 1 ∧ q = 0
    · have := hrow 1 w j hj t ht
      rw [ite_eq_left h1] at this ⊢
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    · have := hrow 1 w j hj t ht
      rw [ite_eq_right h1] at this ⊢
      have h0 : |iteratedDerivWithin j (fun s ↦
          (if w = [] ∧ (l = 1 ∧ q = 0) then -p.thetaSeed else 0) *
          K.Rhat s K.B.tIn (e 0) 1) I t| = 0 := le_antisymm this (abs_nonneg _)
      rw [h0, mul_zero]

/-- Node rows of the main piece of the recipe after the ramp: `LayerKin.nodeTimeRows_mainPiece` for
the kinematics of the recipe. Only the value at the node of harmonic 1, slot 0, is nonzero, with
time derivatives at most `|θ_seed| ρR j t` from the bounds `ρR` on the first column of
`R̂(t, t_in)`, and `|ν l|` times that for the vorticity. -/
theorem nodeRows_mainPiece (Pr : Profiles) (p : LayerParams) {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B)
    (hτ : B.tIn < B.τ) (Nprev : ℝ) (hNprev : 0 < Nprev)
    (hΦ : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ R.Phi z.1 z.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    (hRh : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ R.Rhat z.1 z.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    {t₁ τ' : ℝ} (ht₁ : B.tIn + Nprev⁻¹ ≤ t₁) (ht₁' : t₁ < τ') (hτ' : τ' ≤ B.τ) (jm mt : ℕ)
    (ρR : ℕ → ℝ → ℝ)
    (hρR : ∀ j ≤ jm, ∀ t ∈ Icc t₁ τ',
      ‖iteratedDerivWithin j (fun s ↦ R.Rhat s B.tIn (e 0)) (Icc t₁ τ') t‖ ≤ ρR j t)
    (l : ℕ) (q : Fin 2) :
    NodeTimeRows (Icc t₁ τ') ((mainPiece Pr p R Nprev).th.g l q) jm mt
        (fun j m t ↦ if m = 0 ∧ l = 1 ∧ q = 0 then |p.thetaSeed| * ρR j t else 0) ∧
      NodeTimeRows (Icc t₁ τ') ((mainPiece Pr p R Nprev).om.g l q) jm mt
        (fun j m t ↦ if m = 0 ∧ l = 1 ∧
          q = 0 then |B.nu κ p.N * l| * (|p.thetaSeed| * ρR j t) else 0) :=
  R.layerKin.nodeTimeRows_mainPiece Pr p hτ Nprev hNprev hΦ hRh ht₁ ht₁' hτ' jm mt ρR hρR l q

/-- A bound on the node jets of the Duhamel term from a bound on the propagator. -/
theorem LayerKin.norm_duhamelNodeVec_le (K : LayerKin) (G : ℝ → ℝ) {CR γ : ℝ}
    (hprop : ∀ s ∈ Icc K.B.tIn K.B.τ, ∀ t ∈ Icc K.B.tIn K.B.τ, s ≤ t →
      ‖K.Rhat t s‖ * G s ≤ CR * G t)
    (hγ : 0 ≤ γ) (hΦ : ∀ s ∈ Icc K.B.tIn K.B.τ, ∀ t ∈ Icc K.B.tIn K.B.τ, ‖K.Phi s t‖ ≤ γ)
    (hg : ∀ s ∈ Icc K.B.tIn K.B.τ, 0 ≤ G s) (νl : ℝ) (H : Pres2) (l : ℕ) (q : Fin 2)
    (w : List (Fin 2))
    (hθ : ∀ s ∈ Icc K.B.tIn K.B.τ, ContDiff ℝ ∞ (H.th.coef l q s))
    (hω : ∀ s ∈ Icc K.B.tIn K.B.τ, ContDiff ℝ ∞ (H.om.coef l q s))
    {Sθ Sω : ℝ} (hSθ : 0 ≤ Sθ) (hSω : 0 ≤ Sω)
    (hbθ : ∀ s ∈ Icc K.B.tIn K.B.τ, ∀ c : Fin w.length → Fin 2,
      |iteratedPartialDeriv (List.ofFn c) (H.th.coef l q s) 0| ≤ G s * Sθ)
    (hbω : ∀ s ∈ Icc K.B.tIn K.B.τ, ∀ c : Fin w.length → Fin 2,
      |iteratedPartialDeriv (List.ofFn c) (H.om.coef l q s) 0| ≤ G s * Sω) :
    ∀ t ∈ Icc K.B.tIn K.B.τ,
      ‖K.duhamelNodeVec νl H l q w t‖ ≤
          (t - K.B.tIn) * (CR * G t * (2 * γ) ^ w.length * (Sθ + |νl|⁻¹ * Sω)) := by
  intro t ht
  have hle : ∀ s ∈ Set.uIoc K.B.tIn t, ‖K.Rhat t s (K.solOpNodeVec νl H l q w s t)‖ ≤
      CR * G t * (2 * γ) ^ w.length * (Sθ + |νl|⁻¹ * Sω) := by
    intro s hs
    rw [Set.uIoc_of_le ht.1] at hs
    have hs' : s ∈ Icc K.B.tIn K.B.τ := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hgs := hg s hs'
    have hv := K.norm_solOpNodeVec_le νl H l q w s t (hθ s hs') (hω s hs') (G s * Sθ) (G s * Sω)
      (hbθ s hs') (hbω s hs')
    have hv' : ‖K.solOpNodeVec νl H l q w s t‖ ≤
        (2 * γ) ^ w.length * (G s * (Sθ + |νl|⁻¹ * Sω)) := by
      refine hv.trans ?_
      have h2 : (2 * ‖K.Phi s t‖) ^ w.length ≤ (2 * γ) ^ w.length :=
        pow_le_pow_left₀ (by positivity) (by linarith [hΦ s hs' t ht]) _
      have h3 : G s * Sθ + |νl|⁻¹ * (G s * Sω) = G s * (Sθ + |νl|⁻¹ * Sω) := by ring
      have h4 : 0 ≤ G s * Sθ + |νl|⁻¹ * (G s * Sω) := by positivity
      exact mul_le_mul h2 h3.le h4 (by positivity)
    calc ‖K.Rhat t s (K.solOpNodeVec νl H l q w s t)‖
        ≤ ‖K.Rhat t s‖ * ‖K.solOpNodeVec νl H l q w s t‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖K.Rhat t s‖ * ((2 * γ) ^ w.length * (G s * (Sθ + |νl|⁻¹ * Sω))) :=
        mul_le_mul_of_nonneg_left hv' (norm_nonneg _)
      _ = (‖K.Rhat t s‖ * G s) * ((2 * γ) ^ w.length * (Sθ + |νl|⁻¹ * Sω)) := by ring
      _ ≤ (CR * G t) * ((2 * γ) ^ w.length * (Sθ + |νl|⁻¹ * Sω)) :=
          mul_le_mul_of_nonneg_right (hprop s hs' t ht hs.2) (by positivity)
      _ = _ := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hle
  rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at h
  calc ‖K.duhamelNodeVec νl H l q w t‖ = ‖∫ s in K.B.tIn..t,
        K.Rhat t s (K.solOpNodeVec νl H l q w s t)‖ := rfl
    _ ≤ (CR * G t * (2 * γ) ^ w.length * (Sθ + |νl|⁻¹ * Sω)) * (t - K.B.tIn) := h
    _ = _ := by ring

/-- Node rows of the Duhamel term of a source `H` after the ramp. Suppose the coefficients of `H`
have node rows `aH(t) Λ^m rowG c n Θ^n` (and `aHω` for the vorticity) with `Θ ≥ L + bbar |σ|`, and
their jets at the node are at most `growth(s) S m` and `growth(s) Sω m` at every time. Then the
Duhamel term has node rows one order higher in time, with size
`T_era |CR'| growth(t) (2γ*)^m (S m + |νl|⁻¹ Sω m) + (aH + |νl|⁻¹ aHω) Λ^m` and rate
`(4(mt + 1) + 1) Θ`, and `|ν l|` times that for the vorticity. -/
theorem nodeRows_nextPiece {κ : ℝ} {B : Background} (p : LayerParams) (R : RecipeKin κ p.M B)
    (K : S4Const) {Nprev Cg : ℝ}
    (hG : GaugeHyp κ p B K Nprev Cg) (hH : S4Hyp R p K) (hA : AmpBound p R) {i : ℕ} {L : ℝ}
    (hBT : BgTimeData κ p B K i L)
    (hAB : ContDiffOn ℝ ∞ (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ))
    {t₁ bbar : ℝ} (ht₁ : B.tIn ≤ t₁) (ht₁τ : t₁ < B.τ) (hbbar : 0 ≤ bbar)
    (hB : ∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
      ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
        bbar * L ^ a)
    (N : ℝ) (H : Pres2)
    (hth : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.th.g l sl z.1 z.2) (Icc B.tIn B.τ ×ˢ univ))
    (hom : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.om.g l sl z.1 z.2) (Icc B.tIn B.τ ×ˢ univ))
    (l : ℕ) (q : Fin 2) (mt : ℕ) {c Λ Θ : ℝ} (hc : 2 ≤ c) (hΛ : 0 ≤ Λ)
    (hΘ : L + bbar * |B.sigma κ| ≤ Θ) (hΘ1 : 1 ≤ Θ)
    {aH aHω : ℝ → ℝ} (haH : ∀ t, 0 ≤ aH t) (haHω : ∀ t, 0 ≤ aHω t)
    (hHθ : NodeTimeRows (Icc t₁ B.τ) (H.th.g l q) i mt (fun n m t ↦
      aH t * Λ ^ m * (rowG c n * Θ ^ n)))
    (hHω : NodeTimeRows (Icc t₁ B.τ) (H.om.g l q) i mt (fun n m t ↦
      aHω t * Λ ^ m * (rowG c n * Θ ^ n)))
    {S Sω : ℕ → ℝ} (hS : ∀ m, 0 ≤ S m) (hSω0 : ∀ m, 0 ≤ Sω m)
    (hSθ : ∀ s ∈ Icc B.tIn B.τ, ∀ v : List (Fin 2), v.length ≤ mt →
      |iteratedPartialDeriv v (H.th.coef l q s) 0| ≤ R.growth s * S v.length)
    (hSω : ∀ s ∈ Icc B.tIn B.τ, ∀ v : List (Fin 2), v.length ≤ mt →
      |iteratedPartialDeriv v (H.om.coef l q s) 0| ≤ R.growth s * Sω v.length) :
    NodeTimeRows (Icc t₁ B.τ) ((duhamel R N H).th.g l q) (i + 1) mt
        (fun n m t ↦
          (K.Tera * (|K.CR'| * R.growth t * (2 * p.gammaStar) ^ m *
            (S m + |B.nu κ N * l|⁻¹ * Sω m)) +
            (aH t + |B.nu κ N * l|⁻¹ * aHω t) * Λ ^ m) * rowG c n *
              ((4 * ((mt : ℝ) + 1) + 1) * Θ) ^ n) ∧
      NodeTimeRows (Icc t₁ B.τ) ((duhamel R N H).om.g l q) (i + 1) mt
        (fun n m t ↦ |B.nu κ N * l| *
          ((K.Tera * (|K.CR'| * R.growth t * (2 * p.gammaStar) ^ m *
            (S m + |B.nu κ N * l|⁻¹ * Sω m)) +
            (aH t + |B.nu κ N * l|⁻¹ * aHω t) * Λ ^ m) * rowG c n *
              ((4 * ((mt : ℝ) + 1) + 1) * Θ) ^ n)) := by
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁
  have hU := uniqueDiffOn_Icc ht₁τ
  have hUe := uniqueDiffOn_Icc hab
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hLΘ : L ≤ Θ := le_trans (le_add_of_nonneg_right (by positivity)) hΘ
  have hσΘ : bbar * |B.sigma κ| ≤ Θ := le_trans (le_add_of_nonneg_left hL0) hΘ
  have hΘ0 : 0 ≤ Θ := by linarith
  have hγ1 : 1 ≤ p.gammaStar := by
    have h1 := hH.deform B.tIn ⟨le_rfl, hab.le⟩ B.tIn ⟨le_rfl, hab.le⟩
    rwa [R.flow.init B.tIn ⟨le_rfl, hab.le⟩, ContinuousLinearMap.norm_id] at h1
  have hγ0 : 0 ≤ p.gammaStar := by linarith
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  obtain ⟨hΦc, hRc⟩ := piece_jointSmooth_auxProps R hwf hG.Aflat.1 (fun t ht ↦ (hH.stretch t ht).1)
  have hαD : ∀ n ≤ i, ∀ t ∈ Icc t₁ B.τ, ‖iteratedDerivWithin n (fun s ↦ B.D s) (Icc t₁ B.τ) t‖ ≤
      L ^ (n + 1) := by
    intro n hn t ht
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_subset hera hU hUe (hBT.smoothD.of_le (hle n)) ht,
        ← iteratedDerivWithin_eq_iteratedFDerivWithin]
    exact hBT.dtD n hn t (hera ht)
  have hslθ : ∀ s ∈ Icc B.tIn B.τ, ContDiff ℝ ∞ (H.th.coef l q s) := by
    intro s hs
    by_cases hl : l ≤ H.th.L
    · have h := nodeRows_bgSplit_aux_slice (g := fun s x ↦ H.th.g l q s x) (hth l q) hs
      have hfun : H.th.coef l q s = H.th.g l q s := by funext x; simp [Analysis.Pres.coef, hl]
      rw [hfun]; exact contDiffOn_univ.1 h
    · have hfun : H.th.coef l q s = fun _ ↦ 0 := by funext x; simp [Analysis.Pres.coef, hl]
      rw [hfun]; exact contDiff_const
  have hslω : ∀ s ∈ Icc B.tIn B.τ, ContDiff ℝ ∞ (H.om.coef l q s) := by
    intro s hs
    by_cases hl : l ≤ H.om.L
    · have h := nodeRows_bgSplit_aux_slice (g := fun s x ↦ H.om.g l q s x) (hom l q) hs
      have hfun : H.om.coef l q s = H.om.g l q s := by funext x; simp [Analysis.Pres.coef, hl]
      rw [hfun]; exact contDiffOn_univ.1 h
    · have hfun : H.om.coef l q s = fun _ ↦ 0 := by funext x; simp [Analysis.Pres.coef, hl]
      rw [hfun]; exact contDiff_const
  have hprop : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, s ≤ t → ‖R.Rhat t s‖ * R.growth s ≤
      |K.CR'| * R.growth t :=
    fun s hs t ht hst ↦ (hH.propagator s hs t ht hst).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (hA t ht).1)
  set Mv : ℕ → ℝ → ℝ := fun m t ↦
      K.Tera * (|K.CR'| * R.growth t * (2 * p.gammaStar) ^ m *
        (S m + |B.nu κ N * l|⁻¹ * Sω m)) with hMv
  have hMvb : ∀ v : List (Fin 2), v.length ≤ mt →
      ∀ t ∈ Icc t₁ B.τ, ‖R.layerKin.duhamelNodeVec (B.nu κ N * l) H l q v t‖ ≤ Mv v.length t := by
    intro v hv t ht
    have ht' := hera ht
    have h := R.layerKin.norm_duhamelNodeVec_le R.growth hprop hγ0
        (fun s hs t ht ↦ hH.deform t ht s hs) (fun s hs ↦ (hA s hs).1)
      (B.nu κ N * l) H l q v hslθ hslω (hS v.length) (hSω0 v.length)
      (fun s hs c' ↦ by simpa [List.length_ofFn] using hSθ s hs (List.ofFn c') (by simp [hv]))
      (fun s hs c' ↦ by simpa [List.length_ofFn] using hSω s hs (List.ofFn c') (by simp [hv])) t ht'
    refine h.trans ?_
    have hT : t - B.tIn ≤ K.Tera := by linarith [hH.eraLength, ht'.2]
    have h0 : 0 ≤ |K.CR'| * R.growth t * (2 * p.gammaStar) ^ v.length *
        (S v.length + |B.nu κ N * l|⁻¹ * Sω v.length) := by
      have := (hA t ht').1; have := hS v.length; have := hSω0 v.length; positivity
    exact mul_le_mul_of_nonneg_right hT h0
  have hMv0 : ∀ m t, t ∈ Icc t₁ B.τ → 0 ≤ Mv m t := fun m t ht ↦ by
    have := (hA t (hera ht)).1; have := hS m; have := hSω0 m
    have hT : 0 ≤ K.Tera := by linarith [hH.eraLength, hab]
    simp only [hMv]; positivity
  have hα0 : ∀ n, 0 ≤ bbar * L ^ n ∧ 0 ≤ L ^ (n + 1) := fun n ↦ ⟨by positivity, by positivity⟩
  have hduh := nodeRows_duhamel R hab hBT.smoothD hΦc hRc hAB N H hth hom l q ht₁ ht₁τ le_rfl i mt
    (fun n ↦ bbar * L ^ n) (fun n ↦ L ^ (n + 1)) (fun n m t ↦ aH t * Λ ^ m * (rowG c n * Θ ^ n))
    (fun n m t ↦ aHω t * Λ ^ m * (rowG c n * Θ ^ n)) Mv hα0 hB hαD
    (nodeRows_coef _ l q hHθ) (nodeRows_coef _ l q hHω) hMvb
  have hode : ∀ m ≤ mt, ∀ t ∈ Icc t₁ B.τ, ∀ j,
      odeBoundInhom (fun n ↦ 4 * (|B.sigma κ| * (bbar * L ^ n) + (m : ℝ) * L ^ (n + 1)))
        (fun n ↦ aH t * Λ ^ m * (rowG c n * Θ ^ n) +
          |B.nu κ N * l|⁻¹ * (aHω t * Λ ^ m * (rowG c n * Θ ^ n)))
        (Mv m t) j ≤ (Mv m t + (aH t + |B.nu κ N * l|⁻¹ * aHω t) * Λ ^ m) * rowG c j *
          ((4 * ((mt : ℝ) + 1) + 1) * Θ) ^ j := by
    intro m hm t ht j
    have hmt : (m : ℝ) ≤ mt := by exact_mod_cast hm
    refine odeBoundInhom_rowG _ _ (Mv m t) ((aH t + |B.nu κ N * l|⁻¹ * aHω t) * Λ ^ m)
        (4 * ((mt : ℝ) + 1)) Θ c (hMv0 m t ht)
      (by have := haH t; have := haHω t; positivity) (by positivity) hΘ1 hc
        (fun n ↦ ⟨by positivity, ?_⟩) (fun n ↦ ⟨?_, ?_⟩) j
    · have h1 : |B.sigma κ| * (bbar * L ^ n) ≤ Θ ^ (n + 1) := by
        rw [pow_succ]
        calc |B.sigma κ| * (bbar * L ^ n) = (bbar * |B.sigma κ|) * L ^ n := by ring
          _ ≤ Θ * Θ ^ n := mul_le_mul hσΘ (pow_le_pow_left₀ hL0 hLΘ n) (by positivity) hΘ0
          _ = Θ ^ n * Θ := by ring
      have h2 : (m : ℝ) * L ^ (n + 1) ≤ (mt : ℝ) * Θ ^ (n + 1) :=
        mul_le_mul hmt (pow_le_pow_left₀ hL0 hLΘ _) (by positivity) (by positivity)
      nlinarith [pow_nonneg hΘ0 (n + 1)]
    · have := haH t; have := haHω t; have hr : 0 ≤ rowG c n := by unfold rowG; positivity
      positivity
    · exact le_of_eq (by ring)
  refine ⟨nodeRows_mono hduh.1 le_rfl le_rfl fun j _ m hm t ht ↦ hode m hm t ht j,
    nodeRows_mono hduh.2 le_rfl le_rfl fun j _ m hm t ht ↦ ?_⟩
  exact mul_le_mul_of_nonneg_left (hode m hm t ht j) (abs_nonneg _)

end Layer
end BoussinesqBlowup
