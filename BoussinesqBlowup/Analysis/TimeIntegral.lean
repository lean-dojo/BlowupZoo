/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Analysis.Family
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Time integrals of smooth families

`smoothFam_primitive` shows that `t ↦ ∫ₐ^t F(t, s, ·) ds` is a continuous family of smooth functions
when `F` is one on `[a, b]²`, and that partial derivatives in `x` pass under the integral.
`cnormOn_primitive_le` bounds the `C^n` norm of the integral by `(t - a) β`.
-/

public section

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution

open PDE

/-- A linear functional on the plane is the combination of the coordinate projections with
coefficients its values on the basis. -/
private theorem smoothFam_primitive_aux_clm (L : R2 →L[ℝ] ℝ) :
    L = ∑ i : Fin 2, (L (EuclideanSpace.single i (1 : ℝ))) •
      (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = ∑ i : Fin 2, v i • EuclideanSpace.single i (1 : ℝ) := by
    have := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
    simpa [EuclideanSpace.basisFun_apply] using this.symm
  conv_lhs => rw [hv]
  simp [map_smul, Fin.sum_univ_two, smul_eq_mul, mul_comm]

/-- If both partial derivatives of a family are jointly continuous, so is its derivative. -/
private theorem smoothFam_primitive_aux_fderiv_cont {α : Type*} [TopologicalSpace α] {P : Set α}
    {f : α → R2 → ℝ}
    (hc : ∀ i : Fin 2, ContinuousOn (fun q : α × R2 ↦ ∂[i] (f q.1) q.2) (P ×ˢ univ)) :
    ContinuousOn (fun q : α × R2 ↦ fderiv ℝ (f q.1) q.2) (P ×ˢ univ) := by
  have : (fun q : α × R2 ↦ fderiv ℝ (f q.1) q.2) =
      fun q ↦ ∑ i : Fin 2, (∂[i] (f q.1) q.2) • (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) := by
    funext q
    exact smoothFam_primitive_aux_clm _
  rw [this]
  exact continuousOn_finsetSum _ fun i _ ↦ (hc i).smul continuousOn_const

/-- Reparametrising a continuous family of smooth functions by a continuous map gives such a family.
-/
private theorem smoothFam_primitive_aux_comp {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {P : Set α}
    {Q : Set β} {f : α → R2 → ℝ} (h : SmoothFam P univ f) (g : β → α) (hg : ContinuousOn g Q)
    (hPQ : MapsTo g Q P) : SmoothFam Q univ (fun q x ↦ f (g q) x) := by
  refine ⟨fun q hq ↦ h.smooth _ (hPQ hq), fun w ↦ ?_⟩
  exact (h.joint w).comp (hg.prodMap continuousOn_id) (fun q hq ↦ ⟨hPQ hq.1, mem_univ _⟩)

/-- Iterated partial derivatives of a continuous family of smooth functions form such a family. -/
private theorem smoothFam_primitive_aux_iter {α : Type*} [TopologicalSpace α] {P : Set α}
    {f : α → R2 → ℝ}
    (h : SmoothFam P univ f) (w : List (Fin 2)) :
    SmoothFam P univ (fun p x ↦ iteratedPartialDeriv w (f p) x) := by
  refine ⟨fun p hp ↦ ?_, fun w' ↦ ?_⟩
  · exact contDiffOn_univ.2
        (contDiff_top_iteratedPartialDeriv (contDiffOn_univ.1 (h.smooth p hp)) w)
  · have := h.joint (w' ++ w)
    simpa only [Analysis.iterPartial_append] using this

/-- Differentiation under the integral sign for `x ↦ ∫ s in a..t, φ s x`, when `φ` and the spatial
derivative of its slices are jointly continuous on `Icc a b ×ˢ univ` and every slice is
differentiable. -/
theorem hasFDerivAt_intervalIntegral_of_continuousOn {φ : ℝ → R2 → ℝ} {a b : ℝ}
    (hcont0 : ContinuousOn (fun q : ℝ × R2 ↦ φ q.1 q.2) (Icc a b ×ˢ univ))
    (hcontD : ContinuousOn (fun q : ℝ × R2 ↦ fderiv ℝ (φ q.1) q.2) (Icc a b ×ˢ univ))
    (hdiff : ∀ s ∈ Icc a b, Differentiable ℝ (φ s)) {t : ℝ} (ht : t ∈ Icc a b) (x₀ : R2) :
    IntervalIntegrable (fun s ↦ fderiv ℝ (φ s) x₀) volume a t ∧
      HasFDerivAt (fun x ↦ ∫ s in a..t, φ s x) (∫ s in a..t, fderiv ℝ (φ s) x₀) x₀ := by
  have slice0 : ∀ x, ContinuousOn (fun s ↦ φ s x) (Icc a b) := fun x ↦
    hcont0.comp (f := fun s : ℝ ↦ (s, x)) (continuousOn_id.prodMk continuousOn_const)
      (fun s hs ↦ ⟨hs, mem_univ _⟩)
  have sliceD : ∀ x, ContinuousOn (fun s ↦ fderiv ℝ (φ s) x) (Icc a b) := fun x ↦
    hcontD.comp (f := fun s : ℝ ↦ (s, x)) (continuousOn_id.prodMk continuousOn_const)
      (fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hIcc : uIcc a t ⊆ Icc a b := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hsub : Set.uIoc a t ⊆ Icc a b := by grind
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall x₀ (1 : ℝ))).exists_bound_of_continuousOn
    (hcontD.mono (prod_mono Subset.rfl (subset_univ _)))
  refine ⟨((sliceD x₀).mono hIcc).intervalIntegrable, ?_⟩
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := fun x s ↦ φ s x) (F' := fun x s ↦ fderiv ℝ (φ s) x) (bound := fun _ ↦ C)
    (Metric.closedBall_mem_nhds x₀ zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x ↦
        ((slice0 x).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · exact ((slice0 x₀).mono hIcc).intervalIntegrable
  · exact ((sliceD x₀).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun s hs x hx ↦ hC (s, x) ⟨hsub hs, hx⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun s hs x _ ↦ (hdiff s (hsub hs) x).hasFDerivAt

/-- Differentiation under the time integral: `x ↦ ∫ₐ^t φ(s, x) ds` has derivative
`∫ₐ^t Dφ(s, x₀) ds` at `x₀`. -/
private theorem smoothFam_primitive_aux_hasFDerivAt {φ : ℝ → R2 → ℝ} {a b : ℝ}
    (hφ : SmoothFam (Icc a b) univ φ)
    {t : ℝ} (ht : t ∈ Icc a b) (x₀ : R2) :
    IntervalIntegrable (fun s ↦ fderiv ℝ (φ s) x₀) volume a t ∧
      HasFDerivAt (fun x ↦ ∫ s in a..t, φ s x) (∫ s in a..t, fderiv ℝ (φ s) x₀) x₀ :=
  hasFDerivAt_intervalIntegral_of_continuousOn (hφ.joint [])
    (smoothFam_primitive_aux_fderiv_cont fun i ↦ hφ.joint [i])
    (fun s hs ↦ (contDiffOn_univ.1 (hφ.smooth s hs)).differentiable (by simp)) ht x₀

/-- A partial derivative in `x` passes under the time integral. -/
private theorem smoothFam_primitive_aux_partial {φ : ℝ → R2 → ℝ} {a b : ℝ}
    (hφ : SmoothFam (Icc a b) univ φ)
    {t : ℝ} (ht : t ∈ Icc a b) (i : Fin 2) (x : R2) :
    ∂[i] (fun y ↦ ∫ s in a..t, φ s y) x = ∫ s in a..t, ∂[i] (φ s) x := by
  obtain ⟨hint, hderiv⟩ := smoothFam_primitive_aux_hasFDerivAt hφ ht x
  unfold PDE.partialDeriv
  rw [hderiv.fderiv]
  have :=
    (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i (1 : ℝ))).intervalIntegral_comp_comm hint
  simpa using this.symm

/-- Every iterated partial derivative in `x` passes under the time integral. -/
private theorem smoothFam_primitive_aux_comm {φ : ℝ → R2 → ℝ} {a b : ℝ}
    (hφ : SmoothFam (Icc a b) univ φ) {t : ℝ}
    (ht : t ∈ Icc a b) : ∀ (w : List (Fin 2)) (x : R2),
    iteratedPartialDeriv w (fun y ↦ ∫ s in a..t, φ s y) x = ∫ s in a..t,
      iteratedPartialDeriv w (φ s) x
  | [], _ => rfl
  | i :: w, x => by
    change ∂[i] (iteratedPartialDeriv w fun y ↦ ∫ s in a..t, φ s y) x = _
    have hfun : (iteratedPartialDeriv w fun y ↦ ∫ s in a..t, φ s y) =
        fun y ↦ ∫ s in a..t, iteratedPartialDeriv w (φ s) y :=
      funext fun y ↦ smoothFam_primitive_aux_comm hφ ht w y
    rw [hfun]
    exact smoothFam_primitive_aux_partial (smoothFam_primitive_aux_iter hφ w) ht i x

/-- The time integral `x ↦ ∫ₐ^t φ(s, x) ds` of a continuous family of smooth functions is `C^n` for
every `n`. -/
private theorem smoothFam_primitive_aux_smooth {a b t : ℝ} (ht : t ∈ Icc a b) :
    ∀ (n : ℕ) {φ : ℝ → R2 → ℝ},
    SmoothFam (Icc a b) univ φ → ContDiff ℝ n (fun y ↦ ∫ s in a..t, φ s y)
  | 0, φ, hφ => by
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun x ↦
        (smoothFam_primitive_aux_hasFDerivAt hφ ht x).2.continuousAt
  | n + 1, φ, hφ => by
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have hd : ∀ x, HasFDerivAt (fun y ↦ ∫ s in a..t, φ s y) (∫ s in a..t, fderiv ℝ (φ s) x) x :=
      fun x ↦ (smoothFam_primitive_aux_hasFDerivAt hφ ht x).2
    refine ⟨fun x ↦ (hd x).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    have hf : fderiv ℝ (fun y ↦ ∫ s in a..t, φ s y) = fun x ↦ ∑ i : Fin 2,
        (∫ s in a..t, ∂[i] (φ s) x) • (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) := by
      funext x
      rw [smoothFam_primitive_aux_clm (fderiv ℝ _ x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← smoothFam_primitive_aux_partial hφ ht i x]
      rfl
    rw [hf]
    exact ContDiff.sum fun i _ ↦
      (smoothFam_primitive_aux_smooth ht n (smoothFam_primitive_aux_iter hφ [i])).smul
        contDiff_const

/-- `(t, x) ↦ ∫ₐ^t G(t, s, x) ds` is jointly continuous when `G` is. -/
private theorem smoothFam_primitive_aux_joint {G : ℝ → ℝ → R2 → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hG : ContinuousOn (fun q : (ℝ × ℝ) × R2 ↦ G q.1.1 q.1.2 q.2) ((Icc a b ×ˢ Icc a b) ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × R2 ↦ ∫ s in a..q.1, G q.1 s q.2) (Icc a b ×ˢ univ) := by
  set H : ℝ × R2 → ℝ → ℝ := fun p s ↦ G (projIcc a b hab p.1) (projIcc a b hab s) p.2 with hH
  have hHc : Continuous fun z : (ℝ × R2) × ℝ ↦ H z.1 z.2 := by
    have hmap : Continuous fun z : (ℝ × R2) × ℝ ↦
        (((projIcc a b hab z.1.1 : ℝ), (projIcc a b hab z.2 : ℝ)), z.1.2) := by fun_prop
    have := hG.comp_continuous hmap (fun z ↦
        ⟨⟨(projIcc a b hab z.1.1).property, (projIcc a b hab z.2).property⟩, mem_univ _⟩)
    simpa [hH, Function.comp_def] using this
  have hcont : Continuous fun p : ℝ × R2 ↦ ∫ s in a..p.1, H p s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hHc continuous_fst
  refine hcont.continuousOn.congr fun p hp ↦ ?_
  change ∫ s in a..p.1, G p.1 s p.2 = ∫ s in a..p.1, H p s
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc a b := by
    rw [uIcc_of_le hp.1.1] at hs; exact ⟨hs.1, hs.2.trans hp.1.2⟩
  simp only [hH, projIcc_of_mem hab hp.1, projIcc_of_mem hab hs']

/-- Time primitives of smooth families. If `F(t, s, ·)` is a continuous family of smooth functions
on `[a, b]²`, then so is `t ↦ ∫ₐ^t F(t, s, ·) ds`, and its iterated partials in `x` are the
integrals of those of `F`. -/
theorem smoothFam_primitive {F : ℝ → ℝ → R2 → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : SmoothFam (Icc a b ×ˢ Icc a b) univ (fun p x ↦ F p.1 p.2 x)) :
    SmoothFam (Icc a b) univ (fun t x ↦ ∫ s in a..t, F t s x) ∧
      ∀ t ∈ Icc a b, ∀ w : List (Fin 2), ∀ x : R2,
        iteratedPartialDeriv w (fun y ↦ ∫ s in a..t, F t s y) x = ∫ s in a..t,
          iteratedPartialDeriv w (F t s) x := by
  have slice : ∀ t ∈ Icc a b, SmoothFam (Icc a b) univ (F t) := fun t ht ↦
    smoothFam_primitive_aux_comp hF (fun s ↦ (t, s)) (by fun_prop) (fun s hs ↦ ⟨ht, hs⟩)
  have comm : ∀ t ∈ Icc a b, ∀ w : List (Fin 2), ∀ x : R2,
      iteratedPartialDeriv w (fun y ↦ ∫ s in a..t, F t s y) x = ∫ s in a..t,
        iteratedPartialDeriv w (F t s) x :=
    fun t ht w x ↦ smoothFam_primitive_aux_comm (slice t ht) ht w x
  refine ⟨⟨fun t ht ↦ ?_, fun w ↦ ?_⟩, comm⟩
  · exact contDiffOn_univ.2 (contDiff_infty.2 fun n ↦
        smoothFam_primitive_aux_smooth ht n (slice t ht))
  · have hj := smoothFam_primitive_aux_joint hab (G := fun t s x ↦
        iteratedPartialDeriv w (F t s) x) (hF.joint w)
    refine hj.congr fun q hq ↦ ?_
    exact comm q.1 hq.1 w q.2

/-- If `F(t, s, ·)` has `C^n` norm on `S` at most `β` for `a ≤ s ≤ t ≤ b`, then the time integral
`∫ₐ^t F(t, s, ·) ds` has `C^n` norm on `S` at most `(t - a) β`. -/
theorem cnormOn_primitive_le {F : ℝ → ℝ → R2 → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : SmoothFam (Icc a b ×ˢ Icc a b) univ (fun p x ↦ F p.1 p.2 x)) {S : Set R2} {n : ℕ} {β : ℝ}
    (hβ : 0 ≤ β) (hbd : ∀ t ∈ Icc a b, ∀ s ∈ Icc a t,
      Analysis.cnormOn S n (F t s) ≤ ENNReal.ofReal β) :
    ∀ t ∈ Icc a b, Analysis.cnormOn S n (fun x ↦ ∫ s in a..t, F t s x) ≤
      ENNReal.ofReal ((t - a) * β) := by
  intro t ht
  obtain ⟨-, comm⟩ := smoothFam_primitive hab hF
  unfold Analysis.cnormOn
  refine iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun x ↦ iSup_le fun hx ↦ ?_
  rw [comm t ht w x]
  have hbound : ∀ s ∈ Set.uIoc a t, ‖iteratedPartialDeriv w (F t s) x‖ ≤ β := by
    intro s hs
    rw [uIoc_of_le ht.1] at hs
    have h1 : (‖iteratedPartialDeriv w (F t s) x‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal β := by
      refine le_trans ?_ (hbd t ht s ⟨hs.1.le, hs.2⟩)
      unfold Analysis.cnormOn
      exact le_iSup_of_le w (le_iSup_of_le hw (le_iSup_of_le x (le_iSup_of_le hx le_rfl)))
    rw [← eNorm_eq_nnNorm, ← ofReal_norm] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hβ).1 h1
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at h2
  rw [← eNorm_eq_nnNorm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h2.trans_eq (mul_comm _ _))

end Evolution
end BoussinesqBlowup
