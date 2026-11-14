/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.InnerProductSpace.Calculus

public import AffineCore.Design.Statement.TwoScale

/-!
# The chain rule dictionary of Lemma 5.8 (a)

The fields of a layer are lifts `x ↦ Φ(t, N ⟨ζ(t), x⟩, M⁻¹(t) x)` of functions on the cascade
variables. Part (a) of Lemma 5.8 turns their space and time derivatives into lifts of the operators
`XiAt` and `X0At` applied to `Φ`, using the dictionary of Lemma 2.3 (`PartialDerivLiftStatement`,
`TimeDerivLiftStatement`). `dict_pd_58` and `dict_pdt_58` are the two rules with `ζ = M⁻ᵀ p`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.LiftChainRuleFacts

open BoussinesqBlowup AffineCore.TwoScale
open AffineCore.CascadeClasses (dd dirA natural dperp Js brA)

/-- Given Lemma 2.3 (Xi), the `i`-th space derivative of the lift of a `C¹` function `Φ` is the lift
of `XiAt N (Minv t) p i Φ`, at a time where `M` and `Minv` are inverse with `det M = 1` and
`ζ = Minvᵀ p`. -/
private theorem natural_pd_eq_58 (hXi : PartialDerivLiftStatement) {N : ℝ} {ζ : ℝ → R2}
    {M Minv : ℝ → Mat2} {p : R2}
    {Φ : ℝ × ℝ × R2 → ℝ} {U : Set (ℝ × ℝ × R2)} (hU : IsOpen U) (hΦ : ContDiffOn ℝ 1 Φ U)
    {t : ℝ} (hinv : IsTwoSidedInv (M t) (Minv t)) (hdet : Mat2.det (M t) = 1)
    (hζ : ζ t = covec (Minv t) p) {x : R2} (hx : (t, N * inner ℝ (ζ t) x, Minv t x) ∈ U)
    (i : Fin 2) :
    pd i (fun y ↦ natural N ζ Minv Φ (t, y)) x
      = natural N ζ Minv (XiAt N (Minv t) p i Φ) (t, x) := by
  have e : (fun y ↦ natural N ζ Minv Φ (t, y))
      = fun y ↦ natural N (fun _ ↦ covec (Minv t) p) (fun _ ↦ Minv t) Φ (t, y) := by
    funext y; simp [natural, hζ]
  rw [e, hXi (M t) (Minv t) p N U Φ t x i ⟨hinv, hdet, hU, by rwa [hζ] at hx⟩ hΦ]
  simp [natural, hζ]

/-- The lift of a `C¹` function is differentiable in time where the phase and the inverse flow map
are. -/
private theorem differentiableAt_natural_time_58 {N : ℝ} {ζ : ℝ → R2} {Minv : ℝ → Mat2}
    {Φ : ℝ × ℝ × R2 → ℝ} {U : Set (ℝ × ℝ × R2)} (hU : IsOpen U) (hΦ : ContDiffOn ℝ 1 Φ U)
    {t : ℝ} {x : R2} (hsd : DifferentiableAt ℝ (fun τ ↦ inner ℝ (ζ τ) x) t)
    (hMinvd : DifferentiableAt ℝ Minv t) (hx : (t, N * inner ℝ (ζ t) x, Minv t x) ∈ U) :
    DifferentiableAt ℝ (fun τ ↦ natural N ζ Minv Φ (τ, x)) t := by
  have hγ : DifferentiableAt ℝ (fun τ ↦ ((τ, N * inner ℝ (ζ τ) x, Minv τ x) : ℝ × ℝ × R2)) t := by
    fun_prop
  have hΦd : DifferentiableAt ℝ Φ (t, N * inner ℝ (ζ t) x, Minv t x) :=
    (hΦ.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)
  exact hΦd.comp t hγ

/-- Given Lemma 2.3 (X0), the time derivative of the lift of a `C¹` function is the lift of
`X0At N (M t) (Minv t) D p Φ`, when `M' = D M`, `Minv' = -Minv D` with `tr D = 0` and `ζ = Minvᵀ p`
on an interval around `t`. -/
private theorem natural_pdt_eq_58 (hX0 : TimeDerivLiftStatement) {N : ℝ} {ζ : ℝ → R2}
    {M Minv : ℝ → Mat2} {p : R2}
    {Φ : ℝ × ℝ × R2 → ℝ} {U : Set (ℝ × ℝ × R2)} (hU : IsOpen U) (hΦ : ContDiffOn ℝ 1 Φ U)
    {I : Set ℝ} (hI : Convex ℝ I) {t : ℝ} (ht : t ∈ I) (ht0 : 0 < t)
    (hUI : UniqueDiffWithinAt ℝ I t) (hinv : ∀ τ ∈ I, IsTwoSidedInv (M τ) (Minv τ))
    {D : Mat2} (htr : Mat2.tr D = 0) (hM : HasDerivWithinAt M (D ∘L M t) I t)
    (hMinv : HasDerivWithinAt Minv (-(Minv t ∘L D)) I t)
    (hζI : ∀ τ ∈ I, ζ τ = covec (Minv τ) p) {x : R2}
    (hsd : DifferentiableAt ℝ (fun τ ↦ inner ℝ (ζ τ) x) t) (hMinvd : DifferentiableAt ℝ Minv t)
    (hx : (t, N * inner ℝ (ζ t) x, Minv t x) ∈ U) :
    pdt (fun τ y ↦ natural N ζ Minv Φ (τ, y)) t x
      = natural N ζ Minv (X0At N (M t) (Minv t) D p Φ) (t, x) := by
  have hx' : (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) ∈ U := by rwa [hζI t ht] at hx
  have h0 := hX0 I M Minv D p N U Φ t x hI ht hinv htr hM hMinv hU hx' hΦ
  have h1 : HasDerivWithinAt (fun τ ↦ natural N ζ Minv Φ (τ, x))
      (X0At N (M t) (Minv t) D p Φ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)) I t := by
    refine h0.congr_of_mem (fun τ hτ ↦ ?_) ht
    simp [natural, hζI τ hτ]
  have hd := differentiableAt_natural_time_58 (N := N) hU hΦ hsd hMinvd hx
  have h2 : derivWithin (fun τ ↦ natural N ζ Minv Φ (τ, x)) I t
      = deriv (fun τ ↦ natural N ζ Minv Φ (τ, x)) t :=
    hd.hasDerivAt.hasDerivWithinAt.derivWithin hUI
  have h3 := h1.derivWithin hUI
  unfold pdt
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht0), ← h2, h3]
  simp [natural, hζI t ht]

/-- `τ ↦ ⟨Minv(τ)ᵀ p, x⟩` is differentiable where `Minv` is. -/
private theorem differentiableAt_covec_inner_58 {Minv : ℝ → Mat2} {t : ℝ}
    (hMinvd : DifferentiableAt ℝ Minv t) (p x : R2) :
    DifferentiableAt ℝ (fun τ ↦ inner ℝ (covec (Minv τ) p) x) t := by
  have e : (fun τ ↦ inner ℝ (covec (Minv τ) p) x) = fun τ ↦ inner ℝ p (Minv τ x) := by
    funext τ; exact ContinuousLinearMap.adjoint_inner_left (Minv τ) x p
  rw [e]
  exact (differentiableAt_const p).inner ℝ
    ((ContinuousLinearMap.apply ℝ R2 x).differentiableAt.comp t hMinvd)

/-- The space derivative rule with the covector `ζ = Minvᵀ p` built in. -/
theorem dict_pd_58 (hXi : PartialDerivLiftStatement) {N : ℝ} {p : R2} {M Minv : ℝ → Mat2}
    {Φ : ℝ × ℝ × R2 → ℝ} {U : Set (ℝ × ℝ × R2)} (hU : IsOpen U) (hΦ : ContDiffOn ℝ 1 Φ U)
    {t : ℝ} (hinv : IsTwoSidedInv (M t) (Minv t)) (hdet : Mat2.det (M t) = 1) {x : R2}
    (hx : (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) ∈ U) (i : Fin 2) :
    pd i (fun y ↦ natural N (fun τ ↦ covec (Minv τ) p) Minv Φ (t, y)) x
      = natural N (fun τ ↦ covec (Minv τ) p) Minv (XiAt N (Minv t) p i Φ) (t, x) :=
  natural_pd_eq_58 hXi hU hΦ hinv hdet rfl hx i

/-- The time derivative rule with `ζ = Minvᵀ p` built in, on `(0, T)`. -/
theorem dict_pdt_58 (hX0 : TimeDerivLiftStatement) {N : ℝ} {p : R2} {M Minv : ℝ → Mat2}
    {Φ : ℝ × ℝ × R2 → ℝ} {U : Set (ℝ × ℝ × R2)} (hU : IsOpen U) (hΦ : ContDiffOn ℝ 1 Φ U)
    {T t : ℝ} (ht : t ∈ Ioo 0 T) (hinv : ∀ τ ∈ Ioo 0 T, IsTwoSidedInv (M τ) (Minv τ))
    {D : Mat2} (htr : Mat2.tr D = 0) (hM : HasDerivAt M (D ∘L M t) t)
    (hMinv : HasDerivAt Minv (-(Minv t ∘L D)) t) {x : R2}
    (hx : (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) ∈ U) :
    pdt (fun τ y ↦ natural N (fun τ ↦ covec (Minv τ) p) Minv Φ (τ, y)) t x
      = natural N (fun τ ↦ covec (Minv τ) p) Minv (X0At N (M t) (Minv t) D p Φ) (t, x) :=
  natural_pdt_eq_58 hX0 hU hΦ (convex_Ioo 0 T) ht ht.1 (isOpen_Ioo.uniqueDiffWithinAt ht) hinv
    htr hM.hasDerivWithinAt hMinv.hasDerivWithinAt (fun _ _ ↦ rfl)
    (differentiableAt_covec_inner_58 hMinv.differentiableAt p x) hMinv.differentiableAt hx

end AffineCore.Construction.Cascade.LiftChainRuleFacts
