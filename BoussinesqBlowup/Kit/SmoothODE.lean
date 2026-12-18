/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Kit.LinPropagator
public import BoussinesqBlowup.Analysis.PolynomialTransport.Truncation
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Smooth dependence for ordinary differential equations

A solution of `Y' = V(t, Y)` on `[a, b]` is smooth there when `V` is jointly smooth on
`[a, b] × E` (`ode_contDiffOn`), which covers linear equations and the planar propagators
`Layer.IsLinPropagator`, jointly in both times (`linPropagator_contDiffOn_joint`). We also show
that derivatives in space and jets at the origin of a jointly smooth family are smooth in
time, that solutions of the truncated transport equation `BoussinesqBlowup.Analysis.SolvesTrunc` are
smooth, and that the primitive `(t, x) ↦ ∫_a^t F t s x ds` of a jointly smooth integrand is jointly
smooth (`parametricPrimitive_contDiffOn`), with its time derivative given by
`parametricPrimitive_hasDerivWithinAt_aux0`.
-/

public section

noncomputable section
open Real Set MeasureTheory
open scoped ContDiff Topology

namespace BoussinesqBlowup.Kit

open PDE

universe u

/-- A solution of `Y' = V(t, Y)` on `[a, b]`, with derivatives taken within `[a, b]`, is smooth on
`[a, b]` when `V` is jointly smooth on `[a, b] × E`. -/
theorem ode_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : ℝ → E → E) (a b : ℝ)
    (hV : ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ V z.1 z.2) (Icc a b ×ˢ univ)) (Y : ℝ → E)
    (hY : ∀ t ∈ Icc a b, HasDerivWithinAt Y (V t (Y t)) (Icc a b) t) :
    ContDiffOn ℝ ∞ Y (Icc a b) := by
  rcases lt_or_ge a b with hab | hba
  swap
  · intro x hx
    rw [(Set.subsingleton_Icc_of_ge hba).eq_singleton_of_mem hx]
    exact contDiffWithinAt_singleton
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hmaps : MapsTo (fun t ↦ (t, Y t)) (Icc a b) (Icc a b ×ˢ (univ : Set E)) :=
    fun t ht ↦ ⟨ht, mem_univ _⟩
  suffices h : ∀ n : ℕ, ContDiffOn ℝ n Y (Icc a b) from contDiffOn_infty.2 h
  intro n
  induction n with
  | zero =>
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
    exact fun t ht ↦ (hY t ht).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hU]
    refine ⟨fun t ht ↦ (hY t ht).differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
    have hrhs : ContDiffOn ℝ n (fun t ↦ V t (Y t)) (Icc a b) :=
      (hV.of_le (by exact_mod_cast le_top)).comp (contDiffOn_id.prodMk ih) hmaps
    exact hrhs.congr (fun t ht ↦ (hY t ht).derivWithin (hU t ht))

/-- A solution of the linear equation `Y' = A t Y + f t` on `[a, b]` is smooth there when `A` and
`f` are. -/
theorem linearODE_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → E →L[ℝ] E)
    (f : ℝ → E) (a b : ℝ) (hA : ContDiffOn ℝ ∞ A (Icc a b))
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) (Y : ℝ → E)
    (hY : ∀ t ∈ Icc a b, HasDerivWithinAt Y (A t (Y t) + f t) (Icc a b) t) :
    ContDiffOn ℝ ∞ Y (Icc a b) := by
  have hV : ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ A z.1 z.2 + f z.1) (Icc a b ×ˢ univ) := by
    apply ContDiffOn.add
    · exact (hA.comp contDiffOn_fst (fun _ ↦ And.left)).clm_apply contDiffOn_snd
    · exact hf.comp contDiffOn_fst (fun z hz ↦ hz.1)
  exact ode_contDiffOn (fun t y ↦ A t y + f t) a b hV Y hY

/-- A propagator of a smooth planar linear system is smooth in its first time for each fixed
starting time. -/
private theorem linPropagator_contDiffOn_left (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 : ℝ)
    (hA : ContDiffOn ℝ ∞ A (Icc t0 t1)) (Φ : ℝ → ℝ → (R2 →L[ℝ] R2))
    (hΦ : Layer.IsLinPropagator A (Icc t0 t1) Φ) :
    ∀ s ∈ Icc t0 t1, ContDiffOn ℝ ∞ (fun t ↦ Φ t s) (Icc t0 t1) := by
  intro s hs
  have hV : ContDiffOn ℝ ∞ (fun z : ℝ × (R2 →L[ℝ] R2) ↦ (A z.1).comp z.2) (Icc t0 t1 ×ˢ univ) :=
    (hA.comp contDiffOn_fst (fun _ ↦ And.left)).clm_comp contDiffOn_snd
  exact ode_contDiffOn (fun τ Ψ ↦ (A τ).comp Ψ) t0 t1 hV (fun τ ↦ Φ τ s)
      (fun t ht ↦ hΦ.eqn s hs t ht)

/-- A propagator `Φ t s` of a smooth planar linear system is jointly smooth in `(t, s)` on
`[t0, t1]^2`. -/
theorem linPropagator_contDiffOn_joint (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 : ℝ)
    (hA : ContDiffOn ℝ ∞ A (Icc t0 t1)) (Φ : ℝ → ℝ → (R2 →L[ℝ] R2))
    (hΦ : Layer.IsLinPropagator A (Icc t0 t1) Φ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (Icc t0 t1 ×ˢ Icc t0 t1) := by
  rcases lt_or_ge t1 t0 with h10 | h01
  · rw [Icc_eq_empty (not_le.mpr h10), Set.empty_prod]
    exact contDiffOn_empty
  have h0 : t0 ∈ Icc t0 t1 := left_mem_Icc.mpr h01
  have hleft := linPropagator_contDiffOn_left A t0 t1 hA Φ hΦ t0 h0
  have hAc : ContinuousOn A (Icc t0 t1) := hA.continuousOn
  have hunit : ∀ s ∈ Icc t0 t1, ∃ u : (R2 →L[ℝ] R2)ˣ, (u : R2 →L[ℝ] R2) = Φ s t0 ∧
      (↑u⁻¹ : R2 →L[ℝ] R2) = Φ t0 s := by
    intro s hs
    have h1 := Layer.linPropagator_inv A t0 t1 hAc Φ hΦ t0 h0 s hs
    have h2 := Layer.linPropagator_inv A t0 t1 hAc Φ hΦ s hs t0 h0
    refine ⟨⟨Φ s t0, Φ t0 s, ?_, ?_⟩, rfl, rfl⟩
    · rw [ContinuousLinearMap.mul_def]; exact h1
    · rw [ContinuousLinearMap.mul_def]; exact h2
  have hinv : ContDiffOn ℝ ∞ (fun s ↦ Ring.inverse (Φ s t0)) (Icc t0 t1) := by
    intro s hs
    obtain ⟨u, hu, -⟩ := hunit s hs
    have h1 : ContDiffAt ℝ ∞ Ring.inverse (Φ s t0) := by rw [← hu]; exact contDiffAt_ringInverse ℝ u
    exact h1.comp_contDiffWithinAt s (hleft s hs)
  have hprod : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ Φ p.1 t0 * Ring.inverse (Φ p.2 t0))
      (Icc t0 t1 ×ˢ Icc t0 t1) :=
    (hleft.comp contDiffOn_fst (fun _ ↦ And.left)).mul (hinv.comp contDiffOn_snd (fun p hp ↦ hp.2))
  refine hprod.congr ?_
  rintro ⟨t, s⟩ ⟨ht, hs⟩
  obtain ⟨u, hu, hu'⟩ := hunit s hs
  change Φ t s = Φ t t0 * Ring.inverse (Φ s t0)
  rw [← hu, Ring.inverse_unit, hu', ContinuousLinearMap.mul_def,
    Layer.linPropagator_cocycle A t0 t1 hAc Φ hΦ s hs t0 h0 t ht]

/-- For a family `g t` jointly smooth on `[a, b] × X`, each slice `g t` has the derivative read off
the joint derivative, and `(t, x) ↦ D(g t)(x)` is again jointly smooth. -/
theorem fderiv_slice_contDiffOn {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : ℝ → X → F) (a b : ℝ)
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × X ↦ g z.1 z.2) (Icc a b ×ˢ univ)) :
    (∀ t ∈ Icc a b, ∀ x : X, HasFDerivAt (g t)
        ((fderivWithin ℝ (fun z : ℝ × X ↦ g z.1 z.2) (Icc a b ×ˢ univ) (t, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ X)) x) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × X ↦ fderiv ℝ (g z.1) z.2) (Icc a b ×ˢ univ) := by
  set G : ℝ × X → F := fun z ↦ g z.1 z.2
  set S : Set (ℝ × X) := Icc a b ×ˢ univ with hS
  have h1 : ∀ t ∈ Icc a b, ∀ x : X,
      HasFDerivAt (g t) ((fderivWithin ℝ G S (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ X)) x := by
    intro t ht x
    have hd : HasFDerivWithinAt G (fderivWithin ℝ G S (t, x)) S (t, x) :=
      (hg.differentiableOn (by simp) (t, x) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun y : X ↦ ((t, y) : ℝ × X))
        (ContinuousLinearMap.inr ℝ ℝ X) univ x :=
      (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
    have hmt : MapsTo (fun y : X ↦ ((t, y) : ℝ × X)) univ S := fun y _ ↦ ⟨ht, mem_univ _⟩
    exact (hd.comp x h2 hmt).hasFDerivAt_of_univ
  refine ⟨h1, ?_⟩
  rcases lt_trichotomy a b with hab | hab | hab
  · have hU : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
    have hD : ContDiffOn ℝ ∞ (fun z ↦
        (fderivWithin ℝ G S z).comp (ContinuousLinearMap.inr ℝ ℝ X)) S :=
      ((contDiffOn_infty_iff_fderivWithin hU).1 hg).2.clm_comp contDiffOn_const
    refine hD.congr ?_
    rintro ⟨t, x⟩ ⟨ht, -⟩
    exact (h1 t ht x).fderiv
  · subst hab
    have hga : ContDiff ℝ ∞ (g a) := by
      rw [← contDiffOn_univ]
      exact hg.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y _ ↦
          ⟨left_mem_Icc.mpr le_rfl, mem_univ _⟩)
    have hD : ContDiffOn ℝ ∞ (fun z : ℝ × X ↦ fderiv ℝ (g a) z.2) S :=
      ((contDiff_infty_iff_fderiv.1 hga).2.comp contDiff_snd).contDiffOn
    refine hD.congr ?_
    rintro ⟨t, x⟩ ⟨ht, -⟩
    obtain rfl : t = a := le_antisymm ht.2 ht.1
    rfl
  · rw [hS, Icc_eq_empty (not_le.mpr hab), Set.empty_prod]
    exact contDiffOn_empty

/-- For a planar family jointly smooth on `[a, b] × ℝ^2`, every iterated partial in space is jointly
smooth, and every mixed partial at the origin is smooth in time. -/
theorem iterPartial_slice_contDiffOn (g : ℝ → ℝ^2 → ℝ) (a b : ℝ)
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ^2 ↦ g z.1 z.2) (Icc a b ×ˢ univ)) (L : List (Fin 2)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ^2 ↦ iteratedPartialDeriv L (g z.1) z.2) (Icc a b ×ˢ univ) ∧
      ∀ p q : ℕ, ContDiffOn ℝ ∞ (fun t ↦ Analysis.mixedPartial p q (g t) 0) (Icc a b) := by
  have key : ∀ L' : List (Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × ℝ^2 ↦ iteratedPartialDeriv L' (g z.1) z.2) (Icc a b ×ˢ univ) := by
    intro L'
    induction L' with
    | nil => simpa [iteratedPartialDeriv_word] using hg
    | cons i w ih =>
      have h := (fderiv_slice_contDiffOn (fun t x ↦ iteratedPartialDeriv w (g t) x) a b ih).2
      have h2 := h.clm_apply (contDiffOn_const (c := EuclideanSpace.single i (1 : ℝ)))
      simpa [iteratedPartialDeriv_word, PDE.partialDeriv] using h2
  refine ⟨key L, fun p q ↦ ?_⟩
  have h0 := (key (List.replicate p (0 : Fin 2) ++ List.replicate q (1 : Fin 2))).comp
    (contDiffOn_id.prodMk contDiffOn_const) (fun t ht ↦ ⟨ht, mem_univ (0 : ℝ^2)⟩)
  simpa [Analysis.mixedPartial, Function.comp_def] using h0

/-- For a velocity jointly smooth on `[a, b] × ℝ^2`, its derivatives at the origin `vjet` and their
truncations `truncJet` are smooth in time. -/
theorem truncJet_contDiffOn (u : ℝ → ℝ^2 → ℝ^2) (a b : ℝ)
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ^2 ↦ u z.1 z.2) (Icc a b ×ˢ univ)) (k : ℕ)
    (m : Fin 2) (p q : ℕ) :
    ContDiffOn ℝ ∞ (fun t ↦ Analysis.vjet (u t) m p q) (Icc a b) ∧
      ContDiffOn ℝ ∞ (fun t ↦ Analysis.truncJet k (u t) m p q) (Icc a b) := by
  have hcoord : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ^2 ↦ u z.1 z.2 m) (Icc a b ×ˢ univ) := by fun_prop
  have hv : ContDiffOn ℝ ∞ (fun t ↦ Analysis.vjet (u t) m p q) (Icc a b) := by
    have := (iterPartial_slice_contDiffOn (fun t x ↦ u t x m) a b hcoord []).2 p q
    simpa [Analysis.vjet] using this
  refine ⟨hv, ?_⟩
  by_cases h : p + q ≤ k
  · simpa [Analysis.truncJet, h] using hv
  · simpa [Analysis.truncJet, h] using (contDiffOn_const (c := (0 : ℝ)))

/-- A solution of the truncated transport equation for a jointly smooth velocity is smooth on
`[a, b]`. -/
theorem solvesTrunc_contDiffOn (k l : ℕ) (u : ℝ → ℝ^2 → ℝ^2) (a b : ℝ)
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ^2 ↦ u z.1 z.2) (Icc a b ×ˢ univ)) (G : ℝ → Analysis.Poly l)
    (hG : Analysis.SolvesTrunc k l u (Icc a b) G) :
    ContDiffOn ℝ ∞ G (Icc a b) := by
  have hJ : ∀ (m : Fin 2) (p q : ℕ),
      ContDiffOn ℝ ∞ (fun z : ℝ × Analysis.Poly l ↦ Analysis.truncJet k (u z.1) m p q)
        (Icc a b ×ˢ univ) :=
    fun m p q ↦ (truncJet_contDiffOn u a b hu k m p q).2.comp contDiffOn_fst (fun z hz ↦ hz.1)
  have hC : ∀ i j : ℕ, ContDiffOn ℝ ∞ (fun z : ℝ × Analysis.Poly l ↦ Analysis.Poly.coeff z.2 i j)
      (Icc a b ×ˢ univ) := by
    intro i j
    by_cases h : i + j ≤ l
    · have hsnd : ContDiffOn ℝ ∞ (fun z : ℝ × Analysis.Poly l ↦ z.2) (Icc a b ×ˢ univ) :=
        contDiffOn_snd
      have := (contDiffOn_pi.1 hsnd) ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h⟩
      simpa [Analysis.Poly.coeff, h] using this
    · simpa [Analysis.Poly.coeff, h] using (contDiffOn_const (c := (0 : ℝ)))
  have hV : ContDiffOn ℝ ∞ (fun z : ℝ × Analysis.Poly l ↦ Analysis.truncField k l u z.1 z.2)
      (Icc a b ×ˢ univ) := by
    rw [contDiffOn_pi]
    intro ij
    simp only [Analysis.truncField, Analysis.Poly.ofFn]
    apply ContDiffOn.sub
    · apply ContDiffOn.neg
      apply ContDiffOn.sum
      intro p _
      apply ContDiffOn.sum
      intro q _
      apply ContDiffOn.div_const
      apply ContDiffOn.mul
      · exact (hJ 0 p q).mul contDiffOn_const
      · exact hC _ _
    · apply ContDiffOn.sum
      intro p _
      apply ContDiffOn.sum
      intro q _
      apply ContDiffOn.div_const
      apply ContDiffOn.mul
      · exact (hJ 1 p q).mul contDiffOn_const
      · exact hC _ _
  exact ode_contDiffOn (fun t G ↦ Analysis.truncField k l u t G) a b hV G (fun t ht ↦ hG t ht)

/-- The first derivative of a parametric primitive: for `f` continuous on `S × [a, b]` with
continuous derivative `g` in the parameter, the map `(t, p) ↦ ∫_a^t f(p, s) ds` has the derivative
`(τ, v) ↦ τ f(p, t) + ∫_a^t g(p, s) v ds` within `[a, b] × S`. -/
theorem parametricPrimitive_core_contDiffOn_aux1 {P E : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P]
    [ProperSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Set P) (hS : Convex ℝ S) (hSc : IsClosed S) (a b : ℝ) (hab : a ≤ b) (f : P × ℝ → E)
    (hfc : ContinuousOn f (S ×ˢ Icc a b)) (g : P × ℝ → (P →L[ℝ] E))
    (hgc : ContinuousOn g (S ×ˢ Icc a b))
    (hfg : ∀ p ∈ S, ∀ s ∈ Icc a b, HasFDerivWithinAt (fun q ↦ f (q, s)) (g (p, s)) S p) :
    ∀ τ ∈ Icc a b, ∀ p ∈ S,
      HasFDerivWithinAt (fun z : ℝ × P ↦ ∫ s in a..z.1, f (z.2, s))
        ((ContinuousLinearMap.fst ℝ ℝ P).smulRight (f (p, τ)) +
          (∫ s in a..τ, g (p, s)).comp (ContinuousLinearMap.snd ℝ ℝ P))
        (Icc a b ×ˢ S) (τ, p) := by
  intro τ₀ hτ₀ p₀ hp₀
  have hslice : ∀ p ∈ S, ContinuousOn (fun s ↦ f (p, s)) (Icc a b) := by
    intro p hp
    exact hfc.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs ↦ ⟨hp, hs⟩)
  have hgslice : ContinuousOn (fun s ↦ g (p₀, s)) (Icc a b) :=
    hgc.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs ↦ ⟨hp₀, hs⟩)
  have hii : ∀ p ∈ S, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      IntervalIntegrable (fun s ↦ f (p, s)) MeasureTheory.volume u v := by
    intro p hp u hu v hv
    exact ((hslice p hp).mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have haI : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hgi : IntervalIntegrable (fun s ↦ g (p₀, s)) MeasureTheory.volume a τ₀ :=
    ((hgslice).mono (uIcc_subset_Icc haI hτ₀)).intervalIntegrable
  apply HasFDerivWithinAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hf₁⟩ := Metric.continuousWithinAt_iff.mp (hfc (p₀, τ₀) ⟨hp₀, hτ₀⟩) (ε / 2)
      (by positivity)
  set K : Set (P × ℝ) := (S ∩ Metric.closedBall p₀ 1) ×ˢ Icc a b
  have hKc : IsCompact K := ((isCompact_closedBall p₀ 1).inter_left hSc).prod isCompact_Icc
  have hKsub : K ⊆ S ×ˢ Icc a b := prod_mono inter_subset_left le_rfl
  set ε' : ℝ := ε / (2 * (b - a + 1)) with hε'
  have hε'pos : 0 < ε' := by rw [hε']; positivity
  obtain ⟨δ₂, hδ₂, hg₂⟩ := Metric.uniformContinuousOn_iff.mp
    (hKc.uniformContinuousOn_of_continuous (hgc.mono hKsub)) ε' hε'pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ₁ (min δ₂ 1), by positivity, ?_⟩
  rintro ⟨τ, p⟩ hdist ⟨hτ, hp⟩
  simp only [] at hτ hp
  have hd1 : dist (τ, p) (τ₀, p₀) < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hd2 : dist (τ, p) (τ₀, p₀) < δ₂ :=
    lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
  have hd3 : dist (τ, p) (τ₀, p₀) < 1 :=
    lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
  have hdτ : dist τ τ₀ ≤ dist (τ, p) (τ₀, p₀) := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hdp : dist p p₀ ≤ dist (τ, p) (τ₀, p₀) := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hdisteq : dist (τ, p) (τ₀, p₀) = ‖((τ, p) : ℝ × P) - (τ₀, p₀)‖ := dist_eq_norm _ _
  have hgvi : IntervalIntegrable (fun s ↦ g (p₀, s) (p - p₀)) MeasureTheory.volume a τ₀ :=
    ((hgslice.clm_apply continuousOn_const).mono (uIcc_subset_Icc haI hτ₀)).intervalIntegrable
  have e4 : ((ContinuousLinearMap.fst ℝ ℝ P).smulRight (f (p₀, τ₀)) +
        (∫ s in a..τ₀, g (p₀, s)).comp (ContinuousLinearMap.snd ℝ ℝ P)) (((τ, p) : ℝ × P) -
          (τ₀, p₀)) =
      (τ - τ₀) • f (p₀, τ₀) + ∫ s in a..τ₀, g (p₀, s) (p - p₀) := by
    rw [Prod.mk_sub_mk, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.intervalIntegral_apply hgi]
    rfl
  have e1 : (∫ s in a..τ, f (p, s)) = (∫ s in a..τ₀, f (p, s)) + ∫ s in τ₀..τ, f (p, s) :=
    (intervalIntegral.integral_add_adjacent_intervals (hii p hp a haI τ₀ hτ₀)
      (hii p hp τ₀ hτ₀ τ hτ)).symm
  have e2 : (∫ s in τ₀..τ, (f (p, s) - f (p₀, τ₀))) =
      (∫ s in τ₀..τ, f (p, s)) - (τ - τ₀) • f (p₀, τ₀) := by cas
  have e3 : (∫ s in a..τ₀, (f (p, s) - f (p₀, s) - g (p₀, s) (p - p₀))) =
      (∫ s in a..τ₀, f (p, s)) - (∫ s in a..τ₀, f (p₀, s)) - ∫ s in a..τ₀, g (p₀, s) (p - p₀) := by
    rw [intervalIntegral.integral_sub ((hii p hp a haI τ₀ hτ₀).sub (hii p₀ hp₀ a haI τ₀ hτ₀)) hgvi,
      intervalIntegral.integral_sub (hii p hp a haI τ₀ hτ₀) (hii p₀ hp₀ a haI τ₀ hτ₀)]
  have hsplit : (∫ s in a..τ, f (p, s)) - (∫ s in a..τ₀, f (p₀, s)) -
      ((ContinuousLinearMap.fst ℝ ℝ P).smulRight (f (p₀, τ₀)) +
        (∫ s in a..τ₀, g (p₀, s)).comp (ContinuousLinearMap.snd ℝ ℝ P)) (((τ, p) : ℝ × P) -
          (τ₀, p₀)) =
      (∫ s in τ₀..τ, (f (p, s) - f (p₀, τ₀))) +
        ∫ s in a..τ₀, (f (p, s) - f (p₀, s) - g (p₀, s) (p - p₀)) := by
    rw [e4, e1, e2, e3]
    abel
  have hA : ‖∫ s in τ₀..τ, (f (p, s) - f (p₀, τ₀))‖ ≤ (ε / 2) * |τ - τ₀| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    have hs' : s ∈ uIcc τ₀ τ := uIoc_subset_uIcc hs
    have hsI : s ∈ Icc a b := uIcc_subset_Icc hτ₀ hτ hs'
    have hds : dist s τ₀ ≤ dist τ τ₀ := by
      rw [dist_comm s τ₀, dist_comm τ τ₀]
      exact Real.dist_left_le_of_mem_uIcc hs'
    have hdd : dist (p, s) (p₀, τ₀) < δ₁ := by
      rw [Prod.dist_eq]
      exact lt_of_le_of_lt (max_le (hdp) (le_trans hds hdτ)) hd1
    have := hf₁ ⟨hp, hsI⟩ hdd
    rw [dist_eq_norm] at this
    exact this.le
  have hB : ‖∫ s in a..τ₀, (f (p, s) - f (p₀, s) - g (p₀, s) (p - p₀))‖ ≤
      (ε' * ‖p - p₀‖) * |τ₀ - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    have hsI : s ∈ Icc a b := uIcc_subset_Icc haI hτ₀ (uIoc_subset_uIcc hs)
    set Ks : Set P := S ∩ Metric.closedBall p₀ (dist p p₀)
    have hKconv : Convex ℝ Ks := hS.inter (convex_closedBall p₀ _)
    have hp₀K : p₀ ∈ Ks := ⟨hp₀, Metric.mem_closedBall_self dist_nonneg⟩
    have hpK : p ∈ Ks := ⟨hp, Metric.mem_closedBall.mpr le_rfl⟩
    have hder : ∀ q ∈ Ks, HasFDerivWithinAt (fun q ↦ f (q, s)) (g (q, s)) Ks q :=
      fun q hq ↦ (hfg q hq.1 s hsI).mono inter_subset_left
    have hbound : ∀ q ∈ Ks, ‖g (q, s) - g (p₀, s)‖ ≤ ε' := by
      intro q hq
      have hq1 : dist q p₀ ≤ dist p p₀ := Metric.mem_closedBall.mp hq.2
      have hqK : (q, s) ∈ K :=
        ⟨⟨hq.1, Metric.mem_closedBall.mpr (by linarith [lt_of_le_of_lt hdp hd3])⟩, hsI⟩
      have hp₀K' : (p₀, s) ∈ K := ⟨⟨hp₀, Metric.mem_closedBall_self zero_le_one⟩, hsI⟩
      have hdq : dist (q, s) (p₀, s) < δ₂ := by cas
      have := hg₂ (q, s) hqK (p₀, s) hp₀K' hdq
      rw [dist_eq_norm] at this
      exact this.le
    exact hKconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' hder hbound hp₀K hpK
  change ‖(∫ s in a..τ, f (p, s)) - (∫ s in a..τ₀, f (p₀, s)) -
      ((ContinuousLinearMap.fst ℝ ℝ P).smulRight (f (p₀, τ₀)) +
        (∫ s in a..τ₀, g (p₀, s)).comp (ContinuousLinearMap.snd ℝ ℝ P)) (((τ, p) : ℝ × P) -
          (τ₀, p₀))‖ ≤
      ε * ‖((τ, p) : ℝ × P) - (τ₀, p₀)‖
  rw [hsplit]
  have hN1 : |τ - τ₀| ≤ ‖((τ, p) : ℝ × P) - (τ₀, p₀)‖ := by norm_num
  have hN2 : ‖p - p₀‖ ≤ ‖((τ, p) : ℝ × P) - (τ₀, p₀)‖ := by norm_num
  have hτa : |τ₀ - a| ≤ b - a := by
    rw [abs_of_nonneg (by linarith [hτ₀.1])]
    linarith [hτ₀.2]
  have hε'le : ε' * (b - a) ≤ ε / 2 := by
    rw [hε', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc ‖(∫ s in τ₀..τ, (f (p, s) - f (p₀, τ₀))) +
        ∫ s in a..τ₀, (f (p, s) - f (p₀, s) - g (p₀, s) (p - p₀))‖
      ≤ ‖∫ s in τ₀..τ, (f (p, s) - f (p₀, τ₀))‖ +
        ‖∫ s in a..τ₀, (f (p, s) - f (p₀, s) - g (p₀, s) (p - p₀))‖ := norm_add_le _ _
    _ ≤ (ε / 2) * |τ - τ₀| + (ε' * ‖p - p₀‖) * |τ₀ - a| := add_le_add hA hB
    _ ≤ (ε / 2) * ‖((τ, p) : ℝ × P) - (τ₀, p₀)‖ +
        (ε' * ‖((τ, p) : ℝ × P) - (τ₀, p₀)‖) * (b - a) := by
        apply add_le_add (mul_le_mul_of_nonneg_left hN1 (by positivity))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hN2 hε'pos.le) hτa (abs_nonneg _)
            (by positivity)
    _ = (ε / 2 + ε' * (b - a)) * ‖((τ, p) : ℝ × P) - (τ₀, p₀)‖ := by ring
    _ ≤ ε * ‖((τ, p) : ℝ × P) - (τ₀, p₀)‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        linarith

/-- The induction behind `parametricPrimitive_core_contDiffOn`: for `f` smooth on `S × [a, b]`, the
parametric primitive `(t, p) ↦ ∫_a^t f(p, s) ds` is `C^n` on `[a, b] × S` for every `n`. -/
theorem parametricPrimitive_core_contDiffOn_aux2 {P : Type u} [NormedAddCommGroup P]
    [NormedSpace ℝ P]
    [ProperSpace P] (S : Set P) (hS : Convex ℝ S) (hSc : IsClosed S)
    (hU : UniqueDiffOn ℝ S) (a b : ℝ)
    (hab : a < b) (n : ℕ) :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : P × ℝ → E),
      ContDiffOn ℝ ∞ f (S ×ˢ Icc a b) →
        ContDiffOn ℝ n (fun z : ℝ × P ↦ ∫ s in a..z.1, f (z.2, s)) (Icc a b ×ˢ S) := by
  have hT : UniqueDiffOn ℝ (S ×ˢ Icc a b) := hU.prod (uniqueDiffOn_Icc hab)
  have hT' : UniqueDiffOn ℝ (Icc a b ×ˢ S) := (uniqueDiffOn_Icc hab).prod hU
  have key :
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : P × ℝ → E),
      ContDiffOn ℝ ∞ f (S ×ˢ Icc a b) →
      ContDiffOn ℝ ∞ (fun y ↦ (fderivWithin ℝ f (S ×ˢ Icc a b) y).comp
        (ContinuousLinearMap.inl ℝ P ℝ))
          (S ×ˢ Icc a b) ∧
        ∀ τ ∈ Icc a b, ∀ p ∈ S,
          HasFDerivWithinAt (fun z : ℝ × P ↦ ∫ s in a..z.1, f (z.2, s))
            ((ContinuousLinearMap.fst ℝ ℝ P).smulRight (f (p, τ)) +
              (∫ s in a..τ, (fderivWithin ℝ f (S ×ˢ Icc a b) (p, s)).comp
                (ContinuousLinearMap.inl ℝ P ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ P))
            (Icc a b ×ˢ S) (τ, p) := by
    intro E _ _ _ f hf
    set g : P × ℝ → (P →L[ℝ] E) := fun y ↦
      (fderivWithin ℝ f (S ×ˢ Icc a b) y).comp (ContinuousLinearMap.inl ℝ P ℝ)
    have hgs : ContDiffOn ℝ ∞ g (S ×ˢ Icc a b) :=
      ((contDiffOn_infty_iff_fderivWithin hT).1 hf).2.clm_comp contDiffOn_const
    have hfg : ∀ p ∈ S, ∀ s ∈ Icc a b, HasFDerivWithinAt (fun q ↦ f (q, s)) (g (p, s)) S p := by
      intro p hp s hs
      have h1 : HasFDerivWithinAt f (fderivWithin ℝ f (S ×ˢ Icc a b) (p, s))
          (S ×ˢ Icc a b) (p, s) :=
        (hf.differentiableOn (by simp) (p, s) ⟨hp, hs⟩).hasFDerivWithinAt
      have h2 : HasFDerivWithinAt (fun q : P ↦ (q, s)) (ContinuousLinearMap.inl ℝ P ℝ) S p :=
        (hasFDerivAt_prodMk_left p s).hasFDerivWithinAt
      have hmt : MapsTo (fun q : P ↦ (q, s)) S (S ×ˢ Icc a b) := fun q hq ↦ ⟨hq, hs⟩
      exact h1.comp p h2 hmt
    exact ⟨hgs, parametricPrimitive_core_contDiffOn_aux1 S hS hSc a b hab.le f hf.continuousOn g
      hgs.continuousOn hfg⟩
  induction n with
  | zero =>
    intro E _ _ _ f hf
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
    rintro ⟨τ, p⟩ ⟨hτ, hp⟩
    exact ((key f hf).2 τ hτ p hp).continuousWithinAt
  | succ n ih =>
    intro E _ _ _ f hf
    obtain ⟨hgs, hder⟩ := key f hf
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hT']
    refine ⟨fun h ↦ absurd h (by simp), ?_⟩
    refine ⟨fun z : ℝ × P ↦ (ContinuousLinearMap.fst ℝ ℝ P).smulRight (f (z.2, z.1)) +
      (∫ s in a..z.1, (fderivWithin ℝ f (S ×ˢ Icc a b) (z.2, s)).comp
        (ContinuousLinearMap.inl ℝ P ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ P), ?_, ?_⟩
    · apply ContDiffOn.add
      · have hsw : ContDiffOn ℝ ∞ (fun z : ℝ × P ↦ f (z.2, z.1)) (Icc a b ×ˢ S) :=
          hf.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun z hz ↦ ⟨hz.2, hz.1⟩)
        exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × P) E
            (ContinuousLinearMap.fst ℝ ℝ P)).contDiff.comp_contDiffOn
          (hsw.of_le (by exact_mod_cast le_top))
      · exact (ih _ hgs).clm_comp contDiffOn_const
    · rintro ⟨τ, p⟩ ⟨hτ, hp⟩
      exact hder τ hτ p hp

/-- A parametric primitive `(t, (c, x)) ↦ ∫_a^t F c x s ds` is jointly smooth when `F` is jointly
smooth on `([c, d] × X) × [a, b]`. -/
theorem parametricPrimitive_core_contDiffOn {X E : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b c d : ℝ) (hab : a ≤ b) (F : ℝ → X → ℝ → E)
    (hF : ContDiffOn ℝ ∞ (fun z : (ℝ × X) × ℝ ↦ F z.1.1 z.1.2 z.2) ((Icc c d ×ˢ univ) ×ˢ Icc a b)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × X) ↦ ∫ s in a..z.1, F z.2.1 z.2.2 s)
      (Icc a b ×ˢ (Icc c d ×ˢ univ)) := by
  rcases eq_or_lt_of_le hab with hab' | hab'
  · subst hab'
    refine (contDiffOn_const (c := (0 : E))).congr ?_
    rintro ⟨τ, r, x⟩ ⟨hτ, -⟩
    obtain rfl : τ = a := le_antisymm hτ.2 hτ.1
    exact intervalIntegral.integral_same
  rcases lt_trichotomy c d with hcd | hcd | hcd
  · have hS : Convex ℝ (Icc c d ×ˢ (univ : Set X)) := (convex_Icc c d).prod convex_univ
    have hSc : IsClosed (Icc c d ×ˢ (univ : Set X)) := isClosed_Icc.prod isClosed_univ
    have hU : UniqueDiffOn ℝ (Icc c d ×ˢ (univ : Set X)) :=
      (uniqueDiffOn_Icc hcd).prod uniqueDiffOn_univ
    rw [contDiffOn_infty]
    intro n
    exact parametricPrimitive_core_contDiffOn_aux2 (Icc c d ×ˢ (univ : Set X)) hS hSc hU a b hab' n
      (fun z : (ℝ × X) × ℝ ↦ F z.1.1 z.1.2 z.2) hF
  · subst hcd
    have hmap : ContDiffOn ℝ ∞ (fun z : X × ℝ ↦ (((c, z.1) : ℝ × X), z.2))
        ((univ : Set X) ×ˢ Icc a b) :=
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn
    have hF0 : ContDiffOn ℝ ∞ (fun z : X × ℝ ↦ F c z.1 z.2) ((univ : Set X) ×ˢ Icc a b) :=
      hF.comp hmap (fun z hz ↦ ⟨⟨left_mem_Icc.mpr le_rfl, mem_univ _⟩, hz.2⟩)
    rw [contDiffOn_infty]
    intro n
    have h0 := parametricPrimitive_core_contDiffOn_aux2 (univ : Set X) convex_univ isClosed_univ
      uniqueDiffOn_univ a b hab' n (fun z : X × ℝ ↦ F c z.1 z.2) hF0
    have hπ : ContDiffOn ℝ n (fun z : ℝ × (ℝ × X) ↦ (z.1, z.2.2)) (Icc a b ×ˢ (Icc c c ×ˢ univ)) :=
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
    refine ((h0.comp hπ (fun z hz ↦ ⟨hz.1, mem_univ _⟩)).congr ?_)
    rintro ⟨τ, r, x⟩ ⟨-, hr, -⟩
    obtain rfl : r = c := le_antisymm hr.2 hr.1
    rfl
  · rw [Icc_eq_empty (not_le.mpr hcd), Set.empty_prod, Set.prod_empty]
    exact contDiffOn_empty

/-- A primitive with the upper limit also in the integrand, `(t, x) ↦ ∫_a^t F t s x ds`, is jointly
smooth on `[a, b] × X` when `F` is jointly smooth on `[a, b]^2 × X`. -/
theorem parametricPrimitive_contDiffOn {X E : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (hab : a ≤ b) (F : ℝ → ℝ → X → E)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × X ↦ F z.1 z.2.1 z.2.2) (Icc a b ×ˢ Icc a b ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X ↦ ∫ s in a..z.1, F z.1 s z.2) (Icc a b ×ˢ univ) := by
  have hswap : ContDiffOn ℝ ∞ (fun z : (ℝ × X) × ℝ ↦ (z.1.1, (z.2, z.1.2)))
      ((Icc a b ×ˢ univ) ×ˢ Icc a b) :=
    ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))).contDiffOn
  have hmaps : MapsTo (fun z : (ℝ × X) × ℝ ↦ (z.1.1, (z.2, z.1.2))) ((Icc a b ×ˢ univ) ×ˢ Icc a b)
      (Icc a b ×ˢ Icc a b ×ˢ univ) :=
    fun z hz ↦ ⟨hz.1.1, hz.2, mem_univ _⟩
  have hF' : ContDiffOn ℝ ∞ (fun z : (ℝ × X) × ℝ ↦ F z.1.1 z.2 z.1.2)
      ((Icc a b ×ˢ univ) ×ˢ Icc a b) :=
    hF.comp hswap hmaps
  have hcore := parametricPrimitive_core_contDiffOn a b a b hab (fun r x s ↦ F r s x) hF'
  have hdiag : ContDiffOn ℝ ∞ (fun z : ℝ × X ↦ (z.1, (z.1, z.2))) (Icc a b ×ˢ univ) :=
    (contDiff_fst.prodMk (contDiff_fst.prodMk contDiff_snd)).contDiffOn
  have hmaps2 : MapsTo (fun z : ℝ × X ↦ (z.1, (z.1, z.2))) (Icc a b ×ˢ univ)
      (Icc a b ×ˢ (Icc a b ×ˢ univ)) :=
    fun z hz ↦ ⟨hz.1, hz.1, mem_univ _⟩
  exact hcore.comp hdiag hmaps2

/-- The time derivative of `τ ↦ ∫_a^τ F τ s x ds`: the value `F t t x` plus the integral of the
derivative of `F` in its first variable. -/
theorem parametricPrimitive_hasDerivWithinAt_aux0 {X E : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (hab : a ≤ b) (F : ℝ → ℝ → X → E)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × X ↦ F z.1 z.2.1 z.2.2) (Icc a b ×ˢ Icc a b ×ˢ univ)) :
    ∀ x : X, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ ∫ s in a..τ, F τ s x)
        (F t t x + ∫ s in a..t,
          fderivWithin ℝ (fun z : ℝ × ℝ × X ↦ F z.1 z.2.1 z.2.2)
            (Icc a b ×ˢ Icc a b ×ˢ univ) (t, s, x)
            ((1 : ℝ), (0 : ℝ), (0 : X)))
        (Icc a b) t := by
  intro x t ht
  rcases eq_or_lt_of_le hab with hab' | hab'
  · subst hab'
    obtain rfl : t = a := le_antisymm ht.2 ht.1
    change HasFDerivWithinAt _ _ _ _
    apply HasFDerivWithinAt.of_isLittleO
    rw [Icc_self, nhdsWithin_singleton, Asymptotics.isLittleO_pure]
    simp
  set S : Set (ℝ × X) := Icc a b ×ˢ univ
  set T : Set (ℝ × ℝ × X) := Icc a b ×ˢ Icc a b ×ˢ univ
  set Fu : ℝ × ℝ × X → E := fun z ↦ F z.1 z.2.1 z.2.2
  set f : (ℝ × X) × ℝ → E := fun y ↦ F y.1.1 y.2 y.1.2
  set A : (ℝ × X) →L[ℝ] (ℝ × ℝ × X) :=
    (ContinuousLinearMap.fst ℝ ℝ X).prod
      ((0 : (ℝ × X) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ X))
  set g : (ℝ × X) × ℝ → ((ℝ × X) →L[ℝ] E) :=
    fun y ↦ (fderivWithin ℝ Fu T (y.1.1, y.2, y.1.2)).comp A
  have hSconv : Convex ℝ S := (convex_Icc a b).prod convex_univ
  have hSc : IsClosed S := isClosed_Icc.prod isClosed_univ
  have hTu : UniqueDiffOn ℝ T :=
    (uniqueDiffOn_Icc hab').prod ((uniqueDiffOn_Icc hab').prod uniqueDiffOn_univ)
  have hm : Continuous (fun y : (ℝ × X) × ℝ ↦ ((y.1.1, y.2, y.1.2) : ℝ × ℝ × X)) := by fun_prop
  have hmaps : MapsTo (fun y : (ℝ × X) × ℝ ↦ ((y.1.1, y.2, y.1.2) : ℝ × ℝ × X)) (S ×ˢ Icc a b) T :=
    fun y hy ↦ ⟨hy.1.1, hy.2, mem_univ _⟩
  have hfc : ContinuousOn f (S ×ˢ Icc a b) := hF.continuousOn.comp hm.continuousOn hmaps
  have hgc : ContinuousOn g (S ×ˢ Icc a b) :=
    ((hF.fderivWithin hTu (by rw [ENat.coe_top_add_one])).continuousOn.comp
      hm.continuousOn hmaps).clm_comp
      continuousOn_const
  have hfg : ∀ p ∈ S, ∀ s ∈ Icc a b, HasFDerivWithinAt (fun q ↦ f (q, s)) (g (p, s)) S p := by
    intro p hp s hs
    have h1 : HasFDerivWithinAt Fu (fderivWithin ℝ Fu T (p.1, s, p.2)) T (p.1, s, p.2) :=
      (hF.differentiableOn (by simp) (p.1, s, p.2) ⟨hp.1, hs, mem_univ _⟩).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun q : ℝ × X ↦ ((q.1, s, q.2) : ℝ × ℝ × X)) A S p :=
      (ContinuousLinearMap.fst ℝ ℝ X).hasFDerivWithinAt.prodMk
        ((hasFDerivWithinAt_const s p S).prodMk (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivWithinAt)
    have hmt : MapsTo (fun q : ℝ × X ↦ ((q.1, s, q.2) : ℝ × ℝ × X)) S T :=
      fun q hq ↦ ⟨hq.1, hs, mem_univ _⟩
    exact h1.comp p h2 hmt
  have hder := parametricPrimitive_core_contDiffOn_aux1 S hSconv hSc a b hab f hfc g hgc
      hfg t ht (t, x)
    ⟨ht, mem_univ _⟩
  have hd : HasDerivWithinAt (fun τ : ℝ ↦ ((τ, (τ, x)) : ℝ × (ℝ × X)))
      ((1 : ℝ), ((1 : ℝ), (0 : X))) (Icc a b) t :=
    (hasDerivWithinAt_id t _).prodMk
      ((hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const _ _ _))
  have hmt2 : MapsTo (fun τ : ℝ ↦ ((τ, (τ, x)) : ℝ × (ℝ × X))) (Icc a b) (Icc a b ×ˢ S) :=
    fun τ hτ ↦ ⟨hτ, hτ, mem_univ _⟩
  have hcomp := hder.comp_hasDerivWithinAt t hd hmt2
  have hgi : IntervalIntegrable (fun s ↦ g ((t, x), s)) MeasureTheory.volume a t :=
    ((hgc.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs ↦ ⟨⟨ht, mem_univ _⟩, hs⟩)).mono
      (uIcc_subset_Icc (left_mem_Icc.mpr hab) ht)).intervalIntegrable
  refine hcomp.congr_deriv ?_
  rw [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.intervalIntegral_apply hgi]
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_smul]
  congr 1

end BoussinesqBlowup.Kit
