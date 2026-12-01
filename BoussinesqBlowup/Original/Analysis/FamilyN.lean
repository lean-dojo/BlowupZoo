/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.Leibniz
import PDE.FDeriv.PartialDeriv.Regularity
import PDE.FDeriv.PartialDeriv.Support.Iterated

import BoussinesqBlowup.Analysis.Kit
import BoussinesqBlowup.Original.Hypotheses
import BoussinesqBlowup.Original.Analysis.Family
import BoussinesqBlowup.Original.Analysis.DiffToolkit
public import BoussinesqBlowup.Original.Analysis.PolyFam
import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Original.Kit.ParamConvolution
import BoussinesqBlowup.Original.Analysis.TimeIntegral
import BoussinesqBlowup.Original.Analysis.LinearComp
import BoussinesqBlowup.Original.Lit.PotentialTheory
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Families of smooth functions with `C^n` parameter dependence

`SmoothFamN n P S f` asks that each `f p` is smooth on `S` and that every iterated partial
derivative of `f p` at `x` is `C^n` jointly in `(p, x)`. For `n = 0` this is `SmoothFam`
(`smoothFamN_zero_iff`). We prove the closure properties used to show that tower layers are
`C^n` in time: smooth operations on finitely many families (`smoothFamN_localOp`, with sums,
products, quotients and compositions as cases), composition with a moving linear map
(`smoothFamN_compLinear`), polynomials and Taylor truncations with `C^n` coefficients, the
Biot–Savart law (`smoothFamN_biotSavart`), integrals over space (`contDiffOn_integral_famN`) and
time primitives (`smoothFamN_primitive`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution

open PDE

/-- A family `f p` of functions on `S ⊆ ℝ²` that are smooth for each `p ∈ P`, with every iterated
partial derivative `C^n` jointly in the parameter and the point. -/
structure SmoothFamN {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] (n : ℕ∞)
    (P : Set α) (S : Set R2)
    (f : α → R2 → ℝ) : Prop where
  /-- Each member `f p` is smooth on `S`. -/
  smooth : ∀ p ∈ P, ContDiffOn ℝ ∞ (f p) S
  /-- Each iterated partial derivative is `C^n` in `(p, x)` on `P × S`. -/
  joint : ∀ w : List (Fin 2),
    ContDiffOn ℝ n (fun q : α × R2 ↦ iteratedPartialDeriv w (f q.1) q.2) (P ×ˢ S)

section
variable {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]

/-- For `n = 0`, `SmoothFamN` is the same as `SmoothFam`. -/
private theorem smoothFamN_zero_iff {P : Set α} {S : Set R2} {f : α → R2 → ℝ} : SmoothFamN 0 P S f ↔
    SmoothFam P S f := by
  constructor
  · intro h
    exact ⟨h.smooth, fun w ↦ (h.joint w).continuousOn⟩
  · intro h
    refine ⟨h.smooth, fun w ↦ ?_⟩
    have h1 : ContDiffOn ℝ 0 (fun q : α × R2 ↦ iteratedPartialDeriv w (f q.1) q.2) (P ×ˢ S) :=
      contDiffOn_zero.2 (h.joint w)
    exact_mod_cast h1

/-- A `C^n` family is a `C^{n'}` family for `n' ≤ n`. -/
theorem SmoothFamN.of_le {n n' : ℕ∞} {P : Set α} {S : Set R2} {f : α → R2 → ℝ}
    (h : SmoothFamN n P S f)
    (hn : n' ≤ n) : SmoothFamN n' P S f := by
  exact ⟨h.smooth, fun w ↦ (h.joint w).of_le (by exact_mod_cast hn)⟩

/-- A `C^n` family is a continuous family of smooth functions. -/
theorem SmoothFamN.smoothFam {n : ℕ∞} {P : Set α} {S : Set R2} {f : α → R2 → ℝ}
    (h : SmoothFamN n P S f) :
    SmoothFam P S f := by
  exact smoothFamN_zero_iff.1 (h.of_le (zero_le))

/-- On an open set, the partial derivative `∂ⱼ f p` of a `C^n` family is again a `C^n` family. -/
theorem smoothFamN_localOp_aux_pd {n : ℕ∞} {P : Set α} {S : Set R2} (hS : IsOpen S) {f : α → R2 → ℝ}
    (h : SmoothFamN n P S f) (j : Fin 2) : SmoothFamN n P S (fun p x ↦ ∂[j] (f p) x) := by
  refine ⟨fun p hp ↦ ContDiffOn.partialDeriv (h.smooth p hp) j hS (by simp), fun w ↦ ?_⟩
  have := h.joint (w ++ [j])
  simpa only [Analysis.iterPartial_append, iteratedPartialDeriv_word] using this

/-- Every iterated partial derivative of `x ↦ F(u₁ p x, ..., uₘ p x)` is `C^n` in `(p, x)` when `F`
is smooth on an open set containing the values and the `uᵢ` are `C^n` families. This is the joint
clause of `smoothFamN_localOp`, by induction on the word of partial derivatives. -/
private theorem smoothFamN_localOp_aux_joint {n : ℕ∞} {P : Set α} {S : Set R2} (hS : IsOpen S)
    (w : List (Fin 2)) :
    ∀ {m : ℕ} (F : (Fin m → ℝ) → ℝ) {Ω : Set (Fin m → ℝ)}, IsOpen Ω → ContDiffOn ℝ ∞ F Ω →
      ∀ (u : Fin m → α → R2 → ℝ), (∀ i, SmoothFamN n P S (u i)) →
      (∀ p ∈ P, ∀ x ∈ S, (fun i ↦ u i p x) ∈ Ω) →
      ContDiffOn ℝ n (fun q : α × R2 ↦
        iteratedPartialDeriv w (fun x ↦ F (fun i ↦ u i q.1 x)) q.2) (P ×ˢ S) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro m F Ω _ hF u hu hΩ'
    have hU : ContDiffOn ℝ n (fun q : α × R2 ↦ fun i ↦ u i q.1 q.2) (P ×ˢ S) :=
      contDiffOn_pi.2 fun i ↦ (hu i).joint []
    have hFn : ContDiffOn ℝ n F Ω := hF.of_le (by exact_mod_cast le_top)
    exact hFn.comp hU fun q hq ↦ hΩ' q.1 hq.1 q.2 hq.2
  | append_singleton w j ih =>
    intro m F Ω hΩ hF u hu hΩ'
    have hπ : Continuous fun z : Fin (m + m) → ℝ ↦ fun k ↦ z (Fin.castAdd m k) := by fun_prop
    have hπs : ContDiff ℝ ∞ fun z : Fin (m + m) → ℝ ↦ fun k ↦ z (Fin.castAdd m k) :=
      contDiff_pi.2 fun k ↦ contDiff_apply ℝ (fun _ ↦ ℝ) (Fin.castAdd m k)
    have hΩ'open : IsOpen ((fun z : Fin (m + m) → ℝ ↦ fun k ↦ z (Fin.castAdd m k)) ⁻¹' Ω) :=
      hΩ.preimage hπ
    have hGs : ContDiffOn ℝ ∞ (fun z : Fin (m + m) → ℝ ↦
        ∑ i : Fin m, fderiv ℝ F (fun k ↦ z (Fin.castAdd m k)) (Pi.single i 1) * z (Fin.natAdd m i))
        ((fun z : Fin (m + m) → ℝ ↦ fun k ↦ z (Fin.castAdd m k)) ⁻¹' Ω) := by
      apply ContDiffOn.sum
      intro i _
      exact ((localOp_bound_aux_symb hΩ hF i).comp hπs.contDiffOn (fun z hz ↦ hz)).mul
        (contDiff_apply ℝ (fun _ ↦ ℝ) (Fin.natAdd m i)).contDiffOn
    have hUfam : ∀ k, SmoothFamN n P S
        ((Fin.addCases u (fun i p x ↦ ∂[j] (u i p) x) : Fin (m + m) → α → R2 → ℝ) k) := by
      intro k
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · simp only [Fin.addCases_left]
        exact hu i
      · simp only [Fin.addCases_right]
        exact smoothFamN_localOp_aux_pd hS (hu i) j
    have hUΩ : ∀ p ∈ P, ∀ x ∈ S,
        (fun k ↦ (Fin.addCases u (fun i p x ↦ ∂[j] (u i p) x) : Fin (m + m) → α → R2 → ℝ) k p x) ∈
        ((fun z : Fin (m + m) → ℝ ↦ fun k ↦ z (Fin.castAdd m k)) ⁻¹' Ω) := by
      intro p hp x hx
      change (fun k ↦ (Fin.addCases u (fun i p x ↦ ∂[j] (u i p) x) : Fin (m + m) → α → R2 → ℝ)
          (Fin.castAdd m k) p x) ∈ Ω
      simp only [Fin.addCases_left]
      exact hΩ' p hp x hx
    have key := ih (fun z : Fin (m + m) → ℝ ↦
        ∑ i : Fin m, fderiv ℝ F (fun k ↦ z (Fin.castAdd m k)) (Pi.single i 1) * z (Fin.natAdd m i))
        hΩ'open hGs (Fin.addCases u (fun i p x ↦ ∂[j] (u i p) x) : Fin (m + m) → α → R2 → ℝ)
        hUfam hUΩ
    refine key.congr fun q hq ↦ ?_
    change iteratedPartialDeriv (w ++ [j]) (fun x ↦ F (fun i ↦ u i q.1 x)) q.2 =
      iteratedPartialDeriv w (fun x ↦
        (fun z : Fin (m + m) → ℝ ↦
          ∑ i : Fin m, fderiv ℝ F (fun k ↦ z (Fin.castAdd m k))
          (Pi.single i 1) * z (Fin.natAdd m i)) (fun k ↦
          (Fin.addCases u (fun i p x ↦ ∂[j] (u i p) x) : Fin (m + m) → α → R2 → ℝ) k q.1 x)) q.2
    rw [Analysis.iterPartial_append]
    apply iterPartial_congr hS _ w hq.2
    intro x hx
    change ∂[j] (fun x ↦ F (fun i ↦ u i q.1 x)) x =
        (fun z : Fin (m + m) → ℝ ↦
          ∑ i : Fin m, fderiv ℝ F (fun k ↦ z (Fin.castAdd m k))
          (Pi.single i 1) * z (Fin.natAdd m i)) (fun k ↦
          (Fin.addCases u (fun i p x ↦ ∂[j] (u i p) x) : Fin (m + m) → α → R2 → ℝ) k q.1 x)
    rw [localOp_bound_aux_chain F hΩ hF hS (fun i ↦ u i q.1) (fun i ↦ (hu i).smooth q.1 hq.1) hx
      (hΩ' q.1 hq.1 x hx) j]
    simp only [Fin.addCases_left, Fin.addCases_right]

/-- Smooth functions of `C^n` families are `C^n` families. If `F` is smooth on an open set `Ω`
containing the values `(u₁ p x, ..., uₘ p x)`, then `F(u₁, ..., uₘ)` is a `C^n` family on the open
set `S`. -/
theorem smoothFamN_localOp {n : ℕ∞} {m : ℕ} (F : (Fin m → ℝ) → ℝ) {Ω : Set (Fin m → ℝ)}
    (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ F Ω) {P : Set α} {S : Set R2} (hS : IsOpen S) (u : Fin m → α → R2 → ℝ)
    (hu : ∀ i, SmoothFamN n P S (u i)) (hΩ' : ∀ p ∈ P, ∀ x ∈ S, (fun i ↦ u i p x) ∈ Ω) :
    SmoothFamN n P S (fun p x ↦ F (fun i ↦ u i p x)) := by
  refine ⟨fun p hp ↦ localOp_contDiffOn F hF (fun i ↦ u i p)
      (fun i ↦ (hu i).smooth p hp) (hΩ' p hp),
    fun w ↦ ?_⟩
  exact smoothFamN_localOp_aux_joint hS w F hΩ hF u hu hΩ'

/-- A `C^n` family restricts to smaller sets of parameters and points. -/
theorem SmoothFamN.mono {n : ℕ∞} {P P' : Set α} {S S' : Set R2} {f : α → R2 → ℝ}
    (h : SmoothFamN n P S f)
    (hP : P' ⊆ P) (hS : S' ⊆ S) : SmoothFamN n P' S' f := by
  exact ⟨fun p hp ↦ (h.smooth p (hP hp)).mono hS, fun w ↦ (h.joint w).mono (prod_mono hP hS)⟩

/-- Reparametrising a `C^n` family by a `C^n` map `φ` from `Q` into `P` gives a `C^n` family on `Q`.
-/
theorem SmoothFamN.comp_param {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] {n : ℕ∞}
    {P : Set α} {Q : Set β}
    {S : Set R2} {f : α → R2 → ℝ} (h : SmoothFamN n P S f) (φ : β → α) (hφ : ContDiffOn ℝ n φ Q)
    (hPQ : MapsTo φ Q P) : SmoothFamN n Q S (fun q x ↦ f (φ q) x) := by
  refine ⟨fun q hq ↦ h.smooth (φ q) (hPQ hq), fun w ↦ ?_⟩
  have hmap : ContDiffOn ℝ n (fun z : β × R2 ↦ (φ z.1, z.2)) (Q ×ˢ S) :=
    (hφ.comp contDiffOn_fst fun _ ↦ And.left).prodMk contDiffOn_snd
  exact (h.joint w).comp hmap fun z hz ↦ ⟨hPQ hz.1, hz.2⟩

/-- At a fixed point `x ∈ S`, each iterated partial derivative of a `C^n` family is `C^n` in the
parameter. -/
theorem SmoothFamN.contDiffOn_eval {n : ℕ∞} {P : Set α} {S : Set R2} {f : α → R2 → ℝ}
    (h : SmoothFamN n P S f)
    (w : List (Fin 2)) {x : R2} (hx : x ∈ S) :
    ContDiffOn ℝ n (fun p ↦ iteratedPartialDeriv w (f p) x) P := by
  have hmap : ContDiffOn ℝ n (fun p : α ↦ (p, x)) P := contDiffOn_id.prodMk contDiffOn_const
  exact (h.joint w).comp hmap fun p hp ↦ ⟨hp, hx⟩

/-- A function `c` of the parameter alone, `C^n` on `P`, is a `C^n` family that is constant in
space. -/
theorem smoothFamN_const {n : ℕ∞} {P : Set α} (S : Set R2) {c : α → ℝ} (hc : ContDiffOn ℝ n c P) :
    SmoothFamN n P S (fun p _ ↦ c p) := by
  refine ⟨fun p _ ↦ contDiffOn_const, fun w ↦ ?_⟩
  cases w with
  | nil => exact hc.comp contDiffOn_fst fun q hq ↦ hq.1
  | cons i w =>
    simp only [cnormOn_const_le_aux]
    exact contDiffOn_const

/-- A single smooth function, not depending on the parameter, is a `C^n` family. -/
theorem smoothFamN_fixed {n : ℕ∞} (P : Set α) (S : Set R2) {g : R2 → ℝ} (hg : ContDiff ℝ ∞ g) :
    SmoothFamN n P S (fun _ x ↦ g x) := by
  refine ⟨fun _ _ ↦ hg.contDiffOn, fun w ↦ ?_⟩
  have h1 : ContDiff ℝ n (iteratedPartialDeriv w g) :=
    (contDiff_top_iteratedPartialDeriv hg w).of_le (by exact_mod_cast le_top)
  exact h1.comp_contDiffOn contDiffOn_snd

/-- The sum of two `C^n` families on an open set is a `C^n` family. -/
theorem smoothFamN_add {n : ℕ∞} {P : Set α} {S : Set R2} (hS : IsOpen S) {f g : α → R2 → ℝ}
    (hf : SmoothFamN n P S f) (hg : SmoothFamN n P S g) :
      SmoothFamN n P S (fun p x ↦ f p x + g p x) := by
  refine ⟨fun p hp ↦ (hf.smooth p hp).add (hg.smooth p hp), fun w ↦ ?_⟩
  exact ((hf.joint w).add (hg.joint w)).congr fun q hq ↦
    cnormOn_add_le_aux_eq hS (hf.smooth q.1 hq.1) (hg.smooth q.1 hq.1) w hq.2

/-- The difference of two `C^n` families on an open set is a `C^n` family. -/
theorem smoothFamN_sub {n : ℕ∞} {P : Set α} {S : Set R2} (hS : IsOpen S) {f g : α → R2 → ℝ}
    (hf : SmoothFamN n P S f) (hg : SmoothFamN n P S g) :
      SmoothFamN n P S (fun p x ↦ f p x - g p x) := by
  refine ⟨fun p hp ↦ (hf.smooth p hp).sub (hg.smooth p hp), fun w ↦ ?_⟩
  exact ((hf.joint w).sub (hg.joint w)).congr fun q hq ↦
    cnormOn_sub_le_aux_eq hS (hf.smooth q.1 hq.1) (hg.smooth q.1 hq.1) w hq.2

/-- The product of two `C^n` families on an open set is a `C^n` family. -/
theorem smoothFamN_mul {n : ℕ∞} {P : Set α} {S : Set R2} (hS : IsOpen S) {f g : α → R2 → ℝ}
    (hf : SmoothFamN n P S f) (hg : SmoothFamN n P S g) :
      SmoothFamN n P S (fun p x ↦ f p x * g p x) := by
  have hu : ∀ i : Fin 2, SmoothFamN n P S ((![f, g] : Fin 2 → α → R2 → ℝ) i) :=
    Fin.forall_fin_two.2 ⟨by simpa using hf, by simpa using hg⟩
  have key := smoothFamN_localOp (fun y : Fin 2 → ℝ ↦ y 0 * y 1) isOpen_univ
    (((contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin 2)).mul
      (contDiff_apply ℝ (fun _ ↦ ℝ) (1 : Fin 2))).contDiffOn) hS
    (![f, g] : Fin 2 → α → R2 → ℝ) hu (fun _ _ _ _ ↦ mem_univ _)
  simpa using key

/-- A finite sum of `C^n` families on an open set is a `C^n` family. -/
theorem smoothFamN_sum {ι : Type*} {n : ℕ∞} {P : Set α} {S : Set R2} (hS : IsOpen S) (s : Finset ι)
    (f : ι → α → R2 → ℝ) (hf : ∀ i ∈ s, SmoothFamN n P S (f i)) :
    SmoothFamN n P S (fun p x ↦ ∑ i ∈ s, f i p x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact smoothFamN_const S contDiffOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact smoothFamN_add hS (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Composing a `C^n` family on an open set with a smooth function `φ : ℝ → ℝ` gives a `C^n` family.
-/
theorem smoothFamN_comp_smooth {n : ℕ∞} {P : Set α} {S : Set R2} (hS : IsOpen S) {f : α → R2 → ℝ}
    (hf : SmoothFamN n P S f) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
      SmoothFamN n P S (fun p x ↦ φ (f p x)) := by
  have hu : ∀ i : Fin 1, SmoothFamN n P S ((![f] : Fin 1 → α → R2 → ℝ) i) := by
    intro i
    fin_cases i
    simpa using hf
  have key := smoothFamN_localOp (fun y : Fin 1 → ℝ ↦ φ (y 0)) isOpen_univ
    ((hφ.comp (contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin 1))).contDiffOn) hS
    (![f] : Fin 1 → α → R2 → ℝ) hu (fun _ _ _ _ ↦ mem_univ _)
  simpa using key

/-- The quotient of two `C^n` families on an open set is a `C^n` family where the denominator does
not vanish. -/
theorem smoothFamN_div {n : ℕ∞} {P : Set α} {S : Set R2} (hS : IsOpen S) {f g : α → R2 → ℝ}
    (hf : SmoothFamN n P S f) (hg : SmoothFamN n P S g) (hg0 : ∀ p ∈ P, ∀ x ∈ S, g p x ≠ 0) :
    SmoothFamN n P S (fun p x ↦ f p x / g p x) := by
  have hu : ∀ i : Fin 2, SmoothFamN n P S ((![f, g] : Fin 2 → α → R2 → ℝ) i) :=
    Fin.forall_fin_two.2 ⟨by simpa using hf, by simpa using hg⟩
  have hΩ : IsOpen {y : Fin 2 → ℝ | y 1 ≠ 0} := isOpen_ne_fun (continuous_apply 1) continuous_const
  have hF : ContDiffOn ℝ ∞ (fun y : Fin 2 → ℝ ↦ y 0 / y 1) {y : Fin 2 → ℝ | y 1 ≠ 0} :=
    (contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin 2)).contDiffOn.div
      (contDiff_apply ℝ (fun _ ↦ ℝ) (1 : Fin 2)).contDiffOn fun y hy ↦ hy
  have key := smoothFamN_localOp (fun y : Fin 2 → ℝ ↦ y 0 / y 1) hΩ hF hS
    (![f, g] : Fin 2 → α → R2 → ℝ) hu (fun p hp x hx ↦ by simpa using hg0 p hp x hx)
  simpa using key

/-- A `C^n` family on the ball of radius `r₀` that vanishes outside the smaller radius `ρ` is a
`C^n` family on all of `ℝ²`. -/
theorem smoothFamN_univ_of_vanish {n : ℕ∞} {P : Set α} {ρ r₀ : ℝ} (hρ : ρ < r₀) {g : α → R2 → ℝ}
    (h : SmoothFamN n P (ball (0 : R2) r₀) g) (hz : ∀ p ∈ P, ∀ x, ρ < ‖x‖ → g p x = 0) :
    SmoothFamN n P univ g := by
  have hsub : ∀ p ∈ P, tsupport (g p) ⊆ ball (0 : R2) r₀ := fun p hp ↦
    (tsupport_subset_of_vanish (hz p hp)).trans (closedBall_subset_ball hρ)
  have hU : IsOpen {y : R2 | ρ < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hzero : ∀ p ∈ P, ∀ w : List (Fin 2), ∀ y : R2, ρ < ‖y‖ →
      iteratedPartialDeriv w (g p) y = 0 := by
    intro p hp w y hy
    have hEq : EqOn (g p) (fun _ ↦ (0 : ℝ)) {y : R2 | ρ < ‖y‖} := fun z hz' ↦ hz p hp z hz'
    rw [iterPartial_congr hU hEq w hy, Analysis.iterPartial_zero w]
  refine ⟨fun p hp ↦
      (contDiff_of_contDiffOn_of_tsupport isOpen_ball (h.smooth p hp) (hsub p hp)).contDiffOn,
    fun w ↦ ?_⟩
  intro q hq
  rcases lt_or_ge ‖q.2‖ r₀ with hin | hout
  · have hq' : q ∈ P ×ˢ ball (0 : R2) r₀ := ⟨hq.1, mem_ball_zero_iff.2 hin⟩
    have hmem : P ×ˢ ball (0 : R2) r₀ ∈ 𝓝[P ×ˢ univ] q := by
      have h1 : (univ : Set α) ×ˢ ball (0 : R2) r₀ ∈ 𝓝 q :=
        prod_mem_nhds univ_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hin))
      exact Filter.mem_of_superset (inter_mem_nhdsWithin _ h1) fun z hz ↦ ⟨hz.1.1, hz.2.2⟩
    exact ((h.joint w) q hq').mono_of_mem_nhdsWithin hmem
  · have hx : ρ < ‖q.2‖ := hρ.trans_le hout
    have hmem : P ×ˢ {y : R2 | ρ < ‖y‖} ∈ 𝓝[P ×ˢ univ] q := by
      have h1 : (univ : Set α) ×ˢ {y : R2 | ρ < ‖y‖} ∈ 𝓝 q :=
        prod_mem_nhds univ_mem (hU.mem_nhds hx)
      exact Filter.mem_of_superset (inter_mem_nhdsWithin _ h1) fun z hz ↦ ⟨hz.1.1, hz.2.2⟩
    have hev : (fun z : α × R2 ↦ iteratedPartialDeriv w (g z.1) z.2) =ᶠ[𝓝[P ×ˢ univ] q] fun _ ↦ 0 :=
      Filter.eventually_of_mem hmem fun z hz ↦ hzero z.1 hz.1 w z.2 hz.2
    exact contDiffWithinAt_const.congr_of_eventuallyEq hev (hzero q.1 hq.1 w q.2 hx)

/-- The joint clause of `smoothFamN_compLinear`, for any word of partial derivatives, by induction
on the word. -/
private theorem smoothFamN_compLinear_aux {n : ℕ∞} {P : Set α} {A : α → (R2 →L[ℝ] R2)}
    (hA : ContDiffOn ℝ n A P) :
    ∀ (w : List (Fin 2)) (g : α → R2 → ℝ), (∀ p ∈ P, ContDiff ℝ ∞ (g p)) →
      (∀ v : List (Fin 2), ContDiffOn ℝ n (fun q : α × R2 ↦
        iteratedPartialDeriv v (g q.1) q.2) (P ×ˢ univ)) →
      ContDiffOn ℝ n (fun q : α × R2 ↦ iteratedPartialDeriv w (fun x ↦ g q.1 (A q.1 x)) q.2)
        (P ×ˢ univ) := by
  have hA' : ContDiffOn ℝ n (fun q : α × R2 ↦ A q.1) (P ×ˢ (univ : Set R2)) :=
    hA.comp contDiffOn_fst fun q hq ↦ hq.1
  intro w
  induction w using List.reverseRecOn with
  | nil =>
      intro g _ hj
      have h0 := hj []
      simp only [iteratedPartialDeriv_word] at h0 ⊢
      have hT : ContDiffOn ℝ n (fun q : α × R2 ↦ (q.1, A q.1 q.2)) (P ×ˢ (univ : Set R2)) :=
        contDiffOn_fst.prodMk (hA'.clm_apply contDiffOn_snd)
      exact h0.comp hT fun q hq ↦ ⟨hq.1, mem_univ _⟩
  | append_singleton u i ih =>
      intro g hs hj
      have hdj : ∀ p ∈ P, ∀ j : Fin 2, ContDiff ℝ ∞ (∂[j] (g p)) :=
        fun p hp j ↦ contDiff_top_iteratedPartialDeriv (hs p hp) [j]
      have hih : ∀ j : Fin 2, ContDiffOn ℝ n
          (fun q : α × R2 ↦ iteratedPartialDeriv u (fun x ↦ ∂[j] (g q.1) (A q.1 x)) q.2)
          (P ×ˢ univ) := by
        intro j
        refine ih (fun p ↦ ∂[j] (g p)) (fun p hp ↦ hdj p hp j) fun v ↦ ?_
        have h := hj (v ++ [j])
        simpa [Analysis.iterPartial_append, iteratedPartialDeriv_word] using h
      have hcoef : ∀ j : Fin 2,
          ContDiffOn ℝ n (fun q : α × R2 ↦ A q.1 (EuclideanSpace.single i (1 : ℝ)) j)
          (P ×ˢ (univ : Set R2)) :=
        fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).contDiff.comp_contDiffOn
          (hA'.clm_apply contDiffOn_const)
      have hsum : ContDiffOn ℝ n (fun q : α × R2 ↦
          A q.1 (EuclideanSpace.single i (1 : ℝ)) 0 * iteratedPartialDeriv u (fun x ↦
            ∂[0] (g q.1) (A q.1 x)) q.2 +
          A q.1 (EuclideanSpace.single i (1 : ℝ)) 1 * iteratedPartialDeriv u (fun x ↦
            ∂[1] (g q.1) (A q.1 x)) q.2)
          (P ×ˢ univ) := ((hcoef 0).mul (hih 0)).add ((hcoef 1).mul (hih 1))
      refine hsum.congr fun q hq ↦ ?_
      have hp : q.1 ∈ P := hq.1
      have hFd : Differentiable ℝ (g q.1) := (hs q.1 hp).differentiable (by simp)
      have hcj : ∀ j : Fin 2, ContDiff ℝ u.length (fun x ↦ ∂[j] (g q.1) (A q.1 x)) :=
        fun j ↦ ((hdj q.1 hp j).comp (A q.1).contDiff).of_le (by exact_mod_cast le_top)
      change iteratedPartialDeriv (u ++ [i]) (fun x ↦ g q.1 (A q.1 x)) q.2 = _
      rw [Analysis.iterPartial_append]
      change iteratedPartialDeriv u (∂[i] (fun x ↦ g q.1 (A q.1 x))) q.2 = _
      rw [cnorm_compLinear_le_aux_chain hFd (A q.1) i,
        Analysis.iterPartial_add ((contDiff_const).mul (hcj 0))
          ((contDiff_const).mul (hcj 1)) u le_rfl]
      simp only [Analysis.iterPartial_const_mul]

/-- Precomposing a `C^n` family on `ℝ²` with a linear map `A p` that is `C^n` in the parameter gives
a `C^n` family. -/
theorem smoothFamN_compLinear {n : ℕ∞} {P : Set α} {g : α → R2 → ℝ} (hg : SmoothFamN n P univ g)
    {A : α → (R2 →L[ℝ] R2)} (hA : ContDiffOn ℝ n A P) :
    SmoothFamN n P univ (fun p x ↦ g p (A p x)) := by
  have hs : ∀ p ∈ P, ContDiff ℝ ∞ (g p) := fun p hp ↦ contDiffOn_univ.1 (hg.smooth p hp)
  refine ⟨fun p hp ↦ contDiffOn_univ.2 ((hs p hp).comp (A p).contDiff), fun w ↦ ?_⟩
  exact smoothFamN_compLinear_aux hA w g hs hg.joint

/-- A finite sum of monomials `x^p y^q` with coefficients that are `C^n` in the parameter is a `C^n`
family. -/
private theorem smoothFamN_polyEval_aux_sum_monom {n : ℕ∞} {ι : Type*} (P : Set α)
    (s : Finset ι) (p q : ι → ℕ)
    (c : α → ι → ℝ) (hc : ∀ i ∈ s, ContDiffOn ℝ n (fun a ↦ c a i) P) :
    SmoothFamN n P univ (fun a x ↦ ∑ i ∈ s, c a i * Analysis.monom (p i) (q i) x) := by
  refine ⟨fun a _ ↦ (ContDiff.sum fun i _ ↦
      Analysis.const_mul_monom_contDiff (p i) (q i) (c a i)).contDiffOn,
    fun w ↦ ?_⟩
  have key : ∀ (a : α) (x : R2),
      iteratedPartialDeriv w (fun x ↦ ∑ i ∈ s, c a i * Analysis.monom (p i) (q i) x) x =
        ∑ i ∈ s, c a i * ((q i).descFactorial (w.count 1) : ℝ) *
          ((p i).descFactorial (w.count 0) : ℝ) *
          Analysis.monom (p i - w.count 0) (q i - w.count 1) x := by
    intro a x
    rw [Analysis.iterPartial_finset_sum s _ (fun i _ ↦ Analysis.const_mul_monom_contDiff _ _ _)]
    simp only [Analysis.iteratedPartialDeriv_const_mul_monom]
  have hfun : (fun z : α × R2 ↦
      iteratedPartialDeriv w (fun x ↦ ∑ i ∈ s, c z.1 i * Analysis.monom (p i) (q i) x) z.2) =
      fun z ↦ ∑ i ∈ s, c z.1 i * ((q i).descFactorial (w.count 1) : ℝ) *
        ((p i).descFactorial (w.count 0) : ℝ) *
          Analysis.monom (p i - w.count 0) (q i - w.count 1) z.2 := funext fun z ↦ key z.1 z.2
  rw [hfun]
  refine ContDiffOn.sum fun i hi ↦ ?_
  have h1 : ContDiffOn ℝ n (fun z : α × R2 ↦ c z.1 i) (P ×ˢ univ) :=
    (hc i hi).comp contDiffOn_fst (fun z hz ↦ hz.1)
  have h2 : ContDiff ℝ n (fun z : α × R2 ↦
      Analysis.monom (p i - w.count 0) (q i - w.count 1) z.2) :=
    (Analysis.monom_contDiff _ _).comp contDiff_snd
  exact ((h1.mul contDiffOn_const).mul contDiffOn_const).mul h2.contDiffOn

/-- Evaluating a polynomial `G a` of degree `M` whose coefficients are `C^n` in the parameter gives
a `C^n` family. -/
theorem smoothFamN_polyEval {n : ℕ∞} {M : ℕ} (P : Set α) (G : α → Analysis.Poly M)
    (hG : ContDiffOn ℝ n G P) :
    SmoothFamN n P univ (fun a x ↦ Analysis.Poly.eval (G a) x) := by
  have hfun : (fun a x ↦ Analysis.Poly.eval (G a) x) = fun a x ↦ ∑ ij : Analysis.Idx M,
      (G a ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ))) *
        Analysis.monom ij.1.1 ij.1.2 x := by
    funext a x; rw [Analysis.D3_2_equiv_aux1 (G a)]
  rw [hfun]
  exact smoothFamN_polyEval_aux_sum_monom P Finset.univ (fun ij : Analysis.Idx M ↦ (ij.1.1 : ℕ))
      (fun ij ↦ (ij.1.2 : ℕ))
    (fun a ij ↦ G a ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ)))
    (fun ij _ ↦ ((contDiff_apply ℝ (fun _ ↦ ℝ) ij).comp_contDiffOn hG).div_const _)

/-- The Taylor truncation of order `M` at the origin of `g a` is a `C^n` family when the mixed
partials of `g a` at the origin up to order `M` are `C^n` in the parameter. -/
theorem smoothFamN_taylorTrunc {n : ℕ∞} (P : Set α) (M : ℕ) (g : α → R2 → ℝ)
    (hg : ∀ p q : ℕ, p + q ≤ M → ContDiffOn ℝ n (fun a ↦ Analysis.mixedPartial p q (g a) 0) P) :
    SmoothFamN n P univ (fun a x ↦ Analysis.taylorTrunc M (g a) x) := by
  have hfun : (fun a x ↦ Analysis.taylorTrunc M (g a) x) =
      fun a x ↦ ∑ z ∈ (Finset.range (M + 1)).sigma (fun i ↦ Finset.range (i + 1)),
        (Analysis.mixedPartial z.2 (z.1 - z.2) (g a) 0 /
          ((Nat.factorial z.2 : ℝ) * (Nat.factorial (z.1 - z.2) : ℝ))) *
          Analysis.monom z.2 (z.1 - z.2) x := by
    funext a x; rw [cnormOn_taylorTrunc_le_repr_aux M (g a)]
  rw [hfun]
  exact smoothFamN_polyEval_aux_sum_monom P _ (fun z ↦ z.2) (fun z ↦ z.1 - z.2)
    (fun a z ↦ Analysis.mixedPartial z.2 (z.1 - z.2) (g a) 0 /
      ((Nat.factorial z.2 : ℝ) * (Nat.factorial (z.1 - z.2) : ℝ)))
    (fun z hz ↦ (hg _ _ (cnormOn_taylorTrunc_le_idx_aux M z hz)).div_const _)

end

/-- Each component of the Biot–Savart kernel is locally integrable. -/
private theorem smoothFamN_biotSavart_aux_kInt (i : Fin 2) :
    LocallyIntegrable (fun y : R2 ↦ Kker y i) volume := by
  intro x
  obtain ⟨s, hs, h⟩ := biotSavart_kernel_aux6.2 x
  exact ⟨s, hs, (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).integrable_comp h⟩

/-- For a smooth compactly supported vorticity `g`, the Biot–Savart velocity is the convolution
`∫ K(y) g(x - y) dy`. -/
private theorem smoothFamN_biotSavart_aux_repr (g : R2 → ℝ)
    (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (x : R2) (i : Fin 2) :
    biotSavart g x i = ∫ y, (Kker y i) • g (x - y) := by
  have hP := Lit.potential_theory_R2
  rw [biotSavart_kernel hP g hg hc x]
  have h1 : (∫ y, g y • Kker (x - y)) = ∫ y, g (x - y) • Kker y := by
    have h := integral_sub_left_eq_self (fun z ↦ g (x - z) • Kker z) volume x
    simp only [sub_sub_cancel] at h
    exact h
  rw [h1]
  have hcs : HasCompactSupport (fun y ↦ g (x - y)) := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hint : Integrable (fun y ↦ g (x - y) • Kker y) volume :=
    biotSavart_kernel_aux6.2.integrable_smul_left_of_hasCompactSupport
      (hg.continuous.comp (continuous_const.sub continuous_id)) hcs
  have h2 := ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).integral_comp_comm hint).symm
  rw [show (∫ y, g (x - y) • Kker y) i =
      (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) (∫ y, g (x - y) • Kker y)
    from rfl, h2]
  congr 1
  funext y
  change (g (x - y) • Kker y) i = Kker y i • g (x - y)
  simp [smul_eq_mul, mul_comm]

/-- Convolving a locally integrable kernel with a family supported in a fixed ball keeps `C^N`
regularity in `(p, x)` for every natural `N`, when the parameter set is convex, closed and has
unique derivatives. -/
private theorem smoothFamN_biotSavart_aux_nat {Pt : Type} [NormedAddCommGroup Pt] [NormedSpace ℝ Pt]
    [FiniteDimensional ℝ Pt] (S : Set Pt) (hS : Convex ℝ S) (hSc : IsClosed S)
    (hU : UniqueDiffOn ℝ S)
    (k : R2 → ℝ) (hk : LocallyIntegrable k volume) (ρ : ℝ) (N : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (F : Pt → R2 → E),
      ContDiffOn ℝ N (fun z : Pt × R2 ↦ F z.1 z.2) (S ×ˢ univ) →
      (∀ p ∈ S, ∀ x, x ∉ closedBall (0 : R2) ρ → F p x = 0) →
        ContDiffOn ℝ N (fun z : Pt × R2 ↦ ∫ y, k y • F z.1 (z.2 - y)) (S ×ˢ univ) := by
  have hT : UniqueDiffOn ℝ (S ×ˢ (univ : Set R2)) := hU.prod uniqueDiffOn_univ
  induction N with
  | zero =>
    intro E _ _ _ F hF hs
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero] at hF ⊢
    have hgs : ∀ p x, p ∈ S → x ∉ closedBall (0 : R2) ρ → F p x = 0 := fun p x hp hx ↦ hs p hp x hx
    have hconv := continuousOn_convolution_right_with_param (μ := (volume : Measure R2))
      (L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)) (f := k) (g := F)
      (isCompact_closedBall 0 ρ) hgs hk hF
    refine hconv.congr fun z _ ↦ ?_
    change ∫ y, k y • F z.1 (z.2 - y) =
        MeasureTheory.convolution k (F z.1) (ContinuousLinearMap.lsmul ℝ ℝ) volume z.2
    rw [convolution_def]
    rfl
  | succ N ih =>
    intro E _ _ _ F hF hs
    rw [Nat.cast_succ] at hF
    have hF' := (contDiffOn_succ_iff_fderivWithin hT).1 hF
    have hG : ContDiffOn ℝ N
        (fun z : Pt × R2 ↦ fderivWithin ℝ (fun z : Pt × R2 ↦ F z.1 z.2) (S ×ˢ univ) (z.1, z.2))
          (S ×ˢ univ) := by
      simpa using hF'.2.2
    have hsG := Kit.paramKernel_contDiffOn_aux0 S hU F ρ hs
    have hFG : ∀ z ∈ S ×ˢ univ, HasFDerivWithinAt (fun w : Pt × R2 ↦ F w.1 w.2)
        (fderivWithin ℝ (fun z : Pt × R2 ↦ F z.1 z.2) (S ×ˢ univ) (z.1, z.2)) (S ×ˢ univ) z := by
      intro z hz
      simpa using (hF'.1 z hz).hasFDerivWithinAt
    have hder := Kit.paramKernel_contDiffOn_aux1 S hS hSc k hk F
      (fun p x ↦ fderivWithin ℝ (fun z : Pt × R2 ↦ F z.1 z.2) (S ×ˢ univ) (p, x)) ρ hF.continuousOn
      hG.continuousOn hFG hs hsG
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hT]
    refine ⟨fun h ↦ absurd h (by simp), _, ?_, hder⟩
    exact ih (fun p x ↦ fderivWithin ℝ (fun z : Pt × R2 ↦ F z.1 z.2) (S ×ˢ univ) (p, x)) hG hsG

/-- The statement of `smoothFamN_biotSavart_aux_nat` for any `n : ℕ∞`, the case `n = ∞` taken from
all natural orders. -/
private theorem smoothFamN_biotSavart_aux_core {n : ℕ∞} {Pt : Type} [NormedAddCommGroup Pt]
    [NormedSpace ℝ Pt]
    [FiniteDimensional ℝ Pt] (S : Set Pt) (hS : Convex ℝ S) (hSc : IsClosed S)
    (hU : UniqueDiffOn ℝ S)
    (k : R2 → ℝ) (hk : LocallyIntegrable k volume) (ρ : ℝ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (F : Pt → R2 → E)
    (hF : ContDiffOn ℝ n (fun z : Pt × R2 ↦ F z.1 z.2) (S ×ˢ univ))
    (hs : ∀ p ∈ S, ∀ x, x ∉ closedBall (0 : R2) ρ → F p x = 0) :
    ContDiffOn ℝ n (fun z : Pt × R2 ↦ ∫ y, k y • F z.1 (z.2 - y)) (S ×ˢ univ) := by
  cases n with
  | top =>
    have hF' : ContDiffOn ℝ ∞ (fun z : Pt × R2 ↦ F z.1 z.2) (S ×ˢ univ) := hF
    rw [contDiffOn_infty] at hF'
    change ContDiffOn ℝ ∞ _ _
    exact contDiffOn_infty.2 fun N ↦ smoothFamN_biotSavart_aux_nat S hS hSc hU k hk ρ N F (hF' N) hs
  | coe N => exact smoothFamN_biotSavart_aux_nat S hS hSc hU k hk ρ N F hF hs

/-- The Biot–Savart law preserves `C^n` families. If the vorticities `ζ p` form a `C^n` family
supported in a fixed ball, then both velocity components `biotSavart (ζ p)` form `C^n` families on
`ℝ²`. -/
theorem smoothFamN_biotSavart {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [FiniteDimensional ℝ α]
    {n : ℕ∞} {P : Set α}
    (hPc : Convex ℝ P) (hPcl : IsClosed P) (hPu : UniqueDiffOn ℝ P) {ζ : α → R2 → ℝ} (ρ : ℝ)
    (hζ : SmoothFamN n P univ ζ) (hsupp : ∀ p ∈ P, tsupport (ζ p) ⊆ Metric.ball (0 : R2) ρ) :
    ∀ i : Fin 2, SmoothFamN n P univ (fun p x ↦ biotSavart (ζ p) x i) := by
  have hP := Lit.potential_theory_R2
  intro i
  have hc : ∀ p ∈ P, HasCompactSupport (ζ p) := fun p hp ↦
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ρ) (isClosed_tsupport _)
      ((hsupp p hp).trans Metric.ball_subset_closedBall)
  have hsm : ∀ p ∈ P, ContDiff ℝ ∞ (ζ p) := fun p hp ↦ contDiffOn_univ.1 (hζ.smooth p hp)
  refine ⟨fun p hp ↦ ?_, fun w ↦ ?_⟩
  · exact ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp
      (biotSavart_contDiff hP (ζ p) (hsm p hp) (hc p hp))).contDiffOn
  · have hr : ∀ p ∈ P, ContDiff ℝ ∞ (iteratedPartialDeriv w (ζ p)) := fun p hp ↦
      contDiff_top_iteratedPartialDeriv (hsm p hp) w
    have hrc : ∀ p ∈ P, HasCompactSupport (iteratedPartialDeriv w (ζ p)) := fun p hp ↦
      HasCompactSupport.iteratedPartialDeriv (hc p hp) w
    have hgs : ∀ p ∈ P, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ →
        iteratedPartialDeriv w (ζ p) x = 0 :=
      fun p hp x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦
        hx (Metric.ball_subset_closedBall
          ((hsupp p hp) ((tsupport_iteratedPartialDeriv_subset w _) h)))
    have hcore := smoothFamN_biotSavart_aux_core P hPc hPcl hPu (fun y : R2 ↦ Kker y i)
      (smoothFamN_biotSavart_aux_kInt i) ρ (fun p x ↦ iteratedPartialDeriv w (ζ p) x)
        (hζ.joint w) hgs
    refine hcore.congr fun q hq ↦ ?_
    change iteratedPartialDeriv w (fun x ↦ biotSavart (ζ q.1) x i) q.2 =
      ∫ y, Kker y i • iteratedPartialDeriv w (ζ q.1) (q.2 - y)
    rw [biotSavart_iterPartial_comm hP (ζ q.1) (hsm q.1 hq.1) (hc q.1 hq.1) w i]
    dsimp only
    exact smoothFamN_biotSavart_aux_repr _ (hr q.1 hq.1) (hrc q.1 hq.1) q.2 i

/-- The convolution with the constant kernel `1` of a family supported in a fixed ball is `C^m` in
`(p, x)` for every natural `m`. This is the spatial integral seen as a convolution. -/
private theorem contDiffOn_integral_famN_aux {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [FiniteDimensional ℝ α]
    {P : Set α} (hPc : Convex ℝ P) (hPcl : IsClosed P) (hP : UniqueDiffOn ℝ P) (ρ : ℝ) :
    ∀ (m : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : α → R2 → E),
      ContDiffOn ℝ m (fun z : α × R2 ↦ F z.1 z.2) (P ×ˢ univ) →
      (∀ p ∈ P, ∀ x, x ∉ closedBall (0 : R2) ρ → F p x = 0) →
      ContDiffOn ℝ m (fun z : α × R2 ↦ ∫ y, (1 : ℝ) • F z.1 (z.2 - y)) (P ×ˢ univ) := by
  have hT : UniqueDiffOn ℝ (P ×ˢ (univ : Set R2)) := hP.prod uniqueDiffOn_univ
  intro m
  induction m with
  | zero =>
    intro E _ _ _ F hF hs
    have e : (fun z : α × R2 ↦ ∫ y, (1 : ℝ) • F z.1 (z.2 - y)) = fun z ↦ ∫ y, F z.1 y := by
      funext z
      simp only [one_smul]
      exact MeasureTheory.integral_sub_left_eq_self (F z.1) volume z.2
    rw [e, Nat.cast_zero, contDiffOn_zero]
    rw [Nat.cast_zero, contDiffOn_zero] at hF
    have hc : ContinuousOn (fun p ↦ ∫ y, F p y) P :=
      continuousOn_integral_of_compact_support (isCompact_closedBall (0 : R2) ρ) hF
        (fun p x hp hx ↦ hs p hp x hx)
    exact hc.comp continuousOn_fst (fun z hz ↦ hz.1)
  | succ m ih =>
    intro E _ _ _ F hF hs
    rw [Nat.cast_succ] at hF ⊢
    obtain ⟨hFd, -, hG⟩ := (contDiffOn_succ_iff_fderivWithin hT).1 hF
    have hsG := Kit.paramKernel_contDiffOn_aux0 P hP F ρ hs
    have hFG : ∀ z ∈ P ×ˢ univ, HasFDerivWithinAt (fun w : α × R2 ↦ F w.1 w.2)
        (fderivWithin ℝ (fun z : α × R2 ↦ F z.1 z.2) (P ×ˢ univ) (z.1, z.2)) (P ×ˢ univ) z := by
      intro z hz
      simpa using (hFd z hz).hasFDerivWithinAt
    have hG' : ContDiffOn ℝ m
        (fun z : α × R2 ↦ fderivWithin ℝ (fun z : α × R2 ↦ F z.1 z.2) (P ×ˢ univ) (z.1, z.2))
          (P ×ˢ univ) := by
      fun_prop
    have hder := Kit.paramKernel_contDiffOn_aux1 P hPc hPcl (fun _ ↦ (1 : ℝ))
        (locallyIntegrable_const 1) F
      (fun p x ↦ fderivWithin ℝ (fun z : α × R2 ↦ F z.1 z.2) (P ×ˢ univ) (p, x)) ρ hF.continuousOn
      hG'.continuousOn hFG hs hsG
    rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hT]
    refine ⟨fun h ↦ absurd h (by simp), _, ?_, hder⟩
    exact ih (fun p x ↦ fderivWithin ℝ (fun z : α × R2 ↦ F z.1 z.2) (P ×ˢ univ) (p, x)) hG' hsG

/-- The spatial integral `p ↦ ∫ f p x dx` of a `C^n` family supported in a fixed ball is `C^n` in
the parameter. -/
theorem contDiffOn_integral_famN {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [FiniteDimensional ℝ α]
    {n : ℕ∞} {P : Set α} (hPc : Convex ℝ P) (hPcl : IsClosed P) (hP : UniqueDiffOn ℝ P)
    {f : α → R2 → ℝ} (ρ : ℝ)
    (hf : SmoothFamN n P univ f) (hsupp : ∀ p ∈ P, ∀ x : R2, ρ < ‖x‖ → f p x = 0) :
    ContDiffOn ℝ n (fun p ↦ ∫ x, f p x) P := by
  have hF0 : ∀ m : ℕ, (m : ℕ∞) ≤ n → ContDiffOn ℝ m (fun z : α × R2 ↦ f z.1 z.2) (P ×ˢ univ) := by
    intro m hm
    have h := hf.joint []
    simp only [iteratedPartialDeriv_word] at h
    exact h.of_le (by exact_mod_cast hm)
  have hs : ∀ p ∈ P, ∀ x, x ∉ closedBall (0 : R2) ρ → f p x = 0 := fun p hp x hx ↦
    hsupp p hp x (by rwa [mem_closedBall, dist_zero_right, not_le] at hx)
  have hback : ∀ m : ℕ, (m : ℕ∞) ≤ n → ContDiffOn ℝ m (fun p ↦ ∫ x, f p x) P := by
    intro m hm
    have h := contDiffOn_integral_famN_aux hPc hPcl hP ρ m f (hF0 m hm) hs
    have e : (fun p ↦ ∫ x, f p x) = (fun z : α × R2 ↦ ∫ y, (1 : ℝ) • f z.1 (z.2 - y)) ∘ fun p ↦
        (p, (0 : R2)) := by
      funext p
      simp only [Function.comp_apply, one_smul]
      exact (MeasureTheory.integral_sub_left_eq_self (f p) volume (0 : R2)).symm
    rw [e]
    exact h.comp (contDiffOn_id.prodMk contDiffOn_const) (fun p hp ↦ ⟨hp, mem_univ _⟩)
  induction n with
  | top => exact contDiffOn_infty.2 fun m ↦ hback m le_top
  | coe m => exact_mod_cast hback m le_rfl

/-- The primitive `∫ₐ^t f(q, s) ds` is jointly continuous in `(t, q)` when `f` is continuous. -/
private theorem smoothFamN_primitive_aux_base {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   
    {a b : ℝ} (hab : a ≤ b) (f : (ℝ × R2) × ℝ → E)
    (hf : ContinuousOn f ((Icc a b ×ˢ (univ : Set R2)) ×ˢ Icc a b)) :
    ContinuousOn (fun z : ℝ × (ℝ × R2) ↦ ∫ s in a..z.1, f (z.2, s))
      (Icc a b ×ˢ (Icc a b ×ˢ univ)) := by
  set H : (ℝ × (ℝ × R2)) → ℝ → E := fun z s ↦
    f (((projIcc a b hab z.2.1 : ℝ), z.2.2), (projIcc a b hab s : ℝ)) with hH
  have hHc : Continuous fun y : (ℝ × (ℝ × R2)) × ℝ ↦ H y.1 y.2 := by
    have hmap : Continuous fun y : (ℝ × (ℝ × R2)) × ℝ ↦
        ((((projIcc a b hab y.1.2.1 : ℝ), y.1.2.2) : ℝ × R2), (projIcc a b hab y.2 : ℝ)) := by
          fun_prop
    have := hf.comp_continuous hmap
      (fun y ↦ ⟨⟨(projIcc a b hab y.1.2.1).2, mem_univ _⟩, (projIcc a b hab y.2).2⟩)
    simpa [hH, Function.comp_def] using this
  have hcont : Continuous fun z : ℝ × (ℝ × R2) ↦ ∫ s in a..z.1, H z s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hHc continuous_fst
  refine hcont.continuousOn.congr fun z hz ↦ ?_
  change ∫ s in a..z.1, f (z.2, s) = ∫ s in a..z.1, H z s
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc a b := by
    rw [uIcc_of_le hz.1.1] at hs; exact ⟨hs.1, hs.2.trans hz.1.2⟩
  simp only [hH, projIcc_of_mem hab hz.2.1, projIcc_of_mem hab hs']

/-- The primitive `∫ₐ^t f(q, s) ds` is `C^N` jointly in `(t, q)` when `f` is `C^N`, for every
natural `N`. -/
theorem smoothFamN_primitive_aux_nat {a b : ℝ} (hab : a < b) (N : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : (ℝ × R2) × ℝ → E),
      ContDiffOn ℝ N f ((Icc a b ×ˢ (univ : Set R2)) ×ˢ Icc a b) →
        ContDiffOn ℝ N (fun z : ℝ × (ℝ × R2) ↦ ∫ s in a..z.1, f (z.2, s))
          (Icc a b ×ˢ (Icc a b ×ˢ univ)) := by
  set S : Set (ℝ × R2) := Icc a b ×ˢ (univ : Set R2)
  have hS : Convex ℝ S := (convex_Icc a b).prod convex_univ
  have hSc : IsClosed S := isClosed_Icc.prod isClosed_univ
  have hU : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hT : UniqueDiffOn ℝ (S ×ˢ Icc a b) := hU.prod (uniqueDiffOn_Icc hab)
  have hT' : UniqueDiffOn ℝ (Icc a b ×ˢ S) := (uniqueDiffOn_Icc hab).prod hU
  induction N with
  | zero =>
    intro E _ _ _ f hf
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero] at hf ⊢
    exact smoothFamN_primitive_aux_base hab.le f hf
  | succ N ih =>
    intro E _ _ _ f hf
    rw [Nat.cast_succ] at hf
    set g : (ℝ × R2) × ℝ → ((ℝ × R2) →L[ℝ] E) := fun y ↦
      (fderivWithin ℝ f (S ×ˢ Icc a b) y).comp (ContinuousLinearMap.inl ℝ (ℝ × R2) ℝ)
    have hf' := (contDiffOn_succ_iff_fderivWithin hT).1 hf
    have hgs : ContDiffOn ℝ N g (S ×ˢ Icc a b) := hf'.2.2.clm_comp contDiffOn_const
    have hfg : ∀ p ∈ S, ∀ s ∈ Icc a b, HasFDerivWithinAt (fun q ↦ f (q, s)) (g (p, s)) S p := by
      intro p hp s hs
      have h1 : HasFDerivWithinAt f (fderivWithin ℝ f (S ×ˢ Icc a b) (p, s))
          (S ×ˢ Icc a b) (p, s) :=
        (hf'.1 (p, s) ⟨hp, hs⟩).hasFDerivWithinAt
      have h2 : HasFDerivWithinAt (fun q : ℝ × R2 ↦ (q, s))
          (ContinuousLinearMap.inl ℝ (ℝ × R2) ℝ) S p :=
        (hasFDerivAt_prodMk_left p s).hasFDerivWithinAt
      have hmt : MapsTo (fun q : ℝ × R2 ↦ (q, s)) S (S ×ˢ Icc a b) := fun q hq ↦ ⟨hq, hs⟩
      exact h1.comp p h2 hmt
    have hder := Kit.parametricPrimitive_core_contDiffOn_aux1 S hS hSc a b hab.le f
        hf.continuousOn g
      hgs.continuousOn hfg
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hT']
    refine ⟨fun h ↦ absurd h (by simp), ?_⟩
    refine ⟨fun z : ℝ × (ℝ × R2) ↦ (ContinuousLinearMap.fst ℝ ℝ (ℝ × R2)).smulRight (f (z.2, z.1)) +
      (∫ s in a..z.1, g (z.2, s)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × R2)), ?_, ?_⟩
    · apply ContDiffOn.add
      · have hsw : ContDiffOn ℝ ((N : WithTop ℕ∞) + 1)
            (fun z : ℝ × (ℝ × R2) ↦ f (z.2, z.1)) (Icc a b ×ˢ S) :=
          hf.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun z hz ↦ ⟨hz.2, hz.1⟩)
        exact (ContinuousLinearMap.smulRightL ℝ (ℝ × (ℝ × R2)) E
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × R2))).contDiff.comp_contDiffOn
          (hsw.of_le (by exact_mod_cast Nat.le_succ N))
      · exact (ih g hgs).clm_comp contDiffOn_const
    · rintro ⟨τ, p⟩ ⟨hτ, hp⟩
      exact hder τ hτ p hp

/-- The statement of `smoothFamN_primitive_aux_nat` for any `n : ℕ∞`. -/
private theorem smoothFamN_primitive_aux_core {n : ℕ∞} {a b : ℝ} (hab : a < b)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : (ℝ × R2) × ℝ → E)
    (hf : ContDiffOn ℝ n f ((Icc a b ×ˢ (univ : Set R2)) ×ˢ Icc a b)) :
    ContDiffOn ℝ n (fun z : ℝ × (ℝ × R2) ↦ ∫ s in a..z.1, f (z.2, s))
      (Icc a b ×ˢ (Icc a b ×ˢ univ)) := by
  cases n with
  | top =>
    have hf' : ContDiffOn ℝ ∞ f ((Icc a b ×ˢ (univ : Set R2)) ×ˢ Icc a b) := hf
    rw [contDiffOn_infty] at hf'
    change ContDiffOn ℝ ∞ _ _
    exact contDiffOn_infty.2 fun N ↦ smoothFamN_primitive_aux_nat hab N f (hf' N)
  | coe N => exact smoothFamN_primitive_aux_nat hab N f hf

/-- Time primitives of `C^n` families are `C^n` families. If `F t s` is a `C^n` family in
`(t, s) ∈ [a, b]²`, then `t ↦ ∫ₐ^t F t s ds` is a `C^n` family on `[a, b]`. -/
theorem smoothFamN_primitive {n : ℕ∞} {F : ℝ → ℝ → R2 → ℝ} {a b : ℝ} (hab : a < b)
    (hF : SmoothFamN n (Icc a b ×ˢ Icc a b) univ (fun p x ↦ F p.1 p.2 x)) :
    SmoothFamN n (Icc a b) univ (fun t x ↦ ∫ s in a..t, F t s x) := by
  obtain ⟨h0, comm⟩ := smoothFam_primitive hab.le hF.smoothFam
  refine ⟨h0.smooth, fun w ↦ ?_⟩
  have hG : ContDiffOn ℝ n (fun q : (ℝ × ℝ) × R2 ↦ iteratedPartialDeriv w (F q.1.1 q.1.2) q.2)
      ((Icc a b ×ˢ Icc a b) ×ˢ univ) := hF.joint w
  have hswap : ContDiffOn ℝ n (fun y : (ℝ × R2) × ℝ ↦ ((y.1.1, y.2), y.1.2))
      ((Icc a b ×ˢ (univ : Set R2)) ×ˢ Icc a b) :=
    (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_fst)).contDiffOn
  have hf : ContDiffOn ℝ n (fun y : (ℝ × R2) × ℝ ↦ iteratedPartialDeriv w (F y.1.1 y.2) y.1.2)
      ((Icc a b ×ˢ (univ : Set R2)) ×ˢ Icc a b) :=
    hG.comp hswap (fun y hy ↦ ⟨⟨hy.1.1, hy.2⟩, mem_univ _⟩)
  have hcore := smoothFamN_primitive_aux_core hab
    (fun y : (ℝ × R2) × ℝ ↦ iteratedPartialDeriv w (F y.1.1 y.2) y.1.2) hf
  have hdiag : ContDiffOn ℝ n (fun q : ℝ × R2 ↦ (q.1, (q.1, q.2))) (Icc a b ×ˢ univ) :=
    (contDiff_fst.prodMk (contDiff_fst.prodMk contDiff_snd)).contDiffOn
  have h1 := hcore.comp hdiag (fun q hq ↦ ⟨hq.1, hq.1, mem_univ _⟩)
  refine h1.congr fun q hq ↦ ?_
  exact comm q.1 hq.1 w q.2

end Evolution
end BoussinesqBlowup
