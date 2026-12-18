/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Batteries.Data.List.Count
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique

public import BoussinesqBlowup.Analysis.Kit
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Truncated transport of Taylor polynomials

A polynomial of degree at most `l` is stored by its derivatives at the origin, `Poly l`, and
`jet l g` collects the mixed partials of `g` at the origin in that form. Transporting a
polynomial by a velocity `u` and keeping only the terms of degree at most `l` is an ordinary
differential equation for finitely many coefficients, with right side `truncField` and solutions
`SolvesTrunc`. `D3_2_equiv` identifies the right side with the jet of `-(T_k u) · ∇P`, where `T_k u`
is the Taylor polynomial of `u` of degree `k`, and `D3_2_unique` gives uniqueness of solutions.

The remaining results carry structure along the flow. For an odd velocity the even homogeneous
parts stay zero (`LA5_c`), for a velocity vanishing at the origin the constant term is conserved
(`LA5_d`), and the linear part solves `θ' = -(∇u(0))ᵀ θ` (`LA6_linVec`), whose solutions are unique
(`E26_unique`).

## References

* D. Córdoba and L. Martínez-Zoroa, *Finite time singularities of smooth solutions for the 2D
  incompressible porous media (IPM) equation with a smooth source*,
  [arXiv:2410.22920v3](https://arxiv.org/abs/2410.22920v3). Definition 3.1, the truncation `P_k`
  of a velocity, and Definition 3.2, the `(k, l)` truncated system and its coefficient equations
  (24), which `truncField` writes out.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace BoussinesqBlowup.Analysis

open PDE

/-- The index set of the coefficients of a planar polynomial of degree at most `l`: pairs `(i, j)`
with `i + j ≤ l`. -/
abbrev Idx (l : ℕ) : Type := {ij : Fin (l + 1) × Fin (l + 1) // (ij.1 : ℕ) + (ij.2 : ℕ) ≤ l}

/-- A planar polynomial of degree at most `l`, given by its coefficients. The coefficient at
`(i, j)` is the mixed partial `∂₀^i ∂₁^j` at the origin, so the monomial is
`x₀^i x₁^j / (i! j!)`. -/
abbrev Poly (l : ℕ) : Type := Idx l → ℝ

namespace Poly

/-- The coefficient of `G` at `(i, j)`, and zero when `i + j` exceeds the degree `l`. -/
@[expose] def coeff {l : ℕ} (G : Poly l) (i j : ℕ) : ℝ :=
  if h : i + j ≤ l then G ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h⟩ else 0

/-- The polynomial of degree at most `l` whose coefficient at `(i, j)` is `c i j`. -/
@[expose] def ofFn (l : ℕ) (c : ℕ → ℕ → ℝ) : Poly l := fun ij ↦ c ij.val.1.val ij.val.2.val

/-- The polynomial function of `G`: the sum of `G (i, j) x₀^i x₁^j / (i! j!)` over its indices. -/
@[expose] def eval {l : ℕ} (G : Poly l) (x : ℝ^2) : ℝ :=
  ∑ ij : Idx l, G ij * (x 0) ^ (ij.val.1 : ℕ) * (x 1) ^ (ij.val.2 : ℕ) /
    ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))

/-- The homogeneous part of degree `n` of `G`, with every other coefficient set to zero. -/
@[expose] def homog {l : ℕ} (G : Poly l) (n : ℕ) : Poly l :=
  fun ij ↦ if (ij.val.1 : ℕ) + (ij.val.2 : ℕ) = n then G ij else 0

/-- The linear part of `G` as a vector, `(coeff 1 0, coeff 0 1)`, the gradient of `eval G` at the
origin. -/
@[expose] def linVec {l : ℕ} (G : Poly l) : ℝ^2 := !₂[G.coeff 1 0, G.coeff 0 1]

end Poly

/-- The jet of order `l` of `g` at the origin: the polynomial whose coefficients are the mixed
partials `∂₀^i ∂₁^j g 0` with `i + j ≤ l`. -/
@[expose] def jet (l : ℕ) (g : ℝ^2 → ℝ) : Poly l := fun ij ↦ mixedPartial ij.val.1 ij.val.2 g 0

/-- The linear form `x ↦ θ₀ x₀ + θ₁ x₁`. -/
@[expose] def linForm (θ : ℝ^2) (x : ℝ^2) : ℝ := θ 0 * x 0 + θ 1 * x 1

/-- The mixed partial `∂₀^p ∂₁^q` of the component `m` of a planar vector field at the origin. -/
@[expose] def vjet (v : ℝ^2 → ℝ^2) (m : Fin 2) (p q : ℕ) : ℝ := mixedPartial p q (fun x ↦ v x m) 0

/-- The largest absolute value of a derivative of order at most `k` at the origin over both
components of `v`. -/
@[expose] def jetNorm (k : ℕ) (v : ℝ^2 → ℝ^2) : ℝ :=
  ⨆ mij : Fin 2 × Idx k, |vjet v mij.1 mij.2.val.1 mij.2.val.2|

/-- The derivatives of order at most `k` of `u t` at the origin are continuous in `t` on `J`. -/
@[expose] def JetsContinuousOn (k : ℕ) (u : ℝ → ℝ^2 → ℝ^2) (J : Set ℝ) : Prop :=
  ∀ (m : Fin 2) (p q : ℕ), p + q ≤ k → ContinuousOn (fun t ↦ vjet (u t) m p q) J

/-- Both components of the velocity `u t` are odd for every `t ∈ J`. -/
@[expose] def OddVelocity (u : ℝ → ℝ^2 → ℝ^2) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, ∀ m : Fin 2, IsOdd (fun x ↦ u t x m)

/-- The homogeneous part of degree `d` of the Taylor polynomial of `v` at the origin, by
components. -/
@[expose] def velHomog (d : ℕ) (v : ℝ^2 → ℝ^2) (x : ℝ^2) : ℝ^2 :=
  !₂[∑ p ∈ Finset.range (d + 1), vjet v 0 p (d - p) * (x 0) ^ p * (x 1) ^ (d - p) /
        ((Nat.factorial p : ℝ) * (Nat.factorial (d - p) : ℝ)),
     ∑ p ∈ Finset.range (d + 1), vjet v 1 p (d - p) * (x 0) ^ p * (x 1) ^ (d - p) /
        ((Nat.factorial p : ℝ) * (Nat.factorial (d - p) : ℝ))]

/-- The derivative `vjet v m p q` when `p + q ≤ k`, and zero otherwise. -/
@[expose] def truncJet (k : ℕ) (v : ℝ^2 → ℝ^2) (m : Fin 2) (p q : ℕ) : ℝ :=
  if p + q ≤ k then vjet v m p q else 0

/-- The right side of the truncated transport equation: the coefficients of degree at most `l` of
`-(T_k u t) · ∇(eval G)`, written out by the Leibniz rule with the truncated jets of `u t`.
`D3_2_equiv` gives the closed form. -/
@[expose] def truncField (k l : ℕ) (u : ℝ → ℝ^2 → ℝ^2) (t : ℝ) (G : Poly l) : Poly l :=
  Poly.ofFn l fun i j ↦
    -(∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        truncJet k (u t) 0 a b * ((Nat.factorial i : ℝ) * Nat.factorial j /
          (Nat.factorial a * Nat.factorial b)) *
          G.coeff (i - a + 1) (j - b) / ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b)))
    -(∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        truncJet k (u t) 1 a b * ((Nat.factorial i : ℝ) * Nat.factorial j /
          (Nat.factorial a * Nat.factorial b)) *
          G.coeff (i - a) (j - b + 1) / ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b)))

/-- `G` solves the truncated transport equation on `J`: `G' = truncField k l u t (G t)` for
`t ∈ J`, with derivatives taken within `J`. -/
@[expose] def SolvesTrunc (k l : ℕ) (u : ℝ → ℝ^2 → ℝ^2) (J : Set ℝ) (G : ℝ → Poly l) : Prop :=
  ∀ t ∈ J, HasDerivWithinAt G (truncField k l u t (G t)) J t

/-- A sum over the indices of degree at most `l` is the double sum over total degree `n ≤ l` and
`i ≤ n` of the term at `(i, n - i)`. -/
theorem sum_Idx_eq_sum_range (l : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ ij : Idx l, F ij.val.1 ij.val.2
      = ∑ n ∈ Finset.range (l + 1), ∑ i ∈ Finset.range (n + 1), F i (n - i) := by
  have hmem : ∀ ni : (Σ _ : ℕ, ℕ), ni ∈
      (Finset.range (l + 1)).sigma (fun n ↦ Finset.range (n + 1)) →
      ni.1 ≤ l ∧ ni.2 ≤ ni.1 := by norm_num
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun ij _ ↦ (⟨(ij.val.1 : ℕ) + ij.val.2, ij.val.1⟩ : Σ _ : ℕ, ℕ))
    (fun ni hni ↦
      ⟨(⟨ni.2, by have := hmem ni hni; omega⟩, ⟨ni.1 - ni.2, by have := hmem ni hni; omega⟩),
      by have := hmem ni hni; simp only; omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro ij _
    have := ij.property
    simp only [Finset.mem_sigma, Finset.mem_range]; omega
  · intro ni hni; exact Finset.mem_univ _
  · intro ij _
    obtain ⟨⟨i, j⟩, hij⟩ := ij
    simp
  · intro ni hni
    obtain ⟨n, i⟩ := ni
    have := hmem _ hni
    simp only at this ⊢
    congr 1; omega
  · intro ij _; simp

/-- The right side `-Jᵀ θ` of the equation of a gradient carried by a flow with velocity gradient
`J` at the origin. -/
@[expose] def linField (J : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ^2) : ℝ^2 :=
  !₂[-(J 0 0 * θ 0 + J 1 0 * θ 1), -(J 0 1 * θ 0 + J 1 1 * θ 1)]

/-- The mixed partials of the Taylor polynomial of degree `k` at the origin are those of `g` up to
total order `k` and zero above. -/
theorem D3_1_jet (k : ℕ) (g : ℝ^2 → ℝ) (a b : ℕ) :
    mixedPartial a b (taylorTrunc k g) 0 = (if a + b ≤ k then mixedPartial a b g 0 else 0) := by
  rw [taylorTrunc_eq_sum_monom, mixedPartial_finset_sum _ _
    (fun i _ ↦ ContDiff.sum fun j _ ↦ const_mul_monom_contDiff _ _ _)]
  simp only [mixedPartial_finset_sum _ _ (fun _ _ ↦ const_mul_monom_contDiff _ _ _),
    mixedPartial_const_mul_monom_zero]
  have hfac : ∀ p q : ℕ, mixedPartial p q g 0 / ((Nat.factorial p : ℝ) * (Nat.factorial q : ℝ))
      * (Nat.factorial p) * (Nat.factorial q) = mixedPartial p q g 0 := by
    intro p q
    have hp : (Nat.factorial p : ℝ) ≠ 0 := by positivity
    have hq : (Nat.factorial q : ℝ) ≠ 0 := by positivity
    field_simp
  split_ifs with hk
  · rw [Finset.sum_eq_single (a + b)]
    · rw [Finset.sum_eq_single a]
      · simp [hfac]
      · intro j _ hj; rw [ite_eq_right]; omega
      · intro ha; simp at ha
    · intro i _ hi
      exact Finset.sum_eq_zero fun j hj ↦ by grind
    · intro hi; simp only [Finset.mem_range] at hi; omega
  · exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by grind

/-- The jet of order `k` is linear on `C^k` functions. -/
theorem D3_1_linear (k : ℕ) (f g : ℝ^2 → ℝ) (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) (a b : ℝ) :
    jet k (fun x ↦ a * f x + b * g x) = a • jet k f + b • jet k g := by
  funext ij
  simp only [jet, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mixedPartial]
  rw [iterPartial_add (contDiff_const.mul hf) (contDiff_const.mul hg) _
      (by simpa using ij.property),
    iterPartial_const_mul, iterPartial_const_mul]

/-- The polynomial function of the jet of order `l` of `g` is the Taylor polynomial of degree `l`
of `g` at the origin. -/
theorem D3_1_eval_jet (l : ℕ) (g : ℝ^2 → ℝ) : Poly.eval (jet l g) = taylorTrunc l g := by
  funext x
  refine (sum_Idx_eq_sum_range l (fun i j ↦ mixedPartial i j g 0 * x 0 ^ i * x 1 ^ j /
    ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ)))).trans ?_
  unfold taylorTrunc
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- A polynomial is recovered from the jet of its polynomial function. -/
theorem D3_1_jet_eval (l : ℕ) (G : Poly l) : jet l (Poly.eval G) = G := by
  funext ij
  have he : Poly.eval G = fun x ↦ ∑ ij' : Idx l,
      (G ij' / ((Nat.factorial ij'.val.1 : ℝ) * (Nat.factorial ij'.val.2 : ℝ)))
        * monom ij'.val.1 ij'.val.2 x := by
    funext x; unfold Poly.eval monom
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  unfold jet
  rw [he, mixedPartial_finset_sum _ _ (fun _ _ ↦ const_mul_monom_contDiff _ _ _)]
  simp only [mixedPartial_const_mul_monom_zero]
  rw [Finset.sum_eq_single ij]
  · have h1 : (Nat.factorial ij.val.1 : ℝ) ≠ 0 := by positivity
    have h2 : (Nat.factorial ij.val.2 : ℝ) ≠ 0 := by positivity
    rw [ite_eq_left ⟨rfl, rfl⟩]; field_simp
  · intro ij' _ hne
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact hne (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))).symm
  · intro h; exact absurd (Finset.mem_univ ij) h

/-- Truncating a Taylor polynomial again truncates at the smaller degree:
`taylorTrunc k (taylorTrunc m g) = taylorTrunc (min k m) g`. -/
theorem D3_1_min (k m : ℕ) (g : ℝ^2 → ℝ) : taylorTrunc k (taylorTrunc m g) =
    taylorTrunc (min k m) g := by
  rw [taylorTrunc_eq_sum_monom k, taylorTrunc_eq_sum_monom (min k m)]
  funext x
  simp only [D3_1_jet]
  have hinner : ∀ i ∈ Finset.range (k + 1),
      (∑ j ∈ Finset.range (i + 1),
        (if j + (i - j) ≤ m then mixedPartial j (i - j) g 0 else 0) /
            ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) * monom j (i - j) x)
        = if i ≤ m then ∑ j ∈ Finset.range (i + 1),
            mixedPartial j (i - j) g 0 / ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ))
              * monom j (i - j) x else 0 := by
    intro i _
    split_ifs with him
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_range] at hj
      rw [ite_eq_left (by omega)]
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_range] at hj
      rw [ite_eq_right (by omega)]; simp
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  congr 1
  ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- The Taylor polynomial at the origin of an odd `C^k` function is odd. -/
theorem D3_1_odd (k : ℕ) (g : ℝ^2 → ℝ) (hg : ContDiff ℝ k g) (ho : IsOdd g) :
    IsOdd (taylorTrunc k g) := by
  intro x
  simp only [taylorTrunc_eq_sum_monom, monom_neg]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_range] at hn hj
  have hjn : j + (n - j) = n := by omega
  rcases Nat.even_or_odd n with he | hodd
  · have hz : mixedPartial j (n - j) g 0 = 0 :=
      mixedPartial_zero_of_isOdd hg ho j (n - j) (by omega) (by rwa [hjn])
    simp [hz]
  · rw [hjn, hodd.neg_one_pow]; ring

/-- The homogeneous parts of even degree of the jet of an odd `C^l` function vanish. -/
theorem D3_1_odd_even_jets (l : ℕ) (g : ℝ^2 → ℝ) (hg : ContDiff ℝ l g) (ho : IsOdd g) (n : ℕ)
    (hn : Even n) : (jet l g).homog n = 0 := by
  funext ij
  simp only [Poly.homog, jet, Pi.zero_apply]
  split_ifs with h
  · exact mixedPartial_zero_of_isOdd hg ho _ _ (by have := ij.property; omega) (h ▸ hn)
  · rfl

/-- The Leibniz rule at the origin: `∂₀^i ∂₁^j (F G) 0` is the sum over `a ≤ i`, `b ≤ j` of
`(i choose a) (j choose b) ∂₀^a ∂₁^b F 0 · ∂₀^(i-a) ∂₁^(j-b) G 0`, for `C^(i+j)` factors. -/
theorem E23_leibniz (i j : ℕ) (F G : ℝ^2 → ℝ) (hF : ContDiff ℝ (i + j) F)
    (hG : ContDiff ℝ (i + j) G) :
    mixedPartial i j (fun x ↦ F x * G x) 0 =
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        (Nat.choose i a : ℝ) * Nat.choose j b * mixedPartial a b F 0 * mixedPartial (i - a)
          (j - b) G 0 := by
  simpa only [mixedPartial, iteratedPartialDeriv_append,
    iteratedPartialDeriv_replicate, Finset.mul_sum, mul_assoc] using
    iterate_partialDeriv_iterate_partialDeriv_mul 0 1 i j F G (mod_cast hF) (mod_cast hG) 0

/-- The polynomial function of `G` as a sum of its coefficients times the monomials `monom i j`,
a step of `D3_2_equiv`. -/
lemma D3_2_equiv_aux1 {l : ℕ} (G : Poly l) : Poly.eval G = fun x ↦ ∑ ij : Idx l,
    (G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
      monom ij.val.1 ij.val.2 x := by
  funext x; unfold Poly.eval monom
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The polynomial function of `G` is smooth, a step of `D3_2_equiv`. -/
lemma D3_2_equiv_aux2 {l : ℕ} (G : Poly l) : ContDiff ℝ (⊤ : ℕ∞) (Poly.eval G) := by
  rw [D3_2_equiv_aux1]; exact ContDiff.sum fun _ _ ↦ const_mul_monom_contDiff _ _ _

/-- The polynomial function of a polynomial is differentiable. -/
theorem R10_propagator_aux1 {l : ℕ} (G : Poly l) : Differentiable ℝ (Poly.eval G) :=
  (D3_2_equiv_aux2 G).differentiable (by simp)

/-- The mixed partials of the polynomial function of `G` at the origin are its coefficients. -/
lemma D3_2_equiv_aux3 {l : ℕ} (G : Poly l) (p q : ℕ) :
    mixedPartial p q (Poly.eval G) 0 = G.coeff p q := by
  by_cases hpq : p + q ≤ l
  · have := congrFun (D3_1_jet_eval l G) ⟨(⟨p, by omega⟩, ⟨q, by omega⟩), hpq⟩
    simp only [jet] at this
    rw [Poly.coeff, dite_eq_left hpq]; exact this
  · rw [D3_2_equiv_aux1, mixedPartial_finset_sum _ _ (fun _ _ ↦ const_mul_monom_contDiff _ _ _),
      Poly.coeff, dite_eq_right hpq]
    simp only [mixedPartial_const_mul_monom_zero]
    exact Finset.sum_eq_zero fun ij' _ ↦ by rw [ite_eq_right]; have := ij'.property; omega

/-- Mixed partials at the origin are additive on smooth functions, a step of `D3_2_equiv`. -/
private lemma D3_2_equiv_aux4 {f g : ℝ^2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (a b : ℕ) : mixedPartial a b (fun x ↦ f x + g x) 0 = mixedPartial a b f 0 +
      mixedPartial a b g 0 := by
  unfold mixedPartial
  rw [contDiff_infty] at hf hg
  rw [iterPartial_add (hf (a + b)) (hg (a + b)) _ (by simp)]

/-- The right side of the truncated transport equation is the negated jet of order `l` of
`(T_k u t) · ∇(eval G)`, where `T_k u t` is the Taylor polynomial of degree `k` of the velocity. -/
theorem D3_2_equiv (k l : ℕ) (u : ℝ → ℝ^2 → ℝ^2) (t : ℝ) (G : Poly l) :
    truncField k l u t G = -(jet l (advect (taylorTruncVec k (u t)) (Poly.eval G))) := by
  have hE := D3_2_equiv_aux2 G
  have hT : ∀ m : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (taylorTrunc k (fun y ↦ u t y m)) := by
    intro m; rw [taylorTrunc_eq_sum_monom]
    exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ const_mul_monom_contDiff _ _ _
  have hdE : ∀ m : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (∂[m] (Poly.eval G)) :=
    fun m ↦ contDiff_top_iteratedPartialDeriv hE [m]
  have htop : ∀ n : ℕ, ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by norm_num
  have hj0 : ∀ p q : ℕ, mixedPartial p q (∂[0] (Poly.eval G)) 0 = G.coeff (p + 1) q := by
    intro p q
    have h1 : mixedPartial p q (∂[0] (Poly.eval G))
        = iteratedPartialDeriv (List.replicate p 0 ++ List.replicate q 1 ++ [0]) (Poly.eval G) := by
      unfold mixedPartial; rw [iterPartial_append _ [0]]; rfl
    rw [h1, iterPartial_eq_mixedPartial (hE.of_le (htop (p + q + 1))) _ (by simp; omega)]
    simp only [List.count_append, List.count_replicate, List.count_singleton']
    simpa using D3_2_equiv_aux3 G (p + 1) q
  have hj1 : ∀ p q : ℕ, mixedPartial p q (∂[1] (Poly.eval G)) 0 = G.coeff p (q + 1) := by
    intro p q
    have h1 : mixedPartial p q (∂[1] (Poly.eval G)) = mixedPartial p (q + 1) (Poly.eval G) := by
      unfold mixedPartial
      rw [List.replicate_succ', ← List.append_assoc, iterPartial_append _ [1]]; rfl
    rw [h1, D3_2_equiv_aux3]
  have hjT : ∀ (m : Fin 2) (a b : ℕ),
      mixedPartial a b (taylorTrunc k (fun y ↦ u t y m)) 0 = truncJet k (u t) m a b := by
    intro m a b; rw [D3_1_jet]; rfl
  funext ij
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  have hadv : advect (taylorTruncVec k (u t)) (Poly.eval G) = fun x ↦
      taylorTrunc k (fun y ↦ u t y 0) x * ∂[0] (Poly.eval G) x
        + taylorTrunc k (fun y ↦ u t y 1) x * ∂[1] (Poly.eval G) x := by rfl
  simp only [jet, Pi.neg_apply]
  rw [hadv, D3_2_equiv_aux4 ((hT 0).mul (hdE 0)) ((hT 1).mul (hdE 1)),
    E23_leibniz _ _ _ _ ((hT 0).of_le (htop _)) ((hdE 0).of_le (htop _)),
    E23_leibniz _ _ _ _ ((hT 1).of_le (htop _)) ((hdE 1).of_le (htop _))]
  simp only [hjT, hj0, hj1, truncField, Poly.ofFn, neg_add']
  congr 1
  · rw [neg_inj]
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [Finset.mem_range] at ha hb
    have h1 := Nat.factorial_ne_zero a; have h2 := Nat.factorial_ne_zero b
    have h3 := Nat.factorial_ne_zero (i - a); have h4 := Nat.factorial_ne_zero (j - b)
    rw [Nat.cast_choose ℝ (by omega : a ≤ (i : ℕ)), Nat.cast_choose ℝ (by omega : b ≤ (j : ℕ))]
    field_simp
  · refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [Finset.mem_range] at ha hb
    have h1 := Nat.factorial_ne_zero a; have h2 := Nat.factorial_ne_zero b
    have h3 := Nat.factorial_ne_zero (i - a); have h4 := Nat.factorial_ne_zero (j - b)
    rw [Nat.cast_choose ℝ (by omega : a ≤ (i : ℕ)), Nat.cast_choose ℝ (by omega : b ≤ (j : ℕ))]
    field_simp

/-- A solution of the truncated equation gives a time-dependent polynomial that solves
`∂ₜP = -T_l((T_k u) · ∇P)` at every point, with `T_l` the Taylor truncation of degree `l`. -/
theorem D3_2_eval_solves (k l : ℕ) (u : ℝ → ℝ^2 → ℝ^2) (J : Set ℝ) (G : ℝ → Poly l)
    (hG : SolvesTrunc k l u J G) :
    ∀ t ∈ J, ∀ x : ℝ^2, HasDerivWithinAt (fun s ↦ (G s).eval x)
      (-(taylorTrunc l (advect (taylorTruncVec k (u t)) (G t).eval) x)) J t := by
  intro t ht x
  have hcomp := fun ij ↦ hasDerivWithinAt_pi.mp (hG t ht) ij
  have hsum : HasDerivWithinAt (fun s ↦ (G s).eval x)
      (∑ ij : Idx l, (truncField k l u t (G t)) ij * x 0 ^ (ij.val.1 : ℕ) * x 1 ^ (ij.val.2 : ℕ) /
        ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) J t := by
    unfold Poly.eval
    exact HasDerivWithinAt.fun_sum fun ij _ ↦ (((hcomp ij).mul_const _).mul_const _).div_const _
  convert hsum using 1
  rw [D3_2_equiv, ← D3_1_eval_jet]
  unfold Poly.eval
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  simp only [Pi.neg_apply]; ring

/-- The coefficients of a sum of polynomials add. -/
lemma D3_2_linear_aux1 {l : ℕ} (G G' : Poly l) (p q : ℕ) :
    (G + G').coeff p q = G.coeff p q + G'.coeff p q := by
  unfold Poly.coeff; split_ifs <;> simp

/-- The coefficients of a scalar multiple of a polynomial scale. -/
lemma D3_2_linear_aux2 {l : ℕ} (c : ℝ) (G : Poly l) (p q : ℕ) :
    (c • G).coeff p q = c * G.coeff p q := by cas

/-- The right side of the truncated transport equation is linear in the polynomial. -/
private theorem D3_2_linear (k l : ℕ) (u : ℝ → ℝ^2 → ℝ^2) (t : ℝ) :
    IsLinearMap ℝ (truncField k l u t) := by
  constructor
  · intro G G'
    funext ij
    simp only [truncField, Poly.ofFn, D3_2_linear_aux1, Pi.add_apply, mul_add, add_div,
      Finset.sum_add_distrib]
    ring
  · intro c G
    funext ij
    simp only [truncField, Poly.ofFn, D3_2_linear_aux2, Pi.smul_apply, smul_eq_mul, mul_sub,
      mul_neg, Finset.mul_sum]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- The right side of the truncated transport equation is jointly continuous in time and polynomial
on `J × Poly l` when the jets of `u` of order `min k l` are continuous on `J`. -/
theorem D3_2_field_continuous (k l : ℕ) (u : ℝ → ℝ^2 → ℝ^2) (J : Set ℝ)
    (hu : JetsContinuousOn (min k l) u J) :
    ContinuousOn (fun p : ℝ × Poly l ↦ truncField k l u p.1 p.2) (J ×ˢ univ) := by
  rw [continuousOn_pi]
  rintro ⟨⟨i, j⟩, hij⟩
  have hij' : (i : ℕ) + j ≤ l := hij
  have htj : ∀ (m : Fin 2) (a b : ℕ), a + b ≤ l →
      ContinuousOn (fun p : ℝ × Poly l ↦ truncJet k (u p.1) m a b) (J ×ˢ univ) := by
    intro m a b hl
    by_cases hk : a + b ≤ k
    · have h1 : (fun p : ℝ × Poly l ↦ truncJet k (u p.1) m a b) = fun p ↦ vjet (u p.1) m a b := by
        cas
      rw [h1]
      exact (hu m a b (le_min hk hl)).comp continuousOn_fst fun p hp ↦ (Set.mem_prod.mp hp).1
    · have h1 : (fun p : ℝ × Poly l ↦ truncJet k (u p.1) m a b) = fun _ ↦ 0 := by cas
      rw [h1]; exact continuousOn_const
  have hco : ∀ c d : ℕ, ContinuousOn (fun p : ℝ × Poly l ↦ p.2.coeff c d) (J ×ˢ univ) := by
    intro c d
    unfold Poly.coeff
    split_ifs with h
    · exact ((continuous_apply _).comp continuous_snd).continuousOn
    · exact continuousOn_const
  simp only [truncField, Poly.ofFn]
  refine ContinuousOn.sub (ContinuousOn.neg ?_) ?_
  · refine continuousOn_finsetSum _ fun a ha ↦ continuousOn_finsetSum _ fun b hb ↦ ?_
    simp only [Finset.mem_range] at ha hb
    exact (((htj 0 a b (by omega)).mul continuousOn_const).mul (hco _ _)).div_const _
  · refine continuousOn_finsetSum _ fun a ha ↦ continuousOn_finsetSum _ fun b hb ↦ ?_
    simp only [Finset.mem_range] at ha hb
    exact (((htj 1 a b (by omega)).mul continuousOn_const).mul (hco _ _)).div_const _

/-- Uniqueness for the truncated transport equation on `[a, b]`: two solutions that agree at one
time `t₀` agree on the whole interval, when the jets of `u` of order `min k l` are continuous. -/
private theorem D3_2_unique (k l : ℕ) (u : ℝ → ℝ^2 → ℝ^2) (a b t₀ : ℝ) (ht₀ : t₀ ∈ Icc a b)
    (hu : JetsContinuousOn (min k l) u (Icc a b)) (G G' : ℝ → Poly l)
    (hG : SolvesTrunc k l u (Icc a b) G) (hG' : SolvesTrunc k l u (Icc a b) G')
    (h₀ : G t₀ = G' t₀) :
    ∀ t ∈ Icc a b, G t = G' t := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ H : Poly l, ‖truncField k l u t H‖ ≤ K * ‖H‖ := by
    obtain ⟨C, hC⟩ :=
      (isCompact_Icc.prod (isCompact_closedBall (0 : Poly l) 1)).exists_bound_of_continuousOn
      ((D3_2_field_continuous k l u (Icc a b) hu).mono (Set.prod_mono le_rfl (subset_univ _)))
    refine ⟨max C 0, fun t ht H ↦ ?_⟩
    by_cases hH : H = 0
    · subst hH
      simp [(D3_2_linear k l u t).map_zero]
    · have hn : 0 < ‖H‖ := norm_pos_iff.mpr hH
      have hmem : (t, ‖H‖⁻¹ • H) ∈ Icc a b ×ˢ Metric.closedBall (0 : Poly l) 1 :=
        ⟨ht, by simp [norm_smul, inv_mul_cancel₀ hn.ne']⟩
      have h1 := hC _ hmem
      simp only [(D3_2_linear k l u t).map_smul, norm_smul, norm_inv, norm_norm] at h1
      calc ‖truncField k l u t H‖ = ‖H‖ * (‖H‖⁻¹ * ‖truncField k l u t H‖) := by field_simp
        _ ≤ ‖H‖ * C := by gcongr
        _ ≤ max C 0 * ‖H‖ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left C 0) hn.le
  have hLip : ∀ t ∈ Icc a b, LipschitzOnWith (Real.toNNReal K) (truncField k l u t) univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le' fun H H' ↦ ?_).lipschitzOnWith
    rw [dist_eq_norm, dist_eq_norm, ← (D3_2_linear k l u t).map_sub]
    exact hK t ht _
  have hcont : ∀ F : ℝ → Poly l, SolvesTrunc k l u (Icc a b) F → ContinuousOn F (Icc a b) :=
    fun F hF s hs ↦ (hF s hs).continuousWithinAt
  intro t ht
  rcases le_total t₀ t with hle | hle
  · have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
    have hsub' : Ico t₀ b ⊆ Icc a b := fun s hs ↦ hsub (Ico_subset_Icc_self hs)
    exact ODE_solution_unique_of_mem_Icc_right (v := fun s ↦ truncField k l u s) (s := fun _ ↦ univ)
      (fun s hs ↦ hLip s (hsub' hs))
      ((hcont G hG).mono hsub)
      (fun s hs ↦ ((hG s (hsub' hs)).mono hsub).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ ↦ mem_univ _)
      ((hcont G' hG').mono hsub)
      (fun s hs ↦ ((hG' s (hsub' hs)).mono hsub).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ ↦ mem_univ _) h₀ ⟨hle, ht.2⟩
  · have hsub : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
    have hsub' : Ioc a t₀ ⊆ Icc a b := fun s hs ↦ hsub (Ioc_subset_Icc_self hs)
    exact ODE_solution_unique_of_mem_Icc_left (v := fun s ↦ truncField k l u s) (s := fun _ ↦ univ)
      (fun s hs ↦ hLip s (hsub' hs))
      ((hcont G hG).mono hsub)
      (fun s hs ↦ ((hG s (hsub' hs)).mono hsub).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hs))
      (fun _ _ ↦ mem_univ _)
      ((hcont G' hG').mono hsub)
      (fun s hs ↦ ((hG' s (hsub' hs)).mono hsub).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hs))
      (fun _ _ ↦ mem_univ _) h₀ ⟨ht.1, hle⟩

/-- The even part of a polynomial: its coefficients of even total degree, with the odd ones set to
zero. -/
private def LA5_c_auxE {l : ℕ} (P : Poly l) : Poly l :=
  fun ij ↦ if ((ij.val.1 : ℕ) + ij.val.2) % 2 = 0 then P ij else 0

/-- The defining equation of `LA5_c_auxE`. -/
private lemma LA5_c_auxE_apply {l : ℕ} (P : Poly l) (ij : Idx l) :
    LA5_c_auxE P ij = if ((ij.val.1 : ℕ) + ij.val.2) % 2 = 0 then P ij else 0 := rfl

/-- The coefficients of the even part: `coeff p q` when `p + q` is even, and zero otherwise. -/
private lemma LA5_c_auxE_coeff {l : ℕ} (P : Poly l) (p q : ℕ) :
    (LA5_c_auxE P).coeff p q = if (p + q) % 2 = 0 then P.coeff p q else 0 := by
  unfold Poly.coeff LA5_c_auxE
  split_ifs <;> rfl

/-- For an odd `C^k` velocity, the right side of the truncated equation commutes with taking the
even part. This is the step of `LA5_c` that lets the even part solve the equation by itself. -/
private lemma LA5_c_aux_comm (k l : ℕ) (u : ℝ → ℝ^2 → ℝ^2) (t : ℝ)
    (hodd : ∀ m : Fin 2, IsOdd (fun x ↦ u t x m)) (hs : ∀ m : Fin 2, ContDiff ℝ k (fun x ↦ u t x m))
    (P : Poly l) : LA5_c_auxE (truncField k l u t P) = truncField k l u t (LA5_c_auxE P) := by
  have htj : ∀ (m : Fin 2) (a b : ℕ), (a + b) % 2 = 0 → truncJet k (u t) m a b = 0 := by
    intro m a b he
    unfold truncJet; split_ifs with hk
    · exact mixedPartial_zero_of_isOdd (hs m) (hodd m) a b hk (Nat.even_iff.mpr he)
    · rfl
  have hb : ∀ (c : Prop) [Decidable c] (X : ℝ), (if c then X else 0) =
      (if c then (1 : ℝ) else 0) * X :=
    fun c _ X ↦ (boole_mul c X).symm
  funext ij
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  simp only [LA5_c_auxE_apply, truncField, Poly.ofFn, LA5_c_auxE_coeff]
  rw [hb (((i : ℕ) + j) % 2 = 0)]
  simp only [mul_sub, mul_neg, Finset.mul_sum]
  congr 1
  · rw [neg_inj]
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb' ↦ ?_
    simp only [Finset.mem_range] at ha hb'
    by_cases hab : (a + b) % 2 = 0
    · simp [htj _ _ _ hab]
    · by_cases hc : ((i : ℕ) + j) % 2 = 0
      · rw [ite_eq_left hc, ite_eq_left (by omega)]; ring
      · rw [ite_eq_right hc, ite_eq_right (by omega)]; ring
  · refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb' ↦ ?_
    simp only [Finset.mem_range] at ha hb'
    by_cases hab : (a + b) % 2 = 0
    · simp [htj _ _ _ hab]
    · by_cases hc : ((i : ℕ) + j) % 2 = 0
      · rw [ite_eq_left hc, ite_eq_left (by omega)]; ring
      · rw [ite_eq_right hc, ite_eq_right (by omega)]; ring

/-- Parity is preserved by the truncated flow: if the velocity is odd on `[a, b]` and the data at
`t₀` has no homogeneous part of even degree, then neither has the solution at any time of
`[a, b]`. -/
theorem LA5_c (k l : ℕ) (u : ℝ → ℝ^2 → ℝ^2) (a b t₀ : ℝ) (ht₀ : t₀ ∈ Icc a b)
    (hodd : OddVelocity u (Icc a b))
    (hs : ∀ t ∈ Icc a b, ∀ m : Fin 2, ContDiff ℝ k (fun x ↦ u t x m))
    (hu : JetsContinuousOn (min k l) u (Icc a b)) (G : ℝ → Poly l)
    (hG : SolvesTrunc k l u (Icc a b) G)
    (hdat : ∀ n : ℕ, Even n → (G t₀).homog n = 0) :
    ∀ t ∈ Icc a b, ∀ n : ℕ, Even n → (G t).homog n = 0 := by
  have hsolE : SolvesTrunc k l u (Icc a b) (fun t ↦ LA5_c_auxE (G t)) := by
    intro t ht
    rw [← LA5_c_aux_comm k l u t (hodd t ht) (hs t ht), hasDerivWithinAt_pi]
    intro ij
    by_cases he : ((ij.val.1 : ℕ) + ij.val.2) % 2 = 0
    · simpa [LA5_c_auxE_apply, he] using hasDerivWithinAt_pi.mp (hG t ht) ij
    · simpa [LA5_c_auxE_apply, he] using hasDerivWithinAt_const t (Icc a b) (0 : ℝ)
  have hzero : ∀ t, truncField k l u t (0 : Poly l) = 0 := by
    intro t; funext ij; simp [truncField, Poly.ofFn, Poly.coeff]
  have hsol0 : SolvesTrunc k l u (Icc a b) (fun _ ↦ (0 : Poly l)) := by
    intro t _; rw [hzero]; exact hasDerivWithinAt_const _ _ _
  have hdat' : LA5_c_auxE (G t₀) = 0 := by
    funext ij
    simp only [LA5_c_auxE_apply, Pi.zero_apply]
    split_ifs with he
    · have := congrFun (hdat _ (Nat.even_iff.mpr he)) ij
      simpa [Poly.homog] using this
    · rfl
  have huniq := D3_2_unique k l u a b t₀ ht₀ hu _ _ hsolE hsol0 hdat'
  intro t ht n hn
  funext ij
  simp only [Poly.homog, Pi.zero_apply]
  split_ifs with hij
  · have := congrFun (huniq t ht) ij
    simp only [LA5_c_auxE_apply, Pi.zero_apply] at this
    rwa [ite_eq_left (by rw [hij]; exact Nat.even_iff.mp hn)] at this
  · rfl

/-- A polynomial with no homogeneous part of even degree has an odd polynomial function. -/
theorem LA5_c_eval_odd (l : ℕ) (G : Poly l) (h : ∀ n : ℕ, Even n → G.homog n = 0) :
    IsOdd (Poly.eval G) := by
  have hz : ∀ ij : Idx l, Even ((ij.val.1 : ℕ) + ij.val.2) → G ij = 0 := by
    intro ij he
    have := congrFun (h _ he) ij
    simpa [Poly.homog] using this
  intro x
  unfold Poly.eval
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [PiLp.neg_apply, PiLp.neg_apply, neg_pow, neg_pow (x 1)]
  rcases Nat.even_or_odd ((ij.val.1 : ℕ) + ij.val.2) with he | ho
  · simp [hz ij he]
  · have hsgn : (-1 : ℝ) ^ (ij.val.1 : ℕ) * (-1) ^ (ij.val.2 : ℕ) = -1 := by
      rw [← pow_add, ho.neg_one_pow]
    linear_combination (G ij * x 0 ^ (ij.val.1 : ℕ) * x 1 ^ (ij.val.2 : ℕ) /
      ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) * hsgn

/-- For a velocity that vanishes at the origin, the constant coefficient of a solution of the
truncated equation is the same at all times of `[a, b]`. -/
private theorem LA5_d (k l : ℕ) (u : ℝ → ℝ^2 → ℝ^2) (a b : ℝ) (h0 : ∀ t ∈ Icc a b, u t 0 = 0)
    (G : ℝ → Poly l)
    (hG : SolvesTrunc k l u (Icc a b) G) : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, (G s).coeff 0 0 =
      (G t).coeff 0 0 := by
  set i0 : Idx l := ⟨(0, 0), by simp⟩ with hi0
  have hco : ∀ P : Poly l, P.coeff 0 0 = P i0 := by
    intro P; simp [Poly.coeff, hi0]
  have hder : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ G s i0) 0 (Icc a b) t := by
    intro t ht
    have hu0 : ∀ m : Fin 2, truncJet k (u t) m 0 0 = 0 := by
      intro m; simp [truncJet, vjet, mixedPartial, iteratedPartialDeriv_word, h0 t ht]
    have h := hasDerivWithinAt_pi.mp (hG t ht) i0
    have hf : truncField k l u t (G t) i0 = 0 := by
      simp [truncField, Poly.ofFn, hi0, hu0]
    rwa [hf] at h
  have hcont : ContinuousOn (fun s ↦ G s i0) (Icc a b) :=
    fun t ht ↦ (hder t ht).continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun t ht ↦ (hder t (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
  intro s hs t ht
  rw [hco, hco, hconst s hs, hconst t ht]

/-- For a velocity that vanishes at the origin, the constant coefficient of a solution stays zero
when the data at `t₀` is the jet of a function vanishing at the origin. -/
theorem LA5_d_zero (k l : ℕ) (u : ℝ → ℝ^2 → ℝ^2) (a b t₀ : ℝ) (ht₀ : t₀ ∈ Icc a b)
    (h0 : ∀ t ∈ Icc a b, u t 0 = 0) (G : ℝ → Poly l) (hG : SolvesTrunc k l u (Icc a b) G)
    (g₀ : ℝ^2 → ℝ) (hdat : G t₀ = jet l g₀) (hg₀ : g₀ 0 = 0) :
      ∀ t ∈ Icc a b, (G t).coeff 0 0 = 0 := by
  intro t ht
  rw [← LA5_d k l u a b h0 G hG t₀ ht₀ t ht, hdat]
  simp [Poly.coeff, jet, mixedPartial, iteratedPartialDeriv_word, hg₀]

/-- For a velocity that vanishes at the origin and `k, l ≥ 1`, the linear coefficients of a
solution of the truncated equation solve the linear system `θ' = -(∇u t 0)ᵀ θ`. -/
private theorem LA6 (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) (u : ℝ → ℝ^2 → ℝ^2) (J : Set ℝ)
    (h0 : ∀ t ∈ J, u t 0 = 0)
    (G : ℝ → Poly l) (hG : SolvesTrunc k l u J G) :
    ∀ t ∈ J,
      HasDerivWithinAt (fun s ↦ (G s).coeff 1 0)
        (-(vjet (u t) 0 1 0 * (G t).coeff 1 0 + vjet (u t) 1 1 0 * (G t).coeff 0 1)) J t ∧
      HasDerivWithinAt (fun s ↦ (G s).coeff 0 1)
        (-(vjet (u t) 0 0 1 * (G t).coeff 1 0 + vjet (u t) 1 0 1 * (G t).coeff 0 1)) J t := by
  intro t ht
  have hu0 : ∀ m : Fin 2, truncJet k (u t) m 0 0 = 0 := by
    intro m; simp [truncJet, vjet, mixedPartial, iteratedPartialDeriv_word, h0 t ht]
  have hu10 : ∀ m : Fin 2, truncJet k (u t) m 1 0 = vjet (u t) m 1 0 := by
    intro m; simp [truncJet, hk]
  have hu01 : ∀ m : Fin 2, truncJet k (u t) m 0 1 = vjet (u t) m 0 1 := by
    intro m; simp [truncJet, hk]
  set i10 : Idx l := ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), show 1 + 0 ≤ l by omega⟩ with hi10
  set i01 : Idx l := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), show 0 + 1 ≤ l by omega⟩ with hi01
  have hc10 : ∀ P : Poly l, P.coeff 1 0 = P i10 := by
    intro P; rw [Poly.coeff, dite_eq_left (show 1 + 0 ≤ l by omega)]
  have hc01 : ∀ P : Poly l, P.coeff 0 1 = P i01 := by
    intro P; rw [Poly.coeff, dite_eq_left (show 0 + 1 ≤ l by omega)]
  have hd10 := hasDerivWithinAt_pi.mp (hG t ht) i10
  have hd01 := hasDerivWithinAt_pi.mp (hG t ht) i01
  constructor
  · have hf : (fun s ↦ (G s).coeff 1 0) = fun s ↦ G s i10 := funext fun s ↦ hc10 _
    have hv : -(vjet (u t) 0 1 0 * (G t).coeff 1 0 + vjet (u t) 1 1 0 * (G t).coeff 0 1)
        = truncField k l u t (G t) i10 := by
      simp [truncField, Poly.ofFn, hi10, Finset.sum_range_succ, hu0, hu10]; ring
    rw [hf, hv]; exact hd10
  · have hf : (fun s ↦ (G s).coeff 0 1) = fun s ↦ G s i01 := funext fun s ↦ hc01 _
    have hv : -(vjet (u t) 0 0 1 * (G t).coeff 1 0 + vjet (u t) 1 0 1 * (G t).coeff 0 1)
        = truncField k l u t (G t) i01 := by
      simp [truncField, Poly.ofFn, hi01, Finset.sum_range_succ, hu0, hu01]; ring
    rw [hf, hv]; exact hd01

/-- The linear part of a solution of the truncated equation solves `θ' = linField (J (u t)) θ`,
with `J (u t)` the Jacobian of the velocity at the origin. -/
theorem LA6_linVec (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) (u : ℝ → ℝ^2 → ℝ^2) (J : Set ℝ)
    (h0 : ∀ t ∈ J, u t 0 = 0) (G : ℝ → Poly l) (hG : SolvesTrunc k l u J G) :
    ∀ t ∈ J, HasDerivWithinAt (fun s ↦ (G s).linVec)
      (linField (jacobianAtZero (u t)) (G t).linVec) J t := by
  intro t ht
  obtain ⟨h10, h01⟩ := LA6 k l hk hl u J h0 G hG t ht
  rw [hasDerivWithinAt_euclidean]
  intro i
  fin_cases i
  · simpa [Poly.linVec, linField, jacobianAtZero, vjet, mixedPartial,
        iteratedPartialDeriv_word] using h10
  · simpa [Poly.linVec, linField, jacobianAtZero, vjet, mixedPartial,
        iteratedPartialDeriv_word] using h01

/-- For a vector field vanishing at the origin, its Taylor polynomial of degree one is its Jacobian
at the origin applied to `x`. -/
theorem E25_linear (v : ℝ^2 → ℝ^2) (h0 : v 0 = 0) (x : ℝ^2) :
    taylorTruncVec 1 v x =
      !₂[jacobianAtZero v 0 0 * x 0 + jacobianAtZero v 0 1 * x 1,
         jacobianAtZero v 1 0 * x 0 + jacobianAtZero v 1 1 * x 1] := by
  have hv0 : ∀ i : Fin 2, v 0 i = 0 := fun i ↦ by rw [h0]; rfl
  ext i
  fin_cases i <;>
    simp [taylorTruncVec, taylorTrunc, Finset.sum_range_succ, jacobianAtZero, mixedPartial,
      iteratedPartialDeriv_word, hv0] <;> ring

/-- `linField J` is linear, a step of `E26_unique`. -/
private lemma E26_unique_aux1 (Jm : Matrix (Fin 2) (Fin 2) ℝ) : IsLinearMap ℝ (linField Jm) := by
  constructor
  · intro θ θ'; ext i; fin_cases i <;> simp [linField] <;> ring
  · intro c θ; ext i; fin_cases i <;> simp [linField] <;> ring

/-- `(t, θ) ↦ linField (J (u t)) θ` is continuous on `S × ℝ^2` when the first order jets of `u` are
continuous on `S`, a step of `E26_unique`. -/
private lemma E26_unique_aux2 (u : ℝ → ℝ^2 → ℝ^2) (S : Set ℝ) (hu : JetsContinuousOn 1 u S) :
    ContinuousOn (fun p : ℝ × ℝ^2 ↦ linField (jacobianAtZero (u p.1)) p.2) (S ×ˢ univ) := by
  have hJ : ∀ i j : Fin 2, ContinuousOn (fun p : ℝ × ℝ^2 ↦ jacobianAtZero (u p.1) i j)
      (S ×ˢ univ) := by
    intro i j
    have h1 : ∀ t, jacobianAtZero (u t) i j
        = vjet (u t) i (if j = 0 then 1 else 0) (if j = 0 then 0 else 1) := by
      intro t; fin_cases j <;> simp [jacobianAtZero, vjet, mixedPartial, iteratedPartialDeriv_word]
    simp only [h1]
    exact (hu i _ _ (by fin_cases j <;> simp)).comp continuousOn_fst
      fun p hp ↦ (Set.mem_prod.mp hp).1
  have hθ : ∀ i : Fin 2, ContinuousOn (fun p : ℝ × ℝ^2 ↦ p.2 i) (S ×ˢ univ) :=
    fun i ↦ ((PiLp.continuous_apply 2 _ i).comp continuous_snd).continuousOn
  have hvec : ContinuousOn (fun p : ℝ × ℝ^2 ↦
      ![-(jacobianAtZero (u p.1) 0 0 * p.2 0 + jacobianAtZero (u p.1) 1 0 * p.2 1),
        -(jacobianAtZero (u p.1) 0 1 * p.2 0 + jacobianAtZero (u p.1) 1 1 * p.2 1)])
          (S ×ˢ univ) := by
    fun_prop
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn hvec

/-- Uniqueness for the gradient equation `θ' = linField (J (u t)) θ` on `[a, b]`: two solutions that
agree at `t₁` agree on the whole interval. -/
theorem E26_unique (u : ℝ → ℝ^2 → ℝ^2) (a b t₁ : ℝ) (ht₁ : t₁ ∈ Icc a b)
    (hu : JetsContinuousOn 1 u (Icc a b))
    (θ θ' : ℝ → ℝ^2) (hθ : ∀ t ∈ Icc a b,
      HasDerivWithinAt θ (linField (jacobianAtZero (u t)) (θ t)) (Icc a b) t)
    (hθ' : ∀ t ∈ Icc a b, HasDerivWithinAt θ' (linField (jacobianAtZero (u t)) (θ' t)) (Icc a b) t)
    (h₁ : θ t₁ = θ' t₁) : ∀ t ∈ Icc a b, θ t = θ' t := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ H : ℝ^2,
      ‖linField (jacobianAtZero (u t)) H‖ ≤ K * ‖H‖ := by
    obtain ⟨C, hC⟩ :=
      (isCompact_Icc.prod (isCompact_closedBall (0 : ℝ^2) 1)).exists_bound_of_continuousOn
      ((E26_unique_aux2 u (Icc a b) hu).mono (Set.prod_mono le_rfl (subset_univ _)))
    refine ⟨max C 0, fun t ht H ↦ ?_⟩
    by_cases hH : H = 0
    · subst hH
      simp [(E26_unique_aux1 (jacobianAtZero (u t))).map_zero]
    · have hn : 0 < ‖H‖ := norm_pos_iff.mpr hH
      have hmem : (t, ‖H‖⁻¹ • H) ∈ Icc a b ×ˢ Metric.closedBall (0 : ℝ^2) 1 :=
        ⟨ht, by simp [norm_smul, inv_mul_cancel₀ hn.ne']⟩
      have h1 := hC _ hmem
      simp only [(E26_unique_aux1 (jacobianAtZero (u t))).map_smul, norm_smul, norm_inv,
        norm_norm] at h1
      calc ‖linField (jacobianAtZero (u t)) H‖
          = ‖H‖ * (‖H‖⁻¹ * ‖linField (jacobianAtZero (u t)) H‖) := by field_simp
        _ ≤ ‖H‖ * C := by gcongr
        _ ≤ max C 0 * ‖H‖ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left C 0) hn.le
  have hLip : ∀ t ∈ Icc a b,
      LipschitzOnWith (Real.toNNReal K) (linField (jacobianAtZero (u t))) univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le' fun H H' ↦ ?_).lipschitzOnWith
    rw [dist_eq_norm, dist_eq_norm, ← (E26_unique_aux1 (jacobianAtZero (u t))).map_sub]
    exact hK t ht _
  have hcθ : ContinuousOn θ (Icc a b) := fun s hs ↦ (hθ s hs).continuousWithinAt
  have hcθ' : ContinuousOn θ' (Icc a b) := fun s hs ↦ (hθ' s hs).continuousWithinAt
  intro t ht
  rcases le_total t₁ t with hle | hle
  · have hsub : Icc t₁ b ⊆ Icc a b := Icc_subset_Icc_left ht₁.1
    have hsub' : Ico t₁ b ⊆ Icc a b := fun s hs ↦ hsub (Ico_subset_Icc_self hs)
    exact ODE_solution_unique_of_mem_Icc_right (v := fun s ↦ linField (jacobianAtZero (u s)))
      (s := fun _ ↦ univ)
      (fun s hs ↦ hLip s (hsub' hs)) (hcθ.mono hsub)
      (fun s hs ↦ ((hθ s (hsub' hs)).mono hsub).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ ↦ mem_univ _) (hcθ'.mono hsub)
      (fun s hs ↦ ((hθ' s (hsub' hs)).mono hsub).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ ↦ mem_univ _) h₁ ⟨hle, ht.2⟩
  · have hsub : Icc a t₁ ⊆ Icc a b := Icc_subset_Icc_right ht₁.2
    have hsub' : Ioc a t₁ ⊆ Icc a b := fun s hs ↦ hsub (Ioc_subset_Icc_self hs)
    exact ODE_solution_unique_of_mem_Icc_left (v := fun s ↦ linField (jacobianAtZero (u s)))
      (s := fun _ ↦ univ)
      (fun s hs ↦ hLip s (hsub' hs)) (hcθ.mono hsub)
      (fun s hs ↦ ((hθ s (hsub' hs)).mono hsub).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hs))
      (fun _ _ ↦ mem_univ _) (hcθ'.mono hsub)
      (fun s hs ↦ ((hθ' s (hsub' hs)).mono hsub).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hs))
      (fun _ _ ↦ mem_univ _) h₁ ⟨ht.1, hle⟩

end BoussinesqBlowup.Analysis
