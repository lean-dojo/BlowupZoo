/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Kit.Bootstrap
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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

/-!
# Full derivatives from mixed bounds

`norm_iteratedFDerivWithin_le_of_mixed` bounds the `n`-th derivative of `(t, x) ↦ F t x` on
`[a, b] × ℝ^2` by `3^n` times the sum over `j ≤ n` of the bounds `M j (n - j)` on the `C^(n-j)`
norms in space of the `j`-th time derivatives. We also prove two `L^2` bounds for bounded functions
vanishing outside a ball and the product rule for a function differentiable on an open set times
one supported inside it.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup.Kit

open PDE

/-- If `H` is smooth on `Icc a b ×ˢ univ`, then so is the map sending `z` to the `j`-th time
derivative at `z.1` of the slice `s ↦ H (s, z.2)`. -/
theorem contDiffOn_iteratedDerivWithin_slice_fst {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (a b : ℝ) (hab : a < b) (H : ℝ × E → ℝ)
    (hH : ContDiffOn ℝ ∞ H (Icc a b ×ˢ univ)) : ∀ j : ℕ,
    ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ iteratedDerivWithin j (fun s ↦ H (s, z.2)) (Icc a b) z.1)
      (Icc a b ×ˢ univ) := by
  have hU : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set E)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  intro j
  induction j with
  | zero => simpa only [iteratedDerivWithin_zero] using hH
  | succ j ih =>
    have hD : ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ fderivWithin ℝ
        (fun z : ℝ × E ↦ iteratedDerivWithin j (fun s ↦ H (s, z.2)) (Icc a b) z.1)
          (Icc a b ×ˢ univ) z
          ((1 : ℝ), (0 : E))) (Icc a b ×ˢ univ) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).contDiff.comp_contDiffOn
        (ih.fderivWithin hU (by norm_cast))
    refine hD.congr (fun z hz ↦ ?_)
    rw [iteratedDerivWithin_succ]
    exact (fderivWithin_prod_fst_eq_derivWithin a b hab _ ih z.1 hz.1 z.2).2.symm

/-- Time and space derivatives commute for a jointly smooth function on `[a, b] × ℝ^2`: the `j`-th
time derivative of `∂ᵢ H` is `∂ᵢ` of the `j`-th time derivative. -/
theorem norm_iteratedFDerivWithin_le_of_mixed_aux_comm (a b : ℝ) (hab : a < b) (H : ℝ × R2 → ℝ)
    (hH : ContDiffOn ℝ ∞ H (Icc a b ×ˢ univ)) (i : Fin 2) : ∀ (j : ℕ), ∀ t ∈ Icc a b, ∀ x : R2,
    iteratedDerivWithin j (fun s ↦ ∂[i] (fun y ↦ H (s, y)) x) (Icc a b) t =
      ∂[i] (fun y ↦ iteratedDerivWithin j (fun s ↦ H (s, y)) (Icc a b) t) x := by
  intro j
  induction j with
  | zero => intro t _ x; simp only [iteratedDerivWithin_zero]
  | succ j ih =>
    intro t ht x
    rw [iteratedDerivWithin_succ, derivWithin_congr (fun s hs ↦ ih s hs x) (ih t ht x)]
    have hK := contDiffOn_iteratedDerivWithin_slice_fst a b hab H hH j
    rw [← iteratedFDerivWithin_eq_zero_of_flat_aux_comm1 a b hab
      (fun p : ℝ × R2 ↦ iteratedDerivWithin j (fun s ↦ H (s, p.2)) (Icc a b) p.1) hK t ht x i]
    congr 1
    funext y
    rw [iteratedDerivWithin_succ]

/-- The induction of `norm_iteratedFDerivWithin_le_of_mixed`: a derivative of the joint `k`-th
derivative of `F` in coordinate directions, followed by `j` time derivatives and the space
derivatives along `w`, is bounded by a sum of the mixed bounds `M`. -/
private theorem norm_iteratedFDerivWithin_le_of_mixed_aux_main (a b : ℝ) (hab : a < b)
    (F : ℝ → R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ)) (M : ℕ → ℕ → ℝ)
    (hM : ∀ (j k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j (fun s ↦ F s x) (Icc a b) t) ≤
        ENNReal.ofReal (M j k)) :
    ∀ (k : ℕ) (tail : Fin k → Option (Fin 2)) (j : ℕ) (w : List (Fin 2)), ∀ t ∈ Icc a b, ∀ x : R2,
      |iteratedPartialDeriv w (fun y ↦ iteratedDerivWithin j (fun s ↦
          iteratedFDerivWithin ℝ k (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) (s, y)
            (fun l ↦ (tail l).elim ((1 : ℝ), (0 : R2)) (fun i ↦
              ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))))) (Icc a b) t) x| ≤
        ∑ j' ∈ Finset.range (j + w.length + k + 1), |M j' (j + w.length + k - j')| := by
  have hU : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set R2)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  intro k
  induction k with
  | zero =>
    intro tail j w t ht x
    simp only [iteratedFDerivWithin_zero_apply, add_zero]
    have h1 : Analysis.cnorm w.length (fun x ↦ iteratedDerivWithin j (fun s ↦ F s x) (Icc a b) t) ≤
        ENNReal.ofReal |M j w.length| :=
      (hM j w.length t ht).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
    have h2 := Analysis.abs_iterPartial_le_of_cnorm_le (abs_nonneg _) h1 w le_rfl x
    refine h2.trans ?_
    have hmem : j ∈ Finset.range (j + w.length + 1) := Finset.mem_range.mpr (by omega)
    have h3 := Finset.single_le_sum (f := fun j' ↦ |M j' (j + w.length - j')|)
        (fun _ _ ↦ abs_nonneg _) hmem
    simp only [Nat.add_sub_cancel_left] at h3
    exact h3
  | succ k ih =>
    intro tail j w t ht x
    obtain ⟨m, hm⟩ : ∃ m : Fin k → ℝ × R2, m = fun l ↦
        (tail l.succ).elim ((1 : ℝ), (0 : R2)) (fun i ↦
          ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))) :=
      ⟨_, rfl⟩
    obtain ⟨H, hHdef⟩ : ∃ H : ℝ × R2 → ℝ, H = fun p ↦
        iteratedFDerivWithin ℝ k (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) p m :=
      ⟨_, rfl⟩
    have hG :
        ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ k (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ))
        (Icc a b ×ˢ univ) :=
      fun p hp ↦ (hF p hp).iteratedFDerivWithin_right (m := ∞) hU (by norm_cast) hp
    have hH : ContDiffOn ℝ ∞ H (Icc a b ×ˢ univ) := by
      rw [hHdef]
      exact (ContinuousMultilinearMap.apply ℝ
          (fun _ : Fin k ↦ ℝ × R2) ℝ m).contDiff.comp_contDiffOn hG
    have hpeel : ∀ s ∈ Icc a b, ∀ y : R2,
        iteratedFDerivWithin ℝ (k + 1) (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) (s, y)
            (fun l ↦ (tail l).elim ((1 : ℝ), (0 : R2)) (fun i ↦
              ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))) =
          fderivWithin ℝ H (Icc a b ×ˢ univ) (s, y) ((tail 0).elim ((1 : ℝ), (0 : R2)) (fun i ↦
            ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))) := by
      intro s hs y
      rw [iteratedFDerivWithin_succ_apply_left, hHdef, hm,
          iteratedFDerivWithin_eq_zero_of_flat_aux_eval_cmm _ _ (s, y)
        (hG.differentiableOn (by simp) (s, y) ⟨hs, mem_univ _⟩) (hU _ ⟨hs, mem_univ _⟩)]
      rfl
    have ihH : ∀ (j' : ℕ) (w' : List (Fin 2)), ∀ x' : R2,
        |iteratedPartialDeriv w' (fun y ↦
            iteratedDerivWithin j' (fun s ↦ H (s, y)) (Icc a b) t) x'| ≤
          ∑ i ∈ Finset.range (j' + w'.length + k + 1), |M i (j' + w'.length + k - i)| := by
      intro j' w' x'
      have h := ih (fun l ↦ tail l.succ) j' w' t ht x'
      rw [hHdef, hm]
      exact h
    cases h0 : tail 0 with
    | none =>
      have hfun : (fun y ↦ iteratedDerivWithin j (fun s ↦
            iteratedFDerivWithin ℝ (k + 1) (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) (s, y)
              (fun l ↦ (tail l).elim ((1 : ℝ), (0 : R2)) (fun i ↦
                ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))))) (Icc a b) t) =
          fun y ↦ iteratedDerivWithin (j + 1) (fun s ↦ H (s, y)) (Icc a b) t := by
        funext y
        rw [iteratedDerivWithin_succ']
        apply iteratedDerivWithin_congr (fun s hs ↦ ?_) ht
        change _ = derivWithin (fun s ↦ H (s, y)) (Icc a b) s
        rw [hpeel s hs y, h0]
        exact (fderivWithin_prod_fst_eq_derivWithin a b hab H hH s hs y).2
      rw [hfun]
      have h := ihH (j + 1) w x
      have e1 : j + 1 + w.length + k = j + w.length + (k + 1) := by omega
      rw [e1] at h
      exact h
    | some i =>
      have hfun : (fun y ↦ iteratedDerivWithin j (fun s ↦
            iteratedFDerivWithin ℝ (k + 1) (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) (s, y)
              (fun l ↦ (tail l).elim ((1 : ℝ), (0 : R2)) (fun i ↦
                ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))))) (Icc a b) t) =
          ∂[i] (fun y ↦ iteratedDerivWithin j (fun s ↦ H (s, y)) (Icc a b) t) := by
        funext y
        rw [← norm_iteratedFDerivWithin_le_of_mixed_aux_comm a b hab H hH i j t ht y]
        apply iteratedDerivWithin_congr (fun s hs ↦ ?_) ht
        show _ = ∂[i] (fun y' ↦ H (s, y')) y
        rw [hpeel s hs y, h0]
        exact iteratedFDerivWithin_eq_zero_of_flat_aux_slice_x a b H hH s hs y
            (EuclideanSpace.single i (1 : ℝ))
      rw [hfun]
      have happ : iteratedPartialDeriv w
          (∂[i] (fun y ↦ iteratedDerivWithin j (fun s ↦ H (s, y)) (Icc a b) t)) =
          iteratedPartialDeriv (w ++ [i]) (fun y ↦
            iteratedDerivWithin j (fun s ↦ H (s, y)) (Icc a b) t) := by
        rw [Analysis.iterPartial_append]; rfl
      rw [happ]
      have h := ihH j (w ++ [i]) x
      have e1 : j + (w ++ [i]).length + k = j + w.length + (k + 1) := by simp; omega
      rw [e1] at h
      exact h

/-- A coordinate of a point of `ℝ × ℝ^2`, the time or one space coordinate, is at most its norm. -/
private theorem norm_iteratedFDerivWithin_le_of_mixed_aux_coord (v : ℝ × R2) (o : Option (Fin 2)) :
    |o.elim v.1 (fun i ↦ v.2 i)| ≤ ‖v‖ := by
  cases o with
  | none =>
    change |v.1| ≤ ‖v‖
    rw [← Real.norm_eq_abs]; exact norm_fst_le v
  | some i =>
    change |v.2 i| ≤ ‖v‖
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le v.2 i).trans (norm_snd_le v)

/-- The `n`-th derivative of `(t, x) ↦ F t x` on `[a, b] × ℝ^2` is at most
`3^n Σ_{j ≤ n} |M j (n - j)|` in norm when the `j`-th time derivatives have `C^k` norm in space at
most `M j k`. -/
theorem norm_iteratedFDerivWithin_le_of_mixed (a b : ℝ) (hab : a < b) (F : ℝ → R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ)) (M : ℕ → ℕ → ℝ)
    (hM : ∀ (j k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j (fun s ↦ F s x) (Icc a b) t) ≤
        ENNReal.ofReal (M j k))
    (n : ℕ) :
    ∀ z ∈ Icc a b ×ˢ (univ : Set R2),
      ‖iteratedFDerivWithin ℝ n (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) z‖ ≤
        3 ^ n * ∑ j ∈ Finset.range (n + 1), |M j (n - j)| := by
  intro z hz
  have hS0 : 0 ≤ ∑ j ∈ Finset.range (n + 1), |M j (n - j)| :=
    Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hbasis : ∀ r : Fin n → Option (Fin 2),
      |iteratedFDerivWithin ℝ n (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) z
        (fun l ↦ (r l).elim ((1 : ℝ), (0 : R2)) (fun i ↦
          ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))))| ≤
        ∑ j ∈ Finset.range (n + 1), |M j (n - j)| := by
    intro r
    have h := norm_iteratedFDerivWithin_le_of_mixed_aux_main a b hab F hF M hM n r 0 [] z.1 hz.1 z.2
    simpa only [iteratedPartialDeriv_word, iteratedDerivWithin_zero, List.length_nil, add_zero,
        zero_add, Prod.mk.eta] using h
  have hv : v = fun l ↦ ∑ o : Option (Fin 2), ((fun l o ↦ o.elim (v l).1 (fun i ↦ (v l).2 i)) l o) •
      (o.elim ((1 : ℝ), (0 : R2)) (fun i ↦ ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))) := by
    funext l
    exact iteratedFDerivWithin_eq_zero_of_flat_aux_decomp (v l)
  have hexp : iteratedFDerivWithin ℝ n (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) z v =
      ∑ r : Fin n → Option (Fin 2),
        iteratedFDerivWithin ℝ n (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) z
        (fun l ↦ ((fun l o ↦ o.elim (v l).1 (fun i ↦ (v l).2 i)) l (r l)) •
          ((r l).elim ((1 : ℝ), (0 : R2)) (fun i ↦
            ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))))) := by
    conv_lhs => rw [hv]
    rw [ContinuousMultilinearMap.map_sum]
  rw [hexp]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ r : Fin n → Option (Fin 2),
      ‖iteratedFDerivWithin ℝ n (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) z
        (fun l ↦ ((fun l o ↦ o.elim (v l).1 (fun i ↦ (v l).2 i)) l (r l)) •
          ((r l).elim ((1 : ℝ), (0 : R2)) (fun i ↦ ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))))‖ ≤
        (∑ j ∈ Finset.range (n + 1), |M j (n - j)|) * ∏ l, ‖v l‖ := by
    intro r
    rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, Real.norm_eq_abs,
        Finset.abs_prod, mul_comm]
    refine mul_le_mul (hbasis r) (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
      (fun l _ ↦ norm_iteratedFDerivWithin_le_of_mixed_aux_coord (v l) (r l))) (Finset.prod_nonneg
        fun _ _ ↦ abs_nonneg _) hS0
  refine (Finset.sum_le_sum (fun r _ ↦ hterm r)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin n → Option (Fin 2)) : ℝ) = 3 ^ n := by norm_num
  exact le_of_eq (by rw [hcard]; ring)

/-- If `f` is differentiable on an open set containing `tsupport g` and `g` is differentiable, then
`f * g` is differentiable everywhere and obeys the product rule. -/
theorem fderiv_mul_of_tsupport_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E}
    (hU : IsOpen U) (f g : E → ℝ) (hf : DifferentiableOn ℝ f U) (hg : Differentiable ℝ g)
    (hgs : tsupport g ⊆ U) (z v : E) :
    DifferentiableAt ℝ (fun w ↦ f w * g w) z ∧
      fderiv ℝ (fun w ↦ f w * g w) z v = fderiv ℝ f z v * g z + f z * fderiv ℝ g z v := by
  by_cases hz : z ∈ U
  · have hfd : DifferentiableAt ℝ f z := hf.differentiableAt (hU.mem_nhds hz)
    refine ⟨hfd.mul (hg z), ?_⟩
    rw [fderiv_fun_mul hfd (hg z)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  · have hz' : z ∉ tsupport g := fun h ↦ hz (hgs h)
    have h0 : g =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz'
    have h1 : (fun w ↦ f w * g w) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [h0] with w hw
      simp [hw]
    refine ⟨(h1.differentiableAt_iff).2 (differentiableAt_const _), ?_⟩
    rw [h1.fderiv_eq, fderiv_of_notMem_tsupport ℝ hz', image_eq_zero_of_notMem_tsupport hz']
    simp

/-- An `L²` bound for a function that is bounded by `M` and vanishes outside `closedBall 0 ρ`. -/
theorem eLpNorm_two_le_of_norm_le {n : ℕ} {E' : Type*} [NormedAddCommGroup E']
    (g : EuclideanSpace ℝ (Fin n) → E')
    (M ρ : ℝ) (hM : 0 ≤ M) (hb : ∀ x, ‖g x‖ ≤ M)
    (hρ : ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ → g x = 0)
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm g 2 volume ≤
      ENNReal.ofReal (M * (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)).toReal ^
        (1 / (2 : ℝ))) := by
  have hpt : ∀ x, ‖g x‖ ≤ ‖(closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ).indicator
      (fun _ ↦ M) x‖ := by
    intro x
    by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ
    · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg hM]; exact hb x
    · rw [hρ x hx, norm_zero]; exact norm_nonneg _
  refine (eLpNorm_mono hg hpt).trans ?_
  rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet
      (by norm_num) (by norm_num)]
  have hv : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) =
      ENNReal.ofReal (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)).toReal :=
    (ENNReal.ofReal_toReal (measure_closedBall_lt_top).ne).symm
  rw [hv, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ENNReal.toReal_ofNat,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg hM, ← ENNReal.ofReal_mul hM]

/-- A bounded planar function that vanishes outside the ball of radius `ρ` has `L²` norm at most
its bound times the square root of the ball's area. -/
theorem eLpNorm_two_le_of_vanish_outside {E' : Type*} [NormedAddCommGroup E']
    (g : R2 → E') (M ρ : ℝ)
    (hM : 0 ≤ M) (hb : ∀ x, ‖g x‖ ≤ M) (hρ : ∀ x : R2, ρ ≤ ‖x‖ → g x = 0)
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm g 2 volume ≤ ENNReal.ofReal
      (M * (volume (Metric.closedBall (0 : R2) ρ)).toReal ^ (1 / (2 : ℝ))) :=
  eLpNorm_two_le_of_norm_le g M ρ hM hb (fun x hx ↦ hρ x (by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le)) hg

end BoussinesqBlowup.Kit
