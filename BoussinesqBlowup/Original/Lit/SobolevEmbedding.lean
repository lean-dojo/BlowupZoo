/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Hypotheses
import PDE.FDeriv.PartialDeriv.Norm
import PDE.FDeriv.PartialDeriv.Support.Iterated
import PDE.Spaces.Sobolev.Inequalities.PlanarEmbedding.SmoothCompact
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Sobolev embedding in the plane

Proves the field `sobolevEmbedding` of `PotentialTheoryR2`: for `0 < α < 1` and every `k` there is
`C` with `cHolderNorm k α f ≤ C ‖f‖_{H^(k+2)}` for smooth compactly supported `f`. The Hölder
estimate for one function and two derivatives is LeanPDE's
`SobolevSpace.smoothCompact_orderTwo_holder`, proved with the Fourier transform. We apply it to
each iterated partial of order at most `k` and compare the `W^{2,2}` graph norm with `sobolevNorm`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, [doi:10.1090/gsm/019](https://doi.org/10.1090/gsm/019).
  Section 5.6, Sobolev Inequalities.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, Berlin, 2001,
  [doi:10.1007/978-3-642-61798-0](https://doi.org/10.1007/978-3-642-61798-0). Chapter 7, Sobolev
  Spaces.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal FourierTransform LineDeriv

namespace BoussinesqBlowup.Lit

open PDE

/-- The `j`-th derivative of a partial `∂ᵢ g` is bounded by the `(j + 1)`-th derivative of `g`. -/
private theorem norm_iteratedFDeriv_pd_le (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (i : Fin 2) (j : ℕ)
    (x : R2) :
    ‖iteratedFDeriv ℝ j (pd i g) x‖ ≤ ‖iteratedFDeriv ℝ (j + 1) g x‖ := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ g) := (contDiff_infty_iff_fderiv.mp hg).2
  have h1 : ‖iteratedFDeriv ℝ j (fun y : R2 ↦ (fderiv ℝ g y) (e i)) x‖
      ≤ ‖e i‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ g) x‖ :=
    norm_iteratedFDeriv_clm_apply_const (hfd.contDiffAt) (by exact_mod_cast le_top)
  have he : ‖e i‖ = 1 := by
    simp [e]
  rw [he, one_mul, norm_iteratedFDeriv_fderiv] at h1
  exact h1

/-- The `L^2` norm of the `j`-th derivative of `∂^w g` is at most that of the `(j + |w|)`-th
derivative of `g`. -/
private theorem sobolevSeminorm_iterPartial_le (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (w : List (Fin 2)) (j : ℕ) :
    sobolevSeminorm j (iteratedPartialDeriv w g) ≤ sobolevSeminorm (j + w.length) g := by
  induction w generalizing j with
  | nil =>
    change sobolevSeminorm j g ≤ sobolevSeminorm (j + 0) g
    simp
  | cons i w ih =>
    have hh : ContDiff ℝ ∞ (iteratedPartialDeriv w g) := contDiff_top_iteratedPartialDeriv hg w
    have h1 : sobolevSeminorm j (pd i (iteratedPartialDeriv w g))
        ≤ sobolevSeminorm (j + 1) (iteratedPartialDeriv w g) := by
      unfold sobolevSeminorm
      refine eLpNorm_mono ?_ fun x ↦ norm_iteratedFDeriv_pd_le _ hh i j x
      exact ((contDiff_top_iteratedPartialDeriv hg (i :: w)).continuous_iteratedFDeriv
        (by exact_mod_cast le_top)).aestronglyMeasurable
    have hlen : j + (i :: w).length = (j + 1) + w.length := by grind
    rw [show iteratedPartialDeriv (i :: w) g = pd i (iteratedPartialDeriv w g) from rfl, hlen]
    exact h1.trans (ih (j + 1))

/-- The `H^2` norm of an iterated partial `∂^w g` with `|w| ≤ k` is at most the `H^(k+2)` norm of
`g`. -/
private theorem sobolevNorm_iterPartial_le (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (w : List (Fin 2))
    (k : ℕ)
    (hw : w.length ≤ k) : sobolevNorm 2 (iteratedPartialDeriv w g) ≤ sobolevNorm (k + 2) g := by
  unfold sobolevNorm
  calc ∑ j ∈ Finset.range (2 + 1), sobolevSeminorm j (iteratedPartialDeriv w g)
      ≤ ∑ j ∈ Finset.range (2 + 1), sobolevSeminorm (w.length + j) g := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [add_comm]
        exact sobolevSeminorm_iterPartial_le g hg w j
    _ = ∑ j ∈ Finset.Ico w.length (w.length + (2 + 1)), sobolevSeminorm j g := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    _ ≤ ∑ j ∈ Finset.range (k + 2 + 1), sobolevSeminorm j g := by
        apply Finset.sum_le_sum_of_subset
        intro j hj
        simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
        omega

/-- The `L^2` norm of each derivative of a smooth compactly supported function is finite. -/
private theorem sobolevSeminorm_lt_top (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (j : ℕ) :
    sobolevSeminorm j g < ⊤ := by
  unfold sobolevSeminorm
  have hcont : Continuous (iteratedFDeriv ℝ j g) :=
    hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  exact (hcont.memLp_of_hasCompactSupport (hc.iteratedFDeriv j)).eLpNorm_lt_top

/-- The square of the `L^2` norm of the `j`-th derivative as a real integral,
`∫ |D^j g x|^2 dx`. -/
private theorem toReal_sobolevSeminorm_sq (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (j : ℕ) :
    (sobolevSeminorm j g).toReal ^ 2 = ∫ x, ‖iteratedFDeriv ℝ j g x‖ ^ 2 := by
  have hcont : Continuous (iteratedFDeriv ℝ j g) :=
    hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hmem : MemLp (iteratedFDeriv ℝ j g) 2 volume :=
    hcont.memLp_of_hasCompactSupport (hc.iteratedFDeriv j)
  unfold sobolevSeminorm
  rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hI : 0 ≤ ∫ x, ‖iteratedFDeriv ℝ j g x‖ ^ 2 := integral_nonneg fun x ↦ by positivity
  rw [ENNReal.toReal_ofReal (by positivity), show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt hI]

/-- The `H^2` norm as a real number is the sum of the `L^2` norms of the derivatives of order zero,
one and two. -/
private theorem toReal_sobolevNorm_two (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    (sobolevNorm 2 g).toReal = (sobolevSeminorm 0 g).toReal + (sobolevSeminorm 1 g).toReal
      + (sobolevSeminorm 2 g).toReal := by
  unfold sobolevNorm
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 := (sobolevSeminorm_lt_top g hg hc 0).ne
  have h1 := (sobolevSeminorm_lt_top g hg hc 1).ne
  have h2 := (sobolevSeminorm_lt_top g hg hc 2).ne
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h0, h1⟩) h2, ENNReal.toReal_add h0 h1]

/-- The Sobolev embedding `H^(k+2) ⊂ C^(k,α)` in the plane for `0 < α < 1`, on smooth compactly
supported functions, with a constant depending on `k` and `α`. -/
theorem sobolevEmbedding : ∀ k : ℕ, ∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ≥0,
    ∀ f : R2 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      cHolderNorm k α f ≤ C * sobolevNorm (k + 2) f := by
  intro k α h0 h1
  have hE : ∀ (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (r c : ℝ), 0 ≤ c →
      r ≤ c * ‖SobolevSpace.GraphSpace.mkWkpSpaceOnOfContDiff (n := 2) (k := 2) (p := 2)
        (Ω := univ) g hg hc‖ → ENNReal.ofReal r ≤ ENNReal.ofReal (2 * c) * sobolevNorm 2 g := by
    intro g hg hc r c hc0 hr
    have hs : ∀ (w : List (Fin 2)) (j : ℕ), w.length = j →
        ∫ x, iteratedPartialDeriv w g x ^ 2 ≤ (sobolevSeminorm j g).toReal ^ 2 := by
      rintro w _ rfl
      have hmem : MemLp (iteratedFDeriv ℝ w.length g) 2 volume :=
        (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).memLp_of_hasCompactSupport
          (hc.iteratedFDeriv _)
      rw [toReal_sobolevSeminorm_sq g hg hc]
      refine integral_mono_of_nonneg (.of_forall fun x ↦ sq_nonneg _)
        ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem)
        (.of_forall fun x ↦ ?_)
      have h := norm_iteratedPartialDeriv_le_norm_iteratedFDeriv w
        (hg.contDiffAt.of_le (by exact_mod_cast le_top) : ContDiffAt ℝ w.length g x)
      simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h 2
    have hN0 : 0 ≤ (sobolevSeminorm 0 g).toReal := ENNReal.toReal_nonneg
    have hN1 : 0 ≤ (sobolevSeminorm 1 g).toReal := ENNReal.toReal_nonneg
    have hN2 : 0 ≤ (sobolevSeminorm 2 g).toReal := ENNReal.toReal_nonneg
    have hfin : sobolevNorm 2 g ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun j _ ↦ (sobolevSeminorm_lt_top g hg hc j).ne
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (hr.trans ?_)
    rw [toReal_sobolevNorm_two g hg hc, mul_comm 2 c, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [SobolevSpace.smoothCompact_orderTwo_norm_sq g hg hc]
    have e0 : ∫ x, g x ^ 2 ≤ (sobolevSeminorm 0 g).toReal ^ 2 := hs [] 0 rfl
    nlinarith [hs [0] 1 rfl, hs [1] 1 rfl, hs [0, 0] 2 rfl, hs [0, 1] 2 rfl, hs [1, 1] 2 rfl,
      mul_nonneg hN0 hN1, mul_nonneg hN1 hN2, mul_nonneg hN0 hN2]
  refine ⟨(2 * (3 / (2 * √π))).toNNReal +
    (2 * (3 / π * √(∫ ξ : R2, PDE.Analysis.Fourier.orderTwoHolderKernel α ξ ^ 2))).toNNReal,
    fun f hf hcf ↦ ?_⟩
  rw [ENNReal.coe_add, add_mul]
  unfold cHolderNorm cHolderNormOn Analysis.cnormOn holderSeminormOn
  refine add_le_add (iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun x ↦ iSup_le fun _ ↦ ?_)
    (iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun x ↦ iSup_le fun _ ↦ iSup_le fun y ↦
      iSup_le fun _ ↦ iSup_le fun hxy ↦ ?_)
  · refine le_trans ?_ (mul_le_mul_right (sobolevNorm_iterPartial_le f hf w k hw) _)
    rw [← eNorm_eq_nnNorm, Real.eNorm_eq_ofReal_abs]
    exact hE _ (contDiff_top_iteratedPartialDeriv hf w)
        (HasCompactSupport.iteratedPartialDeriv hcf w) _ _
      (by positivity) (SobolevSpace.smoothCompact_orderTwo_pointwise _ _ _ x)
  · refine le_trans ?_ (mul_le_mul_right (sobolevNorm_iterPartial_le f hf w k hw.le) _)
    have hd : 0 < ‖x - y‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy)) α
    rw [← eNorm_eq_nnNorm, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_div_of_pos hd]
    exact hE _ (contDiff_top_iteratedPartialDeriv hf w)
        (HasCompactSupport.iteratedPartialDeriv hcf w) _ _
      (by positivity)
      ((div_le_iff₀ hd).2 (SobolevSpace.smoothCompact_orderTwo_holder α h0 h1 _ _ _ x y))

end BoussinesqBlowup.Lit
