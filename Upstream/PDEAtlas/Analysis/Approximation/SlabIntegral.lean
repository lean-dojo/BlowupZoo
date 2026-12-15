module

public import PDE.Analysis.Approximation.LagrangeBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Point values from a polynomial time integral

## Motivation
Can an integral bound on a polynomial pay for its value at a prescribed time?

## The idea
Select a minimum of the modulus in each of several separated intervals. The integral pays
for each minimum and the separation bounds every denominator in Lagrange interpolation.

## Main results
* `abs_eval_le_of_slab_integral` (all): a bound uniform in the evaluation point.
* `exists_slab_inverse_bound` (all): positive length alone gives a common constant.

## Relations
Uses `Lagrange.eq_interpolate` and `abs_sum_mul_le`; the corrected Poisson rows use it.

## What stays open
The bound makes no assertion about functions that are only polynomial almost everywhere.
-/

public section

open MeasureTheory Set Polynomial intervalIntegral

namespace PDE.Analysis.Approximation

/-- A finite-degree polynomial cannot have a large value on a slab at negligible integral
cost. The auxiliary intervals give separated interpolation points at minima of its modulus. -/
theorem abs_eval_le_of_slab_integral {n : ℕ} (p : ℝ[X]) (hp : p.degree < n)
    {a b step gap : ℝ} (hstep : 0 < step) (hgap : 0 < gap)
    (left right : Fin n → ℝ) (hleft : ∀ i, a ≤ left i) (hright : ∀ i, right i ≤ b)
    (hwidth : ∀ i, step ≤ right i - left i)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ Icc (left i) (right i), ∀ y ∈ Icc (left j) (right j),
      gap ≤ |x - y|) {u : ℝ} (hu : u ∈ Icc a b) :
    |p.eval u| ≤ n * ((b - a) / gap) ^ (n - 1) * ((∫ s in a..b, |p.eval s|) / step) := by
  classical
  have hcont : Continuous fun s ↦ |p.eval s| := p.continuous.abs
  have hends (i) : left i ≤ right i := by linarith [hwidth i]
  choose v hv hm using fun i ↦ isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (hends i))
    (hcont.continuousOn (s := Icc (left i) (right i)))
  have hI : 0 ≤ ∫ s in a..b, |p.eval s| :=
    integral_nonneg (hu.1.trans hu.2) fun _ _ ↦ abs_nonneg _
  have hvB (i) : |p.eval (v i)| ≤ (∫ s in a..b, |p.eval s|) / step := by
    apply (le_div_iff₀ hstep).2
    calc |p.eval (v i)| * step ≤ |p.eval (v i)| * (right i - left i) := by
           gcongr; exact hwidth i
         _ = ∫ s in left i..right i, |p.eval (v i)| := by simp [mul_comm]
         _ ≤ ∫ s in left i..right i, |p.eval s| := integral_mono_on (hends i)
           (continuous_const.intervalIntegrable ..) (hcont.intervalIntegrable ..)
           (isMinOn_iff.mp (hm i))
         _ ≤ _ := integral_mono_interval (hleft i) (hends i) (hright i)
           (.of_forall fun s ↦ abs_nonneg (p.eval s)) (hcont.intervalIntegrable ..)
  have hdist (i j) (hij : i ≠ j) := hsep i j hij (v i) (hv i) (v j) (hv j)
  have hinj : Function.Injective v := by
    intro i j h
    by_contra hij
    have hb := hdist i j hij
    rw [h, sub_self, abs_zero] at hb
    exact (not_le_of_gt hgap) hb
  have hcard (i : Fin n) : |(Lagrange.basis Finset.univ v i).eval u| ≤
      ((b - a) / gap) ^ (n - 1) := by
    rw [Lagrange.basis, eval_prod, Finset.abs_prod]
    calc _ ≤ ∏ _j ∈ Finset.univ.erase i, ((b - a) / gap) := by
           apply Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
           intro j hj
           have hd := hdist i j (Finset.ne_of_mem_erase hj).symm
           have hv' := hv j
           have hn : |u - v j| ≤ b - a := abs_le.mpr ⟨by linarith [hu.1,hright j,hv'.2],
             by linarith [hu.2,hleft j,hv'.1]⟩
           simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, abs_mul, abs_inv]
           rw [div_eq_inv_mul]
           exact mul_le_mul (inv_anti₀ hgap hd) hn (abs_nonneg _) (inv_nonneg.mpr hgap.le)
         _ = _ := by simp [div_pow]
  have heval := congrArg (Polynomial.eval u) (Lagrange.eq_interpolate (s := Finset.univ)
    (f := p) hinj.injOn (by simpa using hp))
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] at heval
  rw [heval]
  calc _ ≤ (∑ i, |(Lagrange.basis Finset.univ v i).eval u|) * _ := by
         simpa only [mul_comm (p.eval _) _] using
           abs_sum_mul_le Finset.univ (fun i ↦ (Lagrange.basis Finset.univ v i).eval u)
             (fun i ↦ p.eval (v i)) (fun i _ ↦ hvB i)
       _ ≤ _ := by
         apply mul_le_mul_of_nonneg_right _ (div_nonneg hI hstep.le)
         simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hcard i)

/-- Every interval of positive length has one inverse bound for all polynomials of fixed
degree and every evaluation point. Use alternating subintervals of equal length. -/
theorem exists_slab_inverse_bound (n : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ K ≥ (0 : ℝ), ∀ p : ℝ[X], p.degree < n → ∀ u ∈ Icc a b,
      |p.eval u| ≤ K * ∫ s in a..b, |p.eval s| := by
  let h := (b - a) / (2 * (n : ℝ) + 1)
  have hh : 0 < h := div_pos (sub_pos.mpr hab) (by positivity)
  have hlen : (2 * (n : ℝ) + 1) * h = b - a := by
    dsimp [h]; field_simp
  let l := fun i : Fin n ↦ a + (2 * (i : ℝ) + 1) * h
  let r := fun i : Fin n ↦ l i + h
  have hl (i) : a ≤ l i := by exact le_add_of_nonneg_right (by positivity)
  have hr (i) : r i ≤ b := by
    have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    dsimp [r, l]; nlinarith [mul_nonneg (sub_nonneg.mpr hi) hh.le]
  have hd (i j : Fin n) (hij : i < j) : r i + h ≤ l j := by
    have hbar : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
    dsimp [r, l]; nlinarith [mul_nonneg (sub_nonneg.mpr hbar) hh.le]
  refine ⟨n * ((b - a) / h) ^ (n - 1) / h, by positivity, fun p hp u hu ↦ ?_⟩
  have hbound := abs_eval_le_of_slab_integral p hp hh hh l r hl hr
    (fun i ↦ by simp [r]) (fun i j hij x hx y hy ↦ ?_) hu
  · exact hbound.trans_eq (by ring)
  · rcases lt_or_gt_of_ne hij with h | h
    · exact (le_abs_self (y - x)).trans_eq (abs_sub_comm y x) |>.trans' (by
        linarith [hd i j h, hx.2, hy.1])
    · exact (le_abs_self (x - y)).trans' (by linarith [hd j i h, hx.1, hy.2])

end PDE.Analysis.Approximation
