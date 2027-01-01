/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Trim

/-!
# A compact Gevrey cutoff, the periodic slope profile and the canvas of masks

This module constructs the explicit cutoff functions used by one insertion step of the fiber
construction, with quantitative Gevrey-2 bounds in the sense of `Bound` (weights `rⁿ/(n!)²`).

Let `J(x) = exp(-1/x)` for `x > 0` and `J(x) = 0` otherwise (Mathlib's `expNegInvGlue`). The
functions `J_k(x) = x⁻ᵏ J(x)` satisfy `J_k' = J_{k+2} - k J_{k+1}` and `|J_k| ≤ k!`, hence
`|J_k⁽ⁿ⁾| ≤ 2ⁿ (k+2n)!`, and with `(2n)! ≤ 4ⁿ (n!)²` this gives `‖J‖ ≤ 2` at radius `1/16`.
The bump `φ(x) = e² J(1+x) J(1-x)` is supported in `[-1,1]`, takes values in `[0,1]`, equals `1`
at `0` and has Gevrey size at most `C_b = 4e²` at radius `1/16`. Its rescaling `φ(x/h)` and the
periodization `w(z) = φ((z - round z)/h)` have the same size at radius `h/16` (for the
periodization, when `h ≤ 1/4`).

From `w` two things are built. In the new angle, the slope `(w - w̄)/(1 - w̄)`, with `w̄` the
period mean, has mean zero, lies in `[-4h, 1]` and equals `1` at `0`; its two successive mean-zero
primitives give the profile pair `ψ, Ψ`. In the old variables, the product of `φ(y₁/h) φ(y₂/h)`
with one copy of `w` per old angle is a mask supported in the `h`-neighbourhood of the period set.

## Main definitions

* `Bump.bump`, `Bump.cost`: the bump `φ` and the constant `C_b = 4e²`.
* `Bump.narrow`, `Bump.wrap`: the rescaled bump `φ(x/h)` and its 1-periodic version `w`.
* `Bump.average`, `Bump.gain`, `Bump.pulse`: the period mean `w̄`, the factor `1/(1 - w̄)` and the
  time-independent field `w/(1 - w̄)` in the new angle.
* `patchSet`: the closed `h`-neighbourhood of a period set `Γ`.
* `Canvas`: the data carried along the tower of angles (origin a period, closed patches, compact
  footprints, a Gevrey mask at every width `h ≤ 1/4`).
* `Suit`: the numerical side conditions on the parameters of one insertion.

## Main results

* `Bump.estimates`, `Bump.bound`, `Bump.price`: the derivative bounds for `J_k`, and the Gevrey
  bounds `‖J‖ ≤ 2` and `‖φ‖ ≤ C_b` at radius `1/16`.
* `Bump.profile`: existence of the profile pair `ψ, Ψ` with `-L ≤ ∂_z ψ ≤ 1`, `∂_z ψ = 1` on the
  axis, and common Gevrey bound `8 C_b`.
* `Canvas.base`, `Canvas.more`: the canvas of the physical plane, and its extension by one angle.
* `Canvas.sprout`: from a canvas and a suitable set of parameters, the mask and profile making
  up a `Sprout`, the input of one insertion.

This formalizes the companion subsection "A compact cutoff and an almost nonnegative slope"
(page 43), where the width `h` is called `b₀` and the number of old angles `d₀`.
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Bump
open Polynomial
/-- The functions `J_k(x) = x⁻ᵏ J(x)`, where `J(x) = exp(-1/x)` for `x > 0` and `J(x) = 0` for
`x ≤ 0` (`expNegInvGlue`); in particular `J_k` vanishes on `x ≤ 0` and `J_0 = J`. -/
def jet (k : ℕ) (x : ℝ) := x⁻¹^k * expNegInvGlue x

/-- Each `J_k(x) = x⁻ᵏ J(x)` is `C^∞` on the real line. This is
`expNegInvGlue.contDiff_polynomial_eval_inv_mul` specialized to the polynomial `Xᵏ`. -/
lemma smooth (k : ℕ) : ContDiff ℝ ∞ (jet k) := by
  unfold jet
  simpa only [eval_pow,eval_X] using (expNegInvGlue.contDiff_polynomial_eval_inv_mul (n:=⊤)
    ((X:ℝ[X])^k))

/-- The derivative recursion `J_k' = J_{k+2} - k J_{k+1}` for `J_k(x) = x⁻ᵏ J(x)`. -/
lemma step (k : ℕ) :
    deriv (jet k) = jet (k+2) - (fun x => (k:ℝ) * jet (k+1) x) := by
  funext x
  have h := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul ((X:ℝ[X])^k) x).deriv
  simp only [eval_pow,eval_X,eval_mul,eval_sub,derivative_X_pow,eval_C] at h
  unfold jet
  rw [h,Pi.sub_apply]
  cases k <;> simp
  ring

/-- The sup bound `|J_k(x)| ≤ k!` for every real `x`, from `tᵏ/k! ≤ eᵗ` with `t = 1/x`. -/
lemma initial (k : ℕ) (x : ℝ) : |jet k x| ≤ k.factorial := by
  rcases le_or_gt x 0 with h|h
  · rw [jet,expNegInvGlue.zero_of_nonpos h,mul_zero,abs_zero]
    positivity
  rw [jet,abs_of_nonneg (mul_nonneg (by positivity) (expNegInvGlue.nonneg _))]
  have p := Real.pow_div_factorial_le_exp x⁻¹ (by positivity) k
  rw [expNegInvGlue,ite_eq_right_iff.mpr (fun hp => (h.not_ge hp).elim),Real.exp_neg,
    ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr
    ((div_le_iff₀ (by positivity)).mp p |>.trans (mul_comm _ _).le)

/-- The recursion for higher derivatives: `J_k⁽ⁿ⁺¹⁾(x) = J_{k+2}⁽ⁿ⁾(x) - k J_{k+1}⁽ⁿ⁾(x)` for all
`n`, `k` and real `x`. -/
lemma recur (n k : ℕ) (x : ℝ) :
    iteratedDeriv (n+1) (jet k) x = iteratedDeriv n (jet (k+2)) x -
      k * iteratedDeriv n (jet (k+1)) x := by
  have a := (contDiff_infty.mp (smooth (k+2)) n).contDiffAt (x:=x)
  have b := (contDiff_infty.mp (smooth (k+1)) n).contDiffAt (x:=x)
  rw [iteratedDeriv_succ',step,iteratedDeriv_sub a (contDiffAt_const.mul b),
    iteratedDeriv_const_mul _ b]

end Bump

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Bump

/-- The derivative bound `|J_k⁽ⁿ⁾(x)| ≤ 2ⁿ (k+2n)!` for all `n`, `k` and real `x`, where
`J_k(x) = x⁻ᵏ J(x)`; proved by induction on `n` from `|J_k| ≤ k!` and the recursion `recur`. -/
lemma estimates (n k : ℕ) (x : ℝ) :
    |iteratedDeriv n (jet k) x| ≤ 2^n * (k+2*n).factorial := by
  induction n generalizing k with
  | zero => simpa [iteratedDeriv_zero] using initial k x
  | succ n ih =>
    rw [recur]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,Nat.abs_cast]
    have h : k * (k+1+2*n).factorial ≤ (k+2+2*n).factorial := by
      rw [show k+2+2*n=k+1+2*n+1 by omega,Nat.factorial_succ]
      exact Nat.mul_le_mul_right _ (by omega)
    have h' : (k:ℝ) * (k+1+2*n).factorial ≤ (k+2+2*n).factorial := by exact_mod_cast h
    refine (add_le_add (ih (k+2)) (mul_le_mul_of_nonneg_left (ih (k+1))
      (by positivity))).trans ?_
    rw [mul_left_comm (k:ℝ),show k+2*(n+1)=k+2+2*n by omega,pow_succ]
    linarith only [mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ)≤2^n)]

/-- The factorial inequality `(2n)! ≤ 4ⁿ (n!)²`, from the bound `2²ⁿ` on the central binomial
coefficient. -/
lemma doubled (n : ℕ) :
    ((2*n).factorial : ℝ) ≤ 4^n * (n.factorial:ℝ)^2 := by
  have p := Nat.mul_le_mul_right n.factorial
    (Nat.mul_le_mul_right n.factorial (Nat.choose_le_two_pow (n+n) n))
  rw [Nat.add_choose_mul_factorial_mul_factorial,← two_mul,pow_mul,
    mul_assoc,← pow_two] at p
  norm_num at p
  exact_mod_cast p

/-- Every iterated derivative of `J = expNegInvGlue` satisfies `‖DⁿJ(x)‖ ≤ 8ⁿ (n!)²` at every
real `x`. -/
lemma deriv_estimate (x : ℝ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n expNegInvGlue x‖ ≤ 8^n * (n.factorial:ℝ)^2 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  have m := estimates n 0 x
  rw [Nat.zero_add,show jet 0 = expNegInvGlue by ext; simp [jet]] at m
  exact m.trans ((mul_le_mul_of_nonneg_left (doubled n) (by positivity)).trans (by
    rw [← mul_assoc,← mul_pow]
    norm_num))

/-- The function `J(x) = exp(-1/x)` (zero for `x ≤ 0`) has Gevrey-2 size at most `2` at radius
`1/16`: with the envelope `8ⁿ (n!)²` the weighted sums are dominated by `∑ (1/2)ⁿ = 2`. -/
theorem bound : Bound (1/16) 2 expNegInvGlue := by
  refine ⟨by norm_num,expNegInvGlue.contDiff,fun n => 8^n * (n.factorial:ℝ)^2,
    deriv_estimate,fun N => ?_⟩
  apply le_trans (b:=∑ n ∈ Finset.range N, (1:ℝ) * (1/2)^n)
  · apply Finset.sum_le_sum
    intro n _
    change Gevrey.weight _ n * _ ≤ _
    unfold Gevrey.weight
    rw [mul_left_comm,div_mul_cancel₀ _ (by positivity),← mul_pow]
    norm_num
  have p := half_sum 1
  simpa only [p.tsum_eq,mul_one] using p.summable.sum_le_tsum (Finset.range N)
    (fun n _ => by positivity)

end Bump

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

/-- A Gevrey bound is local and translation invariant: if `f` has Gevrey bound `A` at radius `r`
and every point `x` has a neighbourhood on which `g` coincides with some translate
`y ↦ f (a + y)` (the shift `a` may depend on `x`), then `g` has the same bound `A` at radius `r`. -/
lemma Bound.patch {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r A : ℝ} {f g : P → E}
    (h : Bound r A f) (j : ∀ x, ∃ a : P, g =ᶠ[𝓝 x] (fun y => f (a+y))) :
    Bound r A g := by
  obtain ⟨b,w,u⟩ := h.jets
  refine ⟨h.rad,contDiff_iff_contDiffAt.mpr ?_,b,?_,u⟩
  · intro x
    obtain ⟨a,k⟩ := j x
    exact (h.smooth.comp (contDiff_const.add contDiff_id)).contDiffAt.congr_of_eventuallyEq k
  intro x n
  obtain ⟨a,k⟩ := j x
  rw [(k.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_comp_add_left]
  exact w _ _

/-- A Gevrey bound of size `A` at radius `r` for `f` passes to every translate `y ↦ f (a + y)`. -/
lemma Bound.leftAdd {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r A : ℝ} {f : P → E}
    (h : Bound r A f) (a : P) : Bound r A (fun y => f (a+y)) :=
  h.patch (fun _ => ⟨a,EventuallyEq.rfl⟩)

namespace Bump
/-- The bump `φ(x) = e² J(1+x) J(1-x)`, with `J(x) = exp(-1/x)` for `x > 0` and zero otherwise.
It is supported in `[-1,1]`, takes values in `[0,1]` and is normalized by `φ(0) = 1`. -/
def bump (x : ℝ) := Real.exp 2 * (expNegInvGlue (1+x)*expNegInvGlue (1-x))
/-- The constant `C_b = 4e²` bounding the Gevrey size of the bump `φ` at radius `1/16`
(the factor `e²` of the normalization times the square of the bound `2` for `J`). -/
def cost := Real.exp 2 * (2*2)

/-- The bump `φ` has Gevrey-2 size at most `C_b = 4e²` (`cost`) at radius `1/16`. -/
lemma price : Bound (1/16) cost bump := by
  have j := bound.leftAdd 1
  have q := j.restrict (-(ContinuousLinearMap.id ℝ ℝ)) (show 0<(1/16:ℝ) by norm_num)
    (by rw [norm_neg,norm_id,mul_one])
  have m := (j.mul q).scale (Real.exp 2)
  rw [abs_of_pos (Real.exp_pos _)] at m
  exact m

/-- The bump vanishes outside the open unit interval: `φ(x) = 0` whenever `|x| ≥ 1`. -/
lemma edge {x : ℝ} (h : 1 ≤ |x|) : bump x = 0 := by
  rcases le_abs.mp h with j|j
  · simp [bump,expNegInvGlue.zero_of_nonpos (show 1-x≤0 by linarith)]
  simp [bump,expNegInvGlue.zero_of_nonpos (show 1+x≤0 by linarith)]

/-- The bump is nonnegative: `0 ≤ φ(x)` for every real `x`. -/
lemma nonneg (x : ℝ) : 0 ≤ bump x :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg
    (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))

/-- The bump is normalized at the origin: `φ(0) = 1`. -/
lemma zero : bump 0 = 1 := by
  norm_num [bump,expNegInvGlue,← Real.exp_add]

/-- The bump is at most one: `φ(x) ≤ 1` for every real `x`. -/
lemma le (x : ℝ) : bump x ≤ 1 := by
  rcases le_or_gt 1 |x| with k|k
  · rw [edge k]
    norm_num
  obtain ⟨a,b⟩ := abs_lt.mp k
  have i : 0<1+x := by linarith
  have j : 0<1-x := by linarith
  simp only [bump,expNegInvGlue,i.not_ge,j.not_ge,ite_false,← Real.exp_add,
    Real.exp_le_one_iff]
  field_simp
  nlinarith [sq_nonneg x]

end Bump

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Bump
variable {h : ℝ}

/-- The bump of width `h`: `narrow h x = φ(x/h)`, supported in `|x| ≤ h` when `h > 0`. -/
def narrow (h x : ℝ) := bump (x/h)
/-- The 1-periodic bump of width `h`: `wrap h x = φ((x - round x)/h)`, i.e. the bump of width `h`
evaluated at the signed distance from `x` to its nearest integer. This is `w` in the companion. -/
def wrap (h x : ℝ) := narrow h (x-round x)

/-- For `h > 0` the rescaled bump `x ↦ φ(x/h)` has Gevrey-2 size at most `C_b` at radius `h/16`. -/
lemma small (a : 0<h) : Bound (h/16) cost (narrow h) := by
  have q := price.restrict (h⁻¹ • ContinuousLinearMap.id ℝ ℝ) (show 0<h/16 by positivity)
    (by rw [norm_smul,norm_id,mul_one,Real.norm_eq_abs,abs_of_pos (by positivity)]
        exact le_of_eq (by field_simp))
  convert q using 1
  funext x
  simp [narrow,div_eq_mul_inv,mul_comm]

/-- For `h > 0`, the rescaled bump `φ(x/h)` vanishes whenever `|x| ≥ h`. -/
lemma end_narrow (a : 0<h) {x : ℝ} (i : h ≤ |x|) : narrow h x = 0 := by
  apply edge
  rw [abs_div,abs_of_pos a]
  exact (one_le_div a).mpr i

/-- For `0 < h ≤ 1/4` and an integer `n` with `|y - n| < 3/4`, the periodic bump at `y` equals the
single translate centred at `n`: `wrap h y = φ((y - n)/h)` (both vanish if `n` is not the nearest
integer). -/
lemma wrap_eq (a : 0<h) (b : h≤1/4) (y : ℝ) (n : ℤ) (k : |y-n|<3/4) :
    wrap h y = narrow h (y-n) := by
  unfold wrap
  by_cases l : round y = n
  · rw [l]
  have u : (1:ℝ) ≤ |(round y:ℝ)-n| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr l)
  have v := abs_sub_le (round y:ℝ) y n
  rw [abs_sub_comm _ y] at v
  rw [end_narrow a (by linarith : h ≤ |y-round y|),end_narrow a (by
    linarith [abs_sub_round y] : h ≤ |y-n|)]

/-- For `0 < h ≤ 1/4` the periodic bump `w = wrap h` is smooth and has Gevrey-2 size at most `C_b`
at radius `h/16`, because locally it is a translate of `φ(·/h)`. -/
lemma repeated (a : 0<h) (b : h≤1/4) : Bound (h/16) cost (wrap h) := by
  apply (small a).patch
  intro x
  refine ⟨-(round x:ℝ),?_⟩
  filter_upwards [(show Continuous (fun y : ℝ => |y-round x|) by fun_prop).continuousAt
    |>.eventually (gt_mem_nhds (show |x-round x|<3/4 by linarith [abs_sub_round x]))]
    with y hy
  rw [add_comm,← sub_eq_add_neg]
  exact wrap_eq a b y _ hy

/-- The periodic bump is invariant under integer translations: `wrap h (x + n) = wrap h x` for
every integer `n`. -/
lemma period (h x : ℝ) (n : ℤ) : wrap h (x+n) = wrap h x := by
  rw [wrap,round_add_intCast,Int.cast_add,add_sub_add_right_eq_sub]
  rfl

/-- The rescaled bump equals `1` at the origin: `narrow h 0 = 1` for every `h`. -/
lemma narrow_zero (h : ℝ) : narrow h 0 = 1 := by simp [narrow,zero]
/-- The periodic bump equals `1` at the origin: `wrap h 0 = 1` for every `h`. -/
lemma wrap_zero (h : ℝ) : wrap h 0 = 1 := by simp [wrap,narrow_zero]

/-- For `h > 0`, the rescaled bump is nonzero only inside the open interval: `φ(x/h) ≠ 0` implies
`|x| < h`. -/
lemma center (a : 0<h) {x : ℝ} (h' : narrow h x ≠ 0) : |x| < h :=
  lt_of_not_ge (fun y => h' (end_narrow a y))

end Bump

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Bump
open intervalIntegral
variable {h L : ℝ}
/-- The period mean `w̄ = ∫₀¹ wrap h x dx` of the periodic bump of width `h`. -/
def average (h : ℝ) := ∫ x in (0:ℝ)..1, wrap h x

/-- For `h > 0` the periodic bump vanishes in the middle of the period: `wrap h x = 0` for
`x ∈ [h, 1 - h]`. -/
lemma inner {x : ℝ} (a : 0<h) (b : x ∈ Icc h (1-h)) : wrap h x = 0 := by
  apply end_narrow a
  rcases le_or_gt (round x) 0 with k|k
  · have u : (round x:ℝ) ≤ 0 := by exact_mod_cast k
    exact le_abs.mpr (.inl (by linarith [b.1]))
  have u : 1 ≤ (round x:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ round x by omega)
  exact le_abs.mpr (.inr (by linarith [b.2]))

/-- The period mean of the periodic bump is nonnegative: `0 ≤ w̄`. -/
lemma mean_nn (h : ℝ) : 0≤average h :=
  integral_nonneg zero_le_one (fun _ _ => nonneg _)

/-- For `0 < h ≤ 1/4` the period mean of the periodic bump satisfies `w̄ ≤ 2h`: the bump is at
most `1` on `[0,h]` and `[1-h,1]` and vanishes in between. -/
lemma mean_small (a : 0<h) (b : h≤1/4) : average h ≤ 2*h := by
  have c := (repeated a b).smooth.continuous
  have j := fun x y => c.intervalIntegrable (μ:=volume) x y
  have i : ∀ x y : ℝ, x≤y → (∫ t in x..y, wrap h t) ≤ y-x := by
    intro x y p
    have k := integral_mono_on p (j x y) (continuous_const.intervalIntegrable x y)
      (g:=fun _ => (1:ℝ)) (fun _ _ => le _)
    rwa [intervalIntegral.integral_const,smul_eq_mul,mul_one] at k
  have w : (∫ t in h..(1-h), wrap h t) ≤ 0 := by
    have u := integral_mono_on (show h≤1-h by linarith) (j h (1-h))
      (continuous_const.intervalIntegrable _ _) (g:=fun _ => (0:ℝ))
      (fun _ k => (inner a k).le)
    simpa using u
  rw [average,← integral_add_adjacent_intervals (j 0 h) (j h 1),
    ← integral_add_adjacent_intervals (j h (1-h)) (j (1-h) 1)]
  linarith [i 0 h a.le,i (1-h) 1 (by linarith)]

/-- For `0 < h ≤ 1/4` the denominator of the slope is bounded below: `1/2 ≤ 1 - w̄`. -/
lemma denom (a : 0<h) (b : h≤1/4) : 1/2 ≤ 1-average h := by
  linarith [mean_small a b]

/-- The normalizing factor `1/(1 - w̄)` of the slope, where `w̄ = average h` is the period mean
of the periodic bump. -/
def gain (h : ℝ) := (1-average h)⁻¹

/-- For `0 < h ≤ 1/4` the normalizing factor satisfies `|1/(1 - w̄)| ≤ 2`. -/
lemma gain_bound (a : 0<h) (b : h≤1/4) : |gain h| ≤ 2 := by
  have y := denom a b
  have t : 0 < 1-average h := by linarith
  rw [gain,abs_of_pos (by positivity),inv_eq_one_div]
  exact (div_le_iff₀ t).mpr (by linarith)

/-- The range of the prescribed slope: for `0 < h ≤ 1/4` and `4h ≤ L ≤ 1`, the value
`(w(x) - w̄)/(1 - w̄)` (written as `gain h * wrap h x - gain h * average h`) satisfies
`Slope _ L`, that is `-L ≤ (w(x) - w̄)/(1 - w̄) ≤ 1` with `0 ≤ L ≤ 1`, for every real `x`. -/
lemma range_slope (a : 0<h) (b : h≤1/4) (v : 4*h ≤ L) (u : L ≤ 1) (x : ℝ) :
    Slope (gain h*wrap h x - gain h*average h) L := by
  have y := denom a b
  have t : 0 < 1-average h := by linarith
  rw [← mul_sub,gain,inv_mul_eq_div]
  refine ⟨by linarith,(le_div_iff₀ t).mpr ?_,(div_le_iff₀ t).mpr ?_,u⟩
  · have p : 0≤wrap h x := nonneg _
    nlinarith [mean_small a b,mul_le_mul_of_nonneg_left y (show 0≤L by linarith)]
  have p : wrap h x ≤ 1 := le _
  linarith

end Bump

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Bump
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T h L A B r : ℝ} {ht : 0<T} {Γ : Set P}

/-- The continuous linear map `ℝ → Line T` sending a real number `x` to the constant path
`t ↦ x` on `[0,T]`. -/
def line (T : ℝ) : Hom ℝ (Line T) := toSpanSingleton ℝ 1

/-- The path `line T x` takes the value `x` at every time `t ∈ [0,T]`. -/
lemma line_at (x : ℝ) (t : Time T) : line T x t = x := by
  change x * (1:ℝ) = x
  rw [mul_one]

/-- For `T > 0` a constant path has time derivative zero: `Rate ht (line T x) 0`. -/
lemma line_step (ht : 0<T) (x : ℝ) : Rate ht (line T x) 0 := by
  have q : line T x = ContinuousMap.const (Time T) x :=
    ContinuousMap.ext (line_at x)
  rw [q]
  exact Rate.const _ _

/-- The embedding of constants into paths on `[0,T]` has operator norm at most `1`. -/
lemma line_norm (T : ℝ) : ‖line T‖ ≤ 1 := by
  unfold line
  rw [norm_toSpanSingleton]
  exact (ContinuousMap.norm_le _ zero_le_one).mpr (fun _ => norm_one.le)

/-- The periodic bump in the new angle as a time-independent field on `P × ℝ`:
`ringlet h (p, z)` is the constant path with value `wrap h z`. -/
def ringlet (h : ℝ) (p : P × ℝ) : Line T := line T (wrap h p.2)

/-- For `0 < h ≤ 1/4` the field `(p, z) ↦ wrap h z` on `P × ℝ` (with `P` a real normed space) has
Gevrey-2 size at most `C_b` at radius `h/16`. -/
lemma ringlet_bound (a : 0<h) (b : h≤1/4) :
    Bound (h/16) cost (ringlet (P:=P) (T:=T) h) := by
  have j := repeated a b
  exact (j.restrict (snd ℝ P ℝ) j.rad
    (mul_le_of_le_one_right j.rad.le (norm_snd_le _ _ _))).contract _ (line_norm T)

omit [NormedSpace ℝ P] in
/-- For any set `Γ ⊆ P`, the field `(p, z) ↦ wrap h z` is invariant under translation by every
element of `nextPeriods Γ = Γ × ℤ`. -/
lemma ringlet_repeat : Repeats (nextPeriods Γ) (ringlet (T:=T) h) := by
  rintro ⟨p,x⟩ ⟨_,⟨n,rfl⟩⟩ y
  change line T (wrap h (y.2+n)) = _
  rw [period]
  rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- For `0 < h ≤ 1/4`, the mean over one period of the new angle of the field `(p, z) ↦ wrap h z`
is the constant path with value `w̄ = average h`, at every `p`. -/
lemma ringlet_mean (a : 0<h) (b : h≤1/4) (p : P) :
    mean (ringlet (T:=T) h) p = line T (average h) :=
  (line T).intervalIntegral_comp_comm
    ((repeated a b).smooth.continuous.intervalIntegrable _ _)

/-- The normalized periodic bump as a time-independent field on `P × ℝ`:
`pulse h (p, z)` is the constant path with value `wrap h z / (1 - w̄)`. Its oscillatory part is the
prescribed slope `(w - w̄)/(1 - w̄)` (`osc_pulse`). -/
def pulse (h : ℝ) : Field (P × ℝ) T := gain h • ringlet h

/-- For `0 < h ≤ 1/4` the field `pulse h` on `P × ℝ` has Gevrey-2 size at most `2 C_b` at radius
`h/16`. -/
lemma pulse_bound (a : 0<h) (b : h≤1/4) :
    Bound (h/16) (2*cost) (pulse (P:=P) (T:=T) h) :=
  ((ringlet_bound a b).scale _).mono (mul_le_mul_of_nonneg_right (gain_bound a b)
    price.nn)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- For `T > 0` the field `pulse h` is time independent: its time derivative is zero
(`Step ht (pulse h) 0`). -/
lemma pulse_fixed (ht : 0<T) :
    Step ht (pulse (P:=P) h) 0 := by
  have k : Step ht (ringlet (P:=P) h) 0 := fun _ => line_step ht _
  simpa [pulse] using k.scale (gain h)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- For `0 < h ≤ 1/4` the oscillatory part of `pulse h` in the new angle is the prescribed slope:
at `(p, z)` and any time it equals `(wrap h z - w̄)/(1 - w̄)`, written as
`gain h * wrap h z - gain h * average h`. -/
lemma osc_pulse (a : 0<h) (b : h≤1/4) (p : P × ℝ) (t : Time T) :
    osc (pulse h) p t = gain h * wrap h p.2 - gain h*average h := by
  unfold osc pulse
  rw [mean_scale]
  change gain h * line T (wrap h p.2) t - gain h * mean (ringlet h) p.1 t = _
  rw [ringlet_mean a b,line_at,line_at]

end Bump

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Bump
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T h L A B r : ℝ} {ht : 0<T} {Γ : Set P}

omit [NormedSpace ℝ P] in
/-- If a continuous field `u` on `P × ℝ` is time independent (`Step ht u 0`), then so is its
mean-zero primitive `prim u` in the new angle. -/
lemma step_prim {u : Field (P × ℝ) T} (a : Step ht u 0) (b : Continuous u) :
    Step ht (prim u) 0 := by
  have j := a.prim b continuous_const
  have y : prim (0 : Field (P × ℝ) T) = 0 := by
    rw [prim,Kernel.zero,osc,mean_zero]
    exact sub_zero _
  rwa [y] at j

/-- The explicit wave profile `ψ = prim (pulse h)`, the mean-zero primitive in the new angle of the
normalized periodic bump of width `h`. Assume `0 ∈ Γ`, `0 < h ≤ 1/4`, `4h ≤ L ≤ 1`, `8 · cost ≤ B`
and `0 < r ≤ h/16`. Then `ψ` with its primitive `prim ψ` is a `Profile` of radius `r` and size `B`,
its slope `∂_z ψ` takes values in `[-L, 1]`, and the slope equals `1` at the origin at every time.
The profile depends only on `h`, `P` and `T`, so it is known explicitly in later comparisons. -/
lemma fixedProfile (ht : 0<T) (i : (0:P)∈Γ) (a : 0<h) (b : h≤1/4) (v : 4*h≤L)
    (u : L≤1) (n : 8*cost≤B) (j : 0<r) (y : r ≤ h/16) :
    let ψ := prim (pulse (P:=P) (T:=T) h)
    Profile Γ ht r B ψ (prim ψ) ∧
      (∀ p t, Slope (dz ψ p t) L) ∧ (∀ t, dz ψ 0 t = 1) := by
  dsimp only
  have c := (pulse_bound (P:=P) (T:=T) a b).shrink j y
  have d : Repeats (nextPeriods Γ) (pulse (T:=T) h) := ringlet_repeat.scale _
  have e := dz_prim c (d.vertical i)
  have k := step_prim (pulse_fixed ht) c.smooth.continuous
  refine ⟨⟨c.prim.mono (by linarith [price.nn]),
    ?_,c.prim.prim.mono (by linarith),dz_inverse c.prim (d.prim.vertical i) (mean_prim c),
    k,step_prim k c.prim.smooth.continuous,d.prim,d.prim.prim⟩,?_,?_⟩
  · rw [e]
    exact c.osc.mono (by linarith [price.nn])
  · intro p t
    rw [e,osc_pulse a b]
    exact range_slope a b v u _
  intro t
  rw [e,osc_pulse a b,Prod.snd_zero,wrap_zero,← mul_sub,gain,inv_mul_cancel₀
    (show 1-average h ≠ 0 by linarith [denom a b])]

/-- Existence of the slope profile. Let `T > 0`, `0 ∈ Γ`, `0 < h ≤ 1/4`, `4h ≤ L ≤ 1`,
`8 C_b ≤ B` and `0 < r ≤ h/16`. Then there are fields `ψ, Ψ` on `P × ℝ` forming a
`Profile Γ ht r B ψ Ψ` (so `ψ`, `∂_z ψ` and `Ψ` have Gevrey-2 size at most `B` at radius `r`,
`∂_z Ψ = ψ`, both are time independent and invariant under `nextPeriods Γ`) such that
`-L ≤ ∂_z ψ ≤ 1` everywhere and `∂_z ψ = 1` at the origin, at all times. Here `ψ` is the
mean-zero primitive of `pulse h` and `Ψ` that of `ψ`, so `∂_z ψ = (w - w̄)/(1 - w̄)`. -/
lemma profile (ht : 0<T) (i : (0:P)∈Γ) (a : 0<h) (b : h≤1/4) (v : 4*h≤L)
    (u : L≤1) (n : 8*cost≤B) (j : 0<r) (y : r ≤ h/16) :
    ∃ ψ Ψ : Field (P × ℝ) T, Profile Γ ht r B ψ Ψ ∧
      (∀ p t, Slope (dz ψ p t) L) ∧ (∀ t, dz ψ 0 t = 1) :=
  ⟨prim (pulse h),prim (prim (pulse h)),fixedProfile ht i a b v u n j y⟩

end Bump

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P : Type} [NormedAddCommGroup P] {Γ : Set P} {h : ℝ}

/-- The closed `h`-neighbourhood of `Γ`: all points `p` with `‖p - w‖ ≤ h` for some `w ∈ Γ`.
This is the set `S_h` on which the masks are supported. -/
def patchSet (Γ : Set P) (h : ℝ) := {p | ∃ w ∈ Γ, ‖p-w‖ ≤ h}

/-- Every point of `patchSet Γ h` is of the form `q + w` with `w ∈ Γ` and `‖q‖ ≤ h`
(`Centered Γ (patchSet Γ h) h`). -/
lemma patchSet_center : Centered Γ (patchSet Γ h) h := by
  rintro p ⟨w,i,j⟩
  exact ⟨p-w,w,i,j,(sub_add_cancel _ _).symm⟩

/-- The neighbourhoods `patchSet Γ h` increase with the width: `s ≤ h` gives
`patchSet Γ s ⊆ patchSet Γ h`. -/
lemma patchSet_mono {s : ℝ} (u : s≤h) : patchSet Γ s ⊆ patchSet Γ h := by
  rintro p ⟨w,i,j⟩
  exact ⟨w,i,j.trans u⟩

/-- For the trivial period set `{0}`, `patchSet {0} h` is the closed ball of radius `h` about the
origin. -/
lemma patchSet_first (P : Type) [NormedAddCommGroup P] (h : ℝ) :
    patchSet ({0} : Set P) h = closedBall 0 h := by
  ext p
  simp [patchSet,mem_closedBall,dist_zero_right]

/-- The distance `|x - round x|` from a real number `x` to the nearest integer. -/
def gap (x : ℝ) := |x-round x|

/-- The distance to the nearest integer is 1-Lipschitz, in one-sided form:
`gap x - gap y ≤ |x - y|` for all real `x`, `y`. -/
lemma gap_step (x y : ℝ) : gap x-gap y ≤ |x-y| := by
  unfold gap
  have i := (round_le x (round y)).trans (abs_sub_le x y (round y : ℝ))
  linarith

/-- The distance to the nearest integer is a continuous function on `ℝ`. -/
lemma gap_continuous : Continuous gap := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.mk_one
  intro x y
  rw [Real.dist_eq,Real.dist_eq,abs_sub_le_iff]
  exact ⟨gap_step x y,(gap_step y x).trans (abs_sub_comm _ _).le⟩

/-- The `h`-neighbourhood of `nextPeriods Γ = Γ × ℤ` in `P × ℝ` (sup norm) is the product of
`patchSet Γ h` with the set of reals within distance `h` of an integer. -/
lemma patchSet_next (Γ : Set P) (h : ℝ) :
    patchSet (nextPeriods Γ) h = patchSet Γ h ×ˢ {z | gap z ≤ h} := by
  ext ⟨p,x⟩
  constructor
  · rintro ⟨⟨q,y⟩,⟨a,⟨n,rfl⟩⟩,b⟩
    change max ‖p-q‖ ‖x-(n:ℝ)‖ ≤ h at b
    rw [max_le_iff,Real.norm_eq_abs] at b
    exact ⟨⟨q,a,b.1⟩,(round_le x n).trans b.2⟩
  rintro ⟨⟨q,a,b⟩,c⟩
  exact ⟨(q,(round x:ℝ)),⟨a,⟨round x,rfl⟩⟩,
    max_le b ((Real.norm_eq_abs _).le.trans c)⟩

/-- If `patchSet Γ h` is closed in `P`, then `patchSet (nextPeriods Γ) h` is closed in `P × ℝ`. -/
lemma patchSet_closed (w : IsClosed (patchSet Γ h)) : IsClosed (patchSet (nextPeriods Γ) h) := by
  rw [patchSet_next]
  exact w.prod (isClosed_le gap_continuous continuous_const)

/-- The `h`-neighbourhood of `nextPeriods Γ` is contained in the cylinder
`tube (patchSet Γ h) = patchSet Γ h × ℝ`. -/
lemma patchSet_sub : patchSet (nextPeriods Γ) h ⊆ tube (patchSet Γ h) := by
  rw [patchSet_next]
  exact prod_mono Subset.rfl (subset_univ _)

/-- If `0 ∈ Γ` then `0 ∈ nextPeriods Γ`. -/
lemma next_zero (i : (0:P)∈Γ) : (0:P × ℝ)∈nextPeriods Γ :=
  ⟨i,⟨0,Int.cast_zero⟩⟩

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Bump
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T h L A B r : ℝ} {ht : 0<T} {Γ : Set P}

/-- The mask of the physical plane as a time-independent field: `foot h (y₁, y₂)` is the constant
path with value `φ(y₁/h) φ(y₂/h)`. -/
def foot (h : ℝ) (p : Plane) : Line T := line T (narrow h p.1 * narrow h p.2)

/-- At every time, `foot h p` has the value `narrow h p.1 * narrow h p.2`. -/
lemma foot_at (p : Plane) (t : Time T) :
    foot h p t = narrow h p.1 * narrow h p.2 := line_at _ _

/-- For `h > 0` the planar mask `foot h` has Gevrey-2 size at most `C_b²` (written
`cost ^ (0 + 2)`) at radius `h/16`. -/
lemma foot_bound (k : 0<h) : Bound (h/16) (cost^(0+2)) (foot (T:=T) h) := by
  have f := small k
  have p := f.restrict (fst ℝ ℝ ℝ) f.rad
    (mul_le_of_le_one_right f.rad.le (norm_fst_le _ _ _))
  have q := f.restrict (snd ℝ ℝ ℝ) f.rad
    (mul_le_of_le_one_right f.rad.le (norm_snd_le _ _ _))
  rw [zero_add,pow_two]
  exact (p.mul q).contract _ (line_norm T)

/-- For `h > 0` the field `foot h` is a mask for the closed `h`-ball about the origin of the plane
(`patchSet {0} h`, a square in the sup norm): it vanishes outside this set, takes values in
`[0,1]` and equals `1` at the origin, at all times. -/
lemma foot_mask (k : 0<h) : Mask (patchSet {0} h) (foot (T:=T) h) := by
  constructor
  · intro p v
    by_contra w
    have u : narrow h p.1 * narrow h p.2 ≠ 0 := by
      intro l
      apply w
      rw [foot,l,map_zero]
    apply v
    refine ⟨0,rfl,?_⟩
    rw [sub_zero,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (center k (left_ne_zero_of_mul u)).le (center k (right_ne_zero_of_mul u)).le
  · intro p t
    rw [foot_at]
    exact mul_nonneg (nonneg _) (nonneg _)
  · intro p t
    rw [foot_at]
    exact (mul_le_of_le_one_left (nonneg _) (le _)).trans (le _)
  intro t
  simp [foot_at,narrow_zero]

omit [NormedSpace ℝ P] in
/-- Adding one angle to a mask: if `h > 0` and `f` is a mask for `patchSet Γ h` (zero outside,
values in `[0,1]`, equal to `1` at the origin), then `(p, z) ↦ f p * wrap h z` is a mask for
`patchSet (nextPeriods Γ) h` in `P × ℝ`. -/
lemma expand {f : Field P T} (k : 0<h) (m : Mask (patchSet Γ h) f) :
    Mask (patchSet (nextPeriods Γ) h) (up f * ringlet h) := by
  rw [patchSet_next]
  constructor
  · intro p a
    change f p.1 * line T (wrap h p.2) = 0
    by_cases u : p.1 ∈ patchSet Γ h
    · have v : ¬gap p.2 ≤ h := fun b => a ⟨u,b⟩
      rw [wrap,end_narrow k (lt_of_not_ge v).le,map_zero,mul_zero]
    rw [m.support _ u,zero_mul]
  · intro p t
    change f p.1 t * line T (wrap h p.2) t ≥ 0
    rw [line_at]
    exact mul_nonneg (m.nn _ _) (nonneg _)
  · intro p t
    change f p.1 t * line T (wrap h p.2) t ≤ 1
    rw [line_at]
    exact (mul_le_of_le_one_left (nonneg _) (m.le _ _)).trans (le _)
  intro t
  change f 0 t * line T (wrap h 0) t = 1
  rw [line_at,wrap_zero,m.one,mul_one]

end Bump

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P : Type} [NormedAddCommGroup P] {Γ : Set P} {h : ℝ}

variable [NormedSpace ℝ P] {ι : Hom Plane P} {i : ℕ} {T : ℝ}
open Bump

/-- The cutoff data available at one level of the tower of angles: `ι : Plane → P` is the
embedding of the physical plane into the label space `P`, `Γ ⊆ P` the set of periods and `i` the
number of angles added so far. It records that the origin is a period, that the
`h`-neighbourhoods `patchSet Γ h` of the periods are closed and have compact footprints in the
plane of size at most `4` (for `h ≤ 1/4`), and that for each width `0 < h ≤ 1/4` there is a
time-independent, `Γ`-periodic mask supported in `patchSet Γ h` with Gevrey-2 size at most
`C_b^(i+2)` at radius `h/16`. -/
structure Canvas (ι : Hom Plane P) (Γ : Set P) (i : ℕ) : Prop where
  /-- The origin of `P` is a period. -/
  zero : (0:P)∈Γ
  /-- For every real `h` the neighbourhood `patchSet Γ h` is closed in `P`. -/
  closed : ∀ h, IsClosed (patchSet Γ h)
  /-- For every `h ≤ 1/4`, `Tile ι (patchSet Γ h) 4` holds: every `p ∈ P` has a compact window
  `W` in the plane with `√(area W) ≤ 4` such that `q + ι x ∉ patchSet Γ h` for all `q` near `p`
  and all `x ∉ W`. -/
  tile : ∀ h, h ≤ 1/4 → Tile ι (patchSet Γ h) 4
  /-- For every time horizon `T > 0` and width `0 < h ≤ 1/4` there is a field `f` on `P` which is a
  mask for `patchSet Γ h` (zero outside, values in `[0,1]`, equal to `1` at the origin), is time
  independent, is invariant under translation by `Γ`, and has Gevrey-2 size at most `C_b^(i+2)`
  at radius `h/16`. -/
  mask : ∀ {T : ℝ} (ht : 0<T) (h : ℝ), 0<h → h≤1/4 →
    ∃ f : Field P T, Mask (patchSet Γ h) f ∧ Step ht f 0 ∧ Repeats Γ f ∧
      Bound (h/16) (cost^(i+2)) f

namespace Canvas

/-- The canvas of the physical plane itself: identity embedding `Rest.base`, trivial period set
`{0}` and no angles. The mask of width `h` is `foot h`, the product `φ(y₁/h) φ(y₂/h)`. -/
lemma base : Canvas Rest.base {0} 0 := by
  refine ⟨rfl,fun h => ?_,fun h n => ?_,?_⟩
  · rw [patchSet_first]
    exact isClosed_closedBall
  · rw [patchSet_first]
    have u : ∀ p ∈ closedBall (0:Plane) h, ‖Rest.base p‖ ≤ 1 := by
      intro p j
      rw [mem_closedBall,dist_zero_right] at j
      exact j.trans (n.trans (by norm_num))
    exact (Tile.box Rest.base (fun _ => rfl) u zero_le_one).mono (by norm_num)
  intro T ht h a _
  refine ⟨foot h,foot_mask a,fun _ => line_step ht _,?_,foot_bound a⟩
  rintro z (rfl : z=0) p
  rw [add_zero]

/-- Adding one angle to a canvas: if `Canvas ι Γ i` holds then, for any continuous linear phase
`φ : Plane → ℝ`, `Canvas (ι.prod φ) (nextPeriods Γ) (i+1)` holds on `P × ℝ`, with embedding
`y ↦ (ι y, φ y)` and periods `Γ × ℤ`. The new mask is the old one times `wrap h` in the new angle,
which costs one more factor `C_b`. -/
lemma more (k : Canvas ι Γ i) (φ : Hom Plane ℝ) :
    Canvas (ι.prod φ) (nextPeriods Γ) (i+1) := by
  refine ⟨next_zero k.zero,fun h => patchSet_closed (k.closed h),fun h n =>
    ((k.tile h n).more φ).sub patchSet_sub,?_⟩
  intro T ht h a b
  obtain ⟨f,m,z,u,v⟩ := k.mask ht h a b
  refine ⟨up f*ringlet h,expand a m,?_,u.up.mul ringlet_repeat,?_⟩
  · have j : Step ht (ringlet (P:=P) h) 0 := fun _ => line_step ht _
    have y : Step ht (up f) 0 := z.up
    simpa only [zero_mul,mul_zero,add_zero] using y.mul j
  rw [show i+1+2=i+2+1 by omega,pow_succ]
  exact v.up.mul (ringlet_bound a b)

/-- The special case of `Canvas.more` for the embedding `tower ι n δ`,
`y ↦ (ι y, (n · y)/δ)`, of an angle with covector `n` and wavelength parameter `δ`. -/
lemma extend (k : Canvas ι Γ i) (n : Plane) (δ : ℝ) :
    Canvas (tower ι n δ) (nextPeriods Γ) (i+1) := k.more _

end Canvas

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {c j' : Cycle} {i' : ℕ} {p : P}

/-- The control `d.Control r A B` of a beam `d` at Gevrey radius `r` persists, with the same
constants `A` and `B`, at any smaller radius `0 < s ≤ r`. -/
lemma Beam.Control.shrink (h : d.Control r A B) (i : 0<s) (j : s≤r) :
    d.Control s A B := by
  have v := mul_le_of_le_one_left h.high.a.nn ((div_le_one h.source.rad).mpr j)
  exact ⟨h.source.shrink i j,⟨(h.high.a.shrink i j).mono v,
    (h.high.b.shrink i j).mono v,(h.high.c.shrink i j).mono v⟩,h.small⟩

variable {R C' b' σ' e' : ℝ}
/-- The width conditions `Width T l A R K r e' b' σ'` are monotone in the amplitude parameter:
if they hold for `e'` and `0 ≤ e ≤ e'`, with `0 < r` and `0 < b'`, then they hold for `e`. Only
the torque condition depends on `e`, through the nondecreasing term `|e|`. -/
lemma Width.lower (q : Width T l A R K r e' b' σ') (a : 0≤e) (j : e≤e')
    (p : 0<r) (k : 0<b') : Width T l A R K r e b' σ' := by
  refine ⟨q.clock,q.mass,q.pitch,le_trans ?_ q.torque⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold Beam.torqueCost Beam.ampCost
  rw [abs_of_nonneg a,abs_of_nonneg (a.trans j)]
  have n : 0≤wing R := by unfold wing; nlinarith [sq_nonneg R]
  gcongr

/-- The numerical side conditions on the parameters of one insertion under which
`Canvas.sprout` applies, at a level with `i` angles. Here `h` is the width of the mask and of
the periodic bump, `L` the allowed negative part of the slope, `s` the Gevrey radius of the
current data, `R` its size, `A` and `N` the size constants of the resulting `Sprout` (`A` for the
solution, the footprint and the central time weight, `N` for the mask and the profile), `e` an
upper bound for the amplitude, `σ` the tolerance for the variation of the pressure coefficient
`Beam.torque` over the zone, `T` the time horizon and `l` the size constant of the beam. -/
structure Suit (T l R A N s h e L σ : ℝ) (i : ℕ) : Prop where
  /-- The tolerance `σ` is nonnegative. -/
  zero : 0≤σ
  /-- The cutoff width `h` is positive. -/
  width : 0<h
  /-- The cutoff width is at most `1/4`, so the periodic translates of the bump do not overlap. -/
  short : h≤1/4
  /-- The slope allowance dominates the negative part of the slope: `4h ≤ L`. -/
  slope : 4*h ≤ L
  /-- The slope allowance `L` is at most `1`. -/
  one : L≤1
  /-- The Gevrey radius `h/16` of the cutoffs is at most the radius `s` of the current data. -/
  rad : h/16 ≤ s
  /-- The width conditions `Width T l (arc R) R A s e h σ`: `h/s` is small against the four
  constants of `Width` (fields `clock`, `mass`, `pitch`, `torque`), with beam control of size
  `arc R`, coefficients of size `R` and central time weight of size `A`. By `Width.zone` this
  gives the zone estimates with tolerance `σ` on `patchSet Γ h`. -/
  small : Width T l (arc R) R A s e h σ
  /-- The size `R` of the current data is at most the constant `A`. -/
  arch : R≤A
  /-- The footprint bound `4` of a canvas is at most `A`. -/
  tile : 4≤A
  /-- The Gevrey size `C_b^(i+2)` of the mask is at most `N`. -/
  cost1 : Bump.cost^(i+2) ≤ N
  /-- The Gevrey size `8 C_b` of the slope profile is at most `N`. -/
  cost2 : 8*Bump.cost≤N

/-- The cutoffs for one insertion. Assume a canvas `Canvas ι Γ i'`; a solution `θ, X` with
`Material ι Γ ht i' s R θ X`; a covector `n ≠ 0` with `‖n‖ ≤ R` and `|(n · n)⁻¹| ≤ R`
(`n · n = n₁² + n₂²`); a beam `d` with `Resonance d (frames ι X) (grad ι θ) n` and
`d.Control s (arc R) C'`; parameters with `Suit T l R A N s b' e' L' σ' i'`; an amplitude
`0 < e ≤ e'`; the bound `‖(gauges (d.first _) 0).w‖ ≤ A` on the sup norm of the time weight
(`e` times the beam amplitude) at the central label `0`; and the one-sided bound
`d.torque (frames ι X) n e 0 t ≤ σ'` on the central pressure coefficient at all times `t`.
Then there exist a field `f` on `P` and fields `u, v` on `P × ℝ` such that
`Sprout d ι Γ θ X n _ f u v (patchSet Γ b') (b'/16) A N i' σ' L'` holds. In the proof `f` is the
canvas mask of width `b'` and `u, v` are the pair `ψ, Ψ` of `Bump.profile` at radius `b'/16`. -/
lemma Canvas.sprout {L' : ℝ} (a : Canvas ι Γ i')
    (m : Material ι Γ ht i' s R θ X)
    (w : Resonance d (frames ι X) (grad ι θ) n)
    (k : d.Control s (arc R) C')
    (j : ‖n‖ ≤ R) (o : |(pair n n)⁻¹| ≤ R) (l' : n≠0)
    (y : Suit T l R A N s b' e' L' σ' i')
    (z : 0<e) (i : e≤e') (v : ‖(gauges (d.first z) 0).w‖ ≤ A)
    (u' : ∀ t, d.torque (frames ι X) n e 0 t ≤ σ') :
    ∃ f u v, Sprout d ι Γ θ X n z f u v (patchSet Γ b') (b'/16) A N i' σ' L' := by
  have p := y.width
  have b := y.short
  have h := show 0<b'/16 by positivity
  obtain ⟨f,hf,sf,rf,cf⟩ := a.mask ht _ p b
  obtain ⟨u,v',pro,slo,ax⟩ := Bump.profile ht a.zero p b y.slope y.one y.cost2 h le_rfl
  have r' := (y.small.lower z.le i m.pos p).zone w m.sheet m.stored j k patchSet_center z v
  refine ⟨f,u,v',⟨(m.shrink h y.rad).mono y.arch,?_,hf,(a.tile _ b).mono y.tile,
    r',y.zero,slo,ax,u'⟩⟩
  exact ⟨w,j.trans y.arch,o.trans y.arch,l',⟨_,_,k.shrink h y.rad⟩,a.closed _,r'.nearby,
    v,hf.support,cf.mono y.cost1,sf,rf,pro⟩

end
end BoussinesqWholePlane.Fiber
