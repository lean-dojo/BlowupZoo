/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Canvas

/-!
# Rates of growth along a moving index

This module sets up the bookkeeping of Section 11 of the companion ("One choice of scales for
every insertion", pages 49 and 52). With `λ_q = (101+q)/100`, `Y_q(i) = λ_q ^ i` and
`H_q(i) = exp (Y_q(i))`, a real quantity `f` depending on auxiliary variables `x : α` has *rate at
most `a` at index `q`* if for every `b > a` one has `|f x| ≤ H_q(i x) ^ b` eventually along a
filter on `α` on which the integer index `i x` tends to infinity. Sums take the maximum of the
rates, products add them, constants have rate zero, a negative rate gives convergence to zero, and
any rate at index `q` becomes rate zero at every larger index, even after raising to a power
`d x ≤ C * i x + N`. These rules are then applied to the explicit constants of the Newton iteration
and of the insertion of one wave, to show that the smallness conditions of the insertion theorem
hold eventually for the choice of wavelength `H_19 ^ (-c)`.

## Main definitions

* `Scales.ratio`, `Scales.yard`, `Scales.level`, `Scales.scale`: the numbers `λ_q`, `Y_q(i)`,
  `H_q(i) ^ a` and `H_q(i)`.
* `Scales.Horizon`: a filter on `α` with an index map tending to infinity along it.
* `Scales.Growth`: the relation "`f` has rate at most `a` at index `q`".
* `Scales.Dimension`: an exponent `d x` bounded by `C * i x + N` eventually, for some `C`, `N`.
* `Scales.wavelength`, `Scales.incoming`, `Scales.outgoing`, `Scales.tolerance`,
  `Scales.allowance`: the powers of `H_19` used as wavelength, old and new bound for the embedding,
  error target and stored bound for the embedding (formula (11.4) of the companion).
* `Scales.TrackSize`: the rates assumed for the radius, the size constant, the constant `K` and
  the number of angles before an insertion.

## Main results

* `Scales.Growth.plus`, `Scales.Growth.times`, `Scales.Growth.pow_up`, `Scales.Growth.up`,
  `Scales.Growth.vanishes`, `Scales.Growth.compare`: the calculus of rates.
* `Scales.TrackSize.fit`: the hypotheses `Signal.Fit` of the insertion hold eventually.
* `Scales.TrackSize.error`: the error `Signal.impact` is eventually at most `tolerance`.
* `Scales.TrackSize.ends`: a radius of sufficiently small rate fits under `Signal.landing`, with
  room for the positive-order bounds.
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Scales

/-- The ratio `λ_q = (101+q)/100` of the geometric sequence of exponents at index `q`; thus `λ_19 =
6/5`. -/
def ratio (q : ℕ) : ℝ := (101+q)/100
/-- The exponent `Y_q(i) = λ_q ^ i`, with `λ_q = ratio q`. -/
def yard (q i : ℕ) : ℝ := ratio q ^ i
/-- The number `level q a i = exp (a * Y_q(i)) = H_q(i) ^ a`, where `H_q(i) = exp (λ_q ^ i)`. These
are the comparison functions for rates at index `q` (`Growth`). -/
def level (q : ℕ) (a : ℝ) (i : ℕ) := Real.exp (a * yard q i)
/-- The scale `H_q(i) = exp (λ_q ^ i) = level q 1 i`. -/
def scale (q i : ℕ) := level q 1 i

/-- `1 < ratio q` for every `q`. -/
lemma ratio_gt (q : ℕ) : 1<ratio q := by
  unfold ratio
  linarith [(Nat.cast_nonneg (α:=ℝ) q)]

/-- `ratio` is strictly increasing: `q < u` implies `ratio q < ratio u`. -/
lemma ratio_lt {q u : ℕ} (h : q<u) : ratio q < ratio u := by
  unfold ratio
  gcongr

/-- `0 < yard q i`. -/
lemma yard_pos (q i : ℕ) : 0<yard q i := pow_pos (zero_lt_one.trans (ratio_gt q)) _
/-- `1 ≤ yard q i`. -/
lemma yard_ge (q i : ℕ) : 1≤yard q i := one_le_pow₀ (ratio_gt q).le
/-- `yard q (i+1) = ratio q * yard q i`. -/
lemma yard_succ (q i : ℕ) : yard q (i+1) = ratio q * yard q i := pow_succ' _ _
/-- `0 < level q a i` for every real `a`. -/
lemma level_pos (q : ℕ) (a : ℝ) (i : ℕ) : 0 < level q a i := Real.exp_pos _
/-- `0 < scale q i`. -/
lemma scale_pos (q i : ℕ) : 0 < scale q i := Real.exp_pos _
/-- `level q 0 i = 1`. -/
lemma level_zero (q i : ℕ) : level q 0 i = 1 := by simp [level]
/-- `1 ≤ scale q i`. -/
lemma scale_ge (q i : ℕ) : 1 ≤ scale q i :=
  Real.one_le_exp (mul_nonneg zero_le_one (yard_pos q i).le)

/-- A shift of the index multiplies the exponent by `λ_q`: `level q a (i+1) = level q (a * ratio q)
i`, that is `H_q(i+1) ^ a = H_q(i) ^ (a λ_q)`. -/
lemma level_succ (q : ℕ) (a : ℝ) (i : ℕ) :
    level q a (i+1) = level q (a*ratio q) i := by simp only [level,yard_succ,mul_assoc]
/-- `scale q (i+1) = level q (ratio q) i`, that is `H_q(i+1) = H_q(i) ^ λ_q`. -/
lemma scale_succ (q i : ℕ) : scale q (i+1) = level q (ratio q) i := by
  rw [scale,level_succ,one_mul]
/-- `level q (a+b) i = level q a i * level q b i`. -/
lemma level_sum (q : ℕ) (a b : ℝ) (i : ℕ) :
    level q (a+b) i = level q a i * level q b i := by simp [level,add_mul,Real.exp_add]
/-- `level q (-a) i = (level q a i)⁻¹`. -/
lemma level_neg (q : ℕ) (a : ℝ) (i : ℕ) : level q (-a) i = (level q a i)⁻¹ := by
  simp [level,Real.exp_neg]
/-- `level q (a-b) i = level q a i / level q b i`. -/
lemma level_diff (q : ℕ) (a b : ℝ) (i : ℕ) :
    level q (a-b) i = level q a i / level q b i := by
  rw [sub_eq_add_neg,level_sum,level_neg,div_eq_mul_inv]
/-- For fixed `q` and `i` the map `a ↦ level q a i` is strictly increasing. -/
lemma level_mono (q i : ℕ) : StrictMono (fun a => level q a i) :=
  fun _ _ h => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right h (yard_pos _ _))

/-- A moving index: a filter `along` on the type `α` of auxiliary variables together with an index
map `idx : α → ℕ` that tends to infinity along it. Statements "for all sufficiently large `i`,
uniformly in the auxiliary variables" are expressed as eventual statements along `along`. -/
structure Horizon (α : Type*) where
  /-- The filter on the auxiliary variables along which estimates are required to hold eventually.
  -/
  along : Filter α
  /-- The integer index `i` attached to each value of the auxiliary variables. -/
  idx : α → ℕ
  /-- The index tends to infinity along the filter. -/
  late : Tendsto idx along atTop

variable {α : Type*}
/-- `Growth m q a f` says that `f : α → ℝ` has rate at most `a` at index `q` along the horizon `m`
(`f ≼_q a` in the companion, (11.1)): for every `b > a`, eventually along `m.along`, `|f x| ≤ level
q b (m.idx x) = H_q(i) ^ b` with `i = m.idx x`. -/
def Growth (m : Horizon α) (q : ℕ) (a : ℝ) (f : α → ℝ) : Prop :=
  ∀ b > a, ∀ᶠ x in m.along, |f x| ≤ level q b (m.idx x)

/-- Along a horizon the exponent `yard q (m.idx x) = λ_q ^ i` tends to infinity. This is
`tendsto_pow_atTop_atTop_of_one_lt` specialized to `ratio q` and composed with `m.late`. -/
lemma Horizon.tall (m : Horizon α) (q : ℕ) :
    Tendsto (fun x => yard q (m.idx x)) m.along atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (ratio_gt q)).comp m.late

/-- For `a > 0` the number `level q a (m.idx x) = H_q(i) ^ a` tends to infinity along a horizon. -/
lemma Horizon.huge (m : Horizon α) (q : ℕ) {a : ℝ} (h : 0<a) :
    Tendsto (fun x => level q a (m.idx x)) m.along atTop :=
  Real.tendsto_exp_atTop.comp ((m.tall q).const_mul_atTop h)

end Scales

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Scales
variable {α : Type*} {m : Horizon α} {q u v : ℕ} {a b c : ℝ}
  {f g h : α → ℝ}

namespace Growth

/-- A rate bound can be weakened: rate at most `a` and `a ≤ b` give rate at most `b`. -/
lemma weaken (i : Growth m q a f) (j : a ≤ b) : Growth m q b f :=
  fun c k => i c (j.trans_lt k)

/-- Domination: if `f` has rate at most `a` at index `q` and eventually `|g x| ≤ |f x|`, then `g`
has rate at most `a` at index `q`. -/
lemma upto (i : Growth m q a f) (j : ∀ᶠ x in m.along, |g x| ≤ |f x|) :
    Growth m q a g := by
  intro b k
  filter_upwards [i b k,j] with x h l
  exact l.trans h

/-- If `g` agrees with `f` eventually along the horizon and `f` has rate at most `a` at index `q`,
then so does `g`. -/
lemma transfer (i : Growth m q a f) (j : g =ᶠ[m.along] f) :
    Growth m q a g := i.upto (j.mono (fun _ h => (congrArg abs h).le))

/-- The function `x ↦ level q a (m.idx x) = H_q(i) ^ a` has rate at most `a` at index `q`. -/
lemma grow (m : Horizon α) (q : ℕ) (a : ℝ) :
    Growth m q a (fun x => level q a (m.idx x)) := by
  intro b k
  exact Eventually.of_forall fun x =>
    (abs_of_pos (level_pos _ _ _)).le.trans ((level_mono _ _) k).le

/-- A constant function has rate at most `0` at every index `q`. -/
lemma num (m : Horizon α) (q : ℕ) (a : ℝ) : Growth m q 0 (fun _ => a) :=
  fun _ h => (m.huge q h).eventually (eventually_ge_atTop |a|)

/-- If `f` has rate at most `a` at index `q`, so does `|f|`. -/
lemma abs (i : Growth m q a f) : Growth m q a (fun x => |f x|) :=
  i.upto (Eventually.of_forall fun _ => (abs_abs _).le)

/-- If `f` has rate at most `a` at index `q`, so does `-f`. -/
lemma neg (i : Growth m q a f) : Growth m q a (fun x => -f x) :=
  i.upto (Eventually.of_forall fun _ => (abs_neg _).le)

/-- Products add rates: if `f` has rate at most `a` and `g` rate at most `b` at index `q`, then `f *
g` has rate at most `a + b`. -/
lemma times (i : Growth m q a f) (j : Growth m q b g) :
    Growth m q (a+b) (fun x => f x*g x) := by
  intro d k
  obtain ⟨c,h,l⟩ := exists_between (show a<d-b by linarith)
  filter_upwards [i c h,j (d-c) (by linarith)] with x p u
  rw [abs_mul]
  apply (mul_le_mul p u (abs_nonneg _) (level_pos _ _ _).le).trans
  rw [← level_sum,add_sub_cancel]

/-- Sums keep the rate: if `f` and `g` both have rate at most `a` at index `q`, so does `f + g`. -/
lemma plus (i : Growth m q a f) (j : Growth m q a g) :
    Growth m q a (fun x => f x+g x) := by
  intro d k
  obtain ⟨c,u,v⟩ := exists_between k
  have w := m.huge q (sub_pos.mpr v)
  filter_upwards [i c u,j c u,w.eventually (eventually_ge_atTop 2)] with x p t y
  apply (abs_add_le _ _).trans
  apply (add_le_add p t).trans
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right y (level_pos _ _ _).le).trans (by
    rw [← level_sum,sub_add_cancel])

/-- If `f` has rate at most `a` and `g` rate at most `b` at index `q`, and `a ≤ c`, `b ≤ c`, then `f
+ g` has rate at most `c`. -/
lemma plus_le (i : Growth m q a f) (j : Growth m q b g) (ha : a≤c) (hb : b≤c) :
    Growth m q c (fun x => f x+g x) := (i.weaken ha).plus (j.weaken hb)

/-- The product of two functions of rate at most `0` at index `q` has rate at most `0`. -/
lemma mul (i : Growth m q 0 f) (j : Growth m q 0 g) : Growth m q 0 (fun x => f x*g x) :=
  (i.times j).weaken (by norm_num)
/-- If `f` has rate at most `0` and `g` rate at most `a` at index `q`, then `f * g` has rate at most
`a`. -/
lemma mul_left (i : Growth m q 0 f) (j : Growth m q a g) :
    Growth m q a (fun x => f x*g x) := (i.times j).weaken (zero_add _).le
/-- If `f` has rate at most `a` and `g` rate at most `0` at index `q`, then `f * g` has rate at most
`a`. -/
lemma mul_right (i : Growth m q a f) (j : Growth m q 0 g) :
    Growth m q a (fun x => f x*g x) := (i.times j).weaken (add_zero _).le

/-- If `f` has rate at most `a` at index `q`, then for a fixed `n : ℕ` the power `f ^ n` has rate at
most `n * a`. -/
lemma pow (i : Growth m q a f) (n : ℕ) : Growth m q (n*a) (fun x => f x^n) := by
  induction n with
  | zero => simp only [Nat.cast_zero,zero_mul,pow_zero]; exact num _ _ _
  | succ n ih =>
    simp only [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.times i

/-- A fixed power `f ^ n` of a function of rate at most `0` at index `q` has rate at most `0`. -/
lemma power (i : Growth m q 0 f) (n : ℕ) : Growth m q 0 (fun x => f x^n) :=
  (i.pow n).weaken (mul_zero _).le

/-- If `f` has rate at most `a` at index `q` and `a < b`, then eventually `f x ≤ level q b (m.idx
x)` (the defining bound without the absolute value). -/
lemma upper (i : Growth m q a f) (k : a<b) : ∀ᶠ x in m.along, f x ≤ level q b (m.idx x) :=
  (i _ k).mono fun _ h => (le_abs_self _).trans h

/-- Comparison of two quantities by rates: if `f` has rate at most `a` and `1/g` rate at most `b` at
index `q`, with `a + b < 0`, and `g` is eventually positive, then eventually `f x ≤ g x`. -/
lemma compare (i : Growth m q a f) (j : Growth m q b (fun x => (g x)⁻¹))
    (k : a+b < 0) (p : ∀ᶠ x in m.along, 0<g x) : ∀ᶠ x in m.along, f x ≤ g x := by
  filter_upwards [(i.times j).upper k,p] with x u v
  rwa [level_zero,← div_eq_mul_inv,div_le_one v] at u

/-- A function of strictly negative rate at some index tends to `0` along the horizon. -/
lemma vanishes (i : Growth m q a f) (k : a<0) :
    Tendsto f m.along (𝓝 0) := by
  obtain ⟨c,h,l⟩ := exists_between k
  have w := (m.huge q (neg_pos.mpr l)).inv_tendsto_atTop
  apply squeeze_zero_norm' _ w
  filter_upwards [i c h] with x u
  simpa [Real.norm_eq_abs,level_neg] using u

end Growth
end Scales

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Scales
variable {α : Type*} {m : Horizon α} {q u v : ℕ} {a b c : ℝ}
  {f g h : α → ℝ}

/-- For `0 < r < 1` and real `b`, `C`, the quantity `(i + C) * r ^ i * b` with `i = m.idx x` tends
to `0` along the horizon. It is applied with `r = λ_q / λ_u` in `Growth.pow_up`. This is
`tendsto_pow_const_mul_const_pow_of_lt_one` (with exponent `1`) and
`tendsto_pow_atTop_nhds_zero_of_lt_one`, composed with `m.late`. -/
lemma Horizon.thin (m : Horizon α) {r : ℝ} (p : 0<r) (j : r<1)
    (b C : ℝ) :
    Tendsto (fun x => ((m.idx x:ℝ)+C)*r^(m.idx x)*b) m.along (𝓝 0) := by
  have i := (tendsto_pow_const_mul_const_pow_of_lt_one 1 p.le j).comp m.late
  have l := (tendsto_pow_atTop_nhds_zero_of_lt_one p.le j).comp m.late
  simpa only [Function.comp_def,pow_one,mul_zero,zero_add,zero_mul,add_mul] using
    ((i.add (l.const_mul C)).mul_const b)

namespace Growth
variable {d : α → ℕ}
/-- Passing to a larger index absorbs powers growing linearly in the index: if `f` has rate at most
`a` at index `q`, `q < u`, and the exponents satisfy `d x ≤ C * m.idx x + N` eventually for some
`C`, `N`, then `x ↦ f x ^ d x` has rate at most `0` at index `u`. The proof uses
`(i + N) (λ_q / λ_u) ^ i → 0`. -/
lemma pow_up (i : Growth m q a f) (k : q<u)
    (y : ∃ C N : ℕ, ∀ᶠ x in m.along, d x ≤ C*m.idx x+N) :
    Growth m u 0 (fun x => f x ^ d x) := by
  intro c p
  obtain ⟨C,N,z⟩ := y
  let b := |a|+1
  have hb : 0<b := by unfold b;positivity
  have hq : 0<ratio q := zero_lt_one.trans (ratio_gt q)
  have hu : 0<ratio u := zero_lt_one.trans (ratio_gt u)
  have r := m.thin (div_pos hq hu) ((div_lt_one hu).mpr (ratio_lt k)) ((C+1:ℕ)*b) N
  filter_upwards [i b (by unfold b; linarith [le_abs_self a]),z,
    r.eventually_le_const p] with x h l w
  rw [abs_pow]
  apply (pow_le_pow_left₀ (abs_nonneg _) h _).trans
  unfold level
  rw [← Real.exp_natCast_mul,Real.exp_le_exp]
  have l' : d x ≤ (C+1)*(m.idx x+N) := l.trans (by nlinarith only [Nat.zero_le (C*N)])
  have n := Nat.cast_le (α:=ℝ) |>.mpr l'
  push_cast at n w
  rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (pow_pos hu (m.idx x))] at w
  have o := yard_pos q (m.idx x)
  apply (mul_le_mul_of_nonneg_right n (mul_nonneg hb.le o.le)).trans
  unfold yard
  linarith only [w]

/-- Any rate at index `q` becomes rate at most `0` at a larger index: if `f` has rate at most `a` at
index `q` and `q < u`, then `f` has rate at most `0` at index `u`. -/
lemma up (i : Growth m q a f) (k : q<u) : Growth m u 0 f := by
  simpa only [pow_one] using i.pow_up (d:=fun _ => 1) k
    ⟨0,1,Eventually.of_forall fun _ => by omega⟩

/-- For `q < u` and any real `a`, the function `level q a (m.idx x) = H_q(i) ^ a` has rate at most
`0` at index `u`. -/
lemma level_up (m : Horizon α) (k : q<u) (a : ℝ) :
    Growth m u 0 (fun x => level q a (m.idx x)) := (grow m q a).up k

/-- The index `x ↦ m.idx x` itself, as a real number, has rate at most `0` at every index `q`. -/
lemma index (m : Horizon α) (q : ℕ) :
    Growth m q 0 (fun x => (m.idx x:ℝ)) := by
  intro c p
  have j := (tendsto_pow_const_div_const_pow_of_one_lt 1 (ratio_gt q)).comp m.late
  filter_upwards [j.eventually_le_const p] with x y
  simp only [Function.comp_def,pow_one] at y
  rw [div_le_iff₀ (pow_pos (zero_lt_one.trans (ratio_gt q)) (m.idx x))] at y
  rw [Nat.abs_cast,level]
  exact (y.trans (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)

/-- If `d x ≤ C * m.idx x + N` eventually for some `C`, `N`, then `x ↦ (d x : ℝ)` has rate at most
`0` at every index `q`. -/
lemma dimension (m : Horizon α) (q : ℕ)
    (y : ∃ C N : ℕ, ∀ᶠ x in m.along, d x ≤ C*m.idx x+N) :
    Growth m q 0 (fun x => (d x:ℝ)) := by
  obtain ⟨C,N,z⟩ := y
  apply (((num m q C).mul (index m q)).plus (num m q N)).upto
  filter_upwards [z] with x h
  rw [Nat.abs_cast,abs_of_nonneg (by positivity)]
  exact_mod_cast h

/-- For a real constant `a`, an index `u > 0` and exponents with `d x ≤ C * m.idx x + N` eventually
for some `C`, `N`, the exponential `x ↦ a ^ d x` has rate at most `0` at index `u`. -/
lemma geometric (m : Horizon α) (a : ℝ) {u : ℕ} (k : 0<u)
    (y : ∃ C N : ℕ, ∀ᶠ x in m.along, d x ≤ C*m.idx x+N) :
    Growth m u 0 (fun x => a ^ d x) := (num m 0 a).pow_up k y

end Growth
end Scales

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Scales
variable {α : Type*} {m : Horizon α} {q u v : ℕ} {a b c : ℝ}
  {f g h : α → ℝ}

namespace Growth

/-- Quotients: if `f` has rate at most `a` and `1/g` rate at most `b` at index `q`, then `f / g` has
rate at most `a + b`. -/
lemma mdiv (i : Growth m q a f) (j : Growth m q b (fun x => (g x)⁻¹)) :
    Growth m q (a+b) (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using i.times j

/-- If `f` has rate at most `a` and `1/g` rate at most `0` at index `q`, then `f / g` has rate at
most `a`. -/
lemma div (i : Growth m q a f) (j : Growth m q 0 (fun x => (g x)⁻¹)) :
    Growth m q a (fun x => f x / g x) := (i.mdiv j).weaken (add_zero _).le

/-- Division by a real constant `b` preserves a rate bound: `f / b` has rate at most `a` at index
`q` if `f` does. -/
lemma cdiv (i : Growth m q a f) (b : ℝ) : Growth m q a (fun x => f x / b) :=
  i.div (num _ _ _)

/-- If `1/f` has rate at most `a` and `1/g` rate at most `0` at index `q`, then `1/(f * g)` has rate
at most `a`. -/
lemma inv_mul (i : Growth m q a (fun x => (f x)⁻¹))
    (j : Growth m q 0 (fun x => (g x)⁻¹)) :
    Growth m q a (fun x => (f x*g x)⁻¹) := by
  simpa only [mul_inv] using i.mul_right j

/-- If `1/f` has rate at most `a` and `g` has rate at most `0` at index `q`, then `1/(f / g) = g /
f` has rate at most `a`. -/
lemma inv_div (i : Growth m q a (fun x => (f x)⁻¹)) (j : Growth m q 0 g) :
    Growth m q a (fun x => (f x/g x)⁻¹) := by
  simp only [_root_.inv_div]
  simpa only [div_eq_mul_inv] using j.mul_left i

/-- The reciprocal `(level q a (m.idx x))⁻¹ = H_q(i) ^ (-a)` has rate at most `-a` at index `q`. -/
lemma inv_level (m : Horizon α) (q : ℕ) (a : ℝ) :
    Growth m q (-a) (fun x => (level q a (m.idx x))⁻¹) := by
  simpa only [level_neg] using grow m q (-a)

/-- The reciprocal `(scale q (m.idx x))⁻¹ = H_q(i)⁻¹` has rate at most `-1` at index `q`. -/
lemma inv_scale (m : Horizon α) (q : ℕ) :
    Growth m q (-1) (fun x => (scale q (m.idx x))⁻¹) := inv_level _ _ _

/-- The reciprocal of the shifted scale, `(scale q (m.idx x + 1))⁻¹ = H_q(i+1)⁻¹`, has rate at most
`-ratio q` at index `q`. -/
lemma inv_succ (m : Horizon α) (q : ℕ) :
    Growth m q (-ratio q) (fun x => (scale q (m.idx x+1))⁻¹) := by
  simpa only [scale_succ] using inv_level m q (ratio q)

/-- The shifted scale `scale q (m.idx x + 1) = H_q(i+1)` has rate at most `ratio q = λ_q` at index
`q`. -/
lemma succ (m : Horizon α) (q : ℕ) :
    Growth m q (ratio q) (fun x => scale q (m.idx x+1)) := by
  simpa only [scale_succ] using grow m q (ratio q)

/-- The scale `scale q (m.idx x) = H_q(i)` has rate at most `1` at index `q`. -/
lemma self_scale (m : Horizon α) (q : ℕ) : Growth m q 1 (fun x => scale q (m.idx x)) :=
  grow _ _ _

/-- If `f` and `g` have rate at most `a` at index `q`, so does their pointwise maximum. -/
lemma max (i : Growth m q a f) (j : Growth m q a g) :
    Growth m q a (fun x => max (f x) (g x)) := by
  intro c k
  filter_upwards [i c k,j c k] with x h v
  rcases le_total (f x) (g x) with w | w
  · rwa [max_eq_right w]
  rwa [max_eq_left w]

/-- If `f` has rate at most `a` at index `q` and eventually `0 ≤ g x ≤ f x`, then `g` has rate at
most `a` at index `q`. -/
lemma via (i : Growth m q a f) (j : ∀ᶠ x in m.along, 0≤g x ∧ g x ≤ f x) :
    Growth m q a g :=
  i.upto (j.mono (fun _ h => (abs_of_nonneg h.1).le.trans (h.2.trans (le_abs_self _))))

/-- If `f` has rate at most `a < 0` at some index and `b > 0`, then eventually `f x ≤ b`. -/
lemma le_const (i : Growth m q a f) (h : a<0) (p : 0<b) :
    ∀ᶠ x in m.along, f x ≤ b := (i.vanishes h).eventually_le_const p

end Growth

macro "gpoly" : tactic =>
  `(tactic| with_reducible repeat' first
    | assumption
    | exact Growth.num _ _ _
    | apply Growth.plus
    | apply Growth.mul
    | apply Growth.power
    | apply Growth.cdiv
    | apply Growth.abs)

namespace Growth
/-- If `f` has rate at most `0` at index `q`, so does `wing (f x) = 2 (f x)²`. -/
lemma wingG (i : Growth m q 0 f) : Growth m q 0 (fun x => wing (f x)) := by
  unfold wing
  gpoly

/-- If `f` has rate at most `0` at index `q`, so does `arc (f x) = 4 (wing (f x))²`. -/
lemma arcG (i : Growth m q 0 f) : Growth m q 0 (fun x => arc (f x)) := by
  unfold arc
  have := i.wingG
  gpoly

/-- If `f` and `g` have rate at most `0` at index `q`, so does the polynomial constant `rayPrice (f
x) (g x)` (first argument the time bound, second the size bound). -/
lemma ray (i : Growth m q 0 f) (j : Growth m q 0 g) :
    Growth m q 0 (fun x => rayPrice (f x) (g x)) := by
  have := j.arcG
  have w := j.wingG
  unfold rayPrice reverseCost
  gpoly

end Growth
end Scales

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Scales
variable {α : Type*} {m : Horizon α} {q u v : ℕ} {a b c : ℝ}
  {f g h : α → ℝ}

namespace Growth
/-- If `f` and `g` have rate at most `0` at index `q`, so does `Transverse.price (f x) (g x)`, the
constant of `Proof/ScalarControl.lean` bounding the solution operator of the transverse scalar
equation; `Transverse.price T K` is a polynomial in `T` and `K`. -/
lemma scalar (i : Growth m q 0 f) (j : Growth m q 0 g) :
    Growth m q 0 (fun x => Transverse.price (f x) (g x)) := by
  open Transverse in
    have y : Growth m q 0 (fun x => Transverse.charge (f x) (g x) 1) := by
      unfold Transverse.charge Transverse.penalty Transverse.budget
      gpoly
    have w : Growth m q 0 (fun x => velCost (f x) (g x) 1) := by
      unfold velCost
      gpoly
    unfold Transverse.price accCost
    gpoly

/-- If `f` and `g` have rate at most `0` at index `q`, so does `Transverse.price (f x)
(Transverse.Positive.constant (g x))`, where `Transverse.Positive.constant l = 3 l⁴`. -/
lemma priceG (i : Growth m q 0 f) (j : Growth m q 0 g) : Growth m q 0
    (fun x => Transverse.price (f x) (Transverse.Positive.constant (g x))) := by
  apply i.scalar
  unfold Transverse.Positive.constant
  gpoly

/-- If `f`, `g` and `h` have rate at most `0` at index `q`, so does `Beam.charge (f x) (g x) (h x)`,
where `Beam.charge T l A = 2 * Transverse.price T (3 l⁴) * (l * A)`. -/
lemma chargeG (i : Growth m q 0 f) (j : Growth m q 0 g) (w : Growth m q 0 h) :
    Growth m q 0 (fun x => Beam.charge (f x) (g x) (h x)) := by
  have := i.priceG j
  unfold Beam.charge
  gpoly

/-- If the six functions `f`, `g`, `h`, `k`, `r`, `e` have rate at most `0` at index `q`, so does
the constant `Beam.torqueCost (f x) (g x) (h x) (k x) (r x) (e x)`, a polynomial in `Beam.charge`,
`wing (r x)`, `k x` and `|e x|`. -/
lemma torqueG {k r e : α → ℝ} (i : Growth m q 0 f) (j : Growth m q 0 g)
    (w : Growth m q 0 h) (l : Growth m q 0 k) (v : Growth m q 0 r) (b : Growth m q 0 e) :
    Growth m q 0 (fun x => Beam.torqueCost (f x) (g x) (h x) (k x) (r x) (e x)) := by
  have u := v.wingG
  have y := i.chargeG j w
  have z := i.chargeG j u
  unfold Beam.torqueCost Beam.ampCost
  gpoly

/-- If `f`, `g`, `h` and `n` have rate at most `0` at index `q`, so does the constant
`soundCost (f x) (g x) (h x) (n x)` of `Proof/Tone.lean`, where
`soundCost T l A N = Tone.price A (strikeCost T (3 l⁴) 2 A (l N)) N` is a polynomial in
`T`, `l`, `A`, `N`. -/
lemma soundG {n : α → ℝ} (i : Growth m q 0 f) (j : Growth m q 0 g)
    (w : Growth m q 0 h) (v : Growth m q 0 n) :
    Growth m q 0 (fun x => soundCost (f x) (g x) (h x) (n x)) := by
  have y := i.priceG j
  have u : Growth m q 0 (fun x => modeCost (f x) (Transverse.Positive.constant (g x)) 2 *
      (2*h x*h x*(g x*n x))) := by
    unfold modeCost
    gpoly
  have z : Growth m q 0 (fun x => strikeCost (f x) (Transverse.Positive.constant (g x))
      2 (h x) (g x*n x)) := by
    unfold strikeCost chordCost
    dsimp only
    gpoly
  unfold soundCost Tone.price
  gpoly

/-- If `f`, `g` and `h` have rate at most `0` at index `q`, so does `pressureCost (f x) (g x) (h
x)`, where `pressureCost G W T = 4 G + 8 (8 G T) W`. -/
lemma pressureG (i : Growth m q 0 f) (j : Growth m q 0 g) (k : Growth m q 0 h) :
    Growth m q 0 (fun x => pressureCost (f x) (g x) (h x)) := by
  unfold pressureCost
  gpoly

/-- If `f` has rate at most `0` at index `q`, so does `Signal.principal (f x)`, where
`Signal.principal A = A + A (A + A) A`. -/
lemma mainG (i : Growth m q 0 f) : Growth m q 0 (fun x => Signal.principal (f x)) := by
  unfold Signal.principal
  gpoly

end Growth
end Scales

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Scales
variable {α : Type*} {m : Horizon α} {q u v : ℕ} {a b c : ℝ}
  {f g h : α → ℝ}

namespace Growth

/-- If `f` has rate at most `0` at index `q`, so does `(margin (f x))⁻¹ = 768000 (f x)¹⁵`. -/
lemma marginInv (k : Growth m q 0 f) : Growth m q 0 (fun x => (margin (f x))⁻¹) := by
  simp only [margin,_root_.inv_div,div_one]
  gpoly

/-- If `f` has rate at most `0` at index `q`, so does `(margin (f x / 2))⁻¹`. -/
lemma marginHalf (k : Growth m q 0 f) : Growth m q 0 (fun x => (margin (f x/2))⁻¹) :=
  (k.cdiv _).marginInv

/-- If `1/f` has rate at most `b` and `g` rate at most `0` at index `q`, then the reciprocal of
`entryRadius (f x) (g x) = f x * margin (g x) / g x` has rate at most `b`. -/
lemma entryInv (r : Growth m q b (fun x => (f x)⁻¹)) (k : Growth m q 0 g) :
    Growth m q b (fun x => (entryRadius (f x) (g x))⁻¹) :=
  (r.inv_mul k.marginInv).inv_div k

/-- If `1/f` has rate at most `b` and `g` rate at most `0` at index `q`, then the reciprocal of
`exitRadius (f x) (g x) = entryRadius (f x) (g x) / 4` has rate at most `b`. -/
lemma exitInv (r : Growth m q b (fun x => (f x)⁻¹)) (k : Growth m q 0 g) :
    Growth m q b (fun x => (exitRadius (f x) (g x))⁻¹) :=
  ((r.entryInv k).inv_div (num _ _ _)).inv_div (num _ _ _)

/-- If `1/f` has rate at most `b` at index `q`, so does `1/(f/2)`. -/
lemma halfInv (r : Growth m q b (fun x => (f x)⁻¹)) :
    Growth m q b (fun x => (f x/2)⁻¹) := r.inv_div (num _ _ _)

/-- If `1/f` has rate at most `b` and `g` rate at most `0` at index `q`, then the reciprocal of
`Signal.landing (f x) (g x) = exitRadius (f x / 2) (g x) / 2` has rate at most `b`. -/
lemma landingInv (r : Growth m q b (fun x => (f x)⁻¹)) (k : Growth m q 0 g) :
    Growth m q b (fun x => (Signal.landing (f x) (g x))⁻¹) :=
  (r.halfInv.exitInv k).halfInv

/-- If `1/f` has rate at most `b` at index `q`, so does the derivative loss factor for halving the
radius, `tax (f x) (f x / 2) = 16 / f x`. -/
lemma taxG (r : Growth m q b (fun x => (f x)⁻¹)) :
    Growth m q b (fun x => tax (f x) (f x/2)) := by
  apply ((num m q 16).mul_left r).transfer
  apply Eventually.of_forall
  intro x
  dsimp only [tax]
  by_cases h : f x = 0
  · simp [h]
  rw [show f x-f x/2=f x/2 by ring]
  field_simp
  ring

/-- If `f` has rate at most `0` at index `q`, so does the Newton constant `zCost (f x)`, a
polynomial in `f x`. -/
lemma zG (k : Growth m q 0 f) : Growth m q 0 (fun x => zCost (f x)) := by
  unfold zCost wCost factor
  gpoly
/-- If `f` has rate at most `0` at index `q`, so does the Newton constant `wCost (f x)`, a
polynomial in `f x`. -/
lemma wG (k : Growth m q 0 f) : Growth m q 0 (fun x => wCost (f x)) := by
  unfold wCost factor
  gpoly

/-- For an index `q > 0` and exponents with `d x ≤ C * m.idx x + N` eventually for some `C`, `N`,
the constant `stride (d x) = 4 ^ (d x + 2)` has rate at most `0` at index `q`. -/
lemma strideG (m : Horizon α) {d : α → ℕ} (H : 0<q)
    (j : ∃ C N : ℕ, ∀ᶠ x in m.along, d x ≤ C*m.idx x+N) :
    Growth m q 0 (fun x => stride (d x)) := by
  obtain ⟨C,N,i⟩ := j
  apply geometric _ _ H
  exact ⟨C,N+2,i.mono fun _ h => by omega⟩

/-- If `1/f` has rate at most `b` at index `q`, `q < u`, and `d x ≤ C * m.idx x + N` eventually for
some `C`, `N`, then `coarse (f x) (d x) = 3 (8192 (d x + 1)² / f x) ^ (d x + 1)` has rate at
most `0` at index `u`. -/
lemma coarseG {d : α → ℕ} (r : Growth m q b (fun x => (f x)⁻¹)) (k : q<u)
    (j : ∃ C N : ℕ, ∀ᶠ x in m.along, d x ≤ C*m.idx x+N) :
    Growth m u 0 (fun x => coarse (f x) (d x)) := by
  have a := (dimension m q j).plus (num m q 1)
  have b := ((num m q 8192).mul (a.power 2)).mdiv r
  obtain ⟨C,N,i⟩ := j
  exact (num m u 3).mul (b.pow_up k ⟨C,N+1,i.mono fun _ h => by omega⟩)

/-- If `1/f` has rate at most `b` at index `q`, `q < u`, and `d x ≤ C * m.idx x + N` eventually for
some `C`, `N`, then the mesh constant `price (f x) (d x) = (64 (d x)² / f x) ^ (d x)` has rate at
most `0` at index `u`. -/
lemma priceUp {d : α → ℕ} (r : Growth m q b (fun x => (f x)⁻¹)) (k : q<u)
    (j : ∃ C N : ℕ, ∀ᶠ x in m.along, d x ≤ C*m.idx x+N) :
    Growth m u 0 (fun x => price (f x) (d x)) :=
  (((num m q 64).mul ((dimension m q j).power 2)).mdiv r).pow_up k j

end Growth
end Scales

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Scales
variable {α : Type*} {m : Horizon α} {q u v : ℕ} {a b c : ℝ}
  {f g h : α → ℝ}

/-- `Dimension m d` says that the natural number `d x` (a number of angles, used as an exponent)
grows at most linearly in the index: there are `C`, `N` with `d x ≤ C * m.idx x + N` eventually
along the horizon. The whole-plane construction adds one angle per stage; the slope `C` leaves room
for constructions that add more. -/
def Dimension (m : Horizon α) (d : α → ℕ) :=
  ∃ C N : ℕ, ∀ᶠ x in m.along, d x ≤ C*m.idx x+N

variable {d : α → ℕ}

/-- Adding a fixed natural number `n` to `d` preserves `Dimension m d`. -/
lemma Dimension.add (j : Dimension m d) (n : ℕ) : Dimension m (fun x => d x+n) := by
  obtain ⟨C,N,i⟩ := j
  exact ⟨C,N+n,i.mono fun _ h => by dsimp;omega⟩

namespace Growth

/-- If `1/f` has rate at most `c` at index `q`, `q < u`, `d` satisfies `Dimension m d` and `g` has
rate at most `a` at index `u`, then `sharp (f x) (g x) (d x) = (1024 g x / f x) * coarse (f x) (d
x)` has rate at most `a` at index `u`. -/
lemma sharpG (r : Growth m q c (fun x => (f x)⁻¹)) (k : q<u) (j : Dimension m d)
    (y : Growth m u a g) : Growth m u a (fun x => sharp (f x) (g x) (d x)) :=
  (y.mul_right ((num m u 1024).div (r.up k))).mul_right (r.coarseG k j)

/-- Rate of the Newton step constant: if `1/f` has rate at most `c` and `K` rate at most `0` at
index `q`, `q < u`, `d` satisfies `Dimension m d`, and `g` has rate at most `a ≥ 0` at index `u`,
then `outlay (f x) (K x) (g x) (d x)` (radius `f x`, constant `K x`, embedding bound `g x`) has rate
at most `a` at index `u`. -/
lemma outlayG {K : α → ℝ}
    (r : Growth m q c (fun x => (f x)⁻¹)) (z : Growth m q 0 K) (k : q<u) (j : Dimension m d)
    (y : Growth m u a g) (p : 0≤a) :
    Growth m u a (fun x => outlay (f x) (K x) (g x) (d x)) := by
  have b := r.entryInv z
  have c := b.coarseG k j
  have s := b.sharpG k j y
  have v := z.zG.up k
  have w := z.wG.up k
  exact (((v.weaken p).plus ((c.mul v).weaken p)).plus (s.mul_right v)).plus
    ((((num m u 8).mul_left s).mul_right w).plus
      (((num m u 4).mul_left s).mul_right (v.power 2)))

/-- If `1/f` has rate at most `c` and `g` rate at most `0` at index `q`, `q < u` and `d` satisfies
`Dimension m d`, then `cover (f x) (g x) (d x) = 3 * price (exitRadius (f x) (g x)) (d x + 1) * (2 *
zCost (g x))` has rate at most `0` at index `u`. -/
lemma coverG (r : Growth m q c (fun x => (f x)⁻¹)) (z : Growth m q 0 g)
    (k : q<u) (j : Dimension m d) :
    Growth m u 0 (fun x => cover (f x) (g x) (d x)) :=
  ((num m u 3).mul ((r.exitInv z).priceUp k (j.add 1))).mul
    ((num m u 2).mul (z.zG.up k))

/-- If `1/f` has rate at most `c` and `K` rate at most `0` at index `q`, `q < u`, `d` satisfies
`Dimension m d` and `g` has rate at most `a` at index `u`, then `stretch (f x) (K x) (g x) (d x)`,
which is `g x` times a derivative loss factor times `cover (f x) (K x) (d x)`, has rate at most `a`
at index `u`. -/
lemma stretchG {K : α → ℝ}
    (r : Growth m q c (fun x => (f x)⁻¹)) (z : Growth m q 0 K) (k : q<u) (j : Dimension m d)
    (y : Growth m u a g) :
    Growth m u a (fun x => stretch (f x) (K x) (g x) (d x)) :=
  y.mul_right (((r.exitInv z).taxG.up k).mul (r.coverG z k j))

/-- Rate of the defect of the trial solution: if `1/f` has rate at most `0`, `R` rate at most `a`,
`B` rate at most `0` and the wavelength `δ` rate at most `b`, all at index `q`, then `Signal.load (f
x) (R x) (B x) (δ x)` (radius, embedding bound, size constant, wavelength) has rate at most
`2 b + a`. -/
lemma loadG {R B δ : α → ℝ} (r : Growth m q 0 (fun x => (f x)⁻¹))
    (p : Growth m q a R) (w : Growth m q 0 B) (t : Growth m q b δ) :
    Growth m q (2*b+a) (fun x => Signal.load (f x) (R x) (B x) (δ x)) := by
  have y := (((p.mul_right r.taxG).mul_right w).mul_right ((num m q 1).plus
    (((num m q 4).mul w).mul w)))
  have j := w.mul_left (w.mul_left y)
  have u := (t.pow 2).times j
  norm_num only [Nat.cast_ofNat] at u
  exact u

/-- Under the hypotheses of `loadG` (`1/f` of rate at most `0`, `R` of rate at most `a`, `B` of rate
at most `0`, `δ` of rate at most `b`, at index `q`), the constant `Signal.strain (f x) (R x) (B x)
(δ x)` has rate at most `b + a`. -/
lemma strainG {R B δ : α → ℝ} (r : Growth m q 0 (fun x => (f x)⁻¹))
    (p : Growth m q a R) (w : Growth m q 0 B) (t : Growth m q b δ) :
    Growth m q (b+a) (fun x => Signal.strain (f x) (R x) (B x) (δ x)) :=
  t.abs.times (p.mul_right (r.taxG.mul (w.mul (w.plus w))))

end Growth
end Scales

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Scales
variable {α : Type*} {m : Horizon α} {q u v : ℕ} {a b c : ℝ}
  {f g h : α → ℝ}

/-- The wavelength `μ = H_19(i) ^ (-c) = level 19 (-c) i` of the wave inserted at index `i` (the
inverse of its frequency); `c` is `1` for the first insertion and `6/5` for a repeat. See (11.4) in
the companion. -/
def wavelength (c : ℝ) := level 19 (-c)
/-- The bound `R = H_19(i) ^ (c - 18/100)` assumed for the embedding (the physical translation
operator) before the insertion with parameter `c`; see (11.4) in the companion. -/
def incoming (c : ℝ) := level 19 (c-18/100)
/-- The bound `M_* = H_19(i) ^ (c + 1/100)` for the embedding after the insertion with parameter
`c`; see (11.4) in the companion. -/
def outgoing (c : ℝ) := level 19 (c+1/100)
/-- The number `H_19(i) ^ (-1/10) = level 19 (-1/10) i`. It serves as the Newton rate `ε` of
`Signal.Fit` in `TrackSize.fit` and as the bound for the error `Signal.impact` in
`TrackSize.error`. -/
def tolerance := level 19 (-1/10)
/-- The bound `H_19(i) ^ (101/100)` stored for the embedding at index `i`. -/
def allowance := level 19 (101/100)

/-- For `c = 1` the old embedding bound is at least one: `1 ≤ incoming 1 i`. -/
lemma first_in (i : ℕ) : 1 ≤ incoming 1 i := by
  nth_rw 1 [← level_zero 19 i]
  exact ((level_mono 19 i) (by norm_num : (0:ℝ) < 1-18/100)).le

/-- For `c = 1` the new embedding bound is the stored one: `outgoing 1 i = allowance i`. -/
lemma first_out (i : ℕ) : outgoing 1 i = allowance i := by
  unfold outgoing allowance
  norm_num

/-- The stored bound fits the input of an insertion with `c = 6/5`: `allowance i ≤ incoming (6/5)
i`, since `101/100 < 6/5 - 18/100`. -/
lemma next_in (i : ℕ) : allowance i ≤ incoming (6/5) i :=
  ((level_mono 19 i) (by norm_num : (101:ℝ)/100 < 6/5-18/100)).le

/-- The output of an insertion with `c = 6/5` fits the bound stored at the next index: `outgoing
(6/5) i ≤ allowance (i+1)`, since `6/5 + 1/100 < (101/100) * (6/5)` and `λ_19 = 6/5`. -/
lemma next_out (i : ℕ) : outgoing (6/5) i ≤ allowance (i+1) := by
  rw [allowance,level_succ]
  exact ((level_mono 19 i) (show 6/5+1/100 < 101/100*ratio 19 by norm_num [ratio])).le

/-- The rates assumed before an insertion, for four functions of the auxiliary variables: the
radius `r`, the size constant `B` (the constant `A` of `Signal.Flight`, `A_0` in the companion),
the admissibility constant `K` and the number of angles `d`. These are the arguments `r`, `A`, `K`,
`d` of `Signal.Fit`. -/
structure TrackSize (m : Horizon α) (r B K : α → ℝ) (d : α → ℕ) : Prop where
  /-- The reciprocal of the radius has rate at most `1` at index `18`. -/
  radius : Growth m 18 1 (fun x => (r x)⁻¹)
  /-- The size constant `B` has rate at most `0` at index `17`. -/
  data : Growth m 17 0 B
  /-- Eventually the constant `K` equals `scale 17 (m.idx x) = H_17(i)`. -/
  cap : ∀ᶠ x in m.along, K x = scale 17 (m.idx x)
  /-- The number of angles grows at most linearly in the index (`Dimension`). -/
  count : Dimension m d

namespace TrackSize
variable {r B K : α → ℝ} {d : α → ℕ} (s : TrackSize m r B K d)
open Growth
include s

/-- Under `TrackSize`, the reciprocal of the radius has rate at most `0` at index `19`. -/
lemma radius' : Growth m 19 0 (fun x => (r x)⁻¹) := s.radius.up (by decide)
/-- Under `TrackSize`, the size constant `B` has rate at most `0` at index `19`. -/
lemma data' : Growth m 19 0 B := s.data.up (by decide)
/-- Under `TrackSize`, the constant `K` has rate at most `0` at index `18`. -/
lemma cap' : Growth m 18 0 K := ((self_scale m 17).up (by decide : 17<18)).transfer s.cap
/-- Under `TrackSize`, the constant `K` has rate at most `0` at index `19`. -/
lemma cap19 : Growth m 19 0 K := s.cap'.up (by decide)

/-- Under `TrackSize`, for every real `c` the constant `Signal.strain` evaluated at radius `r`,
embedding bound `incoming c`, size constant `B` and wavelength `wavelength c` has rate at most
`-18/100` at index `19`. -/
lemma strain (c : ℝ) : Growth m 19 (-18/100) (fun x =>
    Signal.strain (r x) (incoming c (m.idx x)) (B x) (wavelength c (m.idx x))) :=
  (s.radius'.strainG (grow _ _ _) s.data' (grow _ _ _)).weaken (by linarith)

/-- Under `TrackSize`, for every real `c` the defect bound `Signal.load` evaluated at radius `r`,
embedding bound `incoming c`, size constant `B` and wavelength `wavelength c` has rate at most
`-c - 18/100` at index `19`. -/
lemma load (c : ℝ) : Growth m 19 (-c-18/100) (fun x =>
    Signal.load (r x) (incoming c (m.idx x)) (B x) (wavelength c (m.idx x))) :=
  (s.radius'.loadG (grow _ _ _) s.data' (grow _ _ _)).weaken (by linarith)

/-- Under `TrackSize` and for `c ≥ 1`, the increment `Signal.added r (incoming c) B K (wavelength c)
= |δ| B³ + 2 zCost K * Signal.load ...` of the energy bounds (with `δ = wavelength c`) has rate at
most `-1` at index `19`. -/
lemma added (hc : 1≤c) : Growth m 19 (-1) (fun x =>
    Signal.added (r x) (incoming c (m.idx x)) (B x) (K x) (wavelength c (m.idx x))) :=
  ((grow m 19 (-c)).abs.mul_right (s.data'.mul (s.data'.mul s.data'))).plus_le
    ((num m 19 2).mul_left (s.cap19.zG.mul_left (s.load c))) (by linarith) (by linarith)

end TrackSize
end Scales

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Scales
variable {α : Type*} {m : Horizon α} {q u v : ℕ} {a b c : ℝ}
  {f g h : α → ℝ}

namespace TrackSize
variable {r B K : α → ℝ} {d : α → ℕ} (s : TrackSize m r B K d)
open Growth
include s

/-- Under `TrackSize` and for `c ≥ 1`, the product of the Newton constant `outlay (r/2) K (outgoing
c) (d+1)` with the defect bound `Signal.load r (incoming c) B (wavelength c)` has rate at most
`-17/100` at index `19`. -/
lemma outlay_load (hc : 1≤c) : Growth m 19 (-17/100) (fun x =>
    outlay (r x/2) (K x) (outgoing c (m.idx x)) (d x+1) *
    Signal.load (r x) (incoming c (m.idx x)) (B x) (wavelength c (m.idx x))) := by
  have b := s.cap'
  have z := s.radius
  exact (((z.halfInv.outlayG b (by decide : 18<19) (s.count.add 1)
    (grow m 19 (c+1/100)) (by linarith))).times (s.load c)).weaken (by linarith)

/-- Under `TrackSize`, for every real `c` the constant `Signal.discrepancy r (incoming c) B K
(outgoing c) (wavelength c) d`, which is `Signal.strain` plus `stretch (r/2) K (outgoing c) (d+1)`
times `Signal.load`, has rate at most `-17/100` at index `19`. -/
lemma discrepancy (c : ℝ) : Growth m 19 (-17/100) (fun x =>
    Signal.discrepancy (r x) (incoming c (m.idx x)) (B x) (K x) (outgoing c (m.idx x))
      (wavelength c (m.idx x)) (d x)) := by
  have z := s.radius
  have y := z.halfInv.stretchG s.cap' (by decide : 18<19) (s.count.add 1)
    (grow m 19 (c+1/100))
  exact (s.strain c).plus_le (y.times (s.load c)) (by norm_num) (by linarith)

/-- Under `TrackSize`, for every real `c` the error `Signal.impact = e + 4 (Signal.principal B + e)
e`, with `e` the discrepancy of `TrackSize.discrepancy`, has rate at most `-17/100` at index `19`.
-/
lemma impact (c : ℝ) : Growth m 19 (-17/100) (fun x =>
    Signal.impact (r x) (incoming c (m.idx x)) (B x) (K x) (outgoing c (m.idx x))
      (wavelength c (m.idx x)) (d x)) := by
  have j := s.discrepancy c
  exact j.plus (((num m 19 4).mul (s.data'.mainG.plus
    (j.weaken (by norm_num : (-17:ℝ)/100≤0)))).mul_left j)

end TrackSize
end Scales

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Scales
variable {α : Type*} {m : Horizon α} {q u v : ℕ} {a b c : ℝ}
  {f g h : α → ℝ}

namespace TrackSize
variable {r B K : α → ℝ} {d : α → ℕ} (s : TrackSize m r B K d)
open Growth
include s

/-- Under `TrackSize`, the constant `K` is eventually positive. -/
lemma cap_pos : ∀ᶠ x in m.along, 0<K x := by
  filter_upwards [s.cap] with x h
  rw [h]
  exact scale_pos _ _

/-- Under `TrackSize`, the constant `K` tends to infinity along the horizon. -/
lemma cap_large : Tendsto K m.along atTop :=
  (m.huge 17 zero_lt_one).congr' (s.cap.mono fun _ h => h.symm)

/-- Under `TrackSize`, eventually `Signal.principal (B x) ≤ K x / 16`. -/
lemma principal_le : ∀ᶠ x in m.along, Signal.principal (B x) ≤ K x/16 := by
  have a := s.data.mainG.mul_right (num _ _ 16)
  filter_upwards [a.upper zero_lt_one,s.cap] with x h k
  rw [k,le_div_iff₀ (by norm_num : 0<(16:ℝ))]
  exact h

/-- The smallness conditions of the insertion hold eventually: under `TrackSize` and for `c ≥ 1`,
eventually along the horizon `Signal.Fit` holds at radius `r`, with size constant `B`, old embedding
bound `incoming c`, constant `K`, `d` angles, wavelength `wavelength c`, new embedding bound
`outgoing c` and Newton rate `tolerance`. This is the verification of Section 11.4 of the companion
("Wavelength versus correction cost"). -/
lemma fit (hc : 1≤c) : ∀ᶠ x in m.along, Signal.Fit (r x) (B x)
    (incoming c (m.idx x)) (K x) (d x) (wavelength c (m.idx x))
    (outgoing c (m.idx x)) (tolerance (m.idx x)) := by
  have j := s.outlay_load hc
  have z := s.strain c
  have u := s.cap_pos
  have y : ∀ᶠ x in m.along, 0 < margin (K x/2) ∧ 0 < margin (K x) := by
    filter_upwards [u] with x h
    unfold margin
    constructor <;> positivity
  have w := ((inv_level m 19 (-c)).mul_right ((num _ _ 2).mul s.data')).upper
    (show - -c<c+1/100 by linarith)
  have a := z.compare s.cap19.marginHalf (by norm_num) (y.mono fun _ h => h.1)
  have b := ((num _ _ 2).mul_left j).compare s.cap19.marginInv
    (by norm_num) (y.mono fun _ h => h.2)
  have v := ((strideG m (by decide : 0<19) (d:=fun x => d x+1)
    (s.count.add 1)).mul_left j).upper (by norm_num : (-17:ℝ)/100 < -1/10)
  have e := (grow m 19 (-1/10)).le_const (by norm_num) (by norm_num : 0<(1:ℝ)/2)
  filter_upwards [z.le_const (by norm_num) zero_lt_one,s.principal_le,
    s.cap_large.eventually (eventually_ge_atTop 16),w,a,b,v,e] with x l p h i m' n f o
  rw [← mul_assoc] at f
  exact ⟨level_pos _ _ _,max_le ((level_mono 19 (m.idx x))
    (show c-18/100<c+1/100 by linarith)).le i,by linarith only [l,p,h],m',
    level_pos _ _ _,o,f,n⟩

/-- Under `TrackSize`, for every real `c`, eventually the error `Signal.impact r (incoming c) B K
(outgoing c) (wavelength c) d` is at most `tolerance (m.idx x) = H_19(i) ^ (-1/10)`. -/
lemma error (c : ℝ) : ∀ᶠ x in m.along,
    Signal.impact (r x) (incoming c (m.idx x)) (B x) (K x) (outgoing c (m.idx x))
      (wavelength c (m.idx x)) (d x) ≤ tolerance (m.idx x) :=
  (s.impact c).upper (by norm_num : (-17:ℝ)/100 < -1/10)

end TrackSize
end Scales

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Scales
variable {α : Type*} {m : Horizon α} {q u v : ℕ} {a b c : ℝ}
  {f g h : α → ℝ}

/-- A function that is eventually bounded in absolute value by a constant `b` has rate at most `0`
at every index `q`. -/
lemma Growth.bound (h : ∀ᶠ x in m.along, |f x| ≤ b) (q : ℕ) :
    Growth m q 0 f :=
  (Growth.num m q b).upto (h.mono fun _ u => u.trans (le_abs_self _))

/-- A function of strictly negative rate at some index `q` has rate at most `0` at every index `u`
(larger or smaller), because it is eventually bounded by `1`. -/
lemma Growth.earlier (i : Growth m q a f) (y : a<0) (u : ℕ) :
    Growth m u 0 f := by
  apply Growth.bound (b:=1)
  filter_upwards [i _ y] with x h
  rwa [level_zero] at h

namespace TrackSize
variable {r B K : α → ℝ} {d : α → ℕ} (s : TrackSize m r B K d)
open Growth
include s

/-- Under `TrackSize`, for every real `c`, eventually `Signal.discrepancy r (incoming c) B K
(outgoing c) (wavelength c) d ≤ 1`. -/
lemma discrepancy_small (c : ℝ) :
    ∀ᶠ x in m.along, Signal.discrepancy (r x) (incoming c (m.idx x)) (B x) (K x)
      (outgoing c (m.idx x)) (wavelength c (m.idx x)) (d x) ≤ 1 := by
  simpa only [level_zero] using (s.discrepancy c).upper (by norm_num : (-17:ℝ)/100<0)

/-- The output radius fits: under `TrackSize`, let `z` have rate at most `a` and `1/r` rate at most
`b` at index `18`, with `a + b < 0`, and let `r` be eventually positive. Then for every real `c`,
eventually `z x ≤ Signal.landing (r x) (K x)` and `z x / Signal.landing (r x) (K x) *
(Signal.principal (B x) + Signal.discrepancy ...) ≤ 1`, the discrepancy being that of
`TrackSize.discrepancy`. -/
lemma ends {z : α → ℝ} (i : Growth m 18 a z)
    (u : Growth m 18 b (fun x => (r x)⁻¹)) (h : a+b < 0) (c : ℝ)
    (p : ∀ᶠ x in m.along, 0 < r x) :
    ∀ᶠ x in m.along, z x ≤ Signal.landing (r x) (K x) ∧
      z x / Signal.landing (r x) (K x) *
        (Signal.principal (B x)+ Signal.discrepancy (r x) (incoming c (m.idx x))
        (B x) (K x) (outgoing c (m.idx x)) (wavelength c (m.idx x)) (d x)) ≤ 1 := by
  have w := u.landingInv s.cap'
  have t := i.mdiv w
  have y := t.mul_right ((s.data.mainG.up (by decide : 17<18)).plus
    ((s.discrepancy c).earlier (by norm_num) 18))
  have l : ∀ᶠ x in m.along, 0 < Signal.landing (r x) (K x) := by
    filter_upwards [s.cap_large.eventually (eventually_ge_atTop 1),p] with x j v
    exact half_pos (exitRadius_pos (half_pos v) j)
  exact (i.compare w (by linarith) l).and (y.le_const (by linarith) zero_lt_one)

end TrackSize
end Scales

end
end BoussinesqWholePlane.Fiber
