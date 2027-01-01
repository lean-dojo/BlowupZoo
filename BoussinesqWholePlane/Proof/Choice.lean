/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Scales

/-!
# One choice of scales for every insertion

Throughout, `H_q(i) = exp(λ_q ^ i)` with `λ_q = (101 + q) / 100` is `Scales.scale q i`, and
`Growth m q a f` ("`f` has rate at most `a` at index `q`") means that for every `b > a` one has
`|f| ≤ H_q(i) ^ b` eventually along the horizon `m`, i.e. as the stage index `i` tends to
infinity, uniformly in all other data.

This module fixes the numerical size of the parameters of a stage of the construction (speed,
Gevrey radii, size, frame and physical bounds, widths, wavelength, error tolerance) as explicit
functions of the stage index `i`, constrains the remaining data of the stage (inclination, end
time, number of angles) in the structure `Slot`, and proves that the finite list of numerical
hypotheses needed by the first insertion into the fluid at rest and by every repeat insertion
holds simultaneously for every sufficiently large `i` and every slot of that index. This is
what allows a single initial index to be chosen (`Start` in `Proof/Steps.lean`) and the sequence
of exact solutions to be built by recursion there.

## Main definitions

* `allotted`, `quota`, `previous`, `motionBound`, `reserve`: the stage bounds
  `1 - 2^(-i)`, `2^(-(i+5))`, `H_18(i)^(-1)`, `H_12(i)^3`, `8 * H_13(i)^2`.
* `reach`, `width`, `site`, `dip`: the radius `r_mid = r / H_16`, the width `b_0 = r_mid / H_16`,
  the radius `r_in = b_0 / 16` and the slope bound `L_0 = 4 * b_0` derived from an old radius `r`.
* `Schedule`: growth-rate hypotheses on the inputs of one insertion, along a horizon.
* `Ticket`: the pointwise numerical hypotheses of one insertion that follow from a `Schedule`.
* `Slot`: the admissible data of a stage (index, number of angles, cycle) and its horizon
  `Slot.horizon`, along which the index tends to infinity.
* `Slot.FirstReady`, `Slot.RepeatReady`: the post-insertion conditions `Rest.SeedFit` and
  `RepeatFit` evaluated at the chosen scales.
* `Slot.Plan`: the complete list of numerical conditions used at a stage.
* `Slot.later`: the slot of the next stage.

## Main results

* `Schedule.ticket`: a `Schedule` eventually yields a `Ticket`.
* `Slot.initial`, `Slot.repeated`: the schedules of the first and of the repeat insertion.
* `Slot.factor_wins`: eventually `H_20(i) ≤ exp (1 / (32 * √δ))`.
* `Slot.eventually_ready`, `Slot.ready`: every slot of sufficiently large index has a `Plan`.
* `Slot.seed`: slots with start time zero, no angles and arbitrarily large index exist.

This formalizes Section 11 of the proof companion (pages 49-53): the stage bounds of 11.2, the
widths and coefficients of 11.3, the wavelength bookkeeping of 11.4 and the existence of a
first slot from 11.5.
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Scales
variable {α : Type*} {m : Horizon α} {q u v : ℕ} {a b c : ℝ}
  {f g h : α → ℝ}

open Growth
variable {r T R G W H e : α → ℝ} {d : α → ℕ}

/-- The value `1 - 2^(-i)` allowed at stage `i` for both the initial-speed constant and the
pressure constant of the current solution (the `M` and `H` of its `Budget`). It increases
to `1`, and consecutive values differ by `2^(-(i+1))`. -/
def allotted (i : ℕ) := 1-(1/2:ℝ)^i
/-- The pressure allowance `σ = 2^(-(i+5))` of stage `i`. -/
def quota (i : ℕ) := (1/2:ℝ)^(i+5)
/-- The factor `H_16(i)^(-1) = exp (-(117/100)^i)` by which a radius is reduced, applied
twice in passing from the old radius to the width of the inserted wave. -/
def shrink (i : ℕ) := level 16 (-1) i
/-- The Gevrey radius `H_18(i)^(-1) = exp (-(119/100)^i)` of the solution of stage `i` (the
radius of its `Station` in `Proof/Steps.lean`); it is the old radius of the repeat insertion. -/
def previous (i : ℕ) := level 18 (-1) i
/-- The intermediate radius `r_mid = r * H_16(i)^(-1)` obtained from an old radius `r`; it is
the Gevrey radius at which the beam of the next wave is controlled (`Beam.Control`). -/
def reach (r : ℝ) (i : ℕ) := r*shrink i
/-- The width `b_0 = r_mid * H_16(i)^(-1) = r * H_16(i)^(-2)` of the cutoff (mask and periodic
bump) of the inserted wave, for an old radius `r` at stage `i`. -/
def width (r : ℝ) (i : ℕ) := reach r i * shrink i
/-- The Gevrey radius `r_in = b_0 / 16` of the cutoffs, at which the insertion is performed,
where `b_0 = width r i`. -/
def site (r : ℝ) (i : ℕ) := width r i / 16
/-- The slope bound `L_0 = 4 * b_0` attached to the width `b_0 = width r i`: the allowed negative
part of the slope of the wave profile (the `L` of `Suit`). -/
def dip (r : ℝ) (i : ℕ) := 4*width r i
/-- The bound `H_12(i)^3 = exp (3 * (113/100)^i)` on the physical quantities (velocity,
pressure and heat entries of a scene, the `W` of `Scene.RealSize`) at stage `i`. -/
def motionBound (i : ℕ) := level 12 3 i
/-- The bound `R_0 = 8 * H_13(i)^2` on the old material and carrier data used in a repeat
insertion at stage `i`. -/
def reserve (i : ℕ) := 8*(scale 13 i)^2

/-- The pressure allowance `quota i = 2^(-(i+5))` is positive. -/
lemma quota_pos (i : ℕ) : 0<quota i := by unfold quota;positivity
/-- The pressure allowance satisfies `quota i ≤ 1/32`. -/
lemma quota_le (i : ℕ) : quota i ≤ 1/32 := by
  rw [quota,pow_add]
  have k : (1/2:ℝ)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  norm_num
  linarith

/-- `allotted i = 1 - 2^(-i)` is nonnegative. -/
lemma allotted_nn (i : ℕ) : 0 ≤ allotted i :=
  sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
/-- `allotted i = 1 - 2^(-i)` is at most `1`. -/
lemma allotted_le (i : ℕ) : allotted i ≤ 1 := sub_le_self _ (by positivity)

/-- For every index `q > 0` the reciprocal `2^(i+5)` of the pressure allowance has rate at
most `0` at index `q` along any horizon: it is eventually below every positive power of
`H_q(i)`. -/
lemma quota_growth (m : Horizon α) (k : 0<q) :
    Growth m q 0 (fun x => (quota (m.idx x))⁻¹) := by
  simp only [quota,← inv_pow]
  exact geometric _ _ k ⟨1,5,Eventually.of_forall fun _ => by omega⟩

/-- The radius reduction factor `shrink i = H_16(i)^(-1)` is positive. -/
lemma shrink_pos (i : ℕ) : 0<shrink i := level_pos _ _ _
/-- The radius reduction factor `shrink i = H_16(i)^(-1)` is at most `1`. -/
lemma shrink_le (i : ℕ) : shrink i ≤ 1 :=
  ((level_mono 16 i) (by norm_num : (-1:ℝ) < 0)).le.trans (level_zero _ _).le

/-- The stage radius `previous i = H_18(i)^(-1)` is positive. -/
lemma previous_pos (i : ℕ) : 0<previous i := level_pos _ _ _
/-- The stage radius `previous i = H_18(i)^(-1)` is at most `1`. -/
lemma previous_le (i : ℕ) : previous i ≤ 1 :=
  ((level_mono 18 i) (by norm_num : (-1:ℝ) < 0)).le.trans (level_zero _ _).le

/-- If `r > 0` eventually along the horizon `m`, the ratio `reach r i / r` of the intermediate
radius to the old radius (which equals `H_16(i)^(-1)`) has rate at most `-1` at index 16. -/
lemma Growth.shrink_ratio (m : Horizon α) (p : ∀ᶠ x in m.along, 0 < r x) :
    Growth m 16 (-1) (fun x => reach (r x) (m.idx x) / r x) :=
  (grow _ _ _).transfer (p.mono fun x i => show r x * shrink (m.idx x) / r x = _
    from mul_div_cancel_left₀ _ i.ne')

/-- If `r > 0` eventually along the horizon `m`, the ratio `width r i / reach r i` of the width
to the intermediate radius (which equals `H_16(i)^(-1)`) has rate at most `-1` at index 16. -/
lemma Growth.width_ratio (m : Horizon α) (p : ∀ᶠ x in m.along, 0 < r x) :
    Growth m 16 (-1) (fun x => width (r x) (m.idx x) / reach (r x) (m.idx x)) := by
  apply (grow m 16 (-1)).transfer
  filter_upwards [p] with x i
  exact mul_div_cancel_left₀ _ (mul_pos i (shrink_pos _)).ne'

/-- If the reciprocal `1 / r` of the old radius has rate at most `a` at index 18, then so does
the reciprocal of the insertion radius `site r i = r * H_16(i)^(-2) / 16`: the loss
`16 * H_16(i)^2` has rate at most `0` at index 18. -/
lemma Growth.site_inv (i : Growth m 18 a (fun x => (r x)⁻¹)) :
    Growth m 18 a (fun x => (site (r x) (m.idx x))⁻¹) := by
  have k := (inv_level m 16 (-1)).up (by decide : 16<18)
  exact ((i.inv_mul k).inv_mul k).inv_div (num _ _ _)

/-- If `0 < r ≤ 1` eventually along the horizon `m`, the slope bound
`dip r i = 4 * r * H_16(i)^(-2)` has rate at most `-1` at index 16. -/
lemma Growth.dip_small (m : Horizon α) (p : ∀ᶠ x in m.along, 0 < r x ∧ r x ≤ 1) :
    Growth m 16 (-1) (fun x => dip (r x) (m.idx x)) := by
  have o := (num m 16 1).via (g:=r) (p.mono (fun _ h => ⟨h.1.le,h.2⟩))
  have y := o.mul_left (grow m 16 (-1))
  exact (num m 16 4).mul_left ((y.weaken (by norm_num : (-1:ℝ)≤0)).mul_left (grow _ _ _))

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

open Growth
variable {r T R G W H e : α → ℝ} {d : α → ℕ}

/-- Growth-rate hypotheses, along a horizon `m`, on the inputs of one insertion performed at
scale index `q`: `r` is the old Gevrey radius, `T` the end time, `R` the bound on the old material
and carrier data, `G` the bound on the central gain, `W` the bound on the old velocity gradient,
`H` the lower-bound constant of the old pressure matrix, `e` the bound on the amplitude of the
wave and `d` the number of angles. The lemmas of the `Schedule` namespace derive from it the
numerical conditions of the insertion, eventually along `m` (collected in `Schedule.ticket`); the
two instances are `Slot.initial` (first insertion) and `Slot.repeated` (repeat insertion). -/
structure Schedule (m : Horizon α) (q : ℕ) (r T R G W H e : α → ℝ) (d : α → ℕ) : Prop where
  /-- The scale index `q` exceeds 9, the index of the speed scale `H_9`. -/
  low : 9 < q
  /-- The scale index `q` is below 15, so that `q + 1 < 16 < 17`. -/
  high : q < 15
  /-- Eventually the old radius satisfies `0 < r ≤ 1`. -/
  radii : ∀ᶠ x in m.along, 0 < r x ∧ r x ≤ 1
  /-- Eventually the end time satisfies `0 < T ≤ 1/8`. -/
  times : ∀ᶠ x in m.along, 0 < T x ∧ T x ≤ 1/8
  /-- The reciprocal `1 / T` of the end time has rate at most `0` at index `q`. -/
  inverse : Growth m q 0 (fun x => (T x)⁻¹)
  /-- Eventually the old pressure constant satisfies `H ≤ 1`. -/
  pres : ∀ᶠ x in m.along, H x ≤ 1
  /-- The bound `R` on the old material and carrier data has rate at most `0` at index `q`. -/
  wave : Growth m q 0 R
  /-- The bound `G` on the central gain has rate at most `0` at index `q`. -/
  gain : Growth m q 0 G
  /-- The bound `W` on the old velocity gradient has rate at most `0` at index 16. -/
  cost : Growth m 16 0 W
  /-- The amplitude bound `e` has rate at most `0` at index 16. -/
  amp : Growth m 16 0 e
  /-- The number of angles grows at most linearly in the index: `d ≤ C * i + N`
  eventually, for some `C`, `N`. -/
  dim : Dimension m d

namespace Schedule
variable (s : Schedule m q r T R G W H e d)
include s

/-- Under a schedule the end time `T` has rate at most `0` at index `q` (it is eventually in
`(0, 1/8]`). -/
lemma span : Growth m q 0 T :=
  (num _ _ (1/8)).via (s.times.mono fun _ h => ⟨h.1.le,h.2⟩)
/-- Under a schedule the ray bound `rayPrice T R`, a polynomial in the end time and the old
bound `R`, has rate at most `0` at index `q`. -/
lemma rayCost : Growth m q 0 (fun x => rayPrice (T x) (R x)) := s.span.ray s.wave
/-- Under a schedule, eventually `rayPrice T R * G ≤ H_q(i)`: the ray bound times the bound on
the central gain fits under the scale `H_q`. -/
lemma gauge : ∀ᶠ x in m.along, rayPrice (T x) (R x)*G x ≤ scale q (m.idx x) :=
  (s.rayCost.mul s.gain).upper zero_lt_one
/-- The scale index of a schedule satisfies `q < 16`. -/
lemma lt : q<16 := s.high.trans (by decide)
/-- Under a schedule, eventually
`3 * Transverse.price T (constant (rayPrice T R)) * (3 * (reach r i / r * arc R)) ≤ 1/2`,
where `Transverse.price` bounds the solution operator of the transverse scalar equation and
`r_mid = reach r i`: this bound times the ratio `r_mid / r` and the polynomial `arc R` is small.
It becomes the field `start` of a `Ticket`, the smallness hypothesis of `Active.launch` and
`Rest.launch` at radius `s = r_mid`. -/
lemma start : ∀ᶠ x in m.along,
    3*Transverse.price (T x) (Transverse.Positive.constant (rayPrice (T x) (R x))) *
      (3*(reach (r x) (m.idx x) /r x * arc (R x))) ≤ 1/2 := by
  have k := (s.span.priceG s.rayCost).up s.lt
  have y := (Growth.shrink_ratio m (s.radii.mono fun _ h => h.1)).mul_right (s.wave.arcG.up s.lt)
  exact (((num _ _ 3).mul k).mul_left ((num _ _ 3).mul_left y)).le_const
    (by norm_num) (by norm_num)

/-- Under a schedule, eventually the four smallness conditions of `Width` hold for the end
time `T`, ray bound `rayPrice T R`, old bounds `arc R` and `R`, scale `H_q(i)`, radius
`r_mid = reach r i`, amplitude bound `e`, width `b_0 = width r i` and tolerance `quota i`:
each is a quantity of rate at most `0` at index 16 times the ratio `b_0 / r_mid = H_16(i)^(-1)`. -/
lemma cover : ∀ᶠ x in m.along,
    Width (T x) (rayPrice (T x) (R x)) (arc (R x)) (R x) (scale q (m.idx x))
      (reach (r x) (m.idx x)) (e x) (width (r x) (m.idx x)) (quota (m.idx x)) := by
  have t := s.span.up s.lt
  have k := s.rayCost.up s.lt
  have y := s.wave.up s.lt
  have z := (self_scale m q).up s.lt
  have j := Growth.width_ratio m (s.radii.mono fun _ h => h.1)
  have n := ((t.chargeG k y.arcG).mul_left j).le_const (by norm_num) (by norm_num : 0<(1:ℝ)/2)
  have b := (k.mul_left (y.arcG.mul_left j)).le_const (by norm_num) zero_lt_one
  have v := (y.wingG.mul_left j).le_const (by norm_num) zero_lt_one
  have a := ((t.torqueG k y.arcG z y s.amp).mul_left j).compare
    (quota_growth m (by decide : 0<16)) (by norm_num) (Eventually.of_forall fun _ => quota_pos _)
  filter_upwards [n,b,v,a] with x h p u w
  refine ⟨?_,p,u,w⟩
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact h

/-- Under a schedule, eventually `dip r i * pressureCost G W T ≤ quota i`: the slope bound
`L_0` times the pressure cost `4 * G + 64 * G * T * W` is within the pressure allowance. -/
lemma pressure : ∀ᶠ x in m.along, dip (r x) (m.idx x) * pressureCost (G x) (W x) (T x)
    ≤ quota (m.idx x) :=
  ((Growth.dip_small m s.radii).mul_right
    ((s.gain.up s.lt).pressureG s.cost (s.span.up s.lt))).compare
    (quota_growth m (by decide : 0<16)) (by norm_num) (Eventually.of_forall fun _ => quota_pos _)

end Schedule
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

open Growth
variable {r T R G W H e : α → ℝ} {d : α → ℕ}

namespace Schedule
variable (s : Schedule m q r T R G W H e d)
include s

/-- Under a schedule, eventually all conditions of `Suit` hold for the end time `T`, the ray
bound `rayPrice T R`, the old bound `R`, the scales `A = H_q(i)` and `N = H_9(i)`, the radius
`reach r i`, the width `width r i`, the amplitude bound `e`, the slope bound `dip r i`, the
tolerance `quota i` and `d` angles. These are `Schedule.cover` together with `0 ≤ quota i`,
`0 < width ≤ 1/4`, `4 * width ≤ dip ≤ 1`, `width / 16 ≤ reach`, `R ≤ H_q(i)`, `4 ≤ H_q(i)` and the
cutoff costs `Bump.cost ^ (d + 2) ≤ H_9(i)` and `8 * Bump.cost ≤ H_9(i)`. -/
lemma suit : ∀ᶠ x in m.along, Suit (T x) (rayPrice (T x) (R x)) (R x)
    (scale q (m.idx x)) (scale 9 (m.idx x)) (reach (r x) (m.idx x))
    (width (r x) (m.idx x)) (e x) (dip (r x) (m.idx x)) (quota (m.idx x)) (d x) := by
  have v := (Growth.dip_small m s.radii).le_const (by norm_num) zero_lt_one
  have i := (geometric m Bump.cost (by decide : 0<9) (d:=fun x => d x+2)
    (s.dim.add 2)).upper zero_lt_one
  have y := (m.huge q zero_lt_one).eventually (eventually_ge_atTop 4)
  have z := (m.huge 9 zero_lt_one).eventually (eventually_ge_atTop (8*Bump.cost))
  filter_upwards [s.radii,s.cover,v,i,s.wave.upper zero_lt_one,y,z] with x h a k l b t o
  have p : 0<reach (r x) (m.idx x) := mul_pos h.1 (shrink_pos _)
  have w : 0<width (r x) (m.idx x) := mul_pos p (shrink_pos _)
  have j : width (r x) (m.idx x) ≤ reach (r x) (m.idx x) :=
    mul_le_of_le_one_right p.le (shrink_le _)
  unfold dip at k
  exact ⟨(quota_pos _).le,w,by linarith,le_rfl,k,by linarith,a,b,t,l,o⟩

/-- Under a schedule, eventually
`soundCost T (rayPrice T R) (H_q(i)) (H_9(i)) ≤ H_(q+1)(i)`: the bound on the inserted wave
built from data of size `H_q` and cutoff costs of size `H_9` fits under the next scale. -/
lemma price : ∀ᶠ x in m.along,
    soundCost (T x) (rayPrice (T x) (R x)) (scale q (m.idx x)) (scale 9 (m.idx x))
      ≤ scale (q+1) (m.idx x) := by
  have k : q < q+1 := Nat.lt_succ_self q
  exact ((s.span.up k).soundG (s.rayCost.up k) ((self_scale _ _).up k)
    ((self_scale _ _).up (s.low.trans k))).upper zero_lt_one

/-- Under a schedule, eventually `8 * (Signal.principal (H_(q+1)(i)))^2 ≤ (H_17(i) / 4)^2`,
where `Signal.principal A = A + 2 * A^3`; this holds because `q + 1 < 17`. -/
lemma ceiling : ∀ᶠ x in m.along, 8*(Signal.principal (scale (q+1) (m.idx x)))^2
    ≤ (scale 17 (m.idx x)/2/2)^2 := by
  have i := s.high
  have y := (self_scale m (q+1)).up (by omega : q+1<17)
  have j := ((num _ _ 128).mul (y.mainG.power 2)).upper zero_lt_one
  filter_upwards [j] with x h
  change 128*Signal.principal (scale (q+1) (m.idx x))^2 ≤ scale 17 (m.idx x) at h
  nlinarith only [h,scale_ge 17 (m.idx x),sq_nonneg (scale 17 (m.idx x)-1)]

/-- Under a schedule, eventually all conditions of `Sprout.Terms` hold for the end time `T`,
ray bound `rayPrice T R`, scales `A = H_q(i)`, `N = H_9(i)`, `B = H_(q+1)(i)`, `K = H_17(i)`, the
gain `G`, the old bounds `W` and `H`, the tolerance `quota i` and the slope bound `dip r i`: these
are `H_q ≤ H_(q+1)`, `Schedule.price`, `Schedule.pressure`, `2 ≤ K`, `4 * T ≤ K`, `1 ≤ K * T`,
`Schedule.ceiling` and `2 * (2 * T)^2 * (H + 2 * quota i) ≤ 1`. -/
lemma terms : ∀ᶠ x in m.along, Sprout.Terms (T x) (rayPrice (T x) (R x))
    (scale q (m.idx x)) (scale 9 (m.idx x)) (scale (q+1) (m.idx x)) (scale 17 (m.idx x))
    (G x) (W x) (H x) (quota (m.idx x)) (dip (r x) (m.idx x)) := by
  have a := ((self_scale m q).up (Nat.lt_succ_self q)).upper zero_lt_one
  have b := ((num m 17 4).mul (s.span.up (s.lt.trans (by decide : 16<17)))).upper zero_lt_one
  have v := (s.inverse.up (s.lt.trans (by decide : 16<17))).upper zero_lt_one
  have t := (m.huge 17 zero_lt_one).eventually (eventually_ge_atTop 2)
  filter_upwards [a,s.price,s.pressure,t,b,v,s.ceiling,s.pres,s.times] with x k l y j u o w z p
  refine ⟨k,l,y,j,u,?_,w,?_⟩
  · rw [← div_le_iff₀ p.1,one_div]
    exact o
  have c : (2*T x)^2 ≤ (1/4:ℝ)^2 := by
    gcongr
    · linarith [p.1]
    linarith [p.2]
  have h : H x + 2*quota (m.idx x) ≤ 2 := by linarith [quota_le (m.idx x)]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0≤2*(2*T x)^2)).trans (by linarith)

/-- Under a schedule whose old radius has reciprocal of rate at most `1` at index 18, the
insertion radius `site r i`, the data bound `H_(q+1)(i)`, the cap `H_17(i)` and the number of
angles `d` satisfy `TrackSize`: `1 / site r i` has rate at most `1` at index 18, `H_(q+1)(i)` has
rate at most `0` at index 17, and `d` satisfies `Dimension`. These are the hypotheses of the
wavelength and correction estimates `TrackSize.fit`, `TrackSize.error` of `Proof/Scales.lean`. -/
lemma sized (u : Growth m 18 1 (fun x => (r x)⁻¹)) :
    TrackSize m (fun x => site (r x) (m.idx x)) (fun x => scale (q+1) (m.idx x))
      (fun x => scale 17 (m.idx x)) d := by
  have k := s.high
  exact ⟨u.site_inv,(self_scale _ _).up (by omega),Eventually.of_forall fun _ => rfl,s.dim⟩

end Schedule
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

open Growth
variable {r T R G W H e : α → ℝ} {d : α → ℕ}

/-- For `r > 0` the intermediate radius `reach r i` is positive. -/
lemma reach_pos {r : ℝ} (i : ℕ) (p : 0<r) : 0<reach r i := mul_pos p (shrink_pos _)
/-- For `r > 0` the intermediate radius satisfies `reach r i ≤ r`. -/
lemma reach_le {r : ℝ} (i : ℕ) (p : 0<r) : reach r i≤r :=
  mul_le_of_le_one_right p.le (shrink_le _)
/-- For `r > 0` the width `width r i` is positive. -/
lemma width_pos {r : ℝ} (i : ℕ) (p : 0<r) : 0<width r i :=
  mul_pos (reach_pos _ p) (shrink_pos _)
/-- For `r > 0` the insertion radius `site r i` is positive. -/
lemma site_pos {r : ℝ} (i : ℕ) (p : 0<r) : 0<site r i :=
  div_pos (width_pos _ p) (by norm_num)
/-- For `r > 0` the insertion radius satisfies `site r i ≤ r`. -/
lemma site_le {r : ℝ} (i : ℕ) (p : 0<r) : site r i ≤ r := by
  have z : width r i ≤ reach r i := mul_le_of_le_one_right (reach_pos i p).le (shrink_le i)
  unfold site
  linarith [reach_le i p]

/-- The pointwise numerical hypotheses of one insertion at stage index `i` with `d` angles,
scale index `q` and wavelength exponent `c`, for end time `T`, old bound `R`, old radius `r`,
central gain bound `G`, old velocity bound `W`, old pressure constant `H` and amplitude bound
`e` (the arguments of a `Schedule`, at one point). The wavelength is
`wavelength c i = H_19(i)^(-c)`, the bounds on the embedding before and after the insertion are
`incoming c i = H_19(i)^(c - 0.18)` and `outgoing c i = H_19(i)^(c + 0.01)`, and the
Newton contraction and error tolerance is `tolerance i = H_19(i)^(-0.1)`. -/
structure Ticket (i d q : ℕ) (T R r G W H e c : ℝ) : Prop where
  /-- Smallness of the scalar solution-operator bound `Transverse.price` times `r_mid / r` and
  `arc R`, as in `Schedule.start`. -/
  start : 3*Transverse.price T (Transverse.Positive.constant (rayPrice T R)) *
    (3*(reach r i/r * arc R)) ≤ 1/2
  /-- The ray bound `rayPrice T R` times the central gain bound `G` is at most `H_q(i)`. -/
  gauge : rayPrice T R*G ≤ scale q i
  /-- The conditions `Suit` on the width, slope bound, tolerance and cutoff costs of the wave,
  as in `Schedule.suit`. -/
  suit : Suit T (rayPrice T R) R (scale q i) (scale 9 i) (reach r i)
    (width r i) e (dip r i) (quota i) d
  /-- The conditions `Sprout.Terms` on the coefficients of the wave, as in `Schedule.terms`. -/
  terms : Sprout.Terms T (rayPrice T R) (scale q i) (scale 9 i)
    (scale (q+1) i) (scale 17 i) G W H (quota i) (dip r i)
  /-- The conditions `Signal.Fit` for the exact insertion at radius `site r i` with data bound
  `H_(q+1)(i)`, cap `H_17(i)`, `d` angles, wavelength `wavelength c i`, embedding bounds
  `incoming c i`, `outgoing c i` and Newton contraction `tolerance i`. -/
  fit : Signal.Fit (site r i) (scale (q+1) i) (incoming c i) (scale 17 i)
    d (wavelength c i) (outgoing c i) (tolerance i)
  /-- The bound `Signal.impact`, with the same arguments, on the distance between the physical
  quantities of the inserted exact solution and the principal ones is at most `tolerance i`. -/
  impact : Signal.impact (site r i) (incoming c i) (scale (q+1) i) (scale 17 i)
    (outgoing c i) (wavelength c i) d ≤ tolerance i

/-- A schedule eventually yields a `Ticket`: if `1 ≤ c` and the reciprocal of the old radius
has rate at most `1` at index 18, then eventually along `m` all hypotheses of `Ticket` hold for
the scheduled inputs at index `i = m.idx x` with wavelength exponent `c`. -/
lemma Schedule.ticket (s : Schedule m q r T R G W H e d) (p : 1≤c)
    (u : Growth m 18 1 (fun x => (r x)⁻¹)) :
    ∀ᶠ x in m.along, Ticket (m.idx x) (d x) q (T x) (R x) (r x) (G x) (W x) (H x) (e x) c := by
  have j := s.sized u
  filter_upwards [s.start,s.gauge,s.suit,s.terms,j.fit p,j.error c] with x a b v k h z
  exact ⟨a,b,v,k,h,z⟩

/-- On any horizon the index itself is an admissible number of angles: `Dimension m m.idx`
holds (with slope `1` and constant `0`). -/
lemma dimensions (m : Horizon α) : Dimension m m.idx :=
  ⟨1,0,Eventually.of_forall (fun _ => by omega)⟩

/-- The admissible data of a stage: an index `i`, a number of angles `d ≤ 2 i` and a cycle `c`
(start time, speed `g`, inclination `δ`) whose speed is `g = H_9(i)`, whose inclination satisfies
`(2/5)^i ≤ δ ≤ (3/5)^i` and whose end time `c.stop` is at most `1/8`. Statements "for all
sufficiently large `i`" are uniform over all slots of that index. -/
structure Slot where
  /-- The stage index. -/
  i : ℕ
  /-- The number of angles of the current solution. -/
  d : ℕ
  /-- The cycle of the stage: start time `t`, speed `g`, inclination `δ` and the derived
  frequency `δ * ρ * g` and end time `stop = t + 3 / frequency`. -/
  c : Cycle
  /-- The number of angles is at most twice the index: a stage adds at most two angles. -/
  depth_le : d ≤ 2*i
  /-- The speed is `g = H_9(i) = exp ((11/10)^i)`. -/
  speed : c.g = scale 9 i
  /-- Lower bound `(2/5)^i ≤ δ` on the inclination. -/
  lower : (2/5:ℝ)^i ≤ c.δ
  /-- Upper bound `δ ≤ (3/5)^i` on the inclination. -/
  upper : c.δ ≤ (3/5:ℝ)^i
  /-- The end time of the cycle is at most `1/8`. -/
  short : c.stop ≤ 1/8

namespace Slot
/-- The horizon on `Slot` along which the index tends to infinity: its filter is the pullback
of `atTop` under `Slot.i`, so "eventually" means "for all slots of sufficiently large index". -/
def horizon : Horizon Slot where
  along := Filter.comap Slot.i atTop
  idx := Slot.i
  late := tendsto_comap

/-- The filter of `Slot.horizon`: a property holds eventually along `late` iff it holds for all
slots of sufficiently large index (see `Slot.all`). -/
abbrev late := horizon.along

/-- A property that holds eventually along `late` holds for every slot whose index is at least
some fixed `j`. -/
lemma all {F : Slot → Prop} (h : ∀ᶠ x in late, F x) :
    ∃ j : ℕ, ∀ x : Slot, j ≤ x.i → F x := by
  obtain ⟨S,i,y⟩ := (show {x | F x} ∈ Filter.comap Slot.i atTop from h)
  obtain ⟨j,t⟩ := mem_atTop_sets.mp i
  exact ⟨j,fun x k => y (t x.i k)⟩

/-- For every slot the end time and the speed satisfy `1 / c.stop ≤ c.g`, because the cycle
starts at a nonnegative time and `c.t + 1 / c.g < c.stop`. -/
lemma inv_time (x : Slot) : x.c.stop⁻¹ ≤ x.c.g := by
  rw [inv_eq_one_div,div_le_iff₀ x.c.positive,mul_comm]
  have h := x.c.early_lt
  have q := x.c.start
  rw [Cycle.early] at h
  exact (div_le_iff₀ x.c.speed).mp (by linarith)

/-- The number of angles `Slot.d` satisfies `Dimension` on `Slot.horizon` (with slope
`2` and constant `0`), since `d ≤ 2 i`. -/
lemma dim : Dimension horizon Slot.d :=
  ⟨2,0,Eventually.of_forall fun x => x.depth_le⟩

/-- For `q > 9` the reciprocal `1 / c.stop` of the end time has rate at most `0` at index `q`
along `Slot.horizon`, being at most `g = H_9(i)`. -/
lemma timeG {q : ℕ} (k : 9<q) :
    Growth horizon q 0 (fun x => x.c.stop⁻¹) :=
  ((self_scale horizon 9).up k).via (Eventually.of_forall fun x =>
    ⟨(inv_pos.mpr x.c.positive).le,x.inv_time.trans x.speed.le⟩)
/-- The speed `g = H_9(i)` has rate at most `1` at index 9 along `Slot.horizon`. -/
lemma speedG : Growth horizon 9 1 (fun x => x.c.g) :=
  (self_scale _ _).transfer (Eventually.of_forall fun x => x.speed)
/-- The schedule of the first insertion, into the fluid at rest: scale index `q = 10`, old
radius `1`, end time `c.stop`, old bound `1`, central gain bound and amplitude bound both
`c.G = g^2`, old velocity bound and pressure constant `0`, and no angles. -/
lemma initial : Schedule horizon 10 (fun _ => 1) (fun x => x.c.stop) (fun _ => 1)
    (fun x => x.c.G) (fun _ => 0) (fun _ => 0) (fun x => x.c.G) (fun _ => 0) :=
  ⟨by decide,by decide,Eventually.of_forall fun _ => ⟨zero_lt_one,le_rfl⟩,
    Eventually.of_forall fun x => ⟨x.c.positive,x.short⟩,timeG (by decide),
    Eventually.of_forall fun _ => zero_le_one,num _ _ _,(speedG.up (by decide : 9<10)).power 2,
    num _ _ _,(speedG.up (by decide : 9<16)).power 2,
    0,0,Eventually.of_forall fun _ => Nat.zero_le _⟩

/-- The bound `12 * G'` on the central gain of a repeat insertion at stage `i`, where
`G' = H_9(i+1)^2` is the temperature scale `Cycle.G` of the next cycle. -/
def newG (i : ℕ) := 12*(scale 9 (i+1))^2

/-- For `q > 9` the gain `newG i = 12 * H_9(i+1)^2` has rate at most `0` at index `q` along
`Slot.horizon`. -/
lemma newG_bound {q : ℕ} (k : 9<q) :
    Growth horizon q 0 (fun x => newG x.i) :=
  (num _ _ _).mul (((Growth.succ horizon 9).up k).power 2)

/-- The schedule of a repeat insertion: scale index `q = 14`, old radius
`previous i = H_18(i)^(-1)`, end time `c.stop`, old bound `reserve i = 8 * H_13(i)^2`, central
gain bound `newG i`, old velocity bound `motionBound i = H_12(i)^3`, old pressure constant
`allotted i = 1 - 2^(-i)`, amplitude bound `1` and `Slot.d` angles. -/
lemma repeated : Schedule horizon 14 (fun x => previous x.i) (fun x => x.c.stop)
    (fun x => reserve x.i) (fun x => newG x.i) (fun x => motionBound x.i)
    (fun x => allotted x.i) (fun _ => 1) Slot.d :=
  ⟨by decide,by decide,Eventually.of_forall fun x => ⟨previous_pos _,previous_le _⟩,
    Eventually.of_forall fun x => ⟨x.c.positive,x.short⟩,timeG (by decide),
    Eventually.of_forall fun _ => allotted_le _,
    (num _ _ _).mul (((self_scale horizon 13).up (by decide : 13<14)).power 2),
    newG_bound (by decide),level_up _ (by decide : 12<16) _,num _ _ _,dim⟩

end Slot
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

open Growth
namespace Slot

/-- For `q > 0` the reciprocal `1 / δ` of the inclination has rate at most `0` at index `q`
along `Slot.horizon`, since `1 / δ ≤ (5/2)^i`. -/
lemma deltaInv {q : ℕ} (k : 0<q) : Growth horizon q 0 (fun x => x.c.δ⁻¹) := by
  have i := geometric horizon ((2/5:ℝ)⁻¹) k (dimensions _)
  apply i.via
  refine Eventually.of_forall (fun x => ⟨(inv_pos.mpr x.c.pos).le,?_⟩)
  rw [inv_pow]
  exact (inv_le_inv₀ x.c.pos (by positivity)).mpr x.lower

/-- For all slots of sufficiently large index, `2 ≤ δ * g`. -/
lemma deltaGain : ∀ᶠ x in late, 2 ≤ x.c.δ * x.c.g := by
  have u := ((num horizon 9 2).mul (deltaInv (by decide : 0<9))).upper zero_lt_one
  filter_upwards [u] with x i
  rw [mul_comm,← div_le_iff₀ x.c.pos,div_eq_mul_inv,x.speed]
  exact i

/-- For all slots of sufficiently large index the cycle satisfies `Budget` with end time
`T = c.stop` and both constants equal to `allotted i`: writing `M = H = 1 - 2^(-i)`, one has
`0 ≤ M`, `0 ≤ H`, `M * T + H * T^2 ≤ 1/2` and `M + H * T ≤ δ * g`. -/
lemma budget : ∀ᶠ x in late, Budget x.c.stop (allotted x.i) (allotted x.i) x.c := by
  filter_upwards [deltaGain] with x l
  have k := allotted_le x.i
  have j := x.short
  have i := x.c.positive
  have h := mul_le_of_le_one_left i.le k
  have a := mul_le_of_le_one_left (sq_nonneg x.c.stop) k
  refine ⟨allotted_nn _,allotted_nn _,?_,by linarith⟩
  nlinarith

/-- For all slots of sufficiently large index the temperature scale satisfies `4 ≤ c.G = g^2`. -/
lemma large : ∀ᶠ x in late, 4≤x.c.G := by
  filter_upwards [(horizon.huge 9 zero_lt_one).eventually (eventually_ge_atTop 2)] with x k
  rw [Cycle.G,x.speed]
  change (2:ℝ) ≤ scale 9 x.i at k
  nlinarith

/-- For all slots of sufficiently large index, `100 * g ≤ (2/5 * δ)^16 * H_9(i+1)`: the next
speed `g' = H_9(i+1) = H_9(i)^(11/10)` dominates `g` times a fixed power of `1 / δ`. This is
the speed-separation hypothesis of `Active.launch` (via `Plan.gap`). -/
lemma spacing : ∀ᶠ x in late, 100*x.c.g ≤ (2/5*x.c.δ)^16 * scale 9 (x.i+1) := by
  have u := ((num _ _ (2/5:ℝ)⁻¹).mul (deltaInv (by decide : 0<9))).power 16
  have y := (((num _ _ 100).mul_left speedG).mul_right u).upper (ratio_gt 9)
  filter_upwards [y] with x k
  rw [mul_comm ((2/5*x.c.δ)^16),← div_le_iff₀
    (pow_pos (mul_pos (by norm_num : (0:ℝ)<2/5) x.c.pos) _),div_eq_mul_inv,
    ← inv_pow,mul_inv,scale_succ]
  exact k

/-- For all slots of sufficiently large index the error tolerance satisfies
`tolerance i ≤ δ^11 * g` and `tolerance i ≤ δ^11 * G`, where `G = g^2`. -/
lemma seed_drive : ∀ᶠ x in late, tolerance x.i ≤ x.c.δ^11*x.c.g ∧
    tolerance x.i ≤ x.c.δ^11*x.c.G := by
  filter_upwards [((deltaInv (by decide : 0<9)).power 11).upper zero_lt_one,
    (grow horizon 19 (-1/10)).le_const (by norm_num) zero_lt_one] with x h k
  have p : 1 ≤ x.c.δ^11*x.c.g := by
    rw [mul_comm,← div_le_iff₀ (pow_pos x.c.pos _),one_div,← inv_pow,x.speed]
    exact h
  have w : 1≤x.c.g := x.speed.symm ▸ scale_ge _ _
  have z : x.c.g ≤ x.c.G := by unfold Cycle.G;nlinarith
  exact ⟨k.trans p,k.trans (p.trans (mul_le_mul_of_nonneg_left z (pow_nonneg x.c.pos.le _)))⟩

/-- For all slots of sufficiently large index, `H_20(i) ≤ c.factor = exp (1 / (32 * √δ))`.
This uses `δ ≤ (3/5)^i` and `(121/100)^2 * (3/5) < 1`. -/
lemma factor_wins : ∀ᶠ x in late, scale 20 x.i ≤ x.c.factor := by
  have k := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ ratio 20^2*(3/5) by norm_num [ratio])
    (show ratio 20^2*(3/5)<1 by norm_num [ratio])).comp horizon.late
  filter_upwards [k.eventually_le_const (by norm_num : (0:ℝ)< 1/32^2)] with x hx
  change (ratio 20 ^ 2 * (3/5)) ^ x.i ≤ _ at hx
  rw [mul_pow,← pow_mul,mul_comm 2 x.i,pow_mul] at hx
  have i := x.c.pos
  have o := yard_pos 20 x.i
  have w : yard 20 x.i ^ 2 * x.c.δ ≤ 1/32^2 :=
    (mul_le_mul_of_nonneg_left x.upper (sq_nonneg _)).trans hx
  have b : (yard 20 x.i * (32*Real.sqrt x.c.δ))^2 ≤ 1 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt i.le]
    linarith
  rw [scale,level,Cycle.factor,Real.exp_le_exp,one_mul,le_div_iff₀ (by positivity)]
  nlinarith

/-- The reciprocal `1 / c.factor = exp (-1 / (32 * √δ))` has rate at most `-1` at index 20
along `Slot.horizon`. -/
lemma factorInv : Growth horizon 20 (-1) (fun x => x.c.factor⁻¹) := by
  apply (inv_scale horizon 20).via
  filter_upwards [factor_wins] with x h
  exact ⟨(inv_pos.mpr x.c.factor_pos).le,(inv_le_inv₀ x.c.factor_pos (scale_pos _ _)).mpr h⟩

end Slot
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

open Growth
namespace Slot

/-- For all slots of sufficiently large index, with `σ = quota i` and `γ = tolerance i`:
`2 * σ + 4 * γ ≤ allotted i` and `allotted i + 2 * σ + 4 * γ ≤ allotted (i+1)`. The allowances
spent at stage `i` fit in the gap `2^(-(i+1))` between consecutive values of `allotted`. -/
lemma spend : ∀ᶠ x in late, 0+2*quota x.i+4*tolerance x.i ≤ allotted x.i ∧
    allotted x.i+2*quota x.i+4*tolerance x.i ≤ allotted (x.i+1) := by
  have a := (grow horizon 19 (-1/10)).compare (quota_growth horizon (by decide : 0<19))
    (by norm_num) (Eventually.of_forall fun _ => quota_pos _)
  filter_upwards [a,horizon.late.eventually (eventually_ge_atTop 1)] with x u k
  have e := quota_le x.i
  have h : (1/2:ℝ)^x.i ≤ 1/2 := by
    change 1 ≤ x.i at k
    simpa only [pow_one] using (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) k)
  change tolerance x.i ≤ quota x.i at u
  refine ⟨by unfold allotted; linarith,?_⟩
  unfold allotted
  unfold quota at u ⊢
  rw [pow_add] at u
  rw [pow_add _ _ 5,pow_succ _ x.i]
  linarith [show 0 < (1/2:ℝ)^x.i by positivity]

/-- The early gain `2 * G' / c.factor` of a slot, where `G' = H_9(i+1)^2` is the temperature
scale of the next cycle and `c.factor = exp (1 / (32 * √δ))`; in `Proof/Steps.lean` it is the
value of the bound `2 * j'.G / c.factor` for the next cycle `j'`. -/
def earlyG (x : Slot) := 2*(scale 9 (x.i+1))^2/x.c.factor
/-- The ray bound `rayPrice c.stop (reserve i)` of a repeat insertion from the slot. -/
def rays (x : Slot) := rayPrice x.c.stop (reserve x.i)

/-- The early gain `earlyG` has rate at most `-1` at index 20 along `Slot.horizon`. -/
lemma early_small : Growth horizon 20 (-1) earlyG :=
  ((num _ _ 2).mul (((Growth.succ horizon 9).up (by decide : 9<20)).power 2)).mdiv
    factorInv |>.weaken (zero_add _).le

/-- For all slots of sufficiently large index, with `W = motionBound i` and `D = H_12(i)`:
`(1 + 16 * c.stop * W) * earlyG ≤ quota i`, `rays * earlyG ≤ 1` and
`rays * earlyG * (2 * D * D) ≤ 1`. All three hold because the early gain has rate at most `-1`
at index 20 while the other factors have rate at most `0` there. -/
lemma early : ∀ᶠ x in late,
    (1+16*x.c.stop*motionBound x.i)*earlyG x ≤ quota x.i ∧
    rays x*earlyG x ≤ 1 ∧ rays x*earlyG x*(2*scale 12 x.i*scale 12 x.i) ≤ 1 := by
  have t := repeated.span.up (by decide : 14<20)
  have k := repeated.rayCost.up (by decide : 14<20)
  have w := level_up horizon (by decide : 12<20) 3
  have d := (self_scale horizon 12).up (by decide : 12<20)
  have i := ((num _ _ 1).plus (((num _ _ 16).mul t).mul w)).mul_left early_small
  have j := k.mul_left early_small
  exact (i.compare (quota_growth _ (by decide : 0<20)) (by norm_num)
    (Eventually.of_forall fun _ => quota_pos _)).and ((j.le_const (by norm_num) zero_lt_one).and
    ((j.mul_right (((num _ _ 2).mul d).mul d)).le_const (by norm_num) zero_lt_one))

open Sprout.StepMade

/-- For all slots of sufficiently large index the frame bound advances:
`nextF (H_12(i)) (newG i) (tolerance i) ≤ H_12(i+1)`, where
`nextF D G γ = D + (4 * G + 1) * D + γ`. -/
lemma frame : ∀ᶠ x in late,
    nextF (scale 12 x.i) (newG x.i) (tolerance x.i) ≤ scale 12 (x.i+1) := by
  have z := ((num _ _ 4).mul (newG_bound (by decide : 9<12))).plus (num _ _ 1)
  have j := self_scale horizon 12
  have y := (grow horizon 19 (-1/10)).earlier (by norm_num) 12
  have u := ((j.plus (z.mul_left j)).plus (y.weaken zero_le_one)).upper (ratio_gt 12)
  filter_upwards [u] with x h
  rw [scale_succ]
  exact h

/-- For all slots of sufficiently large index the physical bound advances:
`nextW (motionBound i) (newG i) c.stop (tolerance i) ≤ motionBound (i+1)`, where
`nextW W G T γ = W + (8 * G * T + pressureCost G W T + 4 * G) + γ` and
`motionBound i = H_12(i)^3`. -/
lemma change_speed : ∀ᶠ x in late,
    nextW (motionBound x.i) (newG x.i) x.c.stop (tolerance x.i) ≤ motionBound (x.i+1) := by
  have e := newG_bound (by decide : 9<12)
  have t := initial.span.up (by decide : 10<12)
  have w := grow horizon 12 3
  have p := (grow horizon 19 (-1/10)).earlier (by norm_num) 12
  have h : (0:ℝ) ≤ 3 := by norm_num
  have k := ((num _ _ 4).mul e).weaken h
  have y := (((num _ _ 8).mul (((num _ _ 8).mul e).mul t)).mul_left w)
  have z := ((((num _ _ 8).mul e).mul t).weaken h).plus (k.plus y) |>.plus k
  have r := ((w.plus z).plus (p.weaken h)).upper (by norm_num [ratio] : (3:ℝ)<3*ratio 12)
  filter_upwards [r] with x i
  rw [motionBound,motionBound,level_succ]
  exact i

/-- Along any horizon, eventually `Scene.rebuilt (H_12(i)) (H_12(i)^3) + 1 ≤ H_13(i)`, where
`Scene.rebuilt D W = D + 4 * W * D`. -/
lemma cap (m : Horizon α) : ∀ᶠ x in m.along,
    Scene.rebuilt (scale 12 (m.idx x)) (motionBound (m.idx x)) + 1 ≤ scale 13 (m.idx x) := by
  have d := (self_scale m 12).up (by decide : 12<13)
  have w := level_up m (by decide : 12<13) 3
  exact ((d.plus (((num _ _ 4).mul w).mul d)).plus (num _ _ 1)).upper zero_lt_one

end Slot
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

open Growth
namespace Slot

open Signal Sprout.StepMade

/-- The conditions `Rest.SeedFit` after the first insertion, at the chosen scales: end time
`c.stop`, insertion radius `site 1 i`, data bound `H_11(i)`, cap `H_17(i)`, wavelength exponent
`1`, tolerance `tolerance i`, slope bound `dip 1 i`, pressure allowance `quota i`, and output
radius `previous i`, Gevrey constant `H_13(i)`, frame bound `H_12(i)` and physical bound
`motionBound i`. -/
def FirstReady (x : Slot) :=
  Rest.SeedFit x.c x.c.stop (site 1 x.i) (scale 11 x.i) (incoming 1 x.i) (scale 17 x.i)
    (wavelength 1 x.i) (outgoing 1 x.i) (tolerance x.i) (dip 1 x.i)
    (quota x.i) (previous x.i) (scale 13 x.i) (scale 12 x.i) (motionBound x.i)

/-- For all slots of sufficiently large index the conditions `FirstReady` hold. -/
lemma first_ready : ∀ᶠ x in late, FirstReady x := by
  have a : Growth horizon 18 0 (fun _ => (1:ℝ)⁻¹) := num _ _ _
  have s := initial.sized (a.weaken zero_le_one)
  have k := s.ends (grow horizon 18 (-1)) (a.site_inv (r:=fun _ => 1))
    (by norm_num) 1 (Eventually.of_forall fun _ => site_pos _ zero_lt_one)
  have b := (((self_scale horizon 11).up (by decide : 11<12)).mainG.plus
    (num _ _ 1)).upper zero_lt_one
  have j := self_scale horizon 12
  have w := (((num _ _ 2).mul_left j).times j).upper (by norm_num : (1:ℝ)+1<3)
  have y := (s.added (le_refl 1)).le_const (by norm_num) zero_lt_one
  filter_upwards [seed_drive,initial.pressure,b,s.discrepancy_small 1,w,k,y,cap horizon]
    with x u v z h l t n p
  refine ⟨u.1,u.2,v,?_,l,previous_pos _,t.1,?_,?_⟩
  · exact (add_le_add le_rfl h).trans z
  · rw [zero_add]
    exact n.trans (scale_ge _ _)
  exact (add_le_add le_rfl t.2).trans p

/-- The conditions `RepeatFit` after a repeat insertion from the slot `x` to a next cycle `j`,
at the chosen scales: end time `c.stop`, ray bound `rays x`, insertion radius
`site (previous i) i`, old Gevrey constant `H_13(i)`, data bound `H_15(i)`, cap `H_17(i)`,
wavelength exponent `6/5`, tolerance `tolerance i`, old frame and physical bounds `H_12(i)` and
`motionBound i`, slope bound `dip (previous i) i`, pressure allowance `quota i`, `x.d` angles, and
output radius `previous (i+1)`, Gevrey constant `H_13(i+1)`, frame bound `H_12(i+1)` and physical
bound `motionBound (i+1)`. -/
def RepeatReady (x : Slot) (j : Cycle) :=
  RepeatFit x.c j x.c.stop (rays x) (site (previous x.i) x.i) (scale 13 x.i)
    (scale 15 x.i) (incoming (6/5) x.i) (scale 17 x.i)
    (wavelength (6/5) x.i) (outgoing (6/5) x.i) (tolerance x.i)
    (scale 12 x.i) (motionBound x.i) (dip (previous x.i) x.i)
    (quota x.i) (previous (x.i+1)) (scale 13 (x.i+1)) (scale 12 (x.i+1))
    (motionBound (x.i+1)) x.d

/-- The reciprocal `H_18(i)` of the stage radius `previous i` has rate at most `1` at
index 18 along `Slot.horizon`. -/
lemma old_radius : Growth horizon 18 1 (fun x => (previous x.i)⁻¹) := by
  exact (inv_level horizon 18 (-1)).weaken (by norm_num)

/-- The next stage radius `previous (i+1) = H_18(i)^(-119/100)` has rate at most
`-119/100` (that is, `-ratio 18`) at index 18 along `Slot.horizon`. -/
lemma new_radius : Growth horizon 18 (-ratio 18) (fun x => previous (x.i+1)) := by
  apply (grow _ _ _).transfer
  exact Eventually.of_forall fun x => by simp [previous,level_succ,horizon]

/-- The inequality of `Slot.cap` at the next index: for all slots of sufficiently large index,
`Scene.rebuilt (H_12(i+1)) (motionBound (i+1)) + 1 ≤ H_13(i+1)`. -/
lemma cap_next : ∀ᶠ x in late,
    Scene.rebuilt (scale 12 (x.i+1)) (motionBound (x.i+1)) + 1 ≤ scale 13 (x.i+1) :=
  cap ⟨late,fun x => x.i+1, (tendsto_add_atTop_nat 1).comp horizon.late⟩

/-- For all slots `x` of sufficiently large index, the conditions `RepeatReady x j` hold for
every cycle `j` whose speed is `j.g = H_9(i+1)`. -/
lemma repeat_ready : ∀ᶠ x in late, ∀ j : Cycle, j.g=scale 9 (x.i+1) → RepeatReady x j := by
  have s := repeated.sized old_radius
  have k := s.ends new_radius old_radius.site_inv
    (by linarith [ratio_gt 18]) (6/5) (Eventually.of_forall fun _ => site_pos _ (previous_pos _))
  have b := (s.added (by norm_num : (1:ℝ)≤6/5)).le_const (by norm_num) zero_lt_one
  have w := (grow horizon 19 (-1/10)).le_const (by norm_num) zero_lt_one
  have p := ((self_scale horizon 13).plus ((num _ _ 1).weaken zero_le_one)).upper (ratio_gt 13)
  filter_upwards [w,large,early,repeated.pressure,frame,change_speed,k,b,p,cap_next]
    with x v h u z l y r t n o
  intro j m
  have g : j.G = (scale 9 (x.i+1))^2 := by rw [Cycle.G,m]
  refine ⟨v,h,?_,?_,?_,?_,previous_pos _,r.1,?_,?_⟩
  · rw [g]
    exact u.2.2
  · rw [g]
    exact z
  · rw [g]
    exact l
  · rw [g]
    exact y
  · rw [scale_succ]
    exact (add_le_add le_rfl t).trans n
  exact (add_le_add le_rfl r.2).trans o

end Slot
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

open Growth
namespace Slot

/-- The complete list of numerical conditions used at a stage with slot `x`: those needed to
run the current cycle, to perform the first insertion (when the slot is the initial one) and to
perform the repeat insertion leading to the next stage. `Slot.ready` shows that every slot of
sufficiently large index has a plan. -/
structure Plan (x : Slot) : Prop where
  /-- The speed and pressure budget of the cycle with both constants `allotted i`, as in
  `Slot.budget`. -/
  active : Budget x.c.stop (allotted x.i) (allotted x.i) x.c
  /-- The speed gap `100 * g ≤ (2/5 * δ)^16 * H_9(i+1)` to the next cycle, as in
  `Slot.spacing`; it is the last hypothesis of `Active.launch`. -/
  gap : 100*x.c.g ≤ (2/5*x.c.δ)^16 * scale 9 (x.i+1)
  /-- The early gain times `1 + 16 * c.stop * motionBound i` is within the pressure allowance
  `quota i`. -/
  signed : (1+16*x.c.stop*motionBound x.i)*earlyG x ≤ quota x.i
  /-- The ray bound of the repeat insertion times the early gain is at most `1`. -/
  incident : rays x*earlyG x ≤ 1
  /-- The `Ticket` of the first insertion: no angles, scale index 10, old radius and old bound
  `1`, gain and amplitude bound `c.G`, vanishing old velocity bound and pressure constant,
  wavelength exponent `1`. -/
  first : Ticket x.i 0 10 x.c.stop 1 1 x.c.G 0 0 x.c.G 1
  /-- The post-insertion conditions `FirstReady` of the first insertion. -/
  first_fit : FirstReady x
  /-- The allowances of the first insertion fit: `2 * quota i + 4 * tolerance i ≤ allotted i`. -/
  first_bound : 0+2*quota x.i+4*tolerance x.i ≤ allotted x.i
  /-- The `Ticket` of the repeat insertion: `x.d` angles, scale index 14, old bound `reserve i`,
  old radius `previous i`, gain `newG i`, old velocity bound `motionBound i`, old pressure constant
  `allotted i`, amplitude bound `1`, wavelength exponent `6/5`. -/
  step : Ticket x.i x.d 14 x.c.stop (reserve x.i) (previous x.i) (newG x.i)
    (motionBound x.i) (allotted x.i) 1 (6/5)
  /-- The post-insertion conditions `RepeatReady x j` for every next cycle `j` of speed
  `H_9(i+1)`. -/
  next_fit : ∀ j : Cycle, j.g=scale 9 (x.i+1) → RepeatReady x j
  /-- The allowances of the repeat insertion fit:
  `allotted i + 2 * quota i + 4 * tolerance i ≤ allotted (i+1)`. -/
  next_bound : allotted x.i+2*quota x.i+4*tolerance x.i ≤ allotted (x.i+1)

/-- Along `Slot.late`, i.e. for all slots of sufficiently large index, the full list `Plan` of
numerical conditions holds. -/
theorem eventually_ready : ∀ᶠ x in late, Plan x := by
  have a := initial.ticket (c:=1) le_rfl ((num horizon 18 (1:ℝ)⁻¹).weaken zero_le_one)
  have b := repeated.ticket (c:=6/5) (by norm_num) old_radius
  filter_upwards [budget,spacing,early,a,first_ready,spend,b,repeat_ready]
    with x i k l n w v u y
  exact ⟨i,k,l.1,l.2.1,n,w,v.1,u,y,v.2⟩

/-- There is an index `j` such that every slot of index at least `j` satisfies `Plan`. This is
the single choice of initial index from which the sequence of exact solutions is built
(`Start` in `Proof/Steps.lean`). -/
theorem ready : ∃ j, ∀ x : Slot, j ≤ x.i → Plan x := all eventually_ready

end Slot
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

open Growth
namespace Slot

/-- The horizon on `ℕ` given by the filter `atTop` with the identity as index. -/
def natural : Horizon ℕ := ⟨atTop,id,tendsto_id⟩

/-- For all sufficiently large `i`, `(3/5)^i ≤ (10^(-9))^3` and `40 ≤ (3/5)^i * H_9(i)`: the
inclination `δ = (3/5)^i` is small enough for a cycle and `δ * g ≥ 40` for the speed
`g = H_9(i)`. -/
lemma angle_ok : ∀ᶠ i : ℕ in atTop,
    (3/5:ℝ)^i ≤ (1/1000000000:ℝ)^3 ∧ 40 ≤ (3/5:ℝ)^i * scale 9 i := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤3/5)
    (by norm_num : (3:ℝ)/5<1)
  have h := (num natural 9 40).mul (geometric natural ((3/5:ℝ)⁻¹) (by decide : 0<9)
    (dimensions _))
  filter_upwards [t.eventually_le_const (by norm_num : (0:ℝ)<(1/1000000000:ℝ)^3),
    h.upper zero_lt_one] with i k l
  refine ⟨k,?_⟩
  rw [mul_comm,← div_le_iff₀ (by positivity : 0<(3/5:ℝ)^i),div_eq_mul_inv,← inv_pow]
  exact l

/-- For a speed `g > 0` and an inclination `0 < z ≤ (10^(-9))^3` with `40 ≤ z * g` there is a
cycle with start time `0`, speed `g`, inclination `z` and end time at most `1/8` (its frequency
`z * ρ * g` is at least `24`). -/
lemma cycle {g z : ℝ} (y : 0<g) (i : 0<z) (k : z ≤ (1/1000000000:ℝ)^3)
    (l : 40 ≤ z*g) :
    ∃ c : Cycle, c.t=0 ∧ c.g=g ∧ c.δ=z ∧ c.stop≤1/8 := by
  have v : z < 1/10 := by linarith
  have j : 0<1-z^2 := by nlinarith
  have w := Real.sq_sqrt j.le
  have n := Real.sqrt_pos.mpr j
  have b : 9/10 ≤ Real.sqrt (1-z^2) := by nlinarith
  let c : Cycle := ⟨0,g,z,Real.sqrt (1-z^2),Real.sqrt (Real.sqrt (1-z^2)),
    le_rfl,y,i,k,b,by linarith,Real.sq_sqrt n.le,Real.sqrt_pos.mpr n⟩
  refine ⟨c,rfl,rfl,rfl,?_⟩
  have a : 24 ≤ c.frequency := by
    change 24 ≤ z * c.ρ * g
    rw [mul_right_comm]
    nlinarith [c.rt_low]
  change 0+3/c.frequency≤1/8
  rw [zero_add,div_le_iff₀ c.freq_pos]
  linarith

/-- For every `n` there is a slot of index at least `n` with no angles and with start time `0`
(it is constructed with inclination `(3/5)^i` and speed `H_9(i)`). -/
lemma seed (n : ℕ) : ∃ x : Slot, n ≤ x.i ∧ x.d=0 ∧ x.c.t=0 := by
  obtain ⟨i,hi,v⟩ := ((eventually_ge_atTop n).and angle_ok).exists
  obtain ⟨c,t,u,w,k⟩ := cycle (scale_pos 9 i) (by positivity) v.1 v.2
  have l : (2/5:ℝ)^i≤c.δ := w.symm ▸ pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact ⟨⟨i,0,c,Nat.zero_le _,u,l,w.le,k⟩,hi,rfl,t⟩

/-- The slot of the next stage: index `i + 1`, `n ≤ 2` more angles and the cycle `j`, given that
`j` has speed `H_9(i+1)` and is `Spaced` after the cycle of `x`. The inclination bounds follow
from `2/5 * δ ≤ j.δ ≤ 3/5 * δ` and the end-time bound from `j.stop < x.c.stop ≤ 1/8`. -/
def later (x : Slot) (n : ℕ) (hn : n ≤ 2) (j : Cycle) (k : j.g=scale 9 (x.i+1))
    (s : Spaced x.c j) : Slot where
  i := x.i+1
  d := x.d+n
  c := j
  depth_le := by have h := x.depth_le; omega
  speed := k
  lower := by
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left x.lower (by norm_num)).trans s.lo
  upper := by
    rw [pow_succ']
    exact s.hi.trans (mul_le_mul_of_nonneg_left x.upper (by norm_num))
  short := s.finish.le.trans x.short

end Slot
end Scales

end
end BoussinesqWholePlane.Fiber
