/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.PairedClass

/-!
# Coefficient classes and time weights of the constructed stages

The paired class is iterated along the sequence of stages. `Envelopes.coefficients` starts from the
class of all families of order zero and adds one pair of angles at each depth;
`Envelopes.saturation` and `Envelopes.traced` verify the conditions on the supports and on the
projections that forget inactive angles. The time weight of an insertion is a small floor plus the
normalized amplitude of its beam at the central label. `Insertion.domination` compares the weights
of two successive insertions, and `Start.quietCost` shows that the weight is smaller than every
order on the early interval. The result is `Start.regularWindow`, which provides the early time
structure `Phase.Window` for the class at every fixed depth without further hypotheses.
`Start.finite_windows` then reduces `FiniteWindows` to the hypothesis that the normalized finite
Newton iterates belong to these classes; that hypothesis is verified in later modules.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Phase Scales Filter Set

variable (s : Start) (k : ℕ) {T : ℕ → ℝ} (ht : ∀ i, 0 < T i)

/-- At depth `k`, for every index `i`, the projection `erase k` of the stage `s.old k i`, which sets
the second new angle of each of the last `k` insertions to zero, commutes with the lift of the point
reflection `(x, y) ↦ (-x, -y)`. The proof is by induction on `k`. -/
lemma oldCommute (i : ℕ) :
    (s.old k i).groupAct.commuting ((s.old k i).deck.erase k) := by
  induction k with
  | zero => exact (s.old 0 i).groupAct.commuting_zero _
  | succ k h =>
    let a := s.old k i
    exact a.groupAct.commuting_step a.dir a.wave h

/-- For every fixed depth `k`, eventually in `i` the number of erased insertions of the insertion at
the stage `s.old k i` is at least `k`: `k ≤ (s.old k i).add.k`. Its cutoff then does not depend on
the second new angle of any of the last `k` insertions; it may depend on the first. -/
lemma oldOmit : ∀ᶠ i in s.horizon.along, k ≤ (s.old k i).add.k := by
  obtain ⟨b,w⟩ := eventually_atTop.mp (s.windows k)
  change ∀ᶠ i in atTop, k ≤ (s.old k i).add.k
  filter_upwards [eventually_ge_atTop b] with i v
  exact (w (i+1+k) (by omega)).2

/-- A choice of time weights on the intervals `[0, T i]`, one for each depth `k` and index `i`,
whose maxima have rate at most zero at each depth. The class at depth `k` is built with the weights
at the smaller depths. -/
structure Envelopes (s : Start) (T : ℕ → ℝ) where
  /-- The weight at depth `k` and index `i`, a positive continuous function on `[0, T i]`. -/
  clock : ℕ → ∀ i, Clock (T i)
  /-- At every depth the maxima over time of the weights have rate at most zero. -/
  weight : ∀ k, Cost s.horizon 0 (fun i => ‖(clock k i).w‖)

/-- The cutoff width of the next stage is at most that of the present one: `width (previous (i+1))
(i+1) ≤ width (previous i) i`. -/
private lemma diskNarrow (i : ℕ) : width (previous (i+1)) (i+1) ≤ width (previous i) i := by
  have dec (q : ℕ) {a : ℝ} (h : a ≤ 0) : level q a (i+1) ≤ level q a i := by
    rw [level_succ]
    exact (level_mono q i).monotone (by nlinarith [ratio_gt q])
  have x : previous (i+1) ≤ previous i := dec _ (by norm_num)
  have y : shrink (i+1) ≤ shrink i := dec _ (by norm_num)
  exact mul_le_mul (mul_le_mul x y (shrink_pos _).le (previous_pos _).le) y
    (shrink_pos _).le (reach_pos _ (previous_pos _)).le

namespace Envelopes

variable {s : Start} (e : Envelopes s T)

/-- The branch data at depth `k` on the deck `s.atDepth k ht`: the projections, reflections, cutoff
width and number of erased insertions are those of the stage `s.old k i`, and the time weight is the
one prescribed by `e`. -/
def branches (k : ℕ) : BranchData (s.atDepth k ht) where
  slots i := (s.old k i).deck
  mirrors i := (s.old k i).groupAct
  width i := (s.old k i).size
  k i := (s.old k i).add.k
  small i := (s.old k i).plan.step.suit.short
  closed i := (s.old k i).canvas.closed _
  clock := e.clock k
  weight := e.weight k

/-- At depth `k` the projections `keepA k`, which set the second new angle of each of the last `k`
insertions to zero, are saturated for the first branch. Their conjugates `keepB k` by the reflection
across the wall, which set the first new angle of each of these insertions to zero, are saturated
for the second. -/
lemma saturation (k : ℕ) :
    Saturated (e.branches ht k).left ((e.branches ht k).keepA k) ∧
    Saturated (e.branches ht k).right ((e.branches ht k).keepB k) :=
  (e.branches ht k).stable k (s.oldOmit k) (Eventually.of_forall (s.oldCommute k))

/-- For every depth `k` and index `i`, the support of each branch at depth `k+1` lies over the
support of the same branch at depth `k`, with no restriction on the two newest angles. -/
lemma below (k i : ℕ) :
    (e.branches ht (k+1)).left.set i ⊆ tube (tube ((e.branches ht k).left.set i)) ∧
    (e.branches ht (k+1)).right.set i ⊆ tube (tube ((e.branches ht k).right.set i)) := by
  let a := s.old k i
  have h := a.deck.centeredBelow a.dir a.wave (k:=a.add.k) a.add.child.add.bound
    (diskNarrow a.i)
  exact a.groupAct.bothBelow a.dir a.wave h

/-- The coefficient class at depth `k` on the deck `s.atDepth k ht`. At depth zero it is the class
of all families of order zero; at depth `k+1` it is the paired class built from the class at depth
`k`, the two branches at that depth and the two new phases `s.leftRay k` and `s.rightRay k`. -/
def coefficients : (k : ℕ) → Space (s.atDepth k ht)
  | 0 => whole _
  | k+1 => paired (coefficients k) (e.saturation ht k).1 (e.saturation ht k).2
      (s.leftRay k) (s.rightRay k)

/-- At every depth `k`, all members of the coefficient class have rapid traces on the two branches
at the same depth: on the first for the projections `keepA k`, which set the second new angle of
each of the last `k` insertions to zero, and on the second for their conjugates `keepB k` by the
reflection across the wall, which set the first new angle to zero instead. At depth zero both
projections are the identity and the condition is empty; at depth `k+1` it follows from the
definition of the paired class and the nesting of the supports. -/
lemma traced (k : ℕ) :
    Traced (e.coefficients ht k) (e.branches ht k).left (e.branches ht k).right
      ((e.branches ht k).keepA k) ((e.branches ht k).keepB k) := by
  cases k with
  | zero =>
    have j : (e.branches ht 0).keepA 0 = eraseNone (s.atDepth 0 ht) :=
      funext fun i => (s.old 0 i).deck.zero
    have l : (e.branches ht 0).keepB 0 = eraseNone (s.atDepth 0 ht) := by
      funext i
      apply ContinuousLinearMap.ext
      intro p
      let a := s.old 0 i
      change a.groupAct.R.label (a.deck.erase 0 (a.groupAct.R.label p)) = p
      rw [a.deck.zero]
      exact a.groupAct.rr p
    rw [j,l]
    exact Traced.base _ _ _
  | succ k =>
    have l : (e.branches ht (k+1)).keepB (k+1) =
        omitFirst ((e.branches ht k).keepB k) (s.leftRay k) (s.rightRay k) := by
      funext i
      let a := s.old k i
      exact a.groupAct.other_extend a.dir a.wave (a.deck.erase k)
    rw [l]
    exact Traced.next (φ:=s.leftRay k) (ψ:=s.rightRay k)
      (C:=e.coefficients ht k) (p:=(e.saturation ht k).1) (q:=(e.saturation ht k).2)
      (A:=(e.branches ht (k+1)).left) (B:=(e.branches ht (k+1)).right)
      (Eventually.of_forall fun i => (e.below ht k i).1)
      (Eventually.of_forall fun i => (e.below ht k i).2)

/-- Suppose that the early time `s.stamp (i+1)`, the start of the shear cycle of the stage `i+1`, is
at most `T i` for every `i`, and that at every depth the weight of the first branch is negligible on
the early intervals `[0, s.stamp (i+1)]`. Then at every depth `k` the coefficient class has an early
window with the rate `scaleRate 0`, which does not depend on `k`. The hypothesis on the first branch
suffices, since both branches have the same weight. -/
theorem window (cut : ∀ i, s.stamp (i+1) ≤ T i)
    (dark : ∀ k, Phase.Quiet (s.startCut k ht cut) (e.branches ht k).left) (k : ℕ) :
    Phase.Window s.horizon (scaleRate 0) (s.startCut k ht cut) (e.coefficients ht k) := by
  induction k with
  | zero => exact s.baseWindow ht cut
  | succ k h =>
    have d : Phase.Quiet (s.startCut k ht cut) (e.branches ht k).right := dark k
    exact Phase.Window.extend (φ:=s.leftRay k) (ψ:=s.rightRay k)
      h (dark k) d (s.freq (k+1) ht) (e.saturation ht k).1 (e.saturation ht k).2

end Envelopes

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open Scales Phase

variable {s : Start} {a : State s} {T : ℝ}

namespace Insertion

variable (z : Insertion a)

/-- The time weight of the terms local to the insertion `z`, on `[0, T]` with `0 < T ≤ a.endTime`:
`Λ(t) = shadeFloor a.i + z.e * B(0, t)`, where `B = z.beam.amp` is the amplitude of the beam and
`z.e > 0` its normalization (see `weight_eq`). It is realized as the weight of the two-endpoint
scalar datum `z.beam.terminal` at the label `0` of the recentred stage. All four mirror packets use
this weight. -/
def weight (ht : 0<T) (le : T≤a.endTime) : Clock T :=
  gauges (z.beam.terminal ht le z.entry.pos (floor_pos a.i).le) 0

/-- The weight at `t ∈ [0, T]` is `shadeFloor a.i + z.e * B(0, t)`, with `B = z.beam.amp` evaluated
at the label `0` and at `t` viewed in `[0, a.endTime]`. -/
lemma weight_eq (ht : 0<T) (le : T≤a.endTime) (t : Time T) :
    (z.weight ht le).w t = shadeFloor a.i + z.e*z.beam.amp 0 (toTime le t) :=
  z.beam.terminal_w ..

/-- The weight is bounded below by its floor: `shadeFloor a.i ≤ Λ(t)` for every `t ∈ [0, T]`. -/
lemma weight_low (ht : 0<T) (le : T≤a.endTime) (t : Time T) :
    shadeFloor a.i ≤ (z.weight ht le).w t := by
  rw [z.weight_eq]
  exact le_add_of_nonneg_right (mul_pos z.entry.pos (z.beam.amp_pos _ _)).le

/-- The weight is bounded above: `Λ(t) ≤ 1 + H_14(a.i)` for every `t ∈ [0, T]`, where `H_14(i) =
Scales.scale 14 i`. -/
lemma weight_high (ht : 0<T) (le : T≤a.endTime) (t : Time T) :
    (z.weight ht le).w t ≤ 1+Scales.scale 14 a.i := by
  rw [z.weight_eq,←z.beam.gauge_eq z.entry.pos]
  apply add_le_add (floor_small _)
  apply (le_abs_self _).trans
  rw [←Real.norm_eq_abs]
  apply (ContinuousMap.norm_coe_le_norm _ _).trans
  have p := z.entry.gauge a.active.stop
  rw [Cycle.G,z.hi] at p
  exact p.trans a.plan.step.gauge

/-- Up to the start `a.c.t` of the current shear cycle the weight is at most twice its floor,
provided the slot of `a` is dark: `Λ(t) ≤ 2 * shadeFloor a.i` for `t ≤ a.c.t`. -/
lemma weight_early (ht : 0<T) (le : T≤a.endTime) (t : Time T) (v : t.val≤a.c.t)
    (h : Dark a.slot) : (z.weight ht le).w t ≤ 2*shadeFloor a.i := by
  rw [z.weight_eq,←z.beam.gauge_eq z.entry.pos,two_mul]
  have p := z.entry.early_clock (toTime le t) (v.trans a.c.start_lt.le)
  rw [Cycle.G,z.hi] at p
  exact add_le_add le_rfl (p.trans h)

/-- Restricting the weight on `[0, T]` to a shorter interval `[0, U]`, `0 < U ≤ T`, gives the weight
on `[0, U]`. -/
lemma weight_cut (ht : 0<T) (le : T≤a.endTime) {U : ℝ} (hu : 0<U) (k : U≤T) :
    trimClock k (z.weight ht le) = z.weight hu (k.trans le) := by
  suffices h : ∀ x y : Clock U, x.w = y.w → x=y by
    apply h
    apply ContinuousMap.ext
    intro t
    change (z.weight ht le).w (toTime k t) = _
    rw [z.weight_eq,z.weight_eq]
    rfl
  rintro ⟨x,u⟩ ⟨y,v⟩ e
  cases e
  rfl

end Insertion

namespace State

/-- The constant `2 + (1 + H_14(a.i+1)) * (12 * δ⁻¹ * a.cost)`, `δ = a.c.δ`, by which the weight of
the insertion at `a` dominates the weight of the next insertion (`Insertion.domination`). -/
def compareCost (a : State s) :=
  2+(1+Scales.scale 14 (a.i+1))*(12*a.c.δ⁻¹*a.cost)

/-- The ray size constant `a.cost` is positive. -/
lemma cost_pos (a : State s) : 0<a.cost := (a.add.beam.data 0).lp

/-- The comparison constant satisfies `2 ≤ a.compareCost`. -/
lemma compare_pos (a : State s) : 2≤a.compareCost := by
  have u := a.c.pos
  have v := a.cost_pos
  have w := Scales.scale_pos 14 (a.i+1)
  unfold compareCost
  exact le_add_of_nonneg_right (by positivity)

end State

namespace Insertion

variable (z : Insertion a)

/-- The starting time `z.j.t` of the next shear cycle, as a point of `[0, a.endTime]`. -/
def event : Time a.endTime := ⟨z.j.t,z.j.start,z.j.span.le.trans z.child.valid⟩

/-- At the start `z.j.t` of the next shear cycle the wave part `w = z.e * B(0, z.j.t)` of the
weight, `B = z.beam.amp`, satisfies `a.c.δ ≤ 12 * w`. -/
lemma reaches : a.c.δ ≤ 12 * (z.e*z.beam.amp 0 z.event) := by
  have i : 1 ≤ z.j.G := one_le_pow₀ z.child.unit
  have p : z.e*z.beam.path.gain z.event = z.j.G := z.entry.norm
  rw [Return.Motion.gain,z.beam.path_b] at p
  have v : a.c.δ*z.beam.path.length z.event ≤ 12 := z.entry.size.2
  calc
    a.c.δ ≤ a.c.δ*z.j.G := le_mul_of_one_le_right a.c.pos.le i
    _ = a.c.δ*z.beam.path.length z.event * (z.e*z.beam.amp 0 z.event) := by rw [←p]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right v (mul_pos z.entry.pos (z.beam.amp_pos _ _)).le

/-- From the start of the next shear cycle on, the reciprocal of the weight is controlled: `1 ≤ 12 *
δ⁻¹ * a.cost * Λ(t)` for every `t ∈ [0, T]` with `z.j.t ≤ t`, where `δ = a.c.δ` and `0 < T ≤
a.endTime`. -/
lemma late (ht : 0<T) (le : T≤a.endTime) (t : Time T) (h : z.j.t ≤ t.val) :
    1 ≤ 12*a.c.δ⁻¹*a.cost*(z.weight ht le).w t := by
  have u := z.beam.compare 0 z.event (toTime le t) h
  have v := mul_le_mul_of_nonneg_left u z.entry.pos.le
  rw [mul_left_comm] at v
  have e := z.reaches.trans (mul_le_mul_of_nonneg_left v (by norm_num))
  rw [z.weight_eq]
  calc
    (1:ℝ) = a.c.δ⁻¹*a.c.δ := (inv_mul_cancel₀ a.c.pos.ne').symm
    _ ≤ _ := by
      have b := mul_le_mul_of_nonneg_left e (inv_pos.mpr a.c.pos).le
      have f := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤12)
        (inv_pos.mpr a.c.pos).le) a.cost_pos.le) (floor_pos a.i).le
      linarith only [b,f]

/-- Comparison of successive weights. Let `u` be an insertion at the child stage of `z`, let `0 < T
≤ z.child.endTime`, and let the slot of the child be dark. Then at every time of `[0, T]` the weight
of `u` is at most `a.compareCost` times the weight of `z`. Before the next shear cycle starts this
uses the early bound for `u` and the floor of `z`; afterwards it uses `late`. -/
lemma domination (u : Insertion z.child) (ht : 0<T) (le : T≤z.child.endTime)
    (e : Dark z.child.slot) :
    domin (u.weight ht le) (z.weight ht (le.trans z.child.valid)) a.compareCost := by
  intro t
  let w := z.weight ht (le.trans z.child.valid)
  rcases le_total t.val z.j.t with h|h
  · apply (u.weight_early ht le t h e).trans
    have k : shadeFloor z.child.i ≤ shadeFloor a.i := level_decr _ _ (by norm_num)
    exact mul_le_mul a.compare_pos (k.trans (z.weight_low _ _ _))
      (floor_pos _).le (by linarith [a.compare_pos])
  have p := z.late ht (le.trans z.child.valid) t h
  have v := (zero_le_one.trans (le_add_of_nonneg_right (Scales.scale_pos 14 (a.i+1)).le))
  apply (u.weight_high ht le t).trans
  apply (le_mul_of_one_le_right v p).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num : (0:ℝ)≤2))
    (w.pos _).le

end Insertion

namespace Start

variable {m : Horizon ℕ}

variable (s : Start) (k : ℕ)

/-- A property that holds for all slots of sufficiently large index holds, at every fixed depth `k`,
for the slot of the stage `s.old k i` eventually in `i`. -/
lemma slotLate {P : Slot → Prop} (h : ∀ᶠ x in Slot.late, P x) :
    ∀ᶠ i in s.horizon.along, P (s.old k i).slot := by
  obtain ⟨N,t⟩ := eventually_atTop.mp (s.eventually_slot h)
  change ∀ᶠ i in atTop, P (s.old k i).slot
  filter_upwards [eventually_ge_atTop N] with i e
  exact t (i+1+k) (by omega)

/-- A function of the slot with rate at most zero at index `q` has, along the stages `s.old k i` at
a fixed depth `k`, rate at most zero at index `q` with respect to `s.horizon`. -/
lemma slotCost {q : ℕ} {f : Slot → ℝ} (h : Growth Slot.horizon q 0 f) :
    Growth s.horizon q 0 (fun i => f (s.old k i).slot) := by
  intro c j
  have r : 0 < (ratio q)^(k+1) := pow_pos (zero_lt_one.trans (ratio_gt q)) _
  filter_upwards [s.slotLate k (h _ (div_pos j r))] with i y
  change |f (s.old k i).slot| ≤ level q (c/(ratio q)^(k+1)) (s.run (i+1+k)).i at y
  change |f (s.old k i).slot| ≤ level q c (s.run i).i
  rw [show (s.run (i+1+k)).i = (s.run i).i + (k+1) by rw [s.indices,s.indices];omega] at y
  unfold level yard at y ⊢
  rwa [pow_add (ratio q) (s.run i).i (k+1),mul_comm ((ratio q)^(s.run i).i),←mul_assoc,
    div_mul_cancel₀ _ r.ne'] at y

/-- At every fixed depth `k` the comparison constants `(s.old k i).compareCost` have rate at most
zero. -/
lemma price : Cost s.horizon 0 (fun i => (s.old k i).compareCost) :=
  (Growth.num _ _ 2).plus (((Growth.num _ _ 1).plus
    (s.slotCost k ((Growth.succ Slot.horizon 14).up (by decide : 14<19)))).mul
      (((Growth.num _ _ 12).mul (s.slotCost k (Slot.deltaInv (by decide : 0<19)))).mul
        (s.slotCost k (Slot.repeated.rayCost.up (by decide : 14<19)))))

/-- At every fixed depth `k`, twice the floor of the weight, `2 * shadeFloor (s.old k i).i`, has
rate at most `u` for every real `u`. -/
lemma floor_decay (u : ℝ) : Cost s.horizon u (fun i => 2*shadeFloor (s.old k i).i) :=
  Phase.negligible ((Growth.num _ _ 2).mul_left (s.oldLevel k 20 (-1/2)))
    (mul_neg_of_neg_of_pos (by norm_num) (pow_pos (zero_lt_one.trans (ratio_gt 20)) _)) u

variable {T : ℕ → ℝ} (ht : ∀ i, 0 < T i) (le : ∀ i, T i ≤ (s.old k i).endTime)

/-- At every fixed depth `k`, for times `0 < T i ≤ (s.old k i).endTime`, the maxima over `[0, T i]`
of the insertion weights have rate at most zero. -/
lemma weightCost :
    Cost s.horizon 0 (fun i => ‖((s.old k i).add.weight (ht i) (le i)).w‖) := by
  apply ((Growth.num _ _ 1).plus ((s.oldLevel k 14 1).up (by decide : 14<19))).upto
  apply Eventually.of_forall
  intro i
  rw [abs_of_nonneg (norm_nonneg _)]
  apply le_trans _ (le_abs_self _)
  apply (ContinuousMap.norm_le _ (by linarith [level_pos 14 1 (s.old k i).i])).mpr
  intro t
  rw [Real.norm_eq_abs,abs_of_pos (Transverse.Gauge.pos _ _)]
  exact (s.old k i).add.weight_high _ _ _

/-- The insertion weights are negligible on the early intervals. At a fixed depth `k`, let `0 < T i
≤ (s.old k i).endTime` and `s.stamp (i+1) ≤ T i`. Then the maxima over `[0, s.stamp (i+1)]` of the
weights have rate at most `u` for every real `u`. -/
lemma quietCost (e : ∀ i, s.stamp (i+1) ≤ T i) (u : ℝ) :
    Cost s.horizon u (fun i =>
      ‖(trimClock (e i) ((s.old k i).add.weight (ht i) (le i))).w‖) := by
  apply (s.floor_decay k u).upto
  filter_upwards [s.slotLate k dark_late] with i h
  rw [abs_of_nonneg (norm_nonneg _)]
  apply le_trans _ (le_abs_self _)
  apply (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (floor_pos _).le)).mpr
  intro t
  rw [Real.norm_eq_abs,abs_of_pos ((trimClock _ _).pos _)]
  exact (s.old k i).add.weight_early _ _ (toTime (e i) t)
    (t.property.2.trans (s.rising.monotone (Nat.le_add_right (i+1) k))) h

end Start

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Phase Scales Filter

variable (s : Start) (k : ℕ) {T : ℕ → ℝ} (ht : ∀ i, 0 < T i)
    (le : ∀ i, T i ≤ (s.old k i).endTime)

/-- The time weights used up to depth `k`, on intervals with `0 < T i ≤ (s.old k i).endTime`: at a
depth `j ≤ k` the weight of the insertion at the stage `s.old j i`, restricted to `[0, T i]`. At
depths above `k`, which the class at depth `k+1` does not use, the weight at depth `k` is
repeated. -/
def weights : Envelopes s T where
  clock j i := (s.old (min j k) i).add.weight (ht i)
    ((le i).trans (s.falling.antitone (Nat.add_le_add_left (min_le_right j k) (i+1))))
  weight j := s.weightCost (min j k) ht (fun i =>
    (le i).trans (s.falling.antitone (Nat.add_le_add_left (min_le_right j k) (i+1))))

/-- For `j ≤ k` the weight at depth `j` in `s.weights k ht le` is the insertion weight of the stage
`s.old j i` on `[0, T i]`. -/
lemma weights_eq (j : ℕ) (h : j ≤ k) (i : ℕ) :
    (s.weights k ht le).clock j i = (s.old j i).add.weight (ht i)
      ((le i).trans (s.falling.antitone (Nat.add_le_add_left h (i+1)))) := by
  have same (a b : ℕ) (v : a = b) (u : T i ≤ (s.old a i).endTime)
      (w : T i ≤ (s.old b i).endTime) :
      (s.old a i).add.weight (ht i) u = (s.old b i).add.weight (ht i) w := by
    subst b
    rfl
  exact same _ _ (min_eq_left h)
    ((le i).trans (s.falling.antitone (Nat.add_le_add_left (min_le_right j k) (i+1))))
    ((le i).trans (s.falling.antitone (Nat.add_le_add_left h (i+1))))

/-- If `s.stamp (i+1) ≤ T i` for every `i`, then at every depth `j` the weight of the first branch
in `s.weights k ht le` is negligible on the early intervals `[0, s.stamp (i+1)]`. -/
lemma weights_quiet (e : ∀ i, s.stamp (i+1) ≤ T i) (j : ℕ) :
    Phase.Quiet (s.startCut j ht e) ((s.weights k ht le).branches ht j).left :=
  s.quietCost (min j k) ht (fun i =>
    (le i).trans (s.falling.antitone (Nat.add_le_add_left (min_le_right j k) (i+1)))) e

/-- If `b` is the child stage of `a` and the slot of `b` is dark, then on an interval contained in
the time intervals of both stages the weight of the insertion at `b` is at most `a.compareCost`
times that of the insertion at `a`. -/
private lemma compare_child (a b : State s) (child : b = a.add.child)
    {t : ℝ} (p : 0 < t) (la : t ≤ a.endTime) (lb : t ≤ b.endTime)
    (dark : Dark b.slot) :
    domin (b.add.weight p lb) (a.add.weight p la) a.compareCost := by
  subst b
  exact a.add.domination a.add.child.add p lb dark

/-- For `j + 1 ≤ k`, eventually in `i` the weight at depth `j+1` is at most `(s.old j
i).compareCost` times the weight at depth `j` at every time of `[0, T i]`, and this constant is
nonnegative. -/
lemma weights_compare (j : ℕ) (h : j+1 ≤ k) :
    ∀ᶠ i in s.horizon.along,
    domin ((s.weights k ht le).clock (j+1) i) ((s.weights k ht le).clock j i)
      (s.old j i).compareCost ∧ 0 ≤ (s.old j i).compareCost := by
  filter_upwards [s.slotLate (j+1) dark_late] with i b
  rw [s.weights_eq k ht le (j+1) h,s.weights_eq k ht le j (Nat.le_of_succ_le h)]
  have hc : s.old (j+1) i = (s.old j i).add.child := by
    unfold old
    rw [Nat.add_succ, Start.run]
  exact ⟨compare_child s (s.old j i) (s.old (j+1) i) hc (ht i)
      ((le i).trans (s.falling.antitone (Nat.add_le_add_left (Nat.le_of_succ_le h) (i+1))))
      ((le i).trans (s.falling.antitone (Nat.add_le_add_left h (i+1)))) b,
    (by norm_num : (0:ℝ)≤2).trans (s.old j i).compare_pos⟩

/-- The coefficient class on the deck `s.stages k`, whose fields live on the label space of the
child of `s.old k i` and on the full interval `[0, (s.old k i).endTime]`. It is the class
`Envelopes.coefficients` at depth `k+1` for the insertion weights of the stages. -/
def regularSpace : Space (s.stages k) :=
  (s.weights k (fun i => (s.old k i).pos) (fun _ => le_rfl)).coefficients
    (fun i => (s.old k i).pos) (k+1)

/-- For every depth `k` the class `s.regularSpace k` has an early window on the intervals `[0,
s.stamp (i+1)]` with the rate `scaleRate 0`, independent of `k`. No hypothesis beyond the choice of
`s` is needed. -/
theorem regularWindow :
    Phase.Window s.horizon (scaleRate 0) (s.early k) (s.regularSpace k) := by
  let ht : ∀ i, 0 < (s.old k i).endTime := fun i => (s.old k i).pos
  let h : ∀ i, (s.old k i).endTime ≤ (s.old k i).endTime := fun _ => le_rfl
  exact (s.weights k ht h).window ht (s.early k).le
    (s.weights_quiet k ht h (s.early k).le) (k+1)

/-- If at every depth `k` all normalized finite Newton increments `s.finite k j p`, for every number
of steps `j` and each of the seven scalar entries `p`, belong to `s.regularSpace k` in the energy
mode, then `s.FiniteWindows` holds. The membership is a hypothesis here; `principal_windows` derives
it from `PrincipalData`. -/
theorem finite_windows
    (h : ∀ k j p, InSpace (s.regularSpace k) true (s.finite k j p)) : s.FiniteWindows :=
  ⟨scaleRate 0,fun k => ⟨_,s.regularWindow k,h k⟩⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start
