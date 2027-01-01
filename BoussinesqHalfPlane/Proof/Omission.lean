/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.LabelComparison

/-!
# Late masks ignore any fixed number of inactive angles

The comparison of two labels is iterated along the sequence of stages. `Slots.erase k` sets the
mirror angle to zero in the last `k` insertions, and `Slots.disk r k` is the set of labels which
this map sends into the `r`-neighbourhood of the periods. `Slots.zone` gives the coefficient
conditions `Zone` on `disk r k` from a bound on the change of the scenes under `erase k`.

`Slot.drift k` is the size allowed for this change after `k` steps; `Slot.wide` and `Slot.driftStep`
prove the numerical inequalities for all sufficiently large indices at each fixed `k`.
`Insertion.propagate` passes the bound `State.Near` from one stage to the next, with one more erased
angle, and `State.accepts` uses that the mask of a stage was chosen with the largest admissible
number of erased angles. The result is `Start.windows`: for every `k`, at all sufficiently late
stages the scenes near the label `(1,1)` vary by at most `drift k` under `erase k`, and the mask is
invariant under `erase k`. The stage from which this holds depends on `k`.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Set

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ι : Hom Plane P} {π : Hom P Plane} {Γ : Set P}
  {T H m l A D e K σ r width L R N B : ℝ} {ht : 0<T} {β : P → ℝ}
  {beam : Beam ht m H l β} {n : Plane} {θ : Field P T} {X : Body P T}
  {i k : ℕ} {a : Slots ι Γ π}

/-- Variation of the scene near the periods. For a material solution with Gevrey radius `r` and size
`A`, the scene at a label `p` within distance `width` of the set of periods differs from the scene
at the label `0` by at most `A · width/r` at every time. -/
lemma patchGap (old : Material ι Γ ht i r A θ X)
    {p : P} (hp : p ∈ patchSet Γ width) (t : Time T) :
    (atPath ι θ X 0 t).Gap (atPath ι θ X p t) (A*(width/r)) := by
  have y := old.sheet
  have z := old.stored
  have f {u : Field P T} (b : Mult ι r A u) (j : Repeats Γ u) :
      ‖u p t - u 0 t‖ ≤ A*(width/r) := by
    obtain ⟨v,w,w',v',rfl⟩ := patchSet_center p hp
    rw [j w w' v,Real.norm_eq_abs]
    exact (b.sup.sway v).point_le t v'
  have v {x : Vec P T} (b : Uniform ι r A x) (j : Periods Γ x) :
      ‖spot x p t - spot x 0 t‖ ≤ A*(width/r) :=
    max_le (f b.x j.x) (f b.y j.y)
  have u {F : Mat P T} (b : MatrixBound ι r A F) (j : PeriodicMat Γ F) :
      ‖entries F p t - entries F 0 t‖ ≤ A*(width/r) :=
    max_le (v b.x j.x) (v b.y j.y)
  exact ⟨u z.flow.a y.rep.a,u z.flow.b y.rep.b,u z.flow.c y.rep.c,
    u z.net y.repC,v z.heat y.repX⟩

/-- The conditions `Zone` on the larger set `disk width k`, whose labels need to be close to the
periods only after the last `k` mirror angles are set to zero. Let `(θ, X)` be a material solution
of radius `r` and size `A`, with `‖n‖ ≤ A` and a resonant beam, and suppose that on `disk width k`
the scenes at `p` and at `erase k p` differ by at most `D` at every time. If `WideTests` holds with
the total difference `A · width/r + D`, tolerance `σ` and a bound `K` for `e > 0` times the
amplitude at the label `0`, then `Zone` holds on `disk width k` with tolerance `σ`. -/
lemma Slots.zone (a : Slots ι Γ π) (old : Material ι Γ ht i r A θ X)
    (tests : WideTests T l A (A*(width/r)+D) K σ)
    (j : ‖n‖ ≤ A) (res : Resonance beam (frames ι X) (grad ι θ) n)
    (h : ∀ p ∈ a.disk width k, ∀ t,
      (atPath ι θ X (a.erase k p) t).Gap (atPath ι θ X p t) D)
    (u : 0<e) (w : ‖(gauges (beam.first u) 0).w‖ ≤ K) :
    Zone beam (frames ι X) (grad ι θ) n e σ (a.disk width k) := by
  refine tests.zone (C:=Fiber.D ι (net θ X)) j res ?_ u w
  intro p hp
  refine ⟨old.stored.scene _,old.stored.scene _,?_⟩
  intro t
  have z := patchGap old (p:=a.erase k p) (width:=width) hp t
  have y := h p hp t
  exact ⟨shift_cost z.flow y.flow,shift_cost z.vel y.vel,shift_cost z.acc y.acc,
    shift_cost z.net y.net,shift_cost z.heat y.heat⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.Scales

noncomputable section

open Filter Growth CompactRepair.Paired Transverse.Positive

namespace Slot

/-- The exponent `-(1/10) 2^(-k)` of the size allowed for the dependence on `k` ignored angles. -/
def exponent (k : ℕ) := (-1/10:ℝ)*(1/2)^k

/-- The exponent `-(1/10) 2^(-k)` is negative for every `k`. -/
lemma negExp (k : ℕ) : exponent k < 0 := by
  exact mul_neg_of_neg_of_pos (by norm_num) (by positivity)

/-- The exponent `-(1/10) 2^(-k)` is at least `-1/10`, the exponent of `tolerance`. -/
lemma lowerExp (k : ℕ) : (-1:ℝ)/10 ≤ exponent k := by
  have b := mul_le_mul_of_nonpos_left
    (pow_le_one₀ (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num) (n:=k))
    (show (-1:ℝ)/10 ≤ 0 by norm_num)
  rw [mul_one] at b
  exact b

/-- The number `H₁₉(i)^(-(1/10) 2^(-k))`, the bound in `State.Near k` for the change of the scenes
of a stage of index `i` when the last `k` mirror angles are erased. -/
def drift (k i : ℕ) := level 19 (exponent k) i

/-- The number `drift k i` is positive. -/
lemma drift_pos (k i : ℕ) : 0 < drift k i := level_pos _ _ _

/-- For each fixed `k`, `drift k` at the index of a slot has rate at most `-1` at index 16, as the
index of the slot tends to infinity: a fixed negative power at index 19 is smaller than every power
at index 16. -/
lemma drift16 (k : ℕ) : Growth horizon 16 (-1) (fun x => drift k x.i) := by
  intro v _
  have j : Growth horizon 19 0 (fun x => (level 16 v x.i)⁻¹) :=
    (Growth.level_up horizon (by decide : 16<19) (-v)).transfer
      (Eventually.of_forall fun _ => (level_neg _ _ _).symm)
  exact (grow horizon 19 (exponent k)).abs.compare j
    (by linarith [negExp k]) (Eventually.of_forall fun _ => level_pos _ _ _)

/-- If `A` has rate at most zero at index 16, then so does `coefficientCost A`. -/
lemma coeffG {A : Slot → ℝ} (a : Growth horizon 16 0 A) :
    Growth horizon 16 0 (fun x => coefficientCost (A x)) := by
  have v := ((num _ _ 2).mul a).mul a
  exact v.plus (((num _ _ 4).mul v).mul v)

/-- If `A` has rate at most zero and `D` has rate at most `v` at index 16, then `coefficientGap A D`
has rate at most `v` at index 16. -/
lemma coeffDG {A D : Slot → ℝ} (a : Growth horizon 16 0 A) {v : ℝ}
    (d : Growth horizon 16 v D) :
    Growth horizon 16 v (fun x => coefficientGap (A x) (D x)) := by
  have z := ((num _ _ 2).mul_left d).mul_right a
  have m := ((num _ _ 2).mul a).mul a
  exact z.plus (((num _ _ 8).mul m).mul_left z)

/-- If `A` has rate at most zero at index 16, then so does `responseRate T l A`, with `T` the end
time of the cycle of the slot and `l` its ray bound `Slot.rays`. -/
lemma responseG {A : Slot → ℝ} (a : Growth horizon 16 0 A) :
    Growth horizon 16 0 (fun x => responseRate x.c.stop x.rays (A x)) := by
  have u := repeated.rayCost.up (by decide : 14<16)
  have j := (repeated.span.up (by decide : 14<16)).priceG u
  exact ((num _ _ 2).mul j).mul (u.plus ((num _ _ 3).mul (j.mul (u.mul a))))

/-- For each fixed `k` and all slots of sufficiently large index `i`, the conditions `WideTests`
hold with `T` the end time of the cycle, `l` the ray bound of the slot, scene size `A = H₁₃(i)`,
weight bound `H₁₄(i)`, tolerance `quota i = 2^(-(i+5))` and difference `D = A · width/previous i +
drift k i`. The first term of `D` is the variation of the scenes over the width of the mask, the
second the dependence on the `k` ignored angles. -/
lemma wide (k : ℕ) : ∀ᶠ x in late, WideTests x.c.stop x.rays (scale 13 x.i)
    (scale 13 x.i * (width (previous x.i) x.i/previous x.i) + drift k x.i)
    (scale 14 x.i) (quota x.i) := by
  have u := repeated.rayCost.up (by decide : 14<16)
  have j := (repeated.span.up (by decide : 14<16)).priceG u
  have a := (self_scale horizon 13).up (by decide : 13<16)
  have b := (self_scale horizon 14).up (by decide : 14<16)
  have c := coeffG a
  have w : Growth horizon 16 (-1) (fun x => width (previous x.i) x.i/previous x.i) := by
    apply ((grow horizon 16 (-1)).times (grow horizon 16 (-1))).weaken
      (by norm_num : (-1:ℝ)+ -1 ≤ -1) |>.transfer
    filter_upwards with x
    unfold width reach shrink
    rw [mul_assoc,mul_div_cancel_left₀ _ (previous_pos _).ne']
    rfl
  have d := (a.mul_left w).plus (drift16 k)
  have v := coeffDG a d
  have q := ((num _ _ 2).mul_left d).mul_right a
  have l := ((num _ _ 3).mul j).mul_left v
  have t := (responseG c).mul_left v
  have m := u.mul_left v
  have z := (t.mul_right b).mul_right c
  have y := ((j.mul (u.mul c)).mul b).mul_left v
  have r := (z.plus (b.mul_left v)).plus ((num _ _ 2).mul_left (z.plus y))
  have p := r.compare (quota_growth horizon (by decide : 0<16)) (by norm_num)
    (Eventually.of_forall fun _ => quota_pos _)
  filter_upwards [q.le_const (by norm_num) zero_lt_one,
    l.le_const (by norm_num) (by norm_num : 0<(1:ℝ)/2),
    t.le_const (by norm_num) (by norm_num : 0<(1:ℝ)/2),
    m.le_const (by norm_num) zero_lt_one,p] with x i e f g h
  exact ⟨i,e,f,g,h⟩

/-- The factor `starRate T l A` with `T` the end time of the cycle, `l` the ray bound of the slot
and `A = H₁₄(i)` has rate at most zero at index 16. -/
lemma rateG : Growth horizon 16 0 (fun x => starRate x.c.stop x.rays (scale 14 x.i)) := by
  have u := repeated.rayCost.up (by decide : 14<16)
  have j := (repeated.span.up (by decide : 14<16)).priceG u
  have a := (self_scale horizon 14).up (by decide : 14<16)
  have c := coeffG a
  have d := num horizon 16 1
  have b := (num horizon 16 2).mul a
  have y := (j.mul (u.mul c)).mul b
  have z := ((responseG c).mul (coeffDG a d)).mul b
  exact d.plus (((num _ _ 4).mul ((z.mul (b.mul a)).plus
    (y.mul (((num _ _ 2).mul d).mul a)))).mul a)

/-- For each fixed `k` and all slots of sufficiently large index `i`, with `P = Transverse.price T
(3 l⁴)` for the end time `T` and the ray bound `l` of the slot, one has `3 P · coefficientGap
(H₁₄(i)) (drift k i) ≤ 1/2` and `starRate T l (H₁₄(i)) · drift k i + 2 · tolerance i ≤ drift (k+1)
(i+1)`. The second inequality is the recurrence of `correctedGap`; it holds because the exponent of
`drift (k+1) (i+1)` relative to `H₁₉(i)` is `6/5 · 1/2` times that of `drift k i` and hence larger.

The index from which the inequalities hold depends on `k`. -/
lemma driftStep (k : ℕ) : ∀ᶠ x in late,
    3*Transverse.price x.c.stop (constant x.rays)*coefficientGap (scale 14 x.i) (drift k x.i)
      ≤ 1/2 ∧
    starRate x.c.stop x.rays (scale 14 x.i)*drift k x.i + 2*tolerance x.i ≤
      drift (k+1) (x.i+1) := by
  have u := repeated.rayCost.up (by decide : 14<16)
  have j := (repeated.span.up (by decide : 14<16)).priceG u
  have a := (self_scale horizon 14).up (by decide : 14<16)
  have l := ((num _ _ 3).mul j).mul_left (coeffDG a (drift16 k))
  have r := (rateG.up (by decide : 16<19)).mul_left (grow horizon 19 (exponent k))
  have v := (num horizon 19 2).mul_left ((grow horizon 19 (-1/10)).weaken (lowerExp k))
  have i : exponent k < exponent (k+1)*ratio 19 := by
    have h := negExp k
    rw [show exponent (k+1) = exponent k * (1/2) by unfold exponent; rw [pow_succ,mul_assoc]]
    norm_num [ratio]
    linarith
  filter_upwards [l.le_const (by norm_num) (by norm_num : 0<(1:ℝ)/2),(r.plus v).upper i]
    with x w z
  refine ⟨w,?_⟩
  rw [drift,drift,level_succ]
  exact z

end Slot

end

end BoussinesqWholePlane.Fiber.Scales

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Filter Set Topology Endpoint Scales Transverse.Positive

/-- If two scenes differ by at most `e` and `e ≤ f`, then they differ by at most `f`. -/
lemma gapMono {x y : Scene} {e f : ℝ} (h : x.Gap y e) (i : e ≤ f) : x.Gap y f :=
  ⟨h.flow.trans i,h.vel.trans i,h.acc.trans i,h.net.trans i,h.heat.trans i⟩

variable {s : Start} {a : State s}

namespace State

variable (a : State s)

/-- The scene of the stage at a label measured from the center `(1,1)`: at `p` it is the scene of
the solution at the label `p + ι(1,1)`, on the full existence interval. -/
def centered := atPath a.ι (offset (a.ι core) a.θ) (on3 (slide (a.ι core)) a.X)

/-- The scenes near the center depend little on the last `k` mirror angles: for any two labels `p`,
`q` with the same image under `erase k` and with physical component of `p` of norm at most `1/4`,
the centered scenes at `p` and `q` differ by at most `drift k i` at every time, where `i` is the
index of the stage. The map `erase k` preserves the physical component, so that the condition on `p`
holds for `q` as well. -/
def Near (k : ℕ) : Prop :=
  ∀ p q, ‖a.π p‖ ≤ 1/4 → a.deck.erase k p = a.deck.erase k q → ∀ t,
    (a.centered q t).Gap (a.centered p t) (Slot.drift k a.i)

/-- The bound `State.Near` for the solution restricted to the time interval that ends with the shear
cycle: if `a.Near k` holds, `p` and `q` have the same image under `erase k`, and the physical
component of `p` has norm at most `1/4`, then the scenes at `p` and `q` of the translated and
restricted solution, over which the next wave is inserted, differ by at most `drift k i` at every
time. -/
lemma nearCut {k : ℕ} (h : a.Near k) (p q : a.P) (hp : ‖a.π p‖ ≤ 1/4)
    (e : a.deck.erase k p = a.deck.erase k q) (t : Time a.endTime) :
    (atPath a.ι a.temp a.path q t).Gap (atPath a.ι a.temp a.path p t) (Slot.drift k a.i) := by
  have r := a.station.flow
  have j (y : a.P) : atPath a.ι a.temp a.path y t = a.centered y (toTime a.valid t) :=
    cut_atPath a.ι r.energy.nice r.heat.smooth a.valid y t
  rw [j,j]
  exact h p q hp e _

/-- Every stage satisfies `State.Near 0`, because `erase 0` is the identity. -/
lemma nearZero : a.Near 0 := by
  intro p q _ e t
  rw [a.deck.zero] at e
  have eq : p = q := e
  subst q
  have b := (Slot.drift_pos 0 a.i).le
  constructor <;> rwa [sub_self,norm_zero]

/-- If a stage satisfies `Near k`, if `k` is at most its ceiling, and if `WideTests` holds with the
numbers of the stage, then the mask of the next insertion ignores at least `k` mirror angles: `k ≤
a.add.k`. The proof derives `Zone` on `disk k` from `Slots.zone` and uses that `a.add.k` is the
largest number up to the ceiling for which `Zone` holds. -/
lemma accepts {k : ℕ} (h : a.Near k) (m : k ≤ a.ceiling)
    (test : WideTests a.endTime a.cost (Scales.scale 13 a.i)
      (Scales.scale 13 a.i * (a.size/previous a.i) + Slot.drift k a.i)
      (Scales.scale 14 a.i) (quota a.i)) : k ≤ a.add.k := by
  apply a.add.maximal k m
  exact a.deck.zone a.active.material test a.active.size a.add.res
    (fun p e => a.nearCut h p (a.deck.erase k p) (a.patch k p e)
      (a.deck.nested (le_refl k) p).symm)
    a.add.entry.pos a.add.sh.ing.gauge

end State

namespace Insertion

variable (z : Insertion a)

/-- The slope `dz ψ` of the wave profile depends only on the new angle: it has the same value at two
labels of `P × ℝ` with the same second component. -/
lemma slope_eq {p q : a.P × ℝ} (e : p.2 = q.2) (t : Time a.endTime) :
    dz z.ψ p t = dz z.ψ q t := by
  have b : a.size ≤ 1/4 := a.plan.step.suit.short
  have d : Repeats (nextPeriods a.Γ) (Bump.pulse (T:=a.endTime) a.size) :=
    Bump.ringlet_repeat.scale _
  rw [z.profile,dz_prim (Bump.pulse_bound a.width_pos b) (d.vertical a.origin),
    Bump.osc_pulse a.width_pos b,Bump.osc_pulse a.width_pos b,e]

/-- Accuracy of the principal scene near the center. Let `p` be a label of the child whose physical
component has norm at most `1/4`. At every time the principal scene of the inserted wave over the
translated old solution, evaluated without the mirror angle, differs from the centered scene of the
child at `p` by at most `tolerance i = H₁₉(i)^(-1/10)`, with `i` the index of the old stage. In this
region only the wave at `(1,1)` is present in the principal update. -/
lemma localGap (p : (a.P × ℝ) × ℝ) (i : ‖a.π p.1.1‖ ≤ 1/4) (t : Time a.endTime) :
    (z.signal.atStar a.ι a.temp a.path a.dir p.1 t).Gap (z.child.centered p t)
      (tolerance a.i) := by
  let o := a.extension core
  have eq : a.π (p+o).1.1 = a.π p.1.1 + core :=
    (map_add a.π p.1.1 (a.ι core)).trans (congrArg _ (a.hist.anchor.right core))
  have l : 0 ≤ (a.π (p+o).1.1).1 := by
    rw [eq]
    change 0 ≤ (a.π p.1.1).1+1
    linarith only [(abs_le.mp ((abs_fst _).trans i)).1]
  have r : 0 ≤ (a.π (p+o).1.1).2 := by
    rw [eq]
    change 0 ≤ (a.π p.1.1).2+1
    linarith only [(abs_le.mp ((abs_snd _).trans i)).1]
  have u := (quadrantOn (g:=a.groupAct) (θ:=a.temp0) (X:=a.path0)
    z.flight a.plan.step.fit (soundSlope z.flight _) a.sym a.old.anchor (a.patch z.k)
    z.result (p+o) l r t).1
  have j := gapMono u a.reserves.repeatedTests.gap
  unfold originStar at j
  rw [show p+o+ -(Mirror.pairDeck a.ι a.dir (wavelength (6/5) a.slot.i) core) =
    p from add_neg_cancel_right p o] at j
  have w : z.child.centered p t = atPath a.extension z.heat z.Q (p+o) t :=
    sceneShift a.extension o ⟨z.heat,z.Q,0,0⟩ p t
  rw [w]
  exact j

/-- Passage of `State.Near` to the next stage. Suppose that the stage `a` satisfies `Near k`, that
its mask ignores at least `k` mirror angles, `k ≤ z.k`, and that the two inequalities of
`Slot.driftStep` hold for the numbers of `a`. Then the child satisfies `Near (k+1)`: the additional
erased angle is the mirror angle of the new wave. -/
lemma propagate {k : ℕ} (h : a.Near k) (b : k ≤ z.k)
    (tests : 3*Transverse.price a.endTime (constant a.cost)*
        coefficientGap (Scales.scale 14 a.i) (Slot.drift k a.i) ≤ 1/2 ∧
      starRate a.endTime a.cost (Scales.scale 14 a.i)*Slot.drift k a.i +
        2*tolerance a.i ≤ Slot.drift (k+1) (a.i+1)) :
    z.child.Near (k+1) := by
  intro p q hp he t
  change a.deck.more k p = a.deck.more k q at he
  have e : a.deck.erase k p.1.1 = a.deck.erase k q.1.1 :=
    congrArg (fun y => y.1.1) he
  have eq : p.1.2 = q.1.2 := congrArg (fun y => y.1.2) he
  have f : a.π p.1.1 = a.π q.1.1 := by
    rw [←a.deck.phys k p.1.1,e,a.deck.phys]
  have m : z.f p.1.1 = z.f q.1.1 := by
    rw [←z.frozen p.1.1,←z.frozen q.1.1,←a.deck.nested b p.1.1,e,a.deck.nested b]
  have j : ‖a.π p.1.1‖ ≤ 1/4 := hp
  have l : ‖a.π q.1.1‖ ≤ 1/4 := by rwa [←f]
  exact gapMono (correctedGap z.sh (a:=p.1) (c:=q.1)
    (a.nearCut h _ _ j e) tests.1 t (congrArg (fun f : Line a.endTime => f t) m)
      (z.slope_eq eq t) (z.localGap p j t) (z.localGap q l t)) tests.2

end Insertion

namespace Start

variable (s : Start)

/-- A property that holds for all slots of sufficiently large index holds for the slot of the `n`-th
stage for all sufficiently large `n`. -/
lemma eventually_slot {F : Slot → Prop} (h : ∀ᶠ x in Slot.late, F x) :
    ∀ᶠ n in atTop, F (s.run n).slot := by
  obtain ⟨i,u⟩ := Slot.all h
  filter_upwards [eventually_ge_atTop i] with n v
  apply u
  change i ≤ (s.run n).i
  rw [s.indices]
  omega

/-- Late masks ignore any fixed number of inactive angles. For every `k`, all sufficiently late
stages `n` satisfy `Near k`, and the mask of the insertion over stage `n` is invariant under `erase
k'` for a number `k' ≥ k`. The stage from which this holds depends on `k`, and no rate is given.

The proof is by induction on `k`: `Insertion.propagate` gives `Near (k+1)` one stage later, and
`State.accepts` with `Slot.wide` gives the bound on the mask. This theorem is not related to the
hypothesis `Start.Windows`. -/
theorem windows (k : ℕ) :
    ∀ᶠ n in atTop, (s.run n).Near k ∧ k ≤ (s.run n).add.k := by
  induction k with
  | zero => exact Eventually.of_forall fun n => ⟨(s.run n).nearZero,Nat.zero_le _⟩
  | succ k ih =>
    have h : ∀ᶠ n in atTop, (s.run (n+1)).Near (k+1) ∧ k+1 ≤ (s.run (n+1)).ceiling := by
      filter_upwards [ih,s.eventually_slot (Slot.driftStep k)] with n a b
      exact ⟨(s.run n).add.propagate a.1 a.2 b,Nat.succ_le_succ a.2⟩
    obtain ⟨j,r⟩ := eventually_atTop.1 h
    filter_upwards [eventually_ge_atTop (j+1),s.eventually_slot (Slot.wide (k+1))] with n u v
    obtain ⟨x,y⟩ := show (s.run n).Near (k+1) ∧ k+1 ≤ (s.run n).ceiling from by
      cases n with
      | zero => omega
      | succ m => exact r m (by omega)
    exact ⟨x,(s.run n).accepts x y v⟩

end Start

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired
