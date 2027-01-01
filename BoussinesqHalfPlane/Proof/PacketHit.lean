/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Discrepancy

/-!
# Response to the centred temperature packet

Applies the discrepancy estimates to the temperature packet of the actual insertion, translated so
that its patch lies at the physical point `(1,1)`. `RegularOld.changeEnd` transports the controlled
inverse at one depth to the class built from the envelopes of a later terminal stage. `centerFrozen`
shows that the packet profile is local and eventually independent of the inactive angles,
`centerMode` gives the bounds for the scalar initial value problem, and `centerExtend` passes from
the single patch to the larger cover formed by this patch and its image under the point reflection.
`centerHit` proves that the amplitude response and its first two time derivatives are local with a
weighted discrepancy of every order, and `RegularOld.hit` states this for the actual coefficients
whenever `RegularOld` holds at the same depth.

The module also defines the cover and the erasure of each of the two carriers, on restricted time
intervals (`groupCover`, `groupKeep`) and on the full ones (`bandCover`, `bandKeep`).
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Phase Scales Filter Endpoint

variable {s : Start} {k m : ℕ} {T : ℕ → ℝ}
  (ht : ∀ i, 0 < T i) (v : ∀ i, T i ≤ (s.old m i).endTime)
  (e : ∀ i, s.stamp (i+1) ≤ T i) (b : k ≤ m)

/-- The cover for the carrier `d` at depth `k` on the time intervals `[0, V i]`, built from the time
weights `w`: the supports near `(1,1)` and `(-1,-1)` for `d = false`, and near `(1,-1)` and `(-1,1)`
for `d = true`. -/
abbrev groupCover {V : ℕ → ℝ} (w : Envelopes s V) (k : ℕ) (hv : ∀ i, 0 < V i)
    (d : Bool) : Cover (s.atDepth k hv) :=
  if d then (w.branches hv k).right else (w.branches hv k).left

/-- The erasure for the carrier `d` at depth `k` on the deck with time intervals `[0, V i]`; it sets
the angles of the other carrier to zero in the last `k` pairs of old angles. -/
abbrev groupKeep {V : ℕ → ℝ} (w : Envelopes s V) (k : ℕ) (hv : ∀ i, 0 < V i)
    (d : Bool) : (s.atDepth k hv).Erasure :=
  if d then (w.branches hv k).keepB k else (w.branches hv k).keepA k

/-- For any time weights `w` on the intervals `[0, V i]`, any depth `k` and either carrier, the
cover `groupCover` is saturated under the erasure `groupKeep`. -/
lemma groupSaturation {V : ℕ → ℝ} (hv : ∀ i, 0 < V i) (w : Envelopes s V) (k : ℕ) (d : Bool) :
    Saturated (groupCover w k hv d) (groupKeep w k hv d) := by
  cases d
  · exact (w.saturation hv k).1
  exact (w.saturation hv k).2

/-- If `k ≤ m` and `T i` is at most the end time of the stage `s.old m i`, then `T i` is at most the
end time of the earlier stage `s.old k i`, because the end times decrease along the construction. -/
lemma atEarlier (v : ∀ i, T i ≤ (s.old m i).endTime) (b : k ≤ m) (i : ℕ) :
    T i ≤ (s.old k i).endTime :=
  (v i).trans (s.falling.antitone (Nat.add_le_add_left b (i+1)))

include e in
/-- Change of the terminal stage. Suppose `RegularOld` holds at depth `k`, let `k ≤ m`, and let the
times satisfy `0 < T i`, `T i` at most the end time of `s.old m i`, and `s.stamp (i+1) ≤ T i`. Then
the exact coefficients of depth `k` on `[0, T i]` belong to the class of depth `k` built from the
envelopes `s.weights m` of the later terminal stage, and their mixed projected inverse preserves
that class. -/
theorem RegularOld.changeEnd (h : s.RegularOld k) :
    let C := (s.weights m ht v).coefficients ht k
    Phase.Flow C (s.jac k ht (atEarlier v b)) ∧
    Coef C (s.stressCut k ht (atEarlier v b)) ∧
    MixedPreserves C (s.jac k ht (atEarlier v b)) (s.stressCut k ht (atEarlier v b)) := by
  intro C
  obtain ⟨f,g,p⟩ := h ht (atEarlier v b) e
  have l := s.folds_between k m ht (atEarlier v b) ht v (fun _ => le_rfl) k
    (Nat.le_succ _) (b.trans (Nat.le_succ _))
  have r := s.folds_between m k ht v ht (atEarlier v b) (fun _ => le_rfl) k
    (b.trans (Nat.le_succ _)) (Nat.le_succ _)
  refine ⟨f.cut l,g.cut l,p.invert,?_⟩
  intro x X y q
  exact (p.carry (y.cut r) q).cut l

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

namespace BoussinesqWholePlane.Fiber

noncomputable section

open Filter Set CompactRepair.Paired Endpoint

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {S : Set P} {L : Hom P P}
  {T A B E K M r : ℝ} {ρ : Clock T} {f : Field P T}
  {a : Jet P T} {bc : Bool} {U : P → Transverse.Datum T K bc}

/-- If a field has a weighted Gevrey bound with support in `S`, then its translate `p ↦ f (p + w)`
has the same bound with support in the set of `p` with `p + w ∈ S`. -/
lemma Fast.shiftPatch (h : Fast S ρ r A f) (w : P) :
    Fast {p | p+w ∈ S} ρ r A (offset w f) :=
  ⟨fun p j => h.support (p+w) j,h.bound.offset w⟩

/-- A Gevrey bound on the derivatives of positive order is unchanged when the field is translated in
the label. -/
lemma High.shiftPatch (h : High r A f) (w : P) :
    High r A (offset w f) := by
  obtain ⟨b,d,m⟩ := h.jets
  refine ⟨h.rad,h.smooth.comp (contDiff_id.add contDiff_const),b,?_,m⟩
  intro p n
  unfold offset
  rw [iteratedFDeriv_comp_add_right]
  exact d _ _

/-- The hypotheses `ModeBound` of the weighted scalar inverse are invariant under translation by a
label `w`: they hold for the translated coefficients and the translated scalar data on the set of
`p` with `p + w ∈ S`, with the same time weight, radius and constants. -/
lemma ModeBound.shiftPatch (h : ModeBound S ρ r B M a U) (w : P) :
    ModeBound {p | p+w ∈ S} ρ r B M (on3 (offset w) a) (offset w U) :=
  ⟨h.closed.preimage (continuous_id.add continuous_const),h.time,h.k,h.m,
    fun p => h.data (p+w),
    ⟨h.high.a.shiftPatch w,h.high.b.shiftPatch w,h.high.c.shiftPatch w⟩,h.small,
    fun p j => h.front (p+w) j,fun p j => h.back (p+w) j⟩

end

end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Filter Set Phase Scales Endpoint

variable (s : Start) (k : ℕ)

/-- The end time of the stage `s.old k i` is positive. -/
abbrev pitchTimes (i : ℕ) : 0 < (s.old k i).endTime := (s.old k i).pos

/-- The end time of the stage `s.old k i` is at most itself. This trivial inequality is the argument
needed to use the constructions on restricted intervals on the full interval. -/
abbrev pitchEnd (i : ℕ) : (s.old k i).endTime ≤ (s.old k i).endTime := le_rfl

/-- The deck of depth `k` on the full time intervals: at the index `i` the label space of the stage
`s.old k i` and the interval from `0` to its end time. -/
abbrev pitchDeck := s.atDepth k (s.pitchTimes k)

/-- The cover for the carrier `d` at depth `k` over the full time intervals: its supports are the
labels near `(1,1)` and `(-1,-1)` for `d = false`, and those near `(1,-1)` and `(-1,1)` for `d =
true`. -/
abbrev bandCover (d : Bool) : Cover (s.pitchDeck k) :=
  groupCover (s.weights k (s.pitchTimes k) (s.pitchEnd k)) k (s.pitchTimes k) d

/-- The erasure for the carrier `d` at depth `k`: a linear projection of the labels that sets to
zero, in each of the last `k` pairs of old angles, the angle of the other carrier. For `d = true` it
is the projection for `d = false` conjugated by the label map of the reflection `(x₁, x₂) ↦ (x₁,
-x₂)`. -/
abbrev bandKeep (d : Bool) : (s.pitchDeck k).Erasure :=
  groupKeep (s.weights k (s.pitchTimes k) (s.pitchEnd k)) k (s.pitchTimes k) d

/-- At every depth `k` the Gevrey radii `(s.old k i).radius`, at which the insertions are performed,
are admissible. -/
lemma pitchRadius : Broad s.horizon (fun i => (s.old k i).radius) := by
  have h : Growth s.horizon 18 0 (fun i => (shrink (s.old k i).i)⁻¹) :=
    ((s.oldLevel k 16 1).up (by decide : 16<18)).transfer
      (Eventually.of_forall fun i => by simp [shrink,level_neg])
  have u : Growth s.horizon 18 (1*(ratio 18)^(k+1))
      (fun i => (previous (s.old k i).i)⁻¹) :=
    (s.oldLevel k 18 1).transfer (Eventually.of_forall fun i => by simp [previous,level_neg])
  exact ⟨Eventually.of_forall fun i => (s.old k i).radius_pos,_,
    ((u.inv_mul h).inv_mul h).inv_div (Growth.num _ _ 16)⟩

/-- At every depth `k` the ray size constants `(s.old k i).cost` have growth rate at most zero at
index 19. -/
lemma pitchCost : Cost s.horizon 0 (fun i => (s.old k i).cost) :=
  s.slotCost k (Slot.repeated.rayCost.up (by decide : 14<19))

/-- At every depth `k` the norm bounds `modeCost` of the weighted scalar inverse have growth rate at
most zero at index 19, for the full interval of the stage `s.old k i`, the constant `3 l⁴` with `l`
its ray size constant, and the factor `2` for the comparison of time weights. -/
lemma modePrice : Cost s.horizon 0 (fun i => modeCost (s.old k i).endTime
    (Transverse.Positive.constant (s.old k i).cost) 2) :=
  ((Growth.num _ _ 2).mul
    ((s.slotCost k (Slot.repeated.span.up (by decide : 14<19))).priceG
      (s.pitchCost k))).mul ((Growth.num _ _ _).power 2)

/-- The family of scalar initial value problems, one for each label, attached to the beam inserted
at the stage `s.old k i` and the wave amplitude `e`. The solutions have zero position and velocity
at time `0`, and the datum at the label `p` carries the time weight `e` times the amplitude of the
ray at `p`. -/
def patchClock (i : ℕ) := (s.old k i).add.beam.first (s.old k i).add.entry.pos

/-- The cover of the single patch at depth `k`. Its support is the set of labels `p` for which `p`
minus the label of `(1,1)` lies in the disk used by the insertion at the stage `s.old k i`, so its
physical positions lie near `(1,1)`; its time envelope is the wave amplitude `e` times the amplitude
of the central ray. -/
def centerCover : Cover (s.pitchDeck k) where
  set i := (s.old k i).deck.centered (s.old k i).size (s.old k i).add.k
  clock i := gauges (s.patchClock k i) 0
  closed i := (s.old k i).add.sh.ing.closed.preimage
    (continuous_id.add (continuous_const (y:= -((s.old k i).ι core))))
  tile i := physicalTile (s.old k i).hist.anchor ((s.old k i).deck.centeredSmall
    (s.old k i).hist.anchor (s.old k i).plan.step.suit.short)
  small := ((s.oldLevel k 14 1).up (by decide : 14<19)).via
    (Eventually.of_forall fun i => ⟨norm_nonneg _,(s.old k i).add.sh.ing.gauge⟩)

/-- The erasure of the inactive angles at depth `k`: the projection `erase k` of the label space of
`s.old k i`, which sets to zero the second new angle, that of the mirror carrier, in each of the `k`
most recent insertions and keeps the first. -/
abbrev centerKeep : (s.pitchDeck k).Erasure := s.bandKeep k false

/-- The single patch at depth `k` is saturated for the erasure `s.centerKeep k`: eventually the
erasure is a projection of norm at most one, a label lies in the patch exactly when its image does,
and periods are mapped to periods. -/
lemma centerSaturation : Saturated (s.centerCover k) (s.centerKeep k) := by
  filter_upwards [s.oldOmit k] with i v
  let a := s.old k i
  exact ⟨a.deck.stableOffset (-(a.ι core)) v a.size,fun _ j => a.deck.period k _ j⟩

/-- The temperature amplitude of the packet inserted at the stage `s.old k i`, that is the wave
amplitude `e` times the cutoff `f`, translated so that it is centred at the label of `(1,1)`. -/
def centerHeat : (s.pitchDeck k).Fn := fun i =>
  let a := s.old k i
  offset (-(a.ι core)) (a.add.e • a.add.f)

/-- The translated temperature amplitude `s.centerHeat k` is local for the single patch, and
eventually it does not change when the inactive angles are erased. -/
lemma centerFrozen : FrozenLocal (s.centerCover k) (s.centerKeep k) (s.centerHeat k) := by
  refine ⟨Local.mk (s.pitchRadius k)
    ((s.pitchCost k).mul ((s.oldLevel k 9 1).up (by decide : 9<19))) ?_,?_⟩
  · filter_upwards with i
    let a := s.old k i
    let z := a.add
    exact ⟨Raw.shiftRepeats (z.sh.ing.repeats.scale z.e) (-(a.ι core)),
      (z.beam.heat z.entry.pos z.sh.ing.support z.sh.ing.cut).shiftPatch (-(a.ι core))⟩
  filter_upwards [s.oldOmit k] with i v
  let a := s.old k i
  exact a.deck.frozenOffset (-(a.ι core)) v (f:=a.add.e • a.add.f)
    (fun p => congrArg (a.add.e • ·) (a.add.frozen p))

/-- The amplitude response of the beam to the temperature packet, translated so that it is centred
at the label of `(1,1)`: the triple `(c, c', c'')` where `c` solves the scalar amplitude equation
with the horizontal ray component times the packet amplitude as right side and `c = c' = 0` at time
`0`. -/
def centerJet : (s.pitchDeck k).J1 := fun i =>
  let a := s.old k i
  on3 (offset (-(a.ι core))) (a.add.beam.hit a.add.entry.pos (a.add.e • a.add.f))

/-- The coefficient triple `s.actualCoeff k` of the scalar amplitude equation on the full interval
of the stage `s.old k i`. -/
abbrev centerCoeff := s.actualCoeff k (s.pitchTimes k) (s.pitchEnd k)

/-- The factor `s.actualDrive k`, the translated horizontal ray component, on the full interval of
the stage `s.old k i`. -/
abbrev centerDrive := s.actualDrive k (s.pitchTimes k) (s.pitchEnd k)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Filter Set Phase Scales Endpoint

variable (s : Start) (k : ℕ)

/-- The family of scalar initial value problems `s.patchClock k i` translated by minus the label of
`(1,1)`, so that the central ray sits at that label. -/
def centerData (i : ℕ) := offset (-((s.old k i).ι core)) (s.patchClock k i)

/-- At every index `i`, for some smallness constant `B`, the hypotheses `ModeBound` of the weighted
scalar inverse hold for the single patch and its envelope, with the radius of the stage `s.old k i`,
the comparison factor `2`, the coefficients `s.centerCoeff k i` and the initial value problems
`s.centerData k i`. -/
lemma centerMode (i : ℕ) : ∃ B, ModeBound ((s.centerCover k).set i)
    ((s.centerCover k).clock i) (s.old k i).radius B 2
    (s.centerCoeff k i) (s.centerData k i) := by
  let a := s.old k i
  let z := a.add
  obtain ⟨_,_,b⟩ := z.sh.ing.control
  exact ⟨_,(b.head z.sh.ing.closed z.sh.ing.nearby z.entry.pos).shiftPatch (-(a.ι core))⟩

/-- The translated response `s.centerJet k i` is the solution of the translated initial value
problems `s.centerData k i` with right side the product of `s.centerDrive k` and `s.centerHeat
k`. -/
lemma centerAnswer (i : ℕ) :
    s.centerJet k i = answer (s.centerData k i) ((s.centerDrive k * s.centerHeat k) i) := rfl

/-- The left cover of depth `k` on the full intervals, built from the envelopes of the terminal
stage `k`. Its support consists of the patch near `(1,1)` and its image under the point reflection,
near `(-1,-1)`. -/
abbrev centerMain : Cover (s.pitchDeck k) := s.bandCover k false

/-- The single patch is contained in the support of the cover `s.centerMain k`. -/
lemma centerInside (i : ℕ) : (s.centerCover k).set i ⊆ (s.centerMain k).set i :=
  fun _ h => Or.inl h

/-- At every time the envelope of the single patch is at most the envelope of the cover
`s.centerMain k`. -/
lemma centerWeight (i : ℕ) :
    domin ((s.centerCover k).clock i) ((s.centerMain k).clock i) 1 := by
  let a := s.old k i
  let z := a.add
  change domin (gauges (z.beam.first z.entry.pos) 0)
    ((s.weights k (s.pitchTimes k) (s.pitchEnd k)).clock k i) 1
  rw [s.weights_eq k _ _ k le_rfl i]
  exact z.beam.subclock z.entry.pos (floor_pos a.i).le a.pos le_rfl 0

/-- If a family is local for the single patch and satisfies `ShiftSmall` there, then it is local for
the cover `s.centerMain k` and satisfies `ShiftSmall` for it, with the same erasure. -/
lemma centerExtend {f : (s.pitchDeck k).Fn}
    (i : Local (s.centerCover k) f) (j : ShiftSmall (s.centerCover k) (s.centerKeep k) f) :
    Local (s.centerMain k) f ∧ ShiftSmall (s.centerMain k) (s.centerKeep k) f := by
  constructor
  · apply Gauge.map i
    filter_upwards with n
    intro r u h
    exact ⟨h.per,by simpa only [one_mul] using
      (h.fast.subset (s.centerInside k n)).change (s.centerWeight k n) zero_le_one⟩
  intro a
  apply Gauge.map (j a)
  filter_upwards with n
  intro r u h
  simpa only [one_mul] using (h.subset (s.centerInside k n)).change (s.centerWeight k n) zero_le_one

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Filter Set Phase Scales Endpoint

variable {s : Start} {k : ℕ}
    {C : Space (s.pitchDeck k)} {R : Cover (s.pitchDeck k)} {M : (s.pitchDeck k).Erasure}

/-- Let `C` be a class on the depth-`k` deck whose members have rapidly small traces on the cover
`s.centerMain k` under `s.centerKeep k` and on some second cover. If the coefficients `s.centerCoeff
k` and the factor `s.centerDrive k` of the scalar amplitude equation belong to the multiplier
version of `C`, then the response `s.centerJet k` and its first two time derivatives are local for
`s.centerMain k` and satisfy the weighted discrepancy condition `ShiftSmall`. -/
theorem centerHit (u : Trio C false (s.centerCoeff k)) (w : InSpace C false (s.centerDrive k))
    (t : Traced C (s.centerMain k) R (s.centerKeep k) M) :
    LJ (s.centerMain k) (s.centerJet k) ∧
    Tri (ShiftSmall (s.centerMain k) (s.centerKeep k)) (s.centerJet k) := by
  let S := s.centerCover k
  let L := s.centerKeep k
  have tr {f : (s.pitchDeck k).Fn} (j : InSpace C false f) : RapidTrace S L f :=
    (t j).1.subset (Eventually.of_forall (s.centerInside k))
  have co : JetTrace S L (s.centerCoeff k) := JetTrace.combine (tr u.a) (tr u.b) (tr u.c)
  have z := s.centerFrozen k
  have q := s.centerSaturation k
  let f := s.centerDrive k * s.centerHeat k
  have i : Local S f := z.1.mul' w.order
  have j : ShiftSmall S L f := by
    unfold f
    rw [mul_comm]
    exact z.shift.product z.1 q w.order (tr w)
  have d := s.modePrice k
  have r := s.pitchRadius k
  have a := ShiftSmall.solve (v:=s.centerCoeff k) (y:=s.centerJet k) (bc:=false)
    (K:=fun n => Transverse.Positive.constant (s.old k n).cost) (M:=fun _ => 2)
    q i j co r d (by
      filter_upwards with n
      obtain ⟨B,b⟩ := s.centerMode k n
      rw [s.centerAnswer k n]
      have e := answer_spec (s.pitchTimes k n) b.data (f n)
      exact ⟨e.1,e.2.1,B,_,b⟩)
  obtain ⟨x,y,v⟩ := ShiftSmall.parts (v:=s.centerJet k) a
  obtain ⟨h,g,l,c,b⟩ := Gauge.fit i r (WeightedBound.flex _ _)
  have m : ∀ᶠ n in s.horizon.along,
      Recurs ((s.pitchDeck k).Γ n) (s.centerJet k n) ∧
      FastJet (S.set n) (S.clock n) (h n)
        (modeCost (s.old k n).endTime (Transverse.Positive.constant (s.old k n).cost) 2*g n)
        (s.centerJet k n) := by
    filter_upwards [l.pos,b,u.a.per,u.b.per,u.c.per] with n e y ha hb hc
    obtain ⟨_,o⟩ := s.centerMode k n
    rw [s.centerAnswer k n]
    exact ⟨answer_repeat o.data ⟨ha,hb,hc⟩ y.1.per, (o.shrink e y.2).solve y.1.fast⟩
  have x' := s.centerExtend k (Local.mk l (d.mul c)
      (m.mono fun _ a => ⟨a.1.a,a.2.a⟩)) x
  have y' := s.centerExtend k (Local.mk l (d.mul c)
      (m.mono fun _ a => ⟨a.1.b,a.2.b⟩)) y
  have v' := s.centerExtend k (Local.mk l (d.mul c)
      (m.mono fun _ a => ⟨a.1.c,a.2.c⟩)) v
  exact ⟨⟨x'.1,y'.1,v'.1⟩,⟨x'.2,y'.2,v'.2⟩⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Phase Scales Filter

variable {s : Start} {k : ℕ}

/-- If `RegularOld` holds at depth `k`, then the response `s.centerJet k` to the translated
temperature packet, with its first two time derivatives, is local for the cover `s.centerMain k` and
satisfies the weighted discrepancy condition `ShiftSmall` for the erasure of the inactive angles. -/
theorem RegularOld.hit (h : s.RegularOld k) :
    LJ (s.centerMain k) (s.centerJet k) ∧
    Tri (ShiftSmall (s.centerMain k) (s.centerKeep k)) (s.centerJet k) := by
  let e := s.weights k (s.pitchTimes k) (s.pitchEnd k)
  obtain ⟨a,b,_⟩ := h (s.pitchTimes k) (s.pitchEnd k)
    (fun i => (s.before (i+1) (i+1+k)).le)
  obtain ⟨u,w⟩ := actualControls (s:=s) (k:=k) (ht:=s.pitchTimes k) (l:=s.pitchEnd k) a b
  exact centerHit (s:=s) (k:=k) u w (e.traced (s.pitchTimes k) k)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start
