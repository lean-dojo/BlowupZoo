/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Branches

/-!
# The class of coefficients on a pair of new angles

Each stage of the construction adds two phase angles, one for each of two carrier directions, and
the packets with the two carriers have disjoint supports. For a class `C` on a deck `D`, `paired` is
the class on the deck with two more angles which is obtained by raising `C` once for each angle and
by requiring in addition that, near the support of each carrier, a member does not depend on the
inactive angles up to an error of every order (`RapidTrace`). It is again a `Space`.
`Local.absorbLeft` and `Local.absorbRight` show that a local field of the next insertion, restricted
in time, belongs to the paired class of the preceding deck. `pairApprox` shows that every member is
approximated to any order by the sum of a lifted old field and of two frozen local fields, one for
each new angle. `Traced` says that all members of a class have rapid traces on two given covers, and
`BranchData` builds these covers and the two projections from the geometry of a stage.
`Window.extend` passes the structure needed for the early time estimate from `C` to the paired
class.
-/

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Set Filter Endpoint Scales CompactRepair.Paired

variable {m : Horizon ℕ} {D : Deck m} {S R : Cover D} {f g : D.Fn}
  {φ ψ : ℕ → Hom Plane ℝ} {u : ℕ → ℝ} {a : ℝ} {η : Bool}
  {L M : D.Erasure} {C : Space D}

/-- If `f` has order `a` in either mode and `L` is saturated for `S`, then the discrepancy `f - f ∘
L` has order `a` on `S`. -/
lemma Order.trace (p : Saturated S L) (h : Order D η a f) :
    TraceOrder S L a f := by
  obtain ⟨r,u,v,k,x⟩ := h
  refine ⟨_,_,v,k.plus k,?_⟩
  filter_upwards [p,x] with i l t
  have e := t.mult.sup
  exact Freeze.Trace.of_bound _ (e.sub
    (e.restrict _ e.rad (mul_le_of_le_one_right e.rad.le l.1.small)))

namespace RapidTrace

/-- The zero sequence has rate at most `a` for every real `a`. -/
private lemma zeroCost (m : Horizon ℕ) (a : ℝ) : Cost m a 0 := by
  intro b _
  exact Eventually.of_forall fun i => (abs_zero (α:=ℝ)).le.trans (level_pos _ _ _).le

/-- The discrepancy bound `Freeze.Trace (S.set i) (L i) r e (f i)` persists when the radius `r` is
decreased to a smaller positive value and the size `e` is increased. -/
lemma flex (S : Cover D) (L : D.Erasure) (f : D.Fn) :
    Flexible (fun i r e => Freeze.Trace (S.set i) (L i) r e (f i)) := by
  rintro _ _ _ ⟨x,h,k⟩ _ _ v w c
  exact ⟨x,(h.shrink v w).mono c,k⟩

/-- If eventually `f i ∘ L i = f i`, then `f` has rapid traces on `S` for the projections `L`: the
difference `f - f ∘ L` is zero, so it is bounded to every order. -/
lemma invariant (h : ∀ᶠ i in m.along, f i ∘ L i = f i) :
    RapidTrace S L f := by
  intro a
  refine ⟨_,_,Broad.constant m zero_lt_one,zeroCost m a,?_⟩
  filter_upwards [h] with i k
  apply Freeze.Trace.of_bound
  rw [k,sub_self]
  exact (Bound.const zero_lt_one (0 : Line (D.T i))).mono norm_zero.le

/-- If the projections `L` are saturated for the cover `S`, the supports of `S` and `R` are
eventually disjoint, and `f` is local for `R`, then `f` has rapid traces on `S`. Near a point of `S`
both `f` and `f ∘ L` vanish. -/
lemma off (p : Saturated S L) (e : ∀ᶠ i in m.along, Disjoint (S.set i) (R.set i))
    (h : Local R f) : RapidTrace S L f := by
  obtain ⟨_,_,_,_,v⟩ := h
  intro a
  refine ⟨_,_,Broad.constant m zero_lt_one,zeroCost m a,?_⟩
  filter_upwards [v,p,e] with i k j z
  exact Freeze.Trace.off zero_lt_one k.fast.support (R.closed i) z (fun x h => (j.1.sat x).mpr h)

/-- Rapid traces on `S` for the projections `L` are preserved under sums. -/
lemma add (b : RapidTrace S L f) (c : RapidTrace S L g) : RapidTrace S L (f+g) := by
  intro a
  apply Gauge.combine (b a) (c a) (flex _ _ _) (flex _ _ _) (· + ·) (fun _ _ i j => i.plus j)
  exact fun _ _ _ _ i j => i.add j

/-- Rapid traces on `S` for the projections `L` are preserved under multiplication by a real
sequence `u` of rate at most zero. -/
lemma scale (b : RapidTrace S L f) (j : Cost m 0 u) :
    RapidTrace S L (fun i => u i • f i) := by
  intro a
  obtain ⟨r,v,h,k,z⟩ := b a
  refine ⟨_,_,h,j.abs.mul_left k,?_⟩
  filter_upwards [z] with i p
  obtain ⟨x,c,d⟩ := p
  refine ⟨_,c.scale (u i),?_⟩
  intro q l
  filter_upwards [d q l] with y m
  simpa only [Pi.smul_apply,Pi.sub_apply,Function.comp_apply,smul_sub] using
    congrArg (fun w => u i • w) m

/-- Rapid traces on `S` for the projections `L` are preserved under negation. -/
lemma neg (b : RapidTrace S L f) : RapidTrace S L (-f) := by
  simpa only [neg_smul,one_smul,← Pi.neg_def] using b.scale (Growth.num _ _ (-1))

/-- If `f` has order zero in the multiplier mode, `g` has order zero in either mode, both have rapid
traces on `S` for `L`, and `L` is saturated for `S`, then the product `f * g` has rapid traces on
`S` for `L`. -/
lemma mul (b : RapidTrace S L f) (c : RapidTrace S L g) (p : Saturated S L)
    (i : Order D false 0 f) (j : Order D η 0 g) : RapidTrace S L (f*g) := by
  intro a
  obtain ⟨r,e,h,k,x⟩ := Gauge.pair (b a) (c a) (flex _ _ _) (flex _ _ _)
  obtain ⟨s,u,h',k',y⟩ := Gauge.pair i j (Checks.flex _ _ _) (Checks.flex _ _ _)
  refine ⟨_,_,h.inf h',(k.mul_right k').plus (k'.mul_left k),?_⟩
  filter_upwards [x,y,p,(h.inf h').pos] with n w v z t
  have l := flex S L f n _ _ w.1 _ _ t (min_le_left _ _) le_rfl
  have q := flex S L g n _ _ w.2 _ _ t (min_le_left _ _) le_rfl
  exact l.mul z.1.small q (v.1.mult.sup.shrink t (min_le_right _ _))
    (v.2.mult.sup.shrink t (min_le_right _ _))

/-- If `f` has order zero and rapid traces on `S` for the saturated projections `L`, and `y` is a
sequence of label directions whose norms have rate at most zero, then the directional derivatives
`column (y x) (f x)` have rapid traces on `S` for `L`. -/
lemma col (b : RapidTrace S L f) (p : Saturated S L) (i : Order D η 0 f)
    {y : D.Dir} (j : Cost m 0 (fun x => ‖y x‖)) :
    RapidTrace S L (fun x => column (y x) (f x)) := by
  intro a
  obtain ⟨r,v,h,k,z⟩ := b a
  refine ⟨_,_,h.half,(Growth.num m 19 2).mul_left (j.mul_left (h.tax.mul_left k)),?_⟩
  filter_upwards [p,z,h.pos,i.reg] with n q l t s
  exact l.derivative q.1.small q.1.twice (fun x d => (q.1.sat x).mpr d) s _
    (half_pos t) (half_lt_self t)

/-- Rapid traces are preserved under approximation to every order: if `L` is saturated for `S` and
for every real `a` the family `f` differs by an error of order `a` from some family with rapid
traces, then `f` has rapid traces on `S` for `L`. -/
lemma close (p : Saturated S L) (h : Approx D η (RapidTrace S L) f) :
    RapidTrace S L f := by
  intro a
  obtain ⟨g,b,d⟩ := h a
  have w : Gauge m a (fun n r u => Freeze.Trace (S.set n) (L n) r u ((f-g) n)) := Order.trace p d
  have z : Gauge m a (fun n r u => Freeze.Trace (S.set n) (L n) r u ((f-g+g) n)) :=
    Gauge.combine w (b a) (flex _ _ _) (flex _ _ _) (· + ·) (fun _ _ i j => i.plus j)
      (fun _ _ _ _ i j => i.add j)
  rwa [sub_add_cancel] at z

end RapidTrace

/-- The subclass of `C` of all members that have rapid traces on the cover `S` for the saturated
projections `L`. In both modes membership means membership in `C` together with `RapidTrace S L`.
The closure properties of `Space` follow from those of `C` and of `RapidTrace`. -/
def onBranch (C : Space D) (p : Saturated S L) : Space D where
  has η f := InSpace C η f ∧ RapidTrace S L f
  order h := h.1.order
  forget h := ⟨h.1.forget,h.2⟩
  zero _ := ⟨InSpace.zero _ _,RapidTrace.invariant (Eventually.of_forall fun _ => rfl)⟩
  one := ⟨InSpace.one _,RapidTrace.invariant (Eventually.of_forall fun _ => rfl)⟩
  add i j := ⟨i.1.add j.1,i.2.add j.2⟩
  neg i := ⟨i.1.neg,i.2.neg⟩
  scale i j := ⟨i.1.scale j,i.2.scale j⟩
  mul i j := ⟨i.1.mul j.1,i.2.mul j.2 p i.1.order j.1.order⟩
  col i j := ⟨i.1.col j,i.2.col p i.1.order j⟩
  close i := ⟨InSpace.close (i.map fun _ h => h.1),RapidTrace.close p (i.map fun _ h => h.2)⟩

/-- The projection of the deck with two new angles that keeps the second new angle, sets the first
to zero and applies `M` to the old label: `((p, x), y) ↦ ((M p, 0), y)`. -/
def omitFirst (M : D.Erasure) (φ ψ : ℕ → Hom Plane ℝ) : ((D.push φ).push ψ).Erasure :=
  fun i => Layer.rightProjection (M i)

/-- If `L` is saturated for `S`, then `omitSecond L φ ψ`, the projection `((p, x), y) ↦ ((L p, x),
0)`, is saturated for the lift of `S` to the deck with the two angles `φ` and `ψ`. -/
lemma Saturated.left (p : Saturated S L) (φ ψ : ℕ → Hom Plane ℝ) :
    Saturated ((S.push φ).push ψ) (omitSecond L φ ψ) :=
  p.mono fun _ j => ⟨Layer.leftFreeze j.1,
    fun _ h => ⟨⟨j.2 h.1.1,h.1.2⟩,0,Int.cast_zero⟩⟩

/-- If `L` is saturated for `S`, then `omitFirst L φ ψ`, the projection `((p, x), y) ↦ ((L p, 0),
y)`, is saturated for the lift of `S` to the deck with the two angles `φ` and `ψ`. -/
lemma Saturated.right (p : Saturated S L) (φ ψ : ℕ → Hom Plane ℝ) :
    Saturated ((S.push φ).push ψ) (omitFirst L φ ψ) :=
  p.mono fun _ j => ⟨Layer.rightFreeze j.1,
    fun _ h => ⟨⟨j.2 h.1.1,0,Int.cast_zero⟩,h.2⟩⟩

/-- The class of coefficients on the deck with two new angles `φ` and `ψ`. Let `S` and `R` be the
covers of the packets that carry the first and the second angle, with saturated projections `L` and
`M`. The members are the families in the iterated class `raised (raised C S φ) (R.push φ) ψ` that
satisfy two further conditions: on the lift of `S` they agree up to every order with their
composition with `omitSecond L φ ψ`, and on the lift of `R` with their composition with `omitFirst M
φ ψ`. Without these conditions a local term on `R` could depend on both new angles. `pairApprox`
gives the resulting representation of the members. -/
def paired (C : Space D) (p : Saturated S L) (q : Saturated R M)
    (φ ψ : ℕ → Hom Plane ℝ) : Space ((D.push φ).push ψ) :=
  onBranch (onBranch (raised (raised C S φ) (R.push φ) ψ) (p.left φ ψ)) (q.right φ ψ)

/-- The lift of a family `y` on `D.push ψ` to the deck with the two angles `φ` and `ψ`, constant in
the first new angle: `((p, x), z) ↦ y (p, z)`. -/
def liftRight (D : Deck m) (φ ψ : ℕ → Hom Plane ℝ) (y : (D.push ψ).Fn) :
    ((D.push φ).push ψ).Fn := fun i => y i ∘ Layer.keepRight (D.P i)

/-- If `y` on `D.push ψ` is local for the lift of `R`, then its lift `liftRight D φ ψ y`, which is
constant in the first new angle, is local for the lift of `R` to the deck with both angles. -/
lemma Local.right {y : (D.push ψ).Fn} (h : Local (R.push ψ) y) (φ : ℕ → Hom Plane ℝ) :
    Local ((R.push φ).push ψ) (liftRight D φ ψ y) := by
  apply Gauge.map h
  apply Eventually.of_forall
  intro n r u a
  refine ⟨?_,pullFast (S:=tube (R.set n)) (H:=tube (tube (R.set n)))
    (P:=D.P n × ℝ) (Q:=(D.P n × ℝ) × ℝ) (Layer.keepRight (D.P n)) Layer.norm_keepRight (fun _ i =>
      ⟨⟨i.1,mem_univ _⟩,mem_univ _⟩) a.fast⟩
  intro z i x
  exact a.per (Layer.keepRight _ z) ⟨i.1.1,i.2⟩ (Layer.keepRight _ x)

/-- If the supports of `S` and `R` are eventually disjoint, then so are their lifts to the deck with
the two angles `φ` and `ψ`. -/
lemma disjointPair (z : ∀ᶠ i in m.along, Disjoint (S.set i) (R.set i))
    (φ ψ : ℕ → Hom Plane ℝ) : ∀ᶠ i in m.along,
    Disjoint (((S.push φ).push ψ).set i) (((R.push φ).push ψ).set i) :=
  z.mono fun _ h => Set.disjoint_left.mpr fun _ a b => Set.disjoint_left.mp h a.1.1 b.1.1

/-- A family on `D.push φ` that is local for the lift of `S` and invariant under `keepActive L φ`
gives, after lifting to be constant in the second angle, a member of `paired C p q φ ψ` in the
energy mode. The supports of `S` and `R` are assumed to be eventually disjoint. -/
lemma FrozenLocal.left {y : (D.push φ).Fn} (h : FrozenLocal (S.push φ) (keepActive L φ) y)
    (C : Space D) (p : Saturated S L) (q : Saturated R M)
    (z : ∀ᶠ i in m.along, Disjoint (S.set i) (R.set i)) (ψ : ℕ → Hom Plane ℝ) :
    InSpace (paired C p q φ ψ) true (raiseFn (D:=D.push φ) ψ y) := by
  refine ⟨⟨(h.1.raised C true).up (R.push φ) ψ,RapidTrace.invariant ?_⟩,
    RapidTrace.off (q.right φ ψ) ((disjointPair z φ ψ).mono fun _ i => i.symm) (h.1.up ψ)⟩
  filter_upwards [h.2] with i e
  funext x
  exact congrFun e x.1

/-- A family on `D.push ψ` that is local for the lift of `R` and invariant under `keepActive M ψ`
gives, after lifting by `liftRight` to be constant in the first angle, a member of `paired C p q φ
ψ` in the energy mode. The supports of `S` and `R` are assumed to be eventually disjoint. -/
lemma FrozenLocal.right {y : (D.push ψ).Fn} (h : FrozenLocal (R.push ψ) (keepActive M ψ) y)
    (C : Space D) (p : Saturated S L) (q : Saturated R M)
    (z : ∀ᶠ i in m.along, Disjoint (S.set i) (R.set i)) (φ : ℕ → Hom Plane ℝ) :
    InSpace (paired C p q φ ψ) true (liftRight D φ ψ y) := by
  have v := h.1.right φ
  refine ⟨⟨v.raised (raised C S φ) true,RapidTrace.off (p.left φ ψ) (disjointPair z φ ψ) v⟩,
    RapidTrace.invariant ?_⟩
  filter_upwards [h.2] with i e
  funext x
  exact congrFun e (Layer.keepRight _ x)

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Set Filter Endpoint Scales CompactRepair.Paired

variable {m : Horizon ℕ} {D : Deck m} {S R : Cover D} {f : D.Fn}
  {φ ψ : ℕ → Hom Plane ℝ} {a b c : ℝ} {η : Bool}
  {L M : D.Erasure} {C : Space D} {B : Prefix D}

/-- If `f` has rapid traces on `S` for `L`, then its lift to the deck with two new angles, constant
in both, has rapid traces on the lift of `S` for every projection `N` whose component in the old
label is `L` applied to the old label. -/
lemma RapidTrace.throughPair (h : RapidTrace S L f)
    (N : ((D.push φ).push ψ).Erasure) (eq : ∀ i p, (N i p).1.1 = L i p.1.1) :
    RapidTrace ((S.push φ).push ψ) N (fun i => up (up (f i))) := by
  intro a
  apply Gauge.map (h a)
  apply Eventually.of_forall
  intro i r e k
  let Q := (ContinuousLinearMap.fst ℝ (D.P i) ℝ).comp
    (ContinuousLinearMap.fst ℝ (D.P i × ℝ) ℝ)
  have n : ‖Q‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    rw [one_mul]
    exact (le_max_left _ _).trans (le_max_left _ _)
  exact k.lift Q (N i) n (fun _ t => t.1.1) (eq i)

/-- If `f` belongs to `C` in the mode `η` and has rapid traces on `S` for `L` and on `R` for `M`,
then its lift to the deck with two new angles, constant in both, belongs to `paired C p q φ ψ` in
the same mode. -/
lemma InSpace.pairedUp (h : InSpace C η f) (p : Saturated S L) (q : Saturated R M)
    (i : RapidTrace S L f) (j : RapidTrace R M f) (φ ψ : ℕ → Hom Plane ℝ) :
    InSpace (paired C p q φ ψ) η (fun n => Fiber.up (Fiber.up (f n))) :=
  ⟨⟨(h.up S φ).up (R.push φ) ψ,i.throughPair _ (fun _ _ => rfl)⟩,
    j.throughPair _ (fun _ _ => rfl)⟩

/-- Rapid traces are preserved under restriction in time to the shorter intervals of a prefix `B`,
for a cover `W` of the shorter deck with the same support sets as `S`. -/
lemma RapidTrace.cut (h : RapidTrace S L f) (B : Prefix D)
    {W : Cover B.deck} (e : ∀ i, S.set i = W.set i) :
    RapidTrace W L (B.trim f) := by
  intro a
  apply Gauge.map (h a)
  apply Eventually.of_forall
  intro i r u k
  obtain ⟨g,l,j⟩ := k
  refine ⟨_,l.cut (B.le i),?_⟩
  intro p hp
  rw [←e] at hp
  filter_upwards [j p hp] with x w
  exact congrArg (cutLine (E':=ℝ) (B.le i)) w

/-- Restriction in time passes to the paired classes. Suppose restriction to the prefix `B` maps `C`
into `C'`, and the covers `U`, `V` of the shorter deck have the same support sets as `S`, `R` and
the restricted time weights. Then restriction to the lifted prefix maps `paired C p q φ ψ` into
`paired C' p' q' φ ψ`. -/
theorem Folds.paired {C' : Space B.deck} {U V : Cover B.deck}
    (h : Folds B C C') (p : Saturated S L) (q : Saturated R M)
    (p' : Saturated U L) (q' : Saturated V M)
    (e : ∀ i, S.set i = U.set i) (d : ∀ i, R.set i = V.set i)
    (s : ∀ i, trimClock (B.le i) (S.clock i) = U.clock i)
    (t : ∀ i, trimClock (B.le i) (R.clock i) = V.clock i) (φ ψ : ℕ → Hom Plane ℝ) :
    Folds ((B.push φ).push ψ) (Phase.paired C p q φ ψ) (Phase.paired C' p' q' φ ψ) := by
  intro η f k
  have l := h.raised (S:=S) (W:=U) (fun i => (e i).subset) s φ
  have v := l.raised (B:=B.push φ) (S:=R.push φ) (W:=V.push φ)
    (fun i => show tube (R.set i) ⊆ tube (V.set i) from (congrArg tube (d i)).subset) t ψ
  exact ⟨⟨v k.1.1,k.1.2.cut ((B.push φ).push ψ) (W:=(U.push φ).push ψ) (fun i =>
    congrArg tube (congrArg tube (e i)))⟩,
    k.2.cut ((B.push φ).push ψ) (W:=(V.push φ).push ψ) (fun i =>
      congrArg tube (congrArg tube (d i)))⟩

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Set Filter Endpoint Scales CompactRepair.Paired

variable {m : Horizon ℕ} {D : Deck m}
  {φ ψ : ℕ → Hom Plane ℝ} {u : ℕ → ℝ}
  {L M : D.Erasure} {B : Prefix D} {S R : Cover B.deck} {C : Space B.deck}
  {H : Cover ((D.push φ).push ψ)} {y : ((D.push φ).push ψ).Fn}

/-- The linear map `(p, z) ↦ ((p, 0), z)` from the labels with one new angle to the labels with two,
which sets the first new angle to zero. -/
def insertZero (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Hom (P × ℝ) ((P × ℝ) × ℝ) :=
  ((ContinuousLinearMap.fst ℝ P ℝ).prod 0).prod (ContinuousLinearMap.snd ℝ P ℝ)

/-- The map `(p, z) ↦ ((p, 0), z)` has operator norm at most one. -/
lemma insertZero_le {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] :
    ‖insertZero P‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change ‖((p.1,(0:ℝ)),p.2)‖ ≤ _
  simp only [one_mul,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg p.1),le_refl]

/-- Restriction of a family on the deck with two new angles to the shorter time intervals of `B` and
to the value zero of the first new angle. The result is a family on `B.deck.push ψ`. -/
def takeRight (B : Prefix D) (φ ψ : ℕ → Hom Plane ℝ) (y : ((D.push φ).push ψ).Fn) :
    (B.deck.push ψ).Fn := fun i => Fiber.cut (B.le i) (y i) ∘ insertZero (D.P i)

/-- If `y` is local for a cover `H` of the deck with two new angles, `u` has rate at most zero and
`IntoPrevious H B R u` holds, then `takeRight B φ ψ y` is local for `R.push ψ`. The hypothesis
`IntoPrevious` says that eventually `H` lies over `R` and its restricted time weight is at most `u ≥
0` times the weight of `R`. -/
lemma Local.rightCut (h : Local H y) (j : Cost m 0 u) (e : IntoPrevious H B R u) :
    Local (R.push ψ) (takeRight B φ ψ y) := by
  obtain ⟨r,v,k,l,t⟩ := h
  refine Local.mk k (j.mul l) ?_
  filter_upwards [t,e] with i a b
  have n := ((a.fast.cut (B.le i)).subset b.1).change b.2.1 b.2.2
  refine ⟨?_,pullFast (S:=tube (tube (R.set i))) (H:=tube (R.set i))
    (P:=(D.P i × ℝ) × ℝ) (Q:=D.P i × ℝ) (insertZero (D.P i)) insertZero_le (fun _ q => ⟨q.1.1,
      mem_univ _⟩) n⟩
  intro z w x
  have v := (a.per.cut (B.le i)) (insertZero _ z)
    ⟨⟨w.1,0,Int.cast_zero⟩,w.2⟩ (insertZero _ x)
  exact (congrArg (Fiber.cut (B.le i) (y i)) (map_add (insertZero (D.P i)) x z)).trans v

/-- If `y` is local for `H` and invariant under `omitFirst M φ ψ`, `u` has rate at most zero and
`IntoPrevious H B R u` holds, then `takeRight B φ ψ y` is local for `R.push ψ` and invariant under
`keepActive M ψ`. -/
lemma FrozenLocal.rightCut (h : FrozenLocal H (omitFirst M φ ψ) y)
    (j : Cost m 0 u) (e : IntoPrevious H B R u) :
    FrozenLocal (R.push ψ) (keepActive (D:=B.deck) M ψ) (takeRight B φ ψ y) := by
  refine ⟨h.1.rightCut j e,?_⟩
  filter_upwards [h.2] with i a
  funext p
  exact congrArg (cutLine (E':=ℝ) (B.le i)) (congrFun a (insertZero _ p))

/-- Absorption of a local field on the first branch. Let `y` be local for a cover `H` of the deck
with two new angles, with `omitSecond L φ ψ` saturated for `H` and rapid traces of `y` on `H` for
this projection. Assume that eventually `H` lies over `S` with restricted time weight at most `u ≥
0` times that of `S`, where `u` has rate at most zero, and that the supports of `S` and `R` are
eventually disjoint. Then the restriction of `y` to the shorter time intervals of `B` belongs, in
the energy mode, to the paired class built from any class `C` on the shorter deck. -/
theorem Local.absorbLeft (h : Local H y) (p : Saturated H (omitSecond L φ ψ))
    (d : RapidTrace H (omitSecond L φ ψ) y) (j : Cost m 0 u) (e : IntoPrevious H B S u)
    (C : Space B.deck) (v : Saturated S L) (w : Saturated R M)
    (z : ∀ᶠ i in m.along, Disjoint (S.set i) (R.set i)) :
    InSpace (paired C v w φ ψ) true (((B.push φ).push ψ).trim y) :=
  h.intoSpace p d j e (fun _ k => k.left C v w z ψ)

/-- Absorption of a local field on the second branch. Let `y` be local for a cover `H` of the deck
with two new angles, with `omitFirst M φ ψ` saturated for `H` and rapid traces of `y` on `H` for
this projection. Assume that eventually `H` lies over `R` with restricted time weight at most `u ≥
0` times that of `R`, where `u` has rate at most zero, and that the supports of `S` and `R` are
eventually disjoint. Then the restriction of `y` to the shorter time intervals of `B` belongs, in
the energy mode, to the paired class built from any class `C` on the shorter deck. -/
theorem Local.absorbRight (h : Local H y) (p : Saturated H (omitFirst M φ ψ))
    (d : RapidTrace H (omitFirst M φ ψ) y) (j : Cost m 0 u) (e : IntoPrevious H B R u)
    (C : Space B.deck) (v : Saturated S L) (w : Saturated R M)
    (z : ∀ᶠ i in m.along, Disjoint (S.set i) (R.set i)) :
    InSpace (paired C v w φ ψ) true (((B.push φ).push ψ).trim y) := by
  apply InSpace.close
  intro a
  have k := (h.freeze p).rightCut j e
  exact ⟨_,k.right C v w z φ,(h.freezeError p d a).cut B.ht B.le⟩

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Set Filter Endpoint Scales CompactRepair.Paired

variable {m : Horizon ℕ} {D : Deck m} {S R : Cover D} {f g : D.Fn}
  {φ ψ : ℕ → Hom Plane ℝ} {a : ℝ} {η : Bool}
  {L M : D.Erasure} {C : Space D}

/-- If the discrepancies of `f` and `g` for the projections `L` have order `a` on `S`, then so does
the discrepancy of `f - g`. -/
lemma TraceOrder.sub (b : TraceOrder S L a f) (c : TraceOrder S L a g) :
    TraceOrder S L a (f-g) :=
  Gauge.combine b c (RapidTrace.flex _ _ _) (RapidTrace.flex _ _ _) (· + ·)
    (fun _ _ i j => i.plus j) (fun _ _ _ _ i j => i.sub j)

variable {y : ((D.push φ).push ψ).Fn}

/-- Let `y` on the deck with two new angles be local for the lift of `S` and invariant under
`omitSecond L φ ψ`. Then its restriction to the value zero of the second angle is local for `S.push
φ` and invariant under `keepActive L φ`. -/
lemma FrozenLocal.lowerLeft (h : FrozenLocal ((S.push φ).push ψ) (omitSecond L φ ψ) y) :
    FrozenLocal (S.push φ) (keepActive L φ) (fun i => low (y i)) := by
  refine ⟨Gauge.map h.1 (Eventually.of_forall fun _ _ _ k => ⟨k.per.low,k.fast.low⟩),?_⟩
  filter_upwards [h.2] with i e
  funext p
  exact congrFun e (p,0)

/-- Let `y` on the deck with two new angles be local for the lift of `S` and invariant under
`omitFirst L φ ψ`. Then its restriction to the value zero of the first angle is local for `S.push ψ`
and invariant under `keepActive L ψ`. -/
lemma FrozenLocal.lowerRight (h : FrozenLocal ((S.push φ).push ψ) (omitFirst L φ ψ) y) :
    FrozenLocal (S.push ψ) (keepActive L ψ) (fun i => y i ∘ insertZero (D.P i)) := by
  refine ⟨Gauge.map h.1 ?_,?_⟩
  · apply Eventually.of_forall
    intro i r e k
    refine ⟨?_,pullFast (S:=tube (tube (S.set i))) (H:=tube (S.set i))
      (P:=(D.P i × ℝ) × ℝ) (Q:=D.P i × ℝ) (insertZero (D.P i)) insertZero_le (fun _ q => ⟨q.1.1,
        mem_univ _⟩) k.fast⟩
    intro z u p
    have v := k.per (insertZero _ z) ⟨⟨u.1,0,Int.cast_zero⟩,u.2⟩ (insertZero _ p)
    exact (congrArg (y i) (map_add (insertZero (D.P i)) p z)).trans v
  filter_upwards [h.2] with i e
  funext p
  exact congrFun e (insertZero _ p)

/-- An exact separated representation on a pair of new angles: `y` is the sum of the lift of a
member `f` of the old class `C` in the mode `η`, a family `u` depending on the old label and the
first angle, and a family `v` depending on the old label and the second angle. Here `u` is local for
`S.push φ` and invariant under `keepActive L φ`, and `v` is local for `R.push ψ` and invariant under
`keepActive M ψ`. -/
def PairRep (C : Space D) (S R : Cover D) (L M : D.Erasure)
    (φ ψ : ℕ → Hom Plane ℝ) (η : Bool) (y : ((D.push φ).push ψ).Fn) :=
  ∃ f : D.Fn, ∃ u : (D.push φ).Fn, ∃ v : (D.push ψ).Fn, InSpace C η f ∧
    FrozenLocal (S.push φ) (keepActive L φ) u ∧ FrozenLocal (R.push ψ) (keepActive M ψ) v ∧
    y = (show ((D.push φ).push ψ).Fn from fun i => up (up (f i))) + raiseFn (D:=D.push φ) ψ u +
      liftRight D φ ψ v

/-- Separated approximation in the paired class. Assume that `L` and `M` are saturated for `S` and
`R`, that the supports of `S` and `R` are eventually disjoint, and that every member of `C` in the
mode `η` has rapid traces on `S` for `L` and on `R` for `M`. Then every member of `paired C p q φ ψ`
in the mode `η` is approximated to every order by families of the form `PairRep`: an old field, a
local field in the first angle and a local field in the second. The definition of the class first
gives a local term on `R` that may depend on both angles; the trace conditions allow this dependence
to be removed at the prescribed order. -/
theorem pairApprox (p : Saturated S L) (q : Saturated R M)
    (d : ∀ᶠ i in m.along, Disjoint (S.set i) (R.set i))
    (old : ∀ f, InSpace C η f → RapidTrace S L f ∧ RapidTrace R M f)
    (h : InSpace (paired C p q φ ψ) η y) :
    Approx ((D.push φ).push ψ) η (PairRep C S R L M φ ψ η) y := by
  intro a
  let Q := (D.push φ).push ψ
  have b : Approx Q η (Clean (raised C S φ) (R.push φ) ψ η) y := h.1.1
  obtain ⟨z,⟨v,hv,x⟩,e⟩ := b a
  have bv : Approx (D.push φ) η (Clean C S φ η) v := hv
  obtain ⟨w,⟨f,hf,i⟩,k⟩ := bv a
  let F : Q.Fn := fun i => up (up (f i))
  let U : Q.Fn := fun n => up ((w-raiseFn (D:=D) φ f) n)
  let V : Q.Fn := z - raiseFn (D:=D.push φ) ψ v
  have u : Local ((S.push φ).push ψ) U := i.up ψ
  have r : Local ((R.push φ).push ψ) V := x
  have err : Order Q η a (y - (F+U+V)) := by
    let W := raiseFn (D:=D.push φ) ψ w
    have eq : F+U = W := by
      change F+(W-F)=W
      abel
    rw [eq,show y-(W+V)=y-z+(raiseFn (D:=D.push φ) ψ v-W) by unfold V;abel]
    exact e.add (k.up ψ)
  have ps := p.left φ ψ
  have qr := q.right φ ψ
  have dis := disjointPair d φ ψ
  have l₀ : TraceOrder ((S.push φ).push ψ) (omitSecond L φ ψ) a y := h.1.2 a
  have r₀ : TraceOrder ((R.push φ).push ψ) (omitFirst M φ ψ) a y := h.2 a
  have l₁ := l₀.sub (err.trace ps)
  have r₁ := r₀.sub (err.trace qr)
  rw [sub_sub_cancel] at l₁ r₁
  have dl := (old f hf).1.throughPair (omitSecond L φ ψ) (fun _ _ => rfl)
  have dr := (old f hf).2.throughPair (omitFirst M φ ψ) (fun _ _ => rfl)
  have l₂ := (l₁.sub (RapidTrace.off ps dis r a)).sub (dl a)
  have r₂ := (r₁.sub (RapidTrace.off qr (dis.mono fun _ i => i.symm) u a)).sub (dr a)
  change TraceOrder _ _ _ (F+U+V-V-F) at l₂
  change TraceOrder _ _ _ (F+U+V-U-F) at r₂
  rw [show F+U+V-V-F = U by abel] at l₂
  rw [show F+U+V-U-F = V by abel] at r₂
  let U' := freezeFn (omitSecond L φ ψ) U
  let V' := freezeFn (omitFirst M φ ψ) V
  refine ⟨F+U'+V',⟨f,_,_,hf,(u.freeze ps).lowerLeft,(r.freeze qr).lowerRight,rfl⟩,?_⟩
  have m := (err.add (l₂.freezeError u ps η)).add (r₂.freezeError r qr η)
  change Order Q η a (y - (F+U+V) + (U-U') + (V-V')) at m
  rwa [show y-(F+U+V)+(U-U')+(V-V')=y-(F+U'+V') by abel] at m

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Set Filter Scales CompactRepair.Paired

variable {m : Horizon ℕ} {D : Deck m} [D.Anchored] {C : Space D} {S R U : Cover D}
  {L M : D.Erasure} {p : Saturated S L} {q : Saturated R M}
  {φ ψ : ℕ → Hom Plane ℝ} {η : Bool} {f : D.Fn}

omit [D.Anchored] in
/-- Rapid traces on a cover `S` give rapid traces on every cover `U` whose support sets are
eventually contained in those of `S`, for the same projections. -/
lemma RapidTrace.subset (h : RapidTrace S L f) (b : ∀ᶠ i in m.along, U.set i ⊆ S.set i) :
    RapidTrace U L f := by
  intro a
  apply Gauge.map (h a)
  filter_upwards [b] with i d
  rintro _ _ ⟨g,v,w⟩
  exact ⟨g,v,fun y k => w y (d k)⟩

/-- Every member of `C`, in either mode, has rapid traces on `S` for the projections `L` and on `R`
for the projections `M`. -/
def Traced (C : Space D) (S R : Cover D) (L M : D.Erasure) : Prop :=
  ∀ ⦃η f⦄, InSpace C η f → RapidTrace S L f ∧ RapidTrace R M f

/-- The projections that forget no angle: the identity map of each label space. -/
def eraseNone (D : Deck m) : D.Erasure := fun _ => ContinuousLinearMap.id ℝ _

omit [D.Anchored] in
/-- For the identity projections every class is traced on any two covers, since `f - f ∘ id = 0`.
This is the trivial condition at depth zero of the induction. -/
lemma Traced.base (C : Space D) (S R : Cover D) :
    Traced C S R (eraseNone D) (eraseNone D) :=
  fun _ _ _ => ⟨RapidTrace.invariant (Eventually.of_forall fun _ => rfl),
    RapidTrace.invariant (Eventually.of_forall fun _ => rfl)⟩

omit [D.Anchored] in
/-- The paired class is traced on every pair of covers `A`, `B` that eventually lie over `S` and
`R`, for the projections `omitSecond L φ ψ` and `omitFirst M φ ψ`. The trace conditions on the lifts
of `S` and `R` are part of the definition of `paired`. -/
lemma Traced.next {A B : Cover ((D.push φ).push ψ)}
    (i : ∀ᶠ n in m.along, A.set n ⊆ tube (tube (S.set n)))
    (j : ∀ᶠ n in m.along, B.set n ⊆ tube (tube (R.set n))) :
    Traced (paired C p q φ ψ) A B (omitSecond L φ ψ) (omitFirst M φ ψ) :=
  fun _ _ h => ⟨h.1.2.subset i,h.2.subset j⟩

omit [D.Anchored] in
/-- If `C` is traced on `S` and `R`, then the lift of a member of `C`, constant in both new angles,
belongs to `paired C p q φ ψ` in the same mode. -/
lemma Traced.lift (tr : Traced C S R L M) (h : InSpace C η f) :
    InSpace (paired C p q φ ψ) η (fun i => up (up (f i))) :=
  h.pairedUp p q (tr h).1 (tr h).2 φ ψ

omit [D.Anchored] in
/-- If `C` is traced on `S` and `R` and these supports are eventually disjoint, then every member of
`paired C p q φ ψ` is approximated to every order by separated representations `PairRep`. This is
`pairApprox` with the hypothesis on old members expressed by `Traced`. -/
lemma Traced.approx (tr : Traced C S R L M)
    (d : ∀ᶠ i in m.along, Disjoint (S.set i) (R.set i))
    {y : ((D.push φ).push ψ).Fn} (h : InSpace (paired C p q φ ψ) η y) :
    Approx ((D.push φ).push ψ) η (PairRep C S R L M φ ψ η) y :=
  pairApprox p q d (fun _ hf => tr hf) h

/-- The geometric data from which the two covers of an insertion on the deck `D` are built: for each
index the projections that forget earlier angles, the lifts of the two coordinate reflections, the
width and the depth of the support, and a time weight. -/
structure BranchData (D : Deck m) [D.Anchored] where
  /-- The projections of the labels that forget angles, indexed by the number `k` of insertions
  concerned: in the construction `erase k` sets the second new angle of each of the last `k`
  insertions to zero and keeps the first. -/
  slots : ∀ i, Slots (D.ι i) (D.Γ i) (D.π i)
  /-- The lifts to the label space of the reflections `R(x, y) = (x, -y)` and `S(x, y) = (-x,
  y)`. -/
  mirrors : ∀ i, Actions (D.ι i) (D.Γ i) (D.π i)
  /-- The width of the neighbourhood of the periods on which the packet is supported. -/
  width : ℕ → ℝ
  /-- The index of the projection used in the definition of the support. -/
  k : ℕ → ℕ
  /-- The width is at most `1/4`. -/
  small : ∀ i, width i ≤ 1/4
  /-- The closed neighbourhood of the periods of the given width, `patchSet (Γ i) (width i)`, is a
  closed set. -/
  closed : ∀ i, IsClosed (patchSet (D.Γ i) (width i))
  /-- The common time weight of the two branches, a positive continuous function on the time
  interval. -/
  clock : ∀ i, Clock (D.T i)
  /-- The maxima over time of the weights have rate at most zero. -/
  weight : Cost m 0 (fun i => ‖(clock i).w‖)

namespace BranchData

variable (a : BranchData D)

/-- The support of the packet near the material label `(1,1)`: the labels `p` such that the
projection `erase (k i)`, applied to `p - ι(1,1)`, lies within distance `width i` of a period. In
the construction this projection sets the second new angle of each of the last `k i` insertions to
zero and keeps the first, so that the support still restricts the first angles. -/
def support (i : ℕ) := (a.slots i).centered (a.width i) (a.k i)

/-- The support near the label `(1,1)` is closed. -/
lemma shut (i : ℕ) : IsClosed (a.support i) :=
  ((a.closed i).preimage ((a.slots i).erase (a.k i)).continuous).preimage
    (continuous_id.add (continuous_const (y:=-(D.ι i core))))

/-- The cover of the first branch: the support near `(1,1)` together with its image under the point
reflection `(x, y) ↦ (-x, -y)`, with the given time weight. The two packets near `(1,1)` and
`(-1,-1)` share one carrier direction up to sign. -/
def left : Cover D where
  set i := (a.mirrors i).diagonal (a.support i)
  clock := a.clock
  closed i := ((a.mirrors i).bothClosed (a.shut i)).1
  tile i := ((a.mirrors i).bothTile (D.anchor i)
    ((a.slots i).centeredSmall (k:=a.k i) (D.anchor i) (a.small i))).1
  small := a.weight

/-- The cover of the second branch: the image of the first branch under the reflection `(x, y) ↦ (x,
-y)` across the wall, that is, the supports near `(1,-1)` and `(-1,1)`, with the same time
weight. -/
def right : Cover D where
  set i := (a.mirrors i).opposite (a.support i)
  clock := a.clock
  closed i := ((a.mirrors i).bothClosed (a.shut i)).2
  tile i := ((a.mirrors i).bothTile (D.anchor i)
    ((a.slots i).centeredSmall (k:=a.k i) (D.anchor i) (a.small i))).2
  small := a.weight

/-- The projections for the first branch at depth `d`: the maps `erase d` of the given data. -/
def keepA (d : ℕ) : D.Erasure := fun i => (a.slots i).erase d

/-- The projections for the second branch at depth `d`: the maps `keepA d` conjugated by the lift of
the reflection across the wall. -/
def keepB (d : ℕ) : D.Erasure := fun i => (a.mirrors i).other (a.keepA d i)

/-- For every index the support sets of the two branches are disjoint. The centered support lies
within distance `1/4` of `(1,1)` in the physical coordinate, so its four mirror images lie in
different open quadrants. -/
lemma disjoint (i : ℕ) : Disjoint (a.left.set i) (a.right.set i) := by
  apply (a.mirrors i).bothDisjoint (H:=a.support i)
  intro p hp
  have g := ((a.slots i).location (r:=a.width i) (D.anchor i) (a.k i)
    (p + -(D.ι i core)) hp).trans (a.small i)
  rw [map_add,map_neg,(D.anchor i).right,← sub_eq_add_neg] at g
  have l : |(D.π i p).1 - 1| ≤ 1/4 := (abs_fst _).trans g
  have r : |(D.π i p).2 - 1| ≤ 1/4 := (abs_snd _).trans g
  rw [abs_le] at l r
  exact ⟨by linarith,by linarith,((a.slots i).centeredSmall (k:=a.k i)
    (D.anchor i) (a.small i) p hp).trans_lt (by norm_num)⟩

/-- If eventually `d ≤ k i`, and eventually the projection `erase d` commutes with the lift of the
point reflection, then `keepA d` is saturated for the first branch and `keepB d` for the second. -/
lemma stable (d : ℕ) (omits : ∀ᶠ i in m.along, d ≤ a.k i)
    (c : ∀ᶠ i in m.along, (a.mirrors i).commuting (a.keepA d i)) :
    Saturated a.left (a.keepA d) ∧ Saturated a.right (a.keepB d) := by
  apply eventually_and.mp
  filter_upwards [omits,c] with i v w
  have f : Freeze (a.support i) (a.keepA d i) :=
    (a.slots i).stableOffset (-(D.ι i core)) v (a.width i)
  have b := (a.mirrors i).bothFrozen f w
  have j : MapsTo (a.keepA d i) (D.Γ i) (D.Γ i) := fun _ x => (a.slots i).period d _ x
  exact ⟨⟨b.1,j⟩,b.2,(a.mirrors i).otherPeriod j⟩

end BranchData

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Scales

variable {m : Horizon ℕ} {D : Deck m} {B : Prefix D} {C : Space D} {a b : ℝ}
    {η : Bool} {φ ψ : ℕ → Hom Plane ℝ} {S R : Cover D}
    {L M : D.Erasure} {p : Saturated S L} {q : Saturated R M}

/-- Assume that the time weights of `S` and `R` are negligible on the prefix `B`. Then every member
of `paired C p q φ ψ` in the mode `η` is approximated to every order by families that differ from
the lift of a member of `C` by a term smaller than every order on the early intervals of `B`. -/
theorem paired_approx (h : Quiet B S) (r : Quiet B R)
    {y : (double D φ ψ).Fn} (v : InSpace (paired C p q φ ψ) η y) :
    Approx (double D φ ψ) η (PacketSum B C φ ψ η) y := by
  have v' : Approx (double D φ ψ) η (Clean (raised C S φ) (R.push φ) ψ η) y := v.1.1
  intro c
  obtain ⟨z,⟨x,hx,l⟩,u⟩ := v' c
  change Approx (D.push φ) η (Clean C S φ η) x at hx
  obtain ⟨w,⟨f,hf,t⟩,e⟩ := hx c
  let F := raiseFn (D:=D) φ f
  let X : (double D φ ψ).Fn := raiseFn (D:=D.push φ) ψ x
  let W : (double D φ ψ).Fn := raiseFn (D:=D.push φ) ψ w
  refine ⟨z-X+W,⟨f,hf,?_⟩,?_⟩
  · rw [add_sub_assoc]
    have j : Negligible (high B φ ψ) η (z-X) := .packet l ((r.push φ).push ψ)
    have k : Negligible (high B φ ψ) η (W-twice D φ ψ f) :=
      .packet (t.up ψ) ((h.push φ).push ψ)
    exact j.add k
  · rw [show y-(z-X+W) = y-z+(X-W) by abel]
    exact u.add (e.up ψ)

/-- Extension of an early time window by one pair of angles. If `C` has a window of rate `a` on the
prefix `B`, the time weights of `S` and `R` are negligible on `B`, and the translations of the deck
with the two new angles have some finite rate `b`, then `paired C p q φ ψ` has a window with the
same rate `a` on the lifted prefix. -/
theorem Window.extend (h : Window m a B C) (i : Quiet B S) (j : Quiet B R)
    (f : Frequency (double D φ ψ) b) (p : Saturated S L) (q : Saturated R M) :
    Window m a (high B φ ψ) (paired C p q φ ψ) :=
  .step h f (fun _ _ g => paired_approx i j g)

end

end BoussinesqWholePlane.Fiber.Phase
