/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Omission
import BoussinesqHalfPlane.Proof.Freezing

/-!
# Frozen local fields and the two carrier branches

The first part defines two projections of a label space with two new angles, `leftProjection` and
`rightProjection`; each keeps one new angle and sets the other to zero.

The second part passes from single fields to sequences on a deck. `TraceOrder` bounds the
discrepancy to one order and `RapidTrace` to every order, and `Local.freezeError` shows that a local
field with this property agrees with its frozen version up to an error of any prescribed order in
the energy norm. `Local.absorbCut` and `Local.intoSpace` then place a local field of one insertion,
after restriction in time, into the class of the preceding pair of angles.

The third part treats the four centers `(±1,±1)` of a paired insertion. The two centers exchanged by
the point reflection `-1` share a carrier and one projection; the other two use the projection
conjugated by the reflection `(x,y) ↦ (x,-y)`. `Actions.bothFrozen`, `Actions.bothTile` and
`Actions.bothDisjoint` give the invariance of the two supports, their tile constant and their
disjointness.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Set Endpoint ContinuousLinearMap

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T A B D E K r : ℝ} {S R : Set P} {ρ : Clock T}
  {f g h u : Field P T} {L M : Hom P P}

namespace Freeze.Trace

/-- If `f` and `g` satisfy `Trace S L r` with constants `E` and `D`, then `f + g` satisfies it with
the constant `E + D`. -/
lemma add (a : Trace S L r E f) (b : Trace S L r D g) :
    Trace S L r (E+D) (f+g) := by
  obtain ⟨x,i,j⟩ := a
  obtain ⟨y,k,l⟩ := b
  refine ⟨_,i.add k,?_⟩
  intro p hp
  have z : f+g - (f+g) ∘ L = (f - f ∘ L) + (g - g ∘ L) := by
    funext q
    simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply]
    abel
  rw [z]
  exact (j p hp).add (l p hp)

end Freeze.Trace

namespace Layer

/-- The map `((p, x), y) ↦ ((L p, x), 0)` of the label space with two new angles: it applies `L` to
the old label, keeps the first new angle and sets the second to zero. -/
def leftProjection (L : Hom P P) : Hom ((P × ℝ) × ℝ) ((P × ℝ) × ℝ) :=
  ((Freeze.withAngle L).comp (fst ℝ (P × ℝ) ℝ)).prod 0

/-- The map `((p, x), y) ↦ ((L p, 0), y)` of the label space with two new angles: it applies `L` to
the old label, sets the first new angle to zero and keeps the second. -/
def rightProjection (L : Hom P P) : Hom ((P × ℝ) × ℝ) ((P × ℝ) × ℝ) :=
  (L.prodMap (0 : Hom ℝ ℝ)).prodMap (ContinuousLinearMap.id ℝ ℝ)

/-- If `L` is a projection compatible with `S`, then `leftProjection L` is a projection compatible
with the cylinder `(S × ℝ) × ℝ`. -/
lemma leftFreeze (v : Freeze S L) :
    Freeze (tube (tube S)) (leftProjection L) := by
  refine ⟨?_,fun p => Prod.ext (Prod.ext (v.twice _) rfl) rfl,fun p => ?_⟩
  swap
  · simp only [tube,mem_prod,mem_univ,and_true]
    exact v.sat _
  apply opNorm_le_bound _ zero_le_one
  intro p
  have i := L.le_of_opNorm_le v.small p.1.1
  rw [one_mul] at i ⊢
  change ‖((L p.1.1,p.1.2),(0:ℝ))‖ ≤ _
  simp only [Prod.norm_def,norm_zero]
  exact max_le_max (max_le_max i le_rfl) (norm_nonneg _)

/-- If `L` is a projection compatible with `S`, then `rightProjection L` is a projection compatible
with the cylinder `(S × ℝ) × ℝ`. -/
lemma rightFreeze (v : Freeze S L) :
    Freeze (tube (tube S)) (rightProjection L) := by
  refine ⟨?_,fun p => Prod.ext (Prod.ext (v.twice _) rfl) rfl,fun p => ?_⟩
  swap
  · simp only [tube,mem_prod,mem_univ,and_true]
    exact v.sat _
  apply opNorm_le_bound _ zero_le_one
  intro p
  have i := L.le_of_opNorm_le v.small p.1.1
  rw [one_mul] at i ⊢
  change ‖((L p.1.1,(0:ℝ)),p.2)‖ ≤ _
  simp only [Prod.norm_def,norm_zero]
  exact max_le_max (max_le_max i (norm_nonneg _)) le_rfl

end Layer

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Set Filter Endpoint Scales CompactRepair.Paired

variable {m : Horizon ℕ} {D : Deck m} {S : Cover D} {f g : D.Fn}
  {φ ψ : ℕ → Hom Plane ℝ} {u : ℕ → ℝ} {a : ℝ} {η : Bool}

/-- A family of continuous linear maps `L i`, one on each label space `P i` of the deck. The name
refers to the use for maps that set some angles to zero; no such property is part of the
definition. -/
abbrev Deck.Erasure (D : Deck m) := ∀ i, Hom (D.P i) (D.P i)

variable {L : D.Erasure}

/-- Eventually along the horizon, `L i` is a projection compatible with the support `S.set i` of the
cover (`Freeze`) and maps the periods `Γ i` into themselves. -/
def Saturated (S : Cover D) (L : D.Erasure) : Prop :=
  ∀ᶠ i in m.along, Freeze (S.set i) (L i) ∧ MapsTo (L i) (D.Γ i) (D.Γ i)

/-- The discrepancy `f - f ∘ L` has order `a` near the cover `S`: at admissible radii and with sizes
of rate at most `a`, eventually the germ of `f i - f i ∘ L i` at each point of `S.set i` is that of
a field with the corresponding Gevrey bound. `RapidTrace S L f` is this condition for every real
`a`. -/
def TraceOrder (S : Cover D) (L : D.Erasure) (a : ℝ) (f : D.Fn) : Prop :=
  Gauge m a (fun i r e => Freeze.Trace (S.set i) (L i) r e (f i))

/-- The change of `f` under `L` is negligible near the support of the cover `S`: for every real `a`,
however negative, there are admissible radii `r i` and constants `e i` of rate at most `a` at index
19 with `Freeze.Trace (S.set i) (L i) (r i) (e i) (f i)` eventually. The radii and constants may
depend on `a`. -/
def RapidTrace (S : Cover D) (L : D.Erasure) (f : D.Fn) : Prop :=
  ∀ a : ℝ, TraceOrder S L a f

/-- The family `f` is local for the cover `S`, and eventually `f i` is invariant under `L i`. -/
def FrozenLocal (S : Cover D) (L : D.Erasure) (f : D.Fn) : Prop :=
  Local S f ∧ ∀ᶠ i in m.along, f i ∘ L i = f i

/-- The frozen version of a family: at each index the composition `f i ∘ L i`. -/
def freezeFn (L : D.Erasure) (f : D.Fn) : D.Fn := fun i => f i ∘ L i

/-- If `f` is local for the cover `S` and `L` is saturated for `S`, then the frozen family `f ∘ L`
is local for `S` and invariant under `L`. -/
lemma Local.freeze (h : Local S f) (p : Saturated S L) :
    FrozenLocal S L (freezeFn L f) := by
  refine ⟨Gauge.map h ?_,p.mono fun i j => funext fun x => congrArg (f i) (j.1.twice x)⟩
  filter_upwards [p] with i j
  intro r e k
  refine ⟨?_,pullFast _ j.1.small (fun x => (j.1.sat x).mp) k.fast⟩
  intro z hz q
  simp only [freezeFn,Function.comp_apply,map_add]
  exact k.per _ (j.2 hz) _

/-- If `f` is local for `S`, `L` is saturated for `S` and the discrepancy of `f` has order `a` on
`S`, then the global difference `f - f ∘ L` has order `a` on the deck, in either mode. -/
lemma TraceOrder.freezeError (d : TraceOrder S L a f) (h : Local S f) (p : Saturated S L)
    (η : Bool) : Order D η a (f - freezeFn L f) := by
  suffices q : Order D true a (f - freezeFn L f) by
    cases η
    · exact q.forget
    exact q
  obtain ⟨r,e,j,k,v⟩ := d
  have w := (h.freeze p).1.energy.recurring
  obtain ⟨_,_,_,_,u⟩ := h
  refine Order.energy j ((Growth.num m 19 4).mul_left k) ?_
  filter_upwards [u,p,v,w] with i l x y z
  have b := y.localize l.fast.support (S.closed i) (fun q => (x.1.sat q).mp)
  exact ⟨l.per.sub z,(x.1.error (S.tile i) l.fast b).2.2.1⟩

/-- Let `f` be local for the cover `S`, let `L` be saturated for `S`, and let the change of `f`
under `L` be negligible near `S` (`RapidTrace`). Then `f - f ∘ L` has order `a` in the energy mode
for every real `a`. -/
lemma Local.freezeError (h : Local S f) (p : Saturated S L) (d : RapidTrace S L f)
    (a : ℝ) : Order D true a (f - freezeFn L f) :=
  (d a).freezeError h p true

/-- The extension of the maps `L` to the deck with one more angle that keeps the new angle: `(p, z)
↦ (L i p, z)`. -/
def keepActive (L : D.Erasure) (φ : ℕ → Hom Plane ℝ) : (D.push φ).Erasure :=
  fun i => Freeze.withAngle (L i)

/-- The extension of the maps `L` to the deck with two more angles that keeps the first new angle
and sets the second to zero: `((p, x), y) ↦ ((L i p, x), 0)`. -/
def omitSecond (L : D.Erasure) (φ ψ : ℕ → Hom Plane ℝ) :
    ((D.push φ).push ψ).Erasure := fun i => Layer.leftProjection (L i)

/-- If `L` is saturated for the cover `S`, then `(p, z) ↦ (L i p, z)` is saturated for the lifted
cover on the deck with one more angle. -/
lemma Saturated.active (p : Saturated S L) (φ : ℕ → Hom Plane ℝ) :
    Saturated (S.push φ) (keepActive L φ) :=
  p.mono fun _ j => ⟨j.1.active,fun _ h => ⟨j.2 h.1,h.2⟩⟩

section

variable {B : Prefix D} {W : Cover B.deck} {H : Cover ((D.push φ).push ψ)}
    {y : ((D.push φ).push ψ).Fn}

/-- The cover `H`, on the deck with two more angles, lies below the cover `W` of the preceding
insertion on the prefix `B`. Eventually along the horizon, the support of `H` is contained in the
cylinder over the support of `W`; the time weight of `H`, restricted to `[0, B.U i]`, is at most `u
i` times the weight of `W`; and `u i ≥ 0`. -/
def IntoPrevious (H : Cover ((D.push φ).push ψ)) (B : Prefix D)
    (W : Cover B.deck) (u : ℕ → ℝ) : Prop :=
  ∀ᶠ i in m.along, H.set i ⊆ tube (tube (W.set i)) ∧
    domin (trimClock (B.le i) (H.clock i)) (W.clock i) (u i) ∧ 0 ≤ u i

/-- The restriction of a family `y` on the deck with two more angles to the shorter time intervals
of `B` and to the slice where the second new angle is zero. The result is a family on the deck with
one more angle: `(p, x) ↦ y i ((p, x), 0)`. -/
def takePrevious (B : Prefix D) (φ ψ : ℕ → Hom Plane ℝ)
    (y : ((D.push φ).push ψ).Fn) : (B.deck.push φ).Fn :=
  fun i => low (Fiber.cut (B.le i) (y i))

/-- If `y` is local for `H`, if `H` lies below `W` on the prefix `B` with factors `u`
(`IntoPrevious`), and if `u` has rate at most zero, then `takePrevious B φ ψ y` is local for the
lift of the cover `W` to the deck with one more angle. -/
lemma Local.previousCut (h : Local H y) (j : Cost m 0 u) (e : IntoPrevious H B W u) :
    Local (W.push φ) (takePrevious B φ ψ y) := by
  obtain ⟨r,v,k,l,t⟩ := h
  refine Local.mk k (j.mul l) ?_
  filter_upwards [t,e] with i a b
  exact ⟨(a.per.cut (B.le i)).low,
    (((a.fast.cut (B.le i)).subset b.1).change b.2.1 b.2.2).low⟩

/-- Under the hypotheses of `Local.previousCut`, if `y` is moreover invariant under `((p, x), z) ↦
((L i p, x), 0)`, then `takePrevious B φ ψ y` is invariant under `(p, x) ↦ (L i p, x)`, in addition
to being local for the lift of `W`. -/
lemma FrozenLocal.previousCut (h : FrozenLocal H (omitSecond L φ ψ) y)
    (j : Cost m 0 u) (e : IntoPrevious H B W u) :
    FrozenLocal (W.push φ) (keepActive (D:=B.deck) L φ) (takePrevious B φ ψ y) := by
  refine ⟨h.1.previousCut j e,?_⟩
  filter_upwards [h.2] with i a
  funext p
  exact congrArg (cutLine (E':=ℝ) (B.le i)) (congrFun a (p,0))

/-- A local field of one insertion, restricted to the prefix `B`, is approximated to every order in
the energy mode by lifts of local fields of the preceding insertion. Assume that `y` is local for
`H`, that `omitSecond L φ ψ` is saturated for `H` and changes `y` negligibly near `H`
(`RapidTrace`), and that `H` lies below `W` on `B` with factors `u` of rate at most zero. Then the
restriction of `y` to `B` is approximated to every order by families `((p, x), z) ↦ g i (p, x)`,
where `g` is local for the lift of `W` and invariant under `(p, x) ↦ (L i p, x)`. -/
theorem Local.absorbCut (h : Local H y) (p : Saturated H (omitSecond L φ ψ))
    (d : RapidTrace H (omitSecond L φ ψ) y) (j : Cost m 0 u) (e : IntoPrevious H B W u) :
    Approx ((B.deck.push φ).push ψ) true
      (fun z => ∃ g, FrozenLocal (W.push φ) (keepActive (D:=B.deck) L φ) g ∧
        z = raiseFn (D:=B.deck.push φ) ψ g)
      (((B.push φ).push ψ).trim y) := by
  intro a
  have k := (h.freeze p).previousCut j e
  exact ⟨_,⟨_,k,rfl⟩,(h.freezeError p d a).cut B.ht B.le⟩

/-- Under the hypotheses of `Local.absorbCut`, let `C` be a class on the deck with two more angles,
over the shorter time intervals of `B`, whose energy version contains the lift in the second angle
of every family that is local for the lift of `W` and invariant under `(p, x) ↦ (L i p, x)`. Then
the energy version of `C` contains the restriction of `y` to `B`. -/
lemma Local.intoSpace (h : Local H y) (p : Saturated H (omitSecond L φ ψ))
    (d : RapidTrace H (omitSecond L φ ψ) y) (j : Cost m 0 u) (e : IntoPrevious H B W u)
    {C : Space ((B.deck.push φ).push ψ)}
    (accept : ∀ g, FrozenLocal (W.push φ) (keepActive (D:=B.deck) L φ) g →
      InSpace C true (raiseFn (D:=B.deck.push φ) ψ g)) :
    InSpace C true (((B.push φ).push ψ).trim y) := by
  apply InSpace.close
  apply (h.absorbCut p d j e).map
  rintro _ ⟨g,k,rfl⟩
  exact accept _ k

end

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Set Filter Metric Topology MeasureTheory Endpoint

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ι : Hom Plane P} {π : Hom P Plane} {Γ H : Set P} {L : Hom P P}
  {r : ℝ} {d k : ℕ}

/-- If the physical projection `π` is an anchor and `‖π p‖ ≤ 5/4` for all `p` in the set `H`, then
`H` satisfies the tiling bound `Tile` with constant `4`: near each label, the part of the physical
plane that meets `H` lies in a square of side `4`. -/
lemma physicalTile (a : Anchor ι Γ π) (u : ∀ p ∈ H, ‖π p‖ ≤ 5/4) : Tile ι H 4 := by
  intro p
  refine ⟨closedBall (-π p) 2,isCompact_closedBall _ _,?_,?_⟩
  · rw [box_size _ (by norm_num),Real.sqrt_sq (by norm_num)]
    norm_num
  have m : ∀ᶠ y in 𝓝 (π p), ‖y-π p‖<3/4 := by
    filter_upwards [ball_mem_nhds (π p) (by norm_num : (0:ℝ)<3/4)] with y hy
    rw [← dist_eq_norm]
    exact hy
  filter_upwards [(π.continuous.tendsto p).eventually m] with q h
  intro x hx i
  apply hx
  rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add]
  have j := u _ i
  rw [map_add,a.right] at j
  rw [show x+π p = (π q+x)-(π q-π p) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add j h.le).trans (by norm_num))

namespace Actions

variable (g : Actions ι Γ π)

/-- The union of `H` and its image under the composition `RS` of the two reflections, where `R`
lifts `(x,y) ↦ (x,-y)` and `S` lifts `(x,y) ↦ (-x,y)`; on the physical plane `RS` is the point
reflection `-1`. For `H` near the center `(1,1)` this covers the centers `(1,1)` and `(-1,-1)`,
whose waves share a carrier. -/
def diagonal (H : Set P) : Set P := H ∪ g.S.label ⁻¹' (g.R.label ⁻¹' H)

/-- The image of `diagonal H` under the reflection `R`, the lift of `(x,y) ↦ (x,-y)`. For `H` near
the center `(1,1)` it covers the centers `(1,-1)` and `(-1,1)`, whose waves have the reflected
carrier. -/
def opposite (H : Set P) : Set P := g.R.label ⁻¹' g.diagonal H

/-- The conjugate `R L R` of a linear map `L` of the label space by the lift `R` of the reflection
`(x,y) ↦ (x,-y)`. -/
def other (L : Hom P P) : Hom P P := g.R.label.comp (L.comp g.R.label)

/-- Conjugation by the reflection exchanges the two projections: on the label space with two new
angles, the conjugate of `leftProjection L` by the extended reflection `R` is `rightProjection (R L
R)`. The extended reflection exchanges the two new angles. -/
lemma other_extend (n : Plane) (δ : ℝ) (L : Hom P P) :
    (g.extend n δ).other (Layer.leftProjection L) = Layer.rightProjection (g.other L) := by
  apply ContinuousLinearMap.ext
  rintro ⟨⟨p,x⟩,y⟩
  change g.R.swap (Layer.leftProjection L (g.R.swap ((p,x),y))) =
    ((g.other L p,(0:ℝ)),y)
  rw [Mirror.Lift.swap_val,Mirror.Lift.swap_val]
  simp only [Mirror.sx,one_mul]
  rfl

/-- If `L` maps the set of periods into itself, then so does its conjugate `R L R`. -/
lemma otherPeriod (l : MapsTo L Γ Γ) : MapsTo (g.other L) Γ Γ :=
  fun _ v => g.perR _ (l (g.perR _ v))

/-- If `L` is a projection compatible with `H`, then `R L R` is a projection compatible with the
image of `H` under the reflection `R`. -/
lemma alternate {H : Set P} (v : Freeze H L) :
    Freeze (g.R.label ⁻¹' H) (g.other L) := by
  refine ⟨?_,fun p => ?_,fun p => ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    change ‖g.R.label (L (g.R.label p))‖ ≤ _
    rw [g.normR,one_mul]
    exact (L.le_of_opNorm_le v.small _).trans_eq ((one_mul _).trans (g.normR p))
  · change g.R.label (L (g.R.label (g.R.label (L (g.R.label p))))) = _
    rw [g.rr,v.twice]
    rfl
  change g.R.label (g.R.label (L (g.R.label p))) ∈ H ↔ _
  rw [g.rr]
  exact v.sat _

/-- The linear map `L` commutes with the composition `RS` of the two reflections of the label
space. -/
def commuting (L : Hom P P) : Prop :=
  ∀ p, g.R.label (g.S.label (L p)) = L (g.R.label (g.S.label p))

/-- The map `erase 0` commutes with `RS`, because it is the identity. -/
lemma commuting_zero (deck : Slots ι Γ π) : g.commuting (deck.erase 0) := by
  rw [deck.zero]
  exact fun _ => rfl

/-- If `L` commutes with `RS`, then `leftProjection L` commutes with the composition of the two
reflections of the label space with two new angles. That composition maps `((p, x), y)` to `((RS p,
-x), -y)`. -/
lemma commuting_step (n : Plane) (δ : ℝ) (h : g.commuting L) :
    (g.extend n δ).commuting (Layer.leftProjection L) := by
  rintro ⟨⟨p,x⟩,y⟩
  change g.R.swap (g.S.swap ((L p,x),(0:ℝ))) =
    Layer.leftProjection L (g.R.swap (g.S.swap ((p,x),y)))
  simp only [Mirror.Lift.swap_val,Mirror.sx,one_mul,neg_one_mul,neg_zero]
  exact Prod.ext (Prod.ext (h p) rfl) rfl

/-- If `L` is a projection compatible with `H` and commutes with `RS`, then `L` is a projection
compatible with `diagonal H` and `R L R` is a projection compatible with `opposite H`. -/
lemma bothFrozen (v : Freeze H L) (c : g.commuting L) :
    Freeze (g.diagonal H) L ∧ Freeze (g.opposite H) (g.other L) := by
  have f : Freeze (g.diagonal H) L := by
    refine ⟨v.small,v.twice,fun p => ?_⟩
    simp only [diagonal,mem_union,mem_preimage,c p,v.sat]
  exact ⟨f,g.alternate f⟩

/-- If `H` is closed, then `diagonal H` and `opposite H` are closed. -/
lemma bothClosed (c : IsClosed H) : IsClosed (g.diagonal H) ∧ IsClosed (g.opposite H) := by
  have i : IsClosed (g.diagonal H) :=
    c.union ((c.preimage g.R.label.continuous).preimage g.S.label.continuous)
  exact ⟨i,i.preimage g.R.label.continuous⟩

/-- If `π` is an anchor and `‖π p‖ ≤ 5/4` for all `p ∈ H`, then `diagonal H` and `opposite H`
satisfy the tiling bound `Tile` with constant `4`. -/
lemma bothTile (a : Anchor ι Γ π) (u : ∀ p ∈ H, ‖π p‖ ≤ 5/4) :
    Tile ι (g.diagonal H) 4 ∧ Tile ι (g.opposite H) 4 := by
  have i : ∀ p ∈ g.diagonal H, ‖π p‖ ≤ 5/4 := by
    rintro p (v|v)
    · exact u _ v
    have j := u (g.R.label (g.S.label p)) v
    rwa [g.R.anchor,Mirror.norm_map,g.S.anchor,Mirror.norm_map] at j
  refine ⟨physicalTile a i,physicalTile a ?_⟩
  intro p v
  have j := i (g.R.label p) v
  rwa [g.R.anchor,Mirror.norm_map] at j

/-- If the physical component of every label in `H` lies in the open first quadrant and has norm
less than `2`, then `diagonal H` and `opposite H` are disjoint. -/
lemma bothDisjoint (u : ∀ p ∈ H, 0 < (π p).1 ∧ 0 < (π p).2 ∧ ‖π p‖ < 2) :
    Disjoint (g.diagonal H) (g.opposite H) := by
  obtain ⟨s,t,_⟩ := g.orbit u
  have a := Set.disjoint_left.mp s
  have b := Set.disjoint_left.mp t
  apply Set.disjoint_left.mpr
  intro p v w
  change g.R.label p ∈ H ∨ g.R.label (g.S.label (g.R.label p)) ∈ H at w
  rw [g.rs,g.rr] at w
  rcases v with v|v <;> rcases w with w|w
  · exact a v w
  · exact b (Or.inl v) (Or.inl w)
  · exact b (Or.inr w) (Or.inr v)
  · exact a w v

/-- If a set `U` of labels with two new angles lies in the cylinder `(H × ℝ) × ℝ`, then `diagonal U`
lies in the cylinder over `diagonal H` and `opposite U` in the cylinder over `opposite H`, where the
sets for `U` are formed with the extended reflections. -/
lemma bothBelow {U : Set ((P × ℝ) × ℝ)} (n : Plane) (δ : ℝ)
    (h : U ⊆ tube (tube H)) :
    (g.extend n δ).diagonal U ⊆ tube (tube (g.diagonal H)) ∧
    (g.extend n δ).opposite U ⊆ tube (tube (g.opposite H)) := by
  have v : (g.extend n δ).diagonal U ⊆ tube (tube (g.diagonal H)) := by
    rintro p (i|i)
    · exact ⟨⟨Or.inl (h i).1.1,mem_univ _⟩,mem_univ _⟩
    exact ⟨⟨Or.inr (h i).1.1,mem_univ _⟩,mem_univ _⟩
  exact ⟨v,fun p i => ⟨⟨(v i).1.1,mem_univ _⟩,mem_univ _⟩⟩

end Actions

namespace Slots

variable (a : Slots ι Γ π)

/-- The set `disk r k` translated to the center `(1,1)`: the labels `p` for which `p - ι(1,1)` lies
in `disk r k`. -/
def centered (r : ℝ) (k : ℕ) := {p | p + -(ι core) ∈ a.disk r k}

/-- Nesting of the centered supports from one insertion to the next: if `l ≤ k+1` and `s ≤ r`, then
the centered set of width `s` with `l` erased angles, on the label space with two new angles, lies
in the cylinder over the centered set of width `r` with `k` erased angles. -/
lemma centeredBelow {s : ℝ} {l : ℕ} (n : Plane) (δ : ℝ) (h : l ≤ k+1) (e : s ≤ r) :
    (a.extend n δ).centered s l ⊆ tube (tube (a.centered r k)) := by
  intro p i
  have u : p + -(Mirror.pairDeck ι n δ core) ∈ tube (tube (a.disk r k)) := a.below n δ h e i
  exact ⟨⟨u.1.1,mem_univ _⟩,mem_univ _⟩

/-- If `π` is an anchor and `r ≤ 1/4`, then every label in the centered set `centered r k` has
physical component of norm at most `5/4`. -/
lemma centeredSmall (o : Anchor ι Γ π) (b : r ≤ 1/4) :
    ∀ p ∈ a.centered r k, ‖π p‖ ≤ 5/4 := by
  intro p i
  have l := a.location (r:=r) o k (p + -(ι core)) i
  rw [map_add,map_neg,o.right,←sub_eq_add_neg] at l
  have h : ‖core‖ = 1 := by norm_num [core,Prod.norm_def]
  exact (norm_le_norm_sub_add (π p) core).trans (by rw [h];linarith)

end Slots

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired
