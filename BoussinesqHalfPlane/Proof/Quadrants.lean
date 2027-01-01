/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Gluing

/-!
# Four reflected packets and one Newton solve

A trial that differs from the old solution only over the open first quadrant is reflected across the
wall and then across the vertical axis. `Actions` is the pair of lifted reflections, and
`Actions.orbit` shows that the successive unions are disjoint, so the four supports are pairwise
disjoint, and that they lie over `‖x‖ < 2` and avoid the vertical axis. `four` adds the four
perturbations to a single copy of the old solution, and `quadruple` proves the estimates, with
constant `4K` and defect `4e`, and the invariance of the result. `solve` corrects a trial by one
mixed Newton iteration and extends the exterior `History`. `fourStep` combines these statements. It
gives an exact solution which is invariant under both reflections and whose temperature vanishes on
the vertical axis.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Signal MeasureTheory Set Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {π : Hom P Plane} {Γ A B : Set P}
    {T r K M e ε b : ℝ} {ht : 0<T} {d : ℕ}
    {θ τ : Field P T} {X Z U : Body P T} {E : Vec P T}

/-- The exterior information `History` passes to the label space with one added phase. If the smooth
pair `(θ, X)` has a history with constant `b`, then its lift, which does not depend on the new
phase, has a history with the same constant for the embedding `tower ι n δ`, the periods `Γ × ℤ` and
the lifted anchor. -/
lemma raise (old : History ι Γ π ht b θ X) (h : Nice X) (k : Reg θ)
    (n : Plane) (δ : ℝ) :
    History (tower ι n δ) (nextPeriods Γ) (liftAnchor π) ht b (up θ) (upB X) := by
  have f := old.calm
  refine ⟨old.anchor.more n δ,?_,?_⟩
  · let φ := δ⁻¹ • carrier n
    change Quiet (far (liftAnchor π)) ht b (frame (ι.prod φ) (upV X.1)) (D (ι.prod φ) (upV X.2.1))
      (D (ι.prod φ) (upV X.2.2)) (D (ι.prod φ) (upV (net θ X)))
    rw [frame_up _ _ h.a,D_up _ _ h.b,D_up _ _ h.c,D_up _ _ (h.net k)]
    exact ⟨fun p => f.init p.1,fun p i => f.flat p.1 i,fun p i => f.near p.1 i,
      fun p i => f.slow p.1 i,fun p i => f.press p.1 i⟩
  · intro p i
    change (column (tower ι n δ ex) (up X.2.1.2) - column (tower ι n δ ey) (up X.2.1.1)) p _ = _
    rw [column_up h.b.y,column_up h.b.x]
    exact old.zero p.1 i

omit [NormedSpace ℝ P] in
/-- If two matrix fields coincide near the label `p`, then their real matrices at `p` coincide at
every time `t`. -/
lemma atEntry {F G : Mat P T} {p : P} (e : atMatrix F =ᶠ[𝓝 p] atMatrix G) (t : Time T) :
    entries F p t = entries G p t :=
  congrArg (fun w : Quad (Line T) => ((w.1.1 t,w.1.2 t),(w.2.1 t,w.2.2 t))) e.eq_of_nhds

/-- A change inside the region `‖π p‖ < 2` preserves the exterior information. Let `(τ, Z)` have a
`History` with constant `b`, let `(θ, X)` coincide with `(τ, Z)` near every label with `‖π p‖ ≥ 2`,
and let the displacement of `X` be smooth and vanish at time `0`. Then `(θ, X)` has a `History` with
the same constant. -/
lemma outside (old : History ι Γ π ht b τ Z)
    (h : Vanishes X.1 (start ht)) (k : Good X.1)
    (off : ∀ p ∈ far π, atBody θ X =ᶠ[𝓝 p] atBody τ Z) :
    History ι Γ π ht b θ X := by
  have a (p : P) (i : p ∈ far π) : atVector X.2.1 =ᶠ[𝓝 p] atVector Z.2.1 :=
    (off p i).fun_comp (·.2.2.1)
  have u (p : P) (i : p ∈ far π) : atVector X.2.2 =ᶠ[𝓝 p] atVector Z.2.2 :=
    (off p i).fun_comp (·.2.2.2)
  have c (p : P) (i : p ∈ far π) := sameD ι (sameNet (off p i))
  refine ⟨old.anchor,⟨frame_init h k,?_,?_,?_,?_⟩,?_⟩
  · intro p i t
    rw [atEntry (sameD ι (u p i)) t,atEntry (c p i) t]
    exact old.calm.flat p i t
  · intro p i t
    rw [atEntry (sameFrame ι (off p i)) t]
    exact old.calm.near p i t
  · intro p i t
    rw [atEntry (sameD ι (a p i)) t]
    exact old.calm.slow p i t
  · intro p i t
    rw [atEntry (c p i) t]
    exact old.calm.press p i t
  · intro p i
    have g := atEntry (sameD ι (a p (show 2 ≤ ‖π p‖ by linarith))) (start ht)
    exact (congrArg (fun w : Quad ℝ => w.2.1 - w.1.2) g).trans (old.zero p i)

/-- The outcome of the simultaneous Newton correction of a trial `(θ, X)`: the correction `Z` makes
`X + Z` an exact solution with the temperature `θ`. The structure also records energy bounds, the
exterior information for the next stage, and a mixed Newton run of which `Z` is a limit. -/
structure JointArrival (π : Hom P Plane) (b : ℝ)
    (a : Dense ι Γ ht r K M e ε d θ X U E) (Z : Body P T) : Prop where
  /-- The sum `X + Z` is an exact solution of the material equations with the temperature `θ`. -/
  exactPath : Exact ι Γ ht θ (X+Z)
  /-- The temperature `θ` is independent of time. -/
  frozen : Step ht θ 0
  /-- The exact solution has some finite energy bound at the smaller radius `limitRadius r K`. -/
  energy : ∃ N, BodyEnergy ι (limitRadius r K) N (X+Z)
  /-- The temperature has some finite energy bound at the radius `limitRadius r K`. -/
  heat : ∃ N, Energy ι (limitRadius r K) N θ
  /-- The exact solution has the exterior `History` with the constant `b + margin K`: over `‖x‖ ≥ 2`
  its coefficients stay within this distance of those of the fluid at rest, and over `‖x‖ > 4` the
  curl of its initial velocity vanishes. -/
  history : History ι Γ π ht (b + margin K) θ (X+Z)
  /-- There is a mixed Newton run with the exterior cutoff `cutoff π`, started from the given trial,
  of which `Z` is a limit. -/
  correction : ∃ run : CompactRepair.Run ι (cutoff π) Γ ht r K M e ε (allowance K) d θ X U E,
    run.Output Z

/-- A trial satisfying the hypotheses `Dense` is corrected to an exact solution by the mixed Newton
iteration with the exterior cutoff. Assume that `(θ, X)` has the exterior `History` with constant
`b`, that `θ` is independent of time, that the time derivative of the flux defect vanishes at time
`0`, and that `T ≤ 1/8`, `r · kernelCost ≤ 8K` and `b + margin K ≤ 1/1024`. Then there is a
correction `Z` with `JointArrival π b a Z`. In particular the curl of the initial velocity still
vanishes at all labels with `‖π p‖ > 4`. -/
theorem solve (a : Dense ι Γ ht r K M e ε d θ X U E)
    (old : History ι Γ π ht b θ X) (step : Step ht θ 0)
    (sl : Vanishes U.2.1 (start ht)) (short : T ≤ 1/8)
    (late : r*kernelCost ≤ 8*K) (room : b+margin K ≤ 1/1024) :
    ∃ Z, JointArrival π b a Z := by
  have c := shield old.anchor a.base.rad a.rad a.base.one late
  have meas (p : P) : MeasurableSet {y : Plane | p+ι y ∈ far π} :=
    (isClosed_le continuous_const (π.continuous.comp (continuous_const.add ι.continuous)).norm
      ).measurableSet
  have run := certify a old.calm room short meas c.norm c.van c.sh c.high c.move c.per
  obtain ⟨Z,z⟩ := run.endpoint
  have i := limitRadius_pos a.base.rad a.base.one
  have l := limitRadius_le a.base.rad a.base.one
  refine ⟨Z,z.exactPath,step,⟨_,(a.energy.choose_spec.shrink i l).add z.energy⟩,
    ⟨_,a.heat.choose_spec.shrink i l⟩,⟨old.anchor,z.calm old.calm,?_⟩,run,z⟩
  intro p hp
  obtain ⟨_,j,k,w⟩ := c.fix p hp
  exact (z.preserve (w.detects j k _ _ _) sl).trans (old.zero p hp)

/-- If the temperature, the trial `X`, the flux defect and the momentum error are invariant under a
lifted reflection, then so is the exact solution `X + Z` obtained by the Newton correction. -/
theorem JointArrival.symmetric {a : Dense ι Γ ht r K M e ε d θ X U E} (f : JointArrival π b a Z)
    {m : Mirror.Axis} (l : Mirror.Lift m ι π)
    (q : Mirror.sy m • l.field θ = θ) (i : l.body X = X)
    (j : l.body U = U) (k : l.vec E = E) : l.body (X+Z) = X+Z :=
  (l.output_fixed q i j k f.correction.choose_spec).2

variable {ρ ν : Clock T} {σ ψ : Signal P T} {n m : Plane} {L R δ : ℝ}

/-- Let the signal emitted by a beam over the background `(θ, X)` satisfy the insertion hypotheses
`Flight`. Then for every real `δ` the first time derivative of its flux defect vanishes at time `0`.
This is a hypothesis of `solve`. -/
lemma soundSlope {k H l η : ℝ} {β : P → ℝ} {beam : Beam ht k H l β}
    {f : Field P T} {w : 0 < η} {u v : Field (P × ℝ) T}
    (a : (sound beam ι θ X n w f u v).Flight ι Γ ht θ X n A ρ r L R K d) (δ : ℝ) :
    Vanishes ((sound beam ι θ X n w f u v).defect ι δ).2.1 (start ht) :=
  (Initial.sound_start a.main.size a.old.init a.nice.b 0 0 δ).slope

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Set

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ι : Hom Plane P} {π : Hom P Plane} {Γ : Set P}

/-- Lifts of both coordinate reflections to the label space `P` which preserve the period set `Γ`,
are involutions and commute. They generate an action of the group with four elements. -/
structure Actions (ι : Hom Plane P) (Γ : Set P) (π : Hom P Plane) where
  /-- The lift of the reflection `(x, y) ↦ (x, -y)` across the wall. -/
  R : Mirror.Lift .R ι π
  /-- The lift of the reflection `(x, y) ↦ (-x, y)` across the vertical axis. -/
  S : Mirror.Lift .S ι π
  /-- The lift of `R` maps the period set `Γ` into itself. -/
  perR : ∀ v ∈ Γ, R.label v ∈ Γ
  /-- The lift of `S` maps the period set `Γ` into itself. -/
  perS : ∀ v ∈ Γ, S.label v ∈ Γ
  /-- The lift of `R` is an involution. -/
  rr : ∀ p, R.label (R.label p) = p
  /-- The lift of `S` is an involution. -/
  ss : ∀ p, S.label (S.label p) = p
  /-- The two lifts commute. -/
  rs : ∀ p, R.label (S.label p) = S.label (R.label p)

namespace Actions

/-- The two reflections of the physical plane, regarded as the initial label space with the trivial
period set `{0}`. -/
def base : Actions Rest.base {0} Rest.base where
  R := Mirror.base .R
  S := Mirror.base .S
  perR := by
    rintro _ (rfl : _ = 0)
    exact map_zero _
  perS := by
    rintro _ (rfl : _ = 0)
    exact map_zero _
  rr p := Mirror.invol .R p
  ss p := Mirror.invol .S p
  rs := by rintro ⟨x,y⟩; rfl

variable (g : Actions ι Γ π)

/-- The two lifted reflections on the label space with the added phases of `n` and `R n`. The lift
of `R`, the reflection across the wall, exchanges the two phases. The lift of `S`, the reflection
across the vertical axis, exchanges them and changes the sign of each. The extended maps again
preserve the periods, are involutions and commute. -/
def extend (n : Plane) (δ : ℝ) :
    Actions (Mirror.pairDeck ι n δ) (nextPeriods (nextPeriods Γ))
      (liftAnchor (liftAnchor π)) where
  R := g.R.extend n δ
  S := g.S.extend n δ
  perR := g.R.swap_periods g.perR
  perS := g.S.swap_periods g.perS
  rr := by
    rintro ⟨⟨p,x⟩,y⟩
    change g.R.swap (g.R.swap ((p,x),y)) = _
    simp only [Mirror.Lift.swap_val,Mirror.sx,one_mul,g.rr]
  ss := by
    rintro ⟨⟨p,x⟩,y⟩
    change g.S.swap (g.S.swap ((p,x),y)) = _
    simp only [Mirror.Lift.swap_val,Mirror.sx,neg_one_mul,neg_neg,g.ss]
  rs := by
    rintro ⟨⟨p,x⟩,y⟩
    change g.R.swap (g.S.swap ((p,x),y)) = g.S.swap (g.R.swap ((p,x),y))
    simp only [Mirror.Lift.swap_val,Mirror.sx,one_mul,g.rs]

/-- The lift of the reflection across the wall is an isometry of the label space. The equality
follows from the norm bound and the involution property. -/
lemma normR (p : P) : ‖g.R.label p‖ = ‖p‖ := by
  have h (q : P) : ‖g.R.label q‖ ≤ ‖q‖ :=
    (g.R.label.le_of_opNorm_le g.R.bound q).trans_eq (one_mul _)
  exact le_antisymm (h p) (by simpa only [g.rr] using h (g.R.label p))

/-- Let every label in `A` lie over the open first quadrant and over `‖x‖ < 2`. Then `A` is disjoint
from its preimage under the lift of `R`, and the union of these two sets is disjoint from its
preimage under the lift of `S`. Every label in the union of all four sets lies over `‖x‖ < 2` and
has nonzero first physical coordinate. -/
theorem orbit {A : Set P} (a : ∀ p ∈ A,
    0 < (π p).1 ∧ 0 < (π p).2 ∧ ‖π p‖ < 2) :
    Disjoint A (g.R.label ⁻¹' A) ∧
    Disjoint (A ∪ g.R.label ⁻¹' A) (g.S.label ⁻¹' (A ∪ g.R.label ⁻¹' A)) ∧
    ∀ p ∈ (A ∪ g.R.label ⁻¹' A) ∪ g.S.label ⁻¹' (A ∪ g.R.label ⁻¹' A),
      ‖π p‖ < 2 ∧ (π p).1 ≠ 0 := by
  have right (p : P) (h : p ∈ A ∪ g.R.label ⁻¹' A) :
      0 < (π p).1 ∧ ‖π p‖ < 2 := by
    rcases h with h|h
    · exact ⟨(a p h).1,(a p h).2.2⟩
    obtain ⟨x,_,q⟩ := a (g.R.label p) h
    rw [g.R.anchor,Mirror.norm_map] at q
    rw [g.R.anchor] at x
    exact ⟨x,q⟩
  have left (p : P) (h : p ∈ g.S.label ⁻¹' (A ∪ g.R.label ⁻¹' A)) :
      (π p).1 < 0 ∧ ‖π p‖ < 2 := by
    obtain ⟨x,q⟩ := right (g.S.label p) h
    rw [g.S.anchor,Mirror.norm_map] at q
    rw [g.S.anchor] at x
    change 0 < -(π p).1 at x
    exact ⟨neg_pos.mp x,q⟩
  refine ⟨Set.disjoint_left.mpr ?_,Set.disjoint_left.mpr ?_,?_⟩
  · intro p i j
    have y := (a (g.R.label p) j).2.1
    rw [g.R.anchor] at y
    change 0 < -(π p).2 at y
    exact (a p i).2.1.asymm (neg_pos.mp y)
  · intro p i j
    exact (right p i).1.asymm (left p j).1
  rintro p (i|j)
  · exact ⟨(right p i).2,(right p i).1.ne'⟩
  exact ⟨(left p j).2,(left p j).1.ne⟩

end Actions

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Set Filter Topology

open Mirror (Axis Lift sx sy)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {π : Hom P Plane} {Γ A B : Set P}
    {T r K M e : ℝ} {ht : 0<T} {m n : Axis}

/-- The data of a trial without any hypotheses: a temperature, a displacement triple and the two
defects. -/
structure Raw (P : Type) (T : ℝ) where
  /-- The temperature. -/
  heat : Field P T
  /-- The displacement triple: displacement, velocity and acceleration. -/
  path : Body P T
  /-- The flux whose divergence is the area defect, with its first two time derivatives. -/
  flux : Body P T
  /-- The momentum error. -/
  err : Vec P T

namespace Raw

variable (l : Lift m ι π) (k : Lift n ι π) (d : Raw P T)

/-- The action of a lifted reflection on trial data: `sy m · θ ∘ l` on the temperature, and the
action on vector fields on the displacement triple, the flux defect and the momentum error. -/
def act : Raw P T := ⟨sy m • l.field d.heat,l.body d.path,l.body d.flux,l.vec d.err⟩

/-- The combination of two trial data over the old pair `(θ, X)`: temperatures and displacement
triples are added and the old ones subtracted once, while the flux defects and the momentum errors
are added. -/
def join (θ : Field P T) (X : Body P T) (d d' : Raw P T) : Raw P T :=
  ⟨d.heat+d'.heat-θ,d.path+d'.path-X,d.flux+d'.flux,d.err+d'.err⟩

/-- The combination over the old pair `(θ, X)` of trial data `d` with its image under a lifted
reflection. -/
def twice (l : Lift m ι π) (θ : Field P T) (X : Body P T) (d : Raw P T) :=
  join θ X d (d.act l)

variable {θ : Field P T} {X : Body P T}

/-- If the lifted reflection is an involution of the label space, then its action on trial data is
an involution. -/
lemma invol (h : ∀ p, l.label (l.label p) = p) : (d.act l).act l = d := by
  cases d
  cases m <;> simp [act,Mirror.Lift.body,on3,Mirror.Lift.vec,sx,sy,Mirror.Lift.field,
    Function.comp_def,h,funext_iff,Prod.ext_iff]

/-- If two lifted reflections commute on the label space, then their actions on trial data
commute. -/
lemma commute (h : ∀ p, l.label (k.label p) = k.label (l.label p)) :
    (d.act l).act k = (d.act k).act l := by
  cases m <;> cases n <;>
    simp [act,Mirror.Lift.body,on3,Mirror.Lift.vec,sx,sy,Mirror.Lift.field,
      Function.comp_def,h,funext_iff,Prod.ext_iff]

/-- If the old pair `(θ, X)` is invariant under a lifted reflection, then the action of the
reflection on the combination of two trial data is the combination of their images. -/
lemma act_join (a : sy m • l.field θ = θ) (b : l.body X = X) (d' : Raw P T) :
    (join θ X d d').act l = join θ X (d.act l) (d'.act l) := by
  have j (u v w : Field P T) : l.field (u+v-w) = l.field u+l.field v-l.field w := rfl
  simp only [join,act,j,smul_sub,smul_add,a,Mirror.Lift.body_sum,Mirror.Lift.body_diff,
    b,Mirror.Lift.vec_add]

/-- If the old pair `(θ, X)` is invariant under a lifted reflection which is an involution, then the
combination of `d` with its image under this reflection is invariant under it. -/
lemma twice_fixed (a : sy m • l.field θ = θ) (b : l.body X = X)
    (h : ∀ p, l.label (l.label p) = p) :
    (twice l θ X d).act l = twice l θ X d := by
  rw [twice,d.act_join l a b,d.invol l h]
  simp only [join,add_comm]

/-- Let two lifted reflections `l` and `k` commute, and let the old pair `(θ, X)` and the trial data
`d` be invariant under `l`. Then the combination of `d` with its image under `k` is still invariant
under `l`. -/
lemma twice_keeps (a : sy m • l.field θ = θ) (b : l.body X = X)
    (h : ∀ p, l.label (k.label p) = k.label (l.label p)) (f : d.act l = d) :
    (twice k θ X d).act l = twice k θ X d := by
  rw [twice,d.act_join l a b,← d.commute l k h,f]

/-- The trial data `d` form a `Contribution` that differs from the old pair `(θ, X)` only on the set
`A`, with a temperature independent of time and a flux defect whose first time derivative vanishes
at time `0`. -/
structure Ready (ι : Hom Plane P) (Γ : Set P) (ht : 0<T)
    (r K e : ℝ) (θ : Field P T) (X : Body P T) (A : Set P) (d : Raw P T) : Prop where
  /-- The data form a trial with coefficient constant `K`, defects of size `e` at radius `r`, and
  finite energy bounds. -/
  piece : Contribution ι Γ ht r K e d.heat d.path d.flux d.err
  /-- The data agree with the old pair `(θ, X)` near every label outside `A`. -/
  off : AgreesOff A θ d.heat X d.path
  /-- The temperature of the data is independent of time. -/
  frozen : Step ht d.heat 0
  /-- The first time derivative of the flux defect vanishes at time `0`. -/
  slope : Vanishes d.flux.2.1 (start ht)

variable {d} {d' : Raw P T}

/-- If the old pair `(θ, X)` is invariant under a lifted reflection and the trial data `d` agree
with it off `A`, then the image of `d` agrees with it off the preimage of `A` under the lifted
reflection. -/
lemma off_act (a : sy m • l.field θ = θ) (b : l.body X = X)
    (h : AgreesOff A θ d.heat X d.path) :
    AgreesOff (l.label ⁻¹' A) θ (d.act l).heat X (d.act l).path := by
  intro p i
  have j := (h _ i).comp_tendsto (l.label.continuous.tendsto p)
  filter_upwards [j] with q z
  change atBody d.heat d.path (l.label q) = atBody θ X (l.label q) at z
  have v := congrArg (fun w => atBody w.1 w.2 q)
    (show (sy m • l.field θ,l.body X) = (θ,X) by rw [a,b])
  refine Eq.trans ?_ v
  simp only [atBody,atVector,Prod.mk.injEq] at z
  simp only [act,atBody,atVector,Mirror.Lift.body,on3,Mirror.Lift.vec,Mirror.Lift.field,
    Pi.smul_apply,Function.comp_apply,z.1,z.2.1.1,z.2.1.2,z.2.2.1.1,z.2.2.1.2,z.2.2.2.1,z.2.2.2.2]

omit [NormedSpace ℝ P] in
/-- If two trial data agree with the old pair `(θ, X)` off `A` and off `B` respectively, then their
combination agrees with it off `A ∪ B`. -/
lemma off_join (a : AgreesOff A θ d.heat X d.path)
    (b : AgreesOff B θ d'.heat X d'.path) :
    AgreesOff (A ∪ B) θ (join θ X d d').heat X (join θ X d d').path := by
  intro p i
  filter_upwards [a p (fun j => i (Or.inl j)),b p (fun j => i (Or.inr j))] with q u v
  change atBody d.heat d.path q + atBody d'.heat d'.path q - atBody θ X q = _
  rw [u,v,add_sub_cancel_right]

/-- Let two trial data satisfy `Ready` over the exact solution `(θ, X)` with the same radius `r`,
constant `K` and defect size `e`, on disjoint sets `A` and `B`. If `(θ, X)` has finite energy bounds
at radius `r` and `θ` is independent of time, then the combination satisfies `Ready` on `A ∪ B` with
constant `2K` and defect size `2e`. -/
lemma Ready.joined (a : Ready ι Γ ht r K e θ X A d) (b : Ready ι Γ ht r K e θ X B d')
    (old : Exact ι Γ ht θ X) (en : ∃ L, BodyEnergy ι r L X) (heat : ∃ L, Energy ι r L θ)
    (step : Step ht θ 0) (s : Disjoint A B) :
    Ready ι Γ ht r (2*K) (e+e) θ X (A ∪ B) (join θ X d d') := by
  refine ⟨pairPieces old en heat a.piece b.piece s a.off b.off,off_join a.off b.off,?_,
    a.slope.add b.slope⟩
  simpa only [join,add_zero,sub_zero] using (a.frozen.add b.frozen).sub step

end Raw

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Mirror.Lift

noncomputable section

open Endpoint Set Filter Topology

open scoped ContDiff RealInnerProductSpace

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {m : Axis} {ι : Hom Plane P} {π : Hom P Plane} {Γ : Set P}
  {T A K r e : ℝ} {ht : 0<T} {f θ : Field P T}
  {F : Mat P T} {E : Vec P T} {X U : Body P T}
  (l : Lift m ι π)

/-- Composition with the lifted reflection preserves the multiplier bound `Mult ι r A` of a scalar
field, that is, the Gevrey bound in the supremum norm together with time continuity on the fibers,
with the same radius and constant. -/
lemma mult (a : Mult ι r A f) : Mult ι r A (l.field f) := by
  have d : Bound r A (l.field f) := a.sup.restrict l.label a.sup.rad
    (mul_le_of_le_one_right a.sup.rad.le l.bound)
  obtain ⟨u,hu⟩ := a.path
  have w (p : P) : Continuous (coeffAt ι d p) := by
    rw [continuous_iff_continuousAt]
    intro t
    rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
    have k := norm_gap (u (l.label p)).continuous t
    apply squeeze_zero (fun _ => norm_nonneg _) _ k
    intro i
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro z
    change ‖f (l.label (p+ι z)) i - f (l.label (p+ι z)) t‖ ≤ _
    rw [map_add,l.phys,←hu,←hu]
    exact (u (l.label p) i-u (l.label p) t).norm_coe_le_norm (Mirror.map m z)
  exact ⟨d,fun p => ⟨_,w p⟩,fun _ _ _ => rfl⟩

/-- The action on matrix fields preserves the entrywise multiplier bound `MatrixBound ι r A`, with
the same radius and constant. -/
lemma matrix_bound (h : MatrixBound ι r A F) : MatrixBound ι r A (l.mat F) :=
  ⟨⟨l.mult h.x.x,(l.mult h.x.y).neg⟩,⟨(l.mult h.y.x).neg,l.mult h.y.y⟩⟩

/-- The real `2 × 2` matrix with the two off-diagonal entries of `a` changed in sign. This is the
conjugate of `a` by either reflection. -/
def conjugate (a : Quad ℝ) : Quad ℝ := ((a.1.1,-a.1.2),(-a.2.1,a.2.2))

/-- At a label `p` and a time `t`, the matrix field `l.mat F` is the matrix `F` at the reflected
label `l.label p`, with the off-diagonal signs changed. -/
lemma mat_entries (F : Mat P T) (p : P) (t : Time T) :
    entries (l.mat F) p t = conjugate (entries F (l.label p) t) := rfl

/-- For real matrices `a`, `b` and a plane vector `v`, the scalar product of `a' v` and `b' v`,
where `a'` and `b'` are the matrices with off-diagonal signs changed, equals the scalar product of
`a (m v)` and `b (m v)`. -/
lemma test_pair (m : Axis) (a b : Quad ℝ) (v : Plane) :
    pair (times (conjugate a) v) (times (conjugate b) v) =
      pair (times a (Mirror.map m v)) (times b (Mirror.map m v)) := by
  cases m <;> simp [conjugate,times,pair,Mirror.map] <;> ring

/-- The squared Euclidean length of a plane vector is invariant under both reflections. -/
lemma test_sq (m : Axis) (v : Plane) : sq (Mirror.map m v) = sq v := by
  cases m <;> simp [sq,pair,Mirror.map]

/-- The coefficient hypotheses `Base` of the Newton iteration pass from `(θ, X)` to the reflected
pair `(sy m · θ ∘ l, l.body X)`, with the same radius `r` and constant `K`. The triple `X` and the
net force `net θ X` are assumed smooth. -/
theorem base (a : Base ι r K θ X) (h : Nice X) (k : Good (net θ X)) :
    Base ι r K (sy m • l.field θ) (l.body X) := by
  have g : frame ι (l.body X).1 = l.mat (frame ι X.1) := (l.mat_frame h.a).symm
  have c : D ι (net (sy m • l.field θ) (l.body X)) = l.mat (D ι (net θ X)) := by
    rw [l.mat_grad k,l.vec_net]
  refine ⟨a.time,a.one,a.span,a.inv,?_,?_,?_,?_⟩
  · have j : frames ι (l.body X) =
        (l.mat (frame ι X.1),l.mat (D ι X.2.1),l.mat (D ι X.2.2)) :=
      Prod.ext g (Prod.ext (l.mat_grad h.b).symm (l.mat_grad h.c).symm)
    rw [j]
    exact ⟨l.matrix_bound a.frame.a,l.matrix_bound a.frame.b,l.matrix_bound a.frame.c⟩
  · rw [c]
    exact l.matrix_bound a.c
  · intro p t v
    have d := a.lower (l.label p) t (Mirror.map m v)
    rw [test_sq] at d
    simp only [g,mat_entries,sq,test_pair m]
    exact d
  · intro p t v
    simp only [g,c,mat_entries,sq,test_pair m]
    exact a.pressure (l.label p) t (Mirror.map m v)

/-- The action on triples of vector fields preserves the energy bound `BodyEnergy ι r A`, with the
same radius and constant. -/
lemma body_energy (a : BodyEnergy ι r A X) : BodyEnergy ι r A (l.body X) :=
  ⟨l.vector_bound a.a,l.vector_bound a.b,l.vector_bound a.c⟩

/-- If the second and third members of a triple are the first and second time derivatives of the
first, then the same holds for its image under the lifted reflection. -/
lemma motion (h : Motion ht X) : Motion ht (l.body X) :=
  ⟨l.moves h.pos,l.moves h.vel⟩

/-- If the lifted reflection maps the period set `Γ` into itself and the scalar field `f` is
`Γ`-periodic, then `f ∘ l` is `Γ`-periodic. -/
lemma repeats (per : ∀ z ∈ Γ, l.label z ∈ Γ) (h : Repeats Γ f) :
    Repeats Γ (l.field f) := by
  intro z i p
  simp only [field,Function.comp_apply,map_add,h _ (per _ i)]

/-- If the lifted reflection maps the period set `Γ` into itself and the vector field `E` is
`Γ`-periodic, then its image is `Γ`-periodic. -/
lemma periods (per : ∀ z ∈ Γ, l.label z ∈ Γ) (h : Periods Γ E) :
    Periods Γ (l.vec E) :=
  ⟨(l.repeats per h.x).scale _,(l.repeats per h.y).scale _⟩

/-- If the lifted reflection maps the period set `Γ` into itself and the triple `X` is `Γ`-periodic,
then its image is `Γ`-periodic. -/
lemma cyclic (per : ∀ z ∈ Γ, l.label z ∈ Γ) (h : Cyclic Γ X) :
    Cyclic Γ (l.body X) :=
  ⟨l.periods per h.a,l.periods per h.b,l.periods per h.c⟩

/-- The reflection of a trial solution is a trial solution. Let the lifted reflection map `Γ` into
itself, and let `(θ, X)` be a trial with smooth `X`, smooth flux defect `U` and momentum error `E`.
Then `(sy m · θ ∘ l, l.body X)` is a trial with flux defect `l.body U` and momentum error `l.vec
E`. -/
theorem trial (per : ∀ z ∈ Γ, l.label z ∈ Γ) (a : Trial ι Γ ht θ X U E)
    (h : Nice X) (k : Nice U) :
    Trial ι Γ ht (sy m • l.field θ) (l.body X) (l.body U) (l.vec E) := by
  refine ⟨l.motion a.path,l.motion a.fluxPath,l.vanishes a.init,l.vanishes a.fluxInit,
    (l.repeats per a.repeatT).scale _,l.cyclic per a.repeatX,l.cyclic per a.repeatU,
    l.periods per a.repeatE,?_,?_⟩
  · have j : l.field (Fiber.div ι U.1) = Fiber.div ι (l.body U).1 :=
      congrArg Prod.fst (l.jet_div k)
    change Fiber.div ι (l.body U).1 = 1 - det (frame ι (l.vec X.1))
    rw [← j,a.area,← l.mat_frame h.a]
    simp only [mat,det,neg_mul_neg]
    rfl
  · have j := l.located (push_pressure m) a.mom
    rw [vec_sub,Fiber.pull,vec_times,mat_turn,l.mat_frame h.a,vec_net] at j
    exact j

/-- If the lifted reflection maps the period set `Γ` into itself, then it maps a
`Paired.Contribution`, that is a trial with its coefficient, defect and energy bounds, to a
`Paired.Contribution` with the same radius `r`, constant `K` and defect size `e`. -/
theorem piece (per : ∀ z ∈ Γ, l.label z ∈ Γ) (a : Paired.Contribution ι Γ ht r K e θ X U E) :
    Paired.Contribution ι Γ ht r K e (sy m • l.field θ) (l.body X) (l.body U) (l.vec E) := by
  obtain ⟨_,g⟩ := a.energy
  obtain ⟨_,h⟩ := a.heat
  exact ⟨l.base a.base g.nice (g.nice.net h.smooth),
    l.trial per a.trial g.nice a.errors.flux.nice,
    ⟨l.body_energy a.errors.flux,l.vector_bound a.errors.mom⟩,
    ⟨_,l.body_energy g⟩,⟨_,(l.energy h).scale _⟩⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Mirror.Lift

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Set Filter Topology

open Mirror (Axis Lift sx sy)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {π : Hom P Plane} {Γ A : Set P}
    {T r K M e ε b : ℝ} {ht : 0<T} {m : Axis} {D : ℕ}
    {θ : Field P T} {X : Body P T} {d : Raw P T}

/-- Let a lifted reflection preserve the periods and the old pair `(θ, X)`. If the trial data `d`
satisfy `Ready` on `A`, then its image satisfies `Ready` on the preimage of `A`, with the same
radius, constant and defect size. -/
lemma Raw.Ready.reflect (l : Lift m ι π) (per : ∀ z ∈ Γ, l.label z ∈ Γ)
    (a : sy m • l.field θ = θ) (c : l.body X = X)
    (h : Ready ι Γ ht r K e θ X A d) :
    Ready ι Γ ht r K e θ X (l.label ⁻¹' A) (d.act l) := by
  refine ⟨l.piece per h.piece,off_act l a c h.off,?_,l.vanishes h.slope⟩
  have u : Step ht (l.field d.heat) 0 := fun p => h.frozen (l.label p)
  simpa only [act,smul_zero] using u.scale (sy m)

/-- The symmetry carried from stage to stage. The temperature is odd under the lift of the
reflection `R` across the wall and even under the lift of the reflection `S` across the vertical
axis, the displacement triple is invariant under both actions, and in addition the temperature
vanishes over the vertical axis. The last condition is separate, since it does not follow from
evenness. -/
structure Reflections (g : Actions ι Γ π) (θ : Field P T) (X : Body P T) : Prop where
  /-- The temperature is odd under the lift of the reflection across the wall: `-θ ∘ R = θ`. -/
  tempR : sy .R • g.R.field θ = θ
  /-- The temperature is even under the lift of the reflection across the vertical axis: `θ ∘ S =
  θ`. -/
  tempS : sy .S • g.S.field θ = θ
  /-- The displacement triple is invariant under the action of the reflection across the wall: its
  first component is even and its second component is odd under the lift of `R`. -/
  bodyR : g.R.body X = X
  /-- The displacement triple is invariant under the action of the reflection across the vertical
  axis: its first component is odd and its second component is even under the lift of `S`. -/
  bodyS : g.S.body X = X
  /-- The temperature vanishes at every label whose first physical coordinate is zero. -/
  axis : ∀ p, (π p).1 = 0 → θ p = 0

/-- The fourfold trial over the old pair `(θ, X)`: the data `d` are combined with their image under
the reflection across the wall, and the result with its image under the reflection across the
vertical axis. If the old pair is invariant, this adds the four reflected perturbations to a single
copy of the old pair, while the flux defects and the momentum errors of the four copies are
added. -/
def four (g : Actions ι Γ π) (θ : Field P T) (X : Body P T) (d : Raw P T) : Raw P T :=
  Raw.twice g.S θ X (Raw.twice g.R θ X d)

/-- The union of `A` and its preimages under the lifts of `R`, of `S` and of their composition. The
fourfold trial can differ from the old solution only there. -/
def region (g : Actions ι Γ π) (A : Set P) :=
  (A ∪ g.R.label ⁻¹' A) ∪ g.S.label ⁻¹' (A ∪ g.R.label ⁻¹' A)

variable {g : Actions ι Γ π}

/-- Let the exact solution `(θ, X)` be symmetric in the sense of `Reflections`, with finite energy
bounds at radius `r` and `θ` independent of time. Let the trial data `d` satisfy `Ready` with
constant `K` and defect size `e` on a set `A` lying over the open first quadrant and over `‖x‖ < 2`.
Then the fourfold trial satisfies `Ready` on `region g A` with constant `4K` and defect size `4e`,
and it is invariant under both lifted reflections. -/
theorem quadruple (h : Reflections g θ X) (a : Raw.Ready ι Γ ht r K e θ X A d)
    (old : Exact ι Γ ht θ X) (en : ∃ L, BodyEnergy ι r L X) (heat : ∃ L, Energy ι r L θ)
    (step : Step ht θ 0) (mask : ∀ p ∈ A, 0 < (π p).1 ∧ 0 < (π p).2 ∧ ‖π p‖ < 2) :
    Raw.Ready ι Γ ht r (2*(2*K)) (e+e+(e+e)) θ X (region g A) (four g θ X d) ∧
    (four g θ X d).act g.R = four g θ X d ∧ (four g θ X d).act g.S = four g θ X d := by
  obtain ⟨j,k,_⟩ := g.orbit mask
  have u := a.joined (a.reflect g.R g.perR h.tempR h.bodyR) old en heat step j
  have v := u.joined (u.reflect g.S g.perS h.tempS h.bodyS) old en heat step k
  exact ⟨v,Raw.twice_keeps g.R g.S _ h.tempR h.bodyR g.rs
    (d.twice_fixed g.R h.tempR h.bodyR g.rr),
    Raw.twice_fixed g.S _ h.tempS h.bodyS g.ss⟩

/-- The outcome of one symmetric stage for the trial data `d` with Newton correction `Z`. It keeps a
Newton run in `JointArrival`, so that estimates for finitely many rounds can be applied to this same
correction, and it records the symmetry of the new solution. -/
structure Result (g : Actions ι Γ π) (b : ℝ) (r K M e ε : ℝ) (D : ℕ)
    (ht : 0<T) (d : Raw P T) (Z : Body P T) : Prop where
  /-- The data `d` satisfy the hypotheses `Dense` of the Newton iteration, and `Z` is a correction
  with the properties `JointArrival`, in particular `d.path + Z` is an exact solution. -/
  arrival : ∃ a : Dense ι Γ ht r K M e ε D d.heat d.path d.flux d.err, JointArrival π b a Z
  /-- The new solution, with the temperature of `d` and the displacement triple `d.path + Z`, has
  the symmetry `Reflections`. -/
  sym : Reflections g d.heat (d.path+Z)

/-- The Newton solve for symmetric trial data. Let the old pair `(θ, X)` have the exterior `History`
with constant `b` and the symmetry `Reflections`. Let `d` satisfy `Ready` on a set `A` lying over
`‖x‖ < 2` and avoiding the vertical axis, and let `d` be invariant under both lifted reflections.
Assume the covering property `Mesh ι Γ D`, `‖ι‖ ≤ M`, `r ≤ 1`, `0 < ε ≤ 1/2`, the smallness
conditions `Budget`, `T ≤ 1/8`, `r · kernelCost ≤ 8K` and `b + margin K ≤ 1/1024`. Then there is a
correction `Z` with the properties `Result`. The new temperature vanishes over the vertical axis
because it equals the old one there. -/
theorem finishStep (a : Raw.Ready ι Γ ht r K e θ X A d)
    (p : d.act g.R = d) (q : d.act g.S = d)
    (old : History ι Γ π ht b θ X) (o : Reflections g θ X)
    (mask : ∀ p ∈ A, ‖π p‖ < 2 ∧ (π p).1 ≠ 0)
    (mesh : Mesh ι Γ D) (size : ‖ι‖ ≤ M) (rad : r≤1) (speed : 0<ε) (fast : ε ≤ 1/2)
    (w : Budget r K M e ε D)
    (short : T ≤ 1/8) (late : r*kernelCost ≤ 8*K) (room : b+margin K ≤ 1/1024) :
    ∃ Z, Result g b r K M e ε D ht d Z := by
  have j := a.piece.dense mesh size rad speed fast w
  have f := outside (θ:=d.heat) old j.trial.init j.energy.choose_spec.nice.a
    (fun z i => a.off z (fun t => (not_lt.mpr i) (mask z t).1))
  obtain ⟨Z,z⟩ := solve j f a.frozen a.slope short late room
  refine ⟨Z,⟨j,z⟩,congrArg Raw.heat p,congrArg Raw.heat q,
    z.symmetric g.R (congrArg Raw.heat p) (congrArg Raw.path p)
      (congrArg Raw.flux p) (congrArg Raw.err p),
    z.symmetric g.S (congrArg Raw.heat q) (congrArg Raw.path q)
      (congrArg Raw.flux q) (congrArg Raw.err q),?_⟩
  intro x i
  have j := a.off x (fun t => (mask x t).2 i)
  exact (congrArg Prod.fst j.eq_of_nhds).trans (o.axis x i)

/-- One symmetric stage of the construction. Let `(θ, X)` be an exact solution with the symmetry
`Reflections`, the exterior `History` with constant `b`, finite energy bounds at radius `r` and a
temperature independent of time. Let the trial data `d` satisfy `Ready` with constant `K` and defect
size `e` on a set lying over the open first quadrant and over `‖x‖ < 2`. Assume the covering
property `Mesh ι Γ D`, `‖ι‖ ≤ M`, `r ≤ 1`, `0 < ε ≤ 1/2`, `T ≤ 1/8`, and the conditions `Budget`, `r
· kernelCost ≤ 8 · 4K` and `b + margin (4K) ≤ 1/1024` for the constant `4K` and the defect size
`4e`. Then a single Newton correction `Z` turns the fourfold trial into an exact solution with the
properties `Result`: it is invariant under both reflections and its temperature vanishes over the
vertical axis. -/
theorem fourStep (h : Reflections g θ X) (a : Raw.Ready ι Γ ht r K e θ X A d)
    (old : Exact ι Γ ht θ X) (en : ∃ L, BodyEnergy ι r L X) (heat : ∃ L, Energy ι r L θ)
    (step : Step ht θ 0) (mask : ∀ p ∈ A, 0 < (π p).1 ∧ 0 < (π p).2 ∧ ‖π p‖ < 2)
    (hist : History ι Γ π ht b θ X) (mesh : Mesh ι Γ D)
    (size : ‖ι‖ ≤ M) (rad : r≤1) (speed : 0<ε) (fast : ε ≤ 1/2)
    (w : Budget r (2*(2*K)) M (e+e+(e+e)) ε D)
    (short : T ≤ 1/8) (late : r*kernelCost ≤ 8*(2*(2*K)))
    (room : b+margin (2*(2*K)) ≤ 1/1024) :
    ∃ Z, Result g b r (2*(2*K)) M (e+e+(e+e)) ε D ht (four g θ X d) Z := by
  obtain ⟨u,p,q⟩ := quadruple h a old en heat step mask
  exact finishStep u p q hist h (g.orbit mask).2.2 mesh size rad speed fast w short late room

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired
