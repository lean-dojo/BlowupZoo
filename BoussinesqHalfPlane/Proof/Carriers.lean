/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.PacketHit
import BoussinesqHalfPlane.Proof.Localized

/-!
# The two carriers of an insertion

The four reflected packets of an insertion, grouped on two carriers. The Boolean `d` selects the
direction `n` of the insertion (`false`) or its image `(n₁, -n₂)` (`true`), and `b = true` selects
the image in the half-plane of negative first coordinate. The carrier `false` holds the packets near
`(1,1)` and `(-1,-1)`, the carrier `true` those near `(1,-1)` and `(-1,1)`. The amplitudes
`bandHeat` and `bandJet` are signed sums of the two images, and `bandBody` is the displacement
obtained from `bandJet`. The angular factors are chosen by the sign of the first physical coordinate
and may jump where it vanishes.

`bandDerivative` and `bandMean` show that the chosen slope is, on each angular fiber, the derivative
of a periodic profile and has mean zero. `bandLeading` proves the algebraic relations needed by the
transverse correction, and `cutLeading` proves them on a shorter time interval.
`Start.RegularOld.packetModes` supplies the scalar problems with zero values at both endpoints on
every admissible time interval.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint

variable {s : Start} {a : State s}

/-- The carrier direction n if d is false, and its reflection Rn = (n₁,-n₂) if d is true. -/
def Reflection.ray (d : Bool) (n : Plane) := if d then Mirror.map .R n else n

namespace State

variable (a : State s)

/-- The direction of the carrier `d`: the direction `n = (n₁, n₂)` of the next wave of the stage for
`d = false`, and its image `(n₁, -n₂)` under the reflection `(x₁, x₂) ↦ (x₁, -x₂)` for `d =
true`. -/
def rayDir (d : Bool) := Reflection.ray d a.dir

/-- The linear map of the labels that carries the image `b` on the carrier `d` back to the packet
near `(1,1)`. Let `R` and `S` be the label maps over the reflections `(x₁, x₂) ↦ (x₁, -x₂)` and
`(x₁, x₂) ↦ (-x₁, x₂)`. For `d = false` it is the identity (`b = false`) or `R ∘ S` (`b = true`);
for `d = true` it is `R` (`b = false`) or `S` (`b = true`). Thus `b = true` belongs to the image in
the half-plane of negative first coordinate. -/
def imageLabel (d b : Bool) : Hom a.P a.P :=
  match d,b with
  | false,false => ContinuousLinearMap.id ℝ a.P
  | false,true => a.groupAct.R.label.comp a.groupAct.S.label
  | true,false => a.groupAct.R.label
  | true,true => a.groupAct.S.label

/-- The centered label of the image `b` on the carrier `d`: the label `p` is mapped by `imageLabel d
b` and then translated by `-ι (1,1)`, so that the material point `(1,1)` corresponds to the label
zero in which the packet is constructed. -/
def imageAt (d b : Bool) (p : a.P) := a.imageLabel d b p + -(a.ι core)

/-- The argument at which a profile of the packet is evaluated for the image `b` on the carrier `d`.
The label `p` becomes `imageAt d b p`; the angle `r` becomes `r - (n₁ + n₂)/μ` for `b = false` and
`-r - (n₁ + n₂)/μ` for `b = true`, where `n` is the direction of the stage and `μ` its wavelength.
The constant is the phase of the point `(1,1)`. -/
def imageArg (d b : Bool) (p : a.P × ℝ) : a.P × ℝ :=
  (a.imageAt d b p.1,(if b then -p.2 else p.2) + -((a.wave⁻¹ • carrier a.dir) core))

/-- The function on the carrier `d` that equals `u` at the argument `imageArg d false` where the
first physical coordinate of the label is positive, and `u` at `imageArg d true` where it is zero or
negative. It may jump where that coordinate vanishes. -/
def chooseAngle (d : Bool) (u : Field (a.P × ℝ) a.endTime) : Field (a.P × ℝ) a.endTime :=
  fun p => if 0 < (a.π p.1).1 then u (a.imageArg d false p) else u (a.imageArg d true p)

/-- The function on the carrier `d` that equals `u` at the argument `imageArg d false` where the
first physical coordinate of the label is positive, and minus `u` at `imageArg d true` where it is
zero or negative. The sign accounts for the reversal of the angle on the second image, so that this
is the choice appropriate for functions that are odd under that reversal, such as angular
derivatives and primitives of a profile. -/
def chooseSlope (d : Bool) (u : Field (a.P × ℝ) a.endTime) : Field (a.P × ℝ) a.endTime :=
  fun p => if 0 < (a.π p.1).1 then u (a.imageArg d false p) else -u (a.imageArg d true p)

/-- The signed sum on the carrier `d` of the two images of a field `f` given in centered labels. For
`d = false` it is the image near `(1,1)` minus the image near `(-1,-1)`; for `d = true` it is the
image near `(-1,1)` minus the image near `(1,-1)`. An image has the sign minus exactly when it lies
on the side of negative second coordinate, in accordance with a temperature that is odd under `(x₁,
x₂) ↦ (x₁, -x₂)` and even under `(x₁, x₂) ↦ (-x₁, x₂)`. -/
def signedSum (d : Bool) (f : Field a.P a.endTime) : Field a.P a.endTime :=
  if d then f ∘ a.imageAt d true - f ∘ a.imageAt d false
  else f ∘ a.imageAt d false - f ∘ a.imageAt d true

end State

namespace Insertion

variable (z : Insertion a) (d : Bool)

/-- The temperature amplitude on the carrier `d`: the signed sum of the two images of `η f`, where
`η` is the amplitude of the insertion (`z.e`) and `f` its cutoff. -/
def bandHeat := a.signedSum d (z.e • z.f)

/-- The scalar amplitude triple `(c, c', c'')` on the carrier `d`: the signed sum, in each slot, of
the two images of the solution `z.beam.hit` of the incident amplitude equation with temperature
amplitude `η f`. -/
def bandJet := on3 (a.signedSum d) (z.beam.hit z.entry.pos (z.e • z.f))

/-- The displacement triple on the carrier `d`: the Leibniz product of `bandJet` with `(F n^⊥, F'
n^⊥, F'' n^⊥)`, where `n` is the direction of the carrier, `n^⊥ = (-n₂, n₁)`, and `F` is the
deformation gradient of the stage restricted to `[0, a.endTime]`, the time interval up to the end of
its shear cycle. -/
def bandBody := jetBy (z.bandJet d) (branch (frames a.ι a.path0) (a.rayDir d))

/-- The net acceleration on the carrier `d`: the acceleration slot of `bandBody` minus the buoyancy
`(0, h)` of the temperature amplitude `h = bandHeat`. -/
def bandNet := net (z.bandHeat d) (z.bandBody d)

/-- The angular slope on the carrier `d`: the choice `chooseSlope` applied to the angular derivative
`∂ψ` of the profile `ψ` of the insertion. It is the derivative of `bandProfile` in the angle
(`bandDerivative`). -/
def bandSlope := a.chooseSlope d (dz z.ψ)

/-- The angular profile on the carrier `d`: the profile `ψ` of the insertion, evaluated at the
argument of the image that lies on the same side of the axis `x₁ = 0` as the label. -/
def bandProfile := a.chooseAngle d z.ψ

/-- The choice `chooseSlope` applied to the primitive `Ψ` of the profile `ψ`: the primitive at the
argument of the image on the same side of the axis `x₁ = 0`, with a minus sign on the second image,
where the angle is reversed. -/
def bandPrimitive := a.chooseSlope d z.Ψ

end Insertion

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber

noncomputable section

open Set

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {S Q : Set P} {T K r B M : ℝ} {ρ : Clock T} {a : Jet P T}
    {bc : Bool} {U V : P → Transverse.Datum T K bc}

/-- The hypotheses `ModeBound` of the weighted scalar inverse are preserved by composition with a
linear label map `l` of norm at most one: they hold on the preimage of `S` under `l`, with the
coefficients and the data composed with `l` and with the same weight, radius and constants. -/
lemma ModeBound.preLabel (u : ModeBound S ρ r B M a U)
    (l : Hom P P) (v : ‖l‖ ≤ 1) :
    ModeBound (l ⁻¹' S) ρ r B M (on3 (fun f => f ∘ l) a) (U ∘ l) :=
  ⟨u.closed.preimage l.continuous, u.time, u.k, u.m, fun p => u.data (l p),
   ⟨u.high.a.pull l v,u.high.b.pull l v,u.high.c.pull l v⟩, u.small,
   fun p h => u.front (l p) h, fun p h => u.back (l p) h⟩

/-- If the hypotheses `ModeBound` hold on `S` with data `U` and on `Q` with data `V`, for the same
coefficients, weight, radius and constants, then they hold on `S ∪ Q` for some data. The proof takes
`U` on `S` and `V` elsewhere. -/
lemma ModeBound.merge (u : ModeBound S ρ r B M a U)
    (v : ModeBound Q ρ r B M a V) :
    ∃ W : P → Transverse.Datum T K bc, ModeBound (S ∪ Q) ρ r B M a W := by
  classical
  let W := fun p => if p ∈ S then U p else V p
  refine ⟨W,u.closed.union v.closed,u.time,u.k,u.m,?_,u.high,u.small,?_,?_⟩
  · intro p
    by_cases e : p ∈ S
    · simpa only [W, ite_eq_left e] using u.data p
    simpa only [W, ite_eq_right e] using v.data p
  · intro p i
    by_cases e : p ∈ S
    · simpa only [gauges,W,ite_eq_left e] using u.front p e
    simpa only [gauges,W,ite_eq_right e] using v.front p (i.resolve_left e)
  intro p i
  by_cases e : p ∈ S
  · simpa only [gauges,W,ite_eq_left e] using u.back p e
  simpa only [gauges,W,ite_eq_right e] using v.back p (i.resolve_left e)

end

end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Mirror (Lift Axis sy)

open Endpoint

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {π : Hom P Plane} {Γ : Set P} {g : Actions ι Γ π}
    {T : ℝ} {θ : Field P T} {X : Body P T} {m : Axis}

/-- Let the pair `(θ, X)` be smooth and symmetric under one of the two coordinate reflections, with
label map `l`: the displacement `X` is equivariant, and `θ` is odd under `(x₁, x₂) ↦ (x₁, -x₂)`,
respectively even under `(x₁, x₂) ↦ (-x₁, x₂)`. Then composing the coefficient triple `pitchJet` of
the scalar amplitude equation in the direction `(n₁, n₂)` with `l` gives the coefficient triple in
the direction `(n₁, -n₂)`. For the second reflection the image direction is `(-n₁, n₂)`, and the
statement uses that the triple is even in the direction. -/
lemma pullPitch (l : Lift m ι π) (a : Nice X) (h : Reg θ)
    (q : sy m • l.field θ = θ) (i : l.body X = X) (n : Plane) :
    on3 l.field (pitchJet (frames ι X) (grad ι θ) n) =
      pitchJet (frames ι X) (grad ι θ) (Mirror.map .R n) := by
  obtain ⟨c,f,j,_⟩ := l.material_symm a h q i
  have z : grad ι θ = (-l.field (dx ι θ),l.field (dy ι θ)) := by
    refine (congrArg (grad ι) q.symm).trans ?_
    cases m <;> simp [grad,dx,dy,Mirror.sx,sy,col_neg,l.reflect_x h,l.reflect_y h]
  have y : frames ι X = (l.mat (frame ι X.1),l.mat (D ι X.2.1),l.mat (D ι X.2.2)) := by
    rw [c,f,j]
    rfl
  conv => rhs; rw [y,z]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext p <;>
    simp [on3,pitchJet,polar,branch,pitch,arm,times,pair,perp,frames,grad,face,
      Lift.mat,Lift.field,Mirror.map,lit] <;> ring

/-- Under the assumptions of `pullPitch`, composing the second component of `F n^⊥` with the label
map of the reflection gives the second component of `F m^⊥`, where `n = (n₁, n₂)`, `m = (n₁, -n₂)`,
`n^⊥ = (-n₂, n₁)` and `F` is the deformation gradient. This component is the forcing coefficient in
the scalar amplitude equation. -/
lemma pullHorizontal (l : Lift m ι π) (a : Nice X) (h : Reg θ)
    (q : sy m • l.field θ = θ) (i : l.body X = X) (n : Plane) :
    l.field (branch (frames ι X) n).1.2 =
      (branch (frames ι X) (Mirror.map .R n)).1.2 := by
  have c := (l.material_symm a h q i).1
  change l.field (pair (frame ι X.1).2 (perp (face n))) =
    pair (frame ι X.1).2 (perp (face (Mirror.map .R n)))
  conv => rhs; rw [← c]
  funext p
  simp [pair,perp,face,Lift.mat,Lift.field,Mirror.map,lit]

/-- For a smooth pair `(θ, X)` symmetric under both coordinate reflections, the coefficient triple
`pitchJet` in any direction `n` is unchanged by composition with the label maps of both
reflections. -/
lemma Reflections.pitchTwice (a : Nice X) (h : Reg θ)
    (r : Reflections g θ X) (n : Plane) :
    on3 g.S.field (on3 g.R.field (pitchJet (frames ι X) (grad ι θ) n)) =
      pitchJet (frames ι X) (grad ι θ) n := by
  rw [pullPitch g.R a h r.tempR r.bodyR,pullPitch g.S a h r.tempS r.bodyS,Mirror.invol]

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.Phase.BranchData

noncomputable section

open Filter Set Scales CompactRepair.Paired Endpoint

variable {m : Horizon ℕ} {D : Deck m} [D.Anchored] (a : BranchData D)

/-- Every label in either of the two supports of the branch data, `a.left` for the packets near
`(1,1)` and `(-1,-1)` and `a.right` for those near `(1,-1)` and `(-1,1)`, has a physical projection
of norm less than 2 and with nonzero first coordinate. -/
lemma insideBand (i : ℕ) :
    (∀ p ∈ a.left.set i, ‖D.π i p‖ < 2 ∧ (D.π i p).1 ≠ 0) ∧
    (∀ p ∈ a.right.set i, ‖D.π i p‖ < 2 ∧ (D.π i p).1 ≠ 0) := by
  let g := a.mirrors i
  have u : ∀ p ∈ a.support i, 0 < (D.π i p).1 ∧ 0 < (D.π i p).2 ∧ ‖D.π i p‖ < 2 := by
    intro p hp
    have h := ((a.slots i).location (r:=a.width i) (D.anchor i) (a.k i)
      (p + -(D.ι i core)) hp).trans (a.small i)
    rw [map_add,map_neg,(D.anchor i).right,← sub_eq_add_neg] at h
    have l : |(D.π i p).1 - 1| ≤ 1/4 := (abs_fst _).trans h
    have r : |(D.π i p).2 - 1| ≤ 1/4 := (abs_snd _).trans h
    rw [abs_le] at l r
    exact ⟨by linarith,by linarith,((a.slots i).centeredSmall (k:=a.k i)
      (D.anchor i) (a.small i) p hp).trans_lt (by norm_num)⟩
  have b := (g.orbit u).2.2
  constructor
  · rintro p (h|h)
    · exact b p (Or.inl (Or.inl h))
    exact b p (Or.inr (Or.inr h))
  intro p h
  change g.R.label p ∈ a.support i ∨ g.R.label (g.S.label (g.R.label p)) ∈ a.support i at h
  rw [g.rs,g.rr] at h
  exact b p (h.imp Or.inr Or.inl)

/-- The erasure `keepB d` used on the mirrored carrier does not change the physical projection of a
label. -/
lemma keepB_phys (d i : ℕ) (p : D.P i) :
    D.π i (a.keepB d i p) = D.π i p := by
  let g := a.mirrors i
  change D.π i (g.R.label ((a.slots i).erase d (g.R.label p))) = _
  rw [g.R.anchor,(a.slots i).phys,g.R.anchor,CompactRepair.Mirror.invol]

end

end BoussinesqWholePlane.Fiber.Phase.BranchData

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Phase Endpoint

variable (s : Start) (k : ℕ)

/-- The branch data of the insertions at depth `k` over the full time intervals `[0, (s.old k
i).endTime]`: supports, reflections, erasures and time weights of the two carriers. -/
abbrev pitchBands := (s.weights k (s.pitchTimes k) (s.pitchEnd k)).branches (s.pitchTimes k) k

/-- For each carrier the cover `bandCover` is saturated under the erasure `bandKeep`: eventually the
erasure is a projection of norm at most one that preserves membership in the support in both
directions and maps periods to periods. -/
lemma bandSaturation (d : Bool) : Saturated (s.bandCover k d) (s.bandKeep k d) :=
  groupSaturation (s.pitchTimes k) (s.weights k (s.pitchTimes k) (s.pitchEnd k)) k d

/-- Every label in the support of the carrier `d` has a physical projection of norm less than 2 and
with nonzero first coordinate. Hence the support avoids the seam at which the angular factors may
jump. -/
lemma bandInside (d : Bool) (i : ℕ) :
    ∀ p ∈ (s.bandCover k d).set i, ‖(s.old k i).π p‖ < 2 ∧ ((s.old k i).π p).1 ≠ 0 := by
  cases d
  · exact ((s.pitchBands k).insideBand i).1
  exact ((s.pitchBands k).insideBand i).2

/-- The erasure `bandKeep` of either carrier leaves the physical projection of every label
unchanged. -/
lemma bandPhysical (d : Bool) (i : ℕ) (p : (s.old k i).P) :
    (s.old k i).π (s.bandKeep k d i p) = (s.old k i).π p := by
  cases d
  · exact (s.old k i).deck.phys k p
  exact (s.pitchBands k).keepB_phys k i p

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Insertion

noncomputable section

open Endpoint intervalIntegral

variable {s : Start} {a : State s} (z : Insertion a) (d : Bool)

/-- The three slots of `bandJet` are successive time derivatives on the time interval of the
insertion, in the integral sense `Varies`. -/
lemma bandVaries : Varies a.pos (z.bandJet d) := by
  have v := (z.beam.hit_ends z.entry.pos (z.e • z.f)).run
  have e (b : Bool) :
      Varies a.pos (on3 (fun f => f ∘ a.imageAt d b) (z.beam.hit z.entry.pos (z.e • z.f))) :=
    ⟨fun p => v.pos _, fun p => v.vel _⟩
  cases d
  · exact (e false).sub (e true)
  · exact (e true).sub (e false)

/-- The slope `bandSlope` has zero time derivative: it is constant in time at each label and
angle. -/
lemma bandSteady : Step a.pos (z.bandSlope d) 0 := by
  have u : Step a.pos (dz z.ψ) 0 := by
    have p := z.sh.ing.profile
    simpa only [dz,col_zero] using p.fixed.dz p.shape.smooth contDiff_const
  have v : Step a.pos (-(dz z.ψ)) 0 := by simpa only [neg_zero] using u.neg
  intro p
  unfold bandSlope State.chooseSlope
  split
  · exact u _
  · exact v _

/-- For each fixed label `p` the slope `bandSlope d` is a continuous function of the angle.
Continuity in the label is not claimed. -/
lemma bandContinuous (p : a.P) : Continuous (fun t : ℝ => z.bandSlope d (p,t)) := by
  have u := z.sh.ing.profile.slope.smooth.continuous
  by_cases h : 0 < (a.π p).1
  · simp only [bandSlope,State.chooseSlope,h,ite_true,State.imageArg,Bool.false_eq_true,ite_false]
    exact u.comp (continuous_const.prodMk (continuous_id.add continuous_const))
  · simp only [bandSlope,State.chooseSlope,h,ite_false,State.imageArg,ite_true]
    exact (u.comp (continuous_const.prodMk (continuous_id.neg.add continuous_const))).neg

/-- For each fixed label `p` the profile `bandProfile d` is differentiable in the angle at every
`t`, with derivative `bandSlope d (p, t)`. -/
lemma bandDerivative (p : a.P) (t : ℝ) :
    HasDerivAt (fun t => z.bandProfile d (p,t)) (z.bandSlope d (p,t)) t := by
  have u := dz_at z.sh.ing.profile.shape.smooth
  let c := -((a.wave⁻¹ • carrier a.dir) core)
  by_cases h : 0 < (a.π p).1
  · simp only [bandSlope,bandProfile,State.chooseSlope,State.chooseAngle,h,ite_true,
      State.imageArg,Bool.false_eq_true,ite_false]
    simpa only [one_smul,Function.comp_def] using
      (u (a.imageAt d false p) (t+c)).scomp t ((hasDerivAt_id' t).add_const c)
  · simp only [bandSlope,bandProfile,State.chooseSlope,State.chooseAngle,h,ite_false,
      State.imageArg,ite_true]
    simpa only [neg_add_eq_sub] using
      HasDerivAt.comp_const_sub c t (u (a.imageAt d true p) (c-t))

/-- For each fixed label the profile `bandProfile d` takes the same value at the angles 0 and 1. -/
lemma bandPeriod (p : a.P) : z.bandProfile d (p,1) = z.bandProfile d (p,0) := by
  have u := z.sh.ing.profile.per.vertical a.origin
  let c := -((a.wave⁻¹ • carrier a.dir) core)
  by_cases h : 0 < (a.π p).1
  · simp only [bandProfile,State.chooseAngle,h,ite_true,State.imageArg,Bool.false_eq_true,
      ite_false,zero_add]
    rw [add_comm]
    exact u _ _
  · simp only [bandProfile,State.chooseAngle,h,ite_false,State.imageArg,ite_true,neg_zero,zero_add]
    have q := u (a.imageAt d true p) (-1+c)
    rw [show -1+c+1 = c by ring] at q
    exact q.symm

/-- The mean of the slope `bandSlope d` over the angles from 0 to 1 vanishes at every label. -/
lemma bandMean : mean (z.bandSlope d) = 0 := by
  funext p
  rw [mean,integral_eq_sub_of_hasDerivAt (f:=fun t => z.bandProfile d (p,t))
    (fun t _ => z.bandDerivative d p t) ((z.bandContinuous d p).intervalIntegrable _ _),
    z.bandPeriod,sub_self]
  rfl

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Insertion

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Insertion

noncomputable section

open Endpoint

variable {s : Start} {a : State s} (z : Insertion a) (d : Bool)

/-- The coefficient triple `(-β w₂, 2 w · w', w · w)` of the scalar amplitude equation on the
carrier `d`, where `w = F n^⊥`, `β = -∇θ · n^⊥`, `n` is the direction of the carrier and `n^⊥ =
(-n₂, n₁)`, computed from the stage restricted to the time interval `[0, a.endTime]`. -/
def bandPitch := pitchJet (frames a.ι a.path0) (grad a.ι a.temp0) (a.rayDir d)

/-- The second component `w₂` of `w = F n^⊥` for the direction `n` of the carrier `d`. It multiplies
the temperature amplitude on the right side of the scalar amplitude equation. -/
def bandDrive := (branch (frames a.ι a.path0) (a.rayDir d)).1.2

/-- For either image `b`, composing the coefficient triple of the beam, given in centered labels,
with `imageAt d b` gives the coefficient triple `bandPitch d` of the carrier. The two images on a
carrier therefore satisfy the same scalar equation. -/
lemma imagePitch (b : Bool) :
    on3 (fun f => f ∘ a.imageAt d b) z.beam.coeff = bandPitch (a:=a) d := by
  have i := a.original.energy.nice
  have q := a.original.heat.smooth
  change on3 (fun f => f ∘ a.imageLabel d b) (on3 (offset (-(a.ι core))) z.beam.coeff) = _
  rw [z.uncentered.1]
  cases d <;> cases b
  · rfl
  · exact a.sym.pitchTwice i q a.dir
  · exact pullPitch a.groupAct.R i q a.sym.tempR a.sym.bodyR a.dir
  · exact pullPitch a.groupAct.S i q a.sym.tempS a.sym.bodyS a.dir

/-- For either image `b`, composing the forcing coefficient of the beam, given in centered labels,
with `imageAt d b` gives the forcing coefficient `bandDrive d` of the carrier. -/
lemma imageDrive (b : Bool) :
    z.beam.horizontal ∘ a.imageAt d b = bandDrive (a:=a) d := by
  have i := a.original.energy.nice
  have q := a.original.heat.smooth
  change (offset (-(a.ι core)) z.beam.horizontal) ∘ a.imageLabel d b = _
  rw [z.uncentered.2]
  cases d <;> cases b
  · rfl
  · change a.groupAct.S.field (a.groupAct.R.field (branch (frames a.ι a.path0) a.dir).1.2) = _
    rw [pullHorizontal a.groupAct.R i q a.sym.tempR a.sym.bodyR,
      pullHorizontal a.groupAct.S i q a.sym.tempS a.sym.bodyS,Mirror.invol]
    rfl
  · exact pullHorizontal a.groupAct.R i q a.sym.tempR a.sym.bodyR a.dir
  · exact pullHorizontal a.groupAct.S i q a.sym.tempS a.sym.bodyS a.dir

/-- For either image `b`, the amplitude triple of the beam composed with `imageAt d b` solves the
scalar amplitude equation of the carrier `d`: `a₀ c + a₁ c' + a₂ c'' = w₂ h`, with coefficients
`bandPitch d`, `w₂ = bandDrive d` and `h` the image of `η f`. -/
lemma imageODE (b : Bool) :
    ode (bandPitch (a:=a) d)
        (on3 (fun f => f ∘ a.imageAt d b) (z.beam.hit z.entry.pos (z.e • z.f))) =
      bandDrive (a:=a) d * ((z.e • z.f) ∘ a.imageAt d b) := by
  rw [← z.imagePitch d b,← z.imageDrive d b]
  exact congrArg (fun f => f ∘ a.imageAt d b) (z.beam.hit_ode z.entry.pos (z.e • z.f))

/-- The amplitude triple `bandJet d` solves the scalar amplitude equation of the carrier with
coefficients `bandPitch d` and right side `bandDrive d` times `bandHeat d`. -/
lemma bandODE :
    ode (bandPitch (a:=a) d) (z.bandJet d) = bandDrive (a:=a) d * z.bandHeat d := by
  have e (u v : Bool) :
      ode (bandPitch (a:=a) d) ((on3 (fun f => f ∘ a.imageAt d u)
        (z.beam.hit z.entry.pos (z.e • z.f))) - (on3 (fun f => f ∘ a.imageAt d v)
        (z.beam.hit z.entry.pos (z.e • z.f)))) =
      bandDrive (a:=a) d * (((z.e • z.f) ∘ a.imageAt d u) - ((z.e • z.f) ∘ a.imageAt d v)) := by
    rw [mul_sub,← z.imageODE d u,← z.imageODE d v]
    simp only [ode,Prod.fst_sub,Prod.snd_sub]
    ring
  cases d
  · exact e false true
  · exact e true false

/-- The amplitude, displacement and net acceleration on the carrier `d` satisfy the algebraic
relations `Split.Leading` with the coefficients of the stage restricted to `[0, a.endTime]`: the
deformation gradient with its time derivatives, and the derivative matrix of the net acceleration.
In particular the traction `Fᵀ H₀ - Cᵀ Y₀` has no component along `n^⊥`, and the `n^⊥`-component of
the Jacobi operator applied to `i n^⊥` is the scalar expression with coefficients `bandPitch d`. -/
lemma bandLeading :
    Split.Leading (frames a.ι a.path0) (D a.ι (net a.temp0 a.path0)) (a.rayDir d)
      (z.bandJet d) (z.bandBody d) (z.bandNet d) (bandPitch (a:=a) d) := by
  let J := frames a.ι a.path0
  let C := D a.ι (net a.temp0 a.path0)
  let x := grad a.ι a.temp0
  let n := a.rayDir d
  have w : (branch J n).2.2 - times C (perp (face n)) = (0,-pitch x n) := by
    rw [pitch,neg_neg]
    exact a.original.sheet.tangent.axis _
  refine ⟨rfl,?_,?_⟩
  · change pair (perp (face n)) (traction J.1 C (z.bandHeat d)
      (jetBy (z.bandJet d) (branch J n))) = 0
    rw [axial_force rfl w]
    exact sub_eq_zero.mpr (z.bandODE d)
  intro i
  exact Split.side_ode (J:=upT J) (C:=upM C) (l:=perp (face n)) (b:=up (pitch x n))
    (congrArg upV w) i

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Insertion

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

open Filter Phase Scales Endpoint

noncomputable section

variable {s : Start} (a : State s) {T : ℝ} (ht : 0 < T) (l : T ≤ a.endTime)

/-- The coefficient triple of the scalar amplitude equation in the direction of the carrier `d`,
computed from the stage restricted to the time interval `[0, T]`, where `T` is at most the end time
of its shear cycle. -/
def State.pitchOn (l : T ≤ a.endTime) (d : Bool) :=
  pitchJet (frames a.ι (cutB (l.trans a.valid) a.X))
    (grad a.ι (Fiber.cut (l.trans a.valid) a.θ)) (a.rayDir d)

/-- The support of the carrier `d` in the label space of the stage: the set `H` around `(1,1)` that
contains the packet together with its image near `(-1,-1)` for `d = false`, and the reflection of
this union under `(x₁, x₂) ↦ (x₁, -x₂)` for `d = true`. -/
def State.sector (d : Bool) :=
  let H := a.deck.centered a.size a.add.k
  if d then a.groupAct.opposite H else a.groupAct.diagonal H

/-- For either carrier `d` and every `T` with `0 < T ≤ a.endTime` there are scalar data with zero
values at both ends of `[0, T]` that satisfy the hypotheses `ModeBound` of the weighted scalar
inverse on both patches `a.sector d`, for the coefficients `a.pitchOn l d`, the weight of the
insertion on `[0, T]`, the radius `a.radius` and the comparison factor 2. They are obtained from the
estimate on the patch near `(1,1)` by reflection. -/
lemma State.modeBoth (d : Bool) :
    ∃ B, ∃ U : a.P → Transverse.Datum T (Transverse.Positive.constant a.cost) true,
      ModeBound (a.sector d) (a.add.weight ht l) a.radius B 2 (a.pitchOn l d) U := by
  let z := a.add
  let g := a.groupAct
  let H := a.deck.centered a.size z.k
  obtain ⟨_,_,c⟩ := z.sh.ing.control
  have w := (c.terminal ht l z.sh.ing.closed z.sh.ing.nearby z.entry.pos
    (floor_pos a.i).le).shiftPatch (-(a.ι core))
  change ModeBound H (z.weight ht l) a.radius _ 2
    (cutJ l (on3 (offset (-(a.ι core))) z.beam.coeff)) _ at w
  rw [(z.actualPitch l).1] at w
  let b := a.mat.cut ht (l.trans a.valid)
  let r := a.reflects.shorten (l.trans a.valid)
  have j := (w.preLabel g.R.label g.R.bound).preLabel g.S.label g.S.bound
  have m : on3 g.S.field (on3 g.R.field (a.pitchOn l false)) = a.pitchOn l false :=
    Reflections.pitchTwice b.energy.nice b.heat.smooth r a.dir
  change ModeBound _ _ _ _ _ (on3 g.S.field (on3 g.R.field (a.pitchOn l false))) _ at j
  rw [m] at j
  obtain ⟨U,u⟩ := w.merge j
  cases d
  · exact ⟨_,_,u⟩
  have e := u.preLabel g.R.label g.R.bound
  have f : on3 g.R.field (a.pitchOn l false) = a.pitchOn l true :=
    pullPitch g.R b.energy.nice b.heat.smooth r.tempR r.bodyR a.dir
  change ModeBound _ _ _ _ _ (on3 g.R.field (a.pitchOn l false)) _ at e
  rw [f] at e
  exact ⟨_,_,e⟩

namespace Start

variable {k m : ℕ} {V : ℕ → ℝ} (hv : ∀ i, 0 < V i)
    (v : ∀ i, V i ≤ (s.old m i).endTime) (e : ∀ i, s.stamp (i+1) ≤ V i)
    (b : k ≤ m)

/-- The sequence of directions of the carrier `d` at depth `k`, one for each index `i`. -/
def dirOn (s : Start) (k : ℕ) (d : Bool) := fun i => (s.old k i).rayDir d

/-- The norms of the directions of either carrier at depth `k` have rate at most zero. -/
lemma directionOn (s : Start) (k : ℕ) (d : Bool) :
    Cost s.horizon 0 (fun i => ‖s.dirOn k d i‖) := by
  cases d <;> simpa [dirOn,State.rayDir,Reflection.ray] using s.directionPrice k

/-- The coefficient triples `State.pitchOn` of the carrier `d` at depth `k`, for the terminal times
`V i`, as a family of scalar triples on the deck of the old stages restricted to `[0, V i]`. -/
def pitchFamily (s : Start) (k : ℕ) (hv : ∀ i, 0 < V i)
    (l : ∀ i, V i ≤ (s.old k i).endTime) (d : Bool) : (s.atDepth k hv).J1 :=
  fun i => (s.old k i).pitchOn (l i) d

/-- For terminal times `V i` that are positive and at most the end times of the stages at depth `k`,
the constants `modeCost` of the scalar problems on `[0, V i]`, with comparison factor 2, have rate
at most zero. -/
lemma shortPrice (s : Start) (k : ℕ) (l : ∀ i, V i ≤ (s.old k i).endTime)
    (hv : ∀ i, 0 < V i) :
    Cost s.horizon 0 (fun i => modeCost (V i)
      (Transverse.Positive.constant (s.old k i).cost) 2) := by
  apply (s.modePrice k).via
  filter_upwards with i
  have nn : 0 ≤ Transverse.Positive.constant (s.old k i).cost := by
    unfold Transverse.Positive.constant
    positivity
  have p := Transverse.price_nn (hv i).le nn
  have j := shorter_price nn (hv i) (l i)
  unfold modeCost
  constructor
  · positivity
  gcongr

include e in
/-- Assume regularity of the old coefficients at depth `k` (`RegularOld k`), and let `k ≤ m` and `V
i` be positive terminal times with `s.stamp (i+1) ≤ V i ≤ (s.old m i).endTime`. Then, for either
carrier, the scalar equation with coefficients `pitchFamily` on `[0, V i]` satisfies the solvability
hypothesis `Modes` for zero values at both ends, and the change of its coefficients under the
erasure of the carrier is rapidly small near the support (`JetTrace`). -/
theorem RegularOld.packetModes (h : s.RegularOld k) (d : Bool) :
    let w := s.weights m hv v
    let S := groupCover w k hv d
    let L := groupKeep w k hv d
    let x := s.pitchFamily k hv (atEarlier v b) d
    Modes S x ∧ JetTrace S L x := by
  intro w S L x
  obtain ⟨u,r,_⟩ := h.changeEnd hv v e b
  let y : (s.atDepth k hv).F2 := fun i =>
    grad (P:=(s.old k i).P) (T:=V i) (s.old k i).ι (s.heatCut k (atEarlier v b) i)
  have j := u.temperatureGradient (x:=y) r (Eventually.of_forall fun i =>
    ((s.old k i).mat.cut (hv i) ((atEarlier v b i).trans (s.old k i).valid)).sheet.tangent)
  have t : Trio (w.coefficients hv k) false x :=
    u.pitchJet (n:=s.dirOn k d) j (s.directionOn k d)
  have z := (w.traced hv k).jet t
  refine ⟨⟨_,_,fun _ => 2,s.pitchRadius k,s.shortPrice k (atEarlier v b) hv,?_⟩,?_⟩
  · filter_upwards [t.a.per,t.b.per,t.c.per] with i u₁ u₂ u₃
    refine ⟨⟨u₁,u₂,u₃⟩,?_⟩
    have cl : S.clock i = (s.old k i).add.weight (hv i) (atEarlier v b i) := by
      have q := s.weights_eq m hv v k b i
      cases d <;> exact q
    have se : S.set i = (s.old k i).sector d := by cases d <;> rfl
    rw [cl,se]
    exact (s.old k i).modeBoth (hv i) (atEarlier v b i) d
  cases d
  · exact z.1
  exact z.2

end Start

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Insertion

noncomputable section

open Endpoint Filter Phase Scales

variable {s : Start} {a : State s} (z : Insertion a) (d : Bool)
    {T : ℝ} (ht : 0 < T) (l : T ≤ a.endTime)

/-- The restriction of the slope `bandSlope d` to a shorter time interval has angular mean zero at
every label. -/
lemma cutMean : mean (Fiber.cut l (z.bandSlope d)) = 0 := by
  have j : mean (Fiber.cut l (z.bandSlope d)) = Fiber.cut l (mean (z.bandSlope d)) := by
    funext p
    exact (cutLine (E':=ℝ) l).intervalIntegral_comp_comm
      (f:=fun t => z.bandSlope d (p,t)) ((z.bandContinuous d p).intervalIntegrable _ _)
  rw [j,z.bandMean]
  funext p
  exact map_zero _

include ht in
/-- For `0 < T ≤ a.endTime`, the restrictions to `[0, T]` of the amplitude, displacement and net
acceleration on the carrier `d` satisfy the algebraic relations `Split.Leading` with the
coefficients of the stage restricted to `[0, T]` and with the scalar coefficients `a.pitchOn l
d`. -/
lemma cutLeading :
    Split.Leading (frames a.ι (cutB (l.trans a.valid) a.X))
      (D a.ι (net (Fiber.cut (l.trans a.valid) a.θ) (cutB (l.trans a.valid) a.X)))
      (a.rayDir d) (cutJ l (z.bandJet d)) (cutB l (z.bandBody d))
      (cutV l (z.bandNet d)) (a.pitchOn l d) := by
  let J := frames a.ι (cutB (l.trans a.valid) a.X)
  let G := D a.ι (net (Fiber.cut (l.trans a.valid) a.θ) (cutB (l.trans a.valid) a.X))
  let x := grad a.ι (Fiber.cut (l.trans a.valid) a.θ)
  let n := a.rayDir d
  have u : J = cutT l (frames a.ι a.path0) := cut_frames a.original.energy.nice _ _
  have v : G = cutM l (D a.ι (net a.temp0 a.path0)) :=
    cut_net a.original.energy.nice a.original.heat.smooth _ _
  change Split.Leading J G n _ _ _ _
  constructor
  · rw [u]
    rfl
  · rw [u,v]
    exact congrArg (Fiber.cut l) (z.bandLeading d).normal
  intro i
  have w : (branch J n).2.2 - times G (perp (face n)) = (0,-pitch x n) := by
    rw [pitch,neg_neg]
    exact (a.mat.cut ht (l.trans a.valid)).sheet.tangent.axis _
  exact Split.side_ode (J:=upT J) (C:=upM G) (l:=perp (face n)) (b:=up (pitch x n))
    (congrArg upV w) i

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Insertion
