/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Transverse
import BoussinesqHalfPlane.Proof.Carriers

/-!
# The actual carriers satisfy the correction hypotheses

Verification that the carriers of the constructed insertions satisfy `RaySide.Valid`. The module
bounds the directions and the embeddings, places the packets in the localized class
(`Start.RegularOld.jointTone`) and shows that the actual angular factors act on that class.
`Start.RegularOld.bandValid` proves all the hypotheses on every admissible time interval; its only
assumption on the earlier stages is `Start.RegularOld`, the regularity of the old coefficients and
of the old projected inverse.

`Start.stagePair` is the resulting principal operator on both angles. `Start.RegularOld.principal`
bounds its coefficients and `Start.RegularOld.repair` solves separated loads. `Start.stagePairTrim`
identifies the restriction of this operator to a shorter time interval with the operator built from
the restricted data, so that `Start.RegularOld.repairShort` solves the problem with the terminal
condition imposed at the shorter time.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Filter Phase Scales Endpoint

variable {s : Start} (a : State s)

/-- The direction of either carrier is nonzero. -/
lemma State.rayNonzero (d : Bool) : a.rayDir d ≠ 0 := by
  have e : a.dir ≠ 0 := a.c.direction_ne _ a.active.atStart
  cases d
  · exact e
  intro u
  apply e
  simpa using congrArg (Mirror.map .R) (show Mirror.map .R a.dir = 0 from u)

/-- The two carriers have directions of equal Euclidean length: `n · n` is the same for `d = false`
and `d = true`. -/
lemma State.rayNorm (d : Bool) : pair (a.rayDir d) (a.rayDir d) = pair a.dir a.dir := by
  cases d <;> simp [State.rayDir,Reflection.ray,pair,Mirror.map]

/-- The embedding `y ↦ (μ ι y, n · y)`, that is `μ` times the embedding of the plane in the labels
with the angle of the carrier `d` adjoined, has operator norm at most `μ A + 2 ‖n‖`. Here `μ` is the
wavelength of the stage, `n` the direction of the carrier and `A = Scales.allowance a.i` the bound
for the norm of the old embedding `ι`. -/
lemma State.rayNormal (d : Bool) :
    ‖a.wave • tower a.ι (a.rayDir d) a.wave‖ ≤ a.wave*Scales.allowance a.i + 2*‖a.rayDir d‖ := by
  have u : 0 < a.wave := level_pos _ _ _
  have v : 0 < Scales.allowance a.i := level_pos _ _ _
  rw [norm_smul, Real.norm_of_nonneg u.le]
  apply (mul_le_mul_of_nonneg_left (tower_bound u) u.le).trans
  rw [mul_max_of_nonneg _ _ u.le, ← mul_assoc,mul_inv_cancel₀ u.ne',one_mul]
  exact max_le ((mul_le_mul_of_nonneg_left a.embed u.le).trans
    (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_left (mul_pos u v).le)

namespace Start

variable (s : Start) (k : ℕ)

/-- The wavelength of the insertion at depth `k` and index `i`; it is the parameter `δ` of the new
angles. -/
abbrev rayWave (i : ℕ) := (s.old k i).wave

/-- The normalization `d` of the slow derivative at depth `k` and index `i`: the reciprocal of the
bound `Scales.allowance` for the norm of the old embedding. -/
abbrev raySlow (i : ℕ) := (Scales.allowance (s.old k i).i)⁻¹

/-- The phases of the carrier `d` at depth `k`: the linear functionals `y ↦ (n i · y) / μ i` on the
plane, with `n i` the direction of the carrier and `μ i` the wavelength of the insertion. -/
abbrev angle (d : Bool) := Phase.freq (s.dirOn k d) (s.rayWave k)

/-- The product of the small ratio `s.factor k i` and the slow normalization `s.raySlow k i` is the
wavelength `s.rayWave k i`. This is the relation `μ d = δ` in `RaySide.Valid.point`. -/
lemma rayRatio (i : ℕ) : s.factor k i * s.raySlow k i = s.rayWave k i :=
  mul_inv_cancel_right₀ (show Scales.allowance (s.old k i).i ≠ 0 from
    (level_pos _ _ _).ne') _

/-- For either carrier at depth `k`, the reciprocals `1 / (n · n)` of the squared lengths of the
directions have rate at most zero. -/
lemma rayBound (d : Bool) :
    Cost s.horizon 0 (fun i => (pair (s.dirOn k d i) (s.dirOn k d i))⁻¹) := by
  apply ((Growth.num _ _ 8).mul (((s.oldLevel k 13 1).up (by decide : 13<19)).power 2)).upto
  filter_upwards with i
  unfold dirOn
  rw [(s.old k i).rayNorm d]
  exact (s.old k i).active.lower.trans (le_abs_self _)

/-- The slow embeddings `y ↦ (d ι y, 0)` at depth `k`, with `d = s.raySlow k i`, have operator norms
of rate at most zero. The proof shows that these norms are at most one. -/
lemma slowBound :
    Cost s.horizon 0 (fun i => ‖Split.slow (s.old k i).ι (s.raySlow k i)‖) := by
  apply (Growth.num _ _ 1).via
  filter_upwards with i
  refine ⟨norm_nonneg _,?_⟩
  let b := s.old k i
  have e : 0 < Scales.allowance b.i := level_pos _ _ _
  rw [Split.slow,norm_smul,Real.norm_of_nonneg (inv_pos.mpr e).le]
  exact (mul_le_mul_of_nonneg_left ((still_bound _).trans b.embed)
    (inv_pos.mpr e).le).trans (inv_mul_cancel₀ e.ne').le

/-- For either carrier at depth `k`, the embeddings of the plane in the labels with the angle of the
carrier adjoined, multiplied by the wavelength, have operator norms of rate at most zero. -/
lemma angleBound (d : Bool) :
    Cost s.horizon 0 (fun i => ‖s.rayWave k i • tower (s.old k i).ι
      (s.dirOn k d i) (s.rayWave k i)‖) := by
  obtain ⟨_,e,t⟩ := s.ratioBound k
  exact ((t.weaken e.le).plus ((Growth.num _ _ 2).mul (s.directionOn k d))).via
    (Eventually.of_forall fun i => ⟨norm_nonneg _,(s.old k i).rayNormal d⟩)

end Start

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Set Scales Endpoint CompactRepair.Paired

variable {m : Horizon ℕ} {D : Deck m} {S R : Cover D} {L M : D.Erasure} {f : D.Fn}

/-- Let `f` be localized for `S` and `L`, and let `e i` be linear label maps of norm at most one
that map periods to periods. Assume that the preimage of `S.set i` under `e i` is contained in
`R.set i`, that the two covers have the same time weights, and that `e i ∘ M i = L i ∘ e i`. Then
the compositions `f i ∘ e i` are localized for `R` and `M`. -/
lemma Weighted.precompose (h : Phase.Weighted S L f) (e : ∀ i, Hom (D.P i) (D.P i))
    (b : ∀ i, ‖e i‖ ≤ 1)
    (j : ∀ i, (e i) ⁻¹' (S.set i) ⊆ R.set i)
    (t : ∀ i, S.clock i = R.clock i)
    (p : ∀ i, MapsTo (e i) (D.Γ i) (D.Γ i))
    (c : ∀ i x, e i (M i x) = L i (e i x)) :
    Phase.Weighted R M (fun i => f i ∘ e i) := by
  have pull (i : ℕ) {r a : ℝ} {u : Field (D.P i) (D.T i)}
      (v : Fast (S.set i) (S.clock i) r a u) :
      Fast (R.set i) (R.clock i) r a (u ∘ e i) := by
    rw [← t i]
    exact ⟨fun x y => v.support (e i x) (fun z => y (j i z)),
      v.bound.restrict (e i) v.bound.rad (mul_le_of_le_one_right v.bound.rad.le (b i))⟩
  constructor
  · apply Gauge.map h.loc
    filter_upwards with i
    intro r a v
    refine ⟨?_, pull i v.fast⟩
    intro z hz x
    simp only [Function.comp_apply,map_add,v.per _ (p i hz)]
  intro a
  apply Gauge.map (h.shift a)
  filter_upwards with i
  intro r u y
  have v : (f i ∘ e i) - (f i ∘ e i) ∘ M i = (f i - f i ∘ L i) ∘ e i := by
    funext x
    simp only [Pi.sub_apply, Function.comp_apply,c i]
  rw [v]
  exact pull i y

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Filter Set Scales Endpoint Phase

variable {s : Start} {k : ℕ} {f : (s.pitchDeck k).Fn}

/-- If `f` is localized for the carrier `false` at depth `k`, whose support is `centerMain` and
whose erasure is `centerKeep`, then so is its composition with the label map over the point
reflection `x ↦ -x`, the product of the two coordinate reflections. -/
lemma centralWeighted (h : Phase.Weighted (s.centerMain k) (s.centerKeep k) f) :
    Phase.Weighted (s.centerMain k) (s.centerKeep k)
      (fun i => f i ∘ (s.old k i).imageLabel false true) := by
  apply h.precompose (fun i => (s.old k i).imageLabel false true)
  · intro i
    let g := (s.old k i).groupAct
    exact (g.R.label.opNorm_comp_le g.S.label).trans
      ((mul_le_of_le_one_right (norm_nonneg _) g.S.bound).trans g.R.bound)
  · intro i p u
    let g := (s.old k i).groupAct
    let H := (s.centerCover k).set i
    change g.R.label (g.S.label p) ∈ H ∨
      g.R.label (g.S.label (g.R.label (g.S.label p))) ∈ H at u
    erw [g.rs (g.R.label (g.S.label p)), g.rr, g.ss] at u
    exact u.symm
  · intro i
    rfl
  · intro i x hx
    let g := (s.old k i).groupAct
    exact g.perR _ (g.perS _ hx)
  exact s.oldCommute k

/-- If `f` is localized for the carrier `false` at depth `k`, then its composition with the label
map over the reflection `(x₁, x₂) ↦ (x₁, -x₂)` is localized for the carrier `true`. -/
lemma otherWeighted (h : Phase.Weighted (s.centerMain k) (s.centerKeep k) f) :
    Phase.Weighted (s.bandCover k true) (s.bandKeep k true)
      (fun i => f i ∘ (s.old k i).groupAct.R.label) := by
  apply h.precompose (fun i => (s.old k i).groupAct.R.label)
  · exact fun i => (s.old k i).groupAct.R.bound
  · exact fun _ _ t => t
  · exact fun i => rfl
  · exact fun i x hx => (s.old k i).groupAct.perR _ hx
  intro i x
  let g := (s.old k i).groupAct
  exact g.rr _

/-- If `f` is localized for the carrier `false` at depth `k`, then the signed sum of its two images
on the carrier `d` is localized for the carrier `d`. The images are compositions with
`State.imageLabel`, without the translation to the point `(1,1)`, and the signs are those of
`State.signedSum`. -/
lemma signedWeighted (d : Bool) (h : Phase.Weighted (s.centerMain k) (s.centerKeep k) f) :
    Phase.Weighted (s.bandCover k d) (s.bandKeep k d) (fun i =>
      if d then f i ∘ (s.old k i).imageLabel d true - f i ∘ (s.old k i).imageLabel d false
      else f i ∘ (s.old k i).imageLabel d false - f i ∘ (s.old k i).imageLabel d true) := by
  cases d
  · exact h.sub (centralWeighted h)
  apply ((otherWeighted (centralWeighted h)).sub (otherWeighted h)).congr
  filter_upwards with i
  let g := (s.old k i).groupAct
  funext x
  change f i (g.R.label (g.S.label (g.R.label x))) - f i (g.R.label x) =
    f i (g.S.label x) - f i (g.R.label x)
  erw [g.rs,g.rr]

/-- The temperature amplitudes `Insertion.bandHeat` of the carrier `d` for all insertions at depth
`k`, as a scalar family on the deck of the old stages. -/
def packetHeat (s : Start) (k : ℕ) (d : Bool) : (s.pitchDeck k).Fn :=
  fun i => (s.old k i).add.bandHeat d

/-- The amplitude triples `Insertion.bandJet` of the carrier `d` for all insertions at depth `k`, as
a family of scalar triples on the deck of the old stages. -/
def packetJet (s : Start) (k : ℕ) (d : Bool) : (s.pitchDeck k).J1 :=
  fun i => (s.old k i).add.bandJet d

/-- For either carrier at depth `k`, the temperature amplitudes are localized for the cover and the
erasure of that carrier. -/
lemma packetHeatWeighted (s : Start) (k : ℕ) (d : Bool) :
    Phase.Weighted (s.bandCover k d) (s.bandKeep k d) (s.packetHeat k d) := by
  have u := s.centerFrozen k
  obtain ⟨l,m⟩ := s.centerExtend k u.1 u.shift
  exact signedWeighted (s:=s) (k:=k) d ⟨l,m⟩

/-- If the old coefficients at depth `k` are regular (`RegularOld k`), then for either carrier the
three slots of the amplitude triples are localized for the cover and the erasure of that carrier. -/
theorem RegularOld.packetJetWeighted (h : s.RegularOld k) (d : Bool) :
    WJ (s.bandCover k d) (s.bandKeep k d) (s.packetJet k d) := by
  obtain ⟨l,m⟩ := h.hit
  exact ⟨signedWeighted (s:=s) (k:=k) d ⟨l.a,m.a⟩,
    signedWeighted (s:=s) (k:=k) d ⟨l.b,m.b⟩,
    signedWeighted (s:=s) (k:=k) d ⟨l.c,m.c⟩⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Endpoint Scales

variable {m : Horizon ℕ} {D : Deck m} {S : Cover D} {L : D.Erasure}
    {C : Space D} {c : D.J1} {X : D.J2} {J : D.J4} {G : D.F4} {n : ℕ → Plane}

/-- If the scalar triple `c` has localized slots, the vector triple `X` has components in the
multiplier class, and `S` is saturated under `L`, then the Leibniz product of `c` and `X`, that is
the vector `c X` with its first two time derivatives, has localized components. -/
lemma WJ.jetBy (u : WJ S L c) (p : Saturated S L) (h : MB S L X) :
    WB S L (fun i => Fiber.jetBy (c i) (X i)) := by
  have x := u.mul (j:=fun i => parallel (X i)) p ⟨h.a.x,h.b.x,h.c.x⟩
  have y := u.mul (j:=fun i => acrossRow (X i)) p ⟨h.a.y,h.b.y,h.c.y⟩
  exact ⟨⟨x.a,y.a⟩,⟨x.b,y.b⟩,⟨x.c,y.c⟩⟩

/-- Localization of the tones `chord J G n f c`. Assume that `S` is saturated under `L`, that
members of the multiplier version of the class `C` have rapidly small changes under `L` near `S`,
that `J` and `G` have entries in that version of `C`, that the temperature amplitude `f` and the
amplitude triple `c` are localized, and that `‖n i‖` and `1 / (n i · n i)` have rate at most zero.
Then all fields of the tones, including the displacement `c F n^⊥` and the normal coefficient `α`,
are localized. -/
theorem chordWeights {f : D.Fn} (p : Saturated S L)
    (tr : ∀ ⦃g⦄, InSpace C false g → RapidTrace S L g)
    (a : Flow C J) (b : Coef C G) (h : Weighted S L f) (u : WJ S L c)
    (d : Cost m 0 (fun i => ‖n i‖)) (e : Cost m 0 (fun i => (pair (n i) (n i))⁻¹)) :
    ToneWeights S L (fun i => chord (J i) (G i) (n i) (f i) (c i)) := by
  have v {x : D.F2} (r : Part C false x) : M2 S L x :=
    ⟨⟨r.x.order,tr r.x⟩,⟨r.y.order,tr r.y⟩⟩
  have j := a.branchVector (n:=n) d
  have z : MB S L (fun i => branch (J i) (n i)) := ⟨v j.a,v j.b,v j.c⟩
  exact ToneWeights.of_chord (J:=J) (G:=G) (n:=n) p ⟨v a.a.x,v a.a.y⟩
    ⟨v b.x,v b.y⟩ h u (u.jetBy p z) d e

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Filter Phase Scales Endpoint

variable {s : Start} {k : ℕ}

/-- The deformation gradients `1 + DX` of the old stages at depth `k`, with their first two time
derivatives, on the full time intervals `[0, (s.old k i).endTime]`. -/
def oldJac (s : Start) (k : ℕ) := s.jac k (s.pitchTimes k) (s.pitchEnd k)

/-- The derivative matrices of the net acceleration, acceleration minus buoyancy, of the old stages
at depth `k`, on the full time intervals `[0, (s.old k i).endTime]`. This is the matrix coefficient
`C` of the Jacobi operator. -/
def oldForce (s : Start) (k : ℕ) := s.stressCut k (s.pitchTimes k) (s.pitchEnd k)

/-- The tone of the carrier `d` for the insertion at depth `k` and index `i`, with temperature
amplitude `packetHeat`, amplitude triple `packetJet` and the displacement and normal coefficient
determined by the old coefficients. It describes both images on the carrier at once. -/
def jointTone (s : Start) (k : ℕ) (d : Bool) (i : ℕ) :=
  chord (s.oldJac k i) (s.oldForce k i) (s.dirOn k d i) (s.packetHeat k d i) (s.packetJet k d i)

/-- If the old coefficients at depth `k` are regular (`RegularOld k`), then for either carrier all
fields of the tones `jointTone` are localized for the cover and the erasure of that carrier. -/
lemma RegularOld.jointTone (h : s.RegularOld k) (d : Bool) :
    ToneWeights (s.bandCover k d) (s.bandKeep k d) (s.jointTone k d) := by
  obtain ⟨u,r,_⟩ := h (s.pitchTimes k) (s.pitchEnd k) (fun i => (s.before (i+1) (i+1+k)).le)
  have j := (s.weights k (s.pitchTimes k) (s.pitchEnd k)).traced (s.pitchTimes k) k
  refine chordWeights (n:=s.dirOn k d) (s.bandSaturation k d) ?_ u r
    (s.packetHeatWeighted k d) (h.packetJetWeighted d) (s.directionOn k d) (s.rayBound k d)
  intro g b
  cases d
  · exact (j b).1
  exact (j b).2

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Filter Set Phase Phase.PatchAngle Scales Endpoint

variable {s : Start} {a : State s} (z : Insertion a)

/-- The profile `ψ` of the insertion is invariant under translation by every old label and by every
integer in the new angle. Thus it depends on the angle and time only, and has period one in the
angle. -/
lemma Insertion.everyPeriod : RecursAll z.ψ := by
  rw [z.profile]
  exact (Bump.ringlet_repeat.scale _).prim

/-- The number `-(n₁ + n₂)/μ`, the negative of the phase of the point `(1,1)` for the direction `n`
and the wavelength `μ` of the next wave of the stage. -/
def State.offsetPhase (a : State s) := -((a.wave⁻¹ • carrier a.dir) core)

/-- For a field `u` that is invariant under all old labels and integer translations of the angle,
`chooseAngle d u` is the function `PatchAngle.joined` without sign change: `u (0, r + c)` where the
first physical coordinate is positive and `u (0, -r + c)` elsewhere, with `c` the phase
`offsetPhase`. In particular it does not depend on `d`. -/
lemma State.chooseAngle_eq (d : Bool) {u : Field (a.P × ℝ) a.endTime} (h : RecursAll u) :
    a.chooseAngle d u = joined a.π false a.offsetPhase u := by
  funext p
  unfold chooseAngle joined
  split
  · exact changeLabel h _ _
  exact changeLabel h _ _

/-- For a field `u` that is invariant under all old labels and integer translations of the angle,
`chooseSlope d u` is the function `PatchAngle.joined` with sign change: `u (0, r + c)` where the
first physical coordinate is positive and `-u (0, -r + c)` elsewhere, with `c` the phase
`offsetPhase`. In particular it does not depend on `d`. -/
lemma State.chooseSlope_eq (d : Bool) {u : Field (a.P × ℝ) a.endTime} (h : RecursAll u) :
    a.chooseSlope d u = joined a.π true a.offsetPhase u := by
  funext p
  unfold chooseSlope joined
  split
  · exact changeLabel h _ _
  exact congrArg Neg.neg (changeLabel h _ _)

namespace Start

variable (s : Start) (k : ℕ) (d : Bool) (φ : ℕ → Hom Plane ℝ)
  {f : (s.pitchDeck k).Fn}

/-- Let `f` be localized for the carrier `d` at depth `k`, and let the fields `u i` be invariant
under all old labels and integer translations of the angle and have Gevrey bounds with the radius of
the stage and the constant `Scales.scale 9` of its index. Then the product of the joined angular
factor built from `u i`, with or without sign change, and the lift of `f` is localized on the deck
with an additional angle of any phase `φ`. -/
lemma angular_mul (h : Phase.Weighted (s.bandCover k d) (s.bandKeep k d) f)
    (u : ∀ i, Field ((s.old k i).P × ℝ) (s.old k i).endTime)
    (b : ∀ i, Bound (s.old k i).radius (Scales.scale 9 (s.old k i).i) (u i))
    (a : ∀ i, RecursAll (u i)) (flip : Bool) :
    Phase.Weighted ((s.bandCover k d).push φ) (keepActive (s.bandKeep k d) φ)
      (fun i => joined (P:=(s.old k i).P) (T:=(s.old k i).endTime) (s.old k i).π flip
        (s.old k i).offsetPhase (u i) * up
          (show Field (s.old k i).P (s.old k i).endTime from f i)) :=
  (h.up φ).joined (fun i p e => (s.bandInside k d i p e).2) (s.bandPhysical k d)
    (s.pitchRadius k) ((s.oldLevel k 9 1).up (by decide : 9<19)) b a flip
    (fun i => (s.old k i).offsetPhase)

/-- If `f` is localized for the carrier `d` at depth `k`, then the product of the slope `bandSlope
d` with the lift of `f` is localized on the deck with an additional angle of any phase `φ`. -/
lemma bandSlope_mul (h : Phase.Weighted (s.bandCover k d) (s.bandKeep k d) f) :
    Phase.Weighted ((s.bandCover k d).push φ) (keepActive (s.bandKeep k d) φ)
      (fun i => (s.old k i).add.bandSlope d *
        up (show Field (s.old k i).P (s.old k i).endTime from f i)) := by
  apply (s.angular_mul k d φ h (fun i => dz (s.old k i).add.ψ)
    (fun i => (s.old k i).add.sh.ing.profile.slope)
    (fun i => (s.old k i).add.everyPeriod.col _) true).congr
  filter_upwards with i
  rw [Insertion.bandSlope,
    State.chooseSlope_eq (u:=dz (s.old k i).add.ψ) d ((s.old k i).add.everyPeriod.col _)]

end Start

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Filter Phase Phase.PatchAngle Scales Endpoint

variable (s : Start) (k : ℕ) (d : Bool) (φ : ℕ → Hom Plane ℝ)

/-- Let the fields `u i` be invariant under all old labels and integer translations of the angle,
with Gevrey bounds of the radius of the stage and the constant `Scales.scale 9` of its index. Then
multiplication by the joined angular factor built from `u i`, with or without sign change, preserves
the localized class of the carrier `d` on the deck with an additional angle of any phase `φ`. Unlike
in `angular_mul`, the localized field may itself depend on the new angle. -/
lemma angleActs (u : ∀ i, Field ((s.old k i).P × ℝ) (s.old k i).endTime)
    (b : ∀ i, Bound (s.old k i).radius (Scales.scale 9 (s.old k i).i) (u i))
    (a : ∀ i, RecursAll (u i)) (flip : Bool) :
    AngleActs (s.bandCover k d) (s.bandKeep k d) φ
      (fun i => joined (P:=(s.old k i).P) (T:=(s.old k i).endTime) (s.old k i).π flip
        (s.old k i).offsetPhase (u i)) := by
  intro g h
  exact h.joined (fun i p e => (s.bandInside k d i p e).2) (s.bandPhysical k d)
    (s.pitchRadius k) ((s.oldLevel k 9 1).up (by decide : 9<19)) b a flip
    (fun i => (s.old k i).offsetPhase)

/-- Multiplication by the profiles `bandProfile d` of the insertions at depth `k` preserves the
localized class of the carrier `d` on the deck with an additional angle of any phase `φ`. -/
lemma profileActs : AngleActs (s.bandCover k d) (s.bandKeep k d) φ
    (fun i => (s.old k i).add.bandProfile d) := by
  intro g h
  apply (s.angleActs k d φ (fun i => (s.old k i).add.ψ)
    (fun i => (s.old k i).add.sh.ing.profile.shape)
    (fun i => (s.old k i).add.everyPeriod) false h).congr
  filter_upwards with i
  change _ = (s.old k i).add.bandProfile d *
    (show Field ((s.old k i).P × ℝ) (s.old k i).endTime from g i)
  rw [Insertion.bandProfile,State.chooseAngle_eq d (s.old k i).add.everyPeriod]
  rfl

/-- Multiplication by the primitives `bandPrimitive d` of the insertions at depth `k` preserves the
localized class of the carrier `d` on the deck with an additional angle of any phase `φ`. -/
lemma primitiveActs : AngleActs (s.bandCover k d) (s.bandKeep k d) φ
    (fun i => (s.old k i).add.bandPrimitive d) := by
  have a (i : ℕ) : RecursAll (s.old k i).add.Ψ := by
    rw [(s.old k i).add.primitive]
    exact (s.old k i).add.everyPeriod.prim
  intro g h
  apply (s.angleActs k d φ (fun i => (s.old k i).add.Ψ)
    (fun i => (s.old k i).add.sh.ing.profile.integral) a true h).congr
  filter_upwards with i
  change _ = (s.old k i).add.bandPrimitive d *
    (show Field ((s.old k i).P × ℝ) (s.old k i).endTime from g i)
  rw [Insertion.bandPrimitive,State.chooseSlope_eq d (a i)]
  rfl

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Filter Phase Scales Endpoint

variable {s : Start} {k m : ℕ} {V : ℕ → ℝ} (hv : ∀ i, 0 < V i)
    (v : ∀ i, V i ≤ (s.old m i).endTime) (b : k ≤ m)

/-- The choice of the shorter time intervals `[0, V i]` on the deck at depth `k`, for positive times
`V i` that are at most the end times of the stages at some depth `m ≥ k`. -/
def bandPrefix (v : ∀ i, V i ≤ (s.old m i).endTime) (b : k ≤ m) :
    Prefix (s.pitchDeck k) := ⟨V,hv,atEarlier v b⟩

/-- Restriction from the full time intervals at depth `k` to `[0, V i]` relates the cover of the
carrier `d` to the cover `groupCover` built from the weights at depth `m ≥ k`: each support is
contained in the corresponding new one, and the time weight restricted to `[0, V i]` is the new time
weight. -/
lemma bandTrimmed (d : Bool) :
    Trimmed (bandPrefix hv v b) (s.bandCover k d) (groupCover (s.weights m hv v) k hv d) := by
  constructor
  · intro i
    cases d <;> exact fun _ h => h
  intro i
  have u : trimClock (atEarlier v b i)
      ((s.weights k (s.pitchTimes k) (s.pitchEnd k)).clock k i) =
      (s.weights m hv v).clock k i := by
    rw [s.weights_eq k (s.pitchTimes k) (s.pitchEnd k) k le_rfl,
      s.weights_eq m hv v k b]
    exact (s.old k i).add.weight_cut _ _ _ _
  cases d <;> exact u

/-- If `f` is localized for the carrier `d` at depth `k` on the full time intervals, then its
restriction to `[0, V i]` is localized for the cover and the erasure of that carrier on the shorter
intervals, where `V i` is positive and at most the end time at a depth `m ≥ k`. -/
lemma bandCut (d : Bool) {f : (s.pitchDeck k).Fn}
    (h : Phase.Weighted (s.bandCover k d) (s.bandKeep k d) f) :
    Phase.Weighted (groupCover (s.weights m hv v) k hv d) (groupKeep (s.weights m hv v) k hv d)
      (fun i => Fiber.cut (atEarlier v b i) (f i)) := by
  cases d
  · exact h.cut (bandTrimmed hv v b false)
  exact h.cut (bandTrimmed hv v b true)

/-- The statement of `bandCut` on the deck with an additional angle of phase `φ`: the restriction to
`[0, V i]` of a family localized for the carrier `d` with this angle retained is again localized. -/
lemma bandCut_up (d : Bool) {φ : ℕ → Hom Plane ℝ} {f : ((s.pitchDeck k).push φ).Fn}
    (h : Phase.Weighted ((s.bandCover k d).push φ) (keepActive (s.bandKeep k d) φ) f) :
    Phase.Weighted ((groupCover (s.weights m hv v) k hv d).push φ)
      (keepActive (groupKeep (s.weights m hv v) k hv d) φ)
      (fun i => Fiber.cut (atEarlier v b i) (f i)) := by
  cases d
  · exact h.cut ((bandTrimmed hv v b false).push φ)
  exact h.cut ((bandTrimmed hv v b true).push φ)

/-- Every member, in either version, of the class of old coefficients at depth `k` has a rapidly
small change under the erasure of the carrier `d` near the support of that carrier. -/
lemma groupTrace (w : Envelopes s V) (k : ℕ) (d : Bool) {η : Bool} {f : (s.atDepth k hv).Fn}
    (h : InSpace (w.coefficients hv k) η f) :
    RapidTrace (groupCover w k hv d) (groupKeep w k hv d) f := by
  cases d
  · exact (w.traced hv k h).1
  exact (w.traced hv k h).2

include b in
/-- For positive terminal times `V i` that are at most the end times at a depth `m ≥ k`, every
scalar family that is localized for the carrier `d` at depth `k` belongs to the energy version of
the class of old coefficients at depth `k`. -/
lemma groupAbsorb (d : Bool) {f : (s.atDepth k hv).Fn}
    (h : Phase.Weighted (groupCover (s.weights m hv v) k hv d)
      (groupKeep (s.weights m hv v) k hv d) f) :
    InSpace ((s.weights m hv v).coefficients hv k) true f := by
  cases k with
  | zero => exact h.loc.energy
  | succ j =>
    cases d
    · exact s.absorb_left m hv v hv (fun _ => le_rfl) j b h.loc h.trace
    exact s.absorb_right m hv v hv (fun _ => le_rfl) j b h.loc h.trace

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Filter Phase Scales Endpoint

variable {s : Start} {k m : ℕ} {V : ℕ → ℝ} (hv : ∀ i, 0 < V i)
    (v : ∀ i, V i ≤ (s.old m i).endTime) (e : ∀ i, s.stamp (i+1) ≤ V i)
    (b : k ≤ m)

/-- The carrier `d` of the insertions at depth `k` on the time intervals `[0, V i]`, as a `RaySide`:
the restrictions in time of the amplitude `bandJet`, the displacement `bandBody`, the net
acceleration `bandNet` and the slope `bandSlope`, with the coefficients `pitchFamily` of the scalar
equation computed on `[0, V i]`. The covectors are the directions of the carrier and the wavelength
parameter is that of the insertion. -/
def rayAt (s : Start) (k : ℕ) (hv : ∀ i, 0 < V i) (l : ∀ i, V i ≤ (s.old k i).endTime)
    (d : Bool) : RaySide (s.atDepth k hv) (s.dirOn k d) (s.rayWave k) where
  c i := cutJ (l i) ((s.old k i).add.bandJet d)
  Y i := cutB (l i) ((s.old k i).add.bandBody d)
  y i := cutV (l i) ((s.old k i).add.bandNet d)
  a := s.pitchFamily k hv l d
  z i := Fiber.cut (l i) ((s.old k i).add.bandSlope d)

/-- The carrier `rayAt` satisfies the pointwise relations `RaySide.Valid.point` for every index `i`,
not only eventually: nonzero direction and wavelength, the relation between the scales, the
algebraic relations `Split.Leading`, the time derivatives of the amplitude, a time-independent slope
that is continuous on angular fibers with mean zero, and a support whose physical projection lies in
the open ball of radius 2. The terminal times are positive and at most the end times at a depth `m ≥
k`. -/
lemma rayPoint (d : Bool) (i : ℕ) :
    let p := s.rayAt k hv (atEarlier v b) d
    let S := groupCover (s.weights m hv v) k hv d
    let a := s.old k i
    a.rayDir d ≠ 0 ∧ a.wave ≠ 0 ∧ s.factor k i * s.raySlow k i = a.wave ∧
    Split.Leading (s.jac k hv (atEarlier v b) i) (s.stressCut k hv (atEarlier v b) i)
      (a.rayDir d) (p.c i) (p.Y i) (p.y i) (p.a i) ∧ Varies (hv i) (p.c i) ∧
    Step (hv i) (p.z i) 0 ∧ (∀ x, Continuous (fun t : ℝ => p.z i (x,t))) ∧
    mean (p.z i) = 0 ∧ ∀ x ∈ S.set i, ‖a.π x‖ < 2 := by
  intro p S a
  let l := atEarlier v b i
  let z := a.add
  refine ⟨a.rayNonzero d,(level_pos _ _ _).ne',s.rayRatio k i,z.cutLeading d (hv i) l,
    (z.bandVaries d).cut (hv i) l,(z.bandSteady d).cut (hv i) l,?_,z.cutMean d l,?_⟩
  · exact fun x => (cutLine (E':=ℝ) l).continuous.comp (z.bandContinuous d x)
  have j : S.set i = (s.bandCover k d).set i := by cases d <;> rfl
  rw [j]
  exact fun x hx => (s.bandInside k d i x hx).1

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Filter Phase Scales Endpoint

variable {s : Start} {k m : ℕ} {V : ℕ → ℝ} (hv : ∀ i, 0 < V i)
    (v : ∀ i, V i ≤ (s.old m i).endTime) (e : ∀ i, s.stamp (i+1) ≤ V i)
    (b : k ≤ m)

include e in
/-- The carriers of the actual insertions satisfy all hypotheses of the transverse correction.
Assume that the old coefficients and the old projected inverse at depth `k` are regular (`RegularOld
k`), let `k ≤ m`, and let `V i` be positive terminal times with `s.stamp (i+1) ≤ V i ≤ (s.old m
i).endTime`. Then for either `d` the carrier `rayAt` on `[0, V i]` satisfies `RaySide.Valid`, with
the class, cover, erasure and coefficients of depth `k` on these intervals, the slow normalization
`s.raySlow k` and the small ratio `s.factor k`. -/
theorem RegularOld.bandValid (h : s.RegularOld k) (d : Bool) :
    let w := s.weights m hv v
    let p := s.rayAt k hv (atEarlier v b) d
    p.Valid (w.coefficients hv k) (groupCover w k hv d) (groupKeep w k hv d)
      (s.jac k hv (atEarlier v b)) (s.stressCut k hv (atEarlier v b)) (s.raySlow k)
      (s.factor k) := by
  intro w p
  let S := groupCover w k hv d
  let L := groupKeep w k hv d
  let φ := s.angle k d
  obtain ⟨j,g,_⟩ := h.changeEnd hv v e b
  obtain ⟨r,t⟩ := h.packetModes hv v e b d
  have u := h.jointTone d
  have i {f : (s.pitchDeck k).Fn} (l : Phase.Weighted (s.bandCover k d) (s.bandKeep k d) f) :
      Local S (fun n => Fiber.cut (atEarlier v b n) (f n)) := (bandCut hv v b d l).loc
  have a {f : (s.pitchDeck k).Fn} (l : Phase.Weighted (s.bandCover k d) (s.bandKeep k d) f) :
      Phase.Weighted (S.push φ) (keepActive L φ) (p.z * raiseFn (D:=s.atDepth k hv) φ (fun n =>
        Fiber.cut (atEarlier v b n) (f n))) :=
    bandCut_up hv v b d (φ:=φ) (s.bandSlope_mul k d φ l)
  exact ⟨groupSaturation hv w k d,fun _ l => groupAbsorb hv v b d l,
    fun _ _ l => groupTrace hv w k d l,r,t,j,g,s.directionOn k d,s.rayBound k d,
    s.slowBound k,s.angleBound k d,⟨i u.c.a,i u.c.b,i u.c.c⟩,
    ⟨⟨i u.y.a.x,i u.y.a.y⟩,⟨i u.y.b.x,i u.y.b.y⟩,⟨i u.y.c.x,i u.y.c.y⟩⟩,
    ⟨i u.net.x,i u.net.y⟩,⟨a u.c.a,a u.c.b,a u.c.c⟩,
    ⟨⟨a u.y.a.x,a u.y.a.y⟩,⟨a u.y.b.x,a u.y.b.y⟩,⟨a u.y.c.x,a u.y.c.y⟩⟩,
    ⟨a u.net.x,a u.net.y⟩,Eventually.of_forall (rayPoint hv v b d)⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Filter Phase Scales Endpoint

variable {s : Start} {k m : ℕ} {V : ℕ → ℝ} (hv : ∀ i, 0 < V i)
    (v : ∀ i, V i ≤ (s.old m i).endTime) (e : ∀ i, s.stamp (i+1) ≤ V i)
    (b : k ≤ m)

/-- The principal operator on the two new angles at depth `k`, built on the time intervals `[0, V
i]` from the two carriers `rayAt`, the old coefficients and the class at depth `k`. The terminal
times are positive and at most the end times at a depth `m ≥ k`; the result is a `Coupling` on the
deck of depth `k + 1`. -/
def onWindow : Coupling (s.atDepth (k+1) hv) :=
  let w := s.weights m hv v
  let p := s.rayAt k hv (atEarlier v b)
  (p false).coupled (p true) (w.coefficients hv k) (w.saturation hv k).1 (w.saturation hv k).2
    (s.jac k hv (atEarlier v b)) (s.stressCut k hv (atEarlier v b)) (s.factor k)

/-- The principal operator of the insertions at depth `k` on the full time intervals `[0, (s.old k
i).endTime]`: the operator `onWindow` with these terminal times. In `Start.singleStep` it is the
coupling whose existence the induction step requires. -/
def stagePair (s : Start) (k : ℕ) : Coupling (s.stages k) :=
  onWindow (s.pitchTimes k) (s.pitchEnd k) (Nat.le_refl k)

/-- The normalization factor `(δ μ)⁻¹` of `stagePair`, multiplied by the square of the wavelength
`δ`, equals the slow normalization `s.raySlow k i`. This is the relation `scale * δ ^ 2 = d`
required in `SignalWeights.residuals`. -/
lemma stagePairScale (s : Start) (k i : ℕ) :
    (s.stagePair k).amp i * (s.rayWave k i)^2 = s.raySlow k i := by
  change (s.rayWave k i * s.factor k i)⁻¹ * _ = _
  have h : s.rayWave k i ^ 2 = (s.rayWave k i * s.factor k i) * s.raySlow k i := by
    rw [mul_assoc,s.rayRatio,pow_two]
  rw [h,inv_mul_cancel_left₀ (mul_pos (show 0 < s.rayWave k i from level_pos _ _ _)
    (s.factor_pos k i)).ne']

/-- The starting time `s.stamp (i+1)` is at most the end time of the stage at depth `k` and index
`i`, so the full time intervals are admissible in `RegularOld`. -/
abbrev firstLower (s : Start) (k : ℕ) (i : ℕ) : s.stamp (i+1) ≤ (s.old k i).endTime :=
  (s.before (i+1) (i+1+k)).le

/-- If `RegularOld k` holds, then either carrier of the insertions at depth `k`, on the full time
intervals, satisfies `RaySide.Valid`. This is the case `m = k` of `RegularOld.bandValid` with the
end times of the stages as terminal times. -/
lemma RegularOld.rayReady (h : s.RegularOld k) (d : Bool) :
    let p := s.rayAt k (s.pitchTimes k) (s.pitchEnd k) d
    p.Valid (s.oldSpace k (s.pitchTimes k) (s.pitchEnd k)) (s.bandCover k d) (s.bandKeep k d)
      (s.oldJac k) (s.oldForce k) (s.raySlow k) (s.factor k) :=
  h.bandValid (s.pitchTimes k) (s.pitchEnd k) (s.firstLower k) (Nat.le_refl k) d

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Filter Phase Scales Endpoint

variable {s : Start} {k : ℕ} {T : ℕ → ℝ} (ht : ∀ i, 0 < T i)
    (v : ∀ i, T i ≤ (s.old (k+1) i).endTime) (e : ∀ i, s.stamp (i+1) ≤ T i)

/-- The class of old coefficients at depth `k` on the full time intervals `[0, (s.old k
i).endTime]`. -/
abbrev parentSpace (s : Start) (k : ℕ) := s.oldSpace k (s.pitchTimes k) (s.pitchEnd k)

/-- The supports of the two carriers at depth `k` are eventually disjoint. In fact they are disjoint
for every index. -/
lemma disjointBands (s : Start) (k : ℕ) :
    ∀ᶠ i in s.horizon.along, Disjoint ((s.bandCover k false).set i) ((s.bandCover k true).set i) :=
  Eventually.of_forall (s.pitchBands k).disjoint

/-- If `RegularOld k` holds, then the entries of the leading triple and of the leading matrix of
`stagePair k` belong to the multiplier version of its class on both new angles. -/
lemma RegularOld.principal (h : s.RegularOld k) :
    let p := s.stagePair k
    Flow p.next p.leading ∧ Coef p.next p.stress :=
  RaySide.principal (h.rayReady false) (h.rayReady true) (s.disjointBands k)

/-- If `RegularOld k` holds, then every vector load with both components in the separated class at
depth `k` is `Repairable` for the operator `stagePair k`, on the full time intervals. -/
lemma RegularOld.repair (h : s.RegularOld k) :
    ∀ ⦃x⦄, Two (s.Separated k) x → (s.stagePair k).Repairable x :=
  RaySide.repair (h.rayReady false) (h.rayReady true) (s.disjointBands k)
    (h (s.pitchTimes k) (s.pitchEnd k) (s.firstLower k)).2.2

/-- Restricting the operator `stagePair k` to the time intervals `[0, T i]`, for positive `T i` at
most the end times at depth `k + 1`, gives the operator `onWindow` built directly from the data
restricted to `[0, T i]`. -/
lemma stagePairTrim :
    s.shortened k ht v (s.stagePair k) = onWindow ht v (Nat.le_succ k) := by
  let l := atEarlier v (Nat.le_succ k)
  have j : s.jac k ht l = fun i => cutT (l i) (s.oldJac k i) := by
    funext i
    exact cut_frames (s.old k i).original.energy.nice _ _
  have g : s.stressCut k ht l = fun i => cutM (l i) (s.oldForce k i) := by
    funext i
    exact cut_net (s.old k i).original.energy.nice (s.old k i).original.heat.smooth _ _
  conv =>
    rhs
    unfold onWindow
    rw [j,g]
  rfl

include e in
/-- Solvability at a shorter terminal time. Let `RegularOld k` hold and let `T i` be positive times
with `s.stamp (i+1) ≤ T i ≤ (s.old (k+1) i).endTime`. Then every vector load on `[0, T i]` with both
components in the class `s.loads k` is `Repairable` for the restriction of `stagePair k` to these
intervals. The endpoint condition is imposed at `T i`: the problem is solved anew with the operator
`onWindow`, and the solution on the full interval is not restricted. -/
theorem RegularOld.repairShort (h : s.RegularOld k) :
    ∀ ⦃x⦄, Two (s.loads k ht v) x → (s.shortened k ht v (s.stagePair k)).Repairable x := by
  rw [stagePairTrim ht v]
  let d := (s.weights (k+1) ht v).branches ht k
  exact RaySide.repair (h.bandValid ht v e (Nat.le_succ k) false)
    (h.bandValid ht v e (Nat.le_succ k) true)
    (Eventually.of_forall d.disjoint) (h.changeEnd ht v e (Nat.le_succ k)).2.2

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start
