/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Quadrants

/-!
# Insertion of a packet at the material core

One stage of the construction inserts a wave packet at the material core `(1, 1)` together with its
images under the reflections `R(x, y) = (x, -y)` and `S(x, y) = (-x, y)` and their product. The
stage adds two phase coordinates, one for the carrier `n` and one for the reflected carrier `R n`.
The packet is built after translating the label `ι (1, 1)` to the origin, placed on the first phase
by `firstPacket`, and translated back by `moved`. `Raw.Ready.shifted` shows that translation changes
no radius and no constant. `insertAtOn` gives, for a cutoff set whose physical projection has
maximum norm at most `1/4` (`NearCore`), the corrected exact solution with its reflection symmetry
and with the information on labels far from the core carried along. `TrackSize.fourBudget`
proves the two smallness conditions of the Newton scheme at late scales for the defect of four
packets and the constant `4K`. `seed` carries out the first insertion, into the fluid at rest, at
arbitrarily late scales.
-/

namespace BoussinesqWholePlane.Fiber.Scales.TrackSize

noncomputable section

open Filter Growth CompactRepair.Paired

variable {α : Type*} {m : Horizon α} {c : ℝ}
    {r B K : α → ℝ} {d : α → ℕ} (s : TrackSize m r B K d)

include s

/-- Smallness of the fourfold defect at late scales. Under `TrackSize m r B K d` and for `c ≥ 1`,
eventually along the horizon `m` the two conditions `Paired.Budget` hold at radius `r/2` with
constant `4K` (written `2 (2 K)`), derivative scale `outgoing c`, rate `tolerance` and `d + 2`
angles, for a defect equal to four times the defect `Signal.load r (incoming c) B (wavelength c)` of
one packet. These are the conditions `stride · outlay · e ≤ ε` and `2 · outlay · e ≤ margin (4K)`
under which the Newton scheme for the four packets starts. -/
theorem fourBudget (hc : 1 ≤ c) : ∀ᶠ x in m.along,
    CompactRepair.Paired.Budget (r x / 2) (2*(2*K x)) (outgoing c (m.idx x))
      ((Signal.load (r x) (incoming c (m.idx x)) (B x) (wavelength c (m.idx x)) +
       Signal.load (r x) (incoming c (m.idx x)) (B x) (wavelength c (m.idx x))) +
       (Signal.load (r x) (incoming c (m.idx x)) (B x) (wavelength c (m.idx x)) +
       Signal.load (r x) (incoming c (m.idx x)) (B x) (wavelength c (m.idx x))))
      (tolerance (m.idx x)) (d x + 2) := by
  have cap := (num m 18 2).mul ((num m 18 2).mul s.cap')
  have l := (s.load c).plus (s.load c)
  have j := (((s.radius.halfInv.outlayG cap (by decide : 18<19) (s.count.add 2)
    (grow m 19 (c+1/100)) (by linarith))).times (l.plus l)).weaken
      (show c+1/100+(-c-18/100) ≤ -17/100 by linarith)
  have u : ∀ᶠ x in m.along, 0 < margin (2*(2*K x)) := by
    filter_upwards [s.cap_pos] with x h
    unfold margin
    positivity
  have z := ((num _ _ 2).mul_left j).compare (cap.up (by decide : 18<19)).marginInv
    (by norm_num) u
  have v := ((strideG m (by decide : 0<19) (d:=fun x => d x+2)
    (s.count.add 2)).mul_left j).upper (by norm_num : (-17:ℝ)/100 < -1/10)
  filter_upwards [v,z] with x a b
  rw [← mul_assoc] at a
  exact ⟨a,b⟩

end

end BoussinesqWholePlane.Fiber.Scales.TrackSize

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Signal Set

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {π : Hom P Plane} {Γ A : Set P} {g : Actions ι Γ π}
    {T r K M L R δ ε b : ℝ} {ht : 0<T} {d : ℕ}
    {θ : Field P T} {X : Body P T} {n : Plane} {σ : Signal P T} {ρ : Clock T}

/-- The fluid at rest on the plane, with zero temperature and zero displacement on `[0,T]`, is
invariant under both reflections in the sense of `Reflections`, for the action `Actions.base`. -/
lemma reflectedRest (T : ℝ) :
    Reflections Actions.base (0 : Field Plane T) 0 := by
  refine ⟨?_,?_,Actions.base.R.body_zero,Actions.base.S.body_zero,fun _ _ => rfl⟩
  · exact smul_zero (Mirror.sy .R)
  · exact smul_zero (Mirror.sy .S)

/-- If `(θ, X)` is invariant under the reflections `g`, then its lift to `(P × ℝ) × ℝ`, constant in
both new angles, is invariant under the extended reflections `g.extend n δ`, for every covector `n`
and every real `δ`. The vanishing of the temperature over the vertical axis is part of the
statement. -/
lemma Reflections.extend (h : Reflections g θ X) (n : Plane) (δ : ℝ) :
    Reflections (g.extend n δ) (up (up θ)) (upB (upB X)) :=
  ⟨congrArg (fun f => up (up f)) h.tempR,congrArg (fun f => up (up f)) h.tempS,
    congrArg (fun Y => upB (upB Y)) h.bodyR,congrArg (fun Y => upB (upB Y)) h.bodyS,
    fun p i => h.axis p.1.1 i⟩

/-- The trial with a single wave `σ` on the label space `(P × ℝ) × ℝ` with two new angles. The wave
oscillates in the first new angle, whose covector is `n`, and all four parts are constant in the
second new angle, whose covector is the reflected `R n`. The parts are the temperature `σ.temp θ δ`,
the displacement triple `σ.path X δ`, the flux of the area defect `σ.defect ι δ` and the momentum
error `σ.error ι δ`, pulled back by the projection `leftDrop` that forgets the second angle. -/
def firstPacket (ι : Hom Plane P) (Γ : Set P) (n : Plane) (δ : ℝ)
    (θ : Field P T) (X : Body P T) (σ : Signal P T) : Raw ((P × ℝ) × ℝ) T :=
  let l := leftDrop ι Γ n (Mirror.map .R n) δ
  ⟨σ.temp θ δ ∘ l.f,l.body (σ.path X δ),l.body (σ.defect ι δ),l.vec (σ.error ι δ)⟩

/-- Four times `e`, written `e + e + (e + e)`: the defect bound after two successive doublings of a
trial with defect `e`. -/
abbrev fourCost (e : ℝ) := e+e+(e+e)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Raw

noncomputable section

open Endpoint Set Filter Topology

open scoped RealInnerProductSpace

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {Γ A : Set P} {T r K e b : ℝ} {ht : 0<T}
    {θ f : Field P T} {X U : Body P T} {E : Vec P T}
    {F : Mat P T} {d : Raw P T}

/-- Translation of a trial by `p` in the label space: all four parts of `d` (temperature,
displacement triple, flux and momentum error) are evaluated at `q + p` instead of `q`. -/
def shift (p : P) (d : Raw P T) : Raw P T :=
  ⟨offset p d.heat,on3 (slide p) d.path,on3 (slide p) d.flux,slide p d.err⟩

/-- A multiplier bound `Mult ι r b f` is preserved, with the same radius and constant, when `f` is
translated by any `p` in the labels. -/
lemma shiftMult (a : Mult ι r b f) (p : P) : Mult ι r b (offset p f) := by
  obtain ⟨v,h⟩ := a.path
  refine ⟨a.sup.offset p,offset p v,?_⟩
  intro q t z
  unfold offset
  rw [add_right_comm q (ι z) p]
  exact h (q+p) t z

/-- The multiplier bounds of the four entries of a matrix field are preserved, with the same radius
and constant, under translation of the labels. -/
lemma shiftMatrix (a : MatrixBound ι r b F) (p : P) : MatrixBound ι r b (slides p F) :=
  ⟨⟨shiftMult a.x.x p,shiftMult a.x.y p⟩,⟨shiftMult a.y.x p,shiftMult a.y.y p⟩⟩

/-- The derivative in a fixed direction `v` commutes with translation of the labels. -/
lemma shiftColumn (p v : P) (f : Field P T) : column v (offset p f) = offset p (column v f) := by
  funext q
  unfold column offset
  rw [fderiv_comp_add_right]

/-- The physical derivative matrix `D ι` commutes with translation of the labels. -/
lemma shiftD (ι : Hom Plane P) (p : P) (x : Vec P T) : D ι (slide p x) = slides p (D ι x) := by
  simp only [slides,slide,D,grad,dx,dy,shiftColumn]

/-- The deformation gradient of a translated displacement is the translated deformation gradient:
`frame ι (slide p x) = slides p (frame ι x)`. -/
lemma shiftFrame (ι : Hom Plane P) (p : P) (x : Vec P T) :
    frame ι (slide p x) = slides p (frame ι x) := by
  rw [frame,shiftD]
  rfl

/-- The base hypotheses `Base ι r K` of the Newton scheme hold for the translated pair `(θ, X)` with
the same radius `r` and constant `K`. -/
lemma shiftBase (a : Base ι r K θ X) (p : P) : Base ι r K (offset p θ) (on3 (slide p) X) := by
  have g : frame ι (on3 (slide p) X).1 = slides p (frame ι X.1) := shiftFrame ι p X.1
  have c : D ι (net (offset p θ) (on3 (slide p) X)) = slides p (D ι (net θ X)) :=
    shiftD ι p (net θ X)
  refine ⟨a.time,a.one,a.span,a.inv,?_,?_,?_,?_⟩
  · have j : frames ι (on3 (slide p) X) =
        (slides p (frame ι X.1),slides p (D ι X.2.1),slides p (D ι X.2.2)) :=
      Prod.ext g (Prod.ext (shiftD ι p X.2.1) (shiftD ι p X.2.2))
    rw [j]
    exact ⟨shiftMatrix a.frame.a p,shiftMatrix a.frame.b p,shiftMatrix a.frame.c p⟩
  · rw [c]
    exact shiftMatrix a.c p
  · intro q t
    rw [g]
    exact a.lower (q+p) t
  · intro q t
    rw [g,c]
    exact a.pressure (q+p) t

omit [NormedSpace ℝ P] in
/-- Every element of `Γ` that is a period of the scalar field `f` is also a period of its translate
by `p`. -/
lemma shiftRepeats (a : Repeats Γ f) (p : P) : Repeats Γ (offset p f) := by
  intro z i q
  unfold offset
  rw [add_right_comm q z p]
  exact a z i (q+p)

omit [NormedSpace ℝ P] in
/-- The periods `Γ` of a vector field are periods of its translate by `p`. -/
lemma shiftPeriods (a : Periods Γ E) (p : P) : Periods Γ (slide p E) :=
  ⟨shiftRepeats a.x p,shiftRepeats a.y p⟩

omit [NormedSpace ℝ P] in
/-- The periods `Γ` of a triple of vector fields are periods of its translate by `p`. -/
lemma shiftCyclic (a : Cyclic Γ X) (p : P) : Cyclic Γ (on3 (slide p) X) :=
  ⟨shiftPeriods a.a p,shiftPeriods a.b p,shiftPeriods a.c p⟩

omit [NormedSpace ℝ P] in
/-- If the second and third members of a triple are the successive time derivatives of the first,
the same holds for the triple translated by `p` in the labels. -/
lemma shiftMotion (a : Motion ht X) (p : P) : Motion ht (on3 (slide p) X) :=
  ⟨a.pos.slide p,a.vel.slide p⟩

/-- If `(θ, X)` with flux `U` and momentum error `E` is a `Trial` for `ι` and the periods `Γ`, then
so is the family of fields translated by `p`. In particular the area defect equation and the
momentum equation keep their form. -/
lemma shiftTrial (a : Trial ι Γ ht θ X U E) (p : P) :
    Trial ι Γ ht (offset p θ) (on3 (slide p) X) (on3 (slide p) U) (slide p E) := by
  refine ⟨shiftMotion a.path p,shiftMotion a.fluxPath p,fun q => a.init (q+p),
    fun q => a.fluxInit (q+p),shiftRepeats a.repeatT p,shiftCyclic a.repeatX p,
    shiftCyclic a.repeatU p,shiftPeriods a.repeatE p,?_,?_⟩
  · have j : Fiber.div ι (slide p U.1) = offset p (Fiber.div ι U.1) :=
      congrArg (fun B : Mat P T => B.1.1+B.2.2) (shiftD ι p U.1)
    change Fiber.div ι (slide p U.1) = 1 - det (frame ι (slide p X.1))
    rw [j,a.area,shiftFrame]
    rfl
  · change Located ι freeᗮ
      (times (turn (frame ι (slide p X.1))) (slide p (net θ X)) - slide p E)
    rw [shiftFrame]
    exact a.mom.slide p

/-- Energy bounds of a triple of vector fields are preserved, with the same radius and constant,
under translation of the labels. -/
lemma shiftBodyEnergy (a : BodyEnergy ι r b X) (p : P) : BodyEnergy ι r b (on3 (slide p) X) :=
  ⟨a.a.slide p,a.b.slide p,a.c.slide p⟩

/-- The record `Contribution ι Γ ht r K e`, which consists of the base hypotheses, the trial
equations, the defect bound `e` and finite energy bounds, is preserved by translation of the labels
with the same `r`, `K` and `e`. -/
lemma shiftPiece (a : Contribution ι Γ ht r K e θ X U E) (p : P) :
    Contribution ι Γ ht r K e (offset p θ) (on3 (slide p) X) (on3 (slide p) U) (slide p E) :=
  ⟨shiftBase a.base p,shiftTrial a.trial p,
    ⟨shiftBodyEnergy a.errors.flux p,a.errors.mom.slide p⟩,
    ⟨_,shiftBodyEnergy a.energy.choose_spec p⟩,⟨_,a.heat.choose_spec.offset p⟩⟩

/-- Translation of a trial that is ready for gluing. If `d` is `Ready` over the background `(θ, X)`
with radius `r`, constant `K`, defect `e` and active set `A`, then `shift p d` is `Ready` over the
background translated by `p`, with the same `r`, `K` and `e` and with active set `{q | q + p ∈ A}`.
The packet is built near the label `0`, and this lemma is used to move it to the core. -/
theorem Ready.shifted (a : Ready ι Γ ht r K e θ X A d) (p : P) :
    Ready ι Γ ht r K e (offset p θ) (on3 (slide p) X) {q | q+p ∈ A} (shift p d) := by
  refine ⟨shiftPiece a.piece p,?_,fun q => a.frozen (q+p),fun q => a.slope (q+p)⟩
  intro q i
  have h : Tendsto (fun z : P => z+p) (𝓝 q) (𝓝 (q+p)) :=
    (continuous_id.add continuous_const).tendsto q
  exact (a.off (q+p) i).comp_tendsto h

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Raw

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Signal Set

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {π : Hom P Plane} {Γ : Set P} {g : Actions ι Γ π}
    {T r K M L R δ ε b width : ℝ} {ht : 0<T} {d : ℕ}
    {θ : Field P T} {X : Body P T} {n : Plane} {σ : Signal P T} {ρ : Clock T}

/-- The material core `(1, 1)` in the open first quadrant of the physical plane, at which the
packets are centred. -/
def core : Plane := (1,1)

/-- The single packet `σ` moved to the core. The background is translated so that the label `ι (1,
1)` becomes the origin, the packet is added by `firstPacket`, and the result is translated by `-t`,
where `t = pairDeck ι n δ (1, 1)` is the image of the core in the label space with two new angles.
Hence the origin of both phases is moved as well. -/
def moved (ι : Hom Plane P) (Γ : Set P) (n : Plane) (δ : ℝ)
    (θ : Field P T) (X : Body P T) (σ : Signal P T) :=
  Raw.shift (-(Mirror.pairDeck ι n δ core))
    (firstPacket ι Γ n δ (offset (ι core) θ) (on3 (slide (ι core)) X) σ)

variable {S : Set P}

/-- The set `S` of labels projects into the closed square of half-width `1/4` about the origin of
the physical plane: `‖π p‖ ≤ 1/4` for all `p ∈ S`. The set is a cutoff set in labels translated so
that the core `(1, 1)` is the origin. -/
def NearCore (π : Hom P Plane) (S : Set P) : Prop := ∀ p ∈ S, ‖π p‖ ≤ 1/4

/-- If `π` satisfies `Anchor ι Γ π` and `w ≤ 1/4`, then the `w`-neighbourhood of the periods
satisfies `NearCore`. -/
lemma patchNear (a : Anchor ι Γ π) {w : ℝ} (b : w ≤ 1/4) : NearCore π (patchSet Γ w) := by
  rintro p ⟨z,u,v⟩
  have j := π.le_of_opNorm_le a.norm (p-z)
  rw [map_sub,a.zero _ u,sub_zero,one_mul] at j
  exact (j.trans v).trans b

/-- Let `π` satisfy `Anchor ι Γ π` and let `S` satisfy `NearCore π S`. If `p - ι (1, 1) ∈ S`, then
both physical coordinates `π p` are positive and `‖π p‖ < 2`. -/
lemma insideOn (a : Anchor ι Γ π) (w : NearCore π S)
    {p : P} (i : p + -(ι core) ∈ S) :
    0 < (π p).1 ∧ 0 < (π p).2 ∧ ‖π p‖ < 2 := by
  have j := w _ i
  rw [map_add,map_neg,a.right,← sub_eq_add_neg] at j
  have f : |(π p).1 - 1| ≤ 1/4 := (abs_fst _).trans j
  have g : |(π p).2 - 1| ≤ 1/4 := (abs_snd _).trans j
  rw [abs_le] at f g
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff,abs_lt,abs_lt]
  exact ⟨by linarith,by linarith,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

/-- Let `t` be a label in `(P × ℝ) × ℝ` whose component in `P` is `ι (1, 1)`. Translating `f` by `ι
(1, 1)`, lifting it to be constant in both new angles and then translating by `-t` gives the lift of
`f` itself. -/
lemma undoShift (t : (P × ℝ) × ℝ) (i : t.1.1 = ι core) (f : Field P T) :
    offset (-t) (up (up (offset (ι core) f))) = up (up f) := by
  funext q
  simp [offset,up,i,add_assoc]

/-- The first packet, moved to the core `(1, 1)`, satisfies the hypotheses of the joint insertion.
Let `σ` be a `Flight` supported over `S` for the background `(θ, X)` translated by `ι (1, 1)`, with
constants satisfying `Fit` and with the first time derivative of its flux defect `σ.defect ι δ` zero
at time `0`. Then `moved ι Γ n δ θ X σ` is `Raw.Ready` at radius `r/2`, with coefficient constant
`K` and defect size `load r R L δ`, for the background `(θ, X)` lifted to the two new angles, over
the cylinder above `S` translated by the label of the core. -/
lemma readyOn (a : σ.Flight ι Γ ht (offset (ι core) θ) (on3 (slide (ι core)) X) n S ρ r L R K d)
    (q : Fit r L R K d δ M ε) (slope : Vanishes (σ.defect ι δ).2.1 (start ht)) :
    Raw.Ready (Mirror.pairDeck ι n δ) (nextPeriods (nextPeriods Γ)) ht (r/2) K (load r R L δ)
      (up (up θ)) (upB (upB X)) {p | p + -(Mirror.pairDeck ι n δ core) ∈ tube (tube S)}
      (moved ι Γ n δ θ X σ) := by
  let m := Mirror.map .R n
  let u := leftDrop ι Γ n m δ
  let t := Mirror.pairDeck ι n δ core
  let θ' := offset (ι core) θ
  let X' := on3 (slide (ι core)) X
  have l : AgreesOff (tube (tube S)) (up (up θ')) (σ.temp θ' δ ∘ u.f)
      (upB (upB X')) (u.body (σ.path X' δ)) :=
    pullOff u (supported a δ) (fun p i h => i ⟨h,mem_univ _⟩)
  have z : Raw.Ready (Mirror.pairDeck ι n δ) (nextPeriods (nextPeriods Γ))
      ht (r/2) K (load r R L δ) (up (up θ')) (upB (upB X')) (tube (tube S))
      (firstPacket ι Γ n δ θ' X' σ) :=
    ⟨projectDense u (a.dense q),l,(a.packet.stable a.steady δ).up,u.vanishes slope⟩
  have ready := z.shifted (-t)
  have y (f : Field P T) := undoShift (ι:=ι) t rfl f
  have bdy : on3 (slide (-t)) (upB (upB X')) = upB (upB X) :=
    Prod.ext (Prod.ext (y _) (y _)) (Prod.ext (Prod.ext (y _) (y _)) (Prod.ext (y _) (y _)))
  rw [bdy,show offset (-t) (up (up θ')) = up (up θ) from y θ] at ready
  exact ready

/-- Insertion of one packet and its three reflected images at the core `(1, 1)`, for a cutoff set
`S` with `NearCore π S`. The hypotheses are as follows. The background `(θ, X)` is an exact solution
on `[0,T]` with time-independent temperature, finite energy bounds at radius `r`, invariance under
the reflections `g`, and the record `History` with constant `b`. The wave `σ` is a `Flight`
supported over `S`, for the background translated by `ι (1, 1)`; the first time derivative of its
flux vanishes at time `0`; and its constants satisfy `Fit`. The fourfold smallness conditions
`Budget` hold, and `T ≤ 1/8`, `(r/2) · kernelCost ≤ 32 K` and `b + margin (4K) ≤ 1/1024`.

The conclusion is the existence of a correction `Z` for which `Result` holds for the fourfold trial,
at radius `r/2`, with constant `4K`, defect `4 · load r R L δ` and `d + 2` angles. One Newton
correction serves all four packets. `seed` applies this theorem to the first insertion, and
`State.extend` at every later stage. -/
theorem insertAtOn (a : σ.Flight ι Γ ht (offset (ι core) θ) (on3 (slide (ι core)) X)
      n S ρ r L R K d)
    (q : Fit r L R K d δ M ε) (slope : Vanishes (σ.defect ι δ).2.1 (start ht))
    (w : Budget (r/2) (2*(2*K)) M (fourCost (load r R L δ)) ε (d+2))
    (h : Reflections g θ X) (old : History ι Γ π ht b θ X)
    (o : Exact ι Γ ht θ X) (en : ∃ N, BodyEnergy ι r N X) (heat : ∃ N, Energy ι r N θ)
    (step : Step ht θ 0) (small : NearCore π S)
    (short : T ≤ 1/8) (late : r/2*kernelCost ≤ 8*(2*(2*K)))
    (room : b+margin (2*(2*K)) ≤ 1/1024) :
    ∃ Z, Result (g.extend n δ) b (r/2) (2*(2*K)) M (fourCost (load r R L δ)) ε (d+2) ht
      (four (g.extend n δ) (up (up θ)) (upB (upB X)) (moved ι Γ n δ θ X σ)) Z := by
  let m := Mirror.map .R n
  have ready := readyOn a q slope
  have f := en.choose_spec
  have f' := heat.choose_spec
  have ee := f.shrink (half_pos a.pos) (half_le_self a.pos.le)
  have he := f'.shrink (half_pos a.pos) (half_le_self a.pos.le)
  have hist := raise (raise old f.nice f'.smooth n δ) f.nice.up (Reg.up f'.smooth) m δ
  have size : ‖tower (tower ι n δ) m δ‖ ≤ M := by
    apply (tower_bound q.pitch).trans
    apply max_le (a.bound q)
    rw [show ‖m‖ = ‖n‖ from Mirror.norm_map .R n]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a.direction (by norm_num))
        (inv_pos.mpr q.pitch).le).trans ((le_max_right _ _).trans q.large)
  exact fourStep (h.extend n δ) ready
    ((o.up f.nice.a (δ⁻¹ • carrier n)).up f.nice.a.up (δ⁻¹ • carrier m))
    ⟨_,(ee.up _).up _⟩ ⟨_,(he.up _).up _⟩ step.up.up
    (fun p i => insideOn old.anchor small (p:=p.1.1) i.1.1)
    hist ((a.mesh.more _).more _) size (a.dense q).rad q.speed q.short w short late room

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Set Filter Topology ContinuousLinearMap Scales

open scoped ContDiff RealInnerProductSpace

/-- The type of beams for the first insertion into the fluid at rest, for the cycle `x.c` of the
slot `x`: families of rays on `[0, x.c.stop]` indexed by the labels of the plane, with constants `M
= H = 0`, size bound `rayPrice x.c.stop 1`, direction `-ν` and the coefficient `inclination`
computed from the zero temperature gradient. -/
def fieldOf (x : Slot) := Beam x.c.positive 0 0 (rayPrice x.c.stop 1)
  (inclination x.c.positive (grad Rest.base 0) (-x.c.ν))

/-- The defect bound of a single packet in the first insertion at index `i`: `Signal.load` at radius
`site 1 i`, embedding bound `incoming 1 i`, size `scale 11 i` and wavelength `wavelength 1 i`. -/
def firstCost (i : ℕ) := Signal.load (site 1 i) (incoming 1 i) (Scales.scale 11 i) (wavelength 1 i)

/-- The slot `x` carries a completed first insertion into the fluid at rest. There are a beam, a
cutoff `f` and profiles `ψ`, `Ψ` forming a `Sprout` over the zero solution in the direction `-ν`
with amplitude `x.c.G`, supported within distance `width 1 x.i` of the origin, and there is a
correction `Z` for which `Result` holds for the fourfold trial centred at `(1, 1)`. The result has
radius `site 1 x.i / 2`, constant `4 · scale 17 x.i`, defect `4 · firstCost x.i`, rate `tolerance
x.i` and two angles. -/
def Seeded (x : Slot) : Prop :=
  ∃ (d : fieldOf x) (f : Field Plane x.c.stop) (ψ Ψ : Field (Plane × ℝ) x.c.stop),
    Sprout d Rest.base {0} 0 0 (-x.c.ν) x.c.magnitude f ψ Ψ
      (patchSet {0} (width 1 x.i)) (site 1 x.i) (Scales.scale 10 x.i) (Scales.scale 9 x.i) 0
      (quota x.i) (dip 1 x.i) ∧
    ∃ Z, Result (Actions.base.extend (-x.c.ν) (wavelength 1 x.i)) 0 (site 1 x.i/2)
      (2*(2*Scales.scale 17 x.i)) (outgoing 1 x.i) (fourCost (firstCost x.i)) (tolerance x.i) 2
      x.c.positive (four (Actions.base.extend (-x.c.ν) (wavelength 1 x.i)) 0 0
        (moved Rest.base {0} (-x.c.ν) (wavelength 1 x.i) 0 0
          (sound d Rest.base 0 0 (-x.c.ν) x.c.magnitude f ψ Ψ))) Z

/-- First insertion at arbitrarily late scales: for every `N` there is a slot `x` of index at least
`N` whose cycle starts at time `0` and which is `Seeded`. No further hypothesis is needed, so the
assumptions of `insertAtOn` can be satisfied when the background is the fluid at rest. -/
theorem seed (N : ℕ) : ∃ x : Slot, N ≤ x.i ∧ x.c.t = 0 ∧ Seeded x := by
  have u := Slot.initial.sized ((Growth.num Slot.horizon 18 (1:ℝ)⁻¹).weaken zero_le_one)
  have z := u.fourBudget (le_refl 1)
  have y := (Growth.num Slot.horizon 17 kernelCost).upper zero_lt_one
  obtain ⟨j,p⟩ := Slot.all (Slot.eventually_ready.and (z.and y))
  obtain ⟨x,k,_,t⟩ := Slot.seed (max j N)
  obtain ⟨a,w,i⟩ := p x ((le_max_left _ _).trans k)
  have r := reach_pos x.i zero_lt_one
  have l := reach_le x.i zero_lt_one
  have m := a.first
  obtain ⟨d,b,h⟩ := Rest.launch x.c.positive x.c r l m.start
  have mat := (Rest.material x.c.positive).shrink r l
  have o : |(pair (-x.c.ν) (-x.c.ν))⁻¹| ≤ 1 := by
    change |(sq (-x.c.ν))⁻¹| ≤ 1
    rw [Rest.minus_unit,inv_one,abs_one]
  have g : ∀ t, d.gain x.c.G 0 t ≤ x.c.G := fun t => (Rest.gain b _ t).le
  obtain ⟨f,ψ,Ψ,sh⟩ := Canvas.base.sprout mat b h (Rest.minus_norm _) o
    (Rest.minus_ne _) m.suit x.c.magnitude le_rfl
    ((d.gauge_norm x.c.magnitude 0 g).trans m.gauge)
    (fun t => (Rest.torque b 0 t).trans (quota_pos _).le)
  have a' := sh.flight g Rest.noSpeed (Rest.press Rest.base)
    (norm_id_le.trans (first_in x.i)) m.terms
  have big := scale_ge 17 x.i
  have late : site 1 x.i/2 * kernelCost ≤ 8*(2*(2*Scales.scale 17 x.i)) := by
    change kernelCost ≤ Scales.scale 17 x.i at i
    have nn : 0 ≤ kernelCost := weights_bound.nn
    nlinarith only [i,big,nn,site_le x.i zero_lt_one]
  have room : 0 + margin (2*(2*Scales.scale 17 x.i)) ≤ 1/1024 := by
    have v := one_le_pow₀ (n:=15) (show 1 ≤ 2*(2*Scales.scale 17 x.i) by linarith)
    unfold margin
    rw [zero_add]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨x,(le_max_right _ _).trans k,t,d,f,ψ,Ψ,sh,?_⟩
  exact insertAtOn (g:=Actions.base) (θ:=0) (X:=0) a' m.fit (soundSlope a' _) w
    (reflectedRest _) (rest x.c.positive) sh.base.exactPath ⟨_,sh.base.energy⟩
    ⟨_,sh.base.heat⟩ sh.base.steady
    (patchNear (rest x.c.positive).anchor m.suit.short) x.short late room

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired
