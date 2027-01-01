/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Accuracy
import BoussinesqHalfPlane.Proof.Erasure

/-!
# One symmetric insertion at the label (1, 1)

Estimates for one insertion with a cutoff set `S` whose physical projection has maximum norm at most
`1/4` (`NearCore`), as constructed by `insertAtOn`.

`quadrantOn` bounds the difference between the corrected solution
and the principal update of one wave at all labels over the closed first quadrant, and `centralOn`
specializes it to the label `(1, 1)`. `offHeatOn` shows that the temperature is unchanged at labels
of physical norm greater than two. `jointIncrement` and `carry` recover the energy and coefficient
bounds required of the next stage. `Slot.reserves` proves that the numerical requirements hold for
all slots of sufficiently large index.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Signal Set Filter Topology

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {π : Hom P Plane} {Γ : Set P} {g : Actions ι Γ π}
    {T r A K L R width : ℝ} {ht : 0<T} {d : ℕ}
    {θ : Field P T} {X : Body P T} {n : Plane} {σ : Signal P T} {ρ : Clock T}

/-- The record `Material` is invariant under translation of the labels: if it holds for `(θ, X)`, it
holds with the same mesh exponent, radius and size for the pair translated by any `p`. -/
lemma translate (a : Material ι Γ ht d r A θ X) (p : P) :
    Material ι Γ ht d r A (offset p θ) (on3 (slide p) X) := by
  have frameEq : frame ι (on3 (slide p) X).1 = slides p (frame ι X.1) :=
    Raw.shiftFrame ι p X.1
  have flowEq : frames ι (on3 (slide p) X) =
      (slides p (frame ι X.1),slides p (D ι X.2.1),slides p (D ι X.2.2)) :=
    Prod.ext frameEq (Prod.ext (Raw.shiftD ι p X.2.1) (Raw.shiftD ι p X.2.2))
  have netEq : D ι (net (offset p θ) (on3 (slide p) X)) = slides p (D ι (net θ X)) :=
    Raw.shiftD ι p (net θ X)
  have gradEq : grad ι (offset p θ) = slide p (grad ι θ) := by
    simp only [grad,dx,dy,slide,Raw.shiftColumn]
  have b := a.exactPath
  refine ⟨⟨Raw.shiftMotion b.path p,fun q => b.init (q+p),Raw.shiftRepeats b.repeatT p,
    Raw.shiftCyclic b.repeatX p,?_,?_⟩,fun q => a.steady (q+p),a.mesh,
    Raw.shiftBodyEnergy a.energy p,a.heat.offset p,?_,a.rad⟩
  · rw [area,frameEq]
    exact congrArg (offset p) b.area
  · rw [pull,frameEq]
    exact b.mom.slide p
  · unfold Stored
    rw [flowEq,netEq,gradEq]
    have c := a.stored
    exact ⟨⟨Raw.shiftMatrix c.flow.a p,Raw.shiftMatrix c.flow.b p,Raw.shiftMatrix c.flow.c p⟩,
      Raw.shiftMatrix c.net p,Raw.shiftMult c.heat.x p,Raw.shiftMult c.heat.y p⟩

/-- Invariance under the reflections, and vanishing of the temperature over the vertical axis, are
preserved when the time interval `[0,T]` is shortened to `[0,T']` with `T' ≤ T`. -/
lemma Reflections.shorten {T' : ℝ} (h : Reflections g θ X) (k : T' ≤ T) :
    Reflections g (Fiber.cut k θ) (cutB k X) := by
  have c {m : Mirror.Axis} (l : Mirror.Lift m ι π) (s : ℝ) (f : Field P T) :
      s • l.field (Fiber.cut k f) = Fiber.cut k (s • l.field f) := by
    funext p
    exact (map_smul (cutLine (E':=ℝ) k) s (f (l.label p))).symm
  have v {m : Mirror.Axis} (l : Mirror.Lift m ι π) (x : Vec P T) :
      l.vec (cutV k x) = cutV k (l.vec x) := Prod.ext (c l _ _) (c l _ _)
  have b {m : Mirror.Axis} (l : Mirror.Lift m ι π) :
      l.body (cutB k X) = cutB k (l.body X) :=
    Prod.ext (v l _) (Prod.ext (v l _) (v l _))
  refine ⟨by rw [c,h.tempR],by rw [c,h.tempS],by rw [b,h.bodyR],by rw [b,h.bodyS],?_⟩
  intro p z
  change cutLine k (θ p) = 0
  rw [h.axis p z,map_zero]

/-- If the background is invariant under the reflections and the trial `u` agrees with it near every
label outside `D`, then the fourfold trial agrees with the background near every label outside
`region g D`, the union of `D` and its three reflected images. -/
lemma fourOff {D : Set P} {u : Raw P T} (h : Reflections g θ X)
    (off : AgreesOff D θ u.heat X u.path) :
    AgreesOff (region g D) θ (four g θ X u).heat X (four g θ X u).path := by
  have j : AgreesOff (D ∪ g.R.label ⁻¹' D) θ (Raw.twice g.R θ X u).heat X
      (Raw.twice g.R θ X u).path :=
    Raw.off_join off (Raw.off_act g.R h.tempR h.bodyR off)
  exact Raw.off_join j (Raw.off_act g.S h.tempS h.bodyS j)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Signal Set

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {π : Hom P Plane} {Γ : Set P} {g : Actions ι Γ π}
    {T r K M L R δ ε b width : ℝ} {ht : 0<T} {d : ℕ}
    {θ : Field P T} {X : Body P T} {n : Plane} {σ : Signal P T} {ρ : Clock T}

variable {Z : Body ((P × ℝ) × ℝ) T}

variable {S : Set P}

/-- Comparison with one principal wave over the closed first quadrant, for a cutoff set `S` with
`NearCore π S`. Let `σ` be a `Flight` supported over `S` for the background translated by `ι (1,
1)`, with constants satisfying `Fit` and with the first time derivative of its flux zero at time
`0`, let `(θ, X)` be invariant under the reflections, and let `Z` be a correction as in `Result` for
the fourfold trial. At every label whose physical coordinates are both nonnegative and at every
time, the five entries of the corrected scene differ from those of the principal scene `originStar`
by at most `gap4`, and its deformation gradient, velocity gradient, pressure matrix and temperature
gradient by at most `impact4`. -/
theorem quadrantOn (a : σ.Flight ι Γ ht (offset (ι core) θ) (on3 (slide (ι core)) X)
      n S ρ r L R K d)
    (q : Fit r L R K d δ M ε) (slope : Vanishes (σ.defect ι δ).2.1 (start ht))
    (h : Reflections g θ X) (old : Anchor ι Γ π) (small : NearCore π S)
    (res : Result (g.extend n δ) b (r/2) (2*(2*K)) M (fourCost (load r R L δ)) ε (d+2) ht
      (jointTrial g n δ θ X σ) Z)
    (p : (P × ℝ) × ℝ) (i : 0 ≤ (π p.1.1).1) (j : 0 ≤ (π p.1.1).2) (v : Time T) :
    let s := originStar ι n δ θ X σ p v
    let y := corrected g n δ θ X σ Z p v
    s.Gap y (gap4 r R L K M δ d) ∧ s.Close y (impact4 r R L K M δ d) := by
  let m := Mirror.map .R n
  let t := Mirror.pairDeck ι n δ core
  let θ' := offset (ι core) θ
  let X' := on3 (slide (ι core)) X
  have ready := readyOn a q slope
  have eq := fourLocal (h.extend n δ) ready.off
    (fun y d => let k := insideOn old small (p:=y.1.1) d.1.1; ⟨k.1,k.2.1⟩) p i j
  let κ := Mirror.pairDeck ι n δ
  let joint := jointTrial g n δ θ X σ
  have lft : atPath κ joint.heat joint.path p v =
      atPath (tower ι n δ) (σ.temp θ' δ) (σ.path X' δ) (p + -t).1 v := by
    have left := sceneLocal κ eq v
    refine left.trans ((sceneShift κ (-t) (firstPacket ι Γ n δ θ' X' σ) p v).trans ?_)
    exact sceneUp (tower ι n δ) (δ⁻¹ • carrier m) (a.nicePath δ) (a.smoothTemp δ) (p + -t) v
  have pre : (originStar ι n δ θ X σ p v).Gap (atPath κ joint.heat joint.path p v)
      (strain r R L δ) := by
    rw [lft]
    exact (a.gap q.pitch.ne').scene _ _
  have delta := gapSum pre (res.gap p v)
  exact ⟨delta,comparison ((a.star δ).scene _ _) delta⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Signal Set

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {π : Hom P Plane} {Γ : Set P} {g : Actions ι Γ π}
    {T r K M L R δ ε b width : ℝ} {ht : 0<T} {d : ℕ}
    {θ : Field P T} {X : Body P T} {n : Plane} {ρ : Clock T}
    {Z : Body ((P × ℝ) × ℝ) T}

variable {S : Set P}

/-- Increments at the core `(1, 1)`, for a cutoff set `S` with `NearCore π S`. Under the hypotheses
of `quadrantOn`, for the wave `sound` of a `Sprout` supported in `S`, at the label of the core and
at every time the velocity gradient of the corrected solution differs from the old one plus the
shear `beam.shear e t` by at most `impact4`, and its physical temperature gradient differs from the
old one plus `beam.gradient e t` by at most `impact4`. `Start.seed` applies it to the first
stage and `Insertion.coast` to the later ones. -/
theorem centralOn {m H l A N e q' L' : ℝ} {β : P → ℝ} {beam : Beam ht m H l β}
    {f : Field P T} {u v : Field (P × ℝ) T} {z : 0<e}
    (sh : Sprout beam ι Γ (offset (ι core) θ) (on3 (slide (ι core)) X)
      n z f u v S r A N d q' L')
    (a : (sound beam ι (offset (ι core) θ) (on3 (slide (ι core)) X) n z f u v).Flight
      ι Γ ht (offset (ι core) θ) (on3 (slide (ι core)) X) n S ρ r L R K d)
    (q : Fit r L R K d δ M ε) (h : Reflections g θ X) (old : Anchor ι Γ π)
    (small : NearCore π S)
    (res : Result (g.extend n δ) b (r/2) (2*(2*K)) M (fourCost (load r R L δ)) ε (d+2) ht
      (jointTrial g n δ θ X
        (sound beam ι (offset (ι core) θ) (on3 (slide (ι core)) X) n z f u v)) Z)
    (t : Time T) :
    let s := atPath ι θ X (ι core) t
    let y := corrected g n δ θ X (sound beam ι (offset (ι core) θ)
      (on3 (slide (ι core)) X) n z f u v) Z (Mirror.pairDeck ι n δ core) t
    ‖y.M-(s.M+beam.shear e t)‖ ≤ impact4 r R L K M δ d ∧
    ‖y.g-(s.g+beam.gradient e t)‖ ≤ impact4 r R L K M δ d := by
  have l := (quadrantOn a q (soundSlope a δ) h old small res (Mirror.pairDeck ι n δ core)
    (show 0 ≤ (π (ι core)).1 by rw [old.right];exact zero_le_one)
    (show 0 ≤ (π (ι core)).2 by rw [old.right];exact zero_le_one) t).2
  simp only [originStar,add_neg_cancel,Prod.fst_zero] at l
  obtain ⟨m,z'⟩ := sh.effects 0 t
  rw [sh.axis] at z'
  obtain ⟨i,j⟩ := sh.ing.res.axis z (sh.mask.one t) m.matchK z'
  dsimp only
  rw [← centerRead,atPath,←i,←j]
  exact ⟨l.velo,l.temp⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Signal Set Filter Topology

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {π : Hom P Plane} {Γ : Set P} {g : Actions ι Γ π}
    {T r A K L R width : ℝ} {ht : 0<T} {d : ℕ}
    {θ : Field P T} {X : Body P T} {n : Plane} {σ : Signal P T} {ρ : Clock T}

variable {S : Set P}

/-- Let `σ` be a `Flight` supported over a set `S` with `NearCore π S`, for the background
translated by `ι (1, 1)`, and let the background be invariant under the reflections. At every label
`p` with `‖π p‖ > 2` (`π` applied to the old component) the temperature of the fourfold trial equals
the old temperature. The Newton correction does not change the temperature, so this is also the
temperature of the next stage. -/
lemma offHeatOn (a : σ.Flight ι Γ ht (offset (ι core) θ) (on3 (slide (ι core)) X)
      n S ρ r L R K d)
    (h : Reflections g θ X) (old : Anchor ι Γ π) (small : NearCore π S)
    (δ : ℝ) (p : (P × ℝ) × ℝ) (i : 2 < ‖π p.1.1‖) :
    (jointTrial g n δ θ X σ).heat p = θ p.1.1 := by
  let t := Mirror.pairDeck ι n δ core
  let θ' := offset (ι core) θ
  let X' := on3 (slide (ι core)) X
  let u := firstPacket ι Γ n δ θ' X' σ
  let D := tube (tube S)
  let C := {q | q + -t ∈ D}
  have l : AgreesOff D (up (up θ')) u.heat (upB (upB X')) u.path :=
    pullOff (leftDrop ι Γ n (Mirror.map .R n) δ) (supported a δ)
      (fun p i h => i ⟨h,mem_univ _⟩)
  have off : AgreesOff C (offset (-t) (up (up θ'))) (Raw.shift (-t) u).heat
      (on3 (slide (-t)) (upB (upB X'))) (Raw.shift (-t) u).path := by
    intro q j
    have v : Tendsto (fun z => z + -t) (𝓝 q) (𝓝 (q + -t)) :=
      (continuous_id.add continuous_const).tendsto q
    exact (l (q + -t) j).comp_tendsto v
  have y (f : Field P T) := undoShift (ι:=ι) t rfl f
  have bdy : on3 (slide (-t)) (upB (upB X')) = upB (upB X) :=
    Prod.ext (Prod.ext (y _) (y _)) (Prod.ext (Prod.ext (y _) (y _)) (Prod.ext (y _) (y _)))
  rw [bdy,show offset (-t) (up (up θ')) = up (up θ) from y θ] at off
  have j := fourOff (h.extend n δ) off
  have z := ((g.extend n δ).orbit (A:=C) (fun q e => insideOn old small (p:=q.1.1) e.1.1)).2.2
  exact congrArg Prod.fst (j p (fun e => i.asymm (z p e).1)).eq_of_nhds

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Signal Set

open Mirror (Axis Lift sy)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {π : Hom P Plane} {Γ : Set P} {g : Actions ι Γ π}
    {T r K M L R δ ε b width A s N D' W' : ℝ} {ht : 0<T} {d : ℕ}
    {S : Set P} {θ : Field P T} {X : Body P T} {n : Plane} {σ : Signal P T} {ρ : Clock T}

namespace Raw

variable {u : Raw P T}

/-- The difference between the trial `u` and the background `(θ, X)` has energy bounds of radius `r`
and size `B`. Only the temperature and the displacement triple are compared. -/
structure Increment (ι : Hom Plane P) (r B : ℝ) (θ : Field P T) (X : Body P T)
    (u : Raw P T) : Prop where
  /-- The six components of the difference of the displacement triples satisfy the energy bound of
  radius `r` and size `B`. -/
  body : BodyEnergy ι r B (u.path-X)
  /-- The difference of the temperatures satisfies the energy bound of radius `r` and size `B`. -/
  temp : Energy ι r B (u.heat-θ)

/-- If the background is invariant under the reflection `l` and the trial `u` has increment bound
`A`, then the trial `twice l θ X u`, which adds the reflected increment, has increment bound `A +
A`, at the same radius. -/
lemma Increment.double {m : Axis} (l : Lift m ι π)
    (a : sy m • l.field θ = θ) (c : l.body X = X)
    (b : Increment ι r A θ X u) : Increment ι r (A+A) θ X (twice l θ X u) := by
  have e := l.body_energy b.body
  rw [Mirror.Lift.body_diff,c] at e
  have j := (l.energy b.temp).scale (sy m)
  have y : |sy m| = 1 := by cases m <;> simp [sy]
  rw [y,one_mul,show l.field (u.heat-θ) = l.field u.heat - l.field θ from rfl,smul_sub,a] at j
  constructor
  · convert b.body.add e using 1
    simp only [twice,join,act]
    abel
  · convert b.temp.add j using 1
    simp only [twice,join,act]
    abel

/-- If the background is invariant under both reflections and the trial `u` has increment bound `A`,
then the fourfold trial has increment bound `4A`, at the same radius. -/
lemma Increment.fourfold (h : Reflections g θ X) (b : Increment ι r A θ X u) :
    Increment ι r (fourCost A) θ X (four g θ X u) :=
  Increment.double g.S h.tempS h.bodyS (Increment.double g.R h.tempR h.bodyR b)

/-- An increment bound is preserved when the trial and the background are translated by the same `p`
in the labels. -/
lemma Increment.move (a : Increment ι r A θ X u) (p : P) :
    Increment ι r A (offset p θ) (on3 (slide p) X) (shift p u) :=
  ⟨shiftBodyEnergy a.body p,a.temp.offset p⟩

end Raw

/-- For a wave `σ` which is a `Flight` of size `L` over the translated background, and a background
invariant under the reflections, the fourfold trial differs from the lifted background by energy
bounds of size `4 |δ| L³` at radius `r`. This holds for every real wavelength `δ` and before the
Newton correction. -/
lemma jointIncrement (a : σ.Flight ι Γ ht (offset (ι core) θ) (on3 (slide (ι core)) X)
      n S ρ r L R K d)
    (h : Reflections g θ X) (δ : ℝ) :
    Raw.Increment (Mirror.pairDeck ι n δ) r (fourCost (|δ| *(L*(L*L))))
      (up (up θ)) (upB (upB X)) (jointTrial g n δ θ X σ) := by
  let t := Mirror.pairDeck ι n δ core
  let u := leftDrop ι Γ n (Mirror.map .R n) δ
  let θ' := offset (ι core) θ
  let X' := on3 (slide (ι core)) X
  have z : Tile (tower ι n δ) (tube S) L := a.tile.more _
  have b : BodyEnergy (tower ι n δ) r (|δ| *(L*(L*L))) (σ.path X' δ-upB X') := by
    rw [Signal.path,add_sub_cancel_left]
    exact (a.main.size.y.energy z a.clock).scale δ
  have f : Energy (tower ι n δ) r (|δ| *(L*(L*L))) (σ.temp θ' δ-up θ') := by
    rw [Signal.temp,add_sub_cancel_left]
    exact (a.main.size.heat.energy z a.clock).scale δ
  have old : Raw.Increment (Mirror.pairDeck ι n δ) r (|δ| *(L*(L*L)))
      (up (up θ')) (upB (upB X')) (firstPacket ι Γ n δ θ' X' σ) :=
    ⟨u.bodies b,u.energy f⟩
  have v := old.move (-t)
  have y (f : Field P T) := undoShift (ι:=ι) t rfl f
  have bdy : on3 (slide (-t)) (upB (upB X')) = upB (upB X) :=
    Prod.ext (Prod.ext (y _) (y _)) (Prod.ext (Prod.ext (y _) (y _)) (Prod.ext (y _) (y _)))
  rw [bdy,show offset (-t) (up (up θ')) = up (up θ) from y θ] at v
  exact v.fourfold (h.extend n δ)

section

variable {u : Raw P T} {Z : Body P T} {e : ℝ}

/-- For a `Result` at radius `r/2` with constant `K` and defect `e`, where `r > 0`, the five
material coefficients of the corrected solution (deformation gradient and its two time derivatives,
gradient of the net acceleration, temperature gradient) have multiplier bound `K + stretch (r/2) K M
d · e` at radius `landing r K`. -/
lemma Result.stored (a : Result g b (r/2) K M e ε d ht u Z) (hr : 0<r) :
    Stored ι (landing r K) (K + stretch (r/2) K M d * e) u.heat (u.path+Z) := by
  obtain ⟨q,f⟩ := a.arrival
  have k := f.correction.choose_spec.der
  have x := q.energy.choose_spec.nice
  have z := f.correction.choose_spec.energy.nice
  have h := x.net q.heat.choose_spec.smooth
  have v := q.base
  have l := landing_pos hr v.one
  have j := landing_le hr v.one
  have p := v.frame.shrink l j
  have y := v.c.shrink l j
  have w := (p.c.sub y).y
  have eq : D ι u.path.2.2 - D ι (net u.heat u.path) = D ι (forcing u.heat) := by
    rw [←D_sub ι x.c h,net,sub_sub_cancel]
  change Both _ (D ι u.path.2.2 - D ι (net u.heat u.path)).2 at w
  rw [eq] at w
  have big : 0 ≤ stretch (r/2) K M d * e := k.a.x.x.sup.nn
  unfold Stored
  rw [frames_add ι x z,net_add,D_add ι h z.c]
  exact ⟨(p.add k).mono (by linarith [v.one]),(y.add k.c).mono (by linarith [v.one]),
    ⟨w.x.mono (by linarith [v.one]),w.y.mono (by linarith [v.one])⟩⟩

/-- The corrected solution as a `Material` solution for the next stage. Given a `Result` at radius
`r/2` with constant `K` and defect `e`, assume the background has energy bounds `A` and the trial
has increment bound `B` at radius `r > 0`, let `0 < s ≤ landing r K`, and let every scene of the
corrected solution satisfy `RealSize D' W'`. If `A + (B + 2 · zCost K · e) ≤ N`, `stretch (r/2) K M
d · e ≤ 1`, `(s / landing r K) (K + 1) ≤ 1` and `rebuilt D' W' + 1 ≤ N`, then the corrected solution
is `Material` with radius `s`, size `N` and mesh exponent `d`. The pointwise bounds control the
derivatives of order zero of the coefficients, and the small ratio `s / landing r K` controls those
of positive order. -/
lemma Result.material {B : ℝ} (a : Result g b (r/2) K M e ε d ht u Z)
    (x : BodyEnergy ι r A X) (y : Energy ι r A θ)
    (inc : Raw.Increment ι r B θ X u) (hr : 0<r) (l : 0<s) (k : s ≤ landing r K)
    (sz : ∀ p t, (atPath ι u.heat (u.path+Z) p t).RealSize D' W')
    (nrg : A+(B+2*(zCost K*e)) ≤ N) (small : stretch (r/2) K M d * e ≤ 1)
    (tail : s/landing r K * (K+1) ≤ 1) (cap : Scene.rebuilt D' W'+1 ≤ N) :
    Material ι Γ ht d s N u.heat (u.path+Z) := by
  obtain ⟨q,f⟩ := a.arrival
  have v := q.base
  have c := f.correction.choose_spec.energy
  have r' := (k.trans (landing_le hr v.one)).trans (half_le_self hr.le)
  have t : s ≤ limitRadius (r/2) K := k.trans ((half_le_self (exitRadius_pos
    (half_pos hr) v.one).le).trans (exitRadius_lt (half_pos hr) v.one).le)
  have j := ((x.add inc.body).shrink l r').add (c.shrink l t)
  rw [add_sub_cancel,add_assoc] at j
  have m := (y.add inc.temp).shrink l r'
  rw [add_sub_cancel] at m
  have z := (a.stored hr).mono (add_le_add (le_refl _) small)
  have pos := landing_pos hr v.one
  have rad := (half_le_self (exitRadius_pos (half_pos hr) v.one).le).trans
    (exitRadius_lt (half_pos hr) v.one).le
  have w := f.exactPath.trueAt z (f.energy.choose_spec.shrink pos rad)
    (f.heat.choose_spec.shrink pos rad) f.frozen
  exact ⟨f.exactPath,f.frozen,q.mesh,j.mono nrg,
    m.mono ((add_le_add (le_refl _) (le_add_of_nonneg_right c.nn)).trans nrg),
    (z.reset l k ht (fun p t => (sz p t).recover (w p t))).mono
      ((add_le_add le_rfl tail).trans cap),(k.trans (landing_le hr v.one)).trans q.rad⟩

end

variable {Z : Body ((P × ℝ) × ℝ) T}

/-- Bounds passed from one stage to the next. Let `σ` be a `Flight` supported over a set `S` for the
background translated by `ι (1, 1)`, with constants satisfying `Fit`, let the background be
invariant under the reflections, and let `Z` be a correction as in `Result`. Assume the background
has energy bounds `A` at radius `r`, the conditions `FourTests` hold with next radius `s > 0`, and
every corrected scene satisfies `RealSize D' W'`. If `A + 1 ≤ N`, `(s / landing r (4K)) (4K + 1) ≤
1` and `rebuilt D' W' + 1 ≤ N`, then the corrected fourfold solution is `Material` for the embedding
`pairDeck ι n δ`, with radius `s`, size `N` and mesh exponent `d + 2`. -/
theorem carry (a : σ.Flight ι Γ ht (offset (ι core) θ) (on3 (slide (ι core)) X)
      n S ρ r L R K d)
    (q : Fit r L R K d δ M ε) (h : Reflections g θ X)
    (res : Result (g.extend n δ) b (r/2) (2*(2*K)) M (fourCost (load r R L δ)) ε (d+2) ht
      (jointTrial g n δ θ X σ) Z)
    (x : BodyEnergy ι r A X) (y : Energy ι r A θ)
    (l : 0<s) (tests : FourTests r R L K M δ ε s d)
    (sz : ∀ p t, (corrected g n δ θ X σ Z p t).RealSize D' W')
    (nrg : A+1 ≤ N)
    (tail : s/landing r (2*(2*K)) * (2*(2*K)+1) ≤ 1)
    (cap : Scene.rebuilt D' W'+1 ≤ N) :
    let u := jointTrial g n δ θ X σ
    Material (Mirror.pairDeck ι n δ) (nextPeriods (nextPeriods Γ)) ht (d+2)
      s N u.heat (u.path+Z) := by
  have nn : 0 ≤ strain r R L δ := (a.gap q.pitch.ne').flow.a.x.x.sup.nn
  exact res.material ((x.up _).up _) ((y.up _).up _) (jointIncrement a h δ)
    a.pos l tests.radius sz ((add_le_add le_rfl tests.energy).trans nrg)
    ((le_add_of_nonneg_left nn).trans tests.small) tail cap

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.Scales

noncomputable section

open Filter Growth CompactRepair.Paired

/-- The number `(s / landing r (4K)) (4K + 1)`: the ratio of the next radius `s` to the radius at
which the corrected solution is controlled, times the bound `4K + 1` of its coefficients. -/
def spare (s r K : ℝ) := s/Signal.landing r (2*(2*K)) * (2*(2*K)+1)

/-- Under `TrackSize`, if `z` has rate at most `a` and `1/r` rate at most `b` at index `18` with `a
+ b < 0`, then eventually along the horizon `Scales.spare z r K ≤ 1`. -/
lemma TrackSize.spare {α : Type*} {m : Horizon α} {a b : ℝ}
    {r B K z : α → ℝ} {d : α → ℕ} (s : TrackSize m r B K d)
    (i : Growth m 18 a z) (u : Growth m 18 b (fun x => (r x)⁻¹)) (h : a+b < 0) :
    ∀ᶠ x in m.along, Scales.spare (z x) (r x) (K x) ≤ 1 :=
  ((i.mdiv (u.landingInv s.fourCap)).mul_right
    (s.fourCap.plus (num _ _ 1))).le_const h zero_lt_one

namespace Slot

/-- The numerical requirements on a slot `x` that are specific to the insertion of four packets, for
the first insertion and for a later one. They are used together with the conditions `Slot.Plan` of
the whole-plane construction. -/
structure Reserve (x : Slot) : Prop where
  /-- The conditions `FourTests` of the first insertion: radius `site 1 x.i`, size `scale 11 x.i`,
  wavelength exponent `1`, no old angles and next radius `previous x.i`. -/
  initialTests : FourTests (site 1 x.i) (incoming 1 x.i)
    (scale 11 x.i) (scale 17 x.i) (outgoing 1 x.i) (wavelength 1 x.i)
    (tolerance x.i) (previous x.i) 0
  /-- The quantity `spare` is at most `1` for the first insertion, with next radius `previous x.i`
  and radius `site 1 x.i`. -/
  initialTail : spare (previous x.i) (site 1 x.i) (scale 17 x.i) ≤ 1
  /-- The coefficient bound of the first insertion fits under the next scale: `principal (scale 11
  x.i) + 1 ≤ scale 12 x.i`. -/
  firstFrame : Signal.principal (scale 11 x.i) + 1 ≤ scale 12 x.i
  /-- The coefficient size recovered from the pointwise bounds after the first insertion fits:
  `rebuilt (scale 12 x.i) (motionBound x.i) + 1 ≤ scale 13 x.i`. -/
  firstCap : Scene.rebuilt (scale 12 x.i) (motionBound x.i) + 1 ≤ scale 13 x.i
  /-- The conditions `FourTests` of a later insertion: radius `site (previous x.i) x.i`, size `scale
  15 x.i`, wavelength exponent `6/5`, `x.d` old angles and next radius `previous (x.i+1)`. -/
  repeatedTests : FourTests (site (previous x.i) x.i)
    (incoming (6/5) x.i) (scale 15 x.i) (scale 17 x.i) (outgoing (6/5) x.i)
    (wavelength (6/5) x.i) (tolerance x.i) (previous (x.i+1)) x.d
  /-- The quantity `spare` is at most `1` for a later insertion, with next radius `previous (x.i+1)`
  and radius `site (previous x.i) x.i`. -/
  repeatTail : spare (previous (x.i+1)) (site (previous x.i) x.i) (scale 17 x.i) ≤ 1
  /-- The energy size may increase by one: `scale 13 x.i + 1 ≤ scale 13 (x.i+1)`. -/
  repeatEnergy : scale 13 x.i + 1 ≤ scale 13 (x.i+1)
  /-- The coefficient size recovered from the pointwise bounds at the next index fits: `rebuilt
  (scale 12 (x.i+1)) (motionBound (x.i+1)) + 1 ≤ scale 13 (x.i+1)`. -/
  repeatCap : Scene.rebuilt (scale 12 (x.i+1)) (motionBound (x.i+1)) + 1 ≤ scale 13 (x.i+1)

/-- The requirements `Reserve` hold for all slots of sufficiently large index. -/
theorem reserves : ∀ᶠ x in late, Reserve x := by
  have a : Growth horizon 18 0 (fun _ => (1:ℝ)⁻¹) := num _ _ _
  have b := (((self_scale horizon 11).up (by decide : 11<12)).mainG.plus
    (num _ _ 1)).upper zero_lt_one
  have f := (initial.sized (a.weaken zero_le_one)).spare (grow horizon 18 (-1))
    (a.site_inv (r:=fun _ => 1)) (by norm_num)
  have g := (repeated.sized old_radius).spare new_radius old_radius.site_inv
    (by linarith [ratio_gt 18])
  have p := ((self_scale horizon 13).plus ((num _ _ 1).weaken zero_le_one)).upper (ratio_gt 13)
  filter_upwards [fourInitial,f,b,cap horizon,fourRepeated,g,p,cap_next]
    with x u v w y j k t l
  refine ⟨u,v,w,y,j,k,?_,l⟩
  rw [scale_succ]
  exact t

end Slot

end

end BoussinesqWholePlane.Fiber.Scales
