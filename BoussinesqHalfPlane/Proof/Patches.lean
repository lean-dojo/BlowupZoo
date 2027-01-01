/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Admission

/-!
# Reflected images of one wave

The wave of an insertion is constructed near the core label (1,1) and copied by the reflections
R(x₁,x₂) = (x₁,-x₂) and S(x₁,x₂) = (-x₁,x₂). The four images are indexed by two Booleans `(d,b)`:
`(false,false)` is the original, `(false,true)` its image under RS, `(true,false)` under R and
`(true,true)` under S. Thus `d` selects one of the two carriers (direction n or Rn, one new angle
each), and `b` selects the image in the left half of the plane.

`State.imageSignal` pulls a signal in centred labels back to one image, with the sign belonging to
each component, and `Insertion.patchEmit` shows that the reflected tone emits this reflected signal.
At every label at most one of the two images on a carrier is nonzero, and `Insertion.views`
identifies the signal of the carrier with the sum of its two images. Consequently the displacement
and temperature of the carrier signal are smooth although its angular factors may jump
(`Insertion.bandReg`), and `Insertion.bandStar` computes its leading coefficients.
`Insertion.patchError` and `Insertion.patchDefect` show that the momentum and flux defects transform
by the same reflection.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint ContinuousLinearMap

/-- The element x if b is false and its negative -x if b is true, that is (-1)^b x. It records the
signs that vector components and scalars acquire under the reflections. -/
def revSign {A : Type} [Neg A] (b : Bool) (x : A) := if b then -x else x

/-- In an additive group the sign operation `revSign b` fixes 0. -/
lemma revSign_zero {A : Type} [AddGroup A] (b : Bool) : revSign b (0:A) = 0 := by
  cases b <;> simp [revSign]

/-- For a function f the value of `revSign b f` at p is `revSign b (f p)`. -/
lemma revSign_at {P A : Type} [Neg A] (b : Bool) (f : P → A) (p : P) :
    revSign b f p = revSign b (f p) := by cases b <;> rfl

variable {s : Start} (a : State s)

namespace State

variable (d b : Bool)

/-- The linear part of the change of variables `imageArg d b` on P × ℝ: the reflection `imageLabel d
b` on the labels, and multiplication by (-1)^b on the new angle. -/
def imageLin : Hom (a.P × ℝ) (a.P × ℝ) :=
  (a.imageLabel d b).prodMap (revSign b (ContinuousLinearMap.id ℝ ℝ))

/-- The constant part of `imageArg d b`: minus the image of the core label (1,1) under the one-angle
embedding `tower a.ι a.dir a.wave`, that is minus the pair (ι core, (n·core)/μ) with n = `a.dir` and
μ = `a.wave`. It is the same for all four images. -/
def imageCenter := -(tower a.ι a.dir a.wave core)

/-- The change of variables `imageArg d b` is affine: its value at p is `imageLin d b p +
imageCenter`. -/
lemma image_eq (p : a.P × ℝ) : a.imageArg d b p = a.imageLin d b p + a.imageCenter := by
  cases b <;> rfl

/-- The change of variables `imageArg d b` on P × ℝ is C^∞. -/
lemma imageSmooth : Reg (a.imageArg d b) := by
  rw [funext (a.image_eq d b)]
  exact (a.imageLin d b).contDiff.add contDiff_const

/-- The linear part `imageLin d b` maps the old horizontal direction (ι e₁, 0) to (-1)^b times
itself. -/
lemma image_x : a.imageLin d b (still a.ι ex) = revSign b (still a.ι ex) := by
  cases d <;> cases b <;>
    simp [imageLin,imageLabel,revSign,still,Mirror.Lift.phys,Mirror.on_ex,Mirror.sx]

/-- The linear part `imageLin d b` maps the old vertical direction (ι e₂, 0) to itself if d = b and
to its negative if d ≠ b. -/
lemma image_y : a.imageLin d b (still a.ι ey) = revSign (d ^^ b) (still a.ι ey) := by
  cases d <;> cases b <;>
    simp [imageLin,imageLabel,revSign,still,Mirror.Lift.phys,Mirror.on_ey,Mirror.sy]

/-- Chain rule for the images. If the field f on P × ℝ is C^∞ and `imageLin d b` maps the direction
v to (-1)^w v, then the derivative of f ∘ `imageArg d b` along v is (-1)^w times the derivative of f
along v, composed with `imageArg d b`. -/
lemma imageColumn {f : Field (a.P × ℝ) a.endTime} (h : Reg f)
    {v : a.P × ℝ} {w : Bool} (q : a.imageLin d b v = revSign w v) :
    column v (f ∘ a.imageArg d b) = revSign w ((column v f) ∘ a.imageArg d b) := by
  have e (g : Field (a.P × ℝ) a.endTime) :
      g ∘ a.imageArg d b = offset a.imageCenter g ∘ a.imageLin d b :=
    funext fun p => congrArg g (a.image_eq d b p)
  have j : Reg (offset a.imageCenter f) := h.comp (contDiff_id.add contDiff_const)
  rw [e,e,column_pull j,Raw.shiftColumn,q]
  cases w
  · rfl
  funext p
  simp [revSign,offset,column]

/-- For a C^∞ field f on P × ℝ, the derivative of f ∘ `imageArg d b` along the old horizontal
direction (ι e₁, 0) is (-1)^b times the same derivative of f, composed with `imageArg d b`. -/
lemma imageDX {f : Field (a.P × ℝ) a.endTime} (h : Reg f) :
    column (still a.ι ex) (f ∘ a.imageArg d b) =
      revSign b ((column (still a.ι ex) f) ∘ a.imageArg d b) :=
  a.imageColumn d b h (a.image_x d b)

/-- For a C^∞ field f on P × ℝ, the derivative of f ∘ `imageArg d b` along the old vertical
direction (ι e₂, 0) is the same derivative of f, composed with `imageArg d b`, with the sign + if d
= b and - if d ≠ b. -/
lemma imageDY {f : Field (a.P × ℝ) a.endTime} (h : Reg f) :
    column (still a.ι ey) (f ∘ a.imageArg d b) =
      revSign (d ^^ b) ((column (still a.ι ey) f) ∘ a.imageArg d b) :=
  a.imageColumn d b h (a.image_y d b)

/-- The image `(d,b)` of a vector field x on P × ℝ: both components are composed with `imageArg d
b`, the first is multiplied by (-1)^b, and the second changes sign exactly when d ≠ b. These are the
signs with which the reflection acts on vectors. -/
def imageVec (x : Vec (a.P × ℝ) a.endTime) : Vec (a.P × ℝ) a.endTime :=
  (revSign b (x.1 ∘ a.imageArg d b), revSign (d ^^ b) (x.2 ∘ a.imageArg d b))

/-- The image `(d,b)` of a signal σ given in centred labels. All components are composed with
`imageArg d b`. The displacement, velocity and acceleration are transformed by `imageVec d b`; the
temperature changes sign exactly when d ≠ b, that is, when the reflection reverses x₂; the flux
primitive and its time derivatives are multiplied by (-1)^d; the pressure primitive keeps its
sign. -/
def imageSignal (σ : Signal a.P a.endTime) : Signal a.P a.endTime where
  y := on3 (a.imageVec d b) σ.y
  heat := revSign (d ^^ b) (σ.heat ∘ a.imageArg d b)
  flow := on3 (fun f => revSign d (f ∘ a.imageArg d b)) σ.flow
  press := σ.press ∘ a.imageArg d b

end State

namespace Insertion

variable {a} (z : Insertion a) (d b : Bool)

/-- The image `(d,b)` of the signal of the insertion z, that is `imageSignal d b` applied to the
wave `z.signal` constructed in centred labels near the core. -/
def patchSignal := a.imageSignal d b z.signal

end Insertion

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Reflection

noncomputable section

variable {P : Type} {T : ℝ}

/-- The values at the point p ∈ P × ℝ of all components of a signal, as paths in time: the
displacement with its two time derivatives, the temperature, the flux primitive with its two time
derivatives, and the pressure primitive. No derivative in p is included. -/
def view (p : P × ℝ) (σ : Signal P T) :=
  (on3 (fun x => atVector x p) σ.y,σ.heat p,on3 (fun f => f p) σ.flow,σ.press p)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Reflection

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Mirror

namespace Reflection

variable {A : Type} [Neg A] (d b : Bool)

/-- Conjugation of a 2×2 matrix by diag(1,-1) if d is true, and the identity if d is false: the two
off-diagonal entries are multiplied by (-1)^d. Conjugation by diag(-1,1) gives the same matrix, so
this is the action on gradients of every image `(d,b)`. -/
def mat (F : Quad A) : Quad A :=
  ((F.1.1,revSign d F.1.2),(revSign d F.2.1,F.2.2))

/-- The action of the image `(d,b)` on a vector: the first component is multiplied by (-1)^b, and
the second changes sign exactly when d ≠ b. -/
def vec (x : Duo A) : Duo A := (revSign b x.1,revSign (d ^^ b) x.2)

variable {P : Type} {T : ℝ} (J : Tensor P T) (F C : Mat P T) (n : Plane)
    (h : Field P T) (c : Jet P T) (Y : Body P T)

/-- For a matrix triple J (a deformation gradient with its time derivatives), replacing J by its
conjugate `mat d` and n by `ray d n` multiplies the first component of each vector of `branch J n` =
(J n^⊥, J' n^⊥, J'' n^⊥) by (-1)^d and leaves the second unchanged. -/
lemma basis :
    branch (on3 (mat d) J) (ray d n) =
      on3 (fun x => (revSign d x.1, x.2)) (branch J n) := by
  cases d <;> simp [branch,ray,mat,arm,on3,times,perp,pair,face,lit,revSign,Mirror.map,
    Prod.ext_iff,funext_iff]
  ring_nf
  simp

/-- Multiplying the scalar amplitude triple c by the sign of d ≠ b, and replacing J by `mat d` and n
by `ray d n`, transforms the displacement triple `jetBy c (branch J n)`, that is c J n^⊥ with its
time derivatives, by the vector action `vec d b`. -/
lemma body :
    jetBy (on3 (revSign (d ^^ b)) c) (branch (on3 (mat d) J) (ray d n)) =
      on3 (vec d b) (jetBy c (branch J n)) := by
  rw [basis]
  generalize branch J n = Z
  cases d <;> cases b <;>
    simp [vec,on3,jetBy,rows,parallel,acrossRow,jetMul,revSign,Prod.ext_iff] <;>
    ring_nf <;> simp

/-- The normal coefficient (n·n)⁻¹ n·(Fᵀ(Y'' - (0,h)) - CᵀY) is multiplied by (-1)^b when F and C
are replaced by their conjugates `mat d`, n by `ray d n`, the displacement triple Y by `vec d b`,
and the temperature h by h times the sign of d ≠ b. -/
lemma normalSign :
    normal (mat d F) (mat d C) (ray d n) (revSign (d ^^ b) h) (on3 (vec d b) Y) =
      revSign b (normal F C n h Y) := by
  cases d <;> cases b <;>
    simp [normal,traction,turn,times,pair,face,lit,mat,vec,ray,revSign,on3,Mirror.map] <;>
    ring

/-- The action of the image `(d,b)` on the components of a tone, without a change of label: the
amplitude and the temperature change sign exactly when d ≠ b, the displacement triple is transformed
by `vec d b`, and the scalar force is multiplied by (-1)^b. -/
def tone (m : Tone P T) : Tone P T :=
  ⟨on3 (revSign (d ^^ b)) m.c, on3 (vec d b) m.y,
    revSign (d ^^ b) m.heat, revSign b m.force⟩

/-- The tone `chord` built from the conjugated coefficients `mat d`, the direction `ray d n`, and
the temperature and amplitude multiplied by the sign of d ≠ b equals `tone d b` applied to the tone
built from the original data. -/
lemma chordSign :
    chord (on3 (mat d) J) (mat d C) (ray d n) (revSign (d ^^ b) h)
      (on3 (revSign (d ^^ b)) c) = tone d b (chord J C n h c) := by
  unfold chord tone
  rw [body]
  congr 1
  exact normalSign d b J.1 C n h (jetBy c (branch J n))

/-- The tone obtained from m by composing every component with the map f of the label space. -/
def pullTone (f : P → P) (m : Tone P T) : Tone P T :=
  ⟨on3 (fun g => g ∘ f) m.c,on3 (on2 (fun g => g ∘ f)) m.y,m.heat ∘ f,m.force ∘ f⟩

/-- Composition with a map f of the labels commutes with the construction `chord` of a tone from the
coefficients J and C, the fixed direction n, the temperature h and the amplitude triple c. -/
lemma chordPull (f : P → P) :
    chord (on3 (on4 (fun g => g ∘ f)) J) (on4 (fun g => g ∘ f) C)
      n (h ∘ f) (on3 (fun g => g ∘ f) c) = pullTone f (chord J C n h c) := rfl

end Reflection

namespace State

variable {s : Start} (a : State s) (d b : Bool)

/-- If a matrix field M is invariant under the matrix actions of both reflections R and S, then
composing M with the label map `imageLabel d b` and conjugating by `mat d` gives M again. -/
lemma imageMat {M : Mat a.P a.endTime}
    (r : a.groupAct.R.mat M = M) (t : a.groupAct.S.mat M = M) :
    Reflection.mat d (on4 (fun f => f ∘ a.imageLabel d b) M) = M := by
  cases d <;> cases b
  · rfl
  · have e : a.groupAct.S.mat (a.groupAct.R.mat M) = M := by rw [r,t]
    refine Eq.trans ?_ e
    simp [Mirror.Lift.mat,Mirror.Lift.field,imageLabel,on4,on2,Reflection.mat,
      revSign,Prod.ext_iff,funext_iff]
  · exact r
  · exact t

/-- If M is first translated by the core label ι core and then composed with `imageAt d b`, the
result is M composed with the reflection `imageLabel d b`, because `imageAt d b` subtracts ι core
after the reflection. -/
lemma imageShift (M : Mat a.P a.endTime) :
    on4 (fun f => f ∘ a.imageAt d b) (slides (a.ι core) M) =
      on4 (fun f => f ∘ a.imageLabel d b) M := by
  simp [imageAt,slides,slide,on4,on2,offset,funext_iff,Prod.ext_iff,add_assoc]

/-- The coefficients of the centred solution (`a.temp`, `a.path`), composed with `imageAt d b` and
conjugated by `mat d`, are the coefficients of the uncentred solution (`a.temp0`, `a.path0`). This
is stated for the deformation gradient with its two time derivatives and for the label gradient of
the net acceleration X'' - θe₂. It uses the reflection symmetries of the state. -/
lemma imageFrames :
    on3 (Reflection.mat d) (on3 (on4 (fun f => f ∘ a.imageAt d b))
      (frames a.ι a.path)) = frames a.ι a.path0 ∧
    Reflection.mat d (on4 (fun f => f ∘ a.imageAt d b) (D a.ι (net a.temp a.path))) =
      D a.ι (net a.temp0 a.path0) := by
  have r := a.groupAct.R.material_symm a.original.energy.nice a.original.heat.smooth
    a.sym.tempR a.sym.bodyR
  have t := a.groupAct.S.material_symm a.original.energy.nice a.original.heat.smooth
    a.sym.tempS a.sym.bodyS
  have j : frames a.ι a.path = on3 (slides (a.ι core)) (frames a.ι a.path0) :=
    Prod.ext (Raw.shiftFrame _ _ _) (Prod.ext (Raw.shiftD _ _ _) (Raw.shiftD _ _ _))
  have k : D a.ι (net a.temp a.path) = slides (a.ι core) (D a.ι (net a.temp0 a.path0)) :=
    Raw.shiftD a.ι (a.ι core) (net a.temp0 a.path0)
  rw [j,k]
  simp only [on3,a.imageShift]
  exact ⟨Prod.ext (a.imageMat d b r.1 t.1)
    (Prod.ext (a.imageMat d b r.2.1 t.2.1) (a.imageMat d b r.2.2.1 t.2.2.1)),
    a.imageMat d b r.2.2.2 t.2.2.2⟩

end State

namespace Insertion

variable {s : Start} {a : State s} (z : Insertion a) (d b : Bool)

/-- The tone of the carrier d in uncentred labels: the `chord` built from the coefficients of the
restricted old solution, the direction `a.rayDir d`, and the signed sums `bandHeat d` and `bandJet
d` of the two images of temperature and amplitude. -/
def bandTone := chord (frames a.ι a.path0) (D a.ι (net a.temp0 a.path0))
  (a.rayDir d) (z.bandHeat d) (z.bandJet d)

/-- The signal of the carrier d on P × ℝ, emitted by `bandTone d` with the angular profile
`bandProfile d` and its primitive `bandPrimitive d`. These angular factors are chosen by the sign of
the horizontal coordinate of the label. -/
def bandSignal := (z.bandTone d).emit (z.bandProfile d) (z.bandPrimitive d)

/-- The tone of the single image `(d,b)`: the `chord` built from the uncentred old coefficients, the
direction `a.rayDir d`, and the temperature e f and the amplitude triple of the beam, composed with
`imageAt d b` and multiplied by the sign of d ≠ b. -/
def patchTone := chord (frames a.ι a.path0) (D a.ι (net a.temp0 a.path0))
  (a.rayDir d) (revSign (d ^^ b) ((z.e • z.f) ∘ a.imageAt d b))
    (on3 (fun f => revSign (d ^^ b) (f ∘ a.imageAt d b))
      (z.beam.hit z.entry.pos (z.e • z.f)))

/-- The tone of the original wave in centred labels, built from the beam of the insertion, the
centred old coefficients, the direction `a.dir`, the amplitude `z.e` and the cutoff `z.f`. -/
def centerTone := tone z.beam (frames a.ι a.path) (D a.ι (net a.temp a.path))
  a.dir z.entry.pos z.f

/-- The tone of the image `(d,b)` is the centred tone composed with `imageAt d b` and transformed by
the signs of `Reflection.tone d b`. -/
lemma patchTone_eq :
    z.patchTone d b = Reflection.tone d b (Reflection.pullTone (a.imageAt d b) z.centerTone) := by
  have e := a.imageFrames d b
  unfold patchTone centerTone tone
  rw [← e.1,← e.2,← Reflection.chordPull,← Reflection.chordSign]
  rfl

end Insertion

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Filter Topology

namespace Reflection

variable {P : Type} {T : ℝ} (d b : Bool) (m : Tone P T)

/-- The triple `crossing`, the product of the two displacement components with its two time
derivatives, is multiplied by (-1)^d under `tone d b`. -/
lemma crossingSign : (tone d b m).crossing = on3 (revSign d) m.crossing := by
  cases d <;> cases b <;>
    simp [Tone.crossing,tone,on3,vec,parallel,acrossRow,jetMul,revSign,Prod.ext_iff] <;>
    ring_nf <;> simp

/-- The scalar `extra` = Y₀·(Y₀'' - (0,h)) of a tone is unchanged under `tone d b`. -/
lemma extraSign : (tone d b m).extra = m.extra := by
  cases d <;> cases b <;>
    simp [Tone.extra,net,forcing,tone,on3,vec,pair,revSign] <;> ring

/-- The action of the image `(d,b)` on the components of a signal, without a change of variables:
the displacement triple is transformed by `vec d b`, the temperature changes sign exactly when d ≠
b, the flux primitive triple is multiplied by (-1)^d, and the pressure primitive is unchanged. -/
def orient (σ : Signal P T) : Signal P T where
  y := on3 (vec d b) σ.y
  heat := revSign (d ^^ b) σ.heat
  flow := on3 (revSign d) σ.flow
  press := σ.press

/-- The signal obtained from σ by composing every component with the map f of P × ℝ. -/
def pullSignal (f : P × ℝ → P × ℝ) (σ : Signal P T) : Signal P T where
  y := on3 (on2 (fun g => g ∘ f)) σ.y
  heat := σ.heat ∘ f
  flow := on3 (fun g => g ∘ f) σ.flow
  press := σ.press ∘ f

/-- Let f(p,z) = (l p, q(p,z)). The tone m composed with l, together with the angular factors u ∘ f
and v ∘ f, emits the signal emitted by m, u, v composed with f. -/
lemma emitPull (l : P → P) (q : P × ℝ → ℝ) (u v : Field (P × ℝ) T) :
    let f := fun p : P × ℝ => (l p.1,q p)
    (pullTone l m).emit (u ∘ f) (v ∘ f) = pullSignal f (m.emit u v) := rfl

/-- The tone `tone d b m`, with the same angular profile u and the primitive multiplied by (-1)^b,
emits the signal `orient d b` applied to the signal emitted by m with u and v. -/
lemma emitSign (u v : Field (P × ℝ) T) :
    (tone d b m).emit u (revSign b v) = orient d b (m.emit u v) := by
  unfold Tone.emit orient
  rw [crossingSign,extraSign]
  cases d <;> cases b <;> congr 1 <;>
    simp [tone,on3,vec,veil,byScalar,upB,upV,upJ,up,on2,mark,revSign,
      Prod.ext_iff,funext_iff] <;> ring_nf <;> simp

/-- Two signals emitted by chords with the same coefficients J, C and the same direction n have
equal values at p = (q,z) if their amplitude triples and temperatures agree at the label q and their
angular profiles and primitives agree at p. -/
lemma view_chord {J : Tensor P T} {C : Mat P T} {n : Plane}
    {c k : Jet P T} {h g : Field P T} {u v x y : Field (P × ℝ) T}
    {p : P × ℝ}
    (i : on3 (fun f => f p.1) c = on3 (fun f => f p.1) k)
    (j : h p.1 = g p.1) (e : u p = x p) (f : v p = y p) :
    view p ((chord J C n h c).emit u v) = view p ((chord J C n g k).emit x y) := by
  simp only [on3,Prod.mk.injEq] at i
  simp only [view,Tone.emit,chord,normal,traction,turn,times,face,jetBy,jetMul,rows,
    parallel,acrossRow,Tone.extra,Tone.crossing,net,forcing,pair,veil,mark,halfSq,
    atVector,byScalar,upB,upJ,upV,up,on3,on2,
    Prod.fst_sub,Prod.snd_sub,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,
    i.1,i.2.1,i.2.2,j,e,f]

/-- The signal emitted by a chord vanishes in all its components at p = (q,z) if the amplitude
triple and the temperature vanish at the label q, whatever the angular factors are. -/
lemma view_zero {J : Tensor P T} {C : Mat P T} {n : Plane}
    {c : Jet P T} {h : Field P T} {u v : Field (P × ℝ) T} {p : P × ℝ}
    (i : on3 (fun f => f p.1) c = 0) (j : h p.1 = 0) :
    view p ((chord J C n h c).emit u v) = 0 := by
  have l : c.1 p.1 = 0 := congrArg Prod.fst i
  have k : c.2.1 p.1 = 0 := congrArg (fun t => t.2.1) i
  have b' : c.2.2 p.1 = 0 := congrArg (fun t => t.2.2) i
  simp [view,Tone.emit,chord,normal,traction,turn,times,face,jetBy,jetMul,rows,
    parallel,acrossRow,Tone.extra,Tone.crossing,net,forcing,pair,veil,mark,halfSq,
    atVector,byScalar,upB,upJ,upV,up,on3,on2,l,k,b',j,Prod.ext_iff]

end Reflection

namespace Insertion

open Reflection

variable {s : Start} {a : State s} (z : Insertion a) (d b : Bool)

private lemma emitImage (m : Tone a.P a.endTime) (u v : Field (a.P × ℝ) a.endTime) :
    (Reflection.tone d b (pullTone (a.imageAt d b) m)).emit
      (u ∘ a.imageArg d b) (revSign b (v ∘ a.imageArg d b)) =
      a.imageSignal d b (m.emit u v) := by
  rw [emitSign]
  have e : (pullTone (a.imageAt d b) m).emit (u ∘ a.imageArg d b) (v ∘ a.imageArg d b) =
      pullSignal (a.imageArg d b) (m.emit u v) :=
    emitPull m (a.imageAt d b) (fun p => (a.imageArg d b p).2) u v
  rw [e]
  rfl

/-- The tone `patchTone d b`, with the wave profile ψ composed with `imageArg d b` and the primitive
Ψ composed with `imageArg d b` and multiplied by (-1)^b, emits the reflected signal `patchSignal d
b`. -/
lemma patchEmit :
    (z.patchTone d b).emit (z.ψ ∘ a.imageArg d b) (revSign b (z.Ψ ∘ a.imageArg d b)) =
      z.patchSignal d b := by
  rw [z.patchTone_eq]
  exact emitImage (a:=a) d b z.centerTone z.ψ z.Ψ

/-- At every label outside the mask `a.disk z.k` of the insertion, the temperature amplitude e f and
the amplitude triple of the beam (amplitude and its two time derivatives) vanish at all times. -/
lemma cold {p : a.P} (u : p ∉ a.disk z.k) :
    (z.e • z.f) p = 0 ∧
      on3 (fun g => g p) (z.beam.hit z.entry.pos (z.e • z.f)) = 0 := by
  have j : Inside (a.disk z.k) (z.e • z.f) := by
    intro r w
    rw [Pi.smul_apply,z.sh.ing.support r w,smul_zero]
  have e : Inside (a.disk z.k) (z.beam.horizontal * (z.e • z.f)) := by
    intro r w
    rw [Pi.mul_apply,j r w,mul_zero]
  have h := answer_vanish (z.beam.first z.entry.pos) e
  exact ⟨j p u,Prod.ext (h.a p u) (Prod.ext (h.b p u) (h.c p u))⟩

/-- All components of the image `(d,b)` of the wave vanish at (q,z) if `imageAt d b q` lies outside
the mask `a.disk z.k`. -/
lemma patchOff {p : a.P × ℝ} (u : a.imageAt d b p.1 ∉ a.disk z.k) :
    view p (z.patchSignal d b) = 0 := by
  rw [← z.patchEmit]
  obtain ⟨e,h⟩ := z.cold u
  unfold patchTone
  apply view_zero
  · simp only [on3,revSign_at,Function.comp_apply]
    change on3 (revSign (d ^^ b)) (on3 (fun g => g (a.imageAt d b p.1))
      (z.beam.hit z.entry.pos (z.e • z.f))) = _
    rw [h]
    simp [on3,revSign_zero,Prod.ext_iff]
  simp only [revSign_at,Function.comp_apply,e,revSign_zero]

/-- If `imageAt d b p` lies in the mask `a.disk z.k`, then (-1)^b times the horizontal coordinate of
the physical label π p is positive. Thus the images with b = false lie in the right half-plane and
those with b = true in the left half-plane. -/
lemma hitAxis {p : a.P} (u : a.imageAt d b p ∈ a.disk z.k) :
    0 < revSign b (a.π p).1 := by
  have e := (insideOn a.hist.anchor (a.patch z.k) (p:=a.imageLabel d b p) u).1
  cases d <;> cases b <;>
    simpa [State.imageLabel,Mirror.Lift.anchor,Mirror.map,revSign] using e

/-- At every point of P × ℝ the values of the carrier signal `bandSignal d` are the sum of the
values of its two images `patchSignal d false` and `patchSignal d true`. At each point at least one
of the two images vanishes, and the angular factors of the carrier are those of the other image. -/
lemma views (p : a.P × ℝ) :
    view p (z.bandSignal d) = view p (z.patchSignal d false) + view p (z.patchSignal d true) := by
  by_cases h : 0 < (a.π p.1).1
  · have u : a.imageAt d true p.1 ∉ a.disk z.k :=
      fun j => not_lt.mpr (neg_nonpos.mpr h.le) (z.hitAxis d true j)
    rw [z.patchOff d true u,add_zero,← z.patchEmit]
    obtain ⟨e,k⟩ := z.cold u
    simp only [on3,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at k
    unfold bandSignal bandTone patchTone
    apply view_chord
    · cases d <;> simp [bandJet,State.signedSum,on3,revSign,k.1,k.2.1,k.2.2]
    · cases d <;> simp [bandHeat,State.signedSum,revSign,e]
    · simp [bandProfile,State.chooseAngle,h]
    · simp [bandPrimitive,State.chooseSlope,h,revSign]
  have u : a.imageAt d false p.1 ∉ a.disk z.k := fun j => h (z.hitAxis d false j)
  rw [z.patchOff d false u,zero_add,← z.patchEmit]
  obtain ⟨e,k⟩ := z.cold u
  simp only [on3,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at k
  unfold bandSignal bandTone patchTone
  apply view_chord
  · cases d <;> simp [bandJet,State.signedSum,on3,revSign,k.1,k.2.1,k.2.2]
  · cases d <;> simp [bandHeat,State.signedSum,revSign,e]
  · simp [bandProfile,State.chooseAngle,h]
  · simp [bandPrimitive,State.chooseSlope,h,revSign]

end Insertion

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Insertion

noncomputable section

open Endpoint

variable {s : Start} {a : State s} (z : Insertion a) (d b : Bool)

/-- The displacement, velocity, acceleration and temperature of each image `patchSignal d b` are C^∞
functions of the label and the angle. -/
lemma patchReg : Nice (z.patchSignal d b).y ∧ Reg (z.patchSignal d b).heat := by
  have h := z.flight.main.size
  have r (c : Bool) {f : Field (a.P × ℝ) a.endTime} (g : Reg f) :
      Reg (revSign c (f ∘ a.imageArg d b)) := by
    have k := g.comp (a.imageSmooth d b)
    cases c
    · exact k
    · exact k.neg
  exact ⟨⟨⟨r _ h.y.a.x.reg,r _ h.y.a.y.reg⟩,⟨r _ h.y.b.x.reg,r _ h.y.b.y.reg⟩,
    ⟨r _ h.y.c.x.reg,r _ h.y.c.y.reg⟩⟩,r _ h.heat.reg⟩

/-- The displacement, velocity, acceleration and temperature of the carrier signal `bandSignal d`
are C^∞ functions of the label and the angle, although the angular factors `bandProfile d` and
`bandPrimitive d` may jump where the horizontal coordinate of the label vanishes. -/
lemma bandReg : Nice (z.bandSignal d).y ∧ Reg (z.bandSignal d).heat := by
  have u := z.patchReg d false
  have v := z.patchReg d true
  have e : (z.bandSignal d).y = (z.patchSignal d false).y + (z.patchSignal d true).y := by
    have h (p : a.P × ℝ) := congrArg Prod.fst (z.views d p)
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) <;> funext p
    · exact congrArg (fun t => t.1.1) (h p)
    · exact congrArg (fun t => t.1.2) (h p)
    · exact congrArg (fun t => t.2.1.1) (h p)
    · exact congrArg (fun t => t.2.1.2) (h p)
    · exact congrArg (fun t => t.2.2.1) (h p)
    · exact congrArg (fun t => t.2.2.2) (h p)
  have f : (z.bandSignal d).heat = (z.patchSignal d false).heat + (z.patchSignal d true).heat :=
    funext fun p => congrArg (fun t => t.2.1) (z.views d p)
  rw [e,f]
  exact ⟨u.1.add v.1,u.2.add v.2⟩

/-- If the product of `bandProfile d` with a field f of the old label is C^∞ on P × ℝ, then its
derivative in the new angle is `bandSlope d` times f. -/
lemma bandDz (f : Field a.P a.endTime) (r : Reg (z.bandProfile d * up f)) :
    dz (z.bandProfile d * up f) = z.bandSlope d * up f := by
  funext p
  exact (dz_at r p.1 p.2).unique ((z.bandDerivative d p.1 p.2).mul_const (f p.1))

/-- The leading coefficients of the carrier signal. Its leading deformation gradient with time
derivatives is the old one plus the angular slope `bandSlope d` times `bandBody d` ⊗ n, and its
leading gradient of the net acceleration is the old one plus `bandSlope d` times `bandNet d` ⊗ n,
where n = `a.rayDir d`. -/
lemma bandStar :
    (z.bandSignal d).flowStar a.ι a.path0 (a.rayDir d) =
      Split.star (frames a.ι a.path0) (z.bandBody d) (a.rayDir d) (z.bandSlope d) ∧
    (z.bandSignal d).netStar a.ι a.temp0 a.path0 (a.rayDir d) =
      Split.stress (D a.ι (net a.temp0 a.path0)) (z.bandNet d) (a.rayDir d) (z.bandSlope d) := by
  obtain ⟨k,w⟩ := z.bandReg d
  let Y := z.bandBody d
  have e : dzB (z.bandSignal d).y = veil (z.bandSlope d) (upB Y) :=
    Prod.ext (Prod.ext (z.bandDz d Y.1.1 k.a.x) (z.bandDz d Y.1.2 k.a.y))
      (Prod.ext (Prod.ext (z.bandDz d Y.2.1.1 k.b.x) (z.bandDz d Y.2.1.2 k.b.y))
        (Prod.ext (z.bandDz d Y.2.2.1 k.c.x) (z.bandDz d Y.2.2.2 k.c.y)))
  have h : dz (z.bandSignal d).heat = z.bandSlope d * up (z.bandHeat d) :=
    z.bandDz d _ w
  rw [Signal.flowStar,Signal.netStar,dz_net k.c w,e,h,net_veil]
  exact ⟨rfl,rfl⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Insertion

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint

namespace Insertion

variable {s : Start} {a : State s} (z : Insertion a) (d b : Bool)

set_option linter.flexible false in
-- `simp` treats the reflections and components at once and leaves goals for the closing steps.
/-- The momentum defect of the image `patchSignal d b` is the momentum defect of the original wave
transformed by `imageVec d b`. Both defects are taken with the embedding `a.ι` and the wavelength
`a.wave`. -/
lemma patchError :
    (z.patchSignal d b).error a.ι a.wave = a.imageVec d b (z.signal.error a.ι a.wave) := by
  have h := z.flight.main.size
  have e := h.y.a.x.reg
  have f := h.y.a.y.reg
  have w := h.press.reg
  cases d <;> cases b <;> apply Prod.ext <;> funext p <;>
    simp [Signal.error,Signal.force,patchSignal,State.imageSignal,State.imageVec,
      grad,D,dx,dy,net,forcing,times,turn,pair,on3,revSign,col_neg,
      a.imageDX _ _ e,a.imageDY _ _ e,a.imageDX _ _ f,a.imageDY _ _ f,
      a.imageDX _ _ w,a.imageDY _ _ w] <;>
      ext t <;> simp <;> ring_nf
  simp

end Insertion

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Insertion

noncomputable section

open Endpoint

variable {s : Start} {a : State s} (z : Insertion a) (d b : Bool)

set_option linter.flexible false in
-- `simp` treats the reflections and components at once and leaves goals for the closing steps.
/-- The flux defect of the image `patchSignal d b`, together with its two time derivatives, is the
flux defect of the original wave transformed by `imageVec d b`. Both defects are taken with the
embedding `a.ι` and the wavelength `a.wave`. -/
lemma patchDefect :
    (z.patchSignal d b).defect a.ι a.wave =
      on3 (a.imageVec d b) (z.signal.defect a.ι a.wave) := by
  have h := z.flight.main.size
  have e := h.y.a.y.reg
  have f := h.y.b.y.reg
  have g := h.y.c.y.reg
  have i := h.flow.a.reg
  have j := h.flow.b.reg
  have k := h.flow.c.reg
  cases d <;> cases b <;>
    simp [Signal.defect,Signal.drift,patchSignal,State.imageSignal,State.imageVec,
      coil,stream,grad,dx,dy,perp,jetFlux,rows,parallel,acrossRow,jetMul,jetCol,
      on3,revSign,col_neg,Prod.ext_iff,funext_iff,
      a.imageDX _ _ e,a.imageDY _ _ e,a.imageDX _ _ f,a.imageDY _ _ f,
      a.imageDX _ _ g,a.imageDY _ _ g,a.imageDX _ _ i,a.imageDY _ _ i,
      a.imageDX _ _ j,a.imageDY _ _ j,a.imageDX _ _ k,a.imageDY _ _ k] <;>
    (repeat' first | apply And.intro | intro) <;>
    simp only [smul_sub,smul_add,smul_neg] <;> abel

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Insertion
