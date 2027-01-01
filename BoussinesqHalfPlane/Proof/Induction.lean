/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Patches

/-!
# Expansion of the trial and the induction step

The trial made of four reflected packets is expanded on the two carriers, and the induction over the
depth is closed. `Insertion.trial_decomposition` writes the trial, including its quadratic defects,
as the join of two trials that each depend on one new angle. The defects add exactly because near
every label one of the two images on a carrier vanishes identically. `Insertion.trialFlow` and
`Insertion.trialStress` expand the coefficients of the trial as the joint leading part plus a small
factor times a normalized remainder.

`Start.RegularOld.signal`, `Start.RegularOld.defects` and `Start.RegularOld.near` place the
normalized trial increment, the amplified defects and these remainders in the class of the next
deck. Together with the bounds for the joint principal operator and its repair on the full and on
shorter time intervals they give `Start.singleStep`, which holds for every start and every depth and
has no further hypothesis.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Mirror

variable {P Q : Type} {T : ℝ}

namespace Raw

/-- The raw trial with base temperature θ and base displacement triple X, perturbation δh and δY,
flux defect U and momentum defect E: the quadruple (θ + δh, X + δY, U, E). -/
def packet (θ : Field P T) (X : Body P T) (δ : ℝ) (h : Field P T) (Y U : Body P T)
    (E : Vec P T) : Raw P T := ⟨θ+δ • h,X+δ • Y,U,E⟩

/-- The join of two packets over the same base (θ,X) and with the same factor δ is the packet whose
perturbations and defects are the sums: h + g, Y + V, U + W and E + F. -/
lemma packet_sum (θ : Field P T) (X : Body P T) (δ : ℝ) (h g : Field P T)
    (Y V U W : Body P T) (E F : Vec P T) :
    join θ X (packet θ X δ h Y U E) (packet θ X δ g V W F) =
      packet θ X δ (h+g) (Y+V) (U+W) (E+F) := by
  unfold join packet
  simp only [smul_add]
  congr 1 <;> abel

variable [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : Axis} {ι : Hom Plane P} {π : Hom P Plane}
    {θ : Field P T} {X : Body P T}

/-- Let l be a lift of the reflection R or S to the label space. If the base temperature θ and the
base displacement triple X are invariant under l, then l maps the packet over (θ,X) to the packet
over (θ,X) whose perturbations and defects are transformed by l. The temperature perturbation h
acquires the sign `sy m` with which the reflection acts on the second coordinate. -/
lemma packet_act (l : Lift m ι π)
    (i : sy m • l.field θ = θ) (j : l.body X = X)
    (δ : ℝ) (h : Field P T) (Y U : Body P T) (E : Vec P T) :
    (packet θ X δ h Y U E).act l =
    packet θ X δ (sy m • l.field h) (l.body Y) (l.body U) (l.vec E) := by
  have e : l.field (θ+δ • h) = l.field θ+δ • l.field h := rfl
  have f (v : Vec P T) : l.vec (δ • v) = δ • l.vec v := by
    cases m <;> simp [Lift.vec,Lift.field,sx,sy,Prod.ext_iff,funext_iff]
  have q : l.body (δ • Y) = δ • l.body Y := by
    simp only [Lift.body,on3,Prod.smul_fst,Prod.smul_snd,f]
    rfl
  simp only [packet,act,e,smul_add,i,smul_comm (sy m) δ,l.body_sum,j,q]

end Raw

/-- The projection from (P × ℝ) × ℝ to P × ℝ that keeps the label and one of the two new angles: the
first angle if d is false, the second if d is true. -/
def selectDrop (d : Bool) : (P × ℝ) × ℝ → P × ℝ :=
  if d then Balance.secondDrop else Balance.firstDrop

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The raw trial on the deck with both new angles made from a signal σ that depends on one of them.
The base (θ,X) is lifted to be independent of both angles; the perturbation and the flux and
momentum defects of σ, taken with embedding ι and wavelength δ, are composed with `selectDrop d`. -/
def lifted (ι : Hom Plane P) (θ : Field P T) (X : Body P T) (δ : ℝ) (d : Bool)
    (σ : Signal P T) :=
  Raw.packet (up (up θ)) (upB (upB X)) δ (σ.heat ∘ selectDrop d)
    (on3 (Balance.liftV (selectDrop d)) σ.y)
    (on3 (Balance.liftV (selectDrop d)) (σ.defect ι δ))
    (Balance.liftV (selectDrop d) (σ.error ι δ))

/-- The trial `lifted` consists of the one-angle trial temperature θ + δh, the one-angle trial path
X + δY and the two defects of σ, each composed with `selectDrop d`. -/
lemma lifted_eq (ι : Hom Plane P) (θ : Field P T) (X : Body P T) (δ : ℝ) (d : Bool)
    (σ : Signal P T) :
    lifted ι θ X δ d σ =
      ⟨σ.temp θ δ ∘ selectDrop d, on3 (Balance.liftV (selectDrop d)) (σ.path X δ),
      on3 (Balance.liftV (selectDrop d)) (σ.defect ι δ),
      Balance.liftV (selectDrop d) (σ.error ι δ)⟩ := by
  cases d <;> rfl

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Mirror

private lemma diagA {A : Type} [AddCommGroup A] (u v w y z : A) :
    u + v - z + (w + y - z) - z = u + y - z + (v + w - z) - z := by abel

private lemma diagB {A : Type} [AddCommGroup A] (u v w y : A) :
    u + v + (w + y) = u + y + (v + w) := by abel

namespace Raw

/-- Joins over a common base (θ,X) can be regrouped: the join of `join u v` and `join w y` equals
the join of `join u y` and `join v w`. -/
lemma diagonal {P : Type} {T : ℝ} (θ : Field P T) (X : Body P T) (u v w y : Raw P T) :
    join θ X (join θ X u v) (join θ X w y) = join θ X (join θ X u y) (join θ X v w) := by
  unfold join
  congr 1
  · exact diagA u.heat v.heat w.heat y.heat θ
  · exact diagA u.path v.path w.path y.path X
  · exact diagB u.flux v.flux w.flux y.flux
  · exact diagB u.err v.err w.err y.err

end Raw

variable {s : Start} (a : State s)

namespace State

/-- The raw trial on the deck with both new angles that carries only the image `(d,b)` of the signal
σ. Its base is the restricted old solution, its perturbation factor is `a.wave`, and the
perturbations and defects of σ are composed with `selectDrop d` followed by `imageArg d b` and
multiplied by the signs of the reflection. -/
def rawCell (d b : Bool) (σ : Signal a.P a.endTime) :=
  let l := selectDrop (P:=a.P) d
  let f := a.imageArg d b ∘ l
  let v := fun x : Vec (a.P × ℝ) a.endTime =>
    (revSign b (x.1 ∘ f),revSign (d ^^ b) (x.2 ∘ f))
  Raw.packet (up (up a.temp0)) (upB (upB a.path0)) a.wave
    (revSign (d ^^ b) (σ.heat ∘ f)) (on3 v σ.y)
    (on3 v (σ.defect a.ι a.wave)) (v (σ.error a.ι a.wave))

end State

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.State

noncomputable section

open Endpoint Mirror

variable {s : Start} (a : State s) (σ : Signal a.P a.endTime)

/-- The first packet `moved`, inserted in centred labels and translated back to the original labels,
is the cell `rawCell false false`. -/
lemma rawMoved :
    moved a.ι a.Γ a.dir a.wave a.temp0 a.path0 σ = a.rawCell false false σ := by
  let l := fun p : (a.P × ℝ) × ℝ => a.imageArg false false p.1
  let w := a.ι core
  have e (f : Field a.P a.endTime) : up (offset w f) ∘ l = up (up f) := by
    funext p
    change f (p.1.1 + -w + w) = f p.1.1
    rw [add_assoc,neg_add_cancel,add_zero]
  have j (x : Vec a.P a.endTime) :
      Balance.liftV l (upV (slide w x)) = upV (upV x) :=
    Prod.ext (e x.1) (e x.2)
  have k (X : Body a.P a.endTime) :
      on3 (Balance.liftV l) (upB (on3 (slide w) X)) = upB (upB X) :=
    Prod.ext (j X.1) (Prod.ext (j X.2.1) (j X.2.2))
  change Raw.packet (up (offset w a.temp0) ∘ l)
      (on3 (Balance.liftV l) (upB (on3 (slide w) a.path0))) a.wave
      (σ.heat ∘ l) (on3 (Balance.liftV l) σ.y)
      (on3 (Balance.liftV l) (σ.defect a.ι a.wave)) (Balance.liftV l (σ.error a.ι a.wave)) = _
  rw [e,k]
  rfl

/-- The lifted reflection R, which also exchanges the two new angles, maps the cell `(false,false)`
to the cell `(true,false)`. -/
lemma rawR : (a.rawCell false false σ).act (a.groupAct.extend a.dir a.wave).R =
    a.rawCell true false σ := by
  have u := a.sym.extend a.dir a.wave
  unfold rawCell
  rw [Raw.packet_act _ u.tempR u.bodyR]
  simp [Raw.packet,Mirror.sx,Mirror.sy,Mirror.Lift.body,Mirror.Lift.vec,
    Mirror.Lift.field,Actions.extend,Mirror.Lift.extend,Mirror.Lift.swap_val,
    on3,revSign,selectDrop,Balance.firstDrop,Balance.secondDrop,imageArg,imageAt,imageLabel,
    Function.comp_def]

/-- The lifted reflection S, which also exchanges the two new angles and reverses their signs, maps
the cell `(d,false)` to the cell `(!d,true)`. -/
lemma rawS (d : Bool) : (a.rawCell d false σ).act (a.groupAct.extend a.dir a.wave).S =
    a.rawCell (!d) true σ := by
  have u := a.sym.extend a.dir a.wave
  unfold rawCell
  rw [Raw.packet_act _ u.tempS u.bodyS]
  cases d <;>
    simp [Raw.packet,Mirror.sx,Mirror.sy,Mirror.Lift.body,Mirror.Lift.vec,
      Mirror.Lift.field,Actions.extend,Mirror.Lift.extend,Mirror.Lift.swap_val,
      on3,revSign,selectDrop,Balance.firstDrop,Balance.secondDrop,imageArg,imageAt,imageLabel,
      funext_iff,Function.comp_def]

/-- The joint trial of the four reflected packets is the join of two trials, one for each carrier:
the join of the cells `(false,false)` and `(false,true)`, which depend on the first new angle, and
the join of the cells `(true,false)` and `(true,true)`, which depend on the second. -/
lemma rawDiagonal :
    jointTrial a.groupAct a.dir a.wave a.temp0 a.path0 σ =
      let merge := Raw.join (up (up a.temp0)) (upB (upB a.path0))
      merge (merge (a.rawCell false false σ) (a.rawCell false true σ))
        (merge (a.rawCell true false σ) (a.rawCell true true σ)) := by
  have u := a.sym.extend a.dir a.wave
  unfold jointTrial four Raw.twice
  rw [a.rawMoved,a.rawR,Raw.act_join _ _ u.tempS u.bodyS,a.rawS,a.rawS,Raw.diagonal]
  rfl

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.State

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Filter Topology

namespace Reflection

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : ℝ}

/-- The values at the point p of the flux defect of σ, with its two time derivatives, and of the
momentum defect of σ, taken with embedding ι and wavelength δ. -/
def residual (ι : Hom Plane P) (δ : ℝ) (p : P × ℝ) (σ : Signal P T) :=
  (on3 (fun x => atVector x p) (σ.defect ι δ),atVector (σ.error ι δ) p)

/-- The type of the values recorded by `view`: the displacement triple, the temperature, the flux
primitive triple and the pressure primitive, each scalar being a continuous path on [0,T]. -/
abbrev Value (T : ℝ) := Triple (Duo (Line T)) × Line T × Triple (Line T) × Line T

/-- If two signals have the same values at all points of a neighbourhood of p, then their flux and
momentum defects at p agree. -/
lemma residual_congr (ι : Hom Plane P) (δ : ℝ) {p : P × ℝ} {σ τ : Signal P T}
    (h : (fun q => view q σ) =ᶠ[𝓝 p] (fun q => view q τ)) :
    residual ι δ p σ = residual ι δ p τ := by
  have g (f : Value T → Line T) (v : P × ℝ) :
      column v (fun q => f (view q σ)) p = column v (fun q => f (view q τ)) p := by
    have u : (fun q => f (view q σ)) =ᶠ[𝓝 p] (fun q => f (view q τ)) := by
      filter_upwards [h] with q e
      exact congrArg f e
    unfold column
    rw [u.fderiv_eq]
  have i : view p σ = view p τ := h.eq_of_nhds
  have x (v : P × ℝ) : column v σ.y.1.1 p = column v τ.y.1.1 p := g (fun t => t.1.1.1) v
  have a (v : P × ℝ) : column v σ.y.1.2 p = column v τ.y.1.2 p := g (fun t => t.1.1.2) v
  have b (v : P × ℝ) : column v σ.y.2.1.2 p = column v τ.y.2.1.2 p := g (fun t => t.1.2.1.2) v
  have c (v : P × ℝ) : column v σ.y.2.2.2 p = column v τ.y.2.2.2 p := g (fun t => t.1.2.2.2) v
  have e (v : P × ℝ) : column v σ.flow.1 p = column v τ.flow.1 p := g (fun t => t.2.2.1.1) v
  have f (v : P × ℝ) : column v σ.flow.2.1 p = column v τ.flow.2.1 p := g (fun t => t.2.2.1.2.1) v
  have j (v : P × ℝ) : column v σ.flow.2.2 p = column v τ.flow.2.2 p := g (fun t => t.2.2.1.2.2) v
  have k (v : P × ℝ) : column v σ.press p = column v τ.press p := g (fun t => t.2.2.2) v
  simp only [view,on3,atVector,Prod.mk.injEq] at i
  simp only [residual,Signal.defect,Signal.error,Signal.drift,Signal.force,jetFlux,coil,
    jetMul,jetCol,parallel,acrossRow,rows,stream,grad,dx,dy,perp,turn,D,times,pair,net,forcing,
    atVector,on3,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,
    Prod.snd_sub,Prod.fst_neg,Prod.snd_neg,Pi.smul_apply,Pi.neg_apply,Pi.add_apply,Pi.sub_apply,
    Pi.mul_apply,x,a,b,c,e,f,j,k,i.1.1.1,i.1.2.1.1,i.1.2.2.1,i.1.2.2.2,i.2.1]

/-- If all components of a signal vanish in a neighbourhood of p, then its flux and momentum defects
at p are zero. -/
lemma residual_zero (ι : Hom Plane P) (δ : ℝ) {p : P × ℝ} {σ : Signal P T}
    (h : (fun q => view q σ) =ᶠ[𝓝 p] 0) :
    residual ι δ p σ = 0 := by
  let τ : Signal P T := ⟨0,0,0,0⟩
  rw [residual_congr (τ:=τ) ι δ h]
  simp [τ,residual,Signal.defect,Signal.error,Signal.drift,Signal.force,jetFlux,coil,
    jetMul,jetCol,parallel,acrossRow,rows,stream,grad,dx,dy,perp,turn,D,times,pair,net,forcing,
    atVector,on3,col_zero,Prod.ext_iff]

/-- If the values of σ are everywhere the sum of those of τ and κ, and at least one of τ and κ
vanishes in a neighbourhood of p, then the defects of σ at p are the sum of the defects of τ and κ
at p, although the defects are quadratic in the signal. -/
lemma residual_sum (ι : Hom Plane P) (δ : ℝ) {σ τ κ : Signal P T}
    (p : P × ℝ) (h : ∀ q, view q σ = view q τ + view q κ)
    (u : ((fun q => view q τ) =ᶠ[𝓝 p] 0) ∨ ((fun q => view q κ) =ᶠ[𝓝 p] 0)) :
    residual ι δ p σ = residual ι δ p τ + residual ι δ p κ := by
  rcases u with x | x
  · rw [residual_zero (σ:=τ) ι δ x,zero_add]
    apply residual_congr
    filter_upwards [x] with q e
    exact (h q).trans (by rw [show view q τ = 0 from e,zero_add])
  rw [residual_zero (σ:=κ) ι δ x,add_zero]
  apply residual_congr
  filter_upwards [x] with q e
  exact (h q).trans (by rw [show view q κ = 0 from e,add_zero])

end Reflection

/-- If at every point both the values and the defects of σ are the sums of those of τ and κ, then
the join over (θ,X) of the lifted trials of τ and κ, for the same angle d, is the lifted trial of
σ. -/
lemma lifted_add {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : ℝ}
    (ι : Hom Plane P) (θ : Field P T) (X : Body P T) (δ : ℝ) (d : Bool)
    (σ τ κ : Signal P T)
    (h : ∀ p, Reflection.view p σ = Reflection.view p τ + Reflection.view p κ)
    (i : ∀ p, Reflection.residual ι δ p σ =
      Reflection.residual ι δ p τ + Reflection.residual ι δ p κ) :
    Raw.join (up (up θ)) (upB (upB X)) (lifted ι θ X δ d τ) (lifted ι θ X δ d κ) =
      lifted ι θ X δ d σ := by
  unfold lifted
  rw [Raw.packet_sum]
  have v (x y z : Vec (P × ℝ) T)
      (j : ∀ p, atVector x p = atVector y p + atVector z p) :
      Balance.liftV (selectDrop d) y + Balance.liftV (selectDrop d) z =
      Balance.liftV (selectDrop d) x :=
    Prod.ext (funext fun p => congrArg Prod.fst (j (selectDrop d p)).symm)
      (funext fun p => congrArg Prod.snd (j (selectDrop d p)).symm)
  have w (x y z : Body (P × ℝ) T)
      (j : ∀ p, on3 (fun x => atVector x p) x =
        on3 (fun x => atVector x p) y + on3 (fun x => atVector x p) z) :
      on3 (Balance.liftV (selectDrop d)) y + on3 (Balance.liftV (selectDrop d)) z =
      on3 (Balance.liftV (selectDrop d)) x :=
    Prod.ext (v x.1 y.1 z.1 fun p => congrArg Prod.fst (j p))
      (Prod.ext (v x.2.1 y.2.1 z.2.1 fun p => congrArg (fun e => e.2.1) (j p))
        (v x.2.2 y.2.2 z.2.2 fun p => congrArg (fun e => e.2.2) (j p)))
  congr 1
  · exact funext fun p => congrArg (fun e => e.2.1) (h (selectDrop d p)).symm
  · exact w σ.y τ.y κ.y fun p => congrArg Prod.fst (h p)
  · exact w _ _ _ fun p => congrArg Prod.fst (i p)
  · exact v _ _ _ fun p => congrArg Prod.snd (i p)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Filter Topology

namespace Insertion

open Reflection

variable {s : Start} {a : State s} (z : Insertion a) (d b : Bool)

/-- If `imageAt d b q` lies outside the mask `a.disk z.k`, then the image `patchSignal d b` vanishes
in a whole neighbourhood of (q,z), because the mask is closed. -/
lemma patchGone {p : a.P × ℝ} (u : a.imageAt d b p.1 ∉ a.disk z.k) :
    (fun q => view q (z.patchSignal d b)) =ᶠ[𝓝 p] 0 := by
  have c : Continuous (fun q : a.P × ℝ => a.imageAt d b q.1) :=
    ((a.imageLabel d b).continuous.comp continuous_fst).add continuous_const
  have e : ∀ᶠ q in 𝓝 p, a.imageAt d b q.1 ∉ a.disk z.k :=
    c.continuousAt.eventually (z.flight.closed.isOpen_compl.eventually_mem u)
  exact e.mono fun q j => z.patchOff d b j

/-- At every point the flux and momentum defects of the carrier signal `bandSignal d` are the sums
of the defects of its two images. -/
lemma residuals (p : a.P × ℝ) :
    residual a.ι a.wave p (z.bandSignal d) =
    residual a.ι a.wave p (z.patchSignal d false) +
    residual a.ι a.wave p (z.patchSignal d true) := by
  apply residual_sum _ _ _ (z.views d)
  by_cases e : 0 < (a.π p.1).1
  · exact Or.inr (z.patchGone d true fun j =>
      not_lt.mpr (neg_nonpos.mpr e.le) (z.hitAxis d true j))
  exact Or.inl (z.patchGone d false fun j => e (z.hitAxis d false j))

private lemma liftedImage (σ : Signal a.P a.endTime)
    (hd : (a.imageSignal d b σ).defect a.ι a.wave =
      on3 (a.imageVec d b) (σ.defect a.ι a.wave))
    (he : (a.imageSignal d b σ).error a.ι a.wave =
      a.imageVec d b (σ.error a.ι a.wave)) :
    a.rawCell d b σ = lifted a.ι a.temp0 a.path0 a.wave d (a.imageSignal d b σ) := by
  unfold lifted
  rw [hd,he]
  cases d <;> cases b <;> rfl

/-- The cell `rawCell d b` of the wave of the insertion equals the lifted trial of the one-angle
signal `patchSignal d b`, including its defects. -/
lemma liftedPatch : a.rawCell d b z.signal =
    lifted a.ι a.temp0 a.path0 a.wave d (z.patchSignal d b) :=
  liftedImage (a:=a) d b z.signal (z.patchDefect d b) (z.patchError d b)

/-- The join of the two cells `(d,false)` and `(d,true)` on one carrier is the lifted trial of the
carrier signal `bandSignal d`, including its defects. -/
lemma liftedBand :
    Raw.join (up (up a.temp0)) (upB (upB a.path0))
      (a.rawCell d false z.signal) (a.rawCell d true z.signal) =
    lifted a.ι a.temp0 a.path0 a.wave d (z.bandSignal d) := by
  rw [z.liftedPatch,z.liftedPatch]
  exact lifted_add _ _ _ _ _ _ _ _ (z.views d) (z.residuals d)

/-- The trial `z.data` made of four reflected packets, including its flux and momentum defects, is
the join over the old solution of two lifted trials. The first is built from `bandSignal false` and
depends only on the first new angle, the second from `bandSignal true` and depends only on the
second. The identity is exact. -/
theorem trial_decomposition :
    z.data = Raw.join (up (up a.temp0)) (upB (upB a.path0))
      (lifted a.ι a.temp0 a.path0 a.wave false (z.bandSignal false))
      (lifted a.ι a.temp0 a.path0 a.wave true (z.bandSignal true)) := by
  rw [← z.liftedBand,← z.liftedBand]
  exact a.rawDiagonal z.signal

end Insertion

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Balance

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {T μ d : ℝ}

section

variable
    {θ : Field P T} {X Y Z : Body P T} {η τ : Field P T}

/-- For smooth displacement triples X, Y, Z, the deformation gradient I + DX, with its two time
derivatives, of X + Y - Z is that of X plus that of Y minus that of Z. -/
lemma joinFrames (ι : Hom Plane P) (x : Nice X) (y : Nice Y) (z : Nice Z) :
    frames ι (X+Y-Z) = frames ι X + frames ι Y - frames ι Z := by
  have f : frame ι (X.1+Y.1-Z.1) = frame ι X.1 + frame ι Y.1 - frame ι Z.1 := by
    unfold frame
    rw [D_sub ι (x.a.add y.a) z.a,D_add ι x.a y.a]
    abel
  refine Prod.ext f (Prod.ext ?_ ?_)
  · exact (D_sub ι (x.b.add y.b) z.b).trans
      (congrArg (· - D ι Z.2.1) (D_add ι x.b y.b))
  exact (D_sub ι (x.c.add y.c) z.c).trans
    (congrArg (· - D ι Z.2.2) (D_add ι x.c y.c))

/-- For smooth temperatures θ, η, τ and smooth displacement triples X, Y, Z, the gradient of the net
acceleration of (θ + η - τ, X + Y - Z) is the gradient for (θ,X) plus that for (η,Y) minus that for
(τ,Z). -/
lemma joinStress (ι : Hom Plane P) (x : Nice X) (y : Nice Y) (z : Nice Z)
    (a : Reg θ) (b : Reg η) (c : Reg τ) :
    D ι (net (θ+η-τ) (X+Y-Z)) =
      D ι (net θ X) + D ι (net η Y) - D ι (net τ Z) := by
  have n : net (θ+η-τ) (X+Y-Z) = net θ X + net η Y - net τ Z := by
    have h : forcing (θ+η-τ) = forcing θ + forcing η - forcing τ := by
      simp [forcing,Prod.mk_add_mk,Prod.mk_sub_mk]
    simp only [net,Prod.snd_add,Prod.snd_sub,h]
    abel
  rw [n,D_sub _ ((x.net a).add (y.net b)) (z.net c),D_add _ (x.net a) (y.net b)]

/-- In a real vector space, (X + μL) + (Y + μM) - Z = (X + Y - Z) + μ(L + M). -/
lemma normalizedJoin {A : Type} [AddCommGroup A] [Module ℝ A]
    (μ : ℝ) (X Y Z L M : A) :
    X + μ • L + (Y + μ • M) - Z = X + Y - Z + μ • (L + M) := by
  rw [smul_add]
  abel

end

variable (ι : Hom Plane P) (θ : Field P T) (X : Body P T)
    (n m : Plane) (δ : ℝ) (σ τ' : Signal P T)

/-- The join over (θ,X) of two one-angle trials with wavelength δ: that of σ in the first new angle
and that of τ' in the second. -/
def merged := Raw.join (up (up θ)) (upB (upB X))
  (lifted ι θ X δ false σ) (lifted ι θ X δ true τ')

/-- Expansion of the deformation gradient of the merged trial. Assume δ ≠ 0, μd = δ, and that X and
the displacement triples of σ and τ' are smooth. Along the embedding with new phases n·y/δ and
m·y/δ, the deformation gradient of `merged`, with its two time derivatives, is the leading part of σ
plus the leading part of τ' minus the old gradient, plus μ times the sum of the derivatives of the
two displacement triples along the slow embedding d ι. -/
lemma merged_flow (w : δ ≠ 0) (r : μ * d = δ) (x : Nice X)
    (u : Nice σ.y) (v : Nice τ'.y) :
    frames (tower (tower ι n δ) m δ) (merged ι θ X δ σ τ').path =
      upT (σ.flowStar ι X n) + on3 (on4 (fun g => g ∘ secondDrop)) (τ'.flowStar ι X m) -
      upT (upT (frames ι X)) +
      μ • (upT (jetD (Split.slow ι d) σ.y) +
        on3 (on4 (fun g => g ∘ secondDrop)) (jetD (Split.slow ι d) τ'.y)) := by
  let H := tower (tower ι n δ) m δ
  let l := leftDrop ι ∅ n m δ
  let j := rightDrop ι ∅ n m δ
  have a : Nice (σ.path X δ) := x.up.add (u.scale δ)
  have b : Nice (τ'.path X δ) := x.up.add (v.scale δ)
  have q : Nice (l.body (σ.path X δ)) := ⟨l.good a.a,l.good a.b,l.good a.c⟩
  have t : Nice (j.body (τ'.path X δ)) := ⟨j.good b.a,j.good b.b,j.good b.c⟩
  have h : frames H (j.body (τ'.path X δ)) = on3 j.mat (frames (tower ι m δ) (τ'.path X δ)) :=
    Prod.ext (j.frame_eq b.a) (Prod.ext (j.derivative b.b) (j.derivative b.c))
  have o : frames H (l.body (σ.path X δ)) = upT (frames (tower ι n δ) (σ.path X δ)) :=
    frames_up (tower ι n δ) (δ⁻¹ • carrier m) a
  have e : frames H (upB (upB X)) = upT (upT (frames ι X)) := by
    unfold H tower
    rw [frames_up _ _ x.up,frames_up _ _ x]
  simp only [merged,lifted_eq,Raw.join]
  change frames H (l.body (σ.path X δ) + j.body (τ'.path X δ) - upB (upB X)) = _
  rw [joinFrames _ q t x.up.up,o,h,e,Normalize.start_flow w r x u,Normalize.start_flow w r x v]
  exact normalizedJoin μ (upT (σ.flowStar ι X n))
    (on3 (on4 (fun g => g ∘ secondDrop)) (τ'.flowStar ι X m)) (upT (upT (frames ι X)))
    (upT (jetD (Split.slow ι d) σ.y))
    (on3 (on4 (fun g => g ∘ secondDrop)) (jetD (Split.slow ι d) τ'.y))

/-- Expansion of the gradient of the net acceleration of the merged trial. Assume δ ≠ 0, μd = δ, and
that θ, X and the temperatures and displacement triples of σ and τ' are smooth. The gradient is the
leading part of σ plus that of τ' minus the old gradient, plus μ times the sum of the derivatives of
the two net accelerations along the slow embedding d ι. -/
lemma merged_net (w : δ ≠ 0) (r : μ * d = δ) (x : Nice X) (a : Reg θ)
    (u : Nice σ.y) (v : Nice τ'.y) (f : Reg σ.heat) (g : Reg τ'.heat) :
    D (tower (tower ι n δ) m δ) (net (merged ι θ X δ σ τ').heat (merged ι θ X δ σ τ').path) =
      upM (σ.netStar ι θ X n) + on4 (fun g => g ∘ secondDrop) (τ'.netStar ι θ X m) -
      upM (upM (D ι (net θ X))) +
      μ • (upM (D (Split.slow ι d) (net σ.heat σ.y)) +
        on4 (fun g => g ∘ secondDrop) (D (Split.slow ι d) (net τ'.heat τ'.y))) := by
  let H := tower (tower ι n δ) m δ
  let l := leftDrop ι ∅ n m δ
  let j := rightDrop ι ∅ n m δ
  have s : Nice (σ.path X δ) := x.up.add (u.scale δ)
  have b : Nice (τ'.path X δ) := x.up.add (v.scale δ)
  have c : Reg (σ.temp θ δ) := a.up.add (contDiff_const.smul f)
  have i : Reg (τ'.temp θ δ) := a.up.add (contDiff_const.smul g)
  have q : Nice (l.body (σ.path X δ)) := ⟨l.good s.a,l.good s.b,l.good s.c⟩
  have t : Nice (j.body (τ'.path X δ)) := ⟨j.good b.a,j.good b.b,j.good b.c⟩
  have e : D H (upV (upV (net θ X))) = upM (upM (D ι (net θ X))) := by
    unfold H tower
    rw [D_up _ _ (x.net a).up,D_up _ _ (x.net a)]
  simp only [merged,lifted_eq,Raw.join]
  change D H (net (σ.temp θ δ ∘ l.f + τ'.temp θ δ ∘ j.f - up (up θ))
    (l.body (σ.path X δ) + j.body (τ'.path X δ) - upB (upB X))) = _
  rw [joinStress _ q t x.up.up (c.comp l.f.contDiff) (i.comp j.f.contDiff) a.up.up]
  change D H (l.vec (net (σ.temp θ δ) (σ.path X δ))) +
    D H (j.vec (net (τ'.temp θ δ) (τ'.path X δ))) - D H (upV (upV (net θ X))) = _
  rw [l.derivative (s.net c),j.derivative (b.net i),e,
    Normalize.start_net w r x a u f,Normalize.start_net w r x a v g]
  exact normalizedJoin μ (upM (σ.netStar ι θ X n))
    (on4 (fun g => g ∘ secondDrop) (τ'.netStar ι θ X m)) (upM (upM (D ι (net θ X))))
    (upM (D (Split.slow ι d) (net σ.heat σ.y)))
    (on4 (fun g => g ∘ secondDrop) (D (Split.slow ι d) (net τ'.heat τ'.y)))

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Insertion

noncomputable section

open Balance Endpoint

variable {s : Start} {a : State s} (z : Insertion a) {μ d : ℝ}

/-- If μd = `a.wave`, the deformation gradient of the four-packet trial `z.data`, with its two time
derivatives, is the joint leading part plus μ times a remainder. The leading part is the old
gradient plus the oscillating terms `bandSlope` · `bandBody` ⊗ n of both carriers, each in its own
angle. The remainder is the sum of the derivatives of the two carrier displacements along the slow
embedding d ι. -/
theorem trialFlow (r : μ * d = a.wave) :
    frames a.extension z.data.path =
      upT (Split.star (frames a.ι a.path0) (z.bandBody false)
        (a.rayDir false) (z.bandSlope false)) +
      on3 (on4 (fun g => g ∘ secondDrop)) (Split.star (frames a.ι a.path0)
        (z.bandBody true) (a.rayDir true) (z.bandSlope true)) -
      upT (upT (frames a.ι a.path0)) +
      μ • (upT (jetD (Split.slow a.ι d) (z.bandSignal false).y) +
        on3 (on4 (fun g => g ∘ secondDrop)) (jetD (Split.slow a.ι d) (z.bandSignal true).y)) := by
  have e := merged_flow a.ι a.temp0 a.path0 (a.rayDir false) (a.rayDir true) a.wave
    (z.bandSignal false) (z.bandSignal true) a.plan.step.fit.pitch.ne' r
    a.original.energy.nice (z.bandReg false).1 (z.bandReg true).1
  rw [(z.bandStar false).1,(z.bandStar true).1] at e
  rw [z.trial_decomposition]
  exact e

/-- If μd = `a.wave`, the gradient of the net acceleration of the four-packet trial `z.data` is the
joint leading part plus μ times a remainder. The leading part is the old gradient plus the
oscillating terms `bandSlope` · `bandNet` ⊗ n of both carriers, each in its own angle. The remainder
is the sum of the derivatives of the two carrier net accelerations along the slow embedding d ι. -/
theorem trialStress (r : μ * d = a.wave) :
    D a.extension (net z.data.heat z.data.path) =
      upM (Split.stress (D a.ι (net a.temp0 a.path0)) (z.bandNet false)
        (a.rayDir false) (z.bandSlope false)) +
      on4 (fun g => g ∘ secondDrop) (Split.stress (D a.ι (net a.temp0 a.path0))
        (z.bandNet true) (a.rayDir true) (z.bandSlope true)) -
      upM (upM (D a.ι (net a.temp0 a.path0))) +
      μ • (upM (D (Split.slow a.ι d)
        (net (z.bandSignal false).heat (z.bandSignal false).y)) +
        on4 (fun g => g ∘ secondDrop) (D (Split.slow a.ι d)
          (net (z.bandSignal true).heat (z.bandSignal true).y))) := by
  have e := merged_net a.ι a.temp0 a.path0 (a.rayDir false) (a.rayDir true) a.wave
    (z.bandSignal false) (z.bandSignal true) a.plan.step.fit.pitch.ne' r
    a.original.energy.nice a.original.heat.smooth (z.bandReg false).1 (z.bandReg true).1
    (z.bandReg false).2 (z.bandReg true).2
  rw [(z.bandStar false).2,(z.bandStar true).2] at e
  rw [z.trial_decomposition]
  exact e

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Insertion

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Filter Phase Scales Endpoint Balance

variable {s : Start} {a : State s} {k : ℕ}

/-- Let `h` select one of the seven scalar components (two each of displacement, velocity and
acceleration, and the temperature). For δ ≠ 0, the difference between this component of (θ + δf, X +
δY) and of (θ,X), divided by δ, is this component of (f,Y). -/
lemma piece_cancel {P : Type} {T : ℝ} (h : Piece) (θ f : Field P T)
    (X Y : Body P T) {δ : ℝ} (e : δ ≠ 0) :
    δ⁻¹ • (h.read (θ+δ • f) (X+δ • Y) - h.read θ X) = h.read f Y := by
  cases h <;> simp only [Piece.read,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    add_sub_cancel_left,inv_smul_smul₀ e]

/-- For each of the seven scalar components, the increment of the four-packet trial over the lifted
old solution, divided by the wavelength `a.wave`, is the same component of the sum of the two
carrier signals, each composed with the projection to its own angle. -/
lemma Insertion.componentTrial (z : Insertion a) (h : Piece) :
    a.wave⁻¹ • (h.read z.heat z.data.path - up (up (Fiber.cut a.valid (a.component h)))) =
      h.read ((z.bandSignal false).heat ∘ firstDrop + (z.bandSignal true).heat ∘ secondDrop)
        (joinBody (z.bandSignal false).y (z.bandSignal true).y) := by
  have j : up (up (Fiber.cut a.valid (a.component h))) =
      h.read (up (up a.temp0)) (upB (upB a.path0)) := by cases h <;> rfl
  rw [j,Insertion.heat,z.trial_decomposition,lifted,lifted,Raw.packet_sum]
  exact piece_cancel h _ _ _ _ (level_pos _ _ _).ne'

namespace Start

/-- Assume `RegularOld k`. For each carrier d, the displacement triple, temperature, flux primitive
and pressure primitive of the signals `bandSignal d` along the stages of depth k are localized on
the cover of the carrier, and their change under the corresponding erasure is rapidly small
(`SignalWeights`). -/
lemma RegularOld.emitted (h : s.RegularOld k) (d : Bool) :
    SignalWeights (s.bandCover k d) (s.bandKeep k d) (s.angle k d)
      (fun i => (s.old k i).add.bandSignal d) :=
  (h.jointTone d).emit (s.bandSaturation k d) (s.profileActs k d _) (s.primitiveActs k d _)

/-- Assume `RegularOld k`. For each of the seven scalar components, the increment of the trial over
the old solution divided by the wavelength belongs, in the energy version, to the class of the next
deck of `stagePair k`. -/
theorem RegularOld.signal (h : s.RegularOld k) (r : Piece) :
    InSpace (s.stagePair k).next true (s.trialDelta k r) := by
  have u := h.emitted false
  have v := h.emitted true
  have w := u.y.pairLift v.y (s.parentSpace k) (s.bandSaturation k false)
    (s.bandSaturation k true) (s.disjointBands k)
  have t := u.heat.pairLift v.heat (s.parentSpace k) (s.bandSaturation k false)
    (s.bandSaturation k true) (s.disjointBands k)
  have j : InSpace (s.stagePair k).next true (fun i =>
      r.read (((s.old k i).add.bandSignal false).heat ∘ firstDrop +
      ((s.old k i).add.bandSignal true).heat ∘ secondDrop)
        (joinBody ((s.old k i).add.bandSignal false).y ((s.old k i).add.bandSignal true).y)) := by
    cases r
    · exact w.a.x
    · exact w.a.y
    · exact w.b.x
    · exact w.b.y
    · exact w.c.x
    · exact w.c.y
    exact t
  exact j.congr (Eventually.of_forall fun i => ((s.old k i).add.componentTrial r).symm)

/-- Assume `RegularOld k`. The flux defects, with their two time derivatives, and the momentum
defects of the trials, multiplied by the amplification (δμ)⁻¹ of `stagePair k`, belong in the energy
version to the class of the next deck. Here δ is the wavelength and μ the small factor of the
coupling. -/
theorem RegularOld.defects (h : s.RegularOld k) :
    let p := s.stagePair k
    Curve p.next true (p.big (s.engine k p).U) ∧ Part p.next true (p.bigV (s.engine k p).E) := by
  intro p
  obtain ⟨a,b⟩ := (h.emitted false).residuals (h.emitted true) (s.parentSpace k)
    (s.bandSaturation k false) (s.bandSaturation k true) (s.disjointBands k)
    (δ:=s.rayWave k) (scale:=p.amp) (d:=s.raySlow k) (s.slowBound k)
    (Eventually.of_forall (s.stagePairScale k))
  refine ⟨a.congr ?_,b.congr ?_⟩
  · filter_upwards with i
    exact congrArg (fun f => p.amp i • f.flux) (s.old k i).add.trial_decomposition.symm
  filter_upwards with i
  exact congrArg (fun f => p.amp i • f.err) (s.old k i).add.trial_decomposition.symm

end Start

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Filter Phase Scales Endpoint

variable {s : Start} {k : ℕ}

/-- Assume `RegularOld k`. The deformation gradients, with their time derivatives, and the gradients
of the net acceleration of the trials equal the leading coefficients of `stagePair k` plus μ times
families in the multiplier version of the class of the next deck. -/
theorem RegularOld.near (h : s.RegularOld k) :
    let p := s.stagePair k
    let w := s.engine k p
    p.Near (p.framesOf w.X) (p.netOf w.θ w.X) := by
  intro p w
  obtain ⟨a,b⟩ := (h.emitted false).normalized (h.emitted true) (s.parentSpace k)
    (s.bandSaturation k false) (s.bandSaturation k true) (s.disjointBands k)
    (d:=s.raySlow k) (s.slowBound k)
  refine ⟨_,_,a,b,?_⟩
  filter_upwards with i
  exact ⟨(s.old k i).add.trialFlow (s.rayRatio k i),(s.old k i).add.trialStress (s.rayRatio k i)⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Phase

variable {s : Start} {k : ℕ}

/-- If `RegularOld k` holds, then the coupling `stagePair k` built from the two carriers satisfies
all requirements of `PrincipalData k`: it has the prescribed class, wavelength and small factor; its
leading coefficients, the trial remainders, defects and increments lie in the class of the next
deck; and separated loads are repairable. -/
theorem Start.RegularOld.principalData (h : s.RegularOld k) :
    s.PrincipalData k (s.stagePair k) :=
  ⟨rfl,rfl,rfl,h.principal.1,h.principal.2,h.near,h.defects.1,h.defects.2,h.signal,h.repair⟩

/-- The induction step `SingleStep` holds for every start s. For each depth k with `RegularOld k`,
the coupling `stagePair k` satisfies `PrincipalData k`, and the corresponding repair is also
possible on every admissible shorter time interval. This is the hypothesis from which
`Start.propagate` derives regularity at all depths. -/
theorem Start.singleStep (s : Start) : s.SingleStep := by
  intro k h
  exact ⟨s.stagePair k,h.principalData,fun {_} ht v e => h.repairShort ht v e⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired
