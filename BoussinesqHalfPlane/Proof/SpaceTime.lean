/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.SmoothLimit
import BoussinesqHalfPlane.Proof.Transport

/-!
# Joint regularity and the Eulerian equations

Under `Windows`, the material displacement and velocity and their first label derivatives are
jointly C¹ in time and label on the open cylinder `(0, s.expiry) × ℝ²` (`joint_component`,
`joint_column`). The space-time particle map has an invertible derivative because its spatial part
has determinant one, so its inverse is jointly C¹ (`recover_c1`). Consequently `theta` and `omega`
are jointly C¹ in time and position (`theta_joint`, `omega_joint`). The chain rule turns the
transport laws along trajectories into the two scalar equations `∂ₜω + u · ∇ω = ∂₁θ` and `∂ₜθ + u ·
∇θ = 0` at every point of the plane and every interior time (`equations`).
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

noncomputable section

open Endpoint Set Filter Topology ContinuousLinearMap

open scoped ContDiff

variable {s : Start} {T : ℝ} {h : 0 < T} {f g : Field Plane T} {z : Temporal.ST}

/-- The field `f`, a map from the plane to `C([0,T], ℝ)`, read as a function of a real time `t` and
a point `y`: the value `f y` at the time `t` clamped to `[0, T]`. -/
def reading (h : 0 < T) (f : Field Plane T) (t : ℝ) (y : Plane) :=
  f y (clampTime h t)

/-- Let `f` and `g` be `C^∞` as maps from the plane to `C([0,T], ℝ)`, and let `g` be the time
derivative of `f` in integrated form (`Step`). Then `(t, y) ↦ reading h f t y` is jointly of class
`C¹` on the open cylinder `(0, T) × ℝ²`. -/
lemma reading_joint (a : Reg f) (b : Reg g) (q : Step h f g) :
    ContDiffOn ℝ 1 ↿(reading h f) (Temporal.cylinder T) := by
  have r := (Temporal.gain a b q (Temporal.row_zero h a) (Temporal.row_zero h b)).joint
  rw [zero_add,Nat.cast_one] at r
  exact r

/-- Assume `s.Windows` and `T < s.expiry`. For `0 < t < T` the limiting scalar `limitSlice s i t`,
as a function of the label, is the reading at time `t` of the smooth limit `Converge.profile` on
`[0, T]`. -/
lemma profile_eq (w : s.Windows) (r : T < s.expiry) (i : Component)
    (t : ℝ) (p : t ∈ Ioo 0 T) :
    limitSlice s i t = reading h (Converge.profile r i.entry) t := by
  funext y
  let v : Time T := ⟨t,Ioo_subset_Icc_self p⟩
  rw [reading,show clampTime h t = v from clamp_eq h v]
  refine tendsto_nhds_unique_of_eventuallyEq (slice_converges i ⟨p.1.le,p.2.trans r⟩ y)
    ((Converge.point w r i.entry).eval y v) (Eventually.of_forall fun n => ?_)
  let a := s.run n
  let u : Time a.T := toTime (s.within r n) v
  have e : clampTime a.ht t = u := clamp_eq _ u
  change field a i (a.ι y) (clampTime a.ht t) = a.component i.entry (a.ι y) u
  rw [e]
  cases i <;> rfl

/-- `Linked s i j` says that in every stage of the construction started from `s` the scalar `j` is
the time derivative of the scalar `i`, in the integrated form `Step`. -/
def Linked (s : Start) (i j : Component) :=
  ∀ a : State s, Step a.ht (field a i) (field a j)

/-- Assume `s.Windows` and `0 < T < s.expiry`. If the scalars `i` and `j` satisfy `Linked s i j`,
then the limit `Converge.profile` of `j` on `[0, T]` is the time derivative, in integrated form, of
that of `i`. -/
lemma profile_step (w : s.Windows) (r : T < s.expiry) {i j : Component}
    (a : Linked s i j) : Step h (Converge.profile r i.entry) (Converge.profile r j.entry) := by
  apply (Converge.point w r i.entry).step (Converge.point w r j.entry)
  intro n y
  have m (l : Component) : (s.run n).component l.entry = field (s.run n) l := by cases l <;> rfl
  unfold Converge.scalar Converge.physical
  rw [m i,m j]
  exact ((a _).cut h (s.within r n)) _

/-- Assume `s.Windows` and `Linked s i j`. Then the limiting scalar `(t, y) ↦ limitSlice s i t y` is
jointly of class `C¹` at every point of the open cylinder `(0, s.expiry) × ℝ²`. By `linked_x`,
`linked_y`, `linked_u` and `linked_v` this applies to the components of displacement and
velocity. -/
theorem joint_component (w : s.Windows) {i j : Component} (a : Linked s i j)
    (k : z ∈ Temporal.cylinder s.expiry) :
    ContDiffAt ℝ 1 ↿(limitSlice s i) z := by
  obtain ⟨L,u,v⟩ := exists_between k.2
  have p := k.1.trans u
  have q := reading_joint (Converge.reg w v _) (Converge.reg w v _) (profile_step (h:=p) w v a)
  have m := (Temporal.cylinder_open L).mem_nhds (show z ∈ Temporal.cylinder L from ⟨k.1,u⟩)
  apply (q.contDiffAt m).congr_of_eventuallyEq
  filter_upwards [m] with y l
  exact congrFun (profile_eq (h:=p) w v i _ l) _

/-- Assume `s.Windows` and `Linked s i j`. For every fixed direction `x` the spatial directional
derivative `(t, y) ↦ D(limitSlice s i t)(y) x` is jointly of class `C¹` at every point of the open
cylinder `(0, s.expiry) × ℝ²`. -/
theorem joint_column (w : s.Windows) {i j : Component} (a : Linked s i j)
    (k : z ∈ Temporal.cylinder s.expiry) (x : Plane) :
    ContDiffAt ℝ 1 (fun y : Temporal.ST => fderiv ℝ (limitSlice s i y.1) y.2 x) z := by
  obtain ⟨L,u,v⟩ := exists_between k.2
  have p := k.1.trans u
  have f := Converge.reg w v i.entry
  have g := Converge.reg w v j.entry
  have q := reading_joint (column_smooth f x) (column_smooth g x)
    ((profile_step (h:=p) w v a).col f g x)
  have m := (Temporal.cylinder_open L).mem_nhds (show z ∈ Temporal.cylinder L from ⟨k.1,u⟩)
  apply (q.contDiffAt m).congr_of_eventuallyEq
  filter_upwards [m] with y l
  rw [profile_eq (h:=p) w v i _ l]
  exact congrArg (fun d : Hom Plane ℝ => d x)
    (((timeEval (E:=ℝ) (clampTime p y.1)).hasFDerivAt.comp y.2
      (f.differentiable (by simp) y.2).hasFDerivAt).fderiv)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

noncomputable section

open Endpoint Set Filter Topology ContinuousLinearMap

open scoped ContDiff

variable {s : Start} {z : Temporal.ST}

/-- The space-time particle map `(t, y) ↦ (t, chart s t y)`, from time and label to time and
position. -/
def place (s : Start) (z : Temporal.ST) : Temporal.ST := (z.1,chart s z.1 z.2)

/-- The space-time map `(t, x) ↦ (t, label s t x)`, from time and position to time and label. It
inverts `place s` on the open cylinder `(0, s.expiry) × ℝ²` (`back`, `forward`). -/
def recover (s : Start) (z : Temporal.ST) : Temporal.ST := (z.1,label s z.1 z.2)

/-- A point of the open cylinder `(0, s.expiry) × ℝ²` has its time in the half-open interval `[0,
s.expiry)`. -/
lemma admitted (h : z ∈ Temporal.cylinder s.expiry) : z.1 ∈ Ico 0 s.expiry := ⟨h.1.le,h.2⟩

/-- On the open cylinder `(0, s.expiry) × ℝ²`, `recover s (place s z) = z`. -/
lemma back (h : z ∈ Temporal.cylinder s.expiry) : recover s (place s z) = z :=
  Prod.ext rfl (label_chart (admitted h) _)

/-- On the open cylinder `(0, s.expiry) × ℝ²`, `place s (recover s z) = z`. -/
lemma forward (h : z ∈ Temporal.cylinder s.expiry) : place s (recover s z) = z :=
  Prod.ext rfl (chart_label (admitted h) _)

/-- In every stage the first velocity component is the time derivative of the first displacement
component. -/
lemma linked_x (s : Start) : Linked s .dx .ux := fun a => a.mat.exactPath.path.pos.x

/-- In every stage the second velocity component is the time derivative of the second displacement
component. -/
lemma linked_y (s : Start) : Linked s .dy .uy := fun a => a.mat.exactPath.path.pos.y

/-- In every stage the first acceleration component is the time derivative of the first velocity
component. -/
lemma linked_u (s : Start) : Linked s .ux .ax := fun a => a.mat.exactPath.path.vel.x

/-- In every stage the second acceleration component is the time derivative of the second velocity
component. -/
lemma linked_v (s : Start) : Linked s .uy .ay := fun a => a.mat.exactPath.path.vel.y

/-- Under `s.Windows` the space-time particle map `place s` is of class `C¹` at every point of the
open cylinder `(0, s.expiry) × ℝ²`. -/
theorem place_c1 (w : s.Windows) (h : z ∈ Temporal.cylinder s.expiry) : ContDiffAt ℝ 1
    (place s) z :=
  contDiffAt_fst.prodMk (contDiffAt_snd.add
    ((joint_component w (linked_x s) h).prodMk (joint_component w (linked_y s) h)))

/-- Under `s.Windows`, at every point of the open cylinder `(0, s.expiry) × ℝ²` the derivative of
`place s` is a continuous linear equivalence of space-time. It leaves the time component unchanged,
and on vectors with zero time component it acts as the deformation gradient, which has determinant
one. -/
lemma place_iso (w : s.Windows) (h : z ∈ Temporal.cylinder s.expiry) :
    ∃ L : Temporal.ST ≃L[ℝ] Temporal.ST, HasFDerivAt (place s)
      (L : Hom Temporal.ST Temporal.ST) z := by
  let F := fderiv ℝ (place s) z
  let A := Atlas.invLin (unimodular (admitted h) z.2)
  have H : HasFDerivAt (place s) F z := ((place_c1 w h).differentiableAt (by simp)).hasFDerivAt
  have e : (fst ℝ ℝ Plane).comp F = fst ℝ ℝ Plane :=
    H.fst.unique (fst ℝ ℝ Plane).hasFDerivAt
  have b : HasFDerivAt (fun y : Plane => (z.1,y)) (inr ℝ ℝ Plane) z.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hb : HasFDerivAt (place s ∘ fun y : Plane => (z.1,y))
      (F.comp (inr ℝ ℝ Plane)) z.2 :=
    HasFDerivAt.comp (g:=place s) (f:=fun y : Plane => (z.1,y)) z.2 H b
  have hs : HasFDerivAt (chart s z.1)
      ((snd ℝ ℝ Plane).comp (F.comp (inr ℝ ℝ Plane))) z.2 := hb.snd
  have i : (snd ℝ ℝ Plane).comp (F.comp (inr ℝ ℝ Plane)) = (A : Hom Plane Plane) :=
    hs.unique
      (chart_deriv (limit_deriv .dx (admitted h) z.2) (limit_deriv .dy (admitted h) z.2))
  have j : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x p
    have r : x.1 = 0 := by
      have g : (F x).1 = x.1 := DFunLike.congr_fun e x
      rw [←g,p]
      rfl
    have l : x = (0,x.2) := Prod.ext r rfl
    have q : (F (0,x.2)).2 = A x.2 := DFunLike.congr_fun i x.2
    rw [←l,p] at q
    exact Prod.ext r (A.injective (q.symm.trans (map_zero _).symm))
  exact ⟨(LinearEquiv.ofInjectiveEndo F.toLinearMap j).toContinuousLinearEquiv,H⟩

/-- Under `s.Windows` the space-time inverse `recover s` is of class `C¹` at every point of the open
cylinder `(0, s.expiry) × ℝ²`, by the inverse function theorem. Hence the label is jointly `C¹` in
time and position. -/
theorem recover_c1 (w : s.Windows) (h : z ∈ Temporal.cylinder s.expiry) :
    ContDiffAt ℝ 1 (recover s) z := by
  have q : recover s z ∈ Temporal.cylinder s.expiry := h
  obtain ⟨L,d⟩ := place_iso w q
  have c := place_c1 w q
  rw [←forward h]
  apply (c.to_localInverse d (by simp)).congr_of_eventuallyEq
  apply (c.hasStrictFDerivAt d (by simp)).localInverse_unique
  filter_upwards [(Temporal.cylinder_open _).mem_nhds q] with y j using back j

/-- Under `s.Windows` the temperature `(t, x) ↦ theta s t x` is jointly of class `C¹` at every point
of the open cylinder `(0, s.expiry) × ℝ²`. The material temperature does not depend on time, so
`theta` is a fixed `C¹` function composed with the label map. -/
theorem theta_joint (w : s.Windows) (h : z ∈ Temporal.cylinder s.expiry) :
    ContDiffAt ℝ 1 ↿(theta s) z := by
  have p : (0:ℝ) ∈ Ico 0 s.expiry := ⟨le_rfl,s.duration⟩
  apply (((limit_c1 .temp p).contDiffAt.comp z (recover_c1 w h).snd).neg).congr_of_eventuallyEq
  filter_upwards [(Temporal.cylinder_open _).mem_nhds h] with y i
  exact congrArg Neg.neg (temp_steady (admitted i) _)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

noncomputable section

open Endpoint Set Filter Topology ContinuousLinearMap

open scoped ContDiff

variable {s : Start} {z : Temporal.ST} {t : ℝ}

/-- The gradient `(∂₁, ∂₂)` in the label of the limiting scalar `limitSlice s i` at the time and
label given by `z = (t, y)`. -/
def partialRow (s : Start) (i : Component) (z : Temporal.ST) : Plane :=
  (fderiv ℝ (limitSlice s i z.1) z.2 ex, fderiv ℝ (limitSlice s i z.1) z.2 ey)

/-- On the open cylinder `(0, s.expiry) × ℝ²` the label gradient of each limiting scalar is
expressed by the limiting deformation gradient `F` and the limits `(M, Q, g)` in `gradientLimit s`.
The gradients of the displacement components are the rows of `F - I`, those of the velocity
components the rows of `M F`, those of the acceleration components the rows of `Q F + (0, Fᵀ g)`,
and that of the temperature is `Fᵀ g`. -/
lemma partialRow_eq (h : z ∈ Temporal.cylinder s.expiry) (i : Component) :
    partialRow s i z = frameRow i (deformationLimit s z)
      (product (gradientLimit s z).1 (deformationLimit s z))
      ((0,times (turn (deformationLimit s z)) (gradientLimit s z).2.2)+
       product (gradientLimit s z).2.1 (deformationLimit s z))
      (times (turn (deformationLimit s z)) (gradientLimit s z).2.2) := by
  simp only [partialRow,(limit_deriv i (admitted h) z.2).fderiv,rebuild,carrier_x,carrier_y]
  rfl

/-- If `det F = 1`, then `Exterior.skew F (M F) = Vortex.spin M` for every real `2 × 2` matrix `M`:
the scalar curl `M₂₁ - M₁₂` of the velocity gradient is recovered from the deformation gradient `F`
and its time derivative `M F`. -/
lemma spin_cancel {F : Quad ℝ} (h : det F = 1) (M : Quad ℝ) :
    Exterior.skew F (product M F) = Vortex.spin M := by
  rw [Exterior.skew_formula]
  simp only [Vortex.spin,product,times,pair,turn,det] at h ⊢
  linear_combination (M.2.1-M.1.2) * h

/-- The clockwise vorticity at time and label `z = (t, y)`, computed from label derivatives only:
`-Exterior.skew F V`, where `F` is the identity plus the label gradient of the limiting displacement
and `V` is the label gradient of the limiting velocity. -/
def spinRead (s : Start) (z : Temporal.ST) := -Exterior.skew
  (unit + (partialRow s .dx z,partialRow s .dy z)) (partialRow s .ux z,partialRow s .uy z)

/-- On the open cylinder `(0, s.expiry) × ℝ²` the expression `spinRead s (t, y)` equals the limiting
clockwise vorticity `clockwise s y t`. -/
lemma spinRead_eq (h : z ∈ Temporal.cylinder s.expiry) : spinRead s z = clockwise s z.2 z.1 := by
  simp only [spinRead,partialRow_eq h,frameRow,Prod.mk.eta,add_sub_cancel]
  exact congrArg Neg.neg (spin_cancel (unimodular (admitted h) _) _)

private lemma skew_c1 {F G : Temporal.ST → Quad ℝ}
    (a : ContDiffAt ℝ 1 F z) (b : ContDiffAt ℝ 1 G z) :
    ContDiffAt ℝ 1 (fun y => -Exterior.skew (F y) (G y)) z := by
  simp only [Exterior.skew_formula]
  exact (((b.snd.fst.mul a.snd.snd).sub (b.snd.snd.mul a.snd.fst)).add
    ((b.fst.fst.mul a.fst.snd).sub (b.fst.snd.mul a.fst.fst))).neg

/-- Under `s.Windows` the function `spinRead s` is of class `C¹` in time and label at every point of
the open cylinder `(0, s.expiry) × ℝ²`. It is a polynomial in label derivatives that are jointly
`C¹` by `joint_column`. -/
lemma spinRead_c1 (w : s.Windows) (h : z ∈ Temporal.cylinder s.expiry) :
    ContDiffAt ℝ 1 (spinRead s) z := by
  have c {i j : Component} (a : Linked s i j) : ContDiffAt ℝ 1 (partialRow s i) z :=
    (joint_column w a h ex).prodMk (joint_column w a h ey)
  have a : ContDiffAt ℝ 1 (fun y => unit + (partialRow s .dx y,partialRow s .dy y)) z :=
    contDiffAt_const.add ((c (linked_x s)).prodMk (c (linked_y s)))
  have b : ContDiffAt ℝ 1 (fun y => (partialRow s .ux y,partialRow s .uy y)) z :=
    (c (linked_u s)).prodMk (c (linked_v s))
  exact skew_c1 a b

/-- Under `s.Windows` the clockwise vorticity `(t, x) ↦ omega s t x` is jointly of class `C¹` at
every point of the open cylinder `(0, s.expiry) × ℝ²`. -/
theorem omega_joint (w : s.Windows) (h : z ∈ Temporal.cylinder s.expiry) :
    ContDiffAt ℝ 1 ↿(omega s) z := by
  have q : recover s z ∈ Temporal.cylinder s.expiry := h
  apply ((spinRead_c1 w q).comp z (recover_c1 w h)).congr_of_eventuallyEq
  filter_upwards [(Temporal.cylinder_open _).mem_nhds h] with y j
  exact (omega_eq (admitted j) _).trans (spinRead_eq (s:=s) (z:=recover s y) j).symm

/-- Chain rule along a path. Let `(r, y) ↦ f r y` be of class `C¹` at `(t, x)`, let the path `X`
satisfy `X t = x` and `X'(t) = u`, and let `r ↦ f r (X r)` have the derivative `b` at `t`. Then
`∂ₜf(t, x) + D(f t)(x) u = b`. -/
lemma material_chain {f : ℝ → Plane → ℝ} {x u : Plane} {b : ℝ} {X : ℝ → Plane}
    (c : ContDiffAt ℝ 1 ↿f (t,x)) (i : X t = x) (d : HasDerivAt X u t)
    (a : HasDerivAt (fun r => f r (X r)) b t) :
    deriv (fun r => f r x) t + fderiv ℝ (f t) x u = b := by
  subst x
  let F := fderiv ℝ ↿f (t,X t)
  have z : HasFDerivAt ↿f F (t,X t) := (c.differentiableAt (by simp)).hasFDerivAt
  have p : HasDerivAt (fun r => f r (X t)) (F (1,0)) t :=
    HasFDerivAt.comp_hasDerivAt (l:=↿f) (l':=F) (f:=fun r => (r,X t)) t z
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (X t)))
  have l : HasFDerivAt (f t) (F.comp (inr ℝ ℝ Plane)) (X t) :=
    z.comp (X t) ((hasFDerivAt_const t (X t) (𝕜:=ℝ)).prodMk (hasFDerivAt_id (X t)))
  have v : HasDerivAt (fun r => f r (X r)) (F (1,u)) t :=
    HasFDerivAt.comp_hasDerivAt (l:=↿f) (l':=F) (f:=fun r => (r,X r)) t z
      ((hasDerivAt_id' t).prodMk d)
  rw [p.deriv,l.fderiv,←v.unique a]
  change F (1,0) + F (0,u) = F (1,u)
  rw [←map_add]
  simp

/-- The two scalar Boussinesq equations on the whole plane. Under `s.Windows`, for `0 < t <
s.expiry` and every `x` in the plane, `∂ₜω + u · ∇ω = ∂₁θ` and `∂ₜθ + u · ∇θ = 0`, where `ω = omega
s` is the clockwise vorticity, `θ = theta s` is minus the material temperature and `u = velocity s`.

The laws of `transport` along trajectories give the equations at every point, since every position
is reached by a trajectory and both scalars are jointly `C¹`. -/
theorem equations (w : s.Windows) (h : t ∈ Ioo 0 s.expiry) (x : Plane) :
    deriv (fun r => omega s r x) t + fderiv ℝ (omega s t) x (velocity s t x) =
      fderiv ℝ (theta s t) x ex ∧
    deriv (fun r => theta s r x) t + fderiv ℝ (theta s t) x (velocity s t x) = 0 := by
  have k : (t,x) ∈ Temporal.cylinder s.expiry := h
  have q := chart_label (admitted k) x
  have a := transport h (label s t x)
  rw [q] at a
  exact ⟨material_chain (f:=omega s) (omega_joint w k) q a.1 a.2.1,
    material_chain (f:=theta s) (theta_joint w k) q a.1 a.2.2⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail
