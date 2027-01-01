/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.MaterialLimit
import BoussinesqWholePlane.Proof.Atlas

/-!
# The limiting flow map and the Eulerian fields

Identities of the stages pass to the limit on `[0, s.expiry)`: compact support of vorticity and
temperature in labels, parity, determinant one and zero divergence. The limiting particle map
`chart` is proper with invertible derivative, hence a bijection of the plane (`chart_inverts`,
`chart_bijective`). Its inverse `label` defines the Eulerian `velocity`, the clockwise vorticity
`omega`, computed from `velocity`, and `theta`, which is minus the material temperature. Both
scalars have compact support at each time (`compact_fields`), and `omega` is odd under both
coordinate reflections. The supremum of the absolute vorticity over the open upper half-plane
therefore equals the supremum over the plane; it is finite before the lifespan (`supUpper_finite`)
and tends to infinity there (`supUpper_diverges`). These results use first derivatives only and do
not assume `Windows`.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

noncomputable section

open Endpoint Set Filter Topology

open scoped ENNReal

variable {s : Start} {t : ℝ}

/-- A function `f` on the plane that vanishes at every point `x` with `‖x‖ > R` has compact support.
The norm is the maximum norm, so the support lies in a closed square. -/
lemma compact_of_zero {f : Plane → ℝ} {R : ℝ} (h : ∀ x, R < ‖x‖ → f x = 0) :
    HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) R)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun i => hx (h x i))

/-- For `0 ≤ t < s.expiry` the limiting material temperature `limitSlice s .temp t` vanishes at
every label `y` with `‖y‖ > 2` (maximum norm). Every stage has this property (`State.compact`), and
it passes to the pointwise limit. -/
theorem temp_outside (h : t ∈ Ico 0 s.expiry) (y : Plane) (i : 2 < ‖y‖) :
    limitSlice s .temp t y = 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq (slice_converges .temp h y)
    tendsto_const_nhds (Eventually.of_forall fun n => ?_)
  change (s.run n).θ ((s.run n).ι y) (clampTime (s.run n).ht t) = 0
  rw [(s.run n).compact y i]
  rfl

/-- For `0 ≤ t < s.expiry` the limiting material temperature vanishes at every label on the vertical
axis, that is, at every `y` with `y₁ = 0`. -/
theorem temp_axis (h : t ∈ Ico 0 s.expiry) (y : Plane) (i : y.1 = 0) :
    limitSlice s .temp t y = 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq (slice_converges .temp h y)
    tendsto_const_nhds (Eventually.of_forall fun n => ?_)
  change (s.run n).θ ((s.run n).ι y) (clampTime (s.run n).ht t) = 0
  rw [(s.run n).reflects.axis _ (by rw [(s.run n).hist.anchor.right];exact i)]
  rfl

/-- For `0 ≤ t < s.expiry` the limiting material temperature is even in the first label coordinate:
its values at `(-y₁, y₂)` and `(y₁, y₂)` agree. Here `Mirror.map .S` is the reflection `(y₁, y₂) ↦
(-y₁, y₂)`. -/
theorem temp_even (h : t ∈ Ico 0 s.expiry) (y : Plane) :
    limitSlice s .temp t (Mirror.map .S y) = limitSlice s .temp t y := by
  refine tendsto_nhds_unique_of_eventuallyEq (slice_converges .temp h _)
    (slice_converges .temp h _) (Eventually.of_forall fun n => ?_)
  let a := s.run n
  have k := congrArg (fun x : Field a.P a.T => x (a.ι y) (clampTime a.ht t)) a.reflects.tempS
  simpa [Mirror.sy,Mirror.Lift.field,a.groupAct.S.phys] using! k

/-- For `0 ≤ t < s.expiry` and every label `y`, the clockwise vorticities of the stages,
`-Vortex.spin (matrix (s.run n) y t)`, converge to `clockwise s y t` as `n → ∞`. For a velocity
gradient `M` stored by rows, `-spin M = M₁₂ - M₂₁`. -/
lemma clock_at (h : t ∈ Ico 0 s.expiry) (y : Plane) :
    Tendsto (fun n => -Vortex.spin (matrix (s.run n) y t)) atTop (𝓝 (clockwise s y t)) :=
  ((spin_continuous.tendsto _).comp (pointwise (s:=s) (p:=(t,y)) h).fst_nhds).neg

/-- For `0 ≤ t < s.expiry` the limiting clockwise vorticity `clockwise s y t` vanishes at every
label `y` with `‖y‖ > 4` (maximum norm), because the vorticity of every stage vanishes there. -/
theorem clock_outside (h : t ∈ Ico 0 s.expiry) (y : Plane) (i : 4 < ‖y‖) :
    clockwise s y t = 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq (clock_at h y) tendsto_const_nhds
    (Eventually.of_forall fun n => ?_)
  let a := s.run n
  have e : Vortex.spin (matrix a y t) = 0 :=
    (CompactRepair.Slice.Controlled.stage a.mat a.hist (clampTime a.ht t)).zero y i
  exact (congrArg Neg.neg e).trans neg_zero

/-- For `0 ≤ t < s.expiry` the limiting clockwise vorticity, as a function of the label, is odd
under each of the two coordinate reflections: `Mirror.map .R (y₁, y₂) = (y₁, -y₂)` and `Mirror.map
.S (y₁, y₂) = (-y₁, y₂)`. -/
theorem clock_odd (h : t ∈ Ico 0 s.expiry) (m : Mirror.Axis) (y : Plane) :
    clockwise s (Mirror.map m y) t = -clockwise s y t := by
  refine tendsto_nhds_unique_of_eventuallyEq (clock_at h _) (clock_at h _).neg
    (Eventually.of_forall fun n => ?_)
  let a := s.run n
  change -Vortex.spin (physical a (Mirror.map m y) t).M = - -Vortex.spin (physical a y t).M
  rw [physicalMirror a m y,Scene.M,Scene.M,flipScene,flipQ_spatial]
  simp [Vortex.spin,flipQ]
  ring

/-- For `0 ≤ t < s.expiry` the limiting clockwise vorticity and the limiting material temperature
have compact support as functions of the label. -/
theorem compact_material (h : t ∈ Ico 0 s.expiry) :
    HasCompactSupport (fun y => clockwise s y t) ∧ HasCompactSupport (limitSlice s .temp t) :=
  ⟨compact_of_zero (clock_outside h),compact_of_zero (temp_outside h)⟩

/-- For `0 ≤ t < s.expiry` and every label `y`, the limiting deformation gradient `deformationLimit
s (t, y)` has determinant one. -/
theorem unimodular (h : t ∈ Ico 0 s.expiry) (y : Plane) :
    det (deformationLimit s (t,y)) = 1 := by
  have c : Continuous (fun d : Quad ℝ => det d) := by unfold det;fun_prop
  refine tendsto_nhds_unique_of_eventuallyEq
    ((c.tendsto _).comp (deformation_at (s:=s) (p:=(t,y)) h))
    tendsto_const_nhds (Eventually.of_forall fun n => ?_)
  let a := s.run n
  exact (a.mat.trueAt (a.ι y) (clampTime a.ht t)).det

/-- For `0 ≤ t < s.expiry` and every label `y`, the limiting velocity gradient, the first entry of
`gradientLimit s (t, y)`, has trace zero. This is the divergence-free condition for the limiting
velocity, read at the particle with label `y`. -/
theorem incompressible (h : t ∈ Ico 0 s.expiry) (y : Plane) :
    (gradientLimit s (t,y)).1.1.1+(gradientLimit s (t,y)).1.2.2 = 0 := by
  have b := (pointwise (s:=s) (p:=(t,y)) h).fst_nhds
  refine tendsto_nhds_unique_of_eventuallyEq (b.fst_nhds.fst_nhds.add b.snd_nhds.snd_nhds)
    tendsto_const_nhds (Eventually.of_forall fun n => ?_)
  let a := s.run n
  exact a.mat.sheet.trace (a.ι y) (clampTime a.ht t)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

noncomputable section

open Endpoint Set Metric Filter Topology ContinuousLinearMap Scales

open scoped ContDiff

/-- The linear map `Atlas.linear F` has the two rows of `F` as its components. -/
lemma linear_rows (F : Quad ℝ) : Atlas.linear F = (carrier F.1).prod (carrier F.2) :=
  ContinuousLinearMap.ext fun x => Atlas.linear_on F x

/-- `Inverts f g F` says that `g` is a two-sided inverse of the map `f` of the plane and that `g` is
differentiable everywhere, with derivative at `y` equal to the adjugate of the matrix `F (g y)`. It
is used with `F` the Jacobian matrix of `f`, of determinant one, so that the adjugate is the inverse
matrix. -/
structure Inverts (f g : Plane → Plane) (F : Plane → Quad ℝ) : Prop where
  /-- `g (f x) = x` for every `x`. -/
  left : Function.LeftInverse g f
  /-- `f (g y) = y` for every `y`. -/
  right : Function.RightInverse g f
  /-- At every `y` the map `g` has the derivative `Atlas.linear (cof (F (g y)))`, the linear map of
  the adjugate of `F (g y)`. -/
  derivative : ∀ y, HasFDerivAt g (Atlas.linear (cof (F (g y)))) y

/-- Global inverse of a map of the plane. Let `f` be of class `C¹`, let its derivative at `y` be the
matrix `F y` with `det (F y) = 1` for every `y`, and suppose that for every `r` the set `{x | ‖f x‖
≤ r}` is bounded. Then `f` has a two-sided inverse `g` satisfying `Inverts f g F`.

The last hypothesis makes `f` proper. A proper local homeomorphism is a covering map, and lifting
the identity through this covering of the simply connected plane gives `g`. -/
lemma invert {f : Plane → Plane} {F : Plane → Quad ℝ}
    (a : ContDiff ℝ 1 f) (d : ∀ y, HasFDerivAt f (Atlas.linear (F y)) y)
    (u : ∀ y, det (F y) = 1)
    (b : ∀ r : ℝ, ∃ R : ℝ, ∀ x, ‖f x‖ ≤ r → ‖x‖ ≤ R) :
    ∃ g : Plane → Plane, Inverts f g F := by
  have h : IsProperMap f := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨a.continuous,?_⟩
    intro K k
    obtain ⟨r,t⟩ := k.isBounded.exists_norm_le
    obtain ⟨R,z⟩ := b r
    apply (isCompact_closedBall (0:Plane) R).of_isClosed_subset (k.isClosed.preimage a.continuous)
    intro x v
    rw [mem_closedBall,dist_zero_right]
    exact z x (t _ v)
  have der (x : Plane) : HasFDerivAt f (Atlas.invLin (u x) : Hom Plane Plane) x := d x
  have l (x : Plane) : ∃ φ : OpenPartialHomeomorph Plane Plane, x ∈ φ.source ∧ ⇑φ = f :=
    ⟨_,a.contDiffAt.mem_toOpenPartialHomeomorph_source (der x) (by simp),rfl⟩
  have c : IsCoveringMap f := by
    apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
    apply h.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    · intro x _
      exact (h.isCompact_preimage isCompact_singleton).finite
        (IsDiscrete.of_openPartialHomeomorph f subset_rfl (fun y _ => l y))
    intro x _
    obtain ⟨q,r,w⟩ := l x
    exact ⟨q,r,w.symm⟩
  obtain ⟨q,⟨i,j⟩,_⟩ := c.existsUnique_continuousMap_lifts (ContinuousMap.id Plane) (f 0) 0 rfl
  have r : ∀ x, f (q x) = x := fun x => congrFun j x
  let v : C(Plane, Plane) := ⟨f,a.continuous⟩
  have e := c.existsUnique_continuousMap_lifts v 0 0 rfl
  have z : q.comp v = ContinuousMap.id Plane :=
    e.unique ⟨i,funext fun x => r (f x)⟩ ⟨rfl,rfl⟩
  exact ⟨q,fun x => DFunLike.congr_fun z x,r,fun y =>
    (der (q y)).of_local_left_inverse q.continuous.continuousAt (Eventually.of_forall r)⟩

/-- If `Inverts f g F` holds and `‖F x‖ ≤ C` for every `x`, then `‖x - y‖ ≤ 2 C ‖f x - f y‖` for all
`x`, `y`. The adjugate has the same norm as `F`, so the derivative of `g` has operator norm at most
`2 C`. -/
lemma Inverts.lower {f g : Plane → Plane} {F : Plane → Quad ℝ} (e : Inverts f g F)
    {C : ℝ} (b : ∀ x, ‖F x‖ ≤ C) (x y : Plane) :
    ‖x-y‖ ≤ 2*C*‖f x - f y‖ := by
  have k (w : Plane) : ‖fderiv ℝ g w‖ ≤ 2*C := by
    rw [(e.derivative w).fderiv]
    have i := (norm_nonneg _).trans (b (g w))
    apply opNorm_le_bound _ (by positivity)
    intro z
    rw [Atlas.linear_on]
    exact (times_le _ _).trans (by rw [cof_norm];gcongr;exact b _)
  have j := (convex_univ : Convex ℝ (Set.univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => (e.derivative w).differentiableAt) (fun w _ => k w)
    (mem_univ (f y)) (mem_univ (f x))
  rwa [e.left x,e.left y] at j

/-- Suppose that at the point `p` the scalar functions `x` and `y` have the derivatives `rebuild .dx
u` and `rebuild .dy u`, which are the first and second rows of `F - I` with `F = u.1`. Then the map
`z ↦ z + (x z, y z)` has derivative `Atlas.linear F` at `p`. -/
lemma chart_deriv {x y : Plane → ℝ} {p : Plane} {u : RawValues}
    (i : HasFDerivAt x (rebuild .dx u) p) (j : HasFDerivAt y (rebuild .dy u) p) :
    HasFDerivAt (fun z => z + (x z,y z)) (Atlas.linear u.1) p := by
  have q : ContinuousLinearMap.id ℝ Plane + (rebuild .dx u).prod (rebuild .dy u) =
      Atlas.linear u.1 := by
    apply ContinuousLinearMap.ext
    intro z
    apply Prod.ext <;> simp [rebuild,frameRow,unit,linear_rows,carrier_val,pair] <;> ring
  rw [←q]
  exact (hasFDerivAt_id p).add (i.prodMk j)

variable {s : Start} {t : ℝ}

/-- The particle map of the stage `a` at time `t`: the label `y` is sent to `y` plus its
displacement, `y + (slice a .dx t y, slice a .dy t y)`. The time is clamped to the interval `[0,
a.T]` of the stage. -/
def placement (a : State s) (t : ℝ) (y : Plane) :=
  y + (slice a .dx t y,slice a .dy t y)

/-- The limiting particle map at time `t`: the label `y` is sent to `y + (limitSlice s .dx t y,
limitSlice s .dy t y)`, the position at time `t` of the particle with label `y`. It is the limit of
the maps `placement (s.run n) t` for `0 ≤ t < s.expiry` (`tendsto_chart`). -/
def chart (s : Start) (t : ℝ) (y : Plane) :=
  y + (limitSlice s .dx t y,limitSlice s .dy t y)

set_option maxHeartbeats 1000000 in
-- Unfolding the stored fields of a stage at a label needs more than the library limit of 800000.
/-- For every stage `a` and every real time `t` (clamped to `[0, a.T]`), the particle map `placement
a t` has a two-sided inverse, differentiable everywhere, whose derivative at `x` is the adjugate of
the deformation gradient `deform a (t, y)` at the label `y` of `x`. The displacement of a single
stage is bounded, which gives the boundedness hypothesis of `invert`. -/
lemma placement_inverts (a : State s) (t : ℝ) :
    ∃ g, Inverts (placement a t) g (fun y => deform a (t,y)) := by
  apply invert
  · exact contDiff_id.add (((slice_reg a .dx t).prodMk (slice_reg a .dy t)).of_le (by simp))
  · exact fun y => chart_deriv (slice_deriv a .dx t y) (slice_deriv a .dy t y)
  · exact fun y => (a.mat.trueAt (a.ι y) (clampTime a.ht t)).det
  intro r
  have b := a.mat.energy.embed (half_pos a.mat.pos) (half_lt_self a.mat.pos) a.embed
  let C := embedCost (previous a.i) (previous a.i / 2) (Scales.allowance a.i) *
    Scales.scale 13 a.i
  refine ⟨r+C,fun y i => ?_⟩
  have e {f : Field a.P a.T} {A B : ℝ} (j : Mult a.ι B A f) :
      ‖f (a.ι y) (clampTime a.ht t)‖ ≤ A :=
    (ContinuousMap.norm_coe_le_norm _ _).trans (j.sup.value _)
  calc
    ‖y‖ = ‖placement a t y - (slice a .dx t y,slice a .dy t y)‖ := by
      rw [placement,add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add i (max_le (e b.a.x) (e b.a.y)))

/-- For `0 ≤ t < s.expiry` and every label `y`, the positions `placement (s.run n) t y` converge to
`chart s t y` as `n → ∞`. -/
lemma tendsto_chart (h : t ∈ Ico 0 s.expiry) (y : Plane) :
    Tendsto (fun n => placement (s.run n) t y) atTop (𝓝 (chart s t y)) :=
  tendsto_const_nhds.add ((slice_converges .dx h y).prodMk_nhds (slice_converges .dy h y))

/-- If `0 ≤ t < s.expiry` and `t ≤ s.stamp j`, then `‖y‖ ≤ 2 · growth s j t · ‖chart s t y‖` for
every label `y`, where `growth s j t = exp (rateBound s j · t)` bounds the deformation gradients of
all stages from `j` on. The estimate holds for these stages by `Inverts.lower`, since they fix the
origin, and passes to the limit. -/
lemma chart_lower (h : t ∈ Ico 0 s.expiry) {j : ℕ} (q : t ≤ s.stamp j) (y : Plane) :
    ‖y‖ ≤ 2*growth s j t*‖chart s t y‖ := by
  apply ge_of_tendsto ((tendsto_chart h y).norm.const_mul _)
  filter_upwards [eventually_ge_atTop j] with n i
  have b (p : Plane) : ‖deform (s.run n) (t,p)‖ ≤ growth s j t := by
    rw [deform,←extended_eq _ _ _ (validAt s n ⟨h.1,le_rfl⟩ h.2)]
    exact frameBound h.2 q i p ⟨h.1,le_rfl⟩
  obtain ⟨g,e⟩ := placement_inverts (s.run n) t
  have z := e.lower b y 0
  rw [show placement (s.run n) t 0 = 0 by simp [placement,slice_zero],sub_zero,sub_zero] at z
  exact z

/-- For `0 ≤ t < s.expiry` the limiting particle map `chart s t` has a two-sided inverse,
differentiable everywhere, whose derivative at `x` is the adjugate of the limiting deformation
gradient at the label of `x`. The proof applies `invert`, with determinant one from `unimodular` and
bounded preimages of bounded sets from `chart_lower`. -/
theorem chart_inverts (h : t ∈ Ico 0 s.expiry) :
    ∃ g, Inverts (chart s t) g (fun y => deformationLimit s (t,y)) := by
  apply invert
  · exact contDiff_id.add ((limit_c1 .dx h).prodMk (limit_c1 .dy h))
  · exact fun y => chart_deriv (limit_deriv .dx h y) (limit_deriv .dy h y)
  · exact unimodular h
  intro r
  obtain ⟨j,q⟩ := (s.covered h.2).exists
  refine ⟨2*growth s j t*r,fun y i => (chart_lower h q.le y).trans ?_⟩
  exact mul_le_mul_of_nonneg_left i (by unfold growth;positivity)

/-- For `0 ≤ t < s.expiry` the limiting particle map `chart s t` is a bijection of the plane. -/
theorem chart_bijective (h : t ∈ Ico 0 s.expiry) : Function.Bijective (chart s t) := by
  obtain ⟨g,i⟩ := chart_inverts h
  exact ⟨i.left.injective,i.right.surjective⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

noncomputable section

open Endpoint Set Filter Topology Scales

open scoped ContDiff

variable {s : Start} {a : State s} {t : ℝ}

/-- The material temperature of a stage does not depend on time: for every stage `a`, every real `t`
and every label `y`, `slice a .temp t y` equals the value of the temperature field `a.θ` at `a.ι y`
and time zero. -/
lemma steady (a : State s) (t : ℝ) (y : Plane) :
    slice a .temp t y = a.θ (a.ι y) (start a.ht) :=
  a.mat.steady.time _ _

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

noncomputable section

open Endpoint Set Metric Filter Topology ContinuousLinearMap

open scoped ENNReal ContDiff

variable {s : Start} {t : ℝ}

/-- The label at time `t` of the particle at a given position, defined as `Function.invFun (chart s
t)`. For `0 ≤ t < s.expiry` it is the two-sided inverse of the limiting particle map (`chart_label`,
`label_chart`); at other times the definition carries no information. -/
def label (s : Start) (t : ℝ) := Function.invFun (chart s t)

/-- The limiting Eulerian velocity at time `t` and position `x`: the pair of material velocity
components `limitSlice s .ux t` and `limitSlice s .uy t` at the label of the particle that is at `x`
at time `t`. -/
def velocity (s : Start) (t : ℝ) (x : Plane) :=
  (limitSlice s .ux t (label s t x), limitSlice s .uy t (label s t x))

/-- The clockwise vorticity of the limiting Eulerian velocity `(u₁, u₂) = velocity s t`: `omega s t
x = ∂₂u₁(x) - ∂₁u₂(x)`. This is minus the usual scalar curl `∂₁u₂ - ∂₂u₁`. -/
def omega (s : Start) (t : ℝ) (x : Plane) :=
  (fderiv ℝ (velocity s t) x ey).1 - (fderiv ℝ (velocity s t) x ex).2

/-- The Eulerian temperature `theta s t x`, defined as minus the material temperature at the label
of the particle that is at `x` at time `t`. In the material equations the temperature enters as the
force `+θ e₂`, so the force expressed through `theta` is `-theta · e₂`. With this sign and the
clockwise vorticity `omega`, the vorticity equation has the right-hand side `+∂₁ theta`
(`equations`). -/
def theta (s : Start) (t : ℝ) (x : Plane) := -limitSlice s .temp t (label s t x)

/-- For `0 ≤ t < s.expiry` and every position `x`, `chart s t (label s t x) = x`. -/
lemma chart_label (h : t ∈ Ico 0 s.expiry) (x : Plane) : chart s t (label s t x) = x :=
  Function.rightInverse_invFun (chart_bijective h).2 x

/-- For `0 ≤ t < s.expiry` and every label `x`, `label s t (chart s t x) = x`. -/
lemma label_chart (h : t ∈ Ico 0 s.expiry) (x : Plane) : label s t (chart s t x) = x :=
  Function.leftInverse_invFun (chart_bijective h).1 x

/-- For `0 ≤ t < s.expiry` the map `label s t` is differentiable at every position `x`, with
derivative the adjugate of the limiting deformation gradient at the label of `x`. Since the
determinant is one, this is the inverse matrix. -/
lemma label_deriv (h : t ∈ Ico 0 s.expiry) (x : Plane) :
    HasFDerivAt (label s t) (Atlas.linear (cof (deformationLimit s (t,label s t x)))) x := by
  obtain ⟨g,k⟩ := chart_inverts h
  have e : label s t = g := funext fun y =>
    (chart_bijective h).1 ((chart_label h y).trans (k.right y).symm)
  rw [e]
  exact k.derivative x

/-- For `0 ≤ t < s.expiry` the inverse particle map `label s t` is of class `C¹` on the plane. -/
theorem label_c1 (h : t ∈ Ico 0 s.expiry) : ContDiff ℝ 1 (label s t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨p,rfl⟩ := (chart_bijective h).2 x
  have a : ContDiffAt ℝ 1 (chart s t) p :=
    (contDiff_id.add ((limit_c1 .dx h).prodMk (limit_c1 .dy h))).contDiffAt
  have d : HasFDerivAt (chart s t) (Atlas.invLin (unimodular h p) : Hom Plane Plane) p :=
    chart_deriv (limit_deriv .dx h p) (limit_deriv .dy h p)
  exact (a.to_localInverse d (by simp)).congr_of_eventuallyEq
    ((a.hasStrictFDerivAt d (by simp)).localInverse_unique (Eventually.of_forall (label_chart h)))

/-- For `0 ≤ t < s.expiry` the Eulerian velocity `velocity s t` is of class `C¹` on the plane. -/
theorem velocity_c1 (h : t ∈ Ico 0 s.expiry) : ContDiff ℝ 1 (velocity s t) :=
  ((limit_c1 .ux h).prodMk (limit_c1 .uy h)).comp (label_c1 h)

/-- For `0 ≤ t < s.expiry` the derivative of the Eulerian velocity at the position `x` is the
limiting velocity gradient, the first entry of `gradientLimit s`, at time `t` and the label of
`x`. -/
lemma velocity_deriv (h : t ∈ Ico 0 s.expiry) (x : Plane) :
    HasFDerivAt (velocity s t) (Atlas.linear (gradientLimit s (t,label s t x)).1) x := by
  let p := (t,label s t x)
  let F := deformationLimit s p
  let M := (gradientLimit s p).1
  have e : (Atlas.linear (product M F)).comp (Atlas.linear (cof F)) = Atlas.linear M := by
    apply ContinuousLinearMap.ext
    intro y
    have j : det F = 1 := unimodular h _
    rw [comp_apply,Atlas.linear_on,Atlas.linear_on,Atlas.linear_on,times_product,times_cof,j,
      one_byScalar]
  change HasFDerivAt (velocity s t) (Atlas.linear M) x
  rw [← e,linear_rows (product M F)]
  exact ((limit_deriv .ux h p.2).prodMk (limit_deriv .uy h p.2)).comp x (label_deriv h x)

/-- For `0 ≤ t < s.expiry` the Eulerian clockwise vorticity at `x` equals the limiting material one
at the label of `x`: `omega s t x = clockwise s (label s t x) t`. -/
lemma omega_eq (h : t ∈ Ico 0 s.expiry) (x : Plane) :
    omega s t x = clockwise s (label s t x) t := by
  rw [omega,(velocity_deriv h x).fderiv,clockwise,Vortex.spin,neg_sub]
  simp only [linear_rows,ContinuousLinearMap.prod_apply,carrier_y,carrier_x]

/-- Let `0 ≤ t < s.expiry`. If `g` has compact support and `f x = g (label s t x)` for every
position `x`, then `f` has compact support, because its support lies in the image of the support of
`g` under the continuous map `chart s t`. -/
lemma compact_after {f g : Plane → ℝ} (h : t ∈ Ico 0 s.expiry)
    (k : HasCompactSupport g) (w : ∀ x, f x = g (label s t x)) : HasCompactSupport f := by
  have c : Continuous (chart s t) := continuous_id.add
    ((limit_c1 .dx h).continuous.prodMk (limit_c1 .dy h).continuous)
  apply HasCompactSupport.of_support_subset_isCompact (k.image c)
  intro x i
  refine ⟨label s t x,subset_tsupport g ?_,chart_label h x⟩
  exact fun j => i ((w x).trans j)

/-- At each fixed time `0 ≤ t < s.expiry` the clockwise vorticity `omega s t` and the temperature
`theta s t` have compact support in the plane. No bound on the supports that is uniform in time is
stated. -/
theorem compact_fields (h : t ∈ Ico 0 s.expiry) :
    HasCompactSupport (omega s t) ∧ HasCompactSupport (theta s t) :=
  ⟨compact_after h (compact_material h).1 (omega_eq h),
    compact_after h (compact_material h).2.neg (fun _ => rfl)⟩

set_option linter.flexible false in
-- For each reflection `simp` rewrites the hypothesis `v` and the goal, both components at once; the
-- last line of the case closes what is left.
/-- The particle map of every stage commutes with both coordinate reflections: `placement a t
(Mirror.map m y) = Mirror.map m (placement a t y)` for `m = .R`, `(y₁, y₂) ↦ (y₁, -y₂)`, and `m =
.S`, `(y₁, y₂) ↦ (-y₁, y₂)`, and for every real `t`. -/
lemma placement_mirror (a : State s) (m : Mirror.Axis) (t : ℝ) (y : Plane) :
    placement a t (Mirror.map m y) = Mirror.map m (placement a t y) := by
  let τ := clampTime a.ht t
  have q : a.groupAct.R.vec a.X.1 = a.X.1 := congrArg Prod.fst a.reflects.bodyR
  have r : a.groupAct.S.vec a.X.1 = a.X.1 := congrArg Prod.fst a.reflects.bodyS
  cases m with
  | R =>
    have v := congrArg (fun x => spot x (a.ι y) τ) q
    simp [spot,Mirror.Lift.vec,Mirror.Lift.field,a.groupAct.R.phys,Mirror.sx,Mirror.sy] at v
    change placement a t (y.1,-y.2) = _
    simp [placement,slice,field,Mirror.map,Prod.map,Prod.ext_iff,τ] at v ⊢
    exact ⟨v.1,by linarith! only [v.2]⟩
  | S =>
    have v := congrArg (fun x => spot x (a.ι y) τ) r
    simp [spot,Mirror.Lift.vec,Mirror.Lift.field,a.groupAct.S.phys,Mirror.sx,Mirror.sy] at v
    change placement a t (-y.1,y.2) = _
    simp [placement,slice,field,Mirror.map,Prod.map,Prod.ext_iff,τ] at v ⊢
    exact ⟨by linarith! only [v.1],v.2⟩

/-- For `0 ≤ t < s.expiry` the limiting particle map commutes with each of the two coordinate
reflections. -/
lemma chart_mirror (h : t ∈ Ico 0 s.expiry) (m : Mirror.Axis) (y : Plane) :
    chart s t (Mirror.map m y) = Mirror.map m (chart s t y) := by
  have q : Continuous (Mirror.map m) := by cases m <;> simp only [Mirror.map] <;> fun_prop
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_chart h _)
    ((q.tendsto _).comp (tendsto_chart h y)) (Eventually.of_forall fun n =>
      placement_mirror (s.run n) m t y)

/-- For `0 ≤ t < s.expiry` the inverse particle map `label s t` commutes with each of the two
coordinate reflections. -/
lemma label_mirror (h : t ∈ Ico 0 s.expiry) (m : Mirror.Axis) (y : Plane) :
    label s t (Mirror.map m y) = Mirror.map m (label s t y) := by
  apply (chart_bijective h).1
  rw [chart_label h,chart_mirror h,chart_label h]

/-- For `0 ≤ t < s.expiry` the clockwise vorticity `omega s t` is odd under each of the reflections
`(x₁, x₂) ↦ (x₁, -x₂)` and `(x₁, x₂) ↦ (-x₁, x₂)`. In particular it vanishes on both coordinate
axes, hence on the wall `x₂ = 0`. -/
lemma omega_odd (h : t ∈ Ico 0 s.expiry) (m : Mirror.Axis) (x : Plane) :
    omega s t (Mirror.map m x) = -omega s t x := by
  rw [omega_eq h,omega_eq h,label_mirror h,clock_odd h]

/-- For `0 ≤ t < s.expiry` the temperature `theta s t` is even in the first coordinate: its values
at `(-x₁, x₂)` and `(x₁, x₂)` agree. -/
lemma theta_even (h : t ∈ Ico 0 s.expiry) (x : Plane) :
    theta s t (Mirror.map .S x) = theta s t x := by
  rw [theta,theta,label_mirror h,temp_even h]

/-- For `0 ≤ t < s.expiry` the limiting material temperature is odd in the second label coordinate:
its value at `(y₁, -y₂)` is minus its value at `(y₁, y₂)`. Here `Mirror.map .R` is the reflection
across the wall. -/
lemma temp_odd (h : t ∈ Ico 0 s.expiry) (y : Plane) :
    limitSlice s .temp t (Mirror.map .R y) = -limitSlice s .temp t y := by
  refine tendsto_nhds_unique_of_eventuallyEq (slice_converges .temp h _)
    (slice_converges .temp h _).neg (Eventually.of_forall fun n => ?_)
  let a := s.run n
  have k := congrArg (fun x : Field a.P a.T => x (a.ι y) (clampTime a.ht t)) a.reflects.tempR
  exact neg_eq_iff_eq_neg.mp (by simpa [Mirror.sy,Mirror.Lift.field,a.groupAct.R.phys] using! k)

/-- For `0 ≤ t < s.expiry` the temperature `theta s t` is odd under the reflection `(x₁, x₂) ↦ (x₁,
-x₂)` across the wall. -/
lemma theta_odd (h : t ∈ Ico 0 s.expiry) (x : Plane) :
    theta s t (Mirror.map .R x) = -theta s t x := by
  rw [theta,theta,label_mirror h,temp_odd h]

/-- For `0 ≤ t < s.expiry` the temperature `theta s t` vanishes on the wall `x₂ = 0`. -/
lemma theta_wall (h : t ∈ Ico 0 s.expiry) (x : Plane) (q : x.2 = 0) : theta s t x = 0 := by
  have i := theta_odd h x
  rw [show Mirror.map .R x = x by simp [Mirror.map,Prod.ext_iff,q]] at i
  linarith only [i]

/-- For `0 ≤ t < s.expiry` the temperature `theta s t` vanishes at every point with `x₁ = 0`. -/
lemma theta_axis (h : t ∈ Ico 0 s.expiry) (x : Plane) (q : x.1 = 0) :
    theta s t x = 0 := by
  have i := label_mirror h .S x
  rw [show Mirror.map .S x = x by simp [Mirror.map,Prod.ext_iff,q]] at i
  have j : (label s t x).1 = -(label s t x).1 := congrArg Prod.fst i
  rw [theta,temp_axis h _ (by linarith only [j]),neg_zero]

/-- The supremum of `|omega s t x|` over the open upper half-plane `x₂ > 0`, as an extended
nonnegative real number. -/
def supUpper (s : Start) (t : ℝ) : ℝ≥0∞ :=
  ⨆ x : Plane, ⨆ (_ : 0 < x.2), ‖omega s t x‖ₑ

/-- For `0 ≤ t < s.expiry` the supremum of the absolute vorticity over the open upper half-plane
equals the supremum of `|clockwise s y t|` over all labels `y` of the whole plane. The labels are in
bijection with the positions, the vorticity is odd in `x₂`, and it vanishes on the line `x₂ = 0`. -/
lemma supUpper_eq (h : t ∈ Ico 0 s.expiry) :
    supUpper s t = ⨆ y : Plane, ‖clockwise s y t‖ₑ := by
  have e : (⨆ x : Plane, ‖omega s t x‖ₑ) = ⨆ y : Plane, ‖clockwise s y t‖ₑ := by
    rw [← (show Function.Surjective (label s t) from
      fun y => ⟨chart s t y,label_chart h y⟩).iSup_comp (fun y => ‖clockwise s y t‖ₑ)]
    simp only [omega_eq h]
  rw [←e]
  apply le_antisymm
  · exact iSup_le fun y => iSup_le fun _ => le_iSup (fun p => ‖omega s t p‖ₑ) y
  apply iSup_le
  intro y
  have q (z : Plane) (i : 0 < z.2) : ‖omega s t z‖ₑ ≤ supUpper s t :=
    le_iSup_of_le z (le_iSup_of_le i le_rfl)
  rcases lt_trichotomy y.2 0 with l|i|u
  · have b := q (Mirror.map .R y) (show 0 < -y.2 from neg_pos.mpr l)
    rwa [omega_odd h,eNorm_neg] at b
  · have v := omega_odd h .R y
    rw [show Mirror.map .R y = y by simp [Mirror.map,Prod.ext_iff,i]] at v
    rw [show omega s t y = 0 by linarith only [v],eNorm_zero]
    exact bot_le
  exact q y u

/-- For `0 ≤ t < s.expiry` the vorticity is bounded on the open upper half-plane: `supUpper s t <
∞`. -/
theorem supUpper_finite (h : t ∈ Ico 0 s.expiry) : supUpper s t < ⊤ := by
  rw [supUpper_eq h]
  exact sup_finite s t h

/-- The supremum `supUpper s t` of the absolute vorticity over the open upper half-plane tends to
infinity as `t` increases to `s.expiry`. This is a limit through all times, not only along a
sequence. It follows from `sup_diverges` for the material vorticity. -/
theorem supUpper_diverges (s : Start) :
    Tendsto (supUpper s) (𝓝[<] s.expiry) (𝓝 ⊤) := by
  apply (sup_diverges s).congr'
  filter_upwards [Ioo_mem_nhdsLT s.duration] with t i
  exact (supUpper_eq (s:=s) (t:=t) ⟨i.1.le,i.2⟩).symm

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail
