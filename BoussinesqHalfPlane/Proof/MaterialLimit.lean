/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.PersistentShear

/-!
# First-order convergence in material coordinates

The deformation gradients F of the stages solve the matrix equation F' = M F, F(0) = I, with
uniformly convergent velocity gradients M. Gronwall's inequality gives their convergence, uniform in
all labels on closed time intervals before the lifespan (`deformation_uniform`). The first label
derivatives of displacement, velocity, acceleration and temperature are fixed continuous functions
of F, of M, of the negative pressure Hessian and of the temperature gradient (`rebuild`,
`field_grad`), so they converge uniformly as well (`first_uniform`).

By the reflection symmetries all seven components vanish at the label 0. Hence their limits
`limitSlice` exist at every label and are C¹ in the label at each time before the lifespan
(`slice_converges`, `limit_deriv`, `limit_c1`). The argument uses no information on the supports of
the projected corrections.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

noncomputable section

open Endpoint Set Filter Topology Scales

variable {s : Start} {a : State s} {L : ℝ} {m n j : ℕ}

/-- The path in time, with values in ℝ², of a vector field x at the fixed label p. -/
def lineVec {P : Type} {T : ℝ} (x : Vec P T) (p : P) : Path T Plane :=
  (x.1 p).prodMk (x.2 p)

/-- The path in time, with values in the real 2×2 matrices, of a matrix field F at the fixed label
p. -/
def lineMat {P : Type} {T : ℝ} (F : Mat P T) (p : P) : Path T (Quad ℝ) :=
  (lineVec F.1 p).prodMk (lineVec F.2 p)

/-- If the matrix field G is the time derivative of the matrix field F in the integrated sense, then
at each label p the matrix path of G is the time derivative of the matrix path of F. -/
lemma lineRate {P : Type} {T : ℝ} {ht : 0<T} {F G : Mat P T}
    (i : Evolves ht F G) (p : P) : Rate ht (lineMat F p) (lineMat G p) := by
  have e {x y : Vec P T} (h : Moves ht x y) :
      Rate ht (lineVec x p) (lineVec y p) :=
    (h.x p).pair (h.y p) (fun _ => rfl) (fun _ => rfl)
  exact (e i.x).pair (e i.y) (fun _ => rfl) (fun _ => rfl)

/-- The deformation gradient of the stage a at the physical label y as a function of all real times:
its value at time 0 plus the integral of its time derivative, which is continued outside [0,T] by
its values at the endpoints. -/
def extended (a : State s) (y : Plane) :=
  contPath a.ht (lineMat (frame a.ι a.X.1) (a.ι y)) (lineMat (D a.ι a.X.2.1) (a.ι y))

/-- The function `extended a y` is continuous on ℝ. -/
lemma extended_continuous (a : State s) (y : Plane) : Continuous (extended a y) :=
  contPath_c _ _ _

/-- For t ∈ [0,T], `extended a y t` is the deformation gradient F of the stage a at the label y and
time t. -/
lemma extended_eq (a : State s) (y : Plane) (t : ℝ) (h : t ∈ Icc 0 a.T) :
    extended a y t = (physical a y t).F := by
  let u : Time a.T := ⟨t,h⟩
  change extended a y u = (atPath a.ι a.θ a.X (a.ι y) (clampTime a.ht u)).F
  rw [clamp_eq]
  exact (lineRate (a.mat.exactPath.path.frames a.mat.energy.nice a.ι).pos (a.ι y)).eq u

/-- For t ∈ [0,T], endpoints included, `extended a y` has the two-sided derivative M F at t, where M
is the velocity gradient `matrix a y t` and F = `extended a y t`. -/
lemma extended_deriv (a : State s) (y : Plane) (t : ℝ) (h : t ∈ Icc 0 a.T) :
    HasDerivAt (extended a y) (product (matrix a y t) (extended a y t)) t := by
  let u : Time a.T := ⟨t,h⟩
  rw [extended_eq a y t h]
  change HasDerivAt (extended a y) (product (atPath a.ι a.θ a.X (a.ι y) (clampTime a.ht u)).M
    (atPath a.ι a.θ a.X (a.ι y) (clampTime a.ht u)).F) u.val
  rw [clamp_eq,Scene.M,spatial_back (a.mat.trueAt (a.ι y) u).det]
  exact contPath_d _ _ a.ht u

/-- At time 0 the function `extended a y` is the identity matrix. -/
lemma extended_init (a : State s) (y : Plane) : extended a y 0 = unit := by
  rw [extended_eq a y 0 ⟨le_rfl,a.ht.le⟩]
  change entries (frame a.ι a.X.1) (a.ι y) (clampTime a.ht (start a.ht)) = unit
  rw [clamp_eq]
  exact frame_init a.mat.exactPath.init a.mat.energy.nice.a _

/-- For real 2×2 matrices with the maximum norm of the entries, ‖AF - BG‖ ≤ 2‖A‖‖F - G‖ + 2‖A -
B‖‖G‖. -/
lemma product_change (F G A B : Quad ℝ) :
    ‖product A F-product B G‖ ≤ 2*‖A‖*‖F-G‖ + 2*‖A-B‖*‖G‖ := by
  have h : product A F-product B G = product A (F-G) + product (A-B) G := by
    apply Prod.ext <;> apply Prod.ext <;>
      simp only [product,times,turn,pair,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,
        Prod.snd_add] <;> ring
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_product _ _) (norm_product _ _))

/-- The constant 2(2 + W), where W is the bound `motionBound` for the velocity gradient at the index
of stage j. It is the Gronwall constant used for all stages after j. -/
def rateBound (s : Start) (j : ℕ) := 2*(2+motionBound (s.run j).i)

/-- The Gronwall factor exp(`rateBound s j` · L), which bounds the deformation gradients of all
stages n ≥ j on [0,L] when L is at most the starting time of stage j (`frameBound`). -/
def growth (s : Start) (j : ℕ) (L : ℝ) := Real.exp (rateBound s j * L)

/-- The constant `rateBound s j` is nonnegative. -/
lemma rateBound_nn (s : Start) (j : ℕ) : 0 ≤ rateBound s j := by
  have k : 0 < motionBound (s.run j).i := level_pos _ _ _
  unfold rateBound
  positivity

/-- If t ∈ [0,L] and L < `s.expiry`, then t lies in the existence interval of every stage. -/
lemma validAt (s : Start) (i : ℕ) {t : ℝ} (h : t ∈ Icc 0 L) (q : L < s.expiry) :
    t ∈ Icc 0 (s.run i).T :=
  ⟨h.1, h.2.trans ((q.trans (s.after i)).le.trans (s.run i).valid)⟩

/-- Let L < `s.expiry` and L ≤ `s.stamp j`. For every stage n ≥ j, every label and every t ∈ [0,L],
twice the norm of the velocity gradient of stage n is at most `rateBound s j`. -/
lemma speedBound {t : ℝ} (q : L < s.expiry) (k : L ≤ s.stamp j)
    (i : j ≤ n) (y : Plane) (h : t ∈ Icc 0 L) :
    2*‖matrix (s.run n) y t‖ ≤ rateBound s j := by
  let b := s.run j
  let v : Time b.endTime := ⟨t,h.1,h.2.trans ((q.trans (s.after j)).le)⟩
  have old : ‖matrix b y t‖ ≤ motionBound b.i := by
    change ‖matrix b y v‖ ≤ _
    rw [show y = y-core+core from (sub_add_cancel y core).symm,matrix_clip]
    exact (b.real _ _).speed
  have u := sumValues (s:=s) (n:=n) (m:=j) (t,y) h.1 (h.2.trans k) i
  have z : ‖matrix (s.run n) y t - matrix b y t‖ ≤ 2 := by
    apply (show ‖matrix (s.run n) y t - matrix b y t‖ ≤
      ‖values (s.run n) (t,y)-values b (t,y)‖ from le_max_left _ _).trans
    linarith only [u,allotted_nn (s.run j).i,allotted_le (s.run n).i]
  unfold rateBound
  linarith only [old,(norm_sub_norm_le _ _).trans z]

/-- Let L < `s.expiry` and L ≤ `s.stamp j`. For every stage n ≥ j, every label and every t ∈ [0,L],
the norm of the deformation gradient of stage n is at most `growth s j L`. -/
lemma frameBound {t : ℝ} (q : L < s.expiry) (k : L ≤ s.stamp j)
    (i : j ≤ n) (y : Plane) (h : t ∈ Icc 0 L) :
    ‖extended (s.run n) y t‖ ≤ growth s j L := by
  let a := s.run n
  have init : ‖extended a y 0‖ ≤ 1 := by
    rw [extended_init]
    simp [unit,Prod.norm_def]
  have d := norm_le_gronwallBound_of_norm_deriv_right_le
    (a:=0) (b:=L) (δ:=1) (K:=rateBound s j) (ε:=0)
    (f:=extended a y) (f':=fun v => product (matrix a y v) (extended a y v))
    (extended_continuous a y).continuousOn
    (fun v u => (extended_deriv a y v (validAt s n ⟨u.1,u.2.le⟩ q)).hasDerivWithinAt)
    init (fun v u => (norm_product _ _).trans ((mul_le_mul_of_nonneg_right
      (speedBound q k i y ⟨u.1,u.2.le⟩) (norm_nonneg _)).trans_eq (add_zero _).symm)) t h
  rw [sub_zero,gronwallBound_ε0,one_mul] at d
  exact d.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.2 (rateBound_nn s j)))

/-- The number 2 · (2·2⁻ⁱ) · `growth s j L`, where i is the index of stage m. It bounds the
inhomogeneous term in the differential inequality for the difference of the deformation gradients of
stage m and a later stage. -/
def sourceError (s : Start) (j : ℕ) (L : ℝ) (m : ℕ) :=
  2 * (2*(1/2:ℝ)^(s.run m).i) * growth s j L

/-- The Gronwall bound at time L for a quantity that starts from 0 and whose derivative is bounded
by `rateBound s j` times its norm plus `sourceError s j L m`. -/
def distortion (s : Start) (j : ℕ) (L : ℝ) (m : ℕ) :=
  gronwallBound 0 (rateBound s j) (sourceError s j L m) L

/-- For fixed j and L, the bounds `distortion s j L m` tend to zero as m → ∞. -/
lemma distortion_zero (s : Start) (j : ℕ) (L : ℝ) :
    Tendsto (distortion s j L) atTop (𝓝 0) := by
  have z : Tendsto (sourceError s j L) atTop (𝓝 0) := by
    simpa only [sourceError,mul_zero,zero_mul,Function.comp_def] using!
      ((tailSmall s).const_mul 2).mul_const (growth s j L)
  have h := ((gronwallBound_continuous_ε 0 (rateBound s j) L).tendsto 0).comp z
  rw [gronwallBound_ε0_δ0] at h
  exact h

/-- The deformation gradient F of the stage a at the pair p = (t,y) of a time and a physical
label. -/
def deform (a : State s) (p : ℝ × Plane) := (physical a p.2 p.1).F

/-- Let L < `s.expiry`, L ≤ `s.stamp j` and j ≤ m ≤ n. At every label and every time in [0,L], the
deformation gradients of the stages n and m differ by at most `distortion s j L m`. -/
lemma deform_tail (q : L < s.expiry) (k : L ≤ s.stamp j)
    (i : j ≤ m) (w : m ≤ n) (p : ℝ × Plane) (h : p.1 ∈ Icc 0 L) :
    dist (deform (s.run n) p) (deform (s.run m) p) ≤ distortion s j L m := by
  let a := s.run n
  let b := s.run m
  let y := p.2
  let x (v : ℝ) := extended a y v - extended b y v
  let dx (v : ℝ) := product (matrix a y v) (extended a y v) -
    product (matrix b y v) (extended b y v)
  have init : ‖x 0‖ ≤ 0 := by simp only [x,extended_init,sub_self,norm_zero,le_refl]
  have d (v : ℝ) (u : v ∈ Ico 0 L) :
      HasDerivWithinAt x (dx v) (Ici v) v :=
    ((extended_deriv a y v (validAt s n ⟨u.1,u.2.le⟩ q)).sub
      (extended_deriv b y v (validAt s m ⟨u.1,u.2.le⟩ q))).hasDerivWithinAt
  have e (v : ℝ) (u : v ∈ Ico 0 L) :
      ‖dx v‖ ≤ rateBound s j * ‖x v‖ + sourceError s j L m := by
    have c := tailValues (s:=s) (m:=m) (n:=n) (v,y) u.1
      (u.2.le.trans (k.trans (s.rising.monotone i))) w
    rw [dist_eq_norm] at c
    have t : ‖matrix a y v - matrix b y v‖ ≤ 2*(1/2:ℝ)^(s.run m).i :=
      (le_max_left _ _).trans c
    exact (product_change _ _ _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_right (speedBound q k (i.trans w) y ⟨u.1,u.2.le⟩) (norm_nonneg _))
      (mul_le_mul (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 2))
        (frameBound q k i y ⟨u.1,u.2.le⟩) (norm_nonneg _) (by positivity)))
  have z := norm_le_gronwallBound_of_norm_deriv_right_le
    ((extended_continuous a y).sub (extended_continuous b y)).continuousOn d init e p.1 h
  rw [sub_zero] at z
  have nn : 0 ≤ sourceError s j L m := by unfold sourceError growth; positivity
  rw [dist_eq_norm,deform,deform,←extended_eq _ _ _ (validAt s n h q),
    ←extended_eq _ _ _ (validAt s m h q)]
  exact z.trans (gronwallBound_mono le_rfl nn (rateBound_nn s j) h.2)

/-- The limit as n → ∞ of the deformation gradients of the stages at p = (t,y). It is the actual
limit when 0 ≤ t < `s.expiry` (`deformation_at`); at other times the definition gives an unspecified
value if there is no convergence. -/
def deformationLimit (s : Start) (p : ℝ × Plane) :=
  limUnder atTop (fun n => deform (s.run n) p)

/-- At every label and every time t with 0 ≤ t < `s.expiry`, the deformation gradients of the stages
converge to `deformationLimit`. -/
theorem deformation_at {p : ℝ × Plane} (h : p.1 ∈ Ico 0 s.expiry) :
    Tendsto (fun n => deform (s.run n) p) atTop (𝓝 (deformationLimit s p)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  obtain ⟨j,k⟩ := (s.covered h.2).exists
  intro ε e
  obtain ⟨m,i,z⟩ := ((eventually_ge_atTop j).and
    ((distortion_zero s j p.1).eventually (gt_mem_nhds e))).exists
  exact ⟨m,fun n w => (deform_tail h.2 k.le i w p ⟨h.1,le_rfl⟩).trans_lt z⟩

/-- For every L < `s.expiry`, the deformation gradients of the stages converge to `deformationLimit`
uniformly over all times in [0,L] and all labels of the plane. -/
theorem deformation_uniform (q : L < s.expiry) :
    TendstoUniformlyOn (fun n => deform (s.run n)) (deformationLimit s) atTop
      (Icc 0 L ×ˢ (univ : Set Plane)) := by
  obtain ⟨j,k⟩ := (s.covered q).exists
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε e
  filter_upwards [eventually_ge_atTop j,
    (distortion_zero s j L).eventually (gt_mem_nhds e)] with m i z
  intro p h
  apply lt_of_le_of_lt _ z
  have c := deformation_at (s:=s) (p:=p) ⟨h.1.1,h.1.2.trans_lt q⟩
  exact le_of_tendsto (c.dist tendsto_const_nhds)
    (eventually_atTop.mpr ⟨m,fun n w => deform_tail q k.le i w p h.1⟩)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

noncomputable section

open Endpoint Set Filter Topology Scales

open scoped ContDiff

variable {s : Start} {L t : ℝ}

/-- The type of quadruples (F, (M, Q, g)): a deformation gradient together with the velocity
gradient, the negative pressure Hessian and the temperature gradient in physical variables. -/
abbrev RawValues := Quad ℝ × Values

/-- The quadruple (F, (M, Q, g)) of the stage a at the pair p = (t,y) of a time and a physical
label. -/
def raw (a : State s) (p : ℝ × Plane) : RawValues := (deform a p,values a p)

/-- The quadruple of the limits `deformationLimit` and `gradientLimit` at p = (t,y). -/
def rawLimit (s : Start) (p : ℝ × Plane) : RawValues :=
  (deformationLimit s p,gradientLimit s p)

/-- The set [0,L] × ℝ² of all pairs of a time in [0,L] and a label of the plane. -/
def slab (L : ℝ) := Icc 0 L ×ˢ (univ : Set Plane)

/-- For every L < `s.expiry`, the quadruples `raw` of the stages converge to `rawLimit` uniformly on
[0,L] × ℝ². -/
lemma raw_uniform (q : L < s.expiry) :
    TendstoUniformlyOn (fun n => raw (s.run n)) (rawLimit s) atTop (slab L) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε e
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (deformation_uniform q) ε e,
    Metric.tendstoUniformlyOn_iff.mp (uniform q) ε e] with n i j
  intro p h
  exact max_lt (i p h) (j p h)

/-- Let f be a continuous map from the quadruples (F, (M, Q, g)) to a normed space. For every L <
`s.expiry`, the functions f ∘ `raw` of the stages converge to f ∘ `rawLimit` uniformly on [0,L] ×
ℝ². The quadruples stay in a fixed compact ball for all large stages, and f is uniformly continuous
there. -/
lemma compact_read {E : Type*} [NormedAddCommGroup E] {f : RawValues → E}
    (hf : Continuous f) (q : L < s.expiry) :
    TendstoUniformlyOn (fun n p => f (raw (s.run n) p)) (fun p => f (rawLimit s p))
      atTop (slab L) := by
  obtain ⟨j,k⟩ := (s.covered q).exists
  let b := s.run j
  let A := Scales.scale 13 b.i
  let B := max (growth s j L) (2+2*A*A)
  have hF : ∀ᶠ n in atTop, ∀ p ∈ slab L, raw (s.run n) p ∈ Metric.closedBall 0 B := by
    filter_upwards [eventually_ge_atTop j] with n i
    intro p h
    rw [Metric.mem_closedBall,dist_zero_right]
    change max ‖deform (s.run n) p‖ ‖values (s.run n) p‖ ≤ _
    apply max_le_max
    · rw [deform,←extended_eq _ _ _ (validAt s n h.1 q)]
      exact frameBound q k.le i p.2 h.1
    have u := sumValues (s:=s) (m:=j) (n:=n) p h.1.1 (h.1.2.trans k.le) i
    have w : ‖values (s.run n) p-values b p‖ ≤ 2 := by
      linarith only [u,allotted_nn (s.run j).i,allotted_le (s.run n).i]
    have r := Rest.ofSize (b.mat.stored.scene (b.ι p.2) (clampTime b.ht p.1)) le_rfl le_rfl
    have old : ‖values b p‖ ≤ 2*A*A := max_le r.speed (max_le r.pressure r.heat)
    exact (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans w)).trans
      (add_le_add le_rfl old)
  have hi : ∀ p ∈ slab L, rawLimit s p ∈ Metric.closedBall 0 B :=
    fun p h => Metric.isClosed_closedBall.mem_of_tendsto
      ((raw_uniform q).tendsto_at h) (hF.mono fun _ i => i p h)
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually hF hi
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous hf.continuousOn) (raw_uniform q)

/-- The seven scalar components of a material solution: `dx`, `dy` for the displacement, `ux`, `uy`
for the velocity, `ax`, `ay` for the acceleration and `temp` for the temperature. -/
inductive Component | dx | dy | ux | uy | ax | ay | temp

/-- The chosen scalar component of the stage a, as a field on its label space with values in the
continuous functions of time on [0,T]. -/
def field (a : State s) : Component → Field a.P a.T
  | .dx => a.X.1.1
  | .dy => a.X.1.2
  | .ux => a.X.2.1.1
  | .uy => a.X.2.1.2
  | .ax => a.X.2.2.1
  | .ay => a.X.2.2.2
  | .temp => a.θ

/-- The label gradient of the chosen component, given the deformation gradient F, its first and
second time derivatives V and L and the temperature gradient x: a row of F - I for the displacement,
of V for the velocity, of L for the acceleration, and x for the temperature. -/
def frameRow (i : Component) (F V L : Quad ℝ) (x : Plane) : Plane :=
  match i with
  | .dx => (F-unit).1
  | .dy => (F-unit).2
  | .ux => V.1
  | .uy => V.2
  | .ax => L.1
  | .ay => L.2
  | .temp => x

/-- The label derivative of the chosen component, as a linear functional on the plane, computed from
the quadruple (F, (M, Q, g)). The temperature gradient in labels is x = Fᵀg, the time derivative of
F is M F, and its second time derivative is Q F plus the matrix whose first row is 0 and whose
second row is x (the buoyancy term). The result is the scalar product with the corresponding row
(`frameRow`). -/
def rebuild (i : Component) (p : RawValues) : Hom Plane ℝ :=
  let f := p.1
  let x := times (turn f) p.2.2.2
  carrier (frameRow i f (product p.2.1 f) ((0,x)+product p.2.2.1 f) x)

/-- For each component, `rebuild i` depends continuously on the quadruple (F, (M, Q, g)). -/
lemma rebuild_continuous (i : Component) : Continuous (rebuild i) := by
  unfold rebuild
  cases i <;> simp only [frameRow,carrier,product,times,pair,turn] <;> fun_prop

/-- For a scene satisfying the identities of an exact solution (determinant one, the acceleration
law and symmetry of Q), the functional `rebuild i` computed from F, M, Q and g is the scalar product
with the row of F - I, V, L or x that belongs to the component i. -/
lemma read_eq (i : Component) (u : Scene) (h : u.TrueAt) :
    rebuild i (u.F,readScene u) = carrier (frameRow i u.F u.V u.L u.x) := by
  simp only [rebuild,readScene,Scene.M,Scene.Q,Scene.g,spatial_back h.det,covec_pull h.det,
    ← sub_eq_iff_eq_add.mp h.law]

/-- For each stage and each component, `rebuild i` applied to the quadruple of the stage at p =
(t,y) is the scalar product with the label gradient of that component at the label y and the time t,
clamped to [0,T]. -/
lemma field_grad (a : State s) (i : Component) (p : ℝ × Plane) :
    rebuild i (raw a p) =
      carrier (spot (grad a.ι (field a i)) (a.ι p.2) (clampTime a.ht p.1)) := by
  have u := read_eq i (physical a p.2 p.1)
    (a.mat.trueAt (a.ι p.2) (clampTime a.ht p.1))
  refine u.trans ?_
  have eu : entries (unit : Mat a.P a.T) (a.ι p.2) (clampTime a.ht p.1) = unit := rfl
  cases i <;> simp only [frameRow,field,physical,atPath,scene,frames,frame,entries_add,eu,
    add_sub_cancel_left] <;> rfl

/-- A linear functional D on the plane is the scalar product with the vector (D e₁, D e₂). -/
lemma carrier_of (D : Hom Plane ℝ) : carrier (D ex,D ey) = D := by
  apply ContinuousLinearMap.ext
  intro z
  calc
    carrier (D ex,D ey) z = D (z.1 • ex + z.2 • ey) := by
      rw [carrier_val,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      simp only [pair]
      ring
    _ = D z := by rw [show z.1 • ex + z.2 • ey = z by ext <;> simp [ex,ey]]

/-- Each of the seven components of a stage is a C^∞ function of the label with values in the
continuous functions on [0,T]. -/
lemma field_reg (a : State s) (i : Component) : Reg (field a i) := by
  have h := a.mat.energy.nice
  cases i
  · exact h.a.x
  · exact h.a.y
  · exact h.b.x
  · exact h.b.y
  · exact h.c.x
  · exact h.c.y
  · exact a.mat.heat.smooth

/-- The chosen component of the stage a at time t as a real function of the physical label y. The
time is first replaced by the nearest point of [0,T]. -/
def slice (a : State s) (i : Component) (t : ℝ) (y : Plane) :=
  field a i (a.ι y) (clampTime a.ht t)

/-- The limit as n → ∞ of the chosen component of the stages at time t and label y. It is the actual
limit when 0 ≤ t < `s.expiry` (`slice_converges`); at other times the definition gives an
unspecified value if there is no convergence. -/
def limitSlice (s : Start) (i : Component) (t : ℝ) (y : Plane) :=
  limUnder atTop (fun n => slice (s.run n) i t y)

/-- At every real time t and every label y, the function `slice a i t` has the Fréchet derivative
`rebuild i (raw a (t,y))` at y. -/
lemma slice_deriv (a : State s) (i : Component) (t : ℝ) (y : Plane) :
    HasFDerivAt (slice a i t) (rebuild i (raw a (t,y))) y := by
  let E : Hom (Line a.T) ℝ := ContinuousMap.evalCLM ℝ (clampTime a.ht t)
  let D := E.comp ((fderiv ℝ (field a i) (a.ι y)).comp a.ι)
  have h := (field_reg a i).differentiable (by simp) (a.ι y)
  rw [field_grad]
  change HasFDerivAt (slice a i t) (carrier (D ex,D ey)) y
  rw [carrier_of]
  exact E.hasFDerivAt.comp y (h.hasFDerivAt.comp y a.ι.hasFDerivAt)

/-- For every stage, component and real time t, the function `slice a i t` is C^∞ on the plane. -/
lemma slice_reg (a : State s) (i : Component) (t : ℝ) :
    ContDiff ℝ ∞ (slice a i t) := by
  let E : Hom (Line a.T) ℝ := ContinuousMap.evalCLM ℝ (clampTime a.ht t)
  exact E.contDiff.comp ((field_reg a i).comp a.ι.contDiff)

set_option linter.flexible false in
-- `simp` rewrites the two symmetry hypotheses `m` and `n`, which `linarith` then uses.
/-- All seven components of a stage vanish at the label 0 at every time. For displacement, velocity
and acceleration this follows from the two reflection symmetries, for the temperature from its
vanishing at labels with first coordinate zero. -/
lemma slice_zero (a : State s) (i : Component) (t : ℝ) : slice a i t 0 = 0 := by
  let τ := clampTime a.ht t
  have x : spot a.X.1 0 τ = 0 ∧ spot a.X.2.1 0 τ = 0 ∧ spot a.X.2.2 0 τ = 0 := by
    have z (v : Vec a.P a.T) (r : a.groupAct.R.vec v = v) (s' : a.groupAct.S.vec v = v) :
        spot v 0 τ = 0 := by
      have m := congrArg (fun w : Vec a.P a.T => w.1 0 τ) s'
      have n := congrArg (fun w : Vec a.P a.T => w.2 0 τ) r
      simp [Mirror.Lift.vec,Mirror.Lift.field,Mirror.sx,Mirror.sy] at m n
      exact Prod.ext (show v.1 0 τ = 0 by linarith only [m]) (show v.2 0 τ = 0 by linarith only [n])
    have r := a.reflects.bodyR
    have d := a.reflects.bodyS
    exact ⟨z _ (congrArg Prod.fst r) (congrArg Prod.fst d),
      z _ (congrArg (fun w => w.2.1) r) (congrArg (fun w => w.2.1) d),
      z _ (congrArg (fun w => w.2.2) r) (congrArg (fun w => w.2.2) d)⟩
  rw [slice,map_zero]
  cases i
  · exact congrArg Prod.fst x.1
  · exact congrArg Prod.snd x.1
  · exact congrArg Prod.fst x.2.1
  · exact congrArg Prod.snd x.2.1
  · exact congrArg Prod.fst x.2.2
  · exact congrArg Prod.snd x.2.2
  · rw [field,a.reflects.axis 0 (by simp)]; rfl

/-- For every L < `s.expiry` and each component, the label derivatives of the stages converge
uniformly on [0,L] × ℝ² to `rebuild i` applied to `rawLimit`. -/
theorem first_uniform (i : Component) (q : L < s.expiry) :
    TendstoUniformlyOn (fun n p => fderiv ℝ (slice (s.run n) i p.1) p.2)
      (fun p => rebuild i (rawLimit s p)) atTop (slab L) := by
  simpa only [fun n t y => (slice_deriv (s.run n) i t y).fderiv] using
    (compact_read (rebuild_continuous i) q)

/-- For each time t with 0 ≤ t < `s.expiry` and each component, the functionals `rebuild i (raw ·
(t,y))` of the stages converge to their limit uniformly over all labels y. -/
lemma fixed_uniform (i : Component) (h : t ∈ Ico 0 s.expiry) :
    TendstoUniformlyOn (fun n y => rebuild i (raw (s.run n) (t,y)))
      (fun y => rebuild i (rawLimit s (t,y))) atTop univ :=
  ((compact_read (rebuild_continuous i) h.2).comp (fun y : Plane => (t,y))).mono
    (fun _ _ => ⟨⟨h.1,le_rfl⟩,mem_univ _⟩)

/-- For each time t with 0 ≤ t < `s.expiry`, each component and each label y, the values of the
component in the stages converge to `limitSlice s i t y`. -/
theorem slice_converges (i : Component) (h : t ∈ Ico 0 s.expiry) (y : Plane) :
    Tendsto (fun n => slice (s.run n) i t y) atTop (𝓝 (limitSlice s i t y)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  have z : Tendsto (fun n => slice (s.run n) i t 0) atTop (𝓝 0) := by
    simp only [slice_zero]
    exact tendsto_const_nhds
  exact cauchy_map_of_uniformCauchySeqOn_fderiv isOpen_univ isPreconnected_univ
    (fixed_uniform i h).uniformCauchySeqOn (fun n w _ => slice_deriv (s.run n) i t w)
    (mem_univ (0 : Plane)) (mem_univ y) z.cauchy_map

/-- For each time t with 0 ≤ t < `s.expiry` and each component, the limit `limitSlice s i t` is
differentiable at every label y, with derivative `rebuild i (rawLimit s (t,y))`. -/
theorem limit_deriv (i : Component) (h : t ∈ Ico 0 s.expiry) (y : Plane) :
    HasFDerivAt (limitSlice s i t) (rebuild i (rawLimit s (t,y))) y :=
  hasFDerivAt_of_tendstoUniformlyOn isOpen_univ (fixed_uniform i h)
    (fun n w _ => slice_deriv (s.run n) i t w) (fun w _ => slice_converges i h w) (mem_univ y)

/-- For each time t with 0 ≤ t < `s.expiry`, each of the seven limiting components is a C¹ function
of the label on the whole plane. -/
theorem limit_c1 (i : Component) (h : t ∈ Ico 0 s.expiry) :
    ContDiff ℝ 1 (limitSlice s i t) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y => (limit_deriv i h y).differentiableAt,?_⟩
  rw [show fderiv ℝ (limitSlice s i t) = fun y => rebuild i (rawLimit s (t,y))
    from funext (fun y => (limit_deriv i h y).fderiv)]
  apply continuousOn_univ.mp
  apply (fixed_uniform i h).continuousOn
  refine Eventually.frequently (Eventually.of_forall fun n => ?_)
  rw [show (fun y => rebuild i (raw (s.run n) (t,y))) = fderiv ℝ (slice (s.run n) i t)
    from (funext (fun y => (slice_deriv (s.run n) i t y).fderiv)).symm]
  exact ((slice_reg (s.run n) i t).continuous_fderiv (by simp)).continuousOn

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail
