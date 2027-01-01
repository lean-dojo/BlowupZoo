/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.EulerianLimit

/-!
# Transport along trajectories and finite energy

The limiting particle paths solve the trajectory equation for the limiting velocity (`trajectory`).
Along each path the clockwise vorticity has time derivative equal to the horizontal derivative of
`theta`, and `theta` is constant (`transport`). These laws hold for `0 < t < s.expiry`; they follow
from uniform convergence of first derivatives and need no convergence of second spatial derivatives.
The L² norms of the velocity increments are summable, so the limiting velocity is square integrable
in labels. The particle map has unit Jacobian, and therefore the Eulerian velocity is square
integrable at every time in `[0, s.expiry)` (`finite_energy`).
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

noncomputable section

open Endpoint Set Filter Topology

open scoped ContDiff

variable {s : Start} {L t : ℝ}

/-- Let `v` be the time derivative of the path `u` on `[0, T]` in integrated form (`Rate`). For `0 <
t < T` the function `r ↦ u (clampTime h r)` on the real line has the two-sided derivative `v` at
`t`. -/
lemma rate_clamped {T : ℝ} {h : 0<T} {u v : Line T} (a : Rate h u v) (k : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => u (clampTime h r)) (v (clampTime h t)) t :=
  Temporal.time_derivative a k

/-- For a scene satisfying the pointwise identities `Scene.TrueAt`, the antisymmetric part of the
acceleration gradient is the horizontal temperature derivative: `(L adj F)₂₁ - (L adj F)₁₂ = g₁`,
where `F` is the deformation gradient, `L` its second time derivative and `g` the physical
temperature gradient. The pressure contributes nothing because its Hessian is symmetric. -/
lemma force_spin (u : Scene) (h : u.TrueAt) : Exterior.skew u.F u.L = u.g.1 := by
  have i : Exterior.skew u.F u.C = 0 := sub_eq_zero.mpr h.sym
  rw [Exterior.skew_formula] at i ⊢
  rw [sub_eq_iff_eq_add.mp h.law]
  simp only [Scene.g,covec,times,turn,cof,pair,Prod.fst_add,Prod.snd_add,zero_add]
  linarith only [i]

/-- For every stage `a`, every label `y` and `0 < t < a.T`, the clockwise vorticity `-Vortex.spin
(matrix a y r)` along the particle has at `r = t` the derivative `-g₁`, where `g` is the physical
gradient of the material temperature at the particle. -/
lemma finite_rate (a : State s) (y : Plane) (k : t ∈ Ioo 0 a.T) :
    HasDerivAt (fun r => -Vortex.spin (matrix a y r)) (-(values a (t,y)).2.2.1) t := by
  have h := a.mat.exactPath.path.frames a.mat.energy.nice a.ι
  have q := Exterior.skew_step h.pos h.vel (a.ι y)
  change HasDerivAt _ (-(physical a y t).g.1) t
  have tr : (physical a y t).TrueAt := a.mat.trueAt (a.ι y) (clampTime a.ht t)
  rw [← force_spin _ tr]
  exact (rate_clamped q k).neg

/-- For `0 ≤ t < s.expiry` the derivative of `theta s t` at the position `x` is minus the limiting
physical temperature gradient, the last entry of `gradientLimit s`, at time `t` and the label of
`x`. -/
lemma theta_grad (h : t ∈ Ico 0 s.expiry) (x : Plane) :
    HasFDerivAt (theta s t) (-(carrier (gradientLimit s (t,label s t x)).2.2)) x := by
  let p := (t,label s t x)
  let F := deformationLimit s p
  let g := (gradientLimit s p).2.2
  have e : (carrier (times (turn F) g)).comp (Atlas.linear (cof F)) = carrier g := by
    apply ContinuousLinearMap.ext
    intro y
    have j : det F = 1 := unimodular h _
    rw [ContinuousLinearMap.comp_apply,Atlas.linear_on]
    change pair (times (turn F) g) (times (cof F) y) = pair g y
    rw [times_pair,turn_turn,times_cof,j,one_byScalar]
  change HasFDerivAt (theta s t) (-(carrier g)) x
  rw [←e]
  exact ((limit_deriv .temp h p.2).comp x (label_deriv h x)).neg

/-- For `0 < t < s.expiry` and every label `y`, the limiting clockwise vorticity `clockwise s y` has
at `t` the derivative `-g₁`, where `g` is the limiting temperature gradient in `gradientLimit s (t,
y)`. The derivatives of the stages converge uniformly on compact time intervals, so the equation
passes to the limit. -/
lemma clock_ode (h : t ∈ Ioo 0 s.expiry) (y : Plane) :
    HasDerivAt (clockwise s y) (-(gradientLimit s (t,y)).2.2.1) t := by
  obtain ⟨L,b,c⟩ := exists_between h.2
  have d : Continuous (fun v : RawValues => -v.2.2.2.1) := by fun_prop
  have j : TendstoUniformlyOn (fun n r => -(values (s.run n) (r,y)).2.2.1)
      (fun r => -(gradientLimit s (r,y)).2.2.1) atTop (Ioo 0 L) :=
    ((compact_read d c).comp (fun r : ℝ => (r,y))).mono
      (fun _ k => ⟨Ioo_subset_Icc_self k,mem_univ _⟩)
  exact hasDerivAt_of_tendstoUniformlyOn (f:=fun n r => -Vortex.spin (matrix (s.run n) y r))
    isOpen_Ioo j (Eventually.of_forall fun n _ k =>
      finite_rate _ y ⟨k.1,k.2.trans (c.trans (s.spare n))⟩)
    (fun _ k => clock_at ⟨k.1.le,k.2.trans c⟩ y) ⟨h.1,b⟩

/-- Vorticity equation along trajectories. For `0 < t < s.expiry` and every label `y`, the function
`r ↦ omega s r (chart s r y)` has at `t` the derivative `∂₁ (theta s t)` at the position `chart s t
y`. Here `omega` is the clockwise vorticity and `theta` is minus the material temperature. -/
theorem vorticity_along (h : t ∈ Ioo 0 s.expiry) (y : Plane) :
    HasDerivAt (fun r => omega s r (chart s r y))
      (fderiv ℝ (theta s t) (chart s t y) ex) t := by
  have q : t ∈ Ico 0 s.expiry := ⟨h.1.le,h.2⟩
  rw [(theta_grad q _).fderiv,label_chart q,_root_.neg_apply,carrier_x]
  apply (clock_ode h y).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds h] with r j
  have a : r ∈ Ico 0 s.expiry := ⟨j.1.le,j.2⟩
  rw [omega_eq a,label_chart a]

/-- For `0 ≤ t < s.expiry` the limiting material temperature at the label `y` is the same at time
`t` as at time zero. -/
lemma temp_steady (h : t ∈ Ico 0 s.expiry) (y : Plane) :
    limitSlice s .temp t y = limitSlice s .temp 0 y := by
  have q : (0:ℝ) ∈ Ico 0 s.expiry := ⟨le_rfl,s.duration⟩
  refine tendsto_nhds_unique_of_eventuallyEq (slice_converges .temp h y)
    (slice_converges .temp q y) (Eventually.of_forall fun n => ?_)
  exact (steady (s.run n) t y).trans (steady (s.run n) 0 y).symm

/-- For `0 < t < s.expiry` and every label `y`, the function `r ↦ theta s r (chart s r y)` has
derivative zero at `t`: the temperature is constant along trajectories. -/
theorem heat_along (h : t ∈ Ioo 0 s.expiry) (y : Plane) :
    HasDerivAt (fun r => theta s r (chart s r y)) 0 t := by
  apply (hasDerivAt_const t (-(limitSlice s .temp 0 y))).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds h] with r j
  have q : r ∈ Ico 0 s.expiry := ⟨j.1.le,j.2⟩
  rw [theta,label_chart q,temp_steady q]

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

noncomputable section

open Endpoint Set Filter Topology

open scoped ContDiff

variable {s : Start} {L t : ℝ}

/-- For `0 ≤ t < s.expiry` each of the seven limiting material scalars vanishes at the label `0`,
since this holds for every stage by reflection symmetry. -/
lemma limit_zero (i : Component) (h : t ∈ Ico 0 s.expiry) :
    limitSlice s i t 0 = 0 :=
  tendsto_nhds_unique_of_eventuallyEq (slice_converges i h 0)
    tendsto_const_nhds (Eventually.of_forall fun _ => slice_zero _ _ _)

/-- Let `L < s.expiry` and `B ≥ 0`. For each of the seven material scalars, the stages `slice (s.run
n) i` converge to `limitSlice s i` uniformly for times in `[0, L]` and labels in the closed ball
`‖y‖ ≤ B`. The first label derivatives converge uniformly, and all the functions vanish at the label
`0`. -/
theorem slice_uniform (i : Component) (h : L < s.expiry) (B : ℝ) (p : 0 ≤ B) :
    TendstoUniformlyOn (fun n q => slice (s.run n) i q.1 q.2)
      (fun q => limitSlice s i q.1 q.2) atTop
      (Icc 0 L ×ˢ Metric.closedBall (0 : Plane) B) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε e
  let δ := ε / (B+1)
  have d : 0 < δ := by unfold δ;positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (first_uniform i h) δ d] with n q
  rintro ⟨t,y⟩ ⟨k,b⟩
  have j : t ∈ Ico 0 s.expiry := ⟨k.1,k.2.trans_lt h⟩
  let f := limitSlice s i t - slice (s.run n) i t
  have a : Differentiable ℝ (limitSlice s i t) := (limit_c1 i j).differentiable (by simp)
  have u : Differentiable ℝ (slice (s.run n) i t) :=
    (slice_reg _ _ _).differentiable (by simp)
  have z (w : Plane) : ‖fderiv ℝ f w‖ ≤ δ := by
    have v := q (t,w) ⟨k,mem_univ _⟩
    rw [dist_eq_norm] at v
    rw [show fderiv ℝ f w = _ from ((a w).hasFDerivAt.sub (u w).hasFDerivAt).fderiv,
      (limit_deriv i j w).fderiv]
    exact v.le
  have w := (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => (a.sub u) w) (fun w _ => z w) (mem_univ 0) (mem_univ y)
  simp only [Pi.sub_apply,limit_zero i j,slice_zero,sub_zero] at w
  rw [dist_eq_norm]
  refine w.trans_lt ?_
  rw [Metric.mem_closedBall,dist_zero_right] at b
  exact (mul_lt_mul_of_pos_left (lt_add_of_le_of_pos b zero_lt_one) d).trans_eq
    (div_mul_cancel₀ _ (by positivity))

/-- Let `L < s.expiry`. For a fixed label `y` and each of the seven material scalars, the stages
converge to the limit uniformly for times in the open interval `(0, L)`. -/
lemma fixed_time (i : Component) (h : L < s.expiry) (y : Plane) :
    TendstoUniformlyOn (fun n r => slice (s.run n) i r y)
      (fun r => limitSlice s i r y) atTop (Ioo 0 L) :=
  ((slice_uniform i h ‖y‖ (norm_nonneg _)).comp (fun r : ℝ => (r,y))).mono
    (fun _ k => ⟨Ioo_subset_Icc_self k,show y ∈ Metric.closedBall (0 : Plane) ‖y‖ from
      by rw [Metric.mem_closedBall,dist_zero_right]⟩)

/-- Suppose that in every stage the scalar `j` is the time derivative of the scalar `i` in
integrated form. Then for `0 < t < s.expiry` and every label `y` the function `r ↦ limitSlice s i r
y` has at `t` the derivative `limitSlice s j t y`. -/
theorem slice_time {i j : Component} (h : t ∈ Ioo 0 s.expiry)
    (d : ∀ a : State s, Step a.ht (field a i) (field a j)) (y : Plane) :
    HasDerivAt (fun r => limitSlice s i r y) (limitSlice s j t y) t := by
  obtain ⟨L,u,v⟩ := exists_between h.2
  exact hasDerivAt_of_tendstoUniformlyOn (f:=fun n r => slice (s.run n) i r y)
    isOpen_Ioo (fixed_time j v y) (Eventually.of_forall fun n _ k =>
      rate_clamped (d _ ((s.run n).ι y)) ⟨k.1,k.2.trans (v.trans (s.spare n))⟩)
    (fun _ k => slice_converges i ⟨k.1.le,k.2.trans v⟩ y) ⟨h.1,u⟩

/-- Trajectory equation. For `0 < t < s.expiry` and every label `y`, the path `r ↦ chart s r y` has
at `t` the derivative `velocity s t (chart s t y)`, the Eulerian velocity at the current position of
the particle. -/
theorem trajectory (h : t ∈ Ioo 0 s.expiry) (y : Plane) :
    HasDerivAt (fun r => chart s r y) (velocity s t (chart s t y)) t := by
  have q : t ∈ Ico 0 s.expiry := ⟨h.1.le,h.2⟩
  rw [velocity,label_chart q]
  have x := slice_time (i:=.dx) (j:=.ux) h (fun a => a.mat.exactPath.path.pos.x) y
  have z := slice_time (i:=.dy) (j:=.uy) h (fun a => a.mat.exactPath.path.pos.y) y
  exact (x.prodMk z).const_add y

/-- The transport laws along one particle path. For `0 < t < s.expiry` and every label `y`: the
position `chart s r y` has at `r = t` the derivative `velocity s t (chart s t y)`; the clockwise
vorticity `omega s r (chart s r y)` has the derivative `∂₁ (theta s t)` at that position; and `theta
s r (chart s r y)` has derivative zero.

The proof uses uniform convergence of first derivatives only, and `Windows` is not assumed. The
theorem `equations` turns these laws into partial differential equations. -/
theorem transport (h : t ∈ Ioo 0 s.expiry) (y : Plane) :
    HasDerivAt (fun r => chart s r y) (velocity s t (chart s t y)) t ∧
    HasDerivAt (fun r => omega s r (chart s r y))
      (fderiv ℝ (theta s t) (chart s t y) ex) t ∧
    HasDerivAt (fun r => theta s r (chart s r y)) 0 t :=
  ⟨trajectory h y,vorticity_along h y,heat_along h y⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

noncomputable section

open Endpoint Set Filter Topology MeasureTheory Scales

open scoped ContDiff ENNReal

variable {s : Start} {a : State s} {t : ℝ}

/-- The size `added4` evaluated with the parameters of stage index `i`: the radius `site (previous
i) i`, the bounds `incoming (6/5) i`, `scale 15 i` and `scale 17 i`, and the wavelength `wavelength
(6/5) i`. It bounds the energy norm of the change of the displacement, velocity and acceleration
made by one insertion (`increments`). -/
def stepSize (i : ℕ) := added4 (site (previous i) i) (incoming (6/5) i)
    (Scales.scale 15 i) (Scales.scale 17 i) (wavelength (6/5) i)

/-- For all sufficiently large `n`, the increment bound `stepSize` at the index of the stage `s.run
n` is at most `2⁻ⁿ`. -/
lemma summable_steps (s : Start) : ∀ᶠ n in atTop, stepSize (s.run n).i ≤ (1/2:ℝ)^n := by
  have q : ∀ᶠ x in Slot.late, stepSize x.i ≤ quota x.i :=
    ((Slot.repeated.sized Slot.old_radius).fourAdded (by norm_num : (1:ℝ) ≤ 6/5)).compare
      (quota_growth _ (by decide : 0<19)) (by norm_num) (Eventually.of_forall fun _ => quota_pos _)
  obtain ⟨j,p⟩ := Slot.all q
  filter_upwards [eventually_ge_atTop j] with n i
  have l : n ≤ (s.run n).i := by rw [s.indices];omega
  exact (p (s.run n).slot (i.trans l)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (l.trans (Nat.le_add_right _ _)))

/-- Let `z` be an insertion into the stage `a`. The new displacement, velocity and acceleration
`z.Q`, minus those of `a` cut to the time interval `[0, a.endTime]` and extended constantly in the
two new phase variables, satisfy an energy bound with constant `stepSize a.i` along the embedding
`a.extension`, at some radius `r`. -/
lemma increments (z : Insertion a) :
    ∃ r, BodyEnergy a.extension r (stepSize a.i) (z.Q - upB (upB a.path0)) := by
  have j := jointIncrement (g:=a.groupAct) (θ:=a.temp0) (X:=a.path0) z.flight a.sym a.wave
  obtain ⟨q,w⟩ := z.result.arrival
  have c := w.correction.choose_spec.energy
  have p := lt_min a.radius_pos (limitRadius_pos q.base.rad q.base.one)
  have k := (j.body.shrink p (min_le_left _ _)).add (c.shrink p (min_le_right _ _))
  rw [sub_add_eq_add_sub] at k
  exact ⟨_,k⟩

/-- If the field `f` satisfies the energy bound `Energy ι r A f`, then for every time `v` the
function `y ↦ f (ι y) v` on the physical plane is represented almost everywhere by an element of
`L²(ℝ²)` of norm at most `A`. -/
lemma representative {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {T r A : ℝ} {f : Field P T} (d : Energy ι r A f) (v : Time T) :
    ∃ u : H, ‖u‖ ≤ A ∧ ⇑u =ᵐ[volume] (fun y => f (ι y) v) := by
  obtain ⟨w,b,k⟩ := d.rep
  refine ⟨w 0 v, ((w 0).norm_coe_le_norm v).trans (b.value _),?_⟩
  have q : ⇑(w 0 v) =ᵐ[volume] (fun y => f (0+ι y) v) := k v 0
  simpa only [zero_add] using q

/-- Let `f n` be functions on the plane that converge pointwise everywhere to `G`. Suppose that `f
0` is represented by an element of `L²`, and that each difference `f (n+1) - f n` is represented by
an element of `L²` of norm at most `stepSize` at the index of the stage `s.run n`. Then `G` is
square integrable, since the norms of the differences are summable. -/
lemma physical_energy {f : ℕ → Plane → ℝ} {G : Plane → ℝ}
    (u : ∃ x : H, ⇑x =ᵐ[volume] f 0)
    (d : ∀ n : ℕ, ∃ x : H, ‖x‖ ≤ stepSize (s.run n).i ∧ ⇑x =ᵐ[volume] f (n+1)-f n)
    (h : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 (G y))) :
    MemLp G 2 volume := by
  obtain ⟨x,i⟩ := u
  choose w j q using d
  have l : Summable (fun n => ‖w n‖) := by
    apply Summable.of_norm_bounded_eventually_nat summable_geometric_two
    filter_upwards [summable_steps s] with n k
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (j n).trans k
  have b := Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr l)
  have g : G =ᵐ[volume] ⇑(x+∑' n, w n) := by
    filter_upwards [i,ae_all_iff.mpr q,b,Lp.coeFn_add x (∑' n, w n)] with y a m r z
    rw [z,Pi.add_apply,a]
    have e : (∑' n, w n) y = G y - f 0 y := by
      refine tendsto_nhds_unique_of_eventuallyEq r.tendsto_sum_nat
        ((h y).sub_const _) (Eventually.of_forall fun n => ?_)
      simp only [m,Pi.sub_apply]
      exact Finset.sum_range_sub (fun n => f n y) n
    rw [e,add_sub_cancel]
  exact MemLp.ae_eq g.symm (Lp.memLp _)

/-- For `0 ≤ t < s.expiry` each of the two limiting material velocity components, `limitSlice s .ux
t` and `limitSlice s .uy t`, is square integrable over the label plane. -/
lemma velocity_energy (h : t ∈ Ico 0 s.expiry) (i : Component)
    (v : i = .ux ∨ i = .uy) : MemLp (limitSlice s i t) 2 volume := by
  apply physical_energy (s:=s) (f:=fun n => slice (s.run n) i t) _ _ (slice_converges i h)
  · let a := s.run 0
    have e : Energy a.ι (previous a.i) (Scales.scale 13 a.i) (field a i) := by
      rcases v with rfl|rfl
      · exact a.mat.energy.b.x
      exact a.mat.energy.b.y
    obtain ⟨x,_,k⟩ := representative e (clampTime a.ht t)
    exact ⟨x,k⟩
  intro n
  let a := s.run n
  let z := a.add
  let u : Time a.endTime := ⟨t,h.1,(h.2.trans (s.after n)).le⟩
  have e : clampTime a.ht t = toTime a.valid u := clamp_eq _ (toTime a.valid u)
  have e' : clampTime z.child.ht t = u := clamp_eq _ u
  obtain ⟨r,c⟩ := increments z
  change ∃ x : H, ‖x‖ ≤ stepSize a.i ∧ ⇑x =ᵐ[volume] slice z.child i t - slice a i t
  unfold slice
  rw [e,e']
  rcases v with rfl|rfl
  · exact representative c.b.x u
  exact representative c.b.y u

/-- Let `0 ≤ t < s.expiry`. A function `g` on the plane is integrable if and only if `y ↦ g (chart s
t y)` is, because the particle map is a bijection whose derivative has determinant one. -/
lemma change_variables (h : t ∈ Ico 0 s.expiry) (g : Plane → ℝ) :
    Integrable g volume ↔ Integrable (fun x => g (chart s t x)) volume := by
  have d (y : Plane) : HasFDerivAt (chart s t) (Atlas.linear (deformationLimit s (t,y))) y :=
    chart_deriv (limit_deriv .dx h y) (limit_deriv .dy h y)
  have u (y : Plane) : (Atlas.linear (deformationLimit s (t,y))).det = 1 :=
    (Atlas.linear_det _).trans (unimodular h _)
  have i := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (f:=chart s t) (f':=fun y => Atlas.linear (deformationLimit s (t,y))) volume MeasurableSet.univ
    (fun p _ => (d p).hasFDerivWithinAt) (chart_bijective h).1.injOn g
  rw [Set.image_univ,(chart_bijective h).2.range_eq,integrableOn_univ,integrableOn_univ] at i
  simpa only [u,abs_one,one_smul] using i

/-- For `0 ≤ t < s.expiry` the Eulerian velocity `velocity s t` is square integrable over the plane:
the kinetic energy is finite at each time. The hypothesis `Windows` is not needed. -/
theorem finite_energy (h : t ∈ Ico 0 s.expiry) : MemLp (velocity s t) 2 volume := by
  have x := velocity_energy h .ux (Or.inl rfl)
  have y := velocity_energy h .uy (Or.inr rfl)
  have u : MemLp (fun z => velocity s t (chart s t z)) 2 volume := by
    have c : Continuous (chart s t) := continuous_id.add
      ((limit_c1 .dx h).continuous.prodMk (limit_c1 .dy h).continuous)
    apply (x.norm.add y.norm).mono' ((velocity_c1 h).continuous.comp c).aestronglyMeasurable
    filter_upwards with z
    change ‖velocity s t (chart s t z)‖ ≤ ‖limitSlice s .ux t z‖ + ‖limitSlice s .uy t z‖
    rw [velocity,label_chart h,Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact (memLp_two_iff_integrable_sq_norm (velocity_c1 h).continuous.aestronglyMeasurable).mpr
    ((change_variables h _).mpr ((memLp_two_iff_integrable_sq_norm u.aestronglyMeasurable).mp u))

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail
