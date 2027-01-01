/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Overview

/-!
# The Jacobi equation with a mixed endpoint condition

The Jacobi equation on `[0,T]` with zero initial position and the endpoint condition `b b* v(T) -
v(T) = T b b* v'(0)`, where `b` is a contraction of the constraint space. For `b = 0` this is the
Dirichlet problem, and in general the initial velocity is orthogonal to all vectors fixed by `b b*`.
This is what later keeps the initial curl unchanged far from the core.

A solution is a Dirichlet curve plus a linear path. Green's identity bounds the initial slope of the
Dirichlet part (`trace_bound`), so the feedback of the linear path has norm at most `1/8`
(`feedback_bound`). This gives invertibility with the bound `100 K¹³` (`invertible`,
`inverse_bound`), and existence and uniqueness (`solve`, `Trace.unique`). `Outside.exterior` derives
the hypotheses from bounds on the coefficients in the exterior region.
-/

namespace BoussinesqWholePlane.Endpoint.Mixed

noncomputable section

open Set ContinuousLinearMap MeasureTheory

open scoped RealInnerProductSpace

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace V] [CompleteSpace E]
  {T K : ℝ} {d : Data V E T K} {b : V →L[ℝ] V} {v w f : ℝ → V}

/-- Hypotheses on an operator `b` of the constraint space `V` under which the initial velocity of a
Dirichlet solution of the Jacobi equation can be estimated by testing against vectors `b k`. Here `d
= (F, G = F', H = F'', C)` are the Jacobi data on `[0,T]`. The conditions concern the data only on
the range of `b`; `b` need be neither self-adjoint nor idempotent. -/
structure Test (d : Data V E T K) (b : V →L[ℝ] V) : Prop where
  /-- The operator `b` is a contraction: `‖b k‖ ≤ ‖k‖` for every `k`. -/
  contract : ∀ k, ‖b k‖ ≤ ‖k‖
  /-- At time `0` the operator `F` preserves inner products with vectors in the range of `b`: `⟪F(0)
  b k, F(0) u⟫ = ⟪b k, u⟫`. -/
  initial : ∀ k u, ⟪d.F 0 (b k), d.F 0 u⟫ = ⟪b k,u⟫
  /-- On the range of `b` the coefficients `H = F''` and `C` agree at every time in `[0,T]`. -/
  flat : ∀ t ∈ Icc 0 T, ∀ k, d.H t (b k) = d.C t (b k)
  /-- On the range of `b` the derivative `G = F'` is small: `T ‖G(t) b k‖ ≤ ‖k‖/4` for `t ∈
  [0,T]`. -/
  slow : ∀ t ∈ Icc 0 T, ∀ k, T * ‖d.G t (b k)‖ ≤ ‖k‖ / 4

/-- `Cost d b g M` says that the force `g : [0,T] → V` has size `M ≥ 0` when it is paired with the
two kinds of vectors used in the estimate of the initial slope: a vector `u` measured by `‖F(t) u‖`,
and a test vector `b k` measured by `‖k‖`. Both pairings carry the factor `T`. -/
structure Cost (d : Data V E T K) (b : V →L[ℝ] V) (g : Path T V) (M : ℝ) : Prop where
  /-- The size `M` is nonnegative. -/
  nonneg : 0 ≤ M
  /-- For all `t ∈ [0,T]` and `u`, `T |⟪u, g(t)⟫| ≤ ‖F(t) u‖ M`. -/
  energy : ∀ t : Icc (0:ℝ) T, ∀ u, T * |⟪u,g t⟫| ≤ ‖d.F t u‖ * M
  /-- For all `t ∈ [0,T]` and `k`, `T |⟪b k, g(t)⟫| ≤ ‖k‖ M`. -/
  probe : ∀ t : Icc (0:ℝ) T, ∀ k, T * |⟪b k,g t⟫| ≤ ‖k‖ * M

omit [CompleteSpace E] [CompleteSpace V] in
/-- Under `Test d b`, every continuous force `g` has cost `T K ‖g‖`, where `‖g‖` is the supremum
norm over `[0,T]` and `K` is the constant of the data `d`. -/
lemma standard (a : Test d b) (g : Path T V) : Cost d b g (T*K*‖g‖) := by
  have ht := d.time
  have hk := zero_lt_one.trans_le d.one
  refine ⟨by positivity,?_,?_⟩
  · intro t u
    have e := (abs_real_inner_le_norm u (g t)).trans
      (mul_le_mul (d.lower _ t.property u) (g.norm_coe_le_norm t) (norm_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_left e ht.le).trans (le_of_eq (by ring))
  · intro t k
    have e := (abs_real_inner_le_norm (b k) (g t)).trans
      (mul_le_mul (a.contract k) (g.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left e ht.le).trans (by
      calc
        _ ≤ T*(‖k‖*(K*‖g‖)) := by gcongr; exact le_mul_of_one_le_left (norm_nonneg _) d.one
        _ = _ := by ring)

variable {M : ℝ} {g : Path T V}

/-- Let `v` be a curve with velocity `w` and acceleration `f` and with `v(0) = v(T) = 0`, solving
the Jacobi equation with force `g` on `[0,T]`. If `g` has cost `M`, then `‖F(s) v(s)‖ ≤ 2 T M` for
every `s ∈ [0,T]`. The proof is the energy estimate at a maximum point of `‖F v‖`; it uses the
curvature inequality in `d`. -/
lemma transformed_bound (a : Curve T v w f)
    (eq : ∀ t : Icc (0:ℝ) T, d.value t (v t) (w t) (f t) = g t)
    (h : Cost d b g M) (s : ℝ) (hs : s ∈ Icc 0 T) :
    ‖d.F s (v s)‖ ≤ 2*T*M := by
  let Y := fun t => d.F t (v t)
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr d.time.le) (d.transformed a).cv.norm.continuousOn
  apply le_trans (show ‖Y s‖ ≤ ‖Y x‖ from hmax hs)
  have power := (d.transformed a).energy d.time (d.cC.clm_apply a.cv)
    (fun t ht => d.curvature t ht (v t)) x hx
  let q := fun t => -⟪v t,d.value t (v t) (w t) (f t)⟫
  have c : Continuous q := (a.cv.inner (d.value_cont a) (𝕜:=ℝ)).neg
  have aux : (∫ t in (0:ℝ)..T, T * q t) ≤ ∫ _ in (0:ℝ)..T, ‖Y x‖*M := by
    apply intervalIntegral.integral_mono_on d.time.le
      ((continuous_const.mul c).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    intro t ht
    have e := eq ⟨t,ht⟩
    change d.value t (v t) (w t) (f t) = _ at e
    change T * (-⟪v t,d.value t (v t) (w t) (f t)⟫) ≤ _
    rw [e]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs _) d.time.le).trans
      ((h.energy ⟨t,ht⟩ (v t)).trans (mul_le_mul_of_nonneg_right (hmax ht) h.nonneg))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at aux
  unfold q at aux
  simp_rw [d.value_pair] at aux
  have p : 5*‖Y x‖^2 ≤ 6*(T*(‖Y x‖*M)) := by
    unfold Y
    linarith only [power,aux]
  have m := h.nonneg
  have t := d.time
  by_cases z : ‖Y x‖ = 0
  · rw [z]; positivity
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))
  linarith only [p, sq_nonneg ‖Y x‖]

/-- The boundary expression in Green's identity for the test vector `l`, at time `t`: `(T - t) (⟪F
l, G v + F w⟫ - ⟪G l, F v⟫) + ⟪F l, F v⟫`, where `v`, `w` are position and velocity and `G v + F w`
is the velocity of `F v`. -/
def concomitant (d : Data V E T K) (v w : ℝ → V) (l : V) (t : ℝ) :=
  (T-t) * (⟪d.F t l,d.G t (v t)+d.F t (w t)⟫ - ⟪d.G t l,d.F t (v t)⟫)
    + ⟪d.F t l,d.F t (v t)⟫

/-- Green's identity in differential form: for a curve `v` vanishing at both ends of `[0,T]`, with
velocity `w` and acceleration `f`, and under `Test d b`, the expression `concomitant` with test
vector `b k` has at each `t ∈ [0,T]` the derivative `(T - t) ⟪b k, 𝒥v⟫ + 2 ⟪G b k, F v⟫`, where `𝒥v
= F*(F v)'' - C* F v` is the Jacobi expression of the curve. -/
lemma green_deriv (a : Curve T v w f) (u : Test d b) (k : V) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivAt (concomitant d v w (b k))
      ((T-t)*⟪b k, d.value t (v t) (w t) (f t)⟫ + 2*⟪d.G t (b k), d.F t (v t)⟫) t := by
  have y := d.transformed a
  have m := (d.dF t ht).clm_apply (hasDerivAt_const t (b k))
  have n := (d.dG t ht).clm_apply (hasDerivAt_const t (b k))
  simp only [map_zero, add_zero] at m n
  have j := (((hasDerivAt_const t T).sub (hasDerivAt_id' t)).mul
    ((m.inner ℝ (y.dw t ht)).sub (n.inner ℝ (y.dv t ht)))).add (m.inner ℝ (y.dv t ht))
  convert j using 1 <;> try rfl
  simp only [Pi.sub_apply, Data.value, inner_sub_right, adjoint_inner_right, u.flat t ht]
  ring

/-- Bound on the initial velocity. If the curve `v` with velocity `w` vanishes at `0` and `T` and
solves the Jacobi equation with a force `g` of cost `M`, and `Test d b` holds, then `‖b* w(0)‖ ≤ 2
M`. It follows by integrating `green_deriv` over `[0,T]` and using `transformed_bound`. The bound
does not contain the constant `K` of the data. -/
theorem trace_bound (a : Curve T v w f)
    (eq : ∀ t : Icc (0:ℝ) T, d.value t (v t) (w t) (f t) = g t)
    (h : Cost d b g M) (u : Test d b) : ‖adjoint b (w 0)‖ ≤ 2*M := by
  let k := adjoint b (w 0)
  have ht := d.time
  have hc := h.nonneg
  have n := norm_nonneg k
  have lim (t : ℝ) (i : t ∈ Ico 0 T) :
      ‖(T-t)*⟪b k, d.value t (v t) (w t) (f t)⟫ + 2*⟪d.G t (b k), d.F t (v t)⟫‖ ≤
        2 * M * ‖k‖ := by
    have it : t ∈ Icc 0 T := Ico_subset_Icc_self i
    have e := eq ⟨t,it⟩
    change d.value t (v t) (w t) (f t) = _ at e
    rw [e, Real.norm_eq_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr it.2), abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have p := (mul_le_mul_of_nonneg_right (sub_le_self T it.1) (abs_nonneg ⟪b k,g ⟨t,it⟩⟫)).trans
      (h.probe ⟨t,it⟩ k)
    have q := (abs_real_inner_le_norm (d.G t (b k)) (d.F t (v t))).trans
      (mul_le_mul_of_nonneg_left (transformed_bound a eq h t it) (norm_nonneg _))
    linarith only [p,q,mul_le_mul_of_nonneg_right (u.slow t it k) hc]
  have j := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t i => (green_deriv a u k t i).hasDerivWithinAt) lim T (right_mem_Icc.mpr ht.le)
  simp only [concomitant, a.left, a.right, map_zero, sub_self, zero_mul, inner_zero_right,
    add_zero, zero_add, sub_zero, zero_sub, norm_neg, u.initial, ← adjoint_inner_right] at j
  change ‖T * ⟪k,k⟫‖ ≤ _ at j
  rw [real_inner_self_eq_norm_sq,norm_mul,Real.norm_of_nonneg ht.le,
    Real.norm_of_nonneg (sq_nonneg _)] at j
  change ‖k‖ ≤ _
  by_cases z : ‖k‖ = 0
  · rw [z]; positivity
  apply le_of_mul_le_mul_right _ (mul_pos ht (lt_of_le_of_ne n (Ne.symm z)))
  linarith only [j]

/-- The bound `trace_bound` in acceleration coordinates. For an acceleration path `x`, the Dirichlet
curve with acceleration `x` has initial velocity `-shift x`. If `Test d b` holds and the force
`d.operator x` of this curve has cost `M`, then `‖b* (shift x)‖ ≤ 2 M`. -/
theorem shift_estimate (x : Path T V) (u : Test d b)
    (h : Cost d b (d.operator x) M) :
    ‖adjoint b (shift d.time x)‖ ≤ 2*M := by
  have a (t : Icc (0:ℝ) T) :
      d.value t (pos d.time x t) (vel d.time x t) (extend d.time x t) = d.operator x t := by
    rw [extend_eq d.time _ _ t.property, d.operator_apply]
  have z := trace_bound (realize d.time x) a h u
  simpa [vel,anti] using z

end

end BoussinesqWholePlane.Endpoint.Mixed

namespace BoussinesqWholePlane.Endpoint.Mixed

noncomputable section

open Set ContinuousLinearMap

open scoped RealInnerProductSpace

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace V] [CompleteSpace E]
  {T K : ℝ} {d : Data V E T K} {b : V →L[ℝ] V}

/-- For `0 < T`, the bounded linear map sending a vector `u` to the linear path `t ↦ t u` on
`[0,T]`. -/
def line (ht : 0 < T) : V →L[ℝ] Path T V :=
  (show V →ₗ[ℝ] Path T V from
    { toFun := fun u => ⟨fun t => t.val • u,continuous_subtypeVal.smul continuous_const⟩
      map_add' := fun u v => ContinuousMap.ext (fun t => smul_add t.val u v)
      map_smul' := fun c u => ContinuousMap.ext (fun t => smul_comm t.val c u) }).mkContinuous
    T (fun u => (ContinuousMap.norm_le _ (by positivity : 0 ≤ T * ‖u‖)).mpr (by
      intro t
      change ‖t.val • u‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg t.property.1]
      exact mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _)))

/-- The bounded linear map sending a vector `u` to the constant path `t ↦ u` on `[0,T]`. It is
Mathlib's `ContinuousLinearMap.const` for the space of paths. -/
abbrev constPath (T : ℝ) : V →L[ℝ] Path T V := ContinuousLinearMap.const ℝ ↥(Icc (0:ℝ) T)

/-- For two coefficient blocks `A`, `B`, each in the order `(F, G, H, C)`, the bounded linear map
sending `u` to the path `t ↦ A_F* (B_H (t u) + 2 B_G u) - A_C* (B_F (t u))`. For `A = B` equal to
the block of the data `d` this is the Jacobi expression of the linear path `t ↦ t u`, which has
velocity `u` and acceleration zero. -/
def tilt (ht : 0 < T) (A B : Block T V E) : V →L[ℝ] Path T V :=
  let g := (mulPath (B 1)).comp (constPath T)
  let h := (mulPath (B 2)).comp (line ht)
  (mulPath (starPath (A 0))).comp (h+g+g) -
    (mulPath (starPath (A 3))).comp ((mulPath (B 0)).comp (line ht))

/-- The force produced by the linear path in the direction `b z`: the map `z ↦ tilt (b z)` for the
coefficient block of the data `d`. -/
def ramp (d : Data V E T K) (b : V →L[ℝ] V) : V →L[ℝ] Path T V :=
  (tilt d.time d.block d.block).comp b

/-- At each `t ∈ [0,T]`, `ramp d b z` is the Jacobi expression with position `t b z`, velocity `b z`
and acceleration zero. -/
lemma ramp_apply (d : Data V E T K) (b : V →L[ℝ] V) (z : V) (t : Icc (0:ℝ) T) :
    ramp d b z t = d.value t (t.val • b z) (b z) 0 := by
  rw [Data.value,Data.accel,map_zero,add_zero]
  rfl

/-- The hypotheses under which the mixed endpoint problem is solved. They consist of `Test d b` and
two smallness bounds for the force `ramp d b z` of a linear path. All of them concern the known data
`d` and the operator `b`; no assumption is made about a solution or about invertibility. -/
structure Exterior (d : Data V E T K) (b : V →L[ℝ] V) : Prop extends Test d b where
  /-- In supremum norm over `[0,T]`, `T ‖ramp d b z‖ ≤ ‖z‖/16` for every `z`. -/
  small : ∀ z, T * ‖ramp d b z‖ ≤ ‖z‖ / 16
  /-- For all `z`, `u` and `t ∈ [0,T]`, `T |⟪u, ramp d b z (t)⟫| ≤ ‖F(t) u‖ ‖z‖/16`. -/
  relative : ∀ (z : V) (t : Icc (0:ℝ) T) (u : V),
    T * |⟪u,ramp d b z t⟫| ≤ ‖d.F t u‖ * (‖z‖ / 16)

/-- The linear map `x ↦ b* (shift x)` from acceleration paths to `V`. The Dirichlet curve with
acceleration `x` has initial velocity `-shift x`, so this is `-b*` applied to that velocity. -/
def slopeMap (d : Data V E T K) (b : V →L[ℝ] V) := (adjoint b).comp (shift d.time)

/-- The operator of the mixed endpoint problem on acceleration paths: `d.operator x + ramp d b (b*
shift x)`. It is the Jacobi expression of the curve `path d b x`, which is the Dirichlet curve with
acceleration `x` plus the linear path `t ↦ t b b* (shift x)` (see `equation`). -/
def operator (d : Data V E T K) (b : V →L[ℝ] V) :=
  d.operator + (ramp d b).comp (slopeMap d b)

/-- The inverse of the Dirichlet operator `d.operator` on acceleration paths, written with
`Ring.inverse`; the operator is invertible for all Jacobi data `d`. -/
def dirInv (d : Data V E T K) := Ring.inverse d.operator

/-- Applying the Dirichlet operator after its inverse gives back the path: `d.operator (dirInv d q)
= q`. -/
lemma solve_right (d : Data V E T K) (q : Path T V) : d.operator (dirInv d q) = q :=
  DFunLike.congr_fun (Ring.mul_inverse_cancel _ d.unit_operator) q

/-- Applying the inverse after the Dirichlet operator gives back the path: `dirInv d (d.operator x)
= x`. -/
lemma solve_left (d : Data V E T K) (x : Path T V) : dirInv d (d.operator x) = x :=
  DFunLike.congr_fun (Ring.inverse_mul_cancel _ d.unit_operator) x

/-- Under `Test d b`, the Dirichlet solution with force `q` satisfies `‖b* shift (dirInv d q)‖ ≤ 2 T
K ‖q‖`. -/
lemma response (a : Test d b) (q : Path T V) :
    ‖slopeMap d b (dirInv d q)‖ ≤ 2*(T*K*‖q‖) := by
  apply shift_estimate _ a
  rw [solve_right]
  exact standard a q

/-- Under `Exterior d b`, the force `ramp d b z` has cost `‖z‖/16`. -/
lemma ramp_cost (a : Exterior d b) (z : V) : Cost d b (ramp d b z) (‖z‖ / 16) := by
  refine ⟨by positivity, a.relative z, ?_⟩
  intro t k
  have q := (abs_real_inner_le_norm (b k) (ramp d b z t)).trans
    (mul_le_mul (a.contract k) ((ramp d b z).norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  apply (mul_le_mul_of_nonneg_left q d.time.le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (a.small z) (norm_nonneg _)

/-- The operator on `V` that sends a slope `z` to `slopeMap` of the Dirichlet solution with force
`ramp d b z`. It measures how the force of the linear path acts back on the slope that defines this
path. -/
def feedback (d : Data V E T K) (b : V →L[ℝ] V) :=
  (slopeMap d b).comp ((dirInv d).comp (ramp d b))

/-- Under `Exterior d b`, the feedback operator satisfies `‖feedback d b z‖ ≤ ‖z‖/8` for every
`z`. -/
theorem feedback_bound (a : Exterior d b) (z : V) :
    ‖feedback d b z‖ ≤ (1/8:ℝ) * ‖z‖ := by
  have h : Cost d b (d.operator (dirInv d (ramp d b z))) (‖z‖ / 16) := by
    rw [solve_right]
    exact ramp_cost a z
  exact (shift_estimate _ a.toTest h).trans (le_of_eq (by ring))

/-- Under `Exterior d b`, the operator `1 + feedback d b` on `V` is invertible (Neumann series). -/
lemma aux_unit (a : Exterior d b) : IsUnit (1 + feedback d b) := by
  have r := opNorm_le_bound (feedback d b) (by norm_num : (0:ℝ) ≤ 1/8) (feedback_bound a)
  have h : ‖-feedback d b‖ < 1 := by rw [norm_neg]; linarith
  simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one h

/-- Under `Exterior d b`, the operator of the mixed problem is surjective: every path `q` equals
`operator d b x` for some acceleration path `x`. -/
lemma right_side (a : Exterior d b) (q : Path T V) : ∃ x, operator d b x = q := by
  obtain ⟨z,hz⟩ := (isUnit_iff_bijective.mp (aux_unit a)).2 (slopeMap d b (dirInv d q))
  change z + slopeMap d b (dirInv d (ramp d b z)) = _ at hz
  let x := dirInv d (q - ramp d b z)
  have e : slopeMap d b x = z := by
    unfold x
    rw [map_sub,map_sub,← hz,add_sub_cancel_right]
  refine ⟨x,?_⟩
  change d.operator x + ramp d b (slopeMap d b x) = q
  rw [e,solve_right,sub_add_cancel]

/-- Under `Exterior d b`, `‖b* shift x‖ ≤ 4 T K ‖operator d b x‖` for every acceleration path
`x`. -/
lemma slope_bound (a : Exterior d b) (x : Path T V) :
    ‖slopeMap d b x‖ ≤ 4 * (T*K*‖operator d b x‖) := by
  have e : slopeMap d b (dirInv d (operator d b x)) =
      slopeMap d b x + feedback d b (slopeMap d b x) := by
    change slopeMap d b (dirInv d (d.operator x + ramp d b (slopeMap d b x))) = _
    rw [map_add, solve_left, map_add]
    rfl
  have q := response a.toTest (operator d b x)
  rw [e] at q
  have l := norm_sub_le (slopeMap d b x + feedback d b (slopeMap d b x))
    (feedback d b (slopeMap d b x))
  rw [add_sub_cancel_right] at l
  linarith only [l,q,feedback_bound a (slopeMap d b x),norm_nonneg (slopeMap d b x)]

/-- A priori estimate for the mixed problem: under `Exterior d b`, `‖x‖ ≤ 100 K¹³ ‖operator d b x‖`
for every acceleration path `x`, in the supremum norm over `[0,T]`. -/
theorem inverse_bound (a : Exterior d b) (x : Path T V) :
    ‖x‖ ≤ 100*K^13*‖operator d b x‖ := by
  have h := a.small (slopeMap d b x)
  have r : ‖ramp d b (slopeMap d b x)‖ ≤ K*‖operator d b x‖/4 := by
    apply le_of_mul_le_mul_left _ d.time
    linarith only [h,slope_bound a x]
  have e : ‖d.operator x‖ ≤ (5/4)*K*‖operator d b x‖ := by
    have q := norm_sub_le (operator d b x) (ramp d b (slopeMap d b x))
    have j : operator d b x - ramp d b (slopeMap d b x) = d.operator x :=
      add_sub_cancel_right _ _
    rw [j] at q
    linarith only [q,r,mul_le_mul_of_nonneg_right d.one (norm_nonneg (operator d b x))]
  have hk := zero_le_one.trans d.one
  apply (d.inverse_bound x).trans
  apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 74*K^12)).trans
  linarith only [show 0 ≤ K^13*‖operator d b x‖ by positivity]

/-- Under `Exterior d b`, the operator of the mixed problem is invertible in the algebra of bounded
operators on acceleration paths. -/
theorem invertible (a : Exterior d b) : IsUnit (operator d b) := by
  refine isUnit_iff_bijective.mpr ⟨?_,right_side a⟩
  intro x y h
  have e := inverse_bound a (x-y)
  rw [map_sub,h,sub_self,norm_zero,mul_zero] at e
  exact sub_eq_zero.mp (norm_le_zero_iff.mp e)

/-- The position path determined by an acceleration path `x`: the Dirichlet curve with acceleration
`x` plus the linear path `t ↦ t b b* (shift x)`. -/
def path (d : Data V E T K) (b : V →L[ℝ] V) :=
  position d.time + (line d.time).comp (b.comp (slopeMap d b))

/-- The velocity path belonging to `path d b x`: the velocity of the Dirichlet curve with
acceleration `x` plus the constant `b b* (shift x)`. -/
def speed (d : Data V E T K) (b : V →L[ℝ] V) :=
  velocity d.time + (constPath T).comp (b.comp (slopeMap d b))

/-- For every acceleration path `x` and `t ∈ [0,T]`, the Jacobi expression with position `path d b
x`, velocity `speed d b x` and acceleration `x` at time `t` equals `operator d b x` at `t`. -/
lemma equation (d : Data V E T K) (b : V →L[ℝ] V) (x : Path T V) (t : Icc (0:ℝ) T) :
    d.value t (path d b x t) (speed d b x t) (x t) = operator d b x t := by
  let u := b (slopeMap d b x)
  change d.value t (pos d.time x t + t.val • u) (vel d.time x t + u) (x t) =
    d.operator x t + ramp d b (slopeMap d b x) t
  rw [d.operator_apply,ramp_apply]
  unfold u
  simp only [Data.value,Data.accel,map_add,map_zero]
  abel

omit [CompleteSpace E] in
/-- The velocity `speed d b x` at time `0` is `-shift x + b b* (shift x)`. -/
lemma initial_speed (d : Data V E T K) (b : V →L[ℝ] V) (x : Path T V) :
    speed d b x ⟨0,le_rfl,d.time.le⟩ = -shift d.time x + b (slopeMap d b x) := by
  change vel d.time x 0 + b (slopeMap d b x) = _
  simp [vel,anti]

omit [CompleteSpace E] in
/-- The position `path d b x` at time `T` is `T b b* (shift x)`. -/
lemma right_position (d : Data V E T K) (b : V →L[ℝ] V) (x : Path T V) :
    path d b x ⟨T,d.time.le,le_rfl⟩ = T • b (slopeMap d b x) := by
  change pos d.time x T + T • b (slopeMap d b x) = _
  rw [(realize d.time x).right,zero_add]

/-- Under `Exterior d b`, for every force path `q` there is exactly one acceleration path `x` such
that the curve with position `path d b x`, velocity `speed d b x` and acceleration `x` satisfies the
Jacobi equation with force `q` at every `t ∈ [0,T]`. -/
theorem solve (a : Exterior d b) (q : Path T V) :
    ∃! x : Path T V, ∀ t : Icc (0:ℝ) T,
      d.value t (path d b x t) (speed d b x t) (x t) = q t := by
  obtain ⟨x,e⟩ := right_side a q
  refine ⟨x,fun t => (equation d b x t).trans (DFunLike.congr_fun e t),?_⟩
  intro y hy
  apply (isUnit_iff_bijective.mp (invertible a)).1
  rw [e]
  exact ContinuousMap.ext (fun t => (equation d b y t).symm.trans (hy t))

end

end BoussinesqWholePlane.Endpoint.Mixed

namespace BoussinesqWholePlane.Endpoint.Mixed

noncomputable section

open Set ContinuousLinearMap BoussinesqWholePlane.Fiber

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace V]
  {T K : ℝ} {ht : 0 < T} {d : Data V E T K} {b : V →L[ℝ] V}
  {v w x v' w' x' : Path T V}

/-- The mixed endpoint problem for a position path `v`, velocity path `w` and acceleration path `x`
on `[0,T]`: `w = v'`, `x = w'`, `v(0) = 0` and `b b* v(T) - v(T) = T b b* w(0)`.

The last condition couples both ends of the interval. For `b = 0` it is the Dirichlet condition
`v(T) = 0`. Two consequences are used later: `w(0)` is orthogonal to every vector fixed by `b b*`
(`fixed_test`), and `v(T)` lies in the range of `b` (`Trace.end_eq`), so `v(T)` vanishes where the
values of the cutoff operator `b` vanish. -/
structure Trace (ht : 0 < T) (b : V →L[ℝ] V) (v w x : Path T V) : Prop where
  /-- The path `w` is the time derivative of `v`, in integral form. -/
  first : Rate ht v w
  /-- The path `x` is the time derivative of `w`, in integral form. -/
  second : Rate ht w x
  /-- The position vanishes at time `0`. -/
  initial : v (start ht) = 0
  /-- The mixed endpoint condition `b b* v(T) - v(T) = T b b* w(0)`. -/
  terminal : b (adjoint b (v (finish ht))) - v (finish ht) =
    T • b (adjoint b (w (start ht)))

namespace Trace

/-- The final position of a mixed trace is `v(T) = b b* (v(T) - T w(0))`; in particular it lies in
the range of `b`. -/
lemma end_eq (h : Trace ht b v w x) :
    v (finish ht) = b (adjoint b (v (finish ht) - T • w (start ht))) := by
  rw [map_sub,map_sub,map_smul,map_smul,← h.terminal]
  abel

/-- The difference of two mixed traces for the same operator `b` is a mixed trace. -/
lemma sub (h : Trace ht b v w x) (g : Trace ht b v' w' x') :
    Trace ht b (v-v') (w-w') (x-x') where
  first := h.first.sub g.first
  second := h.second.sub g.second
  initial := by rw [sub_apply,h.initial,g.initial,sub_self]
  terminal := by
    simp only [sub_apply,map_sub,smul_sub]
    rw [← h.terminal,← g.terminal]
    abel

/-- The sum of two mixed traces for the same operator `b` is a mixed trace. -/
lemma add (h : Trace ht b v w x) (g : Trace ht b v' w' x') :
    Trace ht b (v+v') (w+w') (x+x') where
  first := h.first.add g.first
  second := h.second.add g.second
  initial := by rw [add_apply,h.initial,g.initial,add_zero]
  terminal := by
    simp only [add_apply,map_add,smul_add]
    rw [← h.terminal,← g.terminal]
    abel

/-- A real multiple of a mixed trace is a mixed trace for the same operator `b`. -/
lemma scale (h : Trace ht b v w x) (r : ℝ) :
    Trace ht b (r • v) (r • w) (r • x) where
  first := h.first.scale r
  second := h.second.scale r
  initial := by rw [smul_apply,h.initial,smul_zero]
  terminal := by
    simp only [smul_apply,map_smul]
    rw [← smul_sub,h.terminal,smul_comm r T]

/-- Let `L` and `c` be bounded operators on `V` with `c c* L = L b b*`. If `(v,w,x)` is a mixed
trace for `b`, then the pointwise image `(L v, L w, L x)` is a mixed trace for `c`. It is applied
with `L` a translation of the physical plane, which changes the center of the cutoff operator. -/
lemma map (h : Trace ht b v w x) (L c : V →L[ℝ] V)
    (comm : ∀ y, c (adjoint c (L y)) = L (b (adjoint b y))) :
    Trace ht c (onPath (Time T) L v) (onPath (Time T) L w) (onPath (Time T) L x) where
  first := h.first.map L
  second := h.second.map L
  initial := by rw [onPath_apply,h.initial,map_zero]
  terminal := by
    rw [onPath_apply,onPath_apply,comm,comm,← map_sub,h.terminal,map_smul]

/-- If `w = v'`, `x = w'`, the position `v` vanishes at both `0` and `T`, and `b b* w(0) = 0`, then
`(v,w,x)` is a mixed trace for `b`. -/
lemma of_local (a : Rate ht v w) (g : Rate ht w x)
    (i : v (start ht) = 0) (e : v (finish ht) = 0)
    (k : b (adjoint b (w (start ht))) = 0) : Trace ht b v w x := by
  exact ⟨a,g,i,by rw [e,map_zero,map_zero,k,smul_zero,sub_zero]⟩

/-- The constant path `u` is the time derivative of the linear path `t ↦ t u` on `[0,T]`. -/
lemma line_rate (ht : 0 < T) (u : V) : Rate ht (line ht u) (constPath T u) := by
  apply rate_of_deriv (z:=fun t : ℝ => t • u) (fun _ => rfl)
  intro t
  have s := (hasDerivAt_id' t.val).smul_const u
  rw [one_smul] at s
  exact s

/-- For every acceleration path `x`, the triple `(path d b x, speed d b x, x)` satisfies the mixed
endpoint conditions. No smallness assumption is needed. -/
theorem realize (d : Data V E T K) (b : V →L[ℝ] V) (x : Path T V) :
    Trace d.time b (path d b x) (speed d b x) x := by
  have q := Endpoint.realize d.time x
  let u := b (slopeMap d b x)
  have a : Rate d.time (position d.time x) (velocity d.time x) :=
    rate_of_deriv (z:=Endpoint.pos d.time x) (fun _ => rfl) (fun t => q.dv _ t.property)
  have g : Rate d.time (velocity d.time x) x := by
    refine rate_of_deriv (z:=Endpoint.vel d.time x) (fun _ => rfl) ?_
    intro t
    have e := q.dw _ t.property
    rw [Endpoint.extend_eq d.time x _ t.property] at e
    exact e
  refine ⟨a.add (line_rate d.time u),?_,?_,?_⟩
  · have e := g.add (Rate.const d.time u)
    rw [add_zero] at e
    exact e
  · change Endpoint.pos d.time x 0 + (0:ℝ) • u = 0
    rw [q.left,zero_smul,add_zero]
  · rw [start,finish,right_position,initial_speed]
    simp only [map_smul,map_add,map_neg,smul_add,smul_neg]
    change T • b (adjoint b u) - T • u = -(T • u) + T • b (adjoint b u)
    abel

/-- A mixed trace with zero acceleration is zero: `v = 0` and `w = 0`. Such a path is `t ↦ t w(0)`,
and the endpoint condition forces `w(0) = 0`. -/
theorem zero_accel (h : Trace ht b v w 0) : v = 0 ∧ w = 0 := by
  let u := w (start ht)
  have c : w = constPath T u := by
    refine ContinuousMap.ext fun t => ?_
    change w t = w (start ht)
    apply sub_eq_zero.mp
    rw [h.second t,← integrated,map_zero]
    rfl
  have l : v = line ht u := by
    refine ContinuousMap.ext fun t => ?_
    have a := h.first t
    rw [h.initial,sub_zero,c,← line_rate ht u t] at a
    have z : line ht u (start ht) = 0 := zero_smul ℝ u
    rwa [z,sub_zero] at a
  have r : v (finish ht) = T • w (start ht) := by rw [l]; rfl
  have j := h.end_eq
  rw [r,sub_self,map_zero,map_zero] at j
  have z : u = 0 := (smul_eq_zero.mp j).resolve_left ht.ne'
  rw [l,c,z,map_zero,map_zero]
  exact ⟨rfl,rfl⟩

/-- A mixed trace is determined by its acceleration: if `(v,w,x)` is a mixed trace for `b`, then `v
= path d b x` and `w = speed d b x`. No smallness assumption is needed. -/
theorem reconstruct (h : Trace ht b v w x) (d : Data V E T K) :
    v = path d b x ∧ w = speed d b x := by
  have a := h.sub (realize d b x)
  rw [sub_self] at a
  exact ⟨sub_eq_zero.mp a.zero_accel.1,sub_eq_zero.mp a.zero_accel.2⟩

variable [CompleteSpace E]

/-- Uniqueness for the mixed problem: under `Exterior d b`, two mixed traces for `b` whose Jacobi
expressions agree at every `t ∈ [0,T]` have the same position, velocity and acceleration. -/
theorem unique (h : Trace ht b v w x) (g : Trace ht b v' w' x')
    (a : Exterior d b) (e : ∀ t : Time T,
      d.value t.val (v t) (w t) (x t) = d.value t.val (v' t) (w' t) (x' t)) :
    v = v' ∧ w = w' ∧ x = x' := by
  obtain ⟨r,s⟩ := h.reconstruct d
  obtain ⟨r',s'⟩ := g.reconstruct d
  rw [r,s,r',s'] at e ⊢
  have q : x = x' := by
    apply (solve a (operator d b x')).unique
    · exact fun t => (e t).trans (equation d b x' t)
    · exact equation d b x'
  rw [q]
  exact ⟨rfl,rfl,rfl⟩

end Trace

end

end BoussinesqWholePlane.Endpoint.Mixed

namespace BoussinesqWholePlane.Endpoint.Mixed

open Set ContinuousLinearMap

noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : ℝ}

/-- The map sending `u` to the linear path `t ↦ t u` on `[0,T]` has operator norm at most `T`. -/
lemma line_bound (ht : 0 < T) : ‖line (V:=V) ht‖ ≤ T := by
  refine opNorm_le_bound _ ht.le ?_
  intro u
  refine (ContinuousMap.norm_le _ (by positivity : 0 ≤ T * ‖u‖)).mpr ?_
  intro t
  change ‖t.val • u‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg t.property.1]
  exact mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _)

/-- The map sending `u` to the constant path `u` has operator norm at most `1`. -/
lemma constPath_bound (T : ℝ) : ‖constPath (V:=V) T‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one ?_
  intro u
  rw [one_mul]
  exact (ContinuousMap.norm_le _ (norm_nonneg u)).mpr (fun _ => le_rfl)

variable [CompleteSpace V] [CompleteSpace E]

/-- For coefficient blocks `A`, `B`, `‖tilt A B‖ ≤ (2T + 2) ‖A‖ ‖B‖`. -/
lemma tilt_bound (ht : 0 < T) (A B : Block T V E) :
    ‖tilt ht A B‖ ≤ (2*T+2)*‖A‖*‖B‖ := by
  let g := (mulPath (B 1)).comp (constPath T)
  let h := (mulPath (B 2)).comp (line ht)
  let f := (mulPath (B 0)).comp (line ht)
  have k : ‖g‖ ≤ ‖B‖*1 :=
    (opNorm_comp_le _ _).trans
      (mul_le_mul (mulBlock B 1) (constPath_bound _) (norm_nonneg _) (norm_nonneg _))
  have l : ‖h‖ ≤ ‖B‖*T :=
    (opNorm_comp_le _ _).trans
      (mul_le_mul (mulBlock B 2) (line_bound ht) (norm_nonneg _) (norm_nonneg _))
  have p : ‖f‖ ≤ ‖B‖*T :=
    (opNorm_comp_le _ _).trans
      (mul_le_mul (mulBlock B 0) (line_bound ht) (norm_nonneg _) (norm_nonneg _))
  have s := (norm_add_le (h+g) g).trans
    (add_le_add ((norm_add_le h g).trans (add_le_add l k)) k)
  refine (norm_sub_le ((mulPath (starPath (A 0))).comp (h+g+g))
    ((mulPath (starPath (A 3))).comp f)).trans ?_
  refine (add_le_add ((opNorm_comp_le (mulPath (starPath (A 0))) (h+g+g)).trans
    (mul_le_mul (adjBlock A 0) s (norm_nonneg _) (norm_nonneg _)))
    ((opNorm_comp_le (mulPath (starPath (A 3))) f).trans
    (mul_le_mul (adjBlock A 3) p (norm_nonneg _) (norm_nonneg _)))).trans ?_
  exact le_of_eq (by ring)

/-- The map `(A,B) ↦ tilt A B` as a real bilinear map on coefficient blocks, before continuity is
recorded. -/
def tiltPairLinear (ht : 0 < T) :
    Block T V E →ₗ[ℝ] Block T V E →ₗ[ℝ] (V →L[ℝ] Path T V) :=
  LinearMap.mk₂ ℝ (tilt (V:=V) (E:=E) ht)
    (fun A B U => by
      simp only [tilt,Pi.add_apply,map_add,add_comp]
      abel)
    (fun r A U => by
      simp only [tilt,Pi.smul_apply,map_smul,smul_comp,smul_sub])
    (fun A U W => by
      simp only [tilt,Pi.add_apply,map_add,add_comp,comp_add]
      abel)
    (fun r A U => by
      simp only [tilt,Pi.smul_apply,map_smul,smul_comp,comp_smul,comp_add,smul_add,smul_sub])

/-- The map `(A,B) ↦ tilt A B` as a continuous bilinear map from pairs of coefficient blocks to
bounded operators from `V` to paths, with the bound of `tilt_bound`. -/
def tiltPair (ht : 0 < T) :
    RCLM (Block T V E) (RCLM (Block T V E) (V →L[ℝ] Path T V)) :=
  lift₂ (X:=Block T V E) (Y:=Block T V E) (Z:=V →L[ℝ] Path T V)
    (tiltPairLinear (V:=V) (E:=E) ht) (2*T+2) (tilt_bound (V:=V) (E:=E) ht)

/-- If `0 < T ≤ 1/8`, the continuous bilinear map `tiltPair` has norm at most `3`. -/
lemma tiltPair_le (ht : 0 < T) (hT : T ≤ 1/8) : ‖tiltPair (V:=V) (E:=E) ht‖ ≤ 3 := by
  have h : ‖tiltPair (V:=V) (E:=E) ht‖ ≤ 2*T+2 :=
    (tiltPair (V:=V) (E:=E) ht).opNorm_le_bound₂ (by positivity)
      (fun x y => tilt_bound ht x y)
  linarith only [h,hT]

end

end BoussinesqWholePlane.Endpoint.Mixed

namespace BoussinesqWholePlane.Endpoint.Mixed

noncomputable section

/-- The number `M n + N m + m n`. If `M` and `N` bound two factors and `m` and `n` bound the
weighted sums of their derivatives of positive order, it bounds the weighted sum of the positive
orders of the product. -/
def variation (M N m n : ℝ) : ℝ := M*n + N*m + m*n

/-- The number `variation K K ξ ξ = 2 K ξ + ξ²`: the cost of the positive orders of a product of two
coefficient blocks of size `K` with positive-order sums at most `ξ`. -/
def blockHigh (K ξ : ℝ) : ℝ := variation K K ξ ξ

/-- The number `variation 1 1 ξ ξ = 2 ξ + ξ²`: the cost of the positive orders of `b b*` when `b`
and `b*` are contractions with positive-order sums at most `ξ`. -/
def cutoffHigh (ξ : ℝ) : ℝ := variation 1 1 ξ ξ

/-- The bound for the positive orders of the operator of the mixed problem: `2 blockHigh K ξ` for
the Dirichlet operator plus `variation (3K²) T (3 blockHigh K ξ) (T cutoffHigh ξ)` for the
composition of `tilt` with `b b*` and the map `shift`. -/
def operatorHigh (K T ξ : ℝ) : ℝ :=
  2*blockHigh K ξ + variation (3*K^2) T (3*blockHigh K ξ) (T*cutoffHigh ξ)

variable {K T ξ A X : ℝ}

/-- For nonnegative arguments, `variation M N m n` is monotone in each of its four arguments. -/
lemma variation_mono {M N m n M' N' m' n' : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (a : M ≤ M') (b : N ≤ N') (c : m ≤ m') (d : n ≤ n') :
    variation M N m n ≤ variation M' N' m' n' := by
  unfold variation
  exact add_le_add (add_le_add (mul_le_mul a d hn (hM.trans a))
    (mul_le_mul b c hm (hN.trans b))) (mul_le_mul c d hn (hm.trans c))

/-- If `0 < T ≤ 1/8`, the constant `cost T = 4T² + 4T + 1` of the Dirichlet operator is at most
`2`. -/
lemma short_cost (t : 0 < T) (u : T ≤ 1/8) : cost T ≤ 2 := by
  unfold cost
  linarith only [u, pow_le_pow_left₀ t.le u 2]

/-- If `K ≥ 1`, `ξ ≥ 0` and `6000 K¹⁵ ξ ≤ 1`, then `ξ ≤ 1`. -/
lemma small_unit (k : 1 ≤ K) (e : 0 ≤ ξ) (s : 6000*K^15*ξ ≤ 1) : ξ ≤ 1 := by
  have h := one_le_pow₀ k (n:=15)
  exact (le_mul_of_one_le_left e (by linarith only [h] : 1 ≤ 6000*K^15)).trans s

/-- If `K ≥ 1` and `0 ≤ ξ ≤ 1`, then `blockHigh K ξ ≤ 3 K ξ`. -/
lemma blockHigh_bound (k : 1 ≤ K) (e : 0 ≤ ξ) (h : ξ ≤ 1) :
    blockHigh K ξ ≤ 3*K*ξ := by
  unfold blockHigh variation
  linarith only [mul_le_mul_of_nonneg_right (h.trans k) e]

/-- If `0 ≤ ξ ≤ 1`, then `cutoffHigh ξ ≤ 3 ξ`. -/
lemma cutoffHigh_bound (e : 0 ≤ ξ) (h : ξ ≤ 1) : cutoffHigh ξ ≤ 3*ξ := by
  unfold cutoffHigh variation
  linarith only [mul_le_mul_of_nonneg_right h e]

/-- If `K ≥ 1`, `0 < T ≤ 1/8` and `0 ≤ ξ ≤ 1`, then `operatorHigh K T ξ ≤ 12 K² ξ`. -/
lemma operatorHigh_bound (k : 1 ≤ K) (t : 0 < T) (u : T ≤ 1/8)
    (e : 0 ≤ ξ) (h : ξ ≤ 1) : operatorHigh K T ξ ≤ 12*K^2*ξ := by
  have kp := zero_lt_one.trans_le k
  have b := blockHigh_bound k e h
  have c := cutoffHigh_bound e h
  have b0 : 0 ≤ blockHigh K ξ := by unfold blockHigh variation; positivity
  have c0 : 0 ≤ cutoffHigh ξ := by unfold cutoffHigh variation; positivity
  have p : K*ξ ≤ K^2*ξ :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ k (by norm_num)) e
  have r : K*ξ*ξ ≤ K^2*ξ := (mul_le_of_le_one_right (by positivity) h).trans p
  unfold operatorHigh
  calc
    _ ≤ 2*(3*K*ξ) + variation (3*K^2) (1/8) (3*(3*K*ξ)) ((1/8)*(3*ξ)) :=
      add_le_add (mul_le_mul_of_nonneg_left b (by norm_num))
        (variation_mono (by positivity) t.le (by positivity) (by positivity)
          le_rfl u (mul_le_mul_of_nonneg_left b (by norm_num))
            (mul_le_mul u c c0 (by norm_num)))
    _ ≤ _ := by
      unfold variation
      linarith only [p,r,show 0 ≤ K^2*ξ by positivity]

/-- If `K ≥ 1`, `0 < T ≤ 1/8`, `ξ > 0` and `6000 K¹⁵ ξ ≤ 1`, then `100 K¹³ · operatorHigh K T ξ ≤
1/2`: the constant of `inverse_bound` times the positive-order cost is small enough for
`smooth_inverse`. -/
theorem operator_small (k : 1 ≤ K) (t : 0 < T) (u : T ≤ 1/8)
    (e : 0 < ξ) (s : 6000*K^15*ξ ≤ 1) :
    100*K^13*operatorHigh K T ξ ≤ 1/2 := by
  have kp := zero_lt_one.trans_le k
  have b := operatorHigh_bound k t u e.le (small_unit k e.le s)
  apply (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 100*K^13)).trans
  linarith only [s]

/-- The number `2T² + T ((1 + cutoffHigh ξ) T)`: the cost of passing from the acceleration to the
position, where the first term belongs to the Dirichlet curve and the second to the linear path. -/
def positionCost (T ξ : ℝ) : ℝ := 2*T^2 + T*((1 + cutoffHigh ξ)*T)

/-- The number `2T + (1 + cutoffHigh ξ) T`: the cost of passing from the acceleration to the
velocity, where the first term belongs to the Dirichlet curve and the second to the constant
velocity of the linear path. -/
def velocityCost (T ξ : ℝ) : ℝ := 2*T + (1 + cutoffHigh ξ)*T

/-- If `0 < T ≤ 1/8` and `0 ≤ ξ ≤ 1`, then `positionCost T ξ ≤ 1` and `velocityCost T ξ ≤ 1`. -/
lemma path_costs (t : 0 < T) (u : T ≤ 1/8) (e : 0 ≤ ξ) (h : ξ ≤ 1) :
    positionCost T ξ ≤ 1 ∧ velocityCost T ξ ≤ 1 := by
  have c : 1 + cutoffHigh ξ ≤ 4 := by linarith only [cutoffHigh_bound e h,h]
  have j := mul_le_mul_of_nonneg_right c t.le
  unfold positionCost velocityCost
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left j t.le,pow_le_pow_left₀ t.le u 2],
    by linarith only [j,u]⟩

/-- Let `K ≥ 1`, `0 < T ≤ 1/8`, `ξ > 0`, `6000 K¹⁵ ξ ≤ 1` and `A, X ≥ 0` with `X ≤ 200 K¹³ (4A)`.
Then `X`, `positionCost T ξ · X` and `velocityCost T ξ · X` are all at most `factor K · A = 1184 K¹⁴
A`, the same constant as for the inverse of the Dirichlet problem on fields. -/
theorem output_budget (k : 1 ≤ K) (t : 0 < T) (u : T ≤ 1/8)
    (e : 0 < ξ) (s : 6000*K^15*ξ ≤ 1) (a : 0 ≤ A) (x : 0 ≤ X)
    (h : X ≤ 200*K^13*(4*A)) :
    positionCost T ξ * X ≤ Fiber.factor K*A ∧
    velocityCost T ξ * X ≤ Fiber.factor K*A ∧ X ≤ Fiber.factor K*A := by
  have p := path_costs t u e.le (small_unit k e.le s)
  have z : X ≤ Fiber.factor K*A := by
    have kp := zero_lt_one.trans_le k
    have j : K^13 ≤ K^14 := pow_le_pow_right₀ k (by decide)
    unfold Fiber.factor
    linarith only [h,mul_le_mul_of_nonneg_right j a,show 0 ≤ K^14*A by positivity]
  exact ⟨(mul_le_of_le_one_left x p.1).trans z,(mul_le_of_le_one_left x p.2).trans z,z⟩

end

end BoussinesqWholePlane.Endpoint.Mixed

namespace BoussinesqWholePlane.Endpoint.Mixed

noncomputable section

open ContinuousLinearMap BoussinesqWholePlane.Fiber Gevrey

open scoped ContDiff

variable {P E F R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  {r m n M N L : ℝ} {f : P → E} {g : P → F}

/-- If `f` has positive-order Gevrey sums at most `m` at radius `r` (`High r m f`) and `‖f‖ ≤ M`
everywhere, then there is a sequence `x` with `x 0 = M` that bounds all iterated derivatives of `f`
uniformly and whose weighted sums over the orders at least one are at most `m`. -/
lemma envelope0 (a : High r m f) (c : ∀ p, ‖f p‖ ≤ M) :
    ∃ x : ℕ → ℝ, (∀ p i, ‖iteratedFDeriv ℝ i f p‖ ≤ x i) ∧ x 0 = M ∧
      ∀ i, size r i (positive x) ≤ m := by
  obtain ⟨z,h,l⟩ := a.jets
  let w := fun i => if i = 0 then M else z i
  refine ⟨w,?_,by simp [w],?_⟩
  · intro p i
    by_cases j : i = 0
    · subst i; simpa [w,norm_iteratedFDeriv_zero] using c p
    simpa [w,j] using h p i
  have e : positive w = positive z := by
    funext i
    by_cases j : i = 0 <;> simp [positive,w,j]
  rw [e]
  exact l

/-- Let `f`, `g` be bounded by `M`, `N`, with positive-order Gevrey sums at most `m`, `n` at radius
`r`, and let `D` be a continuous bilinear map with `‖D‖ ≤ L`. Then `p ↦ D (f p) (g p)` has
positive-order sums at most `L · variation M N m n` at the same radius. -/
lemma high_bilin (a : High r m f) (c : ∀ p, ‖f p‖ ≤ M)
    (b : High r n g) (d : ∀ p, ‖g p‖ ≤ N)
    (D : E →L[ℝ] F →L[ℝ] R) (e : ‖D‖ ≤ L) :
    High r (L*variation M N m n) (fun p => D (f p) (g p)) := by
  obtain ⟨x,hx,zx,sx⟩ := envelope0 a c
  obtain ⟨y,hy,zy,sy⟩ := envelope0 b d
  have u := (norm_nonneg D).trans e
  have nx := envelope_nn' hx
  have ny := envelope_nn' hy
  refine ⟨a.rad,(D.contDiff.comp a.smooth).clm_apply b.smooth,
    fun i => L * leibniz x y i,?_,?_⟩
  · intro p i
    exact (D.norm_iteratedFDeriv_le_of_bilinear a.smooth b.smooth p (nat_infty i)).trans
      (mul_le_mul e (leibniz_upper p i hx hy) (Finset.sum_nonneg fun _ _ => by positivity) u)
  intro i
  rw [show positive (fun j => L*leibniz x y j) = fun j => L*positive (leibniz x y) j by
    funext j; by_cases z : j=0 <;> simp [positive,z],size_factor]
  apply mul_le_mul_of_nonneg_left _ u
  have lx := size_nn a.rad.le (high_nn nx) i
  have ly := size_nn b.rad.le (high_nn ny) i
  apply le_trans _ (variation_mono (nx 0) (ny 0) lx ly zx.le zy.le (sx i) (sy i))
  cases i with
  | zero => simp [size,variation]
  | succ i =>
    have p := Gevrey.product a.rad.le (i+1) nx ny
    rw [size_split r (leibniz x y), size_split r x,size_split r y,
      show leibniz x y 0=x 0*y 0 by simp [leibniz]] at p
    unfold variation
    linarith only [p]

/-- If the operator families `U`, `W` are bounded by `M`, `N` and have positive-order Gevrey sums at
most `m`, `n` at radius `r`, then the composition `U p ∘ W p` has positive-order sums at most
`variation M N m n`. -/
lemma high_comp {U : P → F →L[ℝ] R} {W : P → E →L[ℝ] F}
    (a : High r m U) (c : ∀ p, ‖U p‖ ≤ M)
    (b : High r n W) (d : ∀ p, ‖W p‖ ≤ N) :
    High r (variation M N m n) (fun p => (U p).comp (W p)) := by
  let C : RCLM (F →L[ℝ] R) (RCLM (E →L[ℝ] F) (E →L[ℝ] R)) := compL ℝ E F R
  have h : ‖C‖ ≤ 1 :=
    C.opNorm_le_bound₂ zero_le_one fun x y => by rw [one_mul]; exact opNorm_comp_le x y
  have w := high_bilin a c b d C h
  rw [one_mul] at w
  exact w

/-- If `U` has positive-order Gevrey sums at most `m` at radius `r` and `D` is a fixed bounded
operator with `‖D‖ ≤ N`, then `p ↦ U p ∘ D` has positive-order sums at most `N m`. -/
lemma fixed_right {U : P → F →L[ℝ] R}
    (a : High r m U) (D : E →L[ℝ] F) (c : ‖D‖ ≤ N) :
    High r (N*m) (fun p => (U p).comp D) := by
  let j := (compL ℝ E F R).flip D
  have e : ‖j‖ ≤ N := by
    apply opNorm_le_bound _ ((norm_nonneg _).trans c)
    intro x
    exact (opNorm_comp_le x D).trans ((mul_le_mul_of_nonneg_left c (norm_nonneg x)).trans_eq
      (mul_comm _ _))
  exact a.map j e

/-- If the operator family `U` and the vector family `g` have Gevrey bounds `M` and `N` at radius
`r`, then `p ↦ U p (g p)` has Gevrey bound `M N` at the same radius. -/
lemma apply_bound {U : P → F →L[ℝ] R} (a : Bound r M U) (b : Bound r N g) :
    Bound r (M*N) (fun p => U p (g p)) :=
  a.product b (ContinuousLinearMap.id ℝ _) (norm_id_le)

/-- Gevrey bound for a family of linear equations at an unchanged radius. Let every `A p` be
invertible with `‖x‖ ≤ L ‖A p x‖`, let `A` have positive-order sums at most `m` with `L m ≤ 1/2`,
and let `f` have Gevrey bound `N`. Then the solution `p ↦ (A p)⁻¹ (f p)` has Gevrey bound `2 L
N`. -/
theorem smooth_inverse [CompleteSpace E] {A : P → E →L[ℝ] E}
    (u : ∀ p, IsUnit (A p)) (l : 0 ≤ L) (j : ∀ p x, ‖x‖ ≤ L*‖A p x‖)
    (a : High r m A) (s : L*m ≤ 1/2) (b : Bound r N f) :
    Bound r (2*L*N) (Gevrey.solve A f) := by
  obtain ⟨y,hy,sy⟩ := a.jets
  obtain ⟨z,hz,sz⟩ := b.jets
  have e := high_nn (envelope_nn' hy)
  have t := envelope_nn' hz
  refine ⟨b.rad,Gevrey.smooth a.smooth b.smooth u, envelope L (positive y) z,
    solve_le a.smooth b.smooth u l j (positive_zero _) e t ?_ hz,?_⟩
  · intro p i hi
    simpa only [positive,hi,↓reduceIte] using hy p i
  intro i
  apply (envelope_bound b.rad.le l (positive_zero y) e t i
    ((mul_le_mul_of_nonneg_left (sy i) l).trans s)).trans
  exact mul_le_mul_of_nonneg_left (sz i) (by positivity)

end

end BoussinesqWholePlane.Endpoint.Mixed

namespace BoussinesqWholePlane.Endpoint.Mixed

noncomputable section

open Set ContinuousLinearMap

open scoped RealInnerProductSpace

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T K : ℝ} {d : Data V E T K} {b : V →L[ℝ] V} {cut : E →L[ℝ] E}

/-- Conditions on the Jacobi data, the operator `b` and a restriction operator `cut` on the ambient
space `E` from which `Exterior d b` follows (`Outside.exterior`). In the application `F(0)` is the
inclusion of the solenoidal fields, `H = F''`, and `cut` is multiplication by the indicator function
of the exterior region. The conditions `flat` and `support` are imposed only on the range of `b`. -/
structure Outside (d : Data V E T K) (b : V →L[ℝ] V) (cut : E →L[ℝ] E) : Prop where
  /-- The time interval satisfies `T ≤ 1`. -/
  short : T ≤ 1
  /-- The operator `b` is a contraction. -/
  contract : ∀ z, ‖b z‖ ≤ ‖z‖
  /-- The restriction `cut` does not increase the norm. -/
  restrict : ∀ x, ‖cut x‖ ≤ ‖x‖
  /-- The restriction `cut` is symmetric: `⟪cut x, y⟫ = ⟪x, cut y⟫`. -/
  symm : ∀ x y, ⟪cut x,y⟫ = ⟪x,cut y⟫
  /-- At time `0` the operator `F` preserves inner products. -/
  start : ∀ u v, ⟪d.F 0 u,d.F 0 v⟫ = ⟪u,v⟫
  /-- At every `t ∈ [0,T]` the vectors `F(t) b z`, `G(t) b z` and `H(t) b z` are unchanged by
  `cut`. -/
  support : ∀ (t : ℝ), t ∈ Icc 0 T → ∀ z,
    cut (d.F t (b z)) = d.F t (b z) ∧
    cut (d.G t (b z)) = d.G t (b z) ∧
    cut (d.H t (b z)) = d.H t (b z)
  /-- On the range of `b` the coefficients `H = F''` and `C` agree at every `t ∈ [0,T]`. -/
  flat : ∀ (t : ℝ), t ∈ Icc 0 T → ∀ z, d.H t (b z) = d.C t (b z)
  /-- After restriction, `F(t)` is close to `F(0)`: `‖cut F(t) u - cut F(0) u‖ ≤ ‖cut F(0) u‖/2` for
  `t ∈ [0,T]` and all `u`. -/
  near : ∀ (t : ℝ), t ∈ Icc 0 T → ∀ u,
    ‖cut (d.F t u) - cut (d.F 0 u)‖ ≤ ‖cut (d.F 0 u)‖ / 2
  /-- After restriction, `G = F'` is small: `‖cut G(t) u‖ ≤ ‖cut F(0) u‖/256` for `t ∈ [0,T]` and
  all `u`. -/
  slow : ∀ (t : ℝ), t ∈ Icc 0 T → ∀ u,
    ‖cut (d.G t u)‖ ≤ ‖cut (d.F 0 u)‖ / 256
  /-- After restriction, `C` is small: `‖cut C(t) u‖ ≤ ‖cut F(0) u‖/256` for `t ∈ [0,T]` and all
  `u`. -/
  pressure : ∀ (t : ℝ), t ∈ Icc 0 T → ∀ u,
    ‖cut (d.C t u)‖ ≤ ‖cut (d.F 0 u)‖ / 256

namespace Outside

variable (a : Outside d b cut)

include a

/-- Under `Outside`, `‖cut F(0) u‖ ≤ ‖u‖`. -/
lemma base (u : V) : ‖cut (d.F 0 u)‖ ≤ ‖u‖ := by
  have e := a.start u u
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
  exact (a.restrict _).trans (by nlinarith [norm_nonneg (d.F 0 u),norm_nonneg u])

/-- Under `Outside`, `‖cut F(t) u‖ ≤ 2 ‖cut F(0) u‖` for `t ∈ [0,T]`. -/
lemma upper (t : ℝ) (h : t ∈ Icc 0 T) (u : V) :
    ‖cut (d.F t u)‖ ≤ 2 * ‖cut (d.F 0 u)‖ := by
  linarith only [a.near t h u, norm_sub_norm_le (cut (d.F t u)) (cut (d.F 0 u)),
    norm_nonneg (cut (d.F 0 u))]

/-- Under `Outside`, `‖cut F(0) u‖ ≤ 2 ‖F(t) u‖` for `t ∈ [0,T]`; the right side contains no
restriction. -/
lemma lower (t : ℝ) (h : t ∈ Icc 0 T) (u : V) :
    ‖cut (d.F 0 u)‖ ≤ 2 * ‖d.F t u‖ := by
  have i := norm_sub_norm_le (cut (d.F 0 u)) (cut (d.F t u))
  rw [norm_sub_rev] at i
  linarith only [i,a.near t h u,a.restrict (d.F t u)]

/-- Under `Outside`, `‖cut F(0) b z‖ ≤ ‖z‖`. -/
lemma base_b (z : V) : ‖cut (d.F 0 (b z))‖ ≤ ‖z‖ :=
  (a.base _).trans (a.contract z)

/-- Under `Outside`, `‖G(t) b z‖ ≤ ‖z‖/256` for `t ∈ [0,T]`. -/
lemma G_bound (t : ℝ) (h : t ∈ Icc 0 T) (z : V) :
    ‖d.G t (b z)‖ ≤ ‖z‖/256 := by
  have i := a.slow t h (b z)
  rw [(a.support t h z).2.1] at i
  linarith only [i,a.base_b z]

/-- The conditions `Outside` imply the conditions `Test d b`. -/
lemma test : Test d b := by
  refine ⟨a.contract,fun k u => a.start (b k) u,a.flat,?_⟩
  intro t h z
  have i := mul_le_of_le_one_left (norm_nonneg (d.G t (b z))) a.short
  linarith only [i,a.G_bound t h z,norm_nonneg z]

variable [CompleteSpace V] [CompleteSpace E]

/-- Under `Outside`, for `t ∈ [0,T]` the Jacobi expression of the linear path `t ↦ t b z` satisfies
`|⟪u, 𝒥(t)⟫| ≤ ‖cut F(0) u‖ ‖z‖/32` for every `u`. -/
lemma pair_bound (t : ℝ) (h : t ∈ Icc 0 T) (u z : V) :
    |⟪u,d.value t (t • b z) (b z) 0⟫| ≤ ‖cut (d.F 0 u)‖ * (‖z‖ / 32) := by
  let x := d.accel t (t • b z) (b z) 0
  let y := d.F t (t • b z)
  obtain ⟨sf,sg,sh⟩ := a.support t h z
  have cx : cut x = x := by
    simp only [x,Data.accel,map_add,map_smul,map_zero,sh,sg]
  have cy : cut y = y := by
    simp only [y,map_smul,sf]
  have q := h.2.trans a.short
  have hx : ‖x‖ ≤ 3 * (‖z‖/256) := by
    have m := a.pressure t h (b z)
    rw [← a.flat t h z,sh] at m
    have l : ‖d.H t (t • b z)‖ ≤ ‖z‖/256 := by
      rw [map_smul,norm_smul,Real.norm_of_nonneg h.1]
      apply (mul_le_of_le_one_left (norm_nonneg _) q).trans
      linarith only [m,a.base_b z]
    simp only [x,Data.accel,map_zero,add_zero]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_add_le _ _) le_rfl).trans
    linarith only [l,a.G_bound t h z]
  have hy : ‖y‖ ≤ 2 * ‖z‖ := by
    have m := a.upper t h (b z)
    rw [sf] at m
    rw [show y = t • d.F t (b z) by exact map_smul _ _ _,norm_smul,Real.norm_of_nonneg h.1]
    apply (mul_le_of_le_one_left (norm_nonneg _) q).trans
    linarith only [m,a.base_b z]
  have j := (abs_real_inner_le_norm (cut (d.F t u)) x).trans
    (mul_le_mul (a.upper t h u) hx (norm_nonneg _) (by positivity))
  have k := (abs_real_inner_le_norm (cut (d.C t u)) y).trans
    (mul_le_mul (a.pressure t h u) hy (norm_nonneg _) (by positivity))
  rw [a.symm,cx] at j
  rw [a.symm,cy] at k
  rw [Data.value,inner_sub_right,adjoint_inner_right,adjoint_inner_right]
  exact (abs_sub _ _).trans ((add_le_add j k).trans (le_of_eq (by ring)))

/-- Under `Outside`, `‖ramp d b z (t)‖ ≤ ‖z‖/32` for every `z` and every `t ∈ [0,T]`. -/
lemma ramp_bound (t : Icc (0:ℝ) T) (z : V) : ‖ramp d b z t‖ ≤ ‖z‖ / 32 := by
  let y := ramp d b z t
  have q := (a.pair_bound t t.property y z).trans
    (mul_le_mul_of_nonneg_right (a.base y) (by positivity))
  rw [← ramp_apply d b z t] at q
  change |⟪y,y⟫| ≤ _ at q
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),pow_two] at q
  by_cases e : ‖y‖ = 0
  · change ‖y‖ ≤ _
    rw [e]
    positivity
  exact le_of_mul_le_mul_left q (lt_of_le_of_ne (norm_nonneg y) (Ne.symm e))

/-- The conditions `Outside` imply all hypotheses `Exterior d b` of the mixed endpoint problem. -/
theorem exterior : Exterior d b := by
  refine ⟨a.test,?_,?_⟩
  · intro z
    have h := (ContinuousMap.norm_le (ramp d b z) (by positivity : 0 ≤ ‖z‖/32)).mpr
      (fun t => a.ramp_bound t z)
    have g := mul_le_of_le_one_left (norm_nonneg (ramp d b z)) a.short
    linarith only [h,g,norm_nonneg z]
  · intro z t u
    apply (mul_le_of_le_one_left (abs_nonneg _) a.short).trans
    rw [ramp_apply]
    exact (a.pair_bound t t.property u z).trans
      ((mul_le_mul_of_nonneg_right (a.lower t t.property u) (by positivity)).trans
      (le_of_eq (by ring)))

end Outside

end

end BoussinesqWholePlane.Endpoint.Mixed
