/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.ExteriorCurl

/-!
# The endpoint operator as an average of projections

Construction of the endpoint operator used in the mixed problem. `projFar R c` is the orthogonal
projection onto the solenoidal fields vanishing on the ball of radius `R` about `c`; it is
compatible with translations and strongly continuous in `c`. `band` averages these projections at
radius three against a smooth density of integral one supported in the unit ball. On the fiber
through `p`, with `a = π p`, its values vanish where `‖y + a‖ < 2` (`Fits.vanish`), and it fixes
fields supported where `‖y + a‖ > 4` (`Fits.fixes`). All balls are taken in the maximum norm of the
plane, so they are squares.

The translated density depends smoothly on the center in `L¹` (`Density.bound_of_ae`), so the
operator family `cutoff π` satisfies the Gevrey bounds required by the Newton scheme once the radius
is small enough (`band_high`). `shield` collects all properties of these operators that are used
later.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair

noncomputable section

open MeasureTheory Set Filter Metric

open scoped RealInnerProductSpace

/-- The closed subspace of solenoidal fields that vanish almost everywhere on the ball of radius `R`
about `c`. The plane carries the maximum norm, so this ball is an open square. -/
def farSpace (R : ℝ) (c : Plane) : Submodule ℝ Sol :=
  ((cut (measurableSet_ball (x:=c) (ε:=R))).comp free.subtypeL).ker

/-- The subspace `farSpace R c` is complete, being the kernel of a bounded operator on a Hilbert
space. -/
instance farSpace_complete (R : ℝ) (c : Plane) : CompleteSpace (farSpace R c) :=
  (((cut (measurableSet_ball (x:=c) (ε:=R))).comp free.subtypeL).isClosed_ker.isComplete
    ).completeSpace_coe

/-- A solenoidal field `z` belongs to `farSpace R c` if and only if `z(y) = 0` for almost every `y`
with `‖y - c‖ < R`. -/
lemma farSpace_iff (R : ℝ) (c : Plane) (z : Sol) :
    z ∈ farSpace R c ↔ ∀ᵐ y ∂volume, ‖y-c‖ < R → pos z.val y = 0 := by
  have h : MeasurableSet (ball c R) := measurableSet_ball
  have i : ∀ᵐ y ∂volume, pos (0 : HV) y = 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with y e
    exact Prod.ext e e
  change cut h z.val = 0 ↔ _
  constructor
  · intro e
    have k := cut_ae h z.val
    rw [e] at k
    filter_upwards [k,i] with y a b
    intro l
    rw [indicator_of_mem (mem_ball.mpr (by rwa [dist_eq_norm] : dist y c < R))] at a
    exact a.symm.trans b
  · intro e
    apply pos_ext
    filter_upwards [cut_ae h z.val,e,i] with y a b k
    rw [a,k]
    by_cases l : y ∈ ball c R
    · rw [indicator_of_mem l]
      exact b (by rwa [← dist_eq_norm,← mem_ball])
    · exact indicator_of_notMem l _

/-- The orthogonal projection, within the solenoidal fields, onto those that vanish on the ball of
radius `R` about `c` (in the maximum norm). -/
def projFar (R : ℝ) (c : Plane) : Hom Sol Sol := (farSpace R c).starProjection

/-- The field `projFar R c z` vanishes at almost every `y` with `‖y - c‖ < R`. -/
lemma projFar_van (R : ℝ) (c : Plane) (z : Sol) :
    ∀ᵐ y ∂volume, ‖y-c‖ < R → pos (projFar R c z).val y = 0 :=
  (farSpace_iff _ _ _).mp ((farSpace R c).starProjection_apply_mem z)

/-- If the solenoidal field `z` vanishes at almost every `y` with `‖y - c‖ < R`, then `projFar R c z
= z`. -/
lemma projFar_fix (R : ℝ) (c : Plane) (z : Sol)
    (hv : ∀ᵐ y ∂volume, ‖y-c‖ < R → pos z.val y = 0) :
    projFar R c z = z :=
  Submodule.starProjection_eq_self_iff.mpr ((farSpace_iff _ _ _).mpr hv)

/-- The projection `projFar R c` does not increase the norm. -/
lemma projFar_norm (R : ℝ) (c : Plane) (z : Sol) : ‖projFar R c z‖ ≤ ‖z‖ :=
  (farSpace R c).norm_starProjection_apply_le z

/-- The projection `projFar R c` is symmetric. -/
lemma projFar_symm (R : ℝ) (c : Plane) (x y : Sol) :
    ⟪projFar R c x,y⟫ = ⟪x,projFar R c y⟫ :=
  (farSpace R c).inner_starProjection_left_eq_right x y

/-- If `z` vanishes on the ball of radius `R` about `c`, then its translate `y ↦ z(y + w)` vanishes
on the ball of radius `R` about `c - w`. -/
lemma farSpace_move (R : ℝ) (c w : Plane) (z : Sol) (h : z ∈ farSpace R c) :
    carrySol w z ∈ farSpace R (c-w) := by
  apply (farSpace_iff _ _ _).mpr
  have t : ∀ᵐ y ∂volume, ‖y+w-c‖ < R → pos z.val (y+w) = 0 :=
    (measurePreserving_add_right volume w).quasiMeasurePreserving.ae ((farSpace_iff _ _ _).mp h)
  filter_upwards [pos_travel w z.val,t] with y a b
  rw [carrySol_val,a,show y-(c-w) = y+w-c by abel]
  exact b

/-- The projections commute with translations up to a shift of the center: with `τ z(y) = z(y + w)`,
`projFar R (c - w) (τ z) = τ (projFar R c z)`. -/
lemma projFar_move (R : ℝ) (c w : Plane) (z : Sol) :
    projFar R (c-w) (carrySol w z) = carrySol w (projFar R c z) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact farSpace_move _ _ _ _ ((farSpace R c).starProjection_apply_mem z)
  intro v hv
  have t := farSpace_move R (c-w) (-w) v hv
  rw [show c-w- -w = c by abel] at t
  have k (a b : Sol) : ⟪carrySol w a,b⟫ = ⟪a,carrySol (-w) b⟫ :=
    travel_inner _ _ _
  rw [← map_sub,k]
  exact Submodule.starProjection_inner_eq_zero _ _ t

/-- Translating a solenoidal field by `w` and then by `-w` gives back the field. -/
lemma carrySol_back (w : Plane) (z : Sol) : carrySol (-w) (carrySol w z) = z := by
  apply Subtype.ext
  apply vector_ext
  · change shift (-w) (shift w z.val.fst) = z.val.fst
    rw [← shift_add,neg_add_cancel,shift_zero]
  · change shift (-w) (shift w z.val.snd) = z.val.snd
    rw [← shift_add,neg_add_cancel,shift_zero]

/-- Translation of solenoidal fields is jointly continuous: if `w(x)` and `z(x)` depend continuously
on `x` in a topological space, then so does the translate of `z(x)` by `w(x)`, in `L²` norm. -/
lemma carrySol_continuous {X : Type*} [TopologicalSpace X] {w : X → Plane} {z : X → Sol}
    (h : Continuous w) (k : Continuous z) : Continuous (fun x => carrySol (w x) (z x)) := by
  let g : X → C(Plane,Plane) := fun x => ⟨fun y => y+w x,continuous_id.add continuous_const⟩
  have a : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.add (h.comp continuous_fst)
  have b {u : X → H} (i : Continuous u) : Continuous (fun x => shift (w x) (u x)) :=
    i.compMeasurePreservingLp a (fun x => measurePreserving_add_right volume (w x)) (by simp)
  have kv := free.subtypeL.continuous.comp k
  exact (pack.continuous.comp
    ((b (left.continuous.comp kv)).prodMk (b (right.continuous.comp kv)))).subtype_mk _

/-- For fixed `R` and `z`, the projection `projFar R c z` depends continuously on the center `c`, in
`L²` norm. -/
theorem projFar_continuous (R : ℝ) (z : Sol) : Continuous (fun c => projFar R c z) := by
  have k (c : Plane) : projFar R c z = carrySol (-c) (projFar R 0 (carrySol c z)) := by
    have t := projFar_move R c c z
    rw [sub_self] at t
    rw [t,carrySol_back]
  simp_rw [k]
  exact carrySol_continuous continuous_id.neg ((projFar R 0).continuous.comp
    (carrySol_continuous continuous_id continuous_const))

end

end BoussinesqWholePlane.Fiber.CompactRepair

namespace BoussinesqWholePlane.Fiber.CompactRepair

noncomputable section

open MeasureTheory Filter ContinuousLinearMap

open scoped RealInnerProductSpace

variable (Q : Plane → Hom Sol Sol) (hc : ∀ z, Continuous (fun y => Q y z))
  (hn : ∀ y z, ‖Q y z‖ ≤ ‖z‖)
  {w : Plane →₁[volume] ℝ} {f : Plane → ℝ}

include hc hn in
/-- Let `Q y` be contractions of the solenoidal space such that `y ↦ Q y z` is continuous for every
`z`. If `f` represents a function in `L¹` of the plane, then `y ↦ f(y) Q y z` is integrable for
every `z`. -/
lemma mix_integrable (e : ⇑w =ᵐ[volume] f) (z : Sol) :
    Integrable (fun y => f y • Q y z) volume := by
  let : SecondCountableTopologyEither Plane Sol := ⟨Or.inl inferInstance⟩
  have h : Integrable f volume := (L1.integrable_coeFn w).congr e
  refine (h.norm.mul_const ‖z‖).mono'
    (h.aestronglyMeasurable.smul (hc z).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun y => (norm_smul (f y) (Q y z)).le.trans
    (mul_le_mul_of_nonneg_left (hn y z) (norm_nonneg _))

private def mixLinear (Q : Plane → Hom Sol Sol) (hc : ∀ z, Continuous (fun y => Q y z))
    (hn : ∀ y z, ‖Q y z‖ ≤ ‖z‖) : (Plane →₁[volume] ℝ) →ₗ[ℝ] Sol →ₗ[ℝ] Sol :=
  LinearMap.mk₂ ℝ (fun w z => ∫ y, w y • Q y z)
    (by
      intro w v z
      rw [← integral_add (mix_integrable Q hc hn (w:=w) EventuallyEq.rfl z)
        (mix_integrable Q hc hn (w:=v) EventuallyEq.rfl z)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add w v] with y h
      rw [h,Pi.add_apply,add_smul])
    (by
      intro c w z
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c w] with y h
      rw [h,Pi.smul_apply,smul_assoc])
    (by
      intro w x z
      simp only [map_add,smul_add]
      exact integral_add (mix_integrable Q hc hn (w:=w) EventuallyEq.rfl x)
        (mix_integrable Q hc hn (w:=w) EventuallyEq.rfl z))
    (by
      intro c w z
      rw [← integral_smul]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by dsimp only; rw [map_smul,smul_comm])

private lemma mix_bound (w : Plane →₁[volume] ℝ) (z : Sol) :
    ‖mixLinear Q hc hn w z‖ ≤ 1 * ‖w‖ * ‖z‖ := by
  change ‖∫ y, w y • Q y z‖ ≤ _
  rw [one_mul,L1.norm_eq_integral_norm,← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (mix_integrable Q hc hn (w:=w) EventuallyEq.rfl z).norm
    ((L1.integrable_coeFn w).norm.mul_const _)
  exact fun y => (norm_smul (w y) (Q y z)).le.trans
    (mul_le_mul_of_nonneg_left (hn y z) (norm_nonneg _))

/-- The average of a family of operators against an `L¹` weight. For contractions `Q y` of the
solenoidal space such that `y ↦ Q y z` is continuous for every `z`, it sends the weight `w` to the
bounded operator `z ↦ ∫ w(y) Q y z dy`. It is a bounded linear map in `w`. -/
def mix (Q : Plane → Hom Sol Sol) (hc : ∀ z, Continuous (fun y => Q y z))
    (hn : ∀ y z, ‖Q y z‖ ≤ ‖z‖) : Hom (Plane →₁[volume] ℝ) (Hom Sol Sol) :=
  (mixLinear Q hc hn).mkContinuous₂ 1 (mix_bound Q hc hn)

/-- The averaging map `mix` from `L¹` weights to bounded operators has norm at most `1`. -/
lemma mix_norm : ‖mix Q hc hn‖ ≤ 1 :=
  (mixLinear Q hc hn).mkContinuous₂_norm_le zero_le_one (mix_bound Q hc hn)

/-- If the weight `w` equals `f` almost everywhere, then the averaged operator applied to `z` is `∫
f(y) Q y z dy`. -/
lemma mix_apply (e : ⇑w =ᵐ[volume] f) (z : Sol) :
    mix Q hc hn w z = ∫ y, f y • Q y z := by
  change (∫ y, w y • Q y z) = _
  apply integral_congr_ae
  filter_upwards [e] with y h
  rw [h]

/-- If every operator `Q y` is symmetric, then so is the average with any `L¹` weight. -/
lemma mix_symm (hs : ∀ y x z, ⟪Q y x,z⟫ = ⟪x,Q y z⟫)
    (w : Plane →₁[volume] ℝ) (x z : Sol) :
    ⟪mix Q hc hn w x,z⟫ = ⟪x,mix Q hc hn w z⟫ := by
  rw [mix_apply Q hc hn (w:=w) EventuallyEq.rfl, mix_apply Q hc hn (w:=w) EventuallyEq.rfl,
    real_inner_comm,← integral_inner (mix_integrable Q hc hn (w:=w) EventuallyEq.rfl x),
    ← integral_inner (mix_integrable Q hc hn (w:=w) EventuallyEq.rfl z)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    refine (real_inner_smul_right z (Q y x) (w y)).trans ?_
    refine Eq.trans ?_ (real_inner_smul_right x (Q y z) (w y)).symm
    rw [real_inner_comm (Q y x),hs]

/-- If the weight `f` has integral one and `Q y z = z` for every `y` with `f(y) ≠ 0`, then the
averaged operator fixes `z`. -/
lemma mix_fixed (e : ⇑w =ᵐ[volume] f) (h : (∫ y, f y) = 1)
    (z : Sol) (k : ∀ y, f y ≠ 0 → Q y z = z) : mix Q hc hn w z = z := by
  rw [mix_apply Q hc hn e]
  calc
    _ = ∫ y, f y • z := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      dsimp only
      by_cases i : f y = 0
      · rw [i,zero_smul,zero_smul]
      · rw [k y i]
    _ = z := by rw [integral_smul_const,h,one_smul]

end

end BoussinesqWholePlane.Fiber.CompactRepair

namespace BoussinesqWholePlane.Fiber.CompactRepair.Density

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff

/-- The space `L¹` of real functions on the plane. -/
abbrev Mass := Lp ℝ 1 (volume : Measure Plane)

variable {r s A R : ℝ} {ρ : Plane → ℝ} {f : Plane → Mass}

/-- For a compactly supported function `ρ` with a Gevrey bound, the translate `y ↦ ρ(y + p)` as an
element of `L¹`, depending on the parameter `p` in the plane. -/
def shifted (h : Bound r A ρ) (c : HasCompactSupport ρ) (p : Plane) : Mass :=
  let m : MemLp ρ 1 volume := h.smooth.continuous.memLp_of_hasCompactSupport c
  (m.comp_measurePreserving (measurePreserving_add_right volume p)).toLp _

/-- The class `shifted h c p` equals `y ↦ ρ(y + p)` almost everywhere. -/
lemma shifted_ae (h : Bound r A ρ) (c : HasCompactSupport ρ) (p : Plane) :
    ⇑(shifted h c p) =ᵐ[volume] fun y => ρ (y+p) := by
  have m : MemLp ρ 1 volume := h.smooth.continuous.memLp_of_hasCompactSupport c
  exact (m.comp_measurePreserving (measurePreserving_add_right volume p)).coeFn_toLp

/-- The translate `y ↦ ρ(p + y)` as a bounded continuous function on the plane, depending on the
parameter `p`. -/
def profiles (h : Bound r A ρ) (p : Plane) : Coeff :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y => ρ (p+y))
    (h.smooth.continuous.comp (continuous_const.add continuous_id)) A
    (fun _ => h.value _)

/-- If `ρ` has Gevrey bound `A` at radius `r`, then its translates, as a map from `p` to bounded
continuous functions with the supremum norm, have the same bound at the same radius. -/
lemma profiles_bound (h : Bound r A ρ) : Bound r A (profiles h) := by
  obtain ⟨a,k,t⟩ := h.jets
  let g (y p : Plane) := ρ (p+y)
  have j : Family g a := by
    refine ⟨envelope_nn' k,fun y => h.smooth.comp (contDiff_id.add contDiff_const),?_⟩
    intro y p n
    rw [show g y = (fun q => ρ (q+y)) by rfl,iteratedFDeriv_comp_add_right]
    exact k _ _
  exact detectCoeff.lift j (fun _ _ => rfl) h.rad t

/-- The indicator function of the closed ball of radius `R` about `p`, as an element of `L¹`. In the
maximum norm this ball is a closed square with side `2R` when `R ≥ 0`. -/
def boxMass (p : Plane) (R : ℝ) : Mass :=
  indicatorConstLp 1 measurableSet_closedBall
    (measure_closedBall_lt_top (μ:=volume) (x:=p) (r:=R)).ne 1

/-- The class `boxMass p R` equals the indicator function of the closed ball of radius `R` about `p`
almost everywhere. -/
lemma boxMass_ae (p : Plane) (R : ℝ) :
    ⇑(boxMass p R) =ᵐ[volume] (closedBall p R).indicator (fun _ => (1:ℝ)) :=
  indicatorConstLp_coeFn

/-- For `R ≥ 0` the `L¹` norm of `boxMass p R` is the area `(2R)²` of the square. -/
lemma boxMass_norm (p : Plane) (hr : 0 ≤ R) : ‖boxMass p R‖ = (2*R)^2 := by
  unfold boxMass
  rw [norm_indicatorConstLp (by norm_num) (by simp),box_size p hr]
  simp

/-- For fixed `u ∈ L¹`, the multiplication `b ↦ b u` by bounded continuous functions has operator
norm at most the `L¹` norm of `u`. -/
lemma mulLp_flip_norm (u : Mass) : ‖mulLpCLM.flip u‖ ≤ ‖u‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun b => (mulLp_norm b u).trans_eq (mul_comm _ _)

/-- Let `ρ` vanish at points of norm greater than `R > 0`, and let `f(p) ∈ L¹` represent `y ↦ ρ(y +
p)` for every `p`. Then for `q` near a fixed `p`, `f(q)` is the product of the indicator function of
the square of radius `2R` about `-p` and the bounded continuous function `y ↦ ρ(q + y)`. -/
lemma local_eq (h : Bound r A ρ)
    (e : ∀ p, ⇑(f p) =ᵐ[volume] fun y => ρ (y+p))
    (hr : 0 < R) (supp : ∀ y, ρ y ≠ 0 → ‖y‖ ≤ R) (p : Plane) :
    f =ᶠ[𝓝 p] ((mulLpCLM.flip (boxMass (-p) (2*R))) ∘ profiles h) := by
  filter_upwards [ball_mem_nhds p hr] with q hq
  apply Lp.ext
  apply (e q).trans
  apply EventuallyEq.trans _ (mulLp_ae (profiles h q) (boxMass (-p) (2*R))).symm
  filter_upwards [boxMass_ae (-p) (2*R)] with y hy
  change ρ (y+q) = ρ (q+y) * boxMass (-p) (2*R) y
  rw [hy,add_comm q y]
  by_cases v : ρ (y+q) = 0
  · rw [v,zero_mul]
  have z : y ∈ closedBall (-p) (2*R) := by
    rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add]
    rw [mem_ball,dist_comm,dist_eq_norm] at hq
    rw [show y+p = (y+q)+(p-q) by abel]
    exact (norm_add_le _ _).trans (by linarith only [supp (y+q) v,hq])
  rw [indicator_of_mem z,mul_one]

/-- Let `ρ` have Gevrey bound `A` at radius `r` and vanish at points of norm greater than `R > 0`,
and let `f(p) ∈ L¹` represent `y ↦ ρ(y + p)`. Then `f`, as a map from the plane to `L¹`, has Gevrey
bound `(4R)² A` at the same radius `r`. The factor is the area of a square of radius `2R` that
contains the supports of all nearby translates. -/
theorem bound_of_ae (h : Bound r A ρ)
    (e : ∀ p, ⇑(f p) =ᵐ[volume] fun y => ρ (y+p))
    (hr : 0 < R) (supp : ∀ y, ρ y ≠ 0 → ‖y‖ ≤ R) :
    Bound r ((4*R)^2*A) f := by
  have j := profiles_bound h
  obtain ⟨a,k,t⟩ := j.jets
  let L (p : Plane) := mulLpCLM.flip (boxMass (-p) (2*R))
  have l (p : Plane) : ‖L p‖ ≤ (4*R)^2 := by
    apply (mulLp_flip_norm _).trans
    rw [boxMass_norm _ (by positivity)]
    exact le_of_eq (by ring)
  have g (p : Plane) : f =ᶠ[𝓝 p] (⇑(L p) ∘ profiles h) := local_eq h e hr supp p
  refine ⟨h.rad,contDiff_iff_contDiffAt.mpr (fun p =>
    ((L p).contDiff.comp j.smooth).contDiffAt.congr_of_eventuallyEq (g p)),
    fun n => (4*R)^2*a n,?_,?_⟩
  · intro p n
    rw [((g p).iteratedFDeriv ℝ n).eq_of_nhds,
      (L p).iteratedFDeriv_comp_left j.smooth.contDiffAt (nat_infty n)]
    exact ((L p).norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul (l p) (k p n) (norm_nonneg _) (sq_nonneg _))
  intro N
  rw [Gevrey.size_factor]
  exact mul_le_mul_of_nonneg_left (t N) (sq_nonneg _)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Density

namespace BoussinesqWholePlane.Fiber.CompactRepair

noncomputable section

open Endpoint MeasureTheory Set Filter Topology ContinuousLinearMap Metric

open scoped ContDiff RealInnerProductSpace

/-- The product `φ(x₁) φ(x₂)` of two copies of the one-dimensional bump `Bump.bump`, which is
supported in `[-1,1]`. -/
def window (x : Plane) := Bump.bump x.1 * Bump.bump x.2

/-- The function `window` has Gevrey bound `Bump.cost²` at radius `1/16`. -/
lemma window_bound : Bound (1/16) (Bump.cost*Bump.cost) window :=
  (Bump.price.restrict (fst ℝ ℝ ℝ) (by norm_num : (0:ℝ)<1/16)
    (mul_le_of_le_one_right (by norm_num) (norm_fst_le _ _ _))).mul
  (Bump.price.restrict (snd ℝ ℝ ℝ) (by norm_num : (0:ℝ)<1/16)
    (mul_le_of_le_one_right (by norm_num) (norm_snd_le _ _ _)))

/-- The function `window` vanishes at every `x` with `‖x‖ ≥ 1` in the maximum norm. -/
lemma window_support (x : Plane) (e : 1 ≤ ‖x‖) : window x = 0 := by
  change 1 ≤ max |x.1| |x.2| at e
  rcases le_max_iff.mp e with h|h <;> simp [window,Bump.edge h]

/-- The function `window` has compact support. -/
lemma window_compact : HasCompactSupport window := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) 1)
  intro x h
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun i => h (window_support x i.le)

/-- The integral of `window` over the plane. -/
def weight := ∫ x, window x

/-- The integral of `window` is positive. -/
lemma weight_pos : 0 < weight :=
  integral_pos_of_integrable_nonneg_ne_zero window_bound.smooth.continuous
    (window_bound.smooth.continuous.integrable_of_hasCompactSupport window_compact)
    (fun x => mul_nonneg (Bump.nonneg _) (Bump.nonneg _))
    (show window 0 ≠ 0 by simp [window,Bump.zero])

/-- The averaging density: `window` divided by its integral. -/
def kernel : Plane → ℝ := weight⁻¹ • window

/-- The averaging density has Gevrey bound `|weight⁻¹| · Bump.cost²` at radius `1/16`. -/
lemma kernel_bound : Bound (1/16) (|weight⁻¹| * (Bump.cost*Bump.cost)) kernel :=
  window_bound.scale _

/-- The averaging density is nonnegative. -/
lemma kernel_nonneg (x : Plane) : 0 ≤ kernel x :=
  mul_nonneg (inv_nonneg.mpr weight_pos.le) (mul_nonneg (Bump.nonneg _) (Bump.nonneg _))

/-- If the averaging density is nonzero at `x`, then `‖x‖ < 1` in the maximum norm. -/
lemma kernel_support (x : Plane) (e : kernel x ≠ 0) : ‖x‖ < 1 :=
  lt_of_not_ge fun i => e (by simp [kernel,window_support x i])

/-- The averaging density has compact support. -/
lemma kernel_compact : HasCompactSupport kernel := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) 1)
  intro x h
  rw [mem_closedBall,dist_zero_right]
  exact (kernel_support x h).le

/-- The averaging density has integral one. -/
lemma kernel_total : (∫ x, kernel x) = 1 := by
  change (∫ x, weight⁻¹ • window x) = 1
  rw [integral_smul,smul_eq_mul]
  exact inv_mul_cancel₀ weight_pos.ne'

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A r M e δ : ℝ} {ht : 0<T} {ι : Hom Plane P}
  {Γ : Set P} {d : ℕ} {b : P → Hom Sol Sol} {π : Hom P Plane}
  {X U Z : Body P T} {θ : Field P T} {E : Vec P T}

/-- A linear map `π` from the label space `P` to the plane that recovers the physical coordinates of
a label. It is a left inverse of the embedding `ι`, does not see the periods, and has norm at most
one. It is extended by `liftAnchor` when an angle is added to `P`. -/
structure Anchor (ι : Hom Plane P) (Γ : Set P) (π : Hom P Plane) : Prop where
  /-- The map `π` is a left inverse of the embedding: `π (ι y) = y`. -/
  right : ∀ y, π (ι y) = y
  /-- The map `π` vanishes on every period `w ∈ Γ`. -/
  zero : ∀ w ∈ Γ, π w = 0
  /-- The operator norm of `π` is at most one. -/
  norm : ‖π‖ ≤ 1

/-- The set of labels `p` with `‖π p‖ ≥ 2`, in the maximum norm of the plane. -/
def far (π : Hom P Plane) := {p | 2 ≤ ‖π p‖}

/-- The properties of the endpoint operators `b p` that are used in the Newton scheme and for the
curl. They include the hypotheses on operators in `certify` for the set `far π`, except the
measurability of its fiber sections, and the fact that fields supported near a label with `‖π p‖ >
4` are fixed. -/
structure Shield (ι : Hom Plane P) (Γ : Set P) (π : Hom P Plane)
    (b : P → Hom Sol Sol) (r K : ℝ) : Prop where
  /-- Every `b p` is a contraction. -/
  norm : ∀ p z, ‖b p z‖ ≤ ‖z‖
  /-- For every `p` and `z`, the field `b p z` vanishes at almost every `y` with `‖π (p + ι y)‖ <
  2`. -/
  van : ∀ p z, ∀ᵐ y ∂volume, p+ι y ∉ far π → pos (b p z).val y = 0
  /-- Every `b p` is self-adjoint. -/
  sh : ∀ p, adjoint (b p) = b p
  /-- The family `b` has positive-order Gevrey sums at most `allowance K` at radius `entryRadius r
  K`. -/
  high : High (entryRadius r K) (allowance K) b
  /-- The operators `b p (b p)*` are translation covariant (`Covaries`). -/
  move : Covaries ι b
  /-- The operators `b p` are invariant under translation of the label by every period `w ∈ Γ`. -/
  per : ∀ w ∈ Γ, ∀ p, b (p+w) = b p
  /-- For every label with `‖π p‖ > 4` there is an open neighborhood `U` of `0` in the plane such
  that `b p (b p)*` fixes all solenoidal fields supported in `U`. -/
  fix : ∀ p, 4 < ‖π p‖ → ∃ U, IsOpen U ∧ (0:Plane) ∈ U ∧ FixesNear (b p) U

/-- The limit of a mixed Newton iteration keeps the exterior smallness: if `Calm` holds for the
trial `X` on `far π` with bound `A`, then it holds for `X + Z` with bound `A + margin K` and the
same temperature. -/
theorem Run.Output.calm {ξ : ℝ} {a : Run ι b Γ ht r K M e δ ξ d θ X U E}
    (q : a.Output Z) (h : Calm ι (far π) ht A θ X) :
    Calm ι (far π) ht (A + margin K) θ (X+Z) := by
  have hr := a.engine.base.rad
  have o := a.engine.base.one
  have m := limitRadius_pos hr o
  have j := half_pos (exitRadius_pos hr o)
  have g (n : ℕ) : Calm ι (far π) ht (A+(margin K+stretch r K M d * e * δ^n)) θ (X+Z) := by
    have w := (a.rounds n).gain.mono ((spent_le a.engine.charge_nn n).trans a.engine.limit)
    have l : exitRadius r K/2 ≤ sliceR r K n :=
      le_trans (by unfold exitRadius;linarith only [m]) (a.engine.at_limit n)
    have v := (w.der.shrink j l).add (q.tail_der n)
    rw [jetD_sub ι q.energy.nice w.energy.nice,add_comm (jetD ι (a.rounds n).z),sub_add_cancel] at v
    exact perturb h a.engine.energy.choose_spec.nice a.engine.heat.choose_spec.smooth
      q.energy.nice v q.exactPath.init
  have t : Tendsto (fun n : ℕ => A+(margin K+stretch r K M d * e * δ^n))
      atTop (𝓝 (A+margin K)) := by
    simpa using ((a.engine.speed_zero (stretch r K M d * e)).const_add (margin K)).const_add A
  exact ⟨(g 0).init,(g 0).flat,
    fun p u s => ge_of_tendsto t (Eventually.of_forall fun n => (g n).near p u s),
    fun p u s => ge_of_tendsto t (Eventually.of_forall fun n => (g n).slow p u s),
    fun p u s => ge_of_tendsto t (Eventually.of_forall fun n => (g n).press p u s)⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair

namespace BoussinesqWholePlane.Fiber.CompactRepair

noncomputable section

open Endpoint MeasureTheory Set Filter Topology ContinuousLinearMap Metric

open scoped ContDiff RealInnerProductSpace

/-- Functions from the plane to `L¹` of the plane: a weight for every center `a`. -/
abbrev MassFn := Plane → (Plane →₁[volume] ℝ)

/-- The weights `w a` represent the translated averaging density: `w a = kernel(· + a)` almost
everywhere, for every `a`. -/
def Fits (w : MassFn) := ∀ a, ⇑(w a) =ᵐ[volume] fun c => kernel (c+a)

/-- The averaging map `mix` for the projections `projFar 3 c` onto the solenoidal fields vanishing
on the ball of radius `3` about `c`: it sends an `L¹` weight `w` to the operator `z ↦ ∫ w(c) projFar
3 c z dc`. -/
def blend : Hom (Plane →₁[volume] ℝ) (Hom Sol Sol) := mix (projFar 3) (projFar_continuous 3)
    (projFar_norm 3)

/-- The operator `blend (w a)`. If `w` satisfies `Fits`, it is the average of the projections
`projFar 3 c` over the centers `c` with density `kernel(c + a)`, so only centers with `‖c + a‖ < 1`
contribute. -/
def band (w : MassFn) (a : Plane) := blend (w a)

variable {w : MassFn}

/-- Under `Fits`, every weight `w a` has `L¹` norm one. -/
lemma Fits.one (h : Fits w) (a : Plane) : ‖w a‖ = 1 := by
  rw [L1.norm_eq_integral_norm]
  calc
    _ = ∫ y, kernel (y+a) := by
      apply integral_congr_ae
      filter_upwards [h a] with y i
      rw [i,Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg _)]
    _ = 1 := by rw [integral_add_right_eq_self,kernel_total]

/-- The averaging map `blend` has norm at most one. -/
lemma blend_le : ‖blend‖ ≤ 1 := mix_norm _ _ _

/-- Under `Fits`, every operator `band w a` is a contraction. -/
lemma Fits.bound (h : Fits w) (a : Plane) (z : Sol) : ‖band w a z‖ ≤ ‖z‖ := by
  have e := blend.le_of_opNorm_le blend_le (w a)
  rw [h.one,one_mul] at e
  exact (band w a).le_of_opNorm_le e z |>.trans_eq (one_mul _)

/-- The operator `band w a` is self-adjoint, for every choice of weights `w`. -/
lemma band_symm (w : MassFn) (a : Plane) : adjoint (band w a) = band w a := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left]
  exact (mix_symm _ (projFar_continuous 3) (projFar_norm 3) (projFar_symm 3) (w a) x y).symm

/-- Under `Fits`, `band w a z = ∫ kernel(c + a) projFar 3 c z dc`. -/
lemma Fits.integral (h : Fits w) (a : Plane) (z : Sol) :
    band w a z = ∫ c, kernel (c+a) • projFar 3 c z :=
  mix_apply _ (projFar_continuous 3) (projFar_norm 3) (h a) z

/-- Under `Fits`, the integrand `c ↦ kernel(c + a) projFar 3 c z` is integrable with values in the
solenoidal space. -/
lemma Fits.integrable (h : Fits w) (a : Plane) (z : Sol) :
    Integrable (fun c => kernel (c+a) • projFar 3 c z) volume :=
  mix_integrable _ (projFar_continuous 3) (projFar_norm 3) (h a) z

/-- Under `Fits`, the operators are translation covariant: with `τ z(y) = z(y + x)`, `band w (a + x)
(τ z) = τ (band w a z)`. -/
lemma Fits.move (h : Fits w) (a x : Plane) (z : Sol) :
    band w (a+x) (carrySol x z) = carrySol x (band w a z) := by
  rw [h.integral,h.integral,← (carrySol x).integral_comp_comm (h.integrable a z)]
  rw [← integral_add_right_eq_self (fun c => kernel (c+(a+x)) • projFar 3 c (carrySol x z)) (-x)]
  apply integral_congr_ae
  refine Eventually.of_forall fun c => ?_
  dsimp only
  rw [← sub_eq_add_neg,projFar_move,map_smul,show c-x+(a+x) = c+a by abel]

/-- Under `Fits`, the field `band w a z` vanishes at almost every `y` with `‖y + a‖ < 2`. Each
contributing projection vanishes on a ball of radius `3` whose center is at distance less than `1`
from `-a`. -/
lemma Fits.vanish (h : Fits w) (a : Plane) (z : Sol) :
    ∀ᵐ y ∂volume, ‖y+a‖ < 2 → pos (band w a z).val y = 0 := by
  simp_rw [← sub_neg_eq_add]
  apply (farSpace_iff 2 (-a) _).mp
  let L := (cut (measurableSet_ball (x:=-a) (ε:=2))).comp free.subtypeL
  change L (band w a z) = 0
  rw [h.integral,← L.integral_comp_comm (h.integrable _ _)]
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun c => ?_
  dsimp only [Pi.zero_apply]
  by_cases i : kernel (c+a) = 0
  · rw [i,zero_smul,map_zero]
  have j : projFar 3 c z ∈ farSpace 2 (-a) := by
    apply (farSpace_iff _ _ _).mpr
    filter_upwards [projFar_van 3 c z] with y e
    intro r
    apply e
    rw [sub_neg_eq_add] at r
    have t := norm_sub_le (y+a) (c+a)
    rw [add_sub_add_right_eq_sub] at t
    linarith only [t,r,kernel_support _ i]
  exact (farSpace 2 (-a)).smul_mem _ j

/-- Under `Fits`, the operator `band w a` composed with its adjoint fixes every solenoidal field
that vanishes almost everywhere outside `{y : ‖y + a‖ > 4}`. -/
lemma Fits.fixes (h : Fits w) (a : Plane) :
    FixesNear (band w a) {y | 4 < ‖y+a‖} := by
  intro z k
  have u : band w a z = z := by
    apply mix_fixed _ (projFar_continuous 3) (projFar_norm 3) (h a)
      (by rw [integral_add_right_eq_self,kernel_total]) z
    intro c i
    apply projFar_fix
    filter_upwards [k] with y e
    intro l
    apply e
    have t := norm_add_le (y-c) (c+a)
    rw [← add_assoc,sub_add_cancel] at t
    linarith only [l,t,kernel_support _ i]
  rw [band_symm,u,u]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ι : Hom Plane P} {π : Hom P Plane} {Γ : Set P} {r K : ℝ}

/-- If the weights satisfy `Fits`, `π` satisfies `Anchor`, and `p ↦ band w (π p)` has positive-order
Gevrey sums at most `allowance K` at radius `entryRadius r K`, then this family has all properties
`Shield`. -/
theorem Fits.shield (h : Fits w) (g : Anchor ι Γ π)
    (s : High (entryRadius r K) (allowance K) (fun p => band w (π p))) :
    Shield ι Γ π (fun p => band w (π p)) r K := by
  refine ⟨fun p => h.bound _,?_,fun p => band_symm _ _,s,?_,?_,?_⟩
  · intro p z
    filter_upwards [h.vanish (π p) z] with y e
    intro k
    apply e
    change ¬2 ≤ ‖π (p+ι y)‖ at k
    rw [map_add,g.right,add_comm] at k
    exact lt_of_not_ge k
  · intro p x z
    dsimp only
    rw [map_add,g.right,band_symm,band_symm,h.move,h.move]
  · intro v i p
    rw [map_add,g.zero v i,add_zero]
  · intro p i
    exact ⟨_,isOpen_lt continuous_const (continuous_id.add continuous_const).norm,
      by simpa using i,h.fixes (π p)⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair

namespace BoussinesqWholePlane.Fiber.CompactRepair

noncomputable section

open Endpoint MeasureTheory Set Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

/-- The weights used in the construction: the translates `y ↦ kernel(y + a)` of the averaging
density in `L¹`. -/
def weights : MassFn := Density.shifted kernel_bound kernel_compact

/-- The weights `weights` satisfy `Fits`. -/
lemma weights_fit : Fits weights := Density.shifted_ae kernel_bound kernel_compact

/-- The constant `16 · |weight⁻¹| · Bump.cost²`, a Gevrey bound for the translated averaging density
in `L¹`. -/
def kernelCost := (4*(1:ℝ))^2*(|weight⁻¹| *(Bump.cost*Bump.cost))

/-- The map `a ↦ weights a` from the plane to `L¹` has Gevrey bound `kernelCost` at radius
`1/16`. -/
lemma weights_bound : Bound (1/16) kernelCost weights :=
  Density.bound_of_ae kernel_bound weights_fit (by norm_num : (0:ℝ) < 1)
    (fun y e => (kernel_support y e).le)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A r M e δ : ℝ} {ht : 0<T} {ι : Hom Plane P}
  {Γ : Set P} {d : ℕ} {π : Hom P Plane}
  {X U Z : Body P T} {θ : Field P T} {E : Vec P T}

/-- The endpoint operator of the mixed problem at the label `p`: `band weights (π p)`. On the fiber
through `p` its values vanish where `‖π (p + ι y)‖ < 2`, and it fixes fields supported where `‖π (p
+ ι y)‖ > 4`, if `π` is a left inverse of `ι`. -/
def cutoff (π : Hom P Plane) (p : P) := band weights (π p)

/-- If `π` satisfies `Anchor`, the operator family `cutoff π` has Gevrey bound `kernelCost` at
radius `1/16` on the label space. -/
lemma band_bound (a : Anchor ι Γ π) : Bound (1/16) kernelCost (cutoff π) :=
  (weights_bound.restrict π (by norm_num : (0:ℝ) < 1/16)
    (mul_le_of_le_one_right (by norm_num) a.norm)).contract blend blend_le

/-- If `π` satisfies `Anchor`, `0 < r ≤ 1`, `K ≥ 1` and `r · kernelCost ≤ 8K`, then `cutoff π` has
positive-order Gevrey sums at most `allowance K` at radius `entryRadius r K`. The gain comes from
shrinking the radius from `1/16` to `entryRadius r K = r margin K / K`. -/
lemma band_high (a : Anchor ι Γ π) (hr : 0 < r) (l : r ≤ 1) (o : 1 ≤ K)
    (late : r * kernelCost ≤ 8*K) : High (entryRadius r K) (allowance K) (cutoff π) := by
  have k := zero_lt_one.trans_le o
  have m := margin_pos o
  have i : entryRadius r K ≤ 1/16 := by
    have v : margin K ≤ 1/16 := by
      unfold margin
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [one_le_pow₀ o (n:=15)])
    exact (div_le_self (mul_nonneg hr.le m.le) o).trans
      ((mul_le_of_le_one_left m.le l).trans v)
  apply ((band_bound a).high.shrink (entryRadius_pos hr o) i).mono
  unfold entryRadius allowance
  apply le_of_mul_le_mul_right _ k
  calc
    _ = 16*(r * kernelCost)*margin K := by field_simp
    _ ≤ 16*(8*K)*margin K := by gcongr
    _ = _ := by ring

/-- If `π` satisfies `Anchor`, `0 < r ≤ 1`, `K ≥ 1` and `r · kernelCost ≤ 8K`, then the operators
`cutoff π` have all properties `Shield`. -/
lemma shield (a : Anchor ι Γ π) (hr : 0 < r) (l : r ≤ 1) (o : 1 ≤ K)
    (late : r * kernelCost ≤ 8*K) : Shield ι Γ π (cutoff π) r K :=
  weights_fit.shield a (band_high a hr l o late)

end

end BoussinesqWholePlane.Fiber.CompactRepair
