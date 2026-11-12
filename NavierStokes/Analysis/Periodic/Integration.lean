/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Core.Integration.ParameterIntegral
import NavierStokes.ProblemStatement
import PDE.FDeriv.PartialDeriv.Regularity
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Integration of periodic fields on the unit cube

The periodic uniqueness argument of Corollary 10.6 integrates the energy of a difference of
two solutions over one period cell. `cubeIntegral f` is the Lebesgue integral of `f` over
`[0, 1]³` in the standard coordinates, pulled back along `toSpace`. Integration by parts for
periodic fields (`cubeIntegral_mul_partial`) comes from Mathlib's box divergence theorem,
since the boundary terms cancel between opposite faces. We also prove that a
continuous field with zero `L²` norm vanishes on the closed cube, and that cube integrals
depend continuously on time. The coordinate partial derivative is LeanPDE's `∂[i]`, and
`partialDeriv_eq_fderiv_coordinateVector` turns it back into `fderiv` along `coordinateVector i`.

## Main definitions

* `cubeIntegral`: the integral over the unit cube `[0, 1]³`.
* `UnitPeriods`: invariance under the three unit coordinate translations.

## Main results

* `cubeIntegral_mul_partial`: periodic integration by parts on the cube.
* `eq_zero_on_cube_of_integral_norm_sq_eq_zero`: zero `L²` norm forces vanishing on the cube.
* `hasDerivAt_cubeIntegral_of_contDiffOn`: differentiation of a cube integral in time.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped BigOperators ContDiff Topology

namespace NavierStokes.ProblemStatement

/-- LeanPDE's coordinate partial derivative `∂[i] f` is `fderiv` of `f` along the statement's unit
vector `coordinateVector i`. -/
theorem partialDeriv_eq_fderiv_coordinateVector {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (i : Fin 3) (f : ℝ^3 → E) :
    ∂[i] f = fun x ↦ fderiv ℝ f x (coordinateVector i) := rfl

end NavierStokes.ProblemStatement

namespace NavierStokes.PeriodicIntegration

open ProblemStatement PDE
open Core.ParameterIntegral (continuous_slice)

/-- Coordinates `Fin 3 → ℝ` for the unit cube. -/
abbrev Coords := Fin 3 → ℝ

/-- The identification of coordinates with Euclidean space. -/
def toSpace : Coords ≃L[ℝ] ℝ^3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm

/-- The closed unit cube `[0, 1]³` in coordinates. -/
def cube : Set Coords := Icc 0 1

/-- Lebesgue measure restricted to the unit cube. -/
def cubeMeasure : Measure Coords := volume.restrict cube

/-- Lebesgue measure restricted to the closed unit cube is finite. -/
instance : IsFiniteMeasure cubeMeasure := by
  change IsFiniteMeasure (volume.restrict (Icc (0 : Coords) 1))
  exact isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne

/-- The integral of `f` over the unit cube. -/
def cubeIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ^3 → E) : E := ∫ y, f (toSpace y) ∂cubeMeasure

/-- `f` has period one in each coordinate direction. -/
def UnitPeriods {E : Type*} (f : ℝ^3 → E) : Prop :=
  ∀ x i, f (x + coordinateVector i) = f x

/-- Coordinates of `toSpace y` are those of `y`. -/
@[simp] theorem toSpace_apply (y : Coords) (i : Fin 3) : toSpace y i = y i := rfl

/-- The standard basis vectors correspond. -/
@[simp] private theorem toSpace_single (i : Fin 3) :
    toSpace (Pi.single i 1) = coordinateVector i := rfl

/-- Continuous fields are integrable on the unit cube. -/
private theorem integrable_cube {E : Type*} [NormedAddCommGroup E]
    {f : ℝ^3 → E} (hf : Continuous f) : Integrable (fun y ↦ f (toSpace y)) cubeMeasure :=
  (hf.comp toSpace.continuous).integrableOn_Icc

/-- The cube integral of zero is zero. -/
@[simp] theorem cubeIntegral_zero : cubeIntegral (fun _ : ℝ^3 ↦ (0 : ℝ)) = 0 := by
  simp [cubeIntegral]

/-- The cube integral is additive on continuous fields. -/
theorem cubeIntegral_add {f g : ℝ^3 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cubeIntegral (fun x ↦ f x + g x) = cubeIntegral f + cubeIntegral g := by
  exact integral_add (integrable_cube hf) (integrable_cube hg)

/-- The cube integral respects differences of continuous fields. -/
theorem cubeIntegral_sub {f g : ℝ^3 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cubeIntegral (fun x ↦ f x - g x) = cubeIntegral f - cubeIntegral g := by
  exact integral_sub (integrable_cube hf) (integrable_cube hg)

/-- The cube integral commutes with negation. -/
theorem cubeIntegral_neg (f : ℝ^3 → ℝ) :
    cubeIntegral (fun x ↦ -f x) = -cubeIntegral f := by
  exact integral_neg _

/-- The cube integral is homogeneous. -/
theorem cubeIntegral_const_mul (c : ℝ) (f : ℝ^3 → ℝ) :
    cubeIntegral (fun x ↦ c * f x) = c * cubeIntegral f := by
  exact integral_const_mul _ _

/-- The cube integral of a finite sum of continuous fields is the sum of the integrals. -/
theorem cubeIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ^3 → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    cubeIntegral (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, cubeIntegral (f i) := by
  exact MeasureTheory.integral_finsetSum s (fun i hi ↦ integrable_cube (hf i hi))

/-- The cube integral of a nonnegative field is nonnegative. -/
theorem cubeIntegral_nonneg {f : ℝ^3 → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ cubeIntegral f := integral_nonneg fun y ↦ hf (toSpace y)

/-- The cube integral is monotone for continuous fields compared on the cube. -/
theorem cubeIntegral_mono_on_cube {f g : ℝ^3 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ y ∈ cube, f (toSpace y) ≤ g (toSpace y)) : cubeIntegral f ≤ cubeIntegral g := by
  apply integral_mono_ae (integrable_cube hf) (integrable_cube hg)
  filter_upwards [ae_restrict_mem (show MeasurableSet cube from measurableSet_Icc)] with y hy
  exact hfg y hy

/-- The face point with `i`-th coordinate one is the opposite face point plus `eᵢ`. -/
private theorem insertNth_one_eq (i : Fin 3) (y : Fin 2 → ℝ) :
    i.insertNth (1 : ℝ) y = (i.insertNth (0 : ℝ) y : Coords) + Pi.single i (1 : ℝ) := by
  ext k
  by_cases hk : k = i
  · subst k
    simp
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
    simp

/-- The coordinate derivative of `f ∘ toSpace` along `eᵢ` is `∂ᵢ f`. -/
private theorem coord_partial_eq {f : ℝ^3 → ℝ} (hf : ContDiff ℝ 1 f)
    (i : Fin 3) (y : Coords) :
    fderiv ℝ (fun z : Coords ↦ f (toSpace z)) y (Pi.single i 1) =
      ∂[i] f (toSpace y) := by
  have hd := ((hf.differentiable (by norm_num) (toSpace y)).hasFDerivAt.comp y
    toSpace.hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ toSpace) y (Pi.single i 1) = _
  rw [hd]
  rfl

/-- A coordinate derivative integrates to zero for a `C¹` unit-periodic field. -/
theorem cubeIntegral_partial_eq_zero {f : ℝ^3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hp : UnitPeriods f) (i : Fin 3) : cubeIntegral (∂[i] f) = 0 := by
  let g : Coords → ℝ := fun y ↦ f (toSpace y)
  have hg : ContDiff ℝ 1 g := hf.comp toSpace.contDiff
  let F : Fin 3 → Coords → ℝ := fun k y ↦ if k = i then g y else 0
  let F' : Fin 3 → Coords → Coords →L[ℝ] ℝ :=
    fun k y ↦ if k = i then fderiv ℝ g y else 0
  have hsum (y : Coords) :
      (∑ k : Fin 3, F' k y (Pi.single k 1)) = fderiv ℝ g y (Pi.single i 1) := by
    rw [Finset.sum_eq_single i]
    · simp [F']
    · intro k _ hki
      simp [F', hki]
    · intro hi
      exact (hi (Finset.mem_univ _)).elim
  have Hc : ∀ k, ContinuousOn (F k) (Icc (0 : Coords) 1) := by
    intro k
    by_cases hk : k = i
    · simpa [F, hk] using hg.continuous.continuousOn
    · simpa [F, hk] using (continuous_const : Continuous (fun _ : Coords ↦ (0 : ℝ))).continuousOn
  have Hd : ∀ y ∈ (univ.pi fun k : Fin 3 ↦ Ioo ((0 : Coords) k) ((1 : Coords) k)) \ ∅,
      ∀ k, HasFDerivAt (F k) (F' k y) y := by
    intro y _ k
    by_cases hk : k = i
    · simpa [F, F', hk] using (hg.differentiable (by norm_num) y).hasFDerivAt
    · simpa [F, F', hk] using (hasFDerivAt_const (0 : ℝ) y)
  have Hi : IntegrableOn (fun y ↦ ∑ k : Fin 3, F' k y (Pi.single k 1))
      (Icc (0 : Coords) 1) := by
    simp_rw [hsum]
    have hc : Continuous (fun y : Coords ↦ fderiv ℝ g y (Pi.single i 1)) :=
      (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact hc.integrableOn_Icc
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable'
    (n := 2) (E := ℝ) (0 : Coords) 1 (by intro k; exact zero_le_one)
    F F' ∅ countable_empty Hc Hd Hi
  have hboundary : ∀ k : Fin 3, ∀ y : Fin 2 → ℝ,
      F k (k.insertNth 1 y) = F k (k.insertNth 0 y) := by
    intro k y
    by_cases hk : k = i
    · subst k
      simp only [F, ite_eq_left rfl, g]
      rw [insertNth_one_eq, map_add, toSpace_single]
      exact hp _ i
    · simp [F, hk]
  have hzero : (∫ y in Icc (0 : Coords) 1,
      fderiv ℝ g y (Pi.single i 1)) = 0 := by
    simpa [hsum, hboundary] using hdiv
  change (∫ y in Icc (0 : Coords) 1, ∂[i] f (toSpace y)) = 0
  simpa only [g, coord_partial_eq hf i] using hzero

/-- Integration by parts for coordinate partial derivatives on the unit torus. -/
theorem cubeIntegral_mul_partial {f g : ℝ^3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hpf : UnitPeriods f) (hpg : UnitPeriods g) (i : Fin 3) :
    cubeIntegral (fun x ↦ f x * ∂[i] g x) = -cubeIntegral (fun x ↦ g x * ∂[i] f x) := by
  have hp : UnitPeriods (fun x ↦ f x * g x) := by
    intro x k
    change f (x + coordinateVector k) * g (x + coordinateVector k) = f x * g x
    rw [hpf x k, hpg x k]
  have hz := cubeIntegral_partial_eq_zero (hf.mul hg) hp i
  have hmul : (∂[i] (fun y ↦ f y * g y)) = fun x ↦ f x * ∂[i] g x + g x * ∂[i] f x := by
    funext x
    rw [partialDeriv_mul (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)]
    ring
  rw [hmul] at hz
  rw [cubeIntegral_add (hf.continuous.fun_mul (hg.continuous_partialDeriv i))
    (hg.continuous.fun_mul (hf.continuous_partialDeriv i))] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- The closed cube is the closure of its interior. -/
private theorem cube_subset_closure_interior : cube ⊆ closure (interior cube) := by
  have h : closure (interior cube) = cube := by
    simp only [cube, ← pi_univ_Icc, interior_pi_set (Set.toFinite univ), interior_Icc,
      closure_pi_set, Pi.zero_apply, Pi.one_apply, closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
  exact h.symm.subset

/-- A continuous field with `∫ ‖u‖² = 0` over the cube vanishes on the closed cube,
including its faces. -/
theorem eq_zero_on_cube_of_integral_norm_sq_eq_zero
    {E : Type*} [NormedAddCommGroup E] {u : ℝ^3 → E}
    (hu : Continuous u) (hz : cubeIntegral (fun x ↦ ‖u x‖ ^ 2) = 0) :
    ∀ y ∈ cube, u (toSpace y) = 0 := by
  have hae : (fun y ↦ ‖u (toSpace y)‖ ^ 2) =ᵐ[cubeMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (integrable_cube (hu.norm.pow 2))).mp hz
  intro y hy
  have h := Measure.eqOn_of_ae_eq hae ((hu.norm.pow 2).comp toSpace.continuous).continuousOn
    continuousOn_const cube_subset_closure_interior hy
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

section TimeDependent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set ℝ} {F : ℝ × ℝ^3 → E}

omit [NormedSpace ℝ E] in
/-- A field continuous on `I × ℝ³` is continuous in time on `I` at each point. -/
private theorem continuousOn_time_slice
    (hF : ContinuousOn F (I ×ˢ (univ : Set ℝ^3))) (x : ℝ^3) :
    ContinuousOn (fun t : ℝ ↦ F (t, x)) I :=
  hF.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht ↦ ⟨ht, mem_univ _⟩)

omit [NormedSpace ℝ E] in
/-- A field continuous on `I × ℝ³` is continuous on `I × [0, 1]³` in coordinates. -/
private theorem continuousOn_time_cube
    (hF : ContinuousOn F (I ×ˢ (univ : Set ℝ^3))) :
    ContinuousOn (fun z : ℝ × Coords ↦ F (z.1, toSpace z.2)) (I ×ˢ cube) :=
  hF.comp (continuous_fst.prodMk (toSpace.continuous.comp continuous_snd)).continuousOn
    (fun _ hz ↦ ⟨hz.1, mem_univ _⟩)

/-- Joint continuity on a compact time interval gives continuity of the
cube integral, including at the endpoints. -/
theorem cubeIntegral_continuousOn (hI : IsCompact I)
    (hF : ContinuousOn F (I ×ˢ (univ : Set ℝ^3))) :
    ContinuousOn (fun t ↦ cubeIntegral (fun x ↦ F (t, x))) I := by
  obtain ⟨C, hC⟩ := (hI.prod (show IsCompact cube from isCompact_Icc)).exists_bound_of_continuousOn
    (continuousOn_time_cube hF)
  unfold cubeIntegral
  apply continuousOn_of_dominated (bound := fun _ : Coords ↦ C)
  · intro t ht
    exact ((continuous_slice hF ht).comp toSpace.continuous).aestronglyMeasurable
  · intro t ht
    filter_upwards [ae_restrict_mem (show MeasurableSet cube from measurableSet_Icc)] with y hy
    exact hC (t, y) ⟨ht, hy⟩
  · exact integrable_const C
  · exact Eventually.of_forall fun y ↦ continuousOn_time_slice hF (toSpace y)

/-- Differentiation under the cube integral for a jointly `C¹` field on an open
time domain: the derivative of the cube integral is the cube integral of the time
derivative. -/
theorem hasDerivAt_cubeIntegral_of_contDiffOn (hI : IsOpen I)
    (hF : ContDiffOn ℝ 1 F (I ×ˢ (univ : Set ℝ^3))) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ cubeIntegral (fun x ↦ F (s, x)))
      (cubeIntegral (fun x ↦ deriv (fun s ↦ F (s, x)) t)) t := by
  let G : ℝ × ℝ^3 → E := fun z ↦ fderiv ℝ F z (1, 0)
  have hprod : IsOpen (I ×ˢ (univ : Set ℝ^3)) := hI.prod isOpen_univ
  have hF0 := hF.continuousOn
  have hG : ContinuousOn G (I ×ˢ (univ : Set ℝ^3)) :=
    (hF.continuousOn_fderiv_of_isOpen hprod le_rfl).clm_apply continuousOn_const
  have hd : ∀ s ∈ I, ∀ x : ℝ^3,
      HasDerivAt (fun r ↦ F (r, x)) (G (s, x)) s := by
    intro s hs x
    have hsx : (s, x) ∈ I ×ˢ (univ : Set ℝ^3) := ⟨hs, mem_univ x⟩
    have hfd : DifferentiableAt ℝ F (s, x) :=
      (hF.contDiffAt (hprod.mem_nhds hsx)).differentiableAt (by norm_num)
    exact hfd.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  have heq : (fun x ↦ deriv (fun s ↦ F (s, x)) t) = fun x ↦ G (t, x) :=
    funext fun x ↦ (hd t ht x).deriv
  rw [heq]
  -- Compactness of the cube gives a local integrable bound on the time derivative.
  obtain ⟨ε, hε, hεI⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hI.mem_nhds ht)
  have hcompact : IsCompact (Metric.closedBall t ε ×ˢ cube) :=
    (isCompact_closedBall t ε).prod (show IsCompact cube from isCompact_Icc)
  have hc : ContinuousOn (fun z : ℝ × Coords ↦ G (z.1, toSpace z.2))
      (Metric.closedBall t ε ×ˢ cube) :=
    (continuousOn_time_cube hG).mono (Set.prod_mono hεI Subset.rfl)
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hc
  unfold cubeIntegral
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (x₀ := t) (μ := cubeMeasure)
    (F := fun s y ↦ F (s, toSpace y)) (F' := fun s y ↦ G (s, toSpace y))
    (bound := fun _ : Coords ↦ C) (Metric.ball_mem_nhds _ hε) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hI.mem_nhds ht] with s hs
    exact ((continuous_slice hF0 hs).comp toSpace.continuous).aestronglyMeasurable
  · exact integrable_cube (f := fun x : ℝ^3 ↦ F (t, x)) (continuous_slice hF0 ht)
  · exact ((continuous_slice hG ht).comp toSpace.continuous).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (show MeasurableSet cube from measurableSet_Icc)] with y hy
    intro s hs
    exact hC (s, y) ⟨Metric.ball_subset_closedBall hs, hy⟩
  · exact integrable_const C
  · exact Eventually.of_forall fun y s hs ↦
      hd s (hεI (Metric.ball_subset_closedBall hs)) (toSpace y)

end TimeDependent

end NavierStokes.PeriodicIntegration
