module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Capped continuous tests for integral and atomic observations

## Motivation
Do continuous histories see a jump observed at a single time?

## The idea
Add the observation masses to the absolute density before approximating in L¹. Projection
onto the coefficient interval preserves the cap and decreases the error.

## Main results
* `exists_continuous_observation_close` (all): a single signed observation is approximable.
* `mem_closed_of_continuous_observations` (all): closed joint constraints pass to the limit.

## Relations
Used by `PDE.Analysis.Evolution.weighted_prefix_le_of_stopped_offsets` for stopped histories.

## What stays open
One trajectory does not test all histories; a strict numerical margin requires a common cap.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PDE.Analysis

/-- Project a continuous L¹ approximant onto the original constant cap without increasing
its error. The underlying measure need not be finite if the target is integrable. -/
theorem exists_continuous_capped_L1 {X : Type*} [TopologicalSpace X] [NormalSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.WeaklyRegular]
    {a : X → ℝ} (ha : Integrable a μ) {c : ℝ} (hc : 0 ≤ c) (hab : ∀ x, |a x| ≤ c)
    {ε : ℝ} (hε : 0 < ε) : ∃ b : X → ℝ, Continuous b ∧ (∀ x, |b x| ≤ c) ∧
      Integrable b μ ∧ (∫ x, |a x - b x| ∂μ) ≤ ε := by
  obtain ⟨g, hgap, hg⟩ := ha.exists_boundedContinuous_integral_sub_le hε
  let b x := max (-c) (min c (g x))
  have hb : Continuous b := continuous_const.sup (continuous_const.inf g.continuous)
  have hbc x : |b x| ≤ c := abs_le.mpr ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩
  have hsmall x : |a x - b x| ≤ |a x - g x| := by
    have hx := abs_le.mp (hab x)
    dsimp [b]; grind [abs_le, le_abs_self, neg_le_abs]
  have hi : Integrable (fun x ↦ a x - b x) μ := (ha.sub hg).abs.mono' (ha.aestronglyMeasurable.sub
    hb.aestronglyMeasurable) (.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs, Pi.sub_apply, Pi.abs_apply] using hsmall x)
  refine ⟨b, hb, hbc, ?_, ?_⟩
  · simpa only [Pi.sub_def, sub_sub_cancel] using ha.sub hi
  · exact (integral_mono hi.abs (ha.sub hg).abs hsmall).trans hgap

/-- A continuous history with the same cap approximates the simultaneous observations against
one integrable density and finitely many point masses, measured in weighted absolute error. -/
theorem exists_continuous_observation_approx {X ι : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Fintype ι] {μ : Measure X} {a k : X → ℝ} (hk : Integrable k μ)
    (ha : AEStronglyMeasurable a μ) {c : ℝ} (hc : 0 ≤ c) (hab : ∀ x, |a x| ≤ c)
    (p : ι → X) (v : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : X → ℝ, Continuous b ∧ (∀ x, |b x| ≤ c) ∧
      (∫ x, |k x| * |a x - b x| ∂μ) + ∑ i, |v i| * |a (p i) - b (p i)| ≤ ε := by
  let ρ := μ.withDensity fun x ↦ ‖k x‖ₑ
  let w (i : ι) : ℝ≥0 := ‖v i‖₊
  let σ (i : ι) : Measure X := w i • Measure.dirac (p i)
  let : IsFiniteMeasure ρ := isFiniteMeasure_withDensity hk.2.ne
  have (i : ι) : IsFiniteMeasure (σ i) := by dsimp [σ]; infer_instance
  have hiρ : Integrable a ρ := (integrable_const c).mono'
    (ha.mono_ac (withDensity_absolutelyContinuous ..)) (.of_forall hab)
  have hiσ (f : X → ℝ) (i) : Integrable f (σ i) :=
    (integrable_dirac (f := f) (a := p i) (by finiteness)).smul_measure_nnreal
  have hia := hiρ.add_measure (integrable_finsetSum_measure.2
    (fun i (_ : i ∈ Finset.univ) ↦ hiσ a i))
  obtain ⟨b, hb, hbc, hib, herr⟩ := exists_continuous_capped_L1 hia hc hab hε
  let d x := |a x - b x|
  have hid : Integrable d ρ := (hia.sub hib).abs.left_of_add_measure
  have he : (∫ x, d x ∂(ρ + ∑ i, σ i)) =
      (∫ x, |k x| * d x ∂μ) + ∑ i, |v i| * d (p i) := by
    rw [integral_add_measure hid (integrable_finsetSum_measure.2 fun i _ ↦ hiσ d i),
      integral_finsetSum_measure (fun i _ ↦ hiσ d i)]
    congr 1
    · dsimp only [ρ]
      rw [integral_withDensity_eq_integral_toReal_smul₀ hk.1.aemeasurable.eNorm
        (.of_forall fun _ ↦ by finiteness)]
      simp [Real.eNorm_eq_ofReal_abs]
    · apply Finset.sum_congr rfl
      intro i _
      simp [σ, w, integral_smul_nnreal_measure, NNReal.smul_def, Real.norm_eq_abs]
  exact ⟨b, hb, hbc, he ▸ herr⟩

/-- Continuous histories suffice to test any closed upper bound on a signed integral with
finitely many atoms, even when the target measurable history jumps at an observation. -/
theorem exists_continuous_observation_close {X ι : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Fintype ι] {μ : Measure X} {a k : X → ℝ} (hk : Integrable k μ)
    (ha : AEStronglyMeasurable a μ) {c : ℝ} (hc : 0 ≤ c) (hab : ∀ x, |a x| ≤ c)
    (p : ι → X) (v : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : X → ℝ, Continuous b ∧ (∀ x, |b x| ≤ c) ∧
      |((∫ x, a x * k x ∂μ) + ∑ i, a (p i) * v i) -
       ((∫ x, b x * k x ∂μ) + ∑ i, b (p i) * v i)| ≤ ε := by
  obtain ⟨b, hb, hbc, he⟩ := exists_continuous_observation_approx hk ha hc hab p v hε
  have hia := hk.bdd_mul (c := c) ha (.of_forall hab)
  have hib := hk.bdd_mul (c := c) hb.aestronglyMeasurable (.of_forall hbc)
  refine ⟨b, hb, hbc, ?_⟩
  rw [add_sub_add_comm, ← integral_sub hia hib, ← Finset.sum_sub_distrib]
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_integral_le_integral_abs) (Finset.abs_sum_le_sum_abs ..)).trans
  simp only [← sub_mul, abs_mul]
  simpa only [mul_comm] using he

open Filter Topology in
/-- A closed constraint on finitely many signed observations extends from all capped continuous
histories to capped measurable histories. Each observation may have its own atoms and kernel. -/
theorem mem_closed_of_continuous_observations {X ι κ : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Fintype κ] {μ : Measure X} {a k : ι → X → ℝ}
    (hk : ∀ m, Integrable (k m) μ) (ha : ∀ m, AEStronglyMeasurable (a m) μ)
    {c : ι → ℝ} (hc : ∀ m, 0 ≤ c m) (hab : ∀ m x, |a m x| ≤ c m)
    (p : ι → κ → X) (v : ι → κ → ℝ) {A : Set (ι → ℝ)} (hA : IsClosed A) :
    let obs m (f : X → ℝ) := (∫ x, f x * k m x ∂μ) + ∑ i, f (p m i) * v m i
    (∀ b : ι → X → ℝ, (∀ m, Continuous (b m)) → (∀ m x, |b m x| ≤ c m) →
      (fun m ↦ obs m (b m)) ∈ A) → (fun m ↦ obs m (a m)) ∈ A := by
  intro obs htest
  choose b hcont hcap herr using fun (n : ℕ) m ↦ exists_continuous_observation_close
    (hk m) (ha m) (hc m) (hab m) (p m) (v m) (by positivity : 0 < 1 / ((n : ℝ) + 1))
  apply hA.mem_of_tendsto (f := fun n m ↦ obs m (b n m)) (b := atTop) _
    (.of_forall fun n ↦ htest (b n) (hcont n) (hcap n))
  apply tendsto_pi_nhds.mpr
  intro m
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
  simpa only [Real.dist_eq, abs_sub_comm] using herr n m

end PDE.Analysis
