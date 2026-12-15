module

public import BoussinesqBlowup.Boundary.FiniteRank.Bounds
public import PDE.Analysis.Integration.Rectangle.MixedPrimitive
public import BoussinesqBlowup.Boundary.Interfaces.SeparatedModes
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import BoussinesqBlowup.Boundary.FiniteRank.Regularity
import BoussinesqBlowup.Boundary.FiniteRank.Amplitudes

/-!
# Order zero after both corrections

## Motivation
Which sum of the first-corrected response and amplitude tables suffices for (D.18)?

## The idea
Stop the first response at the terminal time and keep the second correction at all times.
Integrate the two costs, then sum with the coefficient budgets at the same point.

## Main results
* `FiniteRankData.orderZero_lt_of_corrected_budgets` (all): the sufficient strict margin.
* `FiniteRankData.supNormOn_duhamelSum_lt_of_corrected_cells` (all): strict sup on a finite cover.

* `FiniteRankData.supNormOn_duhamelSum_lt_of_closed_box` (all): fixed-history strictness.

* `FiniteRankData.SeparatedSolution.exists_uniform_supNormOn_lt_of_orderZero` (all): one spatial
  margin up to the terminal time for all capped histories, from the strict terminal envelope check.

## Relations
Uses `SpaceTimeSpec.continuousAt_amplitude` and `FiniteRankData.orderZero_lt_of_budgets`.

## What stays open
The theorem does not supply the margin or certify the individual tables.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Boussinesq.BoundaryBlowup

/-- Componentwise the surviving correction is the amplitude times the fixed unit corrector. -/
theorem FiniteRankData.tail_component_eq (D : FiniteRankData) (m : D.Mode) (s : ℝ)
    (j : Fin 3) (x : ℝ^2) :
    (D.tail m s).component j x =
      D.amplitude m s j * (secondCorrection (fun _ ↦ 1)).component j x := by
  unfold FiniteRankData.tail
  fin_cases j <;> simp [secondCorrection, PerturbationState.component]

/-- The positive-time integral of a corrected order-zero mode is bounded by its stopped
first response and its amplitude integral times the fixed spatial corrector. -/
theorem FiniteRankData.lintegral_solution_le_raw_add_amplitude
    {P : FrozenProfile} {D : FiniteRankData}
    {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b) (m : D.Mode) (j : Fin 3) (x : ℝ^2) :
    let first := fun s ↦ if s < D.stoppingTime m then (D.raw m s).component j x else 0
    let χ := (secondCorrection (fun _ ↦ 1)).component j x
    ∫⁻ s in Ioi 0, ENNReal.ofReal |(D.solution m s).component j x| ≤
      (∫⁻ s in Ioi 0, ENNReal.ofReal |first s|) +
        (∫⁻ s in Ioi 0, ENNReal.ofReal |D.amplitude m s j|) * ENNReal.ofReal |χ| := by
  intro first χ
  have he (s : ℝ) : (D.solution m s).component j x = first s + D.amplitude m s j * χ := by
    simp only [FiniteRankData.solution, PerturbationState.add_component, Pi.add_apply,
      D.tail_component_eq, first, χ]
    split_ifs <;> first | rfl | fin_cases j <;> simp [PerturbationState.component]
  let good := Ioi (0 : ℝ) \ {D.stoppingTime m}
  have hm : AEMeasurable (fun s ↦ ENNReal.ofReal |D.amplitude m s j|)
      (volume.restrict (Ioi 0)) := by
    have hset : Ioi (0 : ℝ) =ᵐ[volume] good := by
      filter_upwards [Measure.ae_ne volume (D.stoppingTime m)] with s hs'
      simp [good, hs']
    rw [Measure.restrict_congr_set hset]
    apply ContinuousOn.aemeasurable _ (measurableSet_Ioi.diff (measurableSet_singleton _))
    intro s hy
    exact (ENNReal.continuous_ofReal.continuousAt.comp (continuous_abs.continuousAt.comp
      ((continuous_apply j).continuousAt.comp
        (hs.continuousAt_amplitude m hy.1 hy.2)))).continuousWithinAt
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_right' _ (hm.mul_const _)]
  apply lintegral_mono
  intro s
  dsimp only
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul,
    ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), he]
  exact ENNReal.ofReal_le_ofReal (abs_add_le ..)

/-- A strict weighted margin on the stopped responses and the second corrections implies the
finite-time (D.18) criterion. The coefficients are multiplied in before taking a spatial bound. -/
theorem FiniteRankData.orderZero_lt_of_corrected_budgets {P : FrozenProfile} {D : FiniteRankData}
    {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b) {c : D.Mode → ℝ} (hc : ∀ m, 0 ≤ c m)
    {raw : D.Mode → Fin 3 → ℝ^2 → ℝ} {amp : D.Mode → Fin 3 → ℝ}
    (hraw₀ : ∀ m j x, 0 ≤ raw m j x) (hamp₀ : ∀ m j, 0 ≤ amp m j)
    (hraw : ∀ m j, ∀ x ∈ quadrant, ∫⁻ s in Ioi 0, ENNReal.ofReal
      |if s < D.stoppingTime m then (D.raw m s).component j x else 0| ≤ ENNReal.ofReal (raw m j x))
    (hamp : ∀ m j, ∫⁻ s in Ioi 0, ENNReal.ofReal |D.amplitude m s j| ≤ ENNReal.ofReal (amp m j))
    (hjoint : ∀ j, ∀ x ∈ quadrant, (∑ m, c m * raw m j x) +
      (∑ m, c m * amp m j) * |(secondCorrection (fun _ ↦ 1)).component j x| < 100)
    {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    ∑ m, c m * (∫ s in 0..t, |(D.solution m s).component j x|) < 100 := by
  let χ := fun j x ↦ |(secondCorrection (fun _ ↦ 1)).component j x|
  apply D.orderZero_lt_of_budgets hs hc (B := fun m j x ↦ raw m j x + amp m j * χ j x) _ _ _ ht j hx
  · intro m j x hx
    apply (D.lintegral_solution_le_raw_add_amplitude hs m j x).trans
    rw [ENNReal.ofReal_add (hraw₀ ..) (mul_nonneg (hamp₀ ..) (abs_nonneg _)),
      ENNReal.ofReal_mul (hamp₀ ..)]
    exact add_le_add (hraw m j x hx) (mul_le_mul_left (hamp m j) _)
  · exact fun m j x ↦ add_nonneg (hraw₀ ..) (mul_nonneg (hamp₀ ..) (abs_nonneg _))
  · intro j x hx
    simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
    exact hjoint j x hx

/-- A finite cover of the support and a strict cap-weighted price on each cell give a strict
spatial supremum for every capped history. The prices bound the actual mode integrals. -/
theorem FiniteRankData.supNormOn_duhamelSum_lt_of_mode_cells
    {P : FrozenProfile} {D : FiniteRankData} {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b)
    {ι : Type*} [Finite ι] (cell : ι → Set (ℝ^2)) {Ω : Set (ℝ^2)}
    (cover : Ω ⊆ (⋃ i, cell i) ∪ {x | 0 ≤ x 1 ∧ (b.support < |x 0| ∨ b.support < x 1)})
    {a : D.Mode → ℝ → ℝ} {C : D.Mode → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m) (j : Fin 3)
    (price : ι → D.Mode → ℝ≥0∞) (hp : ∀ i m, ∀ x ∈ cell i,
      ∫⁻ s in Ioi 0, ENNReal.ofReal |(D.solution m s).component j x| ≤ price i m)
    {K : ℝ≥0∞} (hK : 0 < K)
    (hrow : ∀ i, ∑ m, ENNReal.ofReal (C m) * (price i m) < K) :
    supNormOn Ω ((D.duhamelSum a t).component j) < K := by
  classical
  let _ := Fintype.ofFinite ι
  let row := fun i ↦ ∑ m, ENNReal.ofReal (C m) * (price i m)
  apply lt_of_le_of_lt (b := Finset.univ.sup row) _ ((Finset.sup_lt_iff hK).2 (fun i _ ↦ hrow i))
  refine iSup₂_le fun x hx ↦ ?_
  rcases cover hx with hcell | hout
  swap
  · rw [FiniteRankData.duhamelSum_component_eq_zero (a := a) hs.support.2 ht j hout.1 hout.2]
    simp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hcell
  rw [Real.eNorm_eq_ofReal_abs]
  refine (D.ofReal_abs_duhamelSum_le ht ha j x).trans <| le_trans ?_ (Finset.le_sup (f := row)
    (Finset.mem_univ i))
  apply Finset.sum_le_sum
  intro m _
  apply mul_le_mul_right
  exact hp i m x hi

/-- Joint strict rows on a finite cover of the possible support give a strict spatial supremum.
Price both corrections and all mode weights on each cell before taking the maximum. -/
theorem FiniteRankData.supNormOn_duhamelSum_lt_of_corrected_cells
    {P : FrozenProfile} {D : FiniteRankData} {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b)
    {ι : Type*} [Finite ι] (cell : ι → Set (ℝ^2)) {Ω : Set (ℝ^2)}
    (cover : Ω ⊆ (⋃ i, cell i) ∪ {x | 0 ≤ x 1 ∧ (b.support < |x 0| ∨ b.support < x 1)})
    {a : D.Mode → ℝ → ℝ} {C : D.Mode → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m) (j : Fin 3)
    (raw : ι → D.Mode → ℝ≥0∞) (amp : D.Mode → ℝ≥0∞) (corr : ι → ℝ≥0∞)
    (hr : ∀ i m, ∀ x ∈ cell i, ∫⁻ s in Ioi 0, ENNReal.ofReal
      |if s < D.stoppingTime m then (D.raw m s).component j x else 0| ≤ raw i m)
    (ha' : ∀ m, ∫⁻ s in Ioi 0, ENNReal.ofReal |D.amplitude m s j| ≤ amp m)
    (hc : ∀ i, ∀ x ∈ cell i, ENNReal.ofReal |(secondCorrection (fun _ ↦ 1)).component j x| ≤ corr i)
    {K : ℝ≥0∞} (hK : 0 < K)
    (hrow : ∀ i, ∑ m, ENNReal.ofReal (C m) * (raw i m + amp m * corr i) < K) :
    supNormOn Ω ((D.duhamelSum a t).component j) < K := by
  apply D.supNormOn_duhamelSum_lt_of_mode_cells hs cell cover ht ha j
    (fun i m ↦ raw i m + amp m * corr i) _ hK hrow
  intro i m x hi
  exact (D.lintegral_solution_le_raw_add_amplitude hs m j x).trans
    (add_le_add (hr i m x hi) (mul_le_mul' (ha' m) (hc i x hi)))

open PDE.Analysis in
/-- For one time and history, strict pointwise control on the closed support box (including
the wall) implies strict control of the open-domain supremum by compactness. -/
theorem FiniteRankData.supNormOn_duhamelSum_lt_of_closed_box
    {P : FrozenProfile} {D : FiniteRankData} {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b)
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) {K : ℝ≥0∞} (hK : 0 < K) :
    let box := coordinateRectangle (-b.support) b.support 0 b.support
    let f := (D.duhamelSum a t).component j
    ContinuousOn f box → (∀ y ∈ box, ‖f y‖ₑ < K) → supNormOn upperHalfPlane f < K := by
  intro box f hcont hpoint
  have outside {x : ℝ^2} (hx : x ∈ upperHalfPlane) (ho : x ∉ box) : f x = 0 := by
    apply FiniteRankData.duhamelSum_component_eq_zero (a := a) hs.support.2 ht j (le_of_lt hx)
    by_contra! hin
    exact ho ⟨abs_le.mp hin.1, le_of_lt hx, hin.2⟩
  by_cases hn : box.Nonempty
  · obtain ⟨y, hy, hmax⟩ := (isCompact_coordinateRectangle ..).exists_isMaxOn hn hcont.eNorm
    refine lt_of_le_of_lt (b := ‖f y‖ₑ) (iSup₂_le fun x hx ↦ ?_) (hpoint y hy)
    by_cases hi : x ∈ box
    · exact hmax hi
    · rw [outside hx hi]; simp
  · refine lt_of_le_of_lt (b := 0) (iSup₂_le fun x hx ↦ ?_) hK
    rw [outside hx (fun hi ↦ hn ⟨x, hi⟩)]; simp

open PDE.Analysis Filter
open scoped Topology Interval

/-- At fixed finite time the order-zero envelope is continuous on each compact spatial set:
the separated time coefficients and spatial fields give a common integrable majorant. -/
theorem FiniteRankData.SeparatedSolution.continuousOn_orderZero {P : FrozenProfile}
    {D : FiniteRankData} {b : SpaceTimeBudget D} (R : D.SeparatedSolution)
    (hs : SpaceTimeSpec P D b) {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) (c : D.Mode → ℝ)
    {K : Set (ℝ^2)} (hK : IsCompact K) : ContinuousOn (fun x ↦
      ∑ m, c m * ∫ s in 0..t, |(D.solution m s).component j x|) K := by
  apply continuousOn_finsetSum
  intro m _
  apply continuousOn_const.mul
  rw [continuousOn_iff_continuous_domRestrict]
  choose M hM using fun k ↦ R.bounded_coeff m k t
  choose G hG using fun k ↦ hK.exists_bound_of_continuousOn
    (R.differentiable_field m k j).continuous.continuousOn
  apply intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ ∑ k, M k * G k)
  · intro x
    rw [uIoc_of_le ht]
    exact ((hs.hasDerivWithJump m j x).intervalIntegrable ht).abs.aestronglyMeasurable
  · intro x
    apply ae_of_all
    intro s hst
    rw [uIoc_of_le ht] at hst
    have he := R.solution_eq m s
    simp only [he, PerturbationState.sum_component, Finset.sum_apply,
      PerturbationState.smul_component, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_abs]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul (hM k s ⟨hst.1.le, hst.2⟩) (by simpa using hG k x x.property)
      (abs_nonneg _) ((abs_nonneg _).trans (hM k s ⟨hst.1.le, hst.2⟩))
  · exact intervalIntegrable_const
  · apply ae_of_all
    intro s hst
    rw [uIoc_of_le ht] at hst
    exact ((hs.regular m s j hst.1.le).1.continuous.abs).comp continuous_subtypeVal

/-- Strict control of the history-independent envelope throughout the closed support box gives
one spatial margin for all capped histories of this component through the finite horizon. -/
theorem FiniteRankData.SeparatedSolution.exists_uniform_supNormOn_lt_of_orderZero
    {P : FrozenProfile} {D : FiniteRankData} {b : SpaceTimeBudget D} (R : D.SeparatedSolution)
    (hs : SpaceTimeSpec P D b) {t B : ℝ} (ht : 0 ≤ t) (hB : 0 < B) (j : Fin 3)
    {c : D.Mode → ℝ} (hc : ∀ m, 0 ≤ c m) :
    let K := coordinateRectangle (-b.support) b.support 0 b.support
    (∀ x ∈ K, ∑ m, c m * (∫ s in 0..t, |(D.solution m s).component j x|) < B) →
    ∃ M : ℝ, M < B ∧ ∀ u ∈ Icc 0 t, ∀ a : D.Mode → ℝ → ℝ, (∀ m, ∀ s ∈ Icc 0 u, |a m s| ≤ c m) →
      supNormOn upperHalfPlane ((D.duhamelSum a u).component j) ≤ ENNReal.ofReal M := by
  intro K hpoint
  have hout (a : D.Mode → ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u) {x : ℝ^2}
      (hx : x ∈ upperHalfPlane) (ho : x ∉ K) :
      (D.duhamelSum a u).component j x = 0 := by
    apply FiniteRankData.duhamelSum_component_eq_zero (a := a) hs.support.2 hu j hx.le
    by_contra! hin
    exact ho ⟨abs_le.mp hin.1, hx.le, hin.2⟩
  by_cases hne : K.Nonempty
  · obtain ⟨y, hy, hmax⟩ := (isCompact_coordinateRectangle ..).exists_isMaxOn hne
      (R.continuousOn_orderZero hs ht j c (isCompact_coordinateRectangle ..))
    obtain ⟨M, hlow, hhigh⟩ := exists_between (hpoint y hy)
    refine ⟨M, hhigh, fun u hu a ha ↦ iSup₂_le fun x hx ↦ ?_⟩
    by_cases hmem : x ∈ K
    · rw [Real.eNorm_eq_ofReal_abs]
      apply ENNReal.ofReal_le_ofReal
      apply le_of_lt
      apply (D.orderZero_lt_iff hs hu.1 hc j x).2 _ a ha
      apply lt_of_le_of_lt _ ((hmax hmem).trans_lt hlow)
      apply Finset.sum_le_sum
      intro m _
      apply mul_le_mul_of_nonneg_left _ (hc m)
      exact intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
        (ae_of_all _ fun _ ↦ abs_nonneg _) ((hs.hasDerivWithJump m j x).intervalIntegrable ht).abs
    · rw [hout a hu.1 hx hmem]; simp
  · refine ⟨0, hB, fun u hu a _ ↦ iSup₂_le fun x hx ↦ ?_⟩
    rw [hout a hu.1 hx (fun h ↦ hne ⟨x, h⟩)]; simp

end Boussinesq.BoundaryBlowup
