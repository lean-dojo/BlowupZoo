/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Analysis.Periodic.Uniqueness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A periodic H³ supremum bound

For a smooth field and a point of the unit cube, `‖f(x)‖² ≤ 8 · mixedEnergy f`, where
`mixedEnergy` is the sum of the box integrals of `‖∂_S f‖²` over the eight sets
`S ⊆ {0, 1, 2}` (`norm_sq_le_eight_mixedEnergy_on_cube`). The proof applies the
one-dimensional estimate `|g(x)|² ≤ 2(∫|g|² + ∫|g'|²)` on `[0, 1]` once per coordinate and reduces
an arbitrary point to the cube by periodicity. Since `mixedEnergy ≤ derivativeH3Energy`, this gives
`‖f(x)‖ ≤ √8 · derivativeH3Norm f` (`norm_le_sqrt_eight_derivativeH3Norm`), used to turn the
unbounded speed of Corollary 10.6 into an unbounded H³ norm.

## Main definitions

* `mixedEnergy`: the sum of the box integrals of `‖∂_S f‖²` over `S ⊆ {0, 1, 2}`.
* `derivativeH3Norm`: the periodic `H³` norm built from the cube integrals of derivatives.

## Main results

* `norm_sq_le_eight_mixedEnergy_on_cube`: `‖f(x)‖² ≤ 8 · mixedEnergy f` on the cube.
* `norm_le_sqrt_eight_derivativeH3Norm`: `‖f(x)‖ ≤ √8 · derivativeH3Norm f` everywhere.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics
  140, Academic Press, New York, 2003, [Zbl 1098.46001](https://zbmath.org/?q=an:1098.46001).
  The Sobolev imbedding theorem.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology InnerProductSpace Interval

namespace NavierStokes.PeriodicSobolev

open ProblemStatement PeriodicIntegration PDE

/-- The point `x` with its `i`-th coordinate replaced by `s`. -/
def replaceCoord (i : Fin 3) (x : ℝ^3) (s : ℝ) : ℝ^3 :=
  x + (s - x i) • coordinateVector i

/-- Coordinates of `replaceCoord i x s`. -/
@[simp] private theorem replaceCoord_apply (i j : Fin 3) (x : ℝ^3) (s : ℝ) :
    replaceCoord i x s j = if j = i then s else x j := by
  by_cases h : j = i
  · subst j
    simp [replaceCoord, coordinateVector]
  · simp [replaceCoord, coordinateVector, h]

/-- Replacing a coordinate by its own value changes nothing. -/
@[simp] private theorem replaceCoord_self (i : Fin 3) (x : ℝ^3) :
    replaceCoord i x (x i) = x := by simp [replaceCoord]

/-- `replaceCoord i` is jointly continuous. -/
private theorem continuous_replaceCoord (i : Fin 3) :
    Continuous (fun z : ℝ^3 × ℝ ↦ replaceCoord i z.1 z.2) :=
  continuous_fst.add ((continuous_snd.sub
    ((EuclideanSpace.proj i).continuous.comp continuous_fst)).smul continuous_const)

/-- `s ↦ replaceCoord i x s` has derivative `eᵢ`. -/
private theorem hasDerivAt_replaceCoord (i : Fin 3) (x : ℝ^3) (s : ℝ) :
    HasDerivAt (replaceCoord i x) (coordinateVector i) s := by
  convert! (hasDerivAt_const s x).add
    (((hasDerivAt_id s).sub_const (x i)).smul_const (coordinateVector i)) using 1
  simp []

/-- Unit interval averaging after replacing one coordinate. -/
def average (i : Fin 3) (h : ℝ^3 → ℝ) (x : ℝ^3) : ℝ :=
  ∫ s in Icc (0 : ℝ) 1, h (replaceCoord i x s)

/-- The average over `[0, 1]` as an interval integral. -/
private theorem average_eq_interval (i : Fin 3) (h : ℝ^3 → ℝ) (x : ℝ^3) :
    average i h x = ∫ s in (0 : ℝ)..1, h (replaceCoord i x s) := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact (setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))).symm

/-- Averaging a continuous field in one coordinate gives a continuous field. -/
private theorem continuous_average {h : ℝ^3 → ℝ} (hh : Continuous h) (i : Fin 3) :
    Continuous (average i h) :=
  continuous_parametric_integral_of_continuous
    (f := fun x s ↦ h (replaceCoord i x s)) (hh.comp (continuous_replaceCoord i)) isCompact_Icc

/-- Averages are monotone for fields compared along the coordinate segment. -/
private theorem average_mono_on_curve {h k : ℝ^3 → ℝ} (hh : Continuous h) (hk : Continuous k)
    (i : Fin 3) (x : ℝ^3)
    (hle : ∀ s ∈ Icc (0 : ℝ) 1, h (replaceCoord i x s) ≤ k (replaceCoord i x s)) :
    average i h x ≤ average i k x := by
  have hc : Continuous (replaceCoord i x) :=
    (continuous_replaceCoord i).comp (continuous_const.prodMk continuous_id)
  exact setIntegral_mono_on (hh.comp hc).integrableOn_Icc (hk.comp hc).integrableOn_Icc
    measurableSet_Icc hle

/-- Averaging is additive on continuous fields. -/
private theorem average_add {h k : ℝ^3 → ℝ} (hh : Continuous h) (hk : Continuous k)
    (i : Fin 3) (x : ℝ^3) :
    average i (fun y ↦ h y + k y) x = average i h x + average i k x := by
  have hc : Continuous (replaceCoord i x) :=
    (continuous_replaceCoord i).comp (continuous_const.prodMk continuous_id)
  exact integral_add (hh.comp hc).integrableOn_Icc (hk.comp hc).integrableOn_Icc

/-- Averaging is homogeneous. -/
private theorem average_const_mul (a : ℝ) (h : ℝ^3 → ℝ) (i : Fin 3) (x : ℝ^3) :
    average i (fun y ↦ a * h y) x = a * average i h x := integral_const_mul _ _

/-- One-dimensional estimate on `[0, 1]`: `f(x) ≤ ∫ f + ∫ h` when `|f'| ≤ h`. -/
private theorem scalar_le_average_add_average_bound
    {f f' h : ℝ → ℝ} (hf : Continuous f) (hf' : Continuous f') (hh : Continuous h)
    (hd : ∀ s, HasDerivAt f (f' s) s) (hb : ∀ s, |f' s| ≤ h s)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    f x ≤ (∫ s in (0 : ℝ)..1, f s) + ∫ s in (0 : ℝ)..1, h s := by
  have hdiff (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : f x - f y ≤ ∫ s in (0 : ℝ)..1, h s := by
    have hI : Ι y x ⊆ Ioc 0 1 := fun s hs ↦
      ⟨(le_min hy.1 hx.1).trans_lt hs.1, hs.2.trans (max_le hy.2 hx.2)⟩
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      (hf'.intervalIntegrable _ _), intervalIntegral.integral_of_le zero_le_one]
    exact (le_abs_self _).trans <| intervalIntegral.norm_integral_le_integral_norm_uIoc.trans <|
      (setIntegral_mono_on hf'.norm.integrableOn_uIoc hh.integrableOn_uIoc measurableSet_uIoc
        fun s _ ↦ hb s).trans <| setIntegral_mono_set hh.integrableOn_Ioc
        (ae_of_all _ fun s ↦ (abs_nonneg _).trans (hb s)) hI.eventuallySubset
  have havg := intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ f x) volume 0 1)
    ((hf.fun_add continuous_const).intervalIntegrable _ _ :
      IntervalIntegrable (fun y ↦ f y + ∫ s in (0 : ℝ)..1, h s) volume 0 1)
    (fun y hy ↦ by linarith [hdiff y hy])
  simpa [intervalIntegral.integral_add (hf.intervalIntegrable _ _) intervalIntegrable_const]
    using havg

/-- One-dimensional estimate on `[0, 1]`: `‖f(x)‖² ≤ 2(∫ ‖f‖² + ∫ ‖f'‖²)`. -/
private theorem curve_energy_bound {f f' : ℝ → ℝ^3}
    (hf : Continuous f) (hf' : Continuous f')
    (hd : ∀ s, HasDerivAt f (f' s) s) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖f x‖ ^ 2 ≤ 2 * ((∫ s in (0 : ℝ)..1, ‖f s‖ ^ 2) +
      ∫ s in (0 : ℝ)..1, ‖f' s‖ ^ 2) := by
  have hcross (s : ℝ) : |2 * ⟪f s, f' s⟫_ℝ| ≤ ‖f s‖ ^ 2 + ‖f' s‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hinner := abs_real_inner_le_norm (f s) (f' s)
    nlinarith [sq_nonneg (‖f s‖ - ‖f' s‖)]
  have hh := scalar_le_average_add_average_bound (hf.norm.fun_pow 2)
    (continuous_const.mul (hf.inner hf')) ((hf.norm.fun_pow 2).fun_add (hf'.norm.fun_pow 2))
    (fun s ↦ (hd s).norm_sq) hcross hx
  rw [intervalIntegral.integral_add ((hf.norm.fun_pow 2).intervalIntegrable _ _)
    ((hf'.norm.fun_pow 2).intervalIntegrable _ _)] at hh
  have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
    (fun s ↦ sq_nonneg ‖f' s‖)
  linarith

/-- The pointwise square norm `x ↦ ‖f(x)‖²`. -/
def sqField (f : ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ := ‖f x‖ ^ 2

/-- The square norm of a continuous field is continuous. -/
private theorem continuous_sqField {f : ℝ^3 → ℝ^3} (hf : Continuous f) : Continuous (sqField f) :=
  hf.norm.fun_pow 2

/-- The one-dimensional estimate in coordinate `i`, at a point with `xᵢ ∈ [0, 1]`. -/
private theorem line_energy_bound {f : ℝ^3 → ℝ^3} (hf : ContDiff ℝ ∞ f)
    (i : Fin 3) (x : ℝ^3) (hx : x i ∈ Icc (0 : ℝ) 1) :
    sqField f x ≤ 2 * (average i (sqField f) x + average i (sqField (∂[i] f)) x) := by
  have hc : Continuous (replaceCoord i x) :=
    (continuous_replaceCoord i).comp (continuous_const.prodMk continuous_id)
  have hd : ∀ s, HasDerivAt (fun r ↦ f (replaceCoord i x r))
      (∂[i] f (replaceCoord i x s)) s := by
    intro s
    exact (hf.differentiable (by simp) (replaceCoord i x s)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_replaceCoord i x s)
  have h := curve_energy_bound (hf.continuous.comp hc)
    ((contDiff_top_partialDeriv hf).continuous.comp hc) hd hx
  rw [average_eq_interval, average_eq_interval]
  simpa only [Function.comp_apply, replaceCoord_self, sqField,
      partialDeriv_eq_fderiv_coordinateVector] using h

/-- The one-dimensional estimate in coordinate `j`, applied after averaging in coordinate `i`. -/
private theorem averaged_line_energy_bound {f : ℝ^3 → ℝ^3} (hf : ContDiff ℝ ∞ f)
    (i j : Fin 3) (hji : j ≠ i) (x : ℝ^3) (hx : x j ∈ Icc (0 : ℝ) 1) :
    average i (sqField f) x ≤ 2 *
      (average i (average j (sqField f)) x +
        average i (average j (sqField (∂[j] f))) x) := by
  have hc := continuous_sqField hf.continuous
  have hcd := continuous_sqField (contDiff_top_partialDeriv (i := j) hf).continuous
  have ha := continuous_average hc j
  have hb := continuous_average hcd j
  have hm := average_mono_on_curve hc (continuous_const.fun_mul (ha.fun_add hb)) i x
    (fun s _ ↦ line_energy_bound hf j (replaceCoord i x s)
      (by simpa only [replaceCoord_apply, ite_eq_right hji] using hx))
  rw [average_const_mul, average_add ha hb] at hm
  exact hm

/-- The one-dimensional estimate in coordinate `k`, applied after averaging in `i` and `j`. -/
private theorem twice_averaged_line_energy_bound {f : ℝ^3 → ℝ^3} (hf : ContDiff ℝ ∞ f)
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (x : ℝ^3) (hx : x k ∈ Icc (0 : ℝ) 1) :
    average i (average j (sqField f)) x ≤ 2 *
      (average i (average j (average k (sqField f))) x +
        average i (average j (average k (sqField (∂[k] f)))) x) := by
  have hc := continuous_sqField hf.continuous
  have hcd := continuous_sqField (contDiff_top_partialDeriv (i := k) hf).continuous
  have ha := continuous_average (continuous_average hc k) j
  have hb := continuous_average (continuous_average hcd k) j
  have hm := average_mono_on_curve (continuous_average hc j)
    (continuous_const.fun_mul (ha.fun_add hb)) i x
    (fun s _ ↦ averaged_line_energy_bound hf j k hkj (replaceCoord i x s)
      (by simpa only [replaceCoord_apply, ite_eq_right hki] using hx))
  rw [average_const_mul, average_add ha hb] at hm
  exact hm

/-- The point with coordinates `(a, b, c)`. -/
def cubePoint (a b c : ℝ) : ℝ^3 := toSpace ![a, b, c]

/-- An explicit iterated product Lebesgue integral on the unit cube. -/
def boxIntegral (h : ℝ^3 → ℝ) : ℝ :=
  ∫ a in Icc (0 : ℝ) 1, ∫ b in Icc (0 : ℝ) 1, ∫ c in Icc (0 : ℝ) 1,
    h (cubePoint a b c)

/-- Averaging in all three coordinates gives the box integral. -/
private theorem averages_eq_boxIntegral (h : ℝ^3 → ℝ) (x : ℝ^3) :
    average 0 (average 1 (average 2 h)) x = boxIntegral h := by
  unfold average boxIntegral
  apply integral_congr_ae
  filter_upwards with a
  apply integral_congr_ae
  filter_upwards with b
  apply integral_congr_ae
  filter_upwards with c
  congr 1
  ext i
  fin_cases i <;> simp [cubePoint]

/-- The eight mixed derivatives with each coordinate used at most once.
Every derivative here has total order at most three. -/
def mixedEnergy (f : ℝ^3 → ℝ^3) : ℝ :=
  boxIntegral (sqField f) +
  boxIntegral (sqField (∂[0] f)) +
  boxIntegral (sqField (∂[1] f)) +
  boxIntegral (sqField (∂[2] f)) +
  boxIntegral (sqField (∂[1] ∂[0] f)) +
  boxIntegral (sqField (∂[2] ∂[0] f)) +
  boxIntegral (sqField (∂[2] ∂[1] f)) +
  boxIntegral (sqField (∂[2] ∂[1] ∂[0] f))

/-- Three successive coordinate FTC estimates. No periodicity is needed for
the estimate at a point already in the closed unit cube. -/
theorem norm_sq_le_eight_mixedEnergy_on_cube {f : ℝ^3 → ℝ^3}
    (hf : ContDiff ℝ ∞ f) (x : ℝ^3) (hx : ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1) :
    ‖f x‖ ^ 2 ≤ 8 * mixedEnergy f := by
  have hd0 : ContDiff ℝ ∞ (∂[0] f) := contDiff_top_partialDeriv hf
  have hd1 : ContDiff ℝ ∞ (∂[1] f) := contDiff_top_partialDeriv hf
  have hd10 : ContDiff ℝ ∞ (∂[1] ∂[0] f) := contDiff_top_partialDeriv hd0
  have h0 := line_energy_bound hf 0 x (hx 0)
  have h1 := averaged_line_energy_bound hf 0 1 (by decide) x (hx 1)
  have h10 := averaged_line_energy_bound hd0 0 1 (by decide) x (hx 1)
  have h2 := twice_averaged_line_energy_bound hf 0 1 2 (by decide) (by decide) x (hx 2)
  have h20 := twice_averaged_line_energy_bound hd0 0 1 2 (by decide) (by decide) x (hx 2)
  have h21 := twice_averaged_line_energy_bound hd1 0 1 2 (by decide) (by decide) x (hx 2)
  have h210 := twice_averaged_line_energy_bound hd10 0 1 2 (by decide) (by decide) x (hx 2)
  simp only [averages_eq_boxIntegral] at h2 h20 h21 h210
  change sqField f x ≤ _
  unfold mixedEnergy
  linarith

/-- A derivative definition of the H³ energy. Every ordered coordinate
derivative of order two and three is included, as are the zeroth and all
first derivatives. The selected mixed derivatives have an extra copy;
these fixed positive multiplicities only change the choice of H³ norm. -/
def derivativeH3Energy (f : ℝ^3 → ℝ^3) : ℝ :=
  mixedEnergy f +
    (∑ i : Fin 3, ∑ j : Fin 3,
      boxIntegral (sqField (∂[i] ∂[j] f))) +
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      boxIntegral (sqField (∂[i] ∂[j] ∂[k] f)))

/-- The H³ norm, the square root of `derivativeH3Energy`. -/
def derivativeH3Norm (f : ℝ^3 → ℝ^3) : ℝ := Real.sqrt (derivativeH3Energy f)

/-- The H³ supremum bound `‖f(x)‖ ≤ √8 ‖f‖_{H³}` for smooth fields with unit periods: an
integer translation moves `x` into the cube, and the mixed energy is part of the H³ energy. -/
theorem norm_le_sqrt_eight_derivativeH3Norm {f : ℝ^3 → ℝ^3}
    (hf : ContDiff ℝ ∞ f) (hp : UnitPeriods f) (x : ℝ^3) :
    ‖f x‖ ≤ Real.sqrt 8 * derivativeH3Norm f := by
  obtain ⟨y, hy, hfy⟩ := PeriodicUniqueness.exists_cube_representative
    (fun i z ↦ hp z i) x
  have hbox (h : ℝ^3 → ℝ) (hh : ∀ x, 0 ≤ h x) : 0 ≤ boxIntegral h :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ hh _
  have h2 : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3,
      boxIntegral (sqField (∂[i] ∂[j] f)) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hbox _ fun _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      boxIntegral (sqField (∂[i] ∂[j] ∂[k] f)) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      hbox _ fun _ ↦ sq_nonneg _
  have h := norm_sq_le_eight_mixedEnergy_on_cube hf y hy
  rw [hfy] at h
  rw [derivativeH3Norm, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8),
    ← Real.sqrt_sq (norm_nonneg (f x))]
  refine Real.sqrt_le_sqrt (h.trans ?_)
  unfold derivativeH3Energy
  linarith

end NavierStokes.PeriodicSobolev
