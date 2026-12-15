module

public import BoussinesqBlowup.Boundary.Analysis.PolarStreamJet
import Mathlib.Tactic

/-!
# Curvature of the mixed polar Hessian

## Motivation
What pays for the angular spline curvature when a trigonometric coefficient changes sign?

## The idea
Differentiate the signed mixed Hessian twice before collecting the spline derivatives.
The coefficient of the second derivative fits one curvature charge already in the same bin.

## Main results
* `secondDerivative_mixedJet` (all): the five collected coefficients on an open interval.
* `mixedSecondCoeff_le_table` (all): the crossing coefficient fits the existing global cap.

## Relations
Uses `gradientFactor` from `PolarStreamJet`; the curvature enters the angular endpoint bound.

## What stays open
This is not a verification of the angular spline tables or of the final stability margin.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup.PolarStream

open Real Set

local notation "sc" => (fun angle : ℝ ↦ sin angle * cos angle)

local notation "dc" => (fun angle : ℝ ↦ cos angle ^ 2 - sin angle ^ 2)

private theorem sc_hasDerivAt (β : ℝ) : HasDerivAt sc (dc β) β := by
  convert (Real.hasDerivAt_sin β).mul (Real.hasDerivAt_cos β) using 1; ring

private theorem dc_hasDerivAt (β : ℝ) : HasDerivAt dc (-4 * sc β) β := by
  convert ((Real.hasDerivAt_cos β).mul (Real.hasDerivAt_cos β)).sub
    ((Real.hasDerivAt_sin β).mul (Real.hasDerivAt_sin β)) using 1
  · ext t; dsimp; ring
  · ring

/-- The mixed angular jet before taking its magnitude. -/
def mixedJet (m : ℝ) (f g h : ℝ → ℝ) (β : ℝ) : ℝ :=
  m * (m - 2) * sc β * f β + (m - 1) * dc β * g β - sc β * h β

/-- The second diagonal entry of the velocity matrix is exactly the signed mixed stream jet. -/
theorem gradientFactor_one_one (f : ℝ → ℝ) (α β : ℝ) : gradientFactor f α 1 1 β =
    mixedJet (2 + α) f (deriv f) (deriv (deriv f)) β := by
  simp [gradientFactor, velocityFactor, velocityFactorDeriv, mixedJet]
  ring

private def firstJet (m : ℝ) (f g h u : ℝ → ℝ) (β : ℝ) : ℝ :=
  let a := m * (m - 2)
  let b := m - 1
  a * dc β * f β + (a - 4 * b) * sc β * g β + (b - 1) * dc β * h β - sc β * u β

private theorem firstDerivative {m β : ℝ} {f g h u : ℝ → ℝ}
    (hf : HasDerivAt f (g β) β) (hg : HasDerivAt g (h β) β) (hh : HasDerivAt h (u β) β) :
    HasDerivAt (mixedJet m f g h) (firstJet m f g h u β) β := by
  convert ((((sc_hasDerivAt β).const_mul (m * (m - 2))).mul hf).add
    (((dc_hasDerivAt β).const_mul (m - 1)).mul hg)).sub ((sc_hasDerivAt β).mul hh) using 1
  all_goals first | rfl | (dsimp only [firstJet, mixedJet]; ring)

/-- After collection there is one, signed, coefficient for each order of angular derivative. -/
def mixedCurvature (m β f g h u v : ℝ) : ℝ :=
  let a := m * (m - 2)
  let b := m - 1
  (-4) * a * sc β * f + (2 * a - 4 * b) * dc β * g + (a - 8 * b + 4) * sc β * h +
    (b - 2) * dc β * u - sc β * v

/-- The second angular derivative of the signed Hessian entry on the open cell. -/
theorem secondDerivative_mixedJet {m β : ℝ} {f g h u v : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hβ : β ∈ I) (hf : ∀ x ∈ I, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ I, HasDerivAt g (h x) x) (hh : ∀ x ∈ I, HasDerivAt h (u x) x)
    (hu : HasDerivAt u (v β) β) : HasDerivAt (deriv (mixedJet m f g h))
    (mixedCurvature m β (f β) (g β) (h β) (u β) (v β)) β := by
  apply HasDerivAt.congr_of_eventuallyEq (f := firstJet m f g h u) _
    (Filter.eventually_of_mem (hI.mem_nhds hβ) fun x hx ↦
      (firstDerivative (hf x hx) (hg x hx) (hh x hx)).deriv)
  let a := m * (m - 2)
  let b := m - 1
  convert (((((dc_hasDerivAt β).const_mul a).mul (hf β hβ)).add
    (((sc_hasDerivAt β).const_mul (a - 4 * b)).mul (hg β hβ))).add
    (((dc_hasDerivAt β).const_mul (b - 1)).mul (hh β hβ))).sub ((sc_hasDerivAt β).mul hu) using 1
  all_goals first | rfl | (dsimp only [mixedCurvature, a, b]; ring)

/-- The complete coefficient of the second angular derivative of the spline costs at most
two, even across a zero of the cosine double angle. -/
theorem mixedSecondCoeff_le_trig {m : ℝ} (hlo : 1 ≤ m) (hhi : m ≤ 2) (β : ℝ) :
    |(m * (m - 2) - 8 * (m - 1) + 4) * sc β| ≤ |4 * sc β| := by
  rw [abs_mul _ (sc β), abs_mul (4 : ℝ) (sc β), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ 8 - m by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ 9 - m by linarith)]

/-- The global curvature charge of the mixed trigonometric coefficient is at most two. -/
theorem mixedSecondCoeff_le {m : ℝ} (hlo : 1 ≤ m) (hhi : m ≤ 2) (β : ℝ) :
    |(m * (m - 2) - 8 * (m - 1) + 4) * sc β| ≤ 2 := by
  apply (mixedSecondCoeff_le_trig hlo hhi β).trans
  have ht : |sin β * cos β| ≤ 1 / 2 := by
    apply abs_le.mpr
    constructor <;>
      nlinarith [Real.sin_sq_add_cos_sq β, sq_nonneg (sin β + cos β), sq_nonneg (sin β - cos β)]
  rw [abs_mul]
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  linarith

/-- A global mixed-trigonometric curvature cap pays for the collected second derivative
of the spline. No magnitude secant at a crossing is needed for that coefficient. -/
theorem mixedSecondCoeff_le_table {m M : ℝ} (hlo : 1 ≤ m) (hhi : m ≤ 2)
    (cap : ∀ t ∈ Set.Icc 0 (π / 2), |4 * (sin t * cos t)| ≤ M) (β : ℝ) :
    |(m * (m - 2) - 8 * (m - 1) + 4) * (sin β * cos β)| ≤ M := by
  apply (mixedSecondCoeff_le hlo hhi β).trans
  have atMiddle := cap (π / 4) ⟨by positivity, by linarith [pi_pos]⟩
  rw [sin_pi_div_four, cos_pi_div_four] at atMiddle
  have h : 4 * (√2 / 2 * (√2 / 2)) = 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simpa [h] using atMiddle

/-- The whole mixed curvature uses a single existing charge for the second spline derivative.
The other four orders keep their separate product-rule prices, on this same cell. -/
theorem mixedCurvature_le_receipt {m : ℝ} (hlo : 1 ≤ m) (hhi : m ≤ 2)
    (β f g h u v : ℝ) :
    let a := m * (m - 2)
    let b := m - 1
    |mixedCurvature m β f g h u v| ≤ |(-4) * a * sc β| * |f| +
      (|2 * a * dc β| + |4 * b * dc β|) * |g| + |4 * sc β| * |h| +
      (|b * dc β| + |2 * dc β|) * |u| + |sc β| * |v| := by
  let a := m * (m - 2)
  let b := m - 1
  have hfirst : |(2 * a - 4 * b) * dc β| ≤ |2 * a * dc β| + |4 * b * dc β| := by
    rw [sub_mul]; exact abs_sub _ _
  have hthird : |(b - 2) * dc β| ≤ |b * dc β| + |2 * dc β| := by
    rw [sub_mul]; exact abs_sub _ _
  dsimp only [mixedCurvature]
  apply (abs_sub _ _).trans
  apply add_le_add _ (abs_mul _ _).le
  apply (abs_add_le _ _).trans
  apply add_le_add _ ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hthird (abs_nonneg _)))
  apply (abs_add_le _ _).trans
  apply add_le_add _ ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right (mixedSecondCoeff_le_trig hlo hhi β) (abs_nonneg _)))
  exact (abs_add_le _ _).trans (add_le_add (abs_mul _ _).le ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right hfirst (abs_nonneg _))))

end Boussinesq.BoundaryBlowup.PolarStream
