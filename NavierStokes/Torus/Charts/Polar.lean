/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Radial.Pullback
public import Core.Geometry.EuclideanNotation

/-!
# Four polar charts of the plane

The cylindrical coordinates `(r, θ)` of the horizontal plane `(x₁, x₂)` have no global smooth
angle, so a compact annulus `a ≤ ‖x‖ ≤ b` is covered by four sectors `(rotate j x)₁ ≥ a/2`,
one for each quarter turn `offset j = jπ/2`. On the open set `(rotate j x)₁ > a/4` the chart
`chart a j` is the inverse of `polar (r, θ) = (r cos θ, r sin θ)`, with angle
`arctan(y/x) + offset j`; outside, it is extended to a globally smooth map by cutting off the
radius and the denominator with `RadialPullback.positiveRadius`. All jets of the four charts
are bounded on a fixed ball by one constant. Two valid charts give angles differing by a
multiple of `2π`, so every `2π`-periodic function of the angle, such as an integer harmonic,
has a chart-independent value.

## Main definitions

* `radius`, `polar`: the Euclidean radius and the Cartesian map of polar coordinates.
* `localChart`: the local inverse of `polar` centered at `offset j`.
* `PhysicalGraphBounds.annulus`, `sector`, `chartDomain`: the compact annulus, its four sectors
  and the open chart domains.
* `chart`: the globally smooth chart equal to `localChart j` on `chartDomain a j`.

## Main results

* `annulus_covered`: the four sectors cover the annulus.
* `chart_contDiff`, `polar_chart`, `chart_polar`: the charts are smooth inverses of `polar` on
  their domains.
* `chart_finiteJets_uniform`: one constant bounds the jets of the four charts on a ball.
* `chart_periodic_agree`: a `2π`-periodic function of the angle does not depend on the chart.
-/

public section

noncomputable section

namespace NavierStokes.PolarCharts

open Set Filter Function
open scoped ContDiff Topology BigOperators

/-- The four chart indices. -/
abbrev Index := Fin 4

/-- Rotation by `-offset j`, so that the `j`-th sector is centered on the positive `x`-axis. -/
noncomputable def rotate (j : Index) (p : Plane) : Plane :=
  ![(p.1, p.2), (p.2, -p.1), (-p.1, -p.2), (-p.2, p.1)] j

/-- Rotation by `offset j`, the inverse of `rotate j`. -/
noncomputable def unrotate (j : Index) (p : Plane) : Plane :=
  ![(p.1, p.2), (-p.2, p.1), (-p.1, -p.2), (p.2, -p.1)] j

/-- The chart center angle `jπ/2`. -/
noncomputable def offset (j : Index) : ℝ :=
  ![0, Real.pi / 2, Real.pi, Real.pi + Real.pi / 2] j

/-- Each rotation is smooth. -/
private theorem rotate_contDiff (j : Index) : ContDiff ℝ ∞ (rotate j) := by
  unfold rotate
  fin_cases j <;> dsimp <;> fun_prop

/-- The Euclidean radius `√(x² + y²)`. -/
noncomputable def radius (p : Plane) : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

/-- The radius is nonnegative. -/
theorem radius_nonneg (p : Plane) : 0 ≤ radius p := Real.sqrt_nonneg _

/-- `radius² = x² + y²`. -/
theorem radius_sq (p : Plane) : radius p ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The radius is continuous. -/
theorem radius_continuous : Continuous radius :=
  ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt

/-- The sup norm is at most the Euclidean radius. -/
theorem norm_le_radius (p : Plane) : ‖p‖ ≤ radius p :=
  max_le (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

/-- The Euclidean radius is at most twice the sup norm. -/
theorem radius_le_two_norm (p : Plane) : radius p ≤ 2 * ‖p‖ := by
  have hx : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by rw [sq_le_sq, abs_norm]; exact le_max_left _ _
  have hy : p.2 ^ 2 ≤ ‖p‖ ^ 2 := by rw [sq_le_sq, abs_norm]; exact le_max_right _ _
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

/-- Points with `x > 0` have positive radius. -/
theorem radius_pos_of_fst_pos {p : Plane} (hp : 0 < p.1) : 0 < radius p := by cas

/-- Rotations preserve the radius. -/
theorem radius_rotate (j : Index) (p : Plane) : radius (rotate j p) = radius p := by
  unfold radius
  congr 1
  fin_cases j <;> simp [rotate] <;> ring

/-- The Cartesian map `(r, θ) ↦ (r cos θ, r sin θ)`. -/
noncomputable def polar (q : Plane) : Plane :=
  (q.1 * Real.cos q.2, q.1 * Real.sin q.2)

/-- `polar` is smooth. -/
theorem polar_contDiff : ContDiff ℝ ∞ polar :=
  (contDiff_fst.mul contDiff_snd.cos).prodMk (contDiff_fst.mul contDiff_snd.sin)

/-- `radius (polar (r, θ)) = |r|`. -/
theorem radius_polar (r θ : ℝ) : radius (polar (r, θ)) = |r| := by
  have hs : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by cas
  simp only [radius, polar, hs, Real.sqrt_sq_eq_abs]

/-- Adding `offset j` to the angle is `unrotate j`. -/
private theorem polar_add_offset (j : Index) (r θ : ℝ) :
    polar (r, θ + offset j) = unrotate j (polar (r, θ)) := by
  fin_cases j <;> ext <;>
    simp [polar, offset, unrotate, Real.cos_add, Real.sin_add]

/-- The polar inverse `(radius, arctan(y/x))` on the half plane `x > 0`. -/
noncomputable def baseChart (p : Plane) : Plane :=
  (radius p, Real.arctan (p.2 / p.1))

/-- The local inverse of `polar`, with angle in `(offset j - π/2, offset j + π/2)`. -/
noncomputable def localChart (j : Index) (p : Plane) : Plane :=
  ((baseChart (rotate j p)).1, (baseChart (rotate j p)).2 + offset j)

/-- The explicit form of `localChart`: radius and `arctan + offset j`. -/
theorem localChart_apply (j : Index) (p : Plane) :
    localChart j p = (radius p,
      Real.arctan ((rotate j p).2 / (rotate j p).1) + offset j) := by
  simp only [localChart, baseChart, radius_rotate]

/-- `polar ∘ localChart j = id` where `(rotate j p)₁ > 0`. -/
theorem polar_localChart (j : Index) {p : Plane} (hp : 0 < (rotate j p).1) :
    polar (localChart j p) = p := by
  have hr := radius_pos_of_fst_pos hp
  have hs : Real.sqrt (1 + ((rotate j p).2 / (rotate j p).1) ^ 2) =
      radius (rotate j p) / (rotate j p).1 := by
    rw [show 1 + ((rotate j p).2 / (rotate j p).1) ^ 2 =
      ((rotate j p).1 ^ 2 + (rotate j p).2 ^ 2) / (rotate j p).1 ^ 2 by field_simp]
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, abs_of_pos hp]
    rfl
  have hb : polar (baseChart (rotate j p)) = rotate j p := by
    ext <;> simp only [polar, baseChart, Real.cos_arctan, Real.sin_arctan, hs] <;>
      field_simp [hp.ne', hr.ne']
  rw [localChart, polar_add_offset, Prod.eta, hb]
  fin_cases j <;> simp [rotate, unrotate]

/-- The compact annulus `a ≤ ‖p‖ ≤ b` in the product (sup) norm. -/
noncomputable def _root_.NavierStokes.PhysicalGraphBounds.annulus (a b : ℝ) : Set Plane :=
  Metric.closedBall 0 b ∩ {y | a ≤ ‖y‖}

/-- The compact sector `‖p‖ ≤ b`, `(rotate j p)₁ ≥ a/2`, inside the chart domain. -/
noncomputable def sector (a b : ℝ) (j : Index) : Set Plane :=
  Metric.closedBall 0 b ∩ {p | a / 2 ≤ (rotate j p).1}

/-- The open half plane `(rotate j p)₁ > a/4` where `chart a j` inverts `polar`. -/
noncomputable def chartDomain (a : ℝ) (j : Index) : Set Plane :=
  {p | a / 4 < (rotate j p).1}

/-- Chart domains are open. -/
theorem chartDomain_open (a : ℝ) (j : Index) : IsOpen (chartDomain a j) :=
  isOpen_lt continuous_const (rotate_contDiff j).continuous.fst

/-- Each sector lies in its chart domain. -/
theorem sector_subset_chartDomain {a b : ℝ} (ha : 0 < a) (j : Index) :
    sector a b j ⊆ chartDomain a j :=
  fun _ hp ↦ (by linarith : a / 4 < a / 2).trans_le hp.2

/-- If `‖p‖ ≥ a`, some rotation puts `p` in `x ≥ a`. -/
theorem exists_rotate_fst_ge {a : ℝ} {p : Plane} (hp : a ≤ ‖p‖) :
    ∃ j : Index, a ≤ (rotate j p).1 := by
  have hh : a ≤ |p.1| ∨ a ≤ |p.2| := by
    simpa only [Prod.norm_def, Real.norm_eq_abs, le_max_iff] using hp
  rcases hh with hx | hy
  · by_cases hp : 0 ≤ p.1
    · exact ⟨0, by simpa [rotate, abs_of_nonneg hp] using hx⟩
    · exact ⟨2, by simpa [rotate, abs_of_neg (lt_of_not_ge hp)] using hx⟩
  · by_cases hp : 0 ≤ p.2
    · exact ⟨1, by simpa [rotate, abs_of_nonneg hp] using hy⟩
    · exact ⟨3, by simpa [rotate, abs_of_neg (lt_of_not_ge hp)] using hy⟩

/-- The four sectors cover the annulus. -/
theorem annulus_covered {a b : ℝ} (ha : 0 < a) {p : Plane}
    (hp : p ∈ PhysicalGraphBounds.annulus a b) :
    ∃ j : Index, p ∈ sector a b j := by
  obtain ⟨j, hj⟩ := exists_rotate_fst_ge hp.2
  exact ⟨j, hp.1, (half_le_self ha.le).trans hj⟩

/-- A globally smooth extension of `baseChart`, equal to it where `p₁ > a/4`. -/
noncomputable def extendedBase (a : ℝ) (p : Plane) : Plane :=
  (Real.sqrt (RadialPullback.positiveRadius (a ^ 2 / 32) (p.1 ^ 2 + p.2 ^ 2)),
    Real.arctan (p.2 / RadialPullback.positiveRadius (a / 8) p.1))

/-- The `j`-th chart: a globally smooth map equal to `localChart j` on `chartDomain a j`. -/
noncomputable def chart (a : ℝ) (j : Index) (p : Plane) : Plane :=
  ((extendedBase a (rotate j p)).1, (extendedBase a (rotate j p)).2 + offset j)

/-- Each chart is smooth. -/
theorem chart_contDiff {a : ℝ} (ha : 0 < a) (j : Index) : ContDiff ℝ ∞ (chart a j) := by
  have hr : ContDiff ℝ ∞ (fun p : Plane ↦
      RadialPullback.positiveRadius (a ^ 2 / 32) (p.1 ^ 2 + p.2 ^ 2)) :=
    (RadialPullback.positiveRadius_contDiff _).comp
      ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))
  have hx : ContDiff ℝ ∞ (fun p : Plane ↦ RadialPullback.positiveRadius (a / 8) p.1) :=
    (RadialPullback.positiveRadius_contDiff _).comp contDiff_fst
  have he : ContDiff ℝ ∞ (extendedBase a) :=
    (hr.sqrt (fun p ↦ (RadialPullback.positiveRadius_pos (by positivity) _).ne')).prodMk
      ((contDiff_snd.div hx
        (fun p ↦ (RadialPullback.positiveRadius_pos (by positivity) _).ne')).arctan)
  exact ((he.comp (rotate_contDiff j)).fst).prodMk
    (((he.comp (rotate_contDiff j)).snd).add contDiff_const)

/-- On its domain, the chart is the local polar inverse. -/
theorem chart_eq_localChart {a : ℝ} (ha : 0 < a) (j : Index) {p : Plane}
    (hp : p ∈ chartDomain a j) : chart a j p = localChart j p := by
  have hp : a / 4 < (rotate j p).1 := hp
  have hx : 2 * (a / 8) ≤ (rotate j p).1 := by linarith
  have hr : 2 * (a ^ 2 / 32) ≤ (rotate j p).1 ^ 2 + (rotate j p).2 ^ 2 := by nlinarith
  simp only [chart, localChart, extendedBase, baseChart, radius,
    RadialPullback.positiveRadius_eq_self (by positivity : 0 < a ^ 2 / 32) hr,
    RadialPullback.positiveRadius_eq_self (by positivity : 0 < a / 8) hx]

/-- `polar ∘ chart a j = id` on the chart domain. -/
theorem polar_chart {a : ℝ} (ha : 0 < a) (j : Index) {p : Plane}
    (hp : p ∈ chartDomain a j) : polar (chart a j p) = p := by
  rw [chart_eq_localChart ha j hp]
  exact polar_localChart j ((div_pos ha four_pos).trans hp)

/-- `chart a j ∘ polar = id` on polar points of the chart domain with angle near `offset j`. -/
theorem chart_polar {a : ℝ} (ha : 0 < a) (j : Index) {r θ : ℝ}
    (hr : 0 < r) (hθ : θ - offset j ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hp : polar (r, θ) ∈ chartDomain a j) : chart a j (polar (r, θ)) = (r, θ) := by
  have hrot : rotate j (polar (r, θ)) = polar (r, θ - offset j) := by
    conv_lhs => arg 2; arg 1; arg 2; rw [show θ = (θ - offset j) + offset j by ring]
    rw [polar_add_offset]
    fin_cases j <;> simp [rotate, unrotate]
  have he : (r * Real.sin (θ - offset j)) / (r * Real.cos (θ - offset j)) =
      Real.tan (θ - offset j) := by cas
  rw [chart_eq_localChart ha j hp, localChart, hrot]
  ext
  · exact (radius_polar r _).trans (abs_of_pos hr)
  · simp only [baseChart, polar, he, Real.arctan_tan hθ.1 hθ.2]
    ring

/-- One constant `C ≥ 1` bounds all jets of order `≤ m` of the four charts on the ball of
radius `b`. -/
theorem chart_finiteJets_uniform {a : ℝ} (ha : 0 < a) (b : ℝ) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j : Index, ∀ k ≤ m, ∀ p ∈ Metric.closedBall (0 : Plane) b,
      ‖iteratedFDeriv ℝ k (chart a j) p‖ ≤ C := by
  have hbound (i : Index × Fin (m + 1)) : ∃ C : ℝ,
      ∀ p ∈ Metric.closedBall (0 : Plane) b,
        ‖iteratedFDeriv ℝ (i.2 : ℕ) (chart a i.1) p‖ ≤ C :=
    (isCompact_closedBall (0 : Plane) b).exists_bound_of_continuousOn
      (((chart_contDiff ha i.1).continuous_iteratedFDeriv
        (WithTop.coe_le_coe.mpr le_top)).continuousOn)
  choose B hB using hbound
  refine ⟨1 + ∑ i : Index × Fin (m + 1), |B i|, ?_, ?_⟩
  · have hs : 0 ≤ ∑ i : Index × Fin (m + 1), |B i| := Finset.sum_nonneg (fun i _ ↦ abs_nonneg _)
    linarith
  · intro j k hk p hp
    let i : Index × Fin (m + 1) := (j, ⟨k, by omega⟩)
    have hs : |B i| ≤ ∑ v : Index × Fin (m + 1), |B v| :=
      Finset.single_le_sum (fun v _ ↦ abs_nonneg (B v)) (Finset.mem_univ i)
    exact (hB i p hp).trans ((le_abs_self (B i)).trans (by linarith))

/-- Rotations are linear. -/
theorem rotate_smul (j : Index) (c : ℝ) (p : Plane) : rotate j (c • p) = c • rotate j p := by
  fin_cases j <;> ext <;> simp [rotate, mul_neg]

/-- The radius is positively homogeneous. -/
theorem radius_smul {c : ℝ} (hc : 0 < c) (p : Plane) : radius (c • p) = c * radius p := by
  simp only [radius, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (c * p.1) ^ 2 + (c * p.2) ^ 2 = c ^ 2 * (p.1 ^ 2 + p.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, abs_of_pos hc]

/-- Scaling by `c > 0` scales the radius and keeps the angle. -/
theorem localChart_smul (j : Index) {c : ℝ} (hc : 0 < c) (p : Plane) :
    localChart j (c • p) = (c * (localChart j p).1, (localChart j p).2) := by
  simp only [localChart_apply, radius_smul hc, rotate_smul, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, mul_div_mul_left _ _ hc.ne']

/-- A function `2π`-periodic in the angle has the same value in any two valid local charts,
e.g. an integer angular harmonic (but not the phase itself). -/
theorem localChart_periodic_agree {V : Type*} (f : Plane → V)
    (hf : ∀ r : ℝ, Periodic (fun θ ↦ f (r, θ)) (2 * Real.pi))
    (i j : Index) {p : Plane} (hi : 0 < (rotate i p).1) (hj : 0 < (rotate j p).1) :
    f (localChart i p) = f (localChart j p) := by
  have hr : radius p ≠ 0 := by
    rw [← radius_rotate i p]
    exact (radius_pos_of_fst_pos hi).ne'
  have hxi := congrArg Prod.fst (polar_localChart i hi)
  have hxj := congrArg Prod.fst (polar_localChart j hj)
  have hyi := congrArg Prod.snd (polar_localChart i hi)
  have hyj := congrArg Prod.snd (polar_localChart j hj)
  simp only [polar, localChart_apply] at hxi hxj hyi hyj
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (localChart i p).2 - (localChart j p).2 = 2 * Real.pi * n :=
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj
      (mul_left_cancel₀ hr (hxi.trans hxj.symm)) (mul_left_cancel₀ hr (hyi.trans hyj.symm)))
  have he : (localChart i p).2 = (localChart j p).2 + n * (2 * Real.pi) := by linarith
  have hv := (hf (radius p)).int_mul n (localChart j p).2
  rw [← he] at hv
  simpa only [localChart_apply] using hv

/-- Chart form of `localChart_periodic_agree`. -/
theorem chart_periodic_agree {V : Type*} {a : ℝ} (ha : 0 < a) (f : Plane → V)
    (hf : ∀ r : ℝ, Periodic (fun θ ↦ f (r, θ)) (2 * Real.pi))
    (i j : Index) {p : Plane} (hi : p ∈ chartDomain a i) (hj : p ∈ chartDomain a j) :
    f (chart a i p) = f (chart a j p) := by
  rw [chart_eq_localChart ha i hi, chart_eq_localChart ha j hj]
  exact localChart_periodic_agree f hf i j ((div_pos ha four_pos).trans hi)
    ((div_pos ha four_pos).trans hj)

end NavierStokes.PolarCharts
