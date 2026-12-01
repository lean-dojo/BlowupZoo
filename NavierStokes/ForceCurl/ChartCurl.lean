/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.StageOscillation
import NavierStokes.ForceCurl.GoodPoint

/-!
# The chart curl and the curl of the error that switches on a pulse

## Motivation

Questions `force` and `truncation` (Hou's second and fourth questions; thought experiments
`no-force`, `truncate-cycles`): is the curl of the force that is left after `J` correction
cycles different from zero near the singular point? The estimate behind the answer is
`NavierStokes.ForceCurl.exists_goodPoint_curl_oscillation_ge`: at a good point of the chart of
a large band `n`, the curl of the residual of stage `J` differs between two angles by at least
`exp (-C n²)`. This module asks what that curl is for the fields of one pulse: it defines the
curl on the chart, computes it for the error that switches on the pulse, and bounds it for the
fields that oscillate with the wave of the pulse. It is a module of definitions and lemmas for
`NavierStokes.ForceCurl.Chart`.

## The idea

A field on the lifted chart of a band is a function of a chart point and an angle, with three
cylindrical components. Its chart curl is the cylindrical curl in these variables: the radial
and the axial derivative are taken along the graph directions of the band, and the derivative
in the angle is divided by the chart radius.

The error that switches on the pulse of a label is `Re (E e^{iKΦ})`, with `E` the switch-on
coefficient, `K` the frequency and `Φ` the phase of the label. By the product rule its chart
curl at a point of the lifted strip is `Re ((curl E + i K nΦ × E) e^{iKΦ})`, with `nΦ` the
phase normal: the derivative of the fast phase gains the factor `K`. `E` and `nΦ` do not depend
on the angle, and `K Φ` at the angle `θ` is its value at the angle zero plus `kp θ`, with `kp`
the angular frequency of the label. So the coefficient `Z = curl E + i K nΦ × E` can be taken
at the angle zero, and the angle enters through the factor `e^{i kp θ}` only: the curl is
`Re (Z e^{i(K Φ + kp θ)})`, with `Φ` at the angle zero. The lower bound for `Z` in
`NavierStokes.ForceCurl.Chart` rests on a fact of linear algebra that is proved here: if
`ν · a = 0` for a real vector `ν` and a complex vector `a`, then the moduli of the components
`1` and `2` of `ν × a` have sum at least `‖ν‖ ‖a 0‖`.

In each of its three components, a carrier field of a label is the real part of a sum of
harmonics `c_j e^{ij(K Φ + kp θ)}` of the wave of the label, with coefficients `c_j` that depend
on the chart point only. Differentiating harmonic by harmonic bounds its chart curl by the
coefficients and their first derivatives. A first derivative of a coefficient is multiplied by
`dirNorm`, the sum of the norms of the two graph directions plus twice the inverse of the chart
radius. A coefficient is multiplied by `dirNorm + 3 |j| |K| ‖nΦ‖`: the derivative of the
harmonic `j` gains `|j| |K| ‖nΦ‖`. The graph directions cost a small power of the band scale
`Q_n = 2^(-n)`: `dirNorm · εₙ^(2/5)` is at most a constant times a power of the growth factor of
the strip, with `εₙ = Q_n^h` the small parameter of the band.

## Main results

The names are in the namespace `NavierStokes.ForceCurl`. The statements with the word
`construction` hold for the construction with any budget `B` and threshold `N0`, for every band
`n` and every label `l`. `K`, `Φ`, `kp` and `nΦ` are the frequency, the phase, the angular
frequency and the phase normal of the label, and `E` is its switch-on coefficient.

* **definition** `NavierStokes.ForceCurl.chartCurl`: the cylindrical curl of a real field on
  the lifted chart of band `n`, along the graph directions `radialDir`, `angularDir`, `axialDir`.
  Also `stageResidual` (the chart residual of the stage-`J` state), `dirNorm`, `slowCurl`,
  `mainCoefficient` (`curl E + i K nΦ × E` at angle zero) and `carrierField`.
* **general lemma** `NavierStokes.ForceCurl.norm_mul_norm_le_normalCross`: for every real
  vector `ν` and every complex vector `a` with `ν · a = 0`,
  `‖ν‖ ‖a 0‖ ≤ ‖(ν × a) 1‖ + ‖(ν × a) 2‖`.
* **general lemma** `NavierStokes.ForceCurl.norm_cylindricalCurl_field_le`: the cylindrical
  curl of a harmonic field. Let three families `c` of harmonic coefficients be smooth on an
  open set `U` of a real normed space, with harmonics in a finite set `s`, and let the phase
  `Φ` be smooth on `U`; the frequency `k` and the angular frequency `kp` are arbitrary. Take
  the cylindrical curl on the cylinder over `U` with a radius function `R`, the lifts of two
  direction fields `V_r`, `V_z` and the direction of the angle. At every point of the cylinder
  each component of the curl of the field of `c` has modulus at most the sum over the
  components and the harmonics `j ∈ s` of
  `(‖V_r‖ + ‖V_z‖) ‖D c‖ + (|R|⁻¹ + |j| (|k| |V_r · ∇Φ| + |R|⁻¹ |kp| + |k| |V_z · ∇Φ|)) ‖c‖`.
* **construction** `NavierStokes.ForceCurl.chartCurl_gaussianBlock_character`: at every point
  `(p, θ)` of the lifted strip, component `i` of the chart curl of the error that switches on
  the pulse of `l` (the Gaussian error of stage zero) is `Re (Z_i e^{i(K Φ(p) + kp θ)})`, with
  `Z = mainCoefficient l n p`. `Z` does not depend on the angle.
* **construction** `NavierStokes.ForceCurl.abs_chartCurl_field_le`: for every three families
  `c` of harmonic coefficients that are smooth on the strip, with harmonics in a finite set
  `s`, each component of the chart curl of `carrierField l n c` has, at every point `(p, θ)` of
  the lifted strip, modulus at most the sum over the components and the harmonics `j ∈ s` of
  `dirNorm ‖D c‖ + (dirNorm + 3 |j| |K| ‖nΦ‖) ‖c‖`.
* **construction** `NavierStokes.ForceCurl.exists_dirNorm_le`: there are `C ≥ 0` and `k`,
  depending on `B`, such that at every chart point `p` of the strip, in every band `n`,
  `dirNorm B n p · εₙ^(2/5) ≤ C growthₙ(p)ᵏ`.

## Relations

* Used here: the switch-on coefficient `NavierStokes.ForceCurl.switchOn` of
  `NavierStokes.ForceCurl.GoodPoint`, which does not depend on the angle (`switchOn_angle`) and
  is smooth at the points of the lifted strip (`switchOn_contDiffAt`);
  `NavierStokes.SelectedInitialization.gaussianBlock_represents`, by which the Gaussian error
  of stage zero is the real part of the switch-on coefficient times the carrier; the product
  rule `NavierStokes.CurlClassBounds.cylindricalCurl_vectorMode` for the curl of a coefficient
  times a carrier; the bound `NavierStokes.ResidualOscillation.norm_field_le` for a harmonic
  field; the class bounds of `NavierStokes.HarmonicMeanInteraction.slowGeometry` for the two
  graph directions and the inverse radius, in `exists_dirNorm_le`; the stage states
  `NavierStokes.StageOscillation.stage`, in the definition of `stageResidual` only.
* Inside the module: `chartCurl_gaussianBlock_character` follows from `chartCurl_gaussianBlock`
  (the same formula with the coefficient and the normal at the angle `θ`),
  `cylindricalCurl_shift` and `fullNormal_angle`. `abs_chartCurl_field_le` is
  `norm_cylindricalCurl_field_le` on the chart of the band, with the derivatives of the phase
  bounded by the phase normal.
* Used later: `NavierStokes.ForceCurl.Chart` uses `chartCurl_gaussianBlock_character` of this
  module in `NavierStokes.ForceCurl.exists_curl_sub_ge`, `norm_mul_norm_le_normalCross` in
  `NavierStokes.ForceCurl.exists_mainCoefficient_ge`, `abs_chartCurl_field_le` in
  `NavierStokes.ForceCurl.exists_chartCurl_field_le`, `norm_cylindricalCurl_le` in
  `NavierStokes.ForceCurl.exists_slowCurl_le`, `exists_dirNorm_le` in
  `NavierStokes.ForceCurl.exists_goodPoint_curl_oscillation_ge`, and `realCurl_congr`,
  `realCurl_sub`, `realCurl_add` and `chartCurl_shift` in
  `NavierStokes.ForceCurl.chartCurl_stageResidual_sub`. It also uses the definitions and the
  differentiability lemmas of this module. `NavierStokes.ForceCurl.Physical` uses `chartCurl`
  and `stageResidual` in `NavierStokes.ForceCurl.chartCurl_point`, which reads the chart curl
  of the stage residual at the graph point of a space-time point, and the graph directions in
  `NavierStokes.ForceCurl.chartCurl_eq_realCurl`.

## What stays open

This module proves no lower bound. It gives the curl of the switch-on error as an exact formula
and bounds the curl of carrier fields from above. The lower bound for `mainCoefficient` and the
comparison with the other terms, at good points of large bands, are in
`NavierStokes.ForceCurl.Chart`. The constants `C` and `k` of `exists_dirNorm_le` exist and are
not computed.

## Implementation notes

Supporting lemmas:

* `realCurl_congr`, `realCurl_sub`, `realCurl_add`, `realCurl_re`: the cylindrical curl of a
  real field at a point depends on the germ of the field only; the curl of a sum or a
  difference of two fields whose components are differentiable at the point is the sum or the
  difference of the curls; the curl of the real part of a complex field with such components
  is the real part of the complex cylindrical curl.
* `norm_cylindricalCurl_le_sum`, `norm_cylindricalCurl_le`: each component of the complex
  cylindrical curl is bounded by the derivatives of the components along the three directions
  and the values of the components, and, for a field that is differentiable at the point, by
  its derivative and its value.
* `norm_field_differentiate_le`, `norm_field_angularDifferentiate_le`: bounds for the field of
  the coefficients differentiated along a direction and in the angle.
* `along_shift`, `chartCurl_shift`, `cylindricalCurl_shift`: the derivative along a direction
  field that does not see the angle, the chart curl and the complex cylindrical curl along the
  graph directions commute with a shift of the angle. `fullNormal_angle`: the phase normal
  does not depend on the angle.
* `radialDir_apply`, `axialDir_apply`, `dirNorm_eq`: the graph directions and `dirNorm` in
  terms of the context frame of the band. `dirNorm_nonneg`: `dirNorm` is not negative.
* `phase_differentiableAt`, `gaussianBlock_differentiableAt`, `field_differentiableAt`,
  `carrierField_differentiableAt`: differentiability at the points of the lifted strip.
* `dir_term_le` (private): the inequality between real numbers behind `exists_dirNorm_le`.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedInitialization (Index)

noncomputable section

namespace NavierStokes.ForceCurl

open Set Filter CorrectionState CorrectionStep CorrectionInitialization
open StageOscillation (stage)
open scoped Topology ContDiff BigOperators

open NavierStokes.PhysicalCurlCovariance (real_cylindricalCurl)
open NavierStokes.HarmonicFields (support_differentiate support_angularDifferentiate)
open NavierStokes.SelectedInitialization (slowNormal_component angularMode_from_normal)

/-! ## The cylindrical curl of a real field: general facts -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cylindrical curl at a point depends on the germ of the field at the point only. -/
theorem realCurl_congr (R : E → ℝ) (Vr Vθ Vz : E → E) {a b : E → Fin 3 → ℝ} {x : E}
    (h : a =ᶠ[𝓝 x] b) :
    PhysicalCurlCovariance.realCurl R Vr Vθ Vz a x =
      PhysicalCurlCovariance.realCurl R Vr Vθ Vz b x := by
  have hj (j : Fin 3) : (fun y ↦ a y j) =ᶠ[𝓝 x] fun y ↦ b y j :=
    h.mono fun y hy ↦ congrFun hy j
  have hd (V : E → E) (j : Fin 3) :
      HarmonicCalculus.along V (fun y ↦ a y j) x =
        HarmonicCalculus.along V (fun y ↦ b y j) x := by
    unfold HarmonicCalculus.along
    rw [(hj j).fderiv_eq]
  have hx : a x = b x := h.eq_of_nhds
  simp only [PhysicalCurlCovariance.realCurl, hd, hx]

/-- The cylindrical curl of a difference of two fields whose components are differentiable at
the point is the difference of the curls. -/
theorem realCurl_sub (R : E → ℝ) (Vr Vθ Vz : E → E) {a b : E → Fin 3 → ℝ} {x : E}
    (ha : ∀ i, DifferentiableAt ℝ (fun y ↦ a y i) x)
    (hb : ∀ i, DifferentiableAt ℝ (fun y ↦ b y i) x) (i : Fin 3) :
    PhysicalCurlCovariance.realCurl R Vr Vθ Vz (fun y j ↦ a y j - b y j) x i =
      PhysicalCurlCovariance.realCurl R Vr Vθ Vz a x i -
        PhysicalCurlCovariance.realCurl R Vr Vθ Vz b x i := by
  have hs (V : E → E) (j : Fin 3) :
      HarmonicCalculus.along V (fun y ↦ a y j - b y j) x =
        HarmonicCalculus.along V (fun y ↦ a y j) x -
          HarmonicCalculus.along V (fun y ↦ b y j) x :=
    CurlClassBounds.along_sub V (ha j) (hb j)
  fin_cases i <;> simp [PhysicalCurlCovariance.realCurl, hs] <;> ring

/-- The cylindrical curl of a sum of two fields whose components are differentiable at the
point is the sum of the curls. -/
theorem realCurl_add (R : E → ℝ) (Vr Vθ Vz : E → E) {a b : E → Fin 3 → ℝ} {x : E}
    (ha : ∀ i, DifferentiableAt ℝ (fun y ↦ a y i) x)
    (hb : ∀ i, DifferentiableAt ℝ (fun y ↦ b y i) x) (i : Fin 3) :
    PhysicalCurlCovariance.realCurl R Vr Vθ Vz (fun y j ↦ a y j + b y j) x i =
      PhysicalCurlCovariance.realCurl R Vr Vθ Vz a x i +
        PhysicalCurlCovariance.realCurl R Vr Vθ Vz b x i := by
  have hs (V : E → E) (j : Fin 3) :
      HarmonicCalculus.along V (fun y ↦ a y j + b y j) x =
        HarmonicCalculus.along V (fun y ↦ a y j) x +
          HarmonicCalculus.along V (fun y ↦ b y j) x :=
    HarmonicCalculus.along_add V (ha j) (hb j)
  fin_cases i <;> simp [PhysicalCurlCovariance.realCurl, hs] <;> ring

/-- The cylindrical curl of the real part of a complex field whose components are
differentiable at the point is the real part of the complex cylindrical curl. -/
theorem realCurl_re (R : E → ℝ) (Vr Vθ Vz : E → E) {a : E → HarmonicCalculus.ComplexVector}
    {x : E} (ha : ∀ i, DifferentiableAt ℝ (fun y ↦ a y i) x) (i : Fin 3) :
    PhysicalCurlCovariance.realCurl R Vr Vθ Vz (fun y j ↦ (a y j).re) x i =
      (CurlClassBounds.cylindricalCurl R Vr Vθ Vz a x i).re :=
  (real_cylindricalCurl R Vr Vθ Vz ha i).symm

/-- Each component of the complex cylindrical curl is bounded by the sum, over the components
`j` of the field, of the norms of the derivatives of `a j` along `V_r` and `V_z` and of
`|R|⁻¹` times the norms of `a j` and of its derivative along `V_θ`. -/
theorem norm_cylindricalCurl_le_sum (R : E → ℝ) (Vr Vθ Vz : E → E)
    (a : E → HarmonicCalculus.ComplexVector) (x : E) (i : Fin 3) :
    ‖CurlClassBounds.cylindricalCurl R Vr Vθ Vz a x i‖ ≤ ∑ j : Fin 3,
      (‖HarmonicCalculus.along Vr (fun y ↦ a y j) x‖ +
        ‖HarmonicCalculus.along Vz (fun y ↦ a y j) x‖ + |R x|⁻¹ * ‖a x j‖ +
        |R x|⁻¹ * ‖HarmonicCalculus.along Vθ (fun y ↦ a y j) x‖) := by
  have hR : 0 ≤ |R x|⁻¹ := inv_nonneg.2 (abs_nonneg _)
  have hinv : ‖((R x)⁻¹ : ℝ)‖ = |R x|⁻¹ := by rw [Real.norm_eq_abs, abs_inv]
  have n1 (j : Fin 3) := norm_nonneg (HarmonicCalculus.along Vr (fun y ↦ a y j) x)
  have n2 (j : Fin 3) := norm_nonneg (HarmonicCalculus.along Vz (fun y ↦ a y j) x)
  have n3 (j : Fin 3) := mul_nonneg hR (norm_nonneg (a x j))
  have n4 (j : Fin 3) :=
    mul_nonneg hR (norm_nonneg (HarmonicCalculus.along Vθ (fun y ↦ a y j) x))
  rw [Fin.sum_univ_three]
  fin_cases i
  · change ‖(R x)⁻¹ • HarmonicCalculus.along Vθ (fun y ↦ a y 2) x -
      HarmonicCalculus.along Vz (fun y ↦ a y 1) x‖ ≤ _
    have h1 := norm_sub_le ((R x)⁻¹ • HarmonicCalculus.along Vθ (fun y ↦ a y 2) x)
      (HarmonicCalculus.along Vz (fun y ↦ a y 1) x)
    rw [norm_smul, hinv] at h1
    linarith [n1 0, n1 1, n1 2, n2 0, n2 1, n2 2, n3 0, n3 1, n3 2, n4 0, n4 1, n4 2]
  · change ‖HarmonicCalculus.along Vz (fun y ↦ a y 0) x -
      HarmonicCalculus.along Vr (fun y ↦ a y 2) x‖ ≤ _
    have h1 := norm_sub_le (HarmonicCalculus.along Vz (fun y ↦ a y 0) x)
      (HarmonicCalculus.along Vr (fun y ↦ a y 2) x)
    linarith [n1 0, n1 1, n1 2, n2 0, n2 1, n2 2, n3 0, n3 1, n3 2, n4 0, n4 1, n4 2]
  · change ‖HarmonicCalculus.along Vr (fun y ↦ a y 1) x + (R x)⁻¹ • a x 1 -
      (R x)⁻¹ • HarmonicCalculus.along Vθ (fun y ↦ a y 0) x‖ ≤ _
    have h1 := norm_sub_le (HarmonicCalculus.along Vr (fun y ↦ a y 1) x + (R x)⁻¹ • a x 1)
      ((R x)⁻¹ • HarmonicCalculus.along Vθ (fun y ↦ a y 0) x)
    have h2 := norm_add_le (HarmonicCalculus.along Vr (fun y ↦ a y 1) x) ((R x)⁻¹ • a x 1)
    rw [norm_smul, hinv] at h1 h2
    linarith [n1 0, n1 1, n1 2, n2 0, n2 1, n2 2, n3 0, n3 1, n3 2, n4 0, n4 1, n4 2]

/-- Each component of the complex cylindrical curl of a field that is differentiable at the
point is bounded by the derivative and the value of the field:
`3 ((‖V_r‖ + ‖V_z‖ + ‖V_θ‖ / |R|) ‖D a‖ + ‖a‖ / |R|)`. -/
theorem norm_cylindricalCurl_le (R : E → ℝ) (Vr Vθ Vz : E → E)
    {a : E → HarmonicCalculus.ComplexVector} {x : E} (ha : DifferentiableAt ℝ a x) (i : Fin 3) :
    ‖CurlClassBounds.cylindricalCurl R Vr Vθ Vz a x i‖ ≤
      3 * ((‖Vr x‖ + ‖Vz x‖ + |R x|⁻¹ * ‖Vθ x‖) * ‖fderiv ℝ a x‖ + |R x|⁻¹ * ‖a x‖) := by
  have hal (V : E → E) (j : Fin 3) :
      ‖HarmonicCalculus.along V (fun y ↦ a y j) x‖ ≤ ‖V x‖ * ‖fderiv ℝ a x‖ := by
    have hd : HasFDerivAt (fun y ↦ a y j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).comp (fderiv ℝ a x)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).hasFDerivAt.comp x
        ha.hasFDerivAt
    unfold HarmonicCalculus.along
    rw [hd.fderiv]
    calc ‖(fderiv ℝ a x (V x)) j‖ ≤ ‖fderiv ℝ a x (V x)‖ := norm_le_pi_norm _ j
      _ ≤ ‖fderiv ℝ a x‖ * ‖V x‖ := (fderiv ℝ a x).le_opNorm _
      _ = ‖V x‖ * ‖fderiv ℝ a x‖ := mul_comm _ _
  have hR : 0 ≤ |R x|⁻¹ := inv_nonneg.2 (abs_nonneg _)
  have hj (j : Fin 3) := add_le_add (add_le_add (add_le_add (hal Vr j) (hal Vz j))
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (a x) j) hR))
    (mul_le_mul_of_nonneg_left (hal Vθ j) hR)
  have h := norm_cylindricalCurl_le_sum R Vr Vθ Vz a x i
  rw [Fin.sum_univ_three] at h
  linarith [hj 0, hj 1, hj 2]

end General

/-- **A tangent vector is seen by the cross product with the normal.** For a real vector `ν`
and a complex vector `a` with `ν · a = 0`, `‖ν‖ ‖a 0‖ ≤ ‖(ν × a) 1‖ + ‖(ν × a) 2‖`. -/
theorem norm_mul_norm_le_normalCross (ν : ℝ^3) (a : HarmonicCalculus.ComplexVector)
    (h : HarmonicCalculus.normalDot ν a = 0) :
    ‖ν‖ * ‖a 0‖ ≤
      ‖CurlClassBounds.normalCross ν a 1‖ + ‖CurlClassBounds.normalCross ν a 2‖ := by
  have hsq : ‖ν‖ ^ 2 = ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have h1 : CurlClassBounds.normalCross ν a 1 = (ν 2 : ℂ) * a 0 - (ν 0 : ℂ) * a 2 := by
    simp [CurlClassBounds.normalCross, CurlClassBounds.complexCrossLinear]
  have h2 : CurlClassBounds.normalCross ν a 2 = (ν 0 : ℂ) * a 1 - (ν 1 : ℂ) * a 0 := by
    simp [CurlClassBounds.normalCross, CurlClassBounds.complexCrossLinear]
  have hdot : (ν 0 : ℂ) * a 0 + (ν 1 : ℂ) * a 1 + (ν 2 : ℂ) * a 2 = 0 := h
  have hid : (ν 1 : ℂ) * CurlClassBounds.normalCross ν a 2 -
      (ν 2 : ℂ) * CurlClassBounds.normalCross ν a 1 = -(((‖ν‖ ^ 2 : ℝ) : ℂ) * a 0) := by
    rw [h1, h2, hsq]
    push_cast
    linear_combination (ν 0 : ℂ) * hdot
  have hn := congrArg norm hid
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hn
  have h3 := norm_sub_le ((ν 1 : ℂ) * CurlClassBounds.normalCross ν a 2)
    ((ν 2 : ℂ) * CurlClassBounds.normalCross ν a 1)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hn] at h3
  have hν1 : ‖ν 1‖ ≤ ‖ν‖ := PiLp.norm_apply_le ν 1
  have hν2 : ‖ν 2‖ ≤ ‖ν‖ := PiLp.norm_apply_le ν 2
  have hc1 := norm_nonneg (CurlClassBounds.normalCross ν a 1)
  have hc2 := norm_nonneg (CurlClassBounds.normalCross ν a 2)
  rcases (norm_nonneg ν).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact add_nonneg hc1 hc2
  · have h4 : ‖ν‖ * (‖ν‖ * ‖a 0‖) ≤
        ‖ν‖ * (‖CurlClassBounds.normalCross ν a 1‖ + ‖CurlClassBounds.normalCross ν a 2‖) := by
      nlinarith [mul_le_mul_of_nonneg_right hν1 hc2, mul_le_mul_of_nonneg_right hν2 hc1]
    exact le_of_mul_le_mul_left h4 h0

/-! ## Fields of differentiated harmonic coefficients -/

/-- The field of the coefficients differentiated along `V` is bounded, at every angle, by the sum
over the harmonics `j` of `‖V‖ ‖D c_j‖ + |j| |k| |V · ∇Φ| ‖c_j‖`. -/
theorem norm_field_differentiate_le {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (V : D → D) (k : ℝ) (Φ : D → ℝ) (kp : ℤ) (c : HarmonicFields.Coefficients D) {s : Finset ℤ}
    (hs : c.support ⊆ s) (p : D) (θ : ℝ) :
    ‖HarmonicFields.field (HarmonicFields.differentiate V k Φ c) k Φ kp (p, θ)‖ ≤
      ∑ j ∈ s, (‖V p‖ * ‖fderiv ℝ (c j) p‖ +
        |(j : ℝ)| * (|k| * |HarmonicCalculus.along V Φ p|) * ‖c j p‖) := by
  refine (ResidualOscillation.norm_field_le _ k Φ kp
    ((support_differentiate V k Φ c).trans hs) p θ).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  change ‖HarmonicCalculus.along V (c j) p + HarmonicCalculus.phaseFactor (k * (j : ℝ)) *
    Complex.ofReal (HarmonicCalculus.along V Φ p) * c j p‖ ≤ _
  have h1 : ‖HarmonicCalculus.along V (c j) p‖ ≤ ‖V p‖ * ‖fderiv ℝ (c j) p‖ := by
    unfold HarmonicCalculus.along
    rw [mul_comm]
    exact (fderiv ℝ (c j) p).le_opNorm _
  have h2 : ‖HarmonicCalculus.phaseFactor (k * (j : ℝ)) *
      Complex.ofReal (HarmonicCalculus.along V Φ p) * c j p‖ =
      |(j : ℝ)| * (|k| * |HarmonicCalculus.along V Φ p|) * ‖c j p‖ := by
    rw [norm_mul, norm_mul, HarmonicCalculus.phaseFactor, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    ring
  calc _ ≤ ‖HarmonicCalculus.along V (c j) p‖ + ‖HarmonicCalculus.phaseFactor (k * (j : ℝ)) *
        Complex.ofReal (HarmonicCalculus.along V Φ p) * c j p‖ := norm_add_le _ _
    _ ≤ _ := by rw [h2]; linarith

/-- The field of the coefficients differentiated in the angle is bounded, at every angle, by
the sum over the harmonics `j` of `|j| |kp| ‖c_j‖`. -/
theorem norm_field_angularDifferentiate_le {D : Type} (k : ℝ) (Φ : D → ℝ) (kp : ℤ)
    (c : HarmonicFields.Coefficients D) {s : Finset ℤ} (hs : c.support ⊆ s) (p : D) (θ : ℝ) :
    ‖HarmonicFields.field (HarmonicFields.angularDifferentiate kp c) k Φ kp (p, θ)‖ ≤
      ∑ j ∈ s, |(j : ℝ)| * |(kp : ℝ)| * ‖c j p‖ := by
  refine (ResidualOscillation.norm_field_le _ k Φ kp
    ((support_angularDifferentiate kp c).trans hs) p θ).trans
    (Finset.sum_le_sum fun j _ ↦ le_of_eq ?_)
  rw [HarmonicFields.angularDifferentiate_apply, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_intCast, Int.cast_mul, abs_mul]

/-- **The cylindrical curl of a harmonic field.** Let `c` be three families of harmonic
coefficients that are smooth on an open set `U` and whose harmonics lie in a finite set `s`, and
let the phase `Φ` be smooth on `U`. On the cylinder over `U`, with the lifted directions `V_r`,
`V_z` and the angular direction, each component of the cylindrical curl of their field is
bounded at `(p, θ)` by the sum over the components `i'` and the harmonics `j ∈ s` of
`(‖V_r‖ + ‖V_z‖) ‖D c‖ + (|R|⁻¹ + |j| (|k| |V_r · ∇Φ| + |R|⁻¹ |kp| + |k| |V_z · ∇Φ|)) ‖c‖`. -/
theorem norm_cylindricalCurl_field_le {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {U : Set D} (hU : IsOpen U) (R : D → ℝ) (Vr Vz : D → D) (k : ℝ) {Φ : D → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (kp : ℤ) (c : Fin 3 → HarmonicFields.Coefficients D)
    {s : Finset ℤ} (hs : ∀ i, (c i).support ⊆ s)
    (hc : ∀ i, HarmonicResidual.SmoothCoefficients U (c i)) {p : D} (hp : p ∈ U) (θ : ℝ)
    (i : Fin 3) :
    ‖CurlClassBounds.cylindricalCurl (fun y : D × ℝ ↦ R y.1) (HarmonicResidual.liftDirection Vr)
        HarmonicResidual.angularDirection (HarmonicResidual.liftDirection Vz)
        (fun y i' ↦ HarmonicFields.field (c i') k Φ kp y) (p, θ) i‖ ≤
      ∑ i' : Fin 3, ∑ j ∈ s,
        ((‖Vr p‖ + ‖Vz p‖) * ‖fderiv ℝ (c i' j) p‖ +
          (|R p|⁻¹ + |(j : ℝ)| * (|k| * |HarmonicCalculus.along Vr Φ p| +
            |R p|⁻¹ * |(kp : ℝ)| + |k| * |HarmonicCalculus.along Vz Φ p|)) * ‖c i' j p‖) := by
  have hmem : (p, θ) ∈ HarmonicResidual.liftDomain U := ⟨hp, mem_univ _⟩
  have hR : 0 ≤ |R p|⁻¹ := inv_nonneg.2 (abs_nonneg _)
  refine (norm_cylindricalCurl_le_sum (fun y : D × ℝ ↦ R y.1) _ _ _ _ (p, θ) i).trans
    (Finset.sum_le_sum fun i' _ ↦ ?_)
  have h1 := norm_field_differentiate_le Vr k Φ kp (c i') (hs i') p θ
  have h2 := norm_field_differentiate_le Vz k Φ kp (c i') (hs i') p θ
  have h3 := mul_le_mul_of_nonneg_left
    (ResidualOscillation.norm_field_le (c i') k Φ kp (hs i') p θ) hR
  have h4 := mul_le_mul_of_nonneg_left
    (norm_field_angularDifferentiate_le k Φ kp (c i') (hs i') p θ) hR
  rw [HarmonicResidual.field_differentiate hU (hc i') hΦ Vr k kp hmem] at h1
  rw [HarmonicResidual.field_differentiate hU (hc i') hΦ Vz k kp hmem] at h2
  rw [HarmonicResidual.field_angularDifferentiate hU (hc i') hΦ k kp hmem] at h4
  rw [Finset.mul_sum] at h3 h4
  refine (add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans (le_of_eq ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ## Real inequalities for the comparison of scales -/

/-- **Three terms against a small power.** If `r ≤ C₁ a Gᵏ¹`, `z ≤ C₂ b Gᵏ²`, `ρ ≤ C₃ c Gᵏ³`
with `G ≥ 1` and `a x, b x, c x ≤ 1`, then `(r + z + 2 ρ) x ≤ (C₁ + C₂ + 2 C₃) G^(k₁ + k₂ + k₃)`. -/
private theorem dir_term_le {r z ρ a b c x G C₁ C₂ C₃ : ℝ} {k₁ k₂ k₃ : ℕ} (hG : 1 ≤ G)
    (hx : 0 ≤ x) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hr : r ≤ C₁ * a * G ^ k₁ * 1)
    (hz : z ≤ C₂ * b * G ^ k₂ * 1) (hρ : ρ ≤ C₃ * c * G ^ k₃ * 1) (ha : a * x ≤ 1)
    (hb : b * x ≤ 1) (hc : c * x ≤ 1) :
    (r + z + 2 * ρ) * x ≤ (C₁ + C₂ + 2 * C₃) * G ^ (k₁ + k₂ + k₃) := by
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have key : ∀ {t C e : ℝ} {k : ℕ}, 0 ≤ C → t ≤ C * e * G ^ k * 1 → e * x ≤ 1 →
      k ≤ k₁ + k₂ + k₃ → t * x ≤ C * G ^ (k₁ + k₂ + k₃) := by
    intro t C e k hC ht he hk
    calc t * x ≤ C * e * G ^ k * 1 * x := mul_le_mul_of_nonneg_right ht hx
      _ = C * G ^ k * (e * x) := by ring
      _ ≤ C * G ^ k * 1 := mul_le_mul_of_nonneg_left he (mul_nonneg hC (pow_nonneg hG0 _))
      _ ≤ C * G ^ (k₁ + k₂ + k₃) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG hk) hC
  have t1 := key hC₁ hr ha (by omega)
  have t2 := key hC₂ hz hb (by omega)
  have t3 := key hC₃ hρ hc (by omega)
  linarith

/-! ## The chart curl -/

/-- The chart residual of the stage-`J` state in band `n`, a field on the lifted chart (chart
point, angle) with three cylindrical components. -/
abbrev stageResidual (B N0 J n : ℕ) : Point × ℝ → Fin 3 → ℝ :=
  LiftedMeanResidual.fullResidual (SelectedPrimary.commonContext B) (stage B N0 J).state n

/-- The radial graph direction of band `n` on the lifted chart. -/
abbrev radialDir (B n : ℕ) : Point × ℝ → Point × ℝ :=
  (PrimaryResidualClass.directions (SelectedPrimary.commonContext B)).radialField n

/-- The angular direction on the lifted chart. -/
abbrev angularDir (B : ℕ) : Point × ℝ → Point × ℝ :=
  fun _ ↦ (PrimaryResidualClass.directions (SelectedPrimary.commonContext B)).angular

/-- The axial graph direction of band `n` on the lifted chart, rescaled by the band scale. -/
abbrev axialDir (B n : ℕ) : Point × ℝ → Point × ℝ :=
  (PrimaryResidualClass.directions (SelectedPrimary.commonContext B)).axialField
    (HarmonicWaveInteraction.productStrip
      (BaseContextAssembly.nativeStrip SelectedPrimary.nominal SelectedPrimary.standardRegion)) n

/-- The chart curl in band `n`: the cylindrical curl of a real field `F` on the lifted chart
along the radial, angular and axial graph directions of the band, with the chart radius. These
are the directions of the phase normal `SelectedInitialization.fullNormal`. For the stage
residuals, under the hypotheses of `NavierStokes.ForceCurl.chartCurl_point`, the chart curl at
the graph point of a space-time point is `Q_n^(2A + 1)` times the rotated spatial curl of the
physical residual. -/
def chartCurl (B n : ℕ) (F : Point × ℝ → Fin 3 → ℝ) (x : Point × ℝ) : Fin 3 → ℝ :=
  PhysicalCurlCovariance.realCurl (fun y : Point × ℝ ↦ y.1.1) (radialDir B n) (angularDir B)
    (axialDir B n) F x

variable {B N0 : ℕ}

/-- The derivative along a direction field that does not see the angle commutes with a shift of
the angle. -/
theorem along_shift {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (V : D × ℝ → D × ℝ) (f : D × ℝ → F) (δ : ℝ)
    (x : D × ℝ) (hV : V (x.1, x.2 + δ) = V x) :
    HarmonicCalculus.along V (fun y ↦ f (y.1, y.2 + δ)) x =
      HarmonicCalculus.along V f (x.1, x.2 + δ) := by
  have h : (fun y : D × ℝ ↦ f (y.1, y.2 + δ)) = fun y ↦ f (y + (0, δ)) := by
    funext y
    congr 1
    ext <;> simp
  have hx : x + ((0 : D), δ) = (x.1, x.2 + δ) := by ext <;> simp
  unfold HarmonicCalculus.along
  rw [h, fderiv_comp_add_right, hV, hx]

/-- The radial graph direction is the lift of the radial direction of the context frame. -/
theorem radialDir_apply (B n : ℕ) (x : Point × ℝ) :
    radialDir B n x =
      ((HarmonicResidual.contextFrame (SelectedPrimary.commonContext B) n).radial x.1, 0) := by
  rw [radialDir, PrimaryResidualClass.directions_radial]
  rfl

/-- The axial graph direction is the lift of the axial direction of the context frame. -/
theorem axialDir_apply (B n : ℕ) (x : Point × ℝ) :
    axialDir B n x =
      ((HarmonicResidual.contextFrame (SelectedPrimary.commonContext B) n).axial x.1, 0) := by
  rw [axialDir, PrimaryResidualClass.directions_axial
    (BaseContextAssembly.nativeStrip SelectedPrimary.nominal SelectedPrimary.standardRegion)
    (SelectedPrimary.commonContext B) rfl n]
  rfl

/-- The chart curl commutes with a shift of the angle. -/
theorem chartCurl_shift (B n : ℕ) (F : Point × ℝ → Fin 3 → ℝ) (δ : ℝ) (x : Point × ℝ) :
    chartCurl B n (fun y ↦ F (y.1, y.2 + δ)) x = chartCurl B n F (x.1, x.2 + δ) := by
  have hr : radialDir B n (x.1, x.2 + δ) = radialDir B n x := by
    rw [radialDir_apply, radialDir_apply]
  have hz : axialDir B n (x.1, x.2 + δ) = axialDir B n x := by
    rw [axialDir_apply, axialDir_apply]
  have hθ : angularDir B (x.1, x.2 + δ) = angularDir B x := rfl
  have h1 (j : Fin 3) := along_shift (radialDir B n) (fun y ↦ F y j) δ x hr
  have h2 (j : Fin 3) := along_shift (axialDir B n) (fun y ↦ F y j) δ x hz
  have h3 (j : Fin 3) := along_shift (angularDir B) (fun y ↦ F y j) δ x hθ
  simp only [chartCurl, PhysicalCurlCovariance.realCurl, h1, h2, h3]

/-- The sum of the norms of the radial and the axial graph direction of band `n` at the chart
point `p`, plus twice the inverse of the chart radius. It bounds every coefficient of the chart
curl that does not come from the phase. -/
def dirNorm (B n : ℕ) (p : Point) : ℝ :=
  ‖radialDir B n (p, 0)‖ + ‖axialDir B n (p, 0)‖ + 2 * |p.1|⁻¹

/-- The direction norm is nonnegative. -/
theorem dirNorm_nonneg (B n : ℕ) (p : Point) : 0 ≤ dirNorm B n p :=
  add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg zero_le_two (inv_nonneg.2 (abs_nonneg _)))

/-- The direction norm in terms of the context frame of the band. -/
theorem dirNorm_eq (B n : ℕ) (p : Point) :
    dirNorm B n p =
      ‖(HarmonicResidual.contextFrame (SelectedPrimary.commonContext B) n).radial p‖ +
        ‖(HarmonicResidual.contextFrame (SelectedPrimary.commonContext B) n).axial p‖ +
        2 * |p.1|⁻¹ := by
  have hnorm (v : Point) : ‖((v, 0) : Point × ℝ)‖ = ‖v‖ := by
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg v)]
  rw [dirNorm, radialDir_apply, axialDir_apply, hnorm, hnorm]

/-- **The graph directions cost a small power of the band scale.** There are `C ≥ 0` and `k`
such that at every chart point `p` of the strip, in every band `n`,
`dirNorm B n p · εₙ^(2/5) ≤ C growthₙ(p)ᵏ`. -/
theorem exists_dirNorm_le (B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (n : ℕ) (p : Point),
      p ∈ SelectedInitialization.geometry.strip.domain →
      dirNorm B n p * ChartScales.epsilon SelectedPrimary.h n ^ (2 / 5 : ℝ) ≤
        C * SelectedInitialization.geometry.strip.growth n p ^ k := by
  obtain ⟨C₁, hC₁, k₁, h₁⟩ := (HarmonicMeanInteraction.slowGeometry
    (SelectedPrimary.commonContext B) (SelectedInitialization.operatorBounds_commonContext B)
    (SelectedInitialization.radius_pos B)).radial_class.bounds 0
  obtain ⟨C₂, hC₂, k₂, h₂⟩ := (HarmonicMeanInteraction.slowGeometry
    (SelectedPrimary.commonContext B) (SelectedInitialization.operatorBounds_commonContext B)
    (SelectedInitialization.radius_pos B)).axial_class.bounds 0
  obtain ⟨C₃, hC₃, k₃, h₃⟩ := (HarmonicMeanInteraction.slowGeometry
    (SelectedPrimary.commonContext B) (SelectedInitialization.operatorBounds_commonContext B)
    (SelectedInitialization.radius_pos B)).inverse_radius_class.bounds 0
  refine ⟨C₁ + C₂ + 2 * C₃, by positivity, k₁ + k₂ + k₃, fun n p hp ↦ ?_⟩
  have hε := ChartScales.epsilon_pos SelectedPrimary.h n
  have hε1 : ChartScales.epsilon SelectedPrimary.h n ≤ 1 :=
    ChartScales.epsilon_le_one SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le n
  have hpow (α : ℝ) (hα : 0 ≤ α + 2 / 5) : ChartScales.epsilon SelectedPrimary.h n ^ α *
      ChartScales.epsilon SelectedPrimary.h n ^ (2 / 5 : ℝ) ≤ 1 := by
    rw [← Real.rpow_add hε]
    exact Real.rpow_le_one hε.le hε1 hα
  have e₁ := h₁ n p hp 0 le_rfl
  have e₂ := h₂ n p hp 0 le_rfl
  have e₃ := h₃ n p hp 0 le_rfl
  rw [norm_iteratedFDeriv_zero] at e₁ e₂ e₃
  rw [Real.norm_eq_abs, abs_inv] at e₃
  rw [dirNorm_eq]
  exact dir_term_le (SelectedInitialization.geometry.strip.one_le_growth n p)
    (Real.rpow_nonneg hε.le _) hC₁ hC₂ hC₃ e₁ e₂ e₃ (hpow _ (by norm_num [ChartScales.kappa]))
    (hpow _ (by norm_num)) (hpow _ (by norm_num))

/-! ## The stage-zero Gaussian error of a label -/

/-- The carrier frequency of label `l` in band `n`. -/
abbrev freq (l : Index B N0) (n : ℕ) : ℝ :=
  (SelectedInitialization.primaryPiece l).coefficients.frequency n

/-- The slow curl of the switch-on coefficient of label `l` at the chart point `p`: the complex
cylindrical curl of the coefficient itself, without the carrier, at angle zero. -/
def slowCurl (l : Index B N0) (n : ℕ) (p : Point) : HarmonicCalculus.ComplexVector :=
  CurlClassBounds.cylindricalCurl (fun y : Point × ℝ ↦ y.1.1) (radialDir B n) (angularDir B)
    (axialDir B n) (switchOn l n) (p, 0)

/-- The coefficient of the chart curl of the stage-zero Gaussian error of label `l` at the chart
point `p`: `curl E + i K nΦ × E`, with `E` the switch-on coefficient, `K` the frequency and `nΦ`
the phase normal of the label, at angle zero. -/
def mainCoefficient (l : Index B N0) (n : ℕ) (p : Point) : HarmonicCalculus.ComplexVector :=
  fun i ↦ slowCurl l n p i + HarmonicCalculus.phaseFactor (freq l n) *
    CurlClassBounds.normalCross (SelectedInitialization.fullNormal l n (p, 0))
      (switchOn l n (p, 0)) i

/-- The phase of a label is differentiable at every point of the lifted strip. -/
theorem phase_differentiableAt (l : Index B N0) (n : ℕ) {p : Point}
    (hp : p ∈ SelectedInitialization.geometry.strip.domain) (θ : ℝ) :
    DifferentiableAt ℝ ((SelectedInitialization.primaryPiece l).coefficients.phase n) (p, θ) :=
  ((SelectedPrimaryCoherence.chart_phase_smooth l.2 l.1 n).contDiffAt
    (SelectedPrimaryCoherence.isOpen_positiveRadialChart.mem_nhds
      ⟨SelectedInitialization.radius_pos B p hp,
        SelectedInitialization.strip_time p hp⟩)).differentiableAt (by simp)

/-- The complex cylindrical curl along the graph directions of band `n` commutes with a shift of
the angle. -/
theorem cylindricalCurl_shift (B n : ℕ) (a : Point × ℝ → HarmonicCalculus.ComplexVector)
    (δ : ℝ) (x : Point × ℝ) :
    CurlClassBounds.cylindricalCurl (fun y : Point × ℝ ↦ y.1.1) (radialDir B n) (angularDir B)
        (axialDir B n) (fun y ↦ a (y.1, y.2 + δ)) x =
      CurlClassBounds.cylindricalCurl (fun y : Point × ℝ ↦ y.1.1) (radialDir B n) (angularDir B)
        (axialDir B n) a (x.1, x.2 + δ) := by
  have hr : radialDir B n (x.1, x.2 + δ) = radialDir B n x := by
    rw [radialDir_apply, radialDir_apply]
  have hz : axialDir B n (x.1, x.2 + δ) = axialDir B n x := by
    rw [axialDir_apply, axialDir_apply]
  have hθ : angularDir B (x.1, x.2 + δ) = angularDir B x := rfl
  have h1 (j : Fin 3) := along_shift (radialDir B n) (fun y ↦ a y j) δ x hr
  have h2 (j : Fin 3) := along_shift (axialDir B n) (fun y ↦ a y j) δ x hz
  have h3 (j : Fin 3) := along_shift (angularDir B) (fun y ↦ a y j) δ x hθ
  simp only [CurlClassBounds.cylindricalCurl, h1, h2, h3]

/-- The phase normal of a label does not depend on the angle: the phase is affine in the
angle. -/
theorem fullNormal_angle (l : Index B N0) (n : ℕ) (p : Point) (θ : ℝ) :
    SelectedInitialization.fullNormal l n (p, θ) =
      SelectedInitialization.fullNormal l n (p, 0) := by
  obtain ⟨m, hm⟩ := (SelectedPrimary.chartCoefficients_angular l.2 l.1).phase n
  have h1 (x : Point × ℝ) (t : ℝ) : (x + t • ((0 : Point), (1 : ℝ))).1 = x.1 := by simp
  exact CopyAngularInvariance.invariant_eq_zeroSlice
    (CopyAngularInvariance.phaseNormal_invariant (R := fun y : Point × ℝ ↦ y.1.1)
      (Vr := radialDir B n) (Vθ := angularDir B) (Vz := axialDir B n)
      (fun x t ↦ congrArg Prod.fst (h1 x t))
      (fun x t ↦ by rw [radialDir_apply, radialDir_apply, h1]) (fun _ _ ↦ rfl)
      (fun x t ↦ by rw [axialDir_apply, axialDir_apply, h1]) hm) p θ

/-- **The chart curl of the stage-zero Gaussian error of a label.** At a point `(p, θ)` of the
lifted strip, component `i` of the chart curl of the Gaussian error of label `l` is the real part
of `(curl E + i K nΦ × E) i` times the carrier, with `E` the switch-on coefficient, `K` the
frequency and `nΦ` the phase normal of the label. -/
theorem chartCurl_gaussianBlock (l : Index B N0) (n : ℕ) {p : Point}
    (hp : p ∈ SelectedInitialization.geometry.strip.domain) (θ : ℝ) (i : Fin 3) :
    chartCurl B n ((SelectedInitialization.gaussianBlock l).oscillation n) (p, θ) i =
      ((CurlClassBounds.cylindricalCurl (fun y : Point × ℝ ↦ y.1.1) (radialDir B n)
            (angularDir B) (axialDir B n) (switchOn l n) (p, θ) i +
          HarmonicCalculus.phaseFactor (freq l n) *
            CurlClassBounds.normalCross (SelectedInitialization.fullNormal l n (p, θ))
              (switchOn l n (p, θ)) i) *
        HarmonicCalculus.carrier (freq l n)
          ((SelectedInitialization.primaryPiece l).coefficients.phase n) (p, θ)).re := by
  have hfun : (SelectedInitialization.gaussianBlock l).oscillation n =
      fun y j ↦ (HarmonicCalculus.vectorMode (freq l n)
        ((SelectedInitialization.primaryPiece l).coefficients.phase n) (switchOn l n) y j).re := by
    funext y j
    rw [SelectedInitialization.gaussianBlock_represents]
    rfl
  have hE : ∀ j, DifferentiableAt ℝ (fun y ↦ switchOn l n y j) (p, θ) := fun j ↦
    differentiableAt_pi.1 ((switchOn_contDiffAt l n hp θ).differentiableAt (by simp)) j
  have hΦ := phase_differentiableAt l n hp θ
  have hmode : ∀ j, DifferentiableAt ℝ (fun y ↦ HarmonicCalculus.vectorMode (freq l n)
      ((SelectedInitialization.primaryPiece l).coefficients.phase n) (switchOn l n) y j)
      (p, θ) :=
    fun j ↦ (hE j).mul (HarmonicCalculus.differentiableAt_carrier (freq l n) hΦ)
  rw [chartCurl, hfun, realCurl_re _ _ _ _ hmode i,
    CurlClassBounds.cylindricalCurl_vectorMode _ _ _ _ (freq l n) hΦ hE]
  rfl

/-- **The chart curl of the stage-zero Gaussian error, with the angle explicit.** At a point
`(p, θ)` of the lifted strip, component `i` of the chart curl of the Gaussian error of label `l`
is `Re (Z_i e^{i(K Φ(p) + kp θ)})`, with `Z = mainCoefficient l n p`, which does not depend on
the angle. -/
theorem chartCurl_gaussianBlock_character (l : Index B N0) (n : ℕ) {p : Point}
    (hp : p ∈ SelectedInitialization.geometry.strip.domain) (θ : ℝ) (i : Fin 3) :
    chartCurl B n ((SelectedInitialization.gaussianBlock l).oscillation n) (p, θ) i =
      (mainCoefficient l n p i * HarmonicFields.character 1
        (freq l n * SelectedInitialMean.phase l n p +
          (SelectedInitialMean.angularMode l n : ℝ) * θ)).re := by
  rw [chartCurl_gaussianBlock l n hp θ i]
  have hsw : (fun y : Point × ℝ ↦ switchOn l n (y.1, y.2 + θ)) = switchOn l n := by
    funext y
    rw [switchOn_angle l n y.1 (y.2 + θ), ← switchOn_angle l n y.1 y.2]
  have h1 : CurlClassBounds.cylindricalCurl (fun y : Point × ℝ ↦ y.1.1) (radialDir B n)
      (angularDir B) (axialDir B n) (switchOn l n) (p, θ) = slowCurl l n p := by
    have h := cylindricalCurl_shift B n (switchOn l n) θ (p, 0)
    rw [hsw] at h
    rw [slowCurl, h, zero_add]
  have h4 : HarmonicCalculus.carrier (freq l n)
      ((SelectedInitialization.primaryPiece l).coefficients.phase n) (p, θ) =
      HarmonicFields.character 1 (freq l n * SelectedInitialMean.phase l n p +
        (SelectedInitialMean.angularMode l n : ℝ) * θ) := by
    have hsplit : freq l n * (SelectedInitialization.primaryPiece l).coefficients.phase n
        (p, θ) = freq l n * SelectedInitialMean.phase l n p +
        (SelectedInitialMean.angularMode l n : ℝ) * θ :=
      SelectedInitialMean.phase_split l n p θ
    rw [← hsplit]
    have h := HarmonicFields.character_eq_carrier 1 (freq l n)
      ((SelectedInitialization.primaryPiece l).coefficients.phase n) (p, θ)
    rw [Int.cast_one, mul_one] at h
    exact h.symm
  rw [h1, fullNormal_angle l n p θ, switchOn_angle l n p θ, h4]
  rfl

/-- The Gaussian error of stage zero is differentiable at every point of the lifted strip. -/
theorem gaussianBlock_differentiableAt (l : Index B N0) (n : ℕ) {p : Point}
    (hp : p ∈ SelectedInitialization.geometry.strip.domain) (θ : ℝ) (i : Fin 3) :
    DifferentiableAt ℝ
      (fun y ↦ (SelectedInitialization.gaussianBlock l).oscillation n y i) (p, θ) := by
  have hfun : (fun y ↦ (SelectedInitialization.gaussianBlock l).oscillation n y i) =
      fun y ↦ (switchOn l n y i * HarmonicCalculus.carrier (freq l n)
        ((SelectedInitialization.primaryPiece l).coefficients.phase n) y).re := by
    funext y
    rw [SelectedInitialization.gaussianBlock_represents]
    rfl
  rw [hfun]
  have hE : DifferentiableAt ℝ (fun y ↦ switchOn l n y i) (p, θ) :=
    differentiableAt_pi.1 ((switchOn_contDiffAt l n hp θ).differentiableAt (by simp)) i
  exact Complex.reCLM.differentiableAt.comp _
    (hE.mul (HarmonicCalculus.differentiableAt_carrier (freq l n)
      (phase_differentiableAt l n hp θ)))

/-! ## Harmonic fields with the carrier of a label -/

/-- The real field of three families of harmonic coefficients on the chart with the carrier of
label `l` in band `n`: component `i` is the real part of the harmonic field of `c i` with the
frequency, the phase and the angular frequency of the primary block of `l`. -/
abbrev carrierField (l : Index B N0) (n : ℕ) (c : Fin 3 → HarmonicFields.Coefficients Point) :
    Point × ℝ → Fin 3 → ℝ := fun y i ↦
  (HarmonicFields.field (c i) ((SelectedInitialization.primaryBlock l).frequency n)
    ((SelectedInitialization.primaryBlock l).phase n)
    ((SelectedInitialization.primaryBlock l).angularFrequency n) y).re

/-- A harmonic field with coefficients that are smooth on the strip and with the carrier of
label `l` is differentiable at every point of the lifted strip. -/
theorem field_differentiableAt (l : Index B N0) (n : ℕ) {c : HarmonicFields.Coefficients Point}
    (hc : HarmonicResidual.SmoothCoefficients SelectedInitialization.geometry.strip.domain c)
    {p : Point} (hp : p ∈ SelectedInitialization.geometry.strip.domain) (θ : ℝ) :
    DifferentiableAt ℝ (HarmonicFields.field c (freq l n) (SelectedInitialMean.phase l n)
      (SelectedInitialMean.angularMode l n)) (p, θ) :=
  ((HarmonicResidual.field_smoothOn hc (SelectedInitialization.phase_smooth l n) _ _).contDiffAt
    ((HarmonicResidual.liftDomain_open
      SelectedInitialization.geometry.strip.isOpen_domain).mem_nhds
        (show (p, θ) ∈ HarmonicResidual.liftDomain SelectedInitialization.geometry.strip.domain
          from ⟨hp, mem_univ _⟩))).differentiableAt (by simp)

/-- The carrier field of coefficients that are smooth on the strip is differentiable at every
point of the lifted strip. -/
theorem carrierField_differentiableAt (l : Index B N0) (n : ℕ)
    {c : Fin 3 → HarmonicFields.Coefficients Point}
    (hc : ∀ i, HarmonicResidual.SmoothCoefficients
      SelectedInitialization.geometry.strip.domain (c i)) {p : Point}
    (hp : p ∈ SelectedInitialization.geometry.strip.domain) (θ : ℝ) (i : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ carrierField l n c y i) (p, θ) :=
  Complex.reCLM.differentiableAt.comp _ (field_differentiableAt l n (hc i) hp θ)

/-- **The chart curl of a harmonic field with the carrier of a label.** Let `c` be three
families of harmonic coefficients on the chart that are smooth on the strip and whose harmonics
lie in a finite set `s`. The chart curl of their carrier field for label `l` is bounded at
`(p, θ)`, `p` in the strip, by the sum over the components `i'` and the harmonics `j ∈ s` of
`dirNorm ‖D c‖ + (dirNorm + 3 |j| |K| ‖nΦ‖) ‖c‖`, with `K` the frequency and `nΦ` the phase
normal of the label. -/
theorem abs_chartCurl_field_le (l : Index B N0) (n : ℕ)
    (c : Fin 3 → HarmonicFields.Coefficients Point) (s : Finset ℤ)
    (hs : ∀ i, (c i).support ⊆ s)
    (hc : ∀ i, HarmonicResidual.SmoothCoefficients
      SelectedInitialization.geometry.strip.domain (c i)) {p : Point}
    (hp : p ∈ SelectedInitialization.geometry.strip.domain) (θ : ℝ) (i : Fin 3) :
    |chartCurl B n (carrierField l n c) (p, θ) i| ≤
      ∑ i' : Fin 3, ∑ j ∈ s,
        (dirNorm B n p * ‖fderiv ℝ (c i' j) p‖ +
          (dirNorm B n p + 3 * |(j : ℝ)| * |freq l n| *
              ‖SelectedInitialization.fullNormal l n (p, 0)‖) * ‖c i' j p‖) := by
  have hp1 : 0 < p.1 := SelectedInitialization.radius_pos B p hp
  have hi0 : 0 ≤ |p.1|⁻¹ := inv_nonneg.2 (abs_nonneg _)
  have hVr := norm_nonneg
    ((HarmonicResidual.contextFrame (SelectedPrimary.commonContext B) n).radial p)
  have hVz := norm_nonneg
    ((HarmonicResidual.contextFrame (SelectedPrimary.commonContext B) n).axial p)
  -- the phase normal bounds the three derivatives of the phase
  have hN (k : Fin 3) : |SelectedInitialization.fullNormal l n (p, 0) k| ≤
      ‖SelectedInitialization.fullNormal l n (p, 0)‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ k
  have hN0 : |HarmonicCalculus.along
      (HarmonicResidual.contextFrame (SelectedPrimary.commonContext B) n).radial
      (SelectedInitialMean.phase l n) p| ≤ ‖SelectedInitialization.fullNormal l n (p, 0)‖ := by
    rw [show HarmonicCalculus.along
      (HarmonicResidual.contextFrame (SelectedPrimary.commonContext B) n).radial
      (SelectedInitialMean.phase l n) p = SelectedInitialization.fullNormal l n (p, 0) 0 from
      (slowNormal_component l n hp 0).trans (ite_eq_right (by decide))]
    exact hN 0
  have hN2 : |HarmonicCalculus.along
      (HarmonicResidual.contextFrame (SelectedPrimary.commonContext B) n).axial
      (SelectedInitialMean.phase l n) p| ≤ ‖SelectedInitialization.fullNormal l n (p, 0)‖ := by
    rw [show HarmonicCalculus.along
      (HarmonicResidual.contextFrame (SelectedPrimary.commonContext B) n).axial
      (SelectedInitialMean.phase l n) p = SelectedInitialization.fullNormal l n (p, 0) 2 from
      (slowNormal_component l n hp 2).trans (ite_eq_right (by decide))]
    exact hN 2
  have hN1 : |p.1|⁻¹ * |(SelectedInitialMean.angularMode l n : ℝ)| ≤
      |freq l n| * ‖SelectedInitialization.fullNormal l n (p, 0)‖ := by
    have h : (SelectedInitialMean.angularMode l n : ℝ) =
        freq l n * p.1 * SelectedInitialization.fullNormal l n (p, 0) 1 :=
      angularMode_from_normal l n hp
    rw [h, abs_mul, abs_mul, abs_of_pos hp1]
    calc p.1⁻¹ * (|freq l n| * p.1 * |SelectedInitialization.fullNormal l n (p, 0) 1|) =
          p.1⁻¹ * p.1 * (|freq l n| * |SelectedInitialization.fullNormal l n (p, 0) 1|) := by
          ring
      _ = |freq l n| * |SelectedInitialization.fullNormal l n (p, 0) 1| := by
          rw [inv_mul_cancel₀ hp1.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hN 1) (abs_nonneg _)
  -- the complex curl of the field
  have hcurl := norm_cylindricalCurl_field_le SelectedInitialization.geometry.strip.isOpen_domain
    (fun q : Point ↦ q.1)
    (HarmonicResidual.contextFrame (SelectedPrimary.commonContext B) n).radial
    (HarmonicResidual.contextFrame (SelectedPrimary.commonContext B) n).axial (freq l n)
    (SelectedInitialization.phase_smooth l n) (SelectedInitialMean.angularMode l n) c hs hc hp θ i
  rw [show HarmonicResidual.liftDirection
      (HarmonicResidual.contextFrame (SelectedPrimary.commonContext B) n).radial =
      radialDir B n from funext fun x ↦ (radialDir_apply B n x).symm,
    show HarmonicResidual.liftDirection
      (HarmonicResidual.contextFrame (SelectedPrimary.commonContext B) n).axial =
      axialDir B n from funext fun x ↦ (axialDir_apply B n x).symm] at hcurl
  have hre : chartCurl B n (carrierField l n c) (p, θ) i =
      (CurlClassBounds.cylindricalCurl (fun y : Point × ℝ ↦ y.1.1) (radialDir B n)
        HarmonicResidual.angularDirection (axialDir B n)
        (fun y i' ↦ HarmonicFields.field (c i') (freq l n) (SelectedInitialMean.phase l n)
          (SelectedInitialMean.angularMode l n) y) (p, θ) i).re :=
    realCurl_re _ _ _ _ (fun i' ↦ field_differentiableAt l n (hc i') hp θ) i
  rw [hre]
  refine (Complex.abs_re_le_norm _).trans (hcurl.trans
    (Finset.sum_le_sum fun i' _ ↦ Finset.sum_le_sum fun j _ ↦ ?_))
  have hKa := abs_nonneg (freq l n)
  have e := mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hN0 hKa) hN1) (mul_le_mul_of_nonneg_left hN2 hKa))
    (abs_nonneg (j : ℝ))
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  · rw [dirNorm_eq]
    linarith
  · rw [dirNorm_eq]
    linarith

end NavierStokes.ForceCurl
