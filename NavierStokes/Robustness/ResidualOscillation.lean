/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Actual.Cycle.ResidualBounds
import NavierStokes.Robustness.GaussianError

/-!
# The angular oscillation of the chart residual

## Motivation

Question `force` (Hou's second question; thought experiment `no-force`): where does the blowup
need the force, and how large must it be? The force of a flow is its residual, and a lower
bound for the residual of the construction has to come from a part of it that no other part
can cancel. This module asks: by how much does the residual of a stage of the construction, on
the chart of a band, differ between two angles over one chart point? It is a module of lemmas
on the chart.
`NavierStokes.StageOscillation` applies them to every stage of the iteration, and
`NavierStokes.StageWindow` to a flow: `NavierStokesR3.exists_gapped_flow_force_not_gevrey`
bounds every force of that flow from below in infinitely many bands, which answers the question
`force` and, because the force is flat at the singular point, the question `analytic` (Hou's
third question; thought experiment `analytic-force`).

## The idea

On the chart of a band the residual of a stage is a sum of parts (Proposition 9.3 of the paper):
for each wave a block that oscillates, a mean part, and three stored errors. The mean part and
the alias error depend on the chart point only, not on the angle, and the base error does not
either at stage zero. So the difference of the residual at two angles over one chart point sees
the blocks of the waves and one error only: the error made where a wave is switched on by a
cutoff in its clock variable (the Gaussian cutoff error, (7.40)). The leading coefficient of
that error is explicit: the derivative of the cutoff times the amplitude of the wave. Call a
chart point *good* when it lies where the cutoff of a wave switches on and the mask of the
wave, the weights and the slope of the cutoff are bounded below by one constant. At a good
point of band `n` the coefficient is at least a multiple of `εₙ^(1/2) P / n²`, with `εₙ` the
small parameter of the band and `P` the envelope of the pulse. The blocks carry the same
envelope and a larger power of `εₙ`, so in every large band the cutoff error wins. Each of
`εₙ^(1/2)`, `1 / n²` and the envelope is at least `exp (-c n²)`, so the difference of the
residual at two suitable angles is at least `exp (-C n²)`.

In the Lean statements the cycle state satisfies the invariant, above the geometric threshold;
that the base error does not depend on the angle is a hypothesis of `fullResidual_sub`, proved
at stage zero in `initial_base_angle`. The comparison of scales is stated in a general form: an
oscillation inequality whose error term carries the envelope of the label and a power of the
band scale larger than `1/2`, the power of the main term, gives the lower bound `exp (-C n²)` at
every good point of a large band (`exists_goodPoint_oscillation_ge_of_majorant`).

The chart residual `R = LiftedMeanResidual.fullResidual` is normalized: at the graph point of a
space-time point it is `Q_n^(2A + 1/2)` times the residual of the fields in cylindrical
components (`StateRealization.chartIdentity`); it contains the virtual stress divergence and the
stored base error. Its component of index zero is the radial one. The stage-zero state is the
state at stage `0` of Proposition 9.5, `(u^[0], p^[0])` in (9.15): the base flow with the
primary waves and the initial mean corrections (8.20), (8.25). A chart
point has a slow part `(R, T, Z)` and a torus coordinate. On the lifted chart the torus
coordinate is a free variable; at the graph point of a space-time point it is fixed by the slow
part. This file chooses no points: `goodPoint_of_native` turns native coordinates into a good
point.

## Main results

The names are in the namespace `NavierStokes.ResidualOscillation`. All statements are about the
chart residual `R = LiftedMeanResidual.fullResidual` on the lifted strip, with the torus
variable of the chart point free, for every budget `B` and threshold `N0` of the selected
construction. `fullResidual_sub` and `fullResidual_sub_label` assume
`SelectedCarrierGeometry.geometricThreshold ≤ N0`.
A label is *active in band `n`* when it belongs to the labels of the chart of band `n`; its own
band `m` then satisfies `n ≤ m + 4` and `m ≤ n + 4`
(`NavierStokes.ResidualOscillation.active_distance`).

* **definition** `NavierStokes.ResidualOscillation.gaussianCoefficient`: `gaussianCoefficient l n p`
  is the coefficient `E` of the Gaussian cutoff error of label `l` in band `n` at the chart
  point `p`, with `Re (E e^{iφ})` the error; it is `LinearWaveBounds.excludedSlotError` of the
  cutoff and the uncut amplitude of the primary piece, with zero source.
* **definition** `NavierStokes.ResidualOscillation.nativeCopy`: `nativeCopy l n k p` is the copy
  `k` of the chart point `p` of band `n` in the native coordinates `(q, (ξ, v))` of the label
  `l`, at angle zero.
* **definition** `NavierStokes.ResidualOscillation.GoodPoint`: `GoodPoint B N0 M n l p k` collects
  the hypotheses on a chart point `p` of band `n`, a label `l` and a lattice copy `k` under
  which the lower bound is proved, with one constant `M`.
* **definition** `NavierStokes.ResidualOscillation.mainConstant`,
  `NavierStokes.ResidualOscillation.envelopeRate`,
  `NavierStokes.ResidualOscillation.boundConstant`: the constants of the lower bound;
  `boundConstant` is the constant `C` of `exp (-C n²)`.

* **family** `NavierStokes.ResidualOscillation.fullResidual_sub`: for every cycle state with the
  invariant, with a base error that does not depend on the angle on the strip, the difference of
  the chart residual at two angles is the sum over the labels of the differences of the residual
  blocks plus the difference of the Gaussian error.
* **family** `NavierStokes.ResidualOscillation.fullResidual_sub_label`: at a chart point of the
  strip in the carrier of a label `l` that is active in band `n`, only the terms of `l` remain.
* **family** `NavierStokes.ResidualOscillation.exists_source_majorant`: for every cycle state
  with the invariant, the residual block of every label is bounded, uniformly in the angle, by
  one majorant `C εₙ^(1/2+σ) growthᵏ √ζ P_l` of the wave class.
* **construction** `NavierStokes.ResidualOscillation.gaussianCoefficient_eq_native`: where the
  copy of the chart point lies in the core of the clock window, `E` is the coefficient scale
  times the native Gaussian error at the copy.
* **construction** `NavierStokes.ResidualOscillation.norm_gaussianCoefficient_ge`: there, under
  the hypotheses of `GaussianError.norm_nativeGaussian_zero_ge` on the copy `(q, (ξ, v))`,
  `scale · |ψ'(v)| · amplitudeFloor(q) · |mask(q) · cutoff(ξ)| · pulseFactor · P(v) ≤ ‖E_0‖`.
* **construction** `NavierStokes.ResidualOscillation.goodPoint_majorant_le_of_order`: at a good
  point the error term of order `1/2 + δ` with the envelope is at most
  `C M^k εₙ^(1/2) εₙ^δ n^(2k) P(v)`.
* **family** `NavierStokes.ResidualOscillation.exists_goodPoint_oscillation_ge_of_majorant`: let
  `R` be any function of the band, the chart point with its angle and the component. If for some
  `δ > 0`, at every chart point `p` of the strip in the carrier of a label that is active in band
  `n`, there are two angles with
  `2 ‖E_0‖ - 2 C₀ εₙ^(1/2 + δ) growthᵏ √ζ P_l ≤ R (p, θ) 0 - R (p, θ') 0`, then for every `M > 0`
  there is `N` such that at every good point with constant `M` of a band `n ≥ N` there are two
  angles with `exp (-C n²) ≤ R (p, θ) 0 - R (p, θ') 0`, `C = boundConstant B N0 M`.
* **construction** `NavierStokes.ResidualOscillation.exists_label_mask`: at every chart point of
  the strip, in every band above the threshold of the prepared geometry, some label has a mask
  of absolute value at least `√(1 / 2250)`.
* **construction** `NavierStokes.ResidualOscillation.goodPoint_of_native`: a chart point of the
  strip whose copy in the native coordinates of a label has transverse coordinate `0`, a clock
  of the switch-on window with `ψ' = 15 / (2 ell)` and a mask bounded below is a good point.

## Relations

* The decomposition of the chart residual is Proposition 9.3, in
  `NavierStokes.Actual.Cycle.ResidualBounds`. The lower bound of the native Gaussian error is
  `NavierStokes.GaussianError.norm_nativeGaussian_zero_ge`, and the lower bound of the envelope
  is `NavierStokes.GaussianError.exp_le_pulseEnvelope`.
* `NavierStokes.ResidualOscillation.fullResidual_sub_label` is a corollary of
  `NavierStokes.ResidualOscillation.fullResidual_sub`.
  `NavierStokes.ResidualOscillation.norm_gaussianCoefficient_ge` follows from
  `NavierStokes.ResidualOscillation.gaussianCoefficient_eq_native`.
  `NavierStokes.ResidualOscillation.exists_goodPoint_oscillation_ge_of_majorant` combines
  `norm_gaussianCoefficient_ge`, `NavierStokes.ResidualOscillation.goodPoint_main_ge` and
  `NavierStokes.ResidualOscillation.goodPoint_majorant_le_of_order`.
* `NavierStokes.StageOscillation.exists_stage_oscillation_ge` uses `fullResidual_sub_label` and
  `exists_source_majorant` for every stage, and
  `NavierStokes.StageOscillation.exists_stage_goodPoint_oscillation_ge` uses
  `exists_goodPoint_oscillation_ge_of_majorant`.
* `NavierStokes.PhysicalOscillation.exists_goodPoint_graph_near` uses `exists_label_mask` and
  `goodPoint_of_native` to find good points that are graph points of space-time points.
* The modules `NavierStokes.ForceCurl.Chart` and `NavierStokes.Precision.Lower` use the good
  points and the bounds at good points for the curl of the force and for the size of the waves.

## What stays open

These are statements about the chart residual of a cycle state on the lifted strip, at chart
points with a free torus variable. The file does not show that good points exist and states no
lower bound `exp (-C n²)` for a residual: for every stage that is
`NavierStokes.StageOscillation.exists_chart_oscillation_ge` on the lifted chart and
`NavierStokes.StageOscillation.exists_physical_oscillation_ge` at space-time points. Nothing
here is about the summed field or about the force of a flow. The constants are not computed:
they depend on constants of the construction that exist by choice.

## Implementation notes

The lower bound of the native Gaussian error is `NavierStokes.GaussianError`, which this file
imports. The constant `boundConstant B N0 M` is `max 0 (-log A) + h log 2 / 2 + envelopeRate + 1`
with `A = mainConstant B N0 M`. It does not depend on the function `R`, on `δ` or on the
constants of the error term to which `exists_goodPoint_oscillation_ge_of_majorant` is applied;
only the band threshold does. This is why one constant serves every stage.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 9.3: the residual decomposition (9.3); Section 7.4: the cutoff residual (7.40);
  Proposition 9.5: the state at stage zero.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedInitialization (Index)

noncomputable section

namespace NavierStokes.ResidualOscillation

open Set Filter CorrectionState CorrectionStep CorrectionInitialization
open SelectedCycleResidualBounds (Invariant source modes mem_modes)
open SelectedInitialization (labelCarrier labelCarrier_closed)
open scoped Topology ContDiff BigOperators

open NavierStokes.SelectedCycleResidualBounds.Invariant (fullResidual_decomposition
  extraction_regular wave_coeff_zero_off)
open NavierStokes.SelectedCycleResidualBounds (mem_labelCarrier_of_mem_tsupport
  oscillation_eq_zero_of_coefficients)

open NavierStokes.SelectedInitialExcluded (chartGaussian_germ)

/-! ## Harmonic fields at one point -/

/-- A character has modulus one. -/
private theorem norm_character (j : ℤ) (φ : ℝ) : ‖HarmonicFields.character j φ‖ = 1 := by
  have h : (j : ℂ) * (φ : ℂ) * Complex.I = (((j : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [HarmonicFields.character, h, Complex.norm_exp_ofReal_mul_I]

/-- Adding `π` to the phase changes the sign of the first character. -/
private theorem character_one_add_pi (φ : ℝ) :
    HarmonicFields.character 1 (φ + Real.pi) = -HarmonicFields.character 1 φ := by
  have h : ((1 : ℤ) : ℂ) * ((φ + Real.pi : ℝ) : ℂ) * Complex.I =
      ((1 : ℤ) : ℂ) * (φ : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [HarmonicFields.character, h, Complex.exp_add, Complex.exp_pi_mul_I, HarmonicFields.character]
  ring

/-- A harmonic field whose coefficients of nonzero order vanish at a chart point is its zeroth
coefficient there, at every angle. -/
theorem field_eq_zero_mode {D : Type} (c : HarmonicFields.Coefficients D) (κ : ℝ) (Φ : D → ℝ)
    (kp : ℤ) {p : D} (h : ∀ j : ℤ, j ≠ 0 → c j p = 0) (θ : ℝ) :
    HarmonicFields.field c κ Φ kp (p, θ) = c 0 p := by
  rw [HarmonicFields.field_expansion,
    Finset.sum_eq_single 0 (fun j _ hj ↦ by rw [h j hj, zero_mul, zero_mul])
      (fun h0 ↦ by
        rw [show c 0 p = 0 from congrFun (Finsupp.notMem_support_iff.mp h0) p, zero_mul,
          zero_mul])]
  simp

/-- A harmonic field is bounded, at every angle, by the sum of the moduli of its coefficients
over any finite set of orders that contains its support. -/
theorem norm_field_le {D : Type} (c : HarmonicFields.Coefficients D) (κ : ℝ) (Φ : D → ℝ)
    (kp : ℤ) {s : Finset ℤ} (hs : c.support ⊆ s) (p : D) (θ : ℝ) :
    ‖HarmonicFields.field c κ Φ kp (p, θ)‖ ≤ ∑ j ∈ s, ‖c j p‖ := by
  rw [HarmonicFields.field_expansion]
  calc
    _ ≤ ∑ j ∈ c.support, ‖c j p * HarmonicFields.character j (κ * Φ p) *
        HarmonicFields.character (j * kp) θ‖ := norm_sum_le _ _
    _ = ∑ j ∈ c.support, ‖c j p‖ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_mul, norm_mul, norm_character, norm_character, mul_one, mul_one]
    _ ≤ ∑ j ∈ s, ‖c j p‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ norm_nonneg _

/-- **Two angles half a period apart.** For a complex number `a`, a phase `φ₀` and a nonzero
angular frequency `kp`, there are angles `θ`, `θ'` at which `Re (a e^{i(φ₀ + kp θ)})` is `‖a‖`
and `-‖a‖`. -/
theorem exists_angles (a : ℂ) (φ₀ : ℝ) {kp : ℤ} (hkp : kp ≠ 0) :
    ∃ θ θ' : ℝ, (a * HarmonicFields.character 1 (φ₀ + (kp : ℝ) * θ)).re = ‖a‖ ∧
      (a * HarmonicFields.character 1 (φ₀ + (kp : ℝ) * θ')).re = -‖a‖ := by
  have hk : (kp : ℝ) ≠ 0 := Int.cast_ne_zero.2 hkp
  have ha : a * HarmonicFields.character 1 (-Complex.arg a) = (‖a‖ : ℂ) := by
    have hpolar := Complex.norm_mul_exp_arg_mul_I a
    calc
      a * HarmonicFields.character 1 (-Complex.arg a) =
          (‖a‖ : ℂ) * (Complex.exp (Complex.arg a * Complex.I) *
            HarmonicFields.character 1 (-Complex.arg a)) := by rw [← mul_assoc, hpolar]
      _ = (‖a‖ : ℂ) := by
        have h0 : (Complex.arg a : ℂ) * Complex.I +
            ((1 : ℤ) : ℂ) * ((-Complex.arg a : ℝ) : ℂ) * Complex.I = 0 := by
          push_cast
          ring
        rw [HarmonicFields.character, ← Complex.exp_add, h0, Complex.exp_zero, mul_one]
  refine ⟨(-Complex.arg a - φ₀) / kp, (-Complex.arg a - φ₀ + Real.pi) / kp, ?_, ?_⟩
  · have h1 : φ₀ + (kp : ℝ) * ((-Complex.arg a - φ₀) / kp) = -Complex.arg a := by
      field_simp
      ring
    rw [h1, ha, Complex.ofReal_re]
  · have h1 : φ₀ + (kp : ℝ) * ((-Complex.arg a - φ₀ + Real.pi) / kp) =
        -Complex.arg a + Real.pi := by
      field_simp
      ring
    rw [h1, character_one_add_pi, mul_neg, ha, Complex.neg_re, Complex.ofReal_re]

/-! ## Cycle states with the invariant -/

section Invariant

variable {B N0 : ℕ} {σ : ℝ} {x : CycleState (Index B N0)}

/-- For a cycle state with the invariant, distinct labels have disjoint oscillation supports on
the lifted strip, above the geometric threshold. -/
theorem blocks_disjoint (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (n : ℕ) {l k : Index B N0}
    (hlk : l ≠ k) :
    Disjoint (HarmonicResidual.liftDomain SelectedInitialization.geometry.strip.domain ∩
        tsupport ((x.coefficients.blocks l).oscillation n))
      (HarmonicResidual.liftDomain SelectedInitialization.geometry.strip.domain ∩
        tsupport ((x.coefficients.blocks k).oscillation n)) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hl := mem_labelCarrier_of_mem_tsupport
    (fun y hy hn ↦ oscillation_eq_zero_of_coefficients _ n y
      (wave_coeff_zero_off H l n y.1 hy hn)) hz.1 hz.2
  have hk := mem_labelCarrier_of_mem_tsupport
    (fun y hy hn ↦ oscillation_eq_zero_of_coefficients _ n y
      (wave_coeff_zero_off H k n y.1 hy hn)) hz'.1 hz'.2
  exact Set.disjoint_left.mp (SelectedCarrierGeometry.labelCarrier_disjoint hN n
    (show (l.2, l.1) ≠ (k.2, k.1) from fun he ↦ hlk (Prod.swap_injective he)))
    ⟨hz.1.1, hl⟩ ⟨hz'.1.1, hk⟩

/-- On the strip, a point of the carrier of one label lies in the carrier of no other label,
above the geometric threshold. -/
theorem notMem_labelCarrier (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) {n : ℕ}
    {l k : Index B N0} (hlk : l ≠ k) {p : Point}
    (hp : p ∈ SelectedInitialization.geometry.strip.domain) (hl : p ∈ labelCarrier l n) :
    p ∉ labelCarrier k n := fun hk ↦
  Set.disjoint_left.mp (SelectedCarrierGeometry.labelCarrier_disjoint hN n
    (show (l.2, l.1) ≠ (k.2, k.1) from fun he ↦ hlk (Prod.swap_injective he)))
    ⟨hp, hl⟩ ⟨hp, hk⟩

/-- **Angle differences of the chart residual.** Let the cycle state `x` satisfy the invariant,
above the geometric threshold, and let its base error not depend on the angle on the strip. Then
for every band `n`, chart point `p` of the strip, angles `θ`, `θ'` and component `i`, the
difference of the chart residual at `(p, θ)` and `(p, θ')` is the sum over the labels of the
differences of the residual blocks, plus the difference of the Gaussian error.

Why it matters: the mean part of the residual and two of the three stored errors drop out of
the difference, so a lower bound for the oscillation needs only the blocks and the Gaussian
error.
Proof idea: the decomposition of the chart residual (Proposition 9.3) at the two angles. The
mean part and the alias error depend on the chart point only, and the base error does not
depend on the angle by hypothesis. -/
theorem fullResidual_sub (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (hbase : ∀ n (p : Point), p ∈ SelectedInitialization.geometry.strip.domain → ∀ θ i,
      x.state.errors.base n (p, θ) i = x.state.errors.base n (p, 0) i)
    {n : ℕ} {p : Point} (hp : p ∈ SelectedInitialization.geometry.strip.domain) (θ θ' : ℝ)
    (i : Fin 3) :
    LiftedMeanResidual.fullResidual (SelectedPrimary.commonContext B) x.state n (p, θ) i -
        LiftedMeanResidual.fullResidual (SelectedPrimary.commonContext B) x.state n (p, θ') i =
      (∑ l ∈ x.coefficients.labels n,
        ((source x l).oscillation n (p, θ) i - (source x l).oscillation n (p, θ') i)) +
        (x.state.errors.gaussian n (p, θ) i - x.state.errors.gaussian n (p, θ') i) := by
  have hreg := extraction_regular H n (fun _ _ _ _ hne ↦ blocks_disjoint H hN n hne)
  have h1 := fullResidual_decomposition H hreg (z := (p, θ)) ⟨hp, mem_univ _⟩ i
  have h2 := fullResidual_decomposition H hreg (z := (p, θ')) ⟨hp, mem_univ _⟩ i
  have halias := H.representation.alias_eq_lift H.aliasCoefficients
  rw [h1, h2, Finset.sum_sub_distrib]
  simp only [ExcludedErrors.total, Pi.add_apply, halias, hbase n p hp θ i, hbase n p hp θ' i]
  ring

/-- For a cycle state with the invariant: off the carrier of a label, on the cycle domain, its
residual block has zero oscillation. -/
theorem source_oscillation_eq_zero (H : Invariant σ x) (k : Index B N0) (n : ℕ) {p : Point}
    (hp : p ∈ SelectedInitialization.geometry.domain) (hk : p ∉ labelCarrier k n) (θ : ℝ) :
    (source x k).oscillation n (p, θ) = 0 :=
  oscillation_eq_zero_of_coefficients _ n (p, θ) fun i j ↦
    congrFun ((HarmonicSourceSupport.residualSource_zero_germ_on
      (SelectedPrimary.commonContext B) x.state (x.coefficients.blocks k)
      (x.coefficients.gaussian k) (x.coefficients.aliasCoefficients k)
      SelectedInitialization.geometry.domain_open (labelCarrier_closed k) (H.inputSupport k) j n
      hp hk).eq_of_nhds) i

/-- For a cycle state with the invariant: off the carrier of a label, on the cycle domain, the
Gaussian coefficient field of the label does not depend on the angle. -/
theorem gaussianField_sub_eq_zero (H : Invariant σ x) (k : Index B N0) (n : ℕ) {p : Point}
    (hp : p ∈ SelectedInitialization.geometry.domain) (hk : p ∉ labelCarrier k n) (θ θ' : ℝ)
    (i : Fin 3) :
    coefficientField (x.coefficients.blocks k) (x.coefficients.gaussian k) n (p, θ) i -
      coefficientField (x.coefficients.blocks k) (x.coefficients.gaussian k) n (p, θ') i = 0 := by
  have hzero : ∀ j : ℤ, j ≠ 0 → x.coefficients.gaussian k n i j p = 0 := by
    intro j hj
    have he := ((H.inputSupport k).gaussian n i) j hj p hp hk
    rwa [HarmonicResidual.realCoefficients_eq_self (H.realCoefficients.gaussian k n i)] at he
  simp only [coefficientField, field_eq_zero_mode _ _ _ _ hzero, sub_self]

/-- **One label.** Under the hypotheses of `fullResidual_sub`, at a chart point `p` of the strip
in the carrier of a label `l` that is active in band `n`, the difference of the chart residual
at two angles is the difference of the residual block of `l` plus the difference of the Gaussian
coefficient field of `l`.

Why it matters: in the carrier of one label the oscillation is that of one wave, so the lower
bound of its Gaussian coefficient is not cancelled by other labels.
Proof idea: `fullResidual_sub`; above the geometric threshold the carriers of distinct labels
are disjoint on the strip, and off its carrier a label has no oscillating part
(`source_oscillation_eq_zero`, `gaussianField_sub_eq_zero`). -/
theorem fullResidual_sub_label (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (hbase : ∀ n (p : Point), p ∈ SelectedInitialization.geometry.strip.domain → ∀ θ i,
      x.state.errors.base n (p, θ) i = x.state.errors.base n (p, 0) i)
    {n : ℕ} {l : Index B N0} (hl : l ∈ x.coefficients.labels n) {p : Point}
    (hp : p ∈ SelectedInitialization.geometry.strip.domain) (hc : p ∈ labelCarrier l n)
    (θ θ' : ℝ) (i : Fin 3) :
    LiftedMeanResidual.fullResidual (SelectedPrimary.commonContext B) x.state n (p, θ) i -
        LiftedMeanResidual.fullResidual (SelectedPrimary.commonContext B) x.state n (p, θ') i =
      ((source x l).oscillation n (p, θ) i - (source x l).oscillation n (p, θ') i) +
        (coefficientField (x.coefficients.blocks l) (x.coefficients.gaussian l) n (p, θ) i -
          coefficientField (x.coefficients.blocks l) (x.coefficients.gaussian l) n (p, θ') i) := by
  have hpd := SelectedInitialization.geometry.strip_subset hp
  rw [fullResidual_sub H hN hbase hp θ θ' i, H.representation.gaussian, H.representation.gaussian,
    ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem l hl (fun k _ hkl ↦ by
      have hk := notMem_labelCarrier hN (Ne.symm hkl) hp hc
      rw [source_oscillation_eq_zero H k n hpd hk θ, source_oscillation_eq_zero H k n hpd hk θ']
      simp),
    Finset.sum_eq_single_of_mem l hl (fun k _ hkl ↦
      gaussianField_sub_eq_zero H k n hpd (notMem_labelCarrier hN (Ne.symm hkl) hp hc) θ θ' i)]

/-- **The residual blocks in the wave class, uniformly in the angle.** For a cycle state with the
invariant at accuracy `σ` there are `C ≥ 0` and `k` such that, for every label `l`, band `n`,
chart point `p` of the strip, angle `θ` and component `i`, the residual block of `l` is at most
`C εₙ^(1/2+σ) growthₙ(p)ᵏ √(ζ p) P_l n p` in modulus, with `P_l` the envelope of the label.

Why it matters: the bound keeps the envelope `P_l` of the label, which is also a factor of the
main term; a bound without the envelope would be of no use against a main term of size
`exp (-C n²)`.
Proof idea: each harmonic of the block lies in the wave class by the invariant; there are
finitely many harmonics, and a harmonic field is at most the sum of the moduli of its
coefficients (`norm_field_le`). -/
theorem exists_source_majorant (H : Invariant σ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (l : Index B N0) (n : ℕ) (p : Point),
      p ∈ SelectedInitialization.geometry.strip.domain → ∀ (θ : ℝ) (i : Fin 3),
      |(source x l).oscillation n (p, θ) i| ≤
        WeightedClasses.majorant SelectedInitialization.geometry.strip
          (fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
            SelectedInitialization.envelope l n p) (1 / 2 + σ) C k n p := by
  classical
  -- One constant and one degree for each component and each harmonic.
  have hb : ∀ (i : Fin 3) (j : ℤ), ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (l : Index B N0) (n : ℕ)
      (p : Point), p ∈ SelectedInitialization.geometry.strip.domain →
      ‖(source x l).velocity n i j p‖ ≤
        WeightedClasses.majorant SelectedInitialization.geometry.strip
          (fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
            SelectedInitialization.envelope l n p) (1 / 2 + σ) C k n p := by
    intro i j
    by_cases hj : j = 0
    · subst hj
      refine ⟨0, le_rfl, 0, fun l n p _ ↦ ?_⟩
      rw [show (source x l).velocity n i 0 = 0 from
        HarmonicResidual.residualBlock_zero_mode _ _ _ _ _ _ _]
      simp [WeightedClasses.majorant]
    · obtain ⟨C, hC, k, hk⟩ := (H.residual i j hj).bounds 0
      refine ⟨C, hC, k, fun l n p hp ↦ ?_⟩
      have h := hk l n p hp 0 le_rfl
      rwa [norm_iteratedFDeriv_zero] at h
  choose C hC k hk using hb
  set M := x.coefficients.residualBand with hM
  refine ⟨∑ i : Fin 3, ∑ j ∈ modes M, C i j,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC i j,
    ∑ i : Fin 3, ∑ j ∈ modes M, k i j, fun l n p hp θ i ↦ ?_⟩
  set s := SelectedInitialization.geometry.strip with hs
  set w : ℝ := Real.sqrt (s.zeta p) * SelectedInitialization.envelope l n p with hw
  have hw0 : 0 ≤ w :=
    mul_nonneg (Real.sqrt_nonneg _) (SelectedInitialization.envelope_nonneg l n p)
  have hε : 0 < s.epsilon n ^ (1 / 2 + σ) := Real.rpow_pos_of_pos (s.epsilon_pos n) _
  have hg : 1 ≤ s.growth n p := s.one_le_growth n p
  have hsupp : ((source x l).velocity n i).support ⊆ modes M := fun j hj ↦
    mem_modes ((H.sourceBand l).1 n i j hj)
  -- Each harmonic is below the common majorant with its own constant.
  have hterm : ∀ j ∈ modes M, ‖(source x l).velocity n i j p‖ ≤
      C i j * s.epsilon n ^ (1 / 2 + σ) * s.growth n p ^ (∑ i : Fin 3, ∑ j ∈ modes M, k i j) *
        w := by
    intro j hj
    have hkle : k i j ≤ ∑ i : Fin 3, ∑ j ∈ modes M, k i j :=
      (Finset.single_le_sum (f := fun j ↦ k i j) (fun _ _ ↦ Nat.zero_le _) hj).trans
        (Finset.single_le_sum (f := fun i ↦ ∑ j ∈ modes M, k i j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i))
    refine (hk i j l n p hp).trans ?_
    unfold WeightedClasses.majorant
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hg hkle) (mul_nonneg (hC i j) hε.le)) hw0
  have hCi : ∑ j ∈ modes M, C i j ≤ ∑ i : Fin 3, ∑ j ∈ modes M, C i j :=
    Finset.single_le_sum (f := fun i ↦ ∑ j ∈ modes M, C i j)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC i j) (Finset.mem_univ i)
  calc
    |(source x l).oscillation n (p, θ) i| ≤
        ‖HarmonicFields.field ((source x l).velocity n i) ((source x l).frequency n)
          ((source x l).phase n) ((source x l).angularFrequency n) (p, θ)‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ∑ j ∈ modes M, ‖(source x l).velocity n i j p‖ := norm_field_le _ _ _ _ hsupp p θ
    _ ≤ ∑ j ∈ modes M, C i j * s.epsilon n ^ (1 / 2 + σ) *
        s.growth n p ^ (∑ i : Fin 3, ∑ j ∈ modes M, k i j) * w := Finset.sum_le_sum hterm
    _ = (∑ j ∈ modes M, C i j) * s.epsilon n ^ (1 / 2 + σ) *
        s.growth n p ^ (∑ i : Fin 3, ∑ j ∈ modes M, k i j) * w := by
      simp only [Finset.sum_mul]
    _ ≤ (∑ i : Fin 3, ∑ j ∈ modes M, C i j) * s.epsilon n ^ (1 / 2 + σ) *
        s.growth n p ^ (∑ i : Fin 3, ∑ j ∈ modes M, k i j) * w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCi hε.le) (pow_nonneg (s.growth_nonneg n p) _)) hw0

end Invariant

/-! ## The stage-zero state -/

section Initial

variable {B N0 : ℕ}

/-- On the strip the base error of the stage-zero state does not depend on the angle.

Why it matters: it is the hypothesis `hbase` of `fullResidual_sub` at stage zero.
Proof idea: the base error of the stage-zero state is the error of the base flow, which does
not depend on the angle (`SelectedBaseResidual.baseError_angle_eq`). -/
theorem initial_base_angle (B N0 : ℕ) (n : ℕ) (p : Point)
    (hp : p ∈ SelectedInitialization.geometry.strip.domain) (θ : ℝ) (i : Fin 3) :
    (SelectedInitialization.initialCycleState B N0).state.errors.base n (p, θ) i =
      (SelectedInitialization.initialCycleState B N0).state.errors.base n (p, 0) i := by
  change (SelectedInitialization.initialState B N0).errors.base n (p, θ) i =
    (SelectedInitialization.initialState B N0).errors.base n (p, 0) i
  rw [(SelectedInitialization.initialState_error_components B N0).1]
  exact SelectedBaseResidual.baseError_angle_eq SelectedPrimary.certificate
    SelectedPrimary.modulation SelectedPrimary.upper B n
    (SelectedInitialization.radius_pos B p hp) (SelectedInitialization.strip_time p hp) θ i

/-- The coefficient of the Gaussian cutoff error of label `l` in band `n` at the chart point `p`:
the excluded slot error `(D_fast ψ) a` of the cutoff `ψ` and the uncut amplitude `a` of the
primary piece of the label, with zero source, at angle zero. The Gaussian error of the label is
`Re (E e^{iφ})` with this `E` (`gaussianBlock_oscillation`). -/
def gaussianCoefficient (l : Index B N0) (n : ℕ) (p : Point) : HarmonicCalculus.ComplexVector :=
  LinearWaveBounds.excludedSlotError (SelectedInitialization.primaryPiece l).directions
    (SelectedInitialization.primaryPiece l).cutoff
    (SelectedInitialization.primaryPiece l).coefficients.amplitude 0 n (p, 0)

/-- The Gaussian error of label `l` at the chart point `p` and angle `θ` is
`Re (E_i e^{i(k Φ(p) + kp θ)})`, with `E = gaussianCoefficient l n p`, `k` and `Φ` the frequency
and phase of the label and `kp` its angular frequency. -/
theorem gaussianBlock_oscillation (l : Index B N0) (n : ℕ) (p : Point) (θ : ℝ) (i : Fin 3) :
    (SelectedInitialization.gaussianBlock l).oscillation n (p, θ) i =
      (gaussianCoefficient l n p i * HarmonicFields.character 1
        ((SelectedInitialization.primaryPiece l).coefficients.frequency n *
            SelectedInitialMean.phase l n p +
          (SelectedInitialMean.angularMode l n : ℝ) * θ)).re :=
  ErrorHarmonics.pairedBlock_evaluation 1 _ _ _ _ n (p, θ) i

end Initial

/-! ## From the chart coefficient to native coordinates -/

section Native

variable {B N0 : ℕ}

/-- **The chart coefficient in native coordinates.** If the copy `k` of the chart point `p` of
band `n` has its torus coordinates in the core of the clock window of the label, the Gaussian
coefficient at `p` is the coefficient scale of order `2A + 1/2` times the native Gaussian error at
the copy point.

Why it matters: the lower bound of the Gaussian error is proved in the native coordinates of
the label (`NavierStokes.GaussianError`); this identity carries it to the chart.
Proof idea: the two sides agree near the point, by the germ identity of the library for the
chart Gaussian error. -/
theorem gaussianCoefficient_eq_native (l : Index B N0) (n : ℕ) (k : TorusInverse.Frequency)
    {p : Point}
    (hcore : (SelectedPrimaryDynamics.copyPoint l.2 l.1 n k (p, 0)).2 ∈
      (SelectedPrimary.clockWindow l.1).core) :
    gaussianCoefficient l n p =
      SelectedPrimaryBounds.coefficientScale
          (2 * CoordinateAlgebra.A SelectedPrimary.h + 1 / 2) (l.2, l.1) n •
        SelectedInitialExcluded.nativeGaussian (l.2, l.1)
          (SelectedPrimaryDynamics.copyPoint l.2 l.1 n k (p, 0)) :=
  (chartGaussian_germ (l.2, l.1) n k hcore).self_of_nhds

/-- **The Gaussian coefficient from below.** Let `y = (q, (ξ, v))` be the copy `k` of the chart
point `p` of band `n` for the label `l = (L, j)`. If the torus coordinates of `y` lie in the core
of the clock window and `y` satisfies the hypotheses of
`GaussianError.norm_nativeGaussian_zero_ge`, then the
component of index zero of the Gaussian coefficient at `p` satisfies
`scale · |ψ'(v)| · amplitudeFloor(q) · |mask(q) · cutoff(ξ)| · pulseFactor · P(v) ≤ ‖E_0‖`, with
`scale` the coefficient scale of order `2A + 1/2`, `ψ` the slot cutoff and `P` the reference
envelope of the label.

Why it matters: this is the main term of the oscillation: the switch-on term `ψ' a` of the
cutoff, bounded below by explicit factors.
Proof idea: `gaussianCoefficient_eq_native` and the lower bound
`GaussianError.norm_nativeGaussian_zero_ge` of the native Gaussian error. -/
theorem norm_gaussianCoefficient_ge (l : Index B N0) (n : ℕ) (k : TorusInverse.Frequency)
    {p : Point}
    (hcore : (SelectedPrimaryDynamics.copyPoint l.2 l.1 n k (p, 0)).2 ∈
      (SelectedPrimary.clockWindow l.1).core)
    (hq : (SelectedPrimaryDynamics.copyPoint l.2 l.1 n k (p, 0)).1 ∈
      PositiveRepresentatives.positivePart
        (AlignedProfileSpectralCone.referenceSet SelectedPrimary.nominal))
    (hcell : (SelectedPrimaryDynamics.copyPoint l.2 l.1 n k (p, 0)).1 ∈
      (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
        (SelectedPrimary.choice B N0).prepared.N).carrier l.1)
    (hrad : PrimaryTargetBounds.profileRadius SelectedPrimary.h
        (SelectedPrimaryDynamics.copyPoint l.2 l.1 n k (p, 0)).1 ∈
      Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal))
    (hlarge : GaussianError.LargeLabel B N0 l.1)
    (hclock : |(SelectedPrimaryDynamics.copyPoint l.2 l.1 n k (p, 0)).2.2 /
        (SelectedPrimary.phases B N0 0).L l.1 - 1 / 2| ≤ 1 / 3) :
    SelectedPrimaryBounds.coefficientScale
          (2 * CoordinateAlgebra.A SelectedPrimary.h + 1 / 2) (l.2, l.1) n *
        (|deriv (GaussianTailFlat.slotCutoff ((SelectedPrimary.phases B N0 0).L l.1))
            (SelectedPrimaryDynamics.copyPoint l.2 l.1 n k (p, 0)).2.2| *
          (GaussianError.amplitudeFloor B N0 l.1
              (SelectedPrimaryDynamics.copyPoint l.2 l.1 n k (p, 0)).1 *
            |SelectedPrimary.spatialMask l.1
                (SelectedPrimaryDynamics.copyPoint l.2 l.1 n k (p, 0)).1 *
              PartitionedCovariance.cutoff SelectedPrimary.slots.radius
                (SelectedPrimaryDynamics.copyPoint l.2 l.1 n k (p, 0)).2.1| *
            (GaussianError.pulseFactor B N0 *
              SelectedPrimaryBounds.pulseEnvelope (l.2, l.1)
                (SelectedPrimaryDynamics.copyPoint l.2 l.1 n k (p, 0)).2.2))) ≤
      ‖gaussianCoefficient l n p 0‖ := by
  have hscale := SelectedPrimaryBounds.coefficientScale_pos
    (2 * CoordinateAlgebra.A SelectedPrimary.h + 1 / 2)
    ((l.2, l.1) : SelectedPrimaryBounds.SignedLabel B N0) n
  rw [gaussianCoefficient_eq_native l n k hcore, Pi.smul_apply, Complex.real_smul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale]
  exact mul_le_mul_of_nonneg_left
    (GaussianError.norm_nativeGaussian_zero_ge
      ((l.2, l.1) : SelectedPrimaryBounds.SignedLabel B N0) hq hcell hrad hlarge hclock) hscale.le

end Native

/-! ## Real inequalities for the comparison of scales -/

/-- Four factors and a nonnegative weight: a product of lower bounds is a lower bound. -/
private theorem main_ge {a a' b b' c c' d d' w : ℝ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c')
    (hd : d ≤ d') (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d) (hw : 0 ≤ w) :
    a * (b * (c * d * w)) ≤ a' * (b' * (c' * d' * w)) :=
  mul_le_mul ha
    (mul_le_mul hb
      (mul_le_mul_of_nonneg_right (mul_le_mul hc hd hd0 (hc0.trans hc)) hw)
      (mul_nonneg (mul_nonneg hc0 hd0) hw) (hb0.trans hb))
    (mul_nonneg hb0 (mul_nonneg (mul_nonneg hc0 hd0) hw)) (ha0.trans ha)

/-- If `x < A / (2 K + 1)` with `x, K ≥ 0`, then `2 K x ≤ A`. -/
theorem two_mul_mul_le_of_lt_div {A K x : ℝ} (hK : 0 ≤ K) (hx : x < A / (2 * K + 1)) (hx0 : 0 ≤ x) :
    2 * K * x ≤ A := by
  have hd : 0 < 2 * K + 1 := by linarith
  have h1 : x * (2 * K + 1) < A := (lt_div_iff₀ hd).1 hx
  have h2 : x * (2 * K + 1) = 2 * K * x + x := by ring
  linarith

/-- **Absorption.** If the main term is at least `A e₂ P / s`, the error at most
`K e₂ e₅ sᵏ P` and `2 K sᵏ⁺¹ e₅ ≤ A`, then twice the main term minus twice the error is at least
`A e₂ P / s`. -/
private theorem absorb {A K s e₂ e₅ P : ℝ} {k : ℕ} (hs : 0 < s) (he₂ : 0 ≤ e₂) (hP : 0 ≤ P)
    (hsmall : 2 * K * (s ^ (k + 1) * e₅) ≤ A) {main err : ℝ}
    (hmain : A * e₂ / s * P ≤ main) (herr : err ≤ K * (e₂ * e₅) * s ^ k * P) :
    A * e₂ / s * P ≤ 2 * main - 2 * err := by
  have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have hT : 0 ≤ e₂ / s * P := mul_nonneg (div_nonneg he₂ hs.le) hP
  have h1 : 2 * (K * (e₂ * e₅) * s ^ k * P) = 2 * K * (s ^ (k + 1) * e₅) * (e₂ / s * P) := by
    linear_combination (-(2 * K * e₂ * e₅ * s ^ k * P)) * hss
  have h2 : 2 * K * (s ^ (k + 1) * e₅) * (e₂ / s * P) ≤ A * (e₂ / s * P) :=
    mul_le_mul_of_nonneg_right hsmall hT
  have h3 : A * (e₂ / s * P) = A * e₂ / s * P := by ring
  linarith

/-- A positive constant `c` is at least `exp (-γ s)` for every `s ≥ 1`, with
`γ = max 0 (-log c)`. -/
theorem exp_le_const {c : ℝ} (hc : 0 < c) {s : ℝ} (hs : 1 ≤ s) :
    Real.exp (-(max 0 (-Real.log c) * s)) ≤ c := by
  have hm : -Real.log c ≤ max 0 (-Real.log c) := le_max_right _ _
  have h0 : 0 ≤ max 0 (-Real.log c) := le_max_left _ _
  have h1 := mul_le_mul_of_nonneg_left hs h0
  calc
    Real.exp (-(max 0 (-Real.log c) * s)) ≤ Real.exp (Real.log c) :=
      Real.exp_le_exp.2 (by linarith)
    _ = c := Real.exp_log hc

/-- For `s ≥ 1`: if `A ≥ exp (-(γ s))`, `e₂ ≥ exp (-(η s))` and `P ≥ exp (-(ρ s))`, then
`A e₂ / s · P ≥ exp (-((γ + η + ρ + 1) s))`. A product of three factors, each at least an
exponential in `s`, divided by `s`, is at least one exponential in `s`. -/
theorem exp_neg_le_mul_div_mul {A e₂ s P γ η ρ : ℝ} (hs : 1 ≤ s)
    (hA : Real.exp (-(γ * s)) ≤ A) (he : Real.exp (-(η * s)) ≤ e₂)
    (hP : Real.exp (-(ρ * s)) ≤ P) :
    Real.exp (-((γ + η + ρ + 1) * s)) ≤ A * e₂ / s * P := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hA0 : 0 ≤ A := (Real.exp_nonneg _).trans hA
  have he0 : 0 ≤ e₂ := (Real.exp_nonneg _).trans he
  have hsplit : Real.exp (-((γ + η + ρ + 1) * s)) =
      Real.exp (-(γ * s)) * Real.exp (-(η * s)) * Real.exp (-s) * Real.exp (-(ρ * s)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have h3 : A * e₂ / s * P = A * e₂ * (1 / s) * P := by ring
  have hinv : Real.exp (-s) ≤ 1 / s := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hs0 (by linarith [Real.add_one_le_exp s])
  rw [hsplit, h3]
  exact mul_le_mul
    (mul_le_mul (mul_le_mul hA he (Real.exp_nonneg _) hA0) hinv
      (Real.exp_nonneg _) (mul_nonneg hA0 he0))
    hP (Real.exp_nonneg _) (mul_nonneg (mul_nonneg hA0 he0) (one_div_pos.2 hs0).le)

/-- `exp (-(h log 2 / 2) n²) ≤ εₙ^(1/2)`, with `εₙ = 2^(-h n)` the band scale. -/
private theorem exp_le_epsilon_half (n : ℕ) :
    Real.exp (-(SelectedPrimary.h * Real.log 2 / 2 * ChartScales.S n)) ≤
      ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) := by
  have hh : 0 < SelectedPrimary.h := SelectedPrimary.outgoing.data.h_pos
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  have he : ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) =
      Real.exp (Real.log 2 * (-(n : ℝ) * (SelectedPrimary.h * (1 / 2)))) := by
    rw [ChartScales.epsilon, ← Real.rpow_mul (ChartScales.Q_pos n).le]
    change ((2 : ℝ) ^ (-(n : ℝ))) ^ (SelectedPrimary.h * (1 / 2)) = _
    rw [← Real.rpow_mul zero_le_two, Real.rpow_def_of_pos two_pos]
  rw [he]
  apply Real.exp_le_exp.2
  unfold ChartScales.S
  linarith [mul_le_mul_of_nonneg_left hn (mul_pos hh hlog).le]

/-! ## The lower bound at good points -/

section Bands

variable {B N0 : ℕ}

/-- The copy `k` of the chart point `p` of band `n` in the native coordinates `(q, (ξ, v))` of the
label `l`, at angle zero: slow point `q`, transverse coordinate `ξ` and clock `v`. -/
abbrev nativeCopy (l : Index B N0) (n : ℕ) (k : TorusInverse.Frequency) (p : Point) :
    SelectedSignedGeometry.Native :=
  SelectedPrimaryDynamics.copyPoint l.2 l.1 n k (p, 0)

/-- The band of a label that is active in band `n` lies in the common window of `n`. -/
theorem active_levels {n : ℕ} {l : Index B N0}
    (hl : l ∈ (SelectedInitialization.initialCycleState B N0).coefficients.labels n) :
    BaseChartJets.cellBand l.1 ∈ CorrectionInitialization.CommonWindow.levels n := by
  have hl' : l ∈ SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n := hl
  have hm := (SelectedPrimary.mem_activeLabels SelectedPrimary.standardRegion n l.1 l.2).mp hl'
  obtain ⟨m, hm, hgrid⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨g, _, he⟩ := Finset.mem_image.mp hgrid
  have he' := congrArg Prod.fst he
  change m = BaseChartJets.cellBand l.1 at he'
  exact he' ▸ hm

/-- The band `m` of a label that is active in band `n` satisfies `n ≤ m + 4` and `m ≤ n + 4`.

Why it matters: the scales of the label and of the band then differ by bounded factors, so
bounds in the band of the label are bounds in terms of `n`.
Proof idea: the band of an active label lies in the common window of `n` (`active_levels`). -/
theorem active_distance {n : ℕ} {l : Index B N0}
    (hl : l ∈ (SelectedInitialization.initialCycleState B N0).coefficients.labels n) :
    n ≤ BaseChartJets.cellBand l.1 + 4 ∧ BaseChartJets.cellBand l.1 ≤ n + 4 :=
  CorrectionInitialization.CommonWindow.distance (active_levels hl)

/-- **The envelope at a copy point.** For a label `l` that is active in band `n` and a chart
point `p` whose copy `k` has its torus coordinates in the core of the clock window, the envelope
of `l` at `p` is the reference envelope of the label at the clock of the copy. -/
theorem envelope_eq_pulseEnvelope {n : ℕ} {l : Index B N0}
    (hl : l ∈ (SelectedInitialization.initialCycleState B N0).coefficients.labels n)
    (k : TorusInverse.Frequency) {p : Point}
    (hcore : (nativeCopy l n k p).2 ∈ (SelectedPrimary.clockWindow l.1).core) :
    SelectedInitialization.envelope l n p =
      SelectedPrimaryBounds.pulseEnvelope (l.2, l.1) (nativeCopy l n k p).2.2 := by
  have hpoint : nativeCopy l n k p =
      SelectedPrimaryBounds.copyPoint (l.2, l.1) n k (SelectedSignedGeometry.meanEquiv.symm p) :=
    SelectedPrimary.chart_nativePoint l.2 l.1 n
      (CorrectionInitialization.CommonWindow.index_le (active_levels hl)) k p
  have hcell : SelectedSignedGeometry.meanEquiv.symm p ∈
      (SelectedPrimaryBounds.copyCells (l.2, l.1)).carrier n k := by
    rw [hpoint] at hcore
    exact hcore
  rw [hpoint]
  exact SelectedPrimaryBounds.envelope_copy (l.2, l.1) n k hcell

/-- The slot length of a label of band `m ≤ n + 4` is at most `50 r₀ T_g n²`, for `n ≥ 1`, with
`r₀` the slot radius. -/
theorem length_le (L : SelectedPrimary.Label B N0) {n : ℕ} (hn : 1 ≤ n)
    (h2 : BaseChartJets.cellBand L ≤ n + 4) :
    (SelectedPrimary.phases B N0 0).L L ≤
      50 * SelectedPrimary.slots.radius * ChartScales.Tg * ChartScales.S n := by
  have hr := SelectedPrimary.slots.radius_pos
  have hTg := ChartScales.Tg_pos
  have hlen : (SelectedPrimary.phases B N0 0).L L ≤
      2 * SelectedPrimary.slots.radius * ChartScales.Tg *
        ChartScales.S (BaseChartJets.cellBand L) :=
    (ChartScales.slotLength_bounds SelectedPrimary.slots.radius SelectedPrimary.h hr.le
      SelectedPrimary.outgoing.data.h_pos.le (SeedLowerBound.selected_four_le B N0 L)).2
  have h3 : 2 * SelectedPrimary.slots.radius * ChartScales.Tg *
        ChartScales.S (BaseChartJets.cellBand L) ≤
      2 * SelectedPrimary.slots.radius * ChartScales.Tg * (25 * ChartScales.S n) :=
    mul_le_mul_of_nonneg_left (SelectedSignedGeometry.S_window_le hn h2)
      (mul_nonneg (mul_nonneg zero_le_two hr.le) hTg.le)
  linarith

/-- The rate `ρ` of the lower bound `exp (-ρ n²) ≤ P` of the reference envelopes of the labels
near band `n`: `u · referenceMaxSlope M u · 50 r₀ T_g / 18`, with `M`, `u` the constants of the
prepared geometry and `r₀` the slot radius. -/
def envelopeRate (B N0 : ℕ) : ℝ :=
  (SelectedPrimary.choice B N0).prepared.u *
      GaussianEnvelope.referenceMaxSlope (SelectedPrimary.choice B N0).prepared.M
        (SelectedPrimary.choice B N0).prepared.u *
    (50 * SelectedPrimary.slots.radius * ChartScales.Tg) / 18

/-- The rate `envelopeRate` is nonnegative. -/
theorem envelopeRate_nonneg (B N0 : ℕ) : 0 ≤ envelopeRate B N0 := by
  have hM := zero_lt_one.trans_le (SelectedPrimary.choice B N0).prepared.one_le_M
  have hκ := PulseSeed.mul_referenceMaxSlope_nonneg hM.le (SelectedPrimary.choice B N0).prepared.u
  have hr := SelectedPrimary.slots.radius_pos
  have hT := ChartScales.Tg_pos
  exact div_nonneg (mul_nonneg hκ (by positivity)) (by norm_num)

/-- **The reference envelope from below in terms of the band.** For a signed label of band
`m ≤ n + 4`, `n ≥ 1`, and a clock `v` in the middle two thirds of the slot,
`exp (-envelopeRate · n²) ≤ P v`. -/
theorem exp_neg_le_pulseEnvelope (l : SelectedPrimaryBounds.SignedLabel B N0) {n : ℕ}
    (hn : 1 ≤ n) (h2 : BaseChartJets.cellBand l.2 ≤ n + 4) {v : ℝ}
    (hclock : |v / (SelectedPrimary.phases B N0 0).L l.2 - 1 / 2| ≤ 1 / 3) :
    Real.exp (-(envelopeRate B N0 * ChartScales.S n)) ≤
      SelectedPrimaryBounds.pulseEnvelope l v := by
  have hell : 0 < (SelectedPrimary.phases B N0 0).L l.2 :=
    (SelectedPrimary.phases B N0 0).L_pos l.2
  have hwin : |v - (SelectedPrimary.phases B N0 l.1).L l.2 / 2| ≤
      (SelectedPrimary.phases B N0 l.1).L l.2 / 3 := by
    change |v - (SelectedPrimary.phases B N0 0).L l.2 / 2| ≤
      (SelectedPrimary.phases B N0 0).L l.2 / 3
    obtain ⟨h3, h4⟩ := abs_le.1 hclock
    have h5 : (1 : ℝ) / 6 ≤ v / (SelectedPrimary.phases B N0 0).L l.2 := by linarith
    have h6 : v / (SelectedPrimary.phases B N0 0).L l.2 ≤ 5 / 6 := by linarith
    have h7 := (le_div_iff₀ hell).1 h5
    have h8 := (div_le_iff₀ hell).1 h6
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine le_trans (Real.exp_le_exp.2 ?_) (GaussianError.exp_le_pulseEnvelope l hwin)
  have hM := zero_lt_one.trans_le (SelectedPrimary.choice B N0).prepared.one_le_M
  have hκ := PulseSeed.mul_referenceMaxSlope_mono
    (SeedLowerBound.selected_lam_mem B N0 l.1 l.2).2 (SelectedPrimary.choice B N0).prepared.u
  have hκM := PulseSeed.mul_referenceMaxSlope_nonneg hM.le
    (SelectedPrimary.choice B N0).prepared.u
  have hprod := mul_le_mul hκ (length_le l.2 hn h2) hell.le hκM
  change -(envelopeRate B N0 * ChartScales.S n) ≤
    -((SelectedPrimary.choice B N0).prepared.u *
      GaussianEnvelope.referenceMaxSlope ((SelectedPrimary.phases B N0 l.1).lam l.2)
        (SelectedPrimary.choice B N0).prepared.u) *
      (SelectedPrimary.phases B N0 0).L l.2 / 18
  unfold envelopeRate
  linarith [hprod]

/-- **The amplitude floor in terms of the band.** For a label of band `m` with `n ≤ m + 4` and
`m ≤ n + 4` and a slow point `q` with moving weight at least `c ≥ 0`:
`εₙ^(1/2) · √(inverseLower · c) / 2^(2h) ≤ amplitudeFloor q`. -/
theorem amplitudeFloor_ge (L : SelectedPrimary.Label B N0) {n : ℕ}
    (h1 : n ≤ BaseChartJets.cellBand L + 4) (h2 : BaseChartJets.cellBand L ≤ n + 4) {c : ℝ}
    (hc : 0 ≤ c) {q : PhaseCalculus.Slow}
    (hq : c ≤ PrimaryTargetBounds.movingWeight SelectedPrimary.nominal q) :
    ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
        (Real.sqrt ((SelectedPrimary.choice B N0).inverseLower * c) /
          SelectedSignedGeometry.powerBound (-(SelectedPrimary.h * (1 / 2)))) ≤
      GaussianError.amplitudeFloor B N0 L q := by
  have hpb := zero_lt_one.trans_le
    (SelectedSignedGeometry.powerBound_one (-(SelectedPrimary.h * (1 / 2))))
  have hlow := (SelectedPrimary.choice B N0).inverseLower_pos
  have hε : ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) /
      SelectedSignedGeometry.powerBound (-(SelectedPrimary.h * (1 / 2))) ≤
      Real.sqrt (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand L)) := by
    rw [Real.sqrt_eq_rpow, div_le_iff₀ hpb]
    linarith [SelectedPrimaryBounds.epsilon_power_window h2 h1 (1 / 2)]
  have hS : (1 : ℝ) ≤ Real.sqrt (ChartScales.S (BaseChartJets.cellBand L)) := by
    refine Real.one_le_sqrt.2 ?_
    have h4 : (4 : ℝ) ≤ BaseChartJets.cellBand L := by
      exact_mod_cast SeedLowerBound.selected_four_le B N0 L
    unfold ChartScales.S
    exact one_le_pow₀ (by linarith)
  have hroot : Real.sqrt ((SelectedPrimary.choice B N0).inverseLower * c) ≤
      Real.sqrt ((SelectedPrimary.choice B N0).inverseLower *
        Real.sqrt (ChartScales.S (BaseChartJets.cellBand L)) *
        PrimaryTargetBounds.movingWeight SelectedPrimary.nominal q) := by
    apply Real.sqrt_le_sqrt
    have h3 : (SelectedPrimary.choice B N0).inverseLower * c ≤
        (SelectedPrimary.choice B N0).inverseLower *
          Real.sqrt (ChartScales.S (BaseChartJets.cellBand L)) * c :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hlow.le hS) hc
    exact h3.trans (mul_le_mul_of_nonneg_left hq (mul_nonneg hlow.le (Real.sqrt_nonneg _)))
  unfold GaussianError.amplitudeFloor
  calc
    _ = ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) /
          SelectedSignedGeometry.powerBound (-(SelectedPrimary.h * (1 / 2))) *
        Real.sqrt ((SelectedPrimary.choice B N0).inverseLower * c) := by ring
    _ ≤ _ := mul_le_mul hε hroot (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The radial weight of the strip is at most one. -/
theorem strip_zeta_le_one (p : Point) : SelectedInitialization.geometry.strip.zeta p ≤ 1 := by
  have h : ∀ cL cR L x : ℝ, 0 ≤ cL → 0 ≤ cR → WeightedRadialPrimitive.zeta cL cR L x ≤ 1 :=
    fun cL cR L x hL hR ↦ by
      unfold WeightedRadialPrimitive.zeta
      exact (mul_le_mul (FlatCutoff.edge_le_one hL _) (FlatCutoff.edge_le_one hR _)
        (FlatCutoff.edge_nonneg _ _) zero_le_one).trans_eq (mul_one 1)
  exact h _ _ _ _ SelectedInitialization.geometry.left_pos.le
    SelectedInitialization.geometry.right_pos.le

/-- **Good points.** `GoodPoint B N0 M n l p k` collects what the lower bound of the oscillation
needs from a chart point `p` of band `n`, a label `l` and a lattice copy `k`, with
`(q, (ξ, v)) = nativeCopy l n k p`: the hypotheses of `norm_gaussianCoefficient_ge` other than
the band condition on the label, the slope of the slot cutoff at the clock `v`, and
bounds by one constant `M` for the mask, the moving weight and the growth factor. The growth
factor is `max 1 n² · max 1 (1 / δ)` with `δ` the edge distance of the strip, so for `n ≥ 1` the
last bound says that `M ≥ 1` and that the edge distance of `p` is at least `1 / M`. Every large
band contains such a point for one `M`, at the graph point of a space-time point
(`NavierStokes.PhysicalOscillation.exists_goodPoint_graph`). -/
structure GoodPoint (B N0 : ℕ) (M : ℝ) (n : ℕ) (l : Index B N0) (p : Point)
    (k : TorusInverse.Frequency) : Prop where
  /-- The label is active in band `n`. -/
  active : l ∈ (SelectedInitialization.initialCycleState B N0).coefficients.labels n
  /-- The chart point lies in the strip. -/
  strip : p ∈ SelectedInitialization.geometry.strip.domain
  /-- The chart point lies in the carrier of the label. -/
  carrier : p ∈ labelCarrier l n
  /-- The torus coordinates of the copy lie in the core of the clock window. -/
  core : (nativeCopy l n k p).2 ∈ (SelectedPrimary.clockWindow l.1).core
  /-- The slow point of the copy lies in the positive part of the reference set. -/
  positive : (nativeCopy l n k p).1 ∈ PositiveRepresentatives.positivePart
    (AlignedProfileSpectralCone.referenceSet SelectedPrimary.nominal)
  /-- The slow point of the copy lies in the chart carrier of the label. -/
  cell : (nativeCopy l n k p).1 ∈ (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
    (SelectedPrimary.choice B N0).prepared.N).carrier l.1
  /-- The profile radius of the copy lies strictly between the two edge radii. -/
  radius : PrimaryTargetBounds.profileRadius SelectedPrimary.h (nativeCopy l n k p).1 ∈
    Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)
  /-- The clock of the copy lies in the middle two thirds of the slot. -/
  clock : |(nativeCopy l n k p).2.2 / (SelectedPrimary.phases B N0 0).L l.1 - 1 / 2| ≤ 1 / 3
  /-- The slot cutoff has slope at least `15 / (2 ell)` at the clock of the copy. -/
  slope : 15 / (2 * (SelectedPrimary.phases B N0 0).L l.1) ≤
    |deriv (GaussianTailFlat.slotCutoff ((SelectedPrimary.phases B N0 0).L l.1))
      (nativeCopy l n k p).2.2|
  /-- The spatial mask times the transverse cutoff is at least `1 / M` in absolute value at the
  copy. -/
  mask : 1 / M ≤ |SelectedPrimary.spatialMask l.1 (nativeCopy l n k p).1 *
    PartitionedCovariance.cutoff SelectedPrimary.slots.radius (nativeCopy l n k p).2.1|
  /-- The moving weight is at least `1 / M` at the slow point of the copy. -/
  weight : 1 / M ≤
    PrimaryTargetBounds.movingWeight SelectedPrimary.nominal (nativeCopy l n k p).1
  /-- The growth factor of the strip is at most `M n²` at the chart point. -/
  growth : SelectedInitialization.geometry.strip.growth n p ≤ M * ChartScales.S n

/-- The constant `A` of the main term at a good point with constant `M`:
`15 / (100 r₀ T_g) · √(inverseLower / M) · (1 / M) · pulseFactor`, divided by
`powerBound (2 A_h + 1/2) · powerBound (-h / 2)`, with `powerBound e = 2^(4 |e|)`,
`A_h = CoordinateAlgebra.A h` and `r₀` the slot radius. -/
def mainConstant (B N0 : ℕ) (M : ℝ) : ℝ :=
  1 / SelectedSignedGeometry.powerBound (2 * CoordinateAlgebra.A SelectedPrimary.h + 1 / 2) *
      (15 / (2 * (50 * SelectedPrimary.slots.radius * ChartScales.Tg))) *
      (Real.sqrt ((SelectedPrimary.choice B N0).inverseLower * (1 / M)) /
        SelectedSignedGeometry.powerBound (-(SelectedPrimary.h * (1 / 2)))) *
      (1 / M) * GaussianError.pulseFactor B N0

/-- The constant of the main term is positive. -/
theorem mainConstant_pos {M : ℝ} (hM : 0 < M) : 0 < mainConstant B N0 M := by
  have h1 := zero_lt_one.trans_le
    (SelectedSignedGeometry.powerBound_one (2 * CoordinateAlgebra.A SelectedPrimary.h + 1 / 2))
  have h2 := zero_lt_one.trans_le
    (SelectedSignedGeometry.powerBound_one (-(SelectedPrimary.h * (1 / 2))))
  have h3 := SelectedPrimary.slots.radius_pos
  have h4 := ChartScales.Tg_pos
  have h5 := (SelectedPrimary.choice B N0).inverseLower_pos
  unfold mainConstant
  exact mul_pos (mul_pos (mul_pos (mul_pos (one_div_pos.2 h1)
    (div_pos (by norm_num) (mul_pos two_pos (mul_pos (mul_pos (by norm_num) h3) h4))))
    (div_pos (Real.sqrt_pos.2 (mul_pos h5 (one_div_pos.2 hM))) h2)) (one_div_pos.2 hM))
    (GaussianError.pulseFactor_pos B N0)

/-- **The main term at a good point.** At a good point of band `n ≥ 1` with constant `M > 0`, the
lower bound of `norm_gaussianCoefficient_ge` is at least `A εₙ^(1/2) P(v) / n²`, with
`A = mainConstant B N0 M` and `P(v)` the reference envelope at the clock of the copy. -/
theorem goodPoint_main_ge {M : ℝ} (hM : 0 < M) {n : ℕ} (hn : 1 ≤ n) {l : Index B N0}
    {p : Point} {k : TorusInverse.Frequency} (hg : GoodPoint B N0 M n l p k) :
    mainConstant B N0 M * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) /
          ChartScales.S n *
        SelectedPrimaryBounds.pulseEnvelope (l.2, l.1) (nativeCopy l n k p).2.2 ≤
      SelectedPrimaryBounds.coefficientScale
          (2 * CoordinateAlgebra.A SelectedPrimary.h + 1 / 2) (l.2, l.1) n *
        (|deriv (GaussianTailFlat.slotCutoff ((SelectedPrimary.phases B N0 0).L l.1))
            (nativeCopy l n k p).2.2| *
          (GaussianError.amplitudeFloor B N0 l.1 (nativeCopy l n k p).1 *
            |SelectedPrimary.spatialMask l.1 (nativeCopy l n k p).1 *
              PartitionedCovariance.cutoff SelectedPrimary.slots.radius
                (nativeCopy l n k p).2.1| *
            (GaussianError.pulseFactor B N0 *
              SelectedPrimaryBounds.pulseEnvelope (l.2, l.1) (nativeCopy l n k p).2.2))) := by
  obtain ⟨h1, h2⟩ := active_distance hg.active
  have hr := SelectedPrimary.slots.radius_pos
  have hTg := ChartScales.Tg_pos
  have hs : 0 < ChartScales.S n := ChartScales.S_pos hn
  have hε := ChartScales.epsilon_pos SelectedPrimary.h n
  have hell : 0 < (SelectedPrimary.phases B N0 0).L l.1 :=
    (SelectedPrimary.phases B N0 0).L_pos l.1
  have hP := GaussianError.pulseEnvelope_pos (B := B) (N0 := N0) (l.2, l.1)
    (nativeCopy l n k p).2.2
  have hpb₁ := zero_lt_one.trans_le
    (SelectedSignedGeometry.powerBound_one (2 * CoordinateAlgebra.A SelectedPrimary.h + 1 / 2))
  have hpb₂ := zero_lt_one.trans_le
    (SelectedSignedGeometry.powerBound_one (-(SelectedPrimary.h * (1 / 2))))
  have hlen := length_le l.1 hn h2
  have ha : 1 / SelectedSignedGeometry.powerBound
        (2 * CoordinateAlgebra.A SelectedPrimary.h + 1 / 2) ≤
      SelectedPrimaryBounds.coefficientScale
        (2 * CoordinateAlgebra.A SelectedPrimary.h + 1 / 2) (l.2, l.1) n :=
    SelectedSignedGeometry.dyadic_ratioPower_lower h1 h2 _
  have hb : 15 / (2 * (50 * SelectedPrimary.slots.radius * ChartScales.Tg)) / ChartScales.S n ≤
      |deriv (GaussianTailFlat.slotCutoff ((SelectedPrimary.phases B N0 0).L l.1))
        (nativeCopy l n k p).2.2| := by
    refine le_trans ?_ hg.slope
    rw [div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos two_pos hell) (by linarith)
  have hc := amplitudeFloor_ge l.1 h1 h2 (one_div_pos.2 hM).le hg.weight
  have hb0 : 0 ≤ 15 / (2 * (50 * SelectedPrimary.slots.radius * ChartScales.Tg)) /
      ChartScales.S n :=
    div_nonneg (div_nonneg (by norm_num)
      (mul_pos two_pos (mul_pos (mul_pos (by norm_num) hr) hTg)).le) hs.le
  have hmain := main_ge ha hb hc hg.mask (one_div_pos.2 hpb₁).le hb0
    (mul_nonneg (Real.rpow_nonneg hε.le _) (div_nonneg (Real.sqrt_nonneg _) hpb₂.le))
    (one_div_pos.2 hM).le (mul_pos (GaussianError.pulseFactor_pos B N0) hP).le
  refine le_trans (le_of_eq ?_) hmain
  unfold mainConstant
  ring

/-- **The error term at a good point, for every order.** At a good point of band `n` with
constant `M > 0`, the majorant of order `1/2 + δ` with the envelope of the label, constant
`C ≥ 0` and degree `k₀`, is at most `C M^k₀ εₙ^(1/2) εₙ^δ n^(2k₀) P(v)`, with `P(v)` the
reference envelope at the clock of the copy.

Why it matters: the error term has the factors `εₙ^(1/2) P(v)` of the main term and the extra
factor `εₙ^δ n^(2k₀)`, which tends to zero as the band grows.
Proof idea: at a good point the growth factor is at most `M n²`, the radial weight is at most
one, and the envelope of the label is the reference envelope at the clock
(`envelope_eq_pulseEnvelope`). -/
theorem goodPoint_majorant_le_of_order {M : ℝ} (hM : 0 < M) (δ : ℝ) {n : ℕ} {l : Index B N0}
    {p : Point} {k : TorusInverse.Frequency} (hg : GoodPoint B N0 M n l p k) {C : ℝ}
    (hC : 0 ≤ C) (k₀ : ℕ) :
    WeightedClasses.majorant SelectedInitialization.geometry.strip
        (fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
          SelectedInitialization.envelope l n p) (1 / 2 + δ) C k₀ n p ≤
      C * M ^ k₀ *
            (ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
              ChartScales.epsilon SelectedPrimary.h n ^ δ) *
          ChartScales.S n ^ k₀ *
        SelectedPrimaryBounds.pulseEnvelope (l.2, l.1) (nativeCopy l n k p).2.2 := by
  have hε := ChartScales.epsilon_pos SelectedPrimary.h n
  have hS : 0 ≤ ChartScales.S n := sq_nonneg _
  have hP := GaussianError.pulseEnvelope_pos (B := B) (N0 := N0) (l.2, l.1)
    (nativeCopy l n k p).2.2
  have hpow : SelectedInitialization.geometry.strip.growth n p ^ k₀ ≤
      (M * ChartScales.S n) ^ k₀ :=
    pow_le_pow_left₀ (SelectedInitialization.geometry.strip.growth_nonneg n p) hg.growth k₀
  have hroot : Real.sqrt (SelectedInitialization.geometry.strip.zeta p) ≤ 1 :=
    (Real.sqrt_le_sqrt (strip_zeta_le_one p)).trans_eq Real.sqrt_one
  have h0 : 0 ≤ C * (ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
      ChartScales.epsilon SelectedPrimary.h n ^ δ) :=
    mul_nonneg hC (mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hε.le _))
  unfold WeightedClasses.majorant
  change C * ChartScales.epsilon SelectedPrimary.h n ^ ((1 : ℝ) / 2 + δ) *
      SelectedInitialization.geometry.strip.growth n p ^ k₀ *
      (Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
        SelectedInitialization.envelope l n p) ≤ _
  rw [envelope_eq_pulseEnvelope hg.active k hg.core, Real.rpow_add hε]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow h0)
    (mul_le_mul_of_nonneg_right hroot hP.le) (mul_nonneg (Real.sqrt_nonneg _) hP.le)
    (mul_nonneg h0 (pow_nonneg (mul_nonneg hM.le hS) _))) (le_of_eq ?_)
  ring

/-- The constant `C` of the lower bound `exp (-C n²)` at good points with constant `M`:
`max 0 (-log A) + h log 2 / 2 + envelopeRate + 1` with `A = mainConstant B N0 M`. It does not
depend on the stage. -/
def boundConstant (B N0 : ℕ) (M : ℝ) : ℝ :=
  max 0 (-Real.log (mainConstant B N0 M)) + SelectedPrimary.h * Real.log 2 / 2 +
    envelopeRate B N0 + 1

/-- The constant of the lower bound is at least one. -/
theorem one_le_boundConstant (B N0 : ℕ) (M : ℝ) : 1 ≤ boundConstant B N0 M := by
  have h1 : (0 : ℝ) ≤ max 0 (-Real.log (mainConstant B N0 M)) := le_max_left _ _
  have h2 : 0 ≤ SelectedPrimary.h * Real.log 2 / 2 :=
    div_nonneg (mul_nonneg SelectedPrimary.outgoing.data.h_pos.le
      (Real.log_pos one_lt_two).le) (by norm_num)
  unfold boundConstant
  linarith [envelopeRate_nonneg B N0]

/-- **From a majorant to the lower bound at good points.** Let `R` be a function of the band,
the chart point with its angle, and the component. Suppose that for some `δ > 0`, `C₀ ≥ 0` and
`k₀`, at every chart point `p` of the strip in the carrier of a label `l` that is active in band
`n` there are angles with
`2 ‖E_0‖ - 2 C₀ εₙ^(1/2 + δ) growthₙ(p)^k₀ √(ζ p) P_l n p ≤ R n (p, θ) 0 - R n (p, θ') 0`, where
`E = gaussianCoefficient l n p`. Then for every `M > 0` there is `N` such that, for every band
`n ≥ N` and every good point with constant `M`, there are angles with
`exp (-C n²) ≤ R n (p, θ) 0 - R n (p, θ') 0`, with `C = boundConstant B N0 M`. The constant `C`
does not depend on `R`, `δ`, `C₀`, `k₀`; the threshold `N` does.

Why it matters: it is the comparison of scales in a form that serves every stage of the
iteration with one constant `C`; `NavierStokes.StageOscillation` applies it with `R` the chart
residual of a stage.
Proof idea: at a good point the main term is at least `A εₙ^(1/2) P / n²` (`goodPoint_main_ge`)
and the error at most `C₀ M^k₀ εₙ^(1/2) εₙ^δ n^(2k₀) P` (`goodPoint_majorant_le_of_order`). In
large bands `εₙ^δ` times a power of `n²` is small, so the error is absorbed. Each of the
factors `A`, `εₙ^(1/2)`, `P` and `1 / n²` is at least `exp (-c n²)` for its own `c`. -/
theorem exists_goodPoint_oscillation_ge_of_majorant {M : ℝ} (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ)
    {R : ℕ → Point × ℝ → Fin 3 → ℝ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (k₀ : ℕ)
    (hosc : ∀ (n : ℕ) (l : Index B N0),
      l ∈ (SelectedInitialization.initialCycleState B N0).coefficients.labels n →
      ∀ p : Point, p ∈ SelectedInitialization.geometry.strip.domain → p ∈ labelCarrier l n →
      ∃ θ θ' : ℝ,
        2 * ‖gaussianCoefficient l n p 0‖ -
            2 * WeightedClasses.majorant SelectedInitialization.geometry.strip
              (fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
                SelectedInitialization.envelope l n p) (1 / 2 + δ) C₀ k₀ n p ≤
          R n (p, θ) 0 - R n (p, θ') 0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (l : Index B N0) (p : Point) (k : TorusInverse.Frequency),
      GoodPoint B N0 M n l p k → ∃ θ θ' : ℝ,
        Real.exp (-(boundConstant B N0 M * (n : ℝ) ^ 2)) ≤ R n (p, θ) 0 - R n (p, θ') 0 := by
  obtain ⟨N₁, hN₁⟩ := GaussianError.exists_largeLabel B N0
  have hA := mainConstant_pos (B := B) (N0 := N0) hM
  have hK : 0 ≤ C₀ * M ^ k₀ := mul_nonneg hC₀ (pow_nonneg hM.le _)
  have hsmall := ChartScales.eventually_slow_power_epsilon_lt SelectedPrimary.h
    SelectedPrimary.outgoing.data.h_pos ((k₀ + 1 : ℕ) : ℝ) δ
    (mainConstant B N0 M / (2 * (C₀ * M ^ k₀) + 1)) hδ (div_pos hA (by linarith))
  -- The threshold: the error is small, `n ≥ 1`, and the labels of the band are large.
  obtain ⟨N, hN'⟩ := eventually_atTop.1
    ((hsmall.and (eventually_ge_atTop 1)).and (eventually_ge_atTop (N₁ + 4)))
  refine ⟨N, fun n hn l p k hg ↦ ?_⟩
  obtain ⟨⟨hsm, hn1⟩, hn4⟩ := hN' n hn
  have hlarge : GaussianError.LargeLabel B N0 l.1 := hN₁ l.1 (by
    have h4 := (active_distance hg.active).1
    omega)
  obtain ⟨θ, θ', hθ⟩ := hosc n l hg.active p hg.strip hg.carrier
  refine ⟨θ, θ', le_trans ?_ hθ⟩
  have hE := norm_gaussianCoefficient_ge l n k hg.core hg.positive hg.cell hg.radius hlarge
    hg.clock
  have hs1 : (1 : ℝ) ≤ ChartScales.S n := by
    unfold ChartScales.S
    exact one_le_pow₀ (by exact_mod_cast hn1)
  have hs0 : 0 < ChartScales.S n := zero_lt_one.trans_le hs1
  have hε := ChartScales.epsilon_pos SelectedPrimary.h n
  have hP := GaussianError.pulseEnvelope_pos (B := B) (N0 := N0) (l.2, l.1)
    (nativeCopy l n k p).2.2
  rw [Real.rpow_natCast] at hsm
  have hsmall' := two_mul_mul_le_of_lt_div hK hsm
    (mul_nonneg (pow_nonneg hs0.le _) (Real.rpow_nonneg hε.le _))
  -- The main term absorbs the error, and what is left is at least `exp (-C n²)`.
  have hlow := absorb hs0 (Real.rpow_nonneg hε.le _) hP.le hsmall'
    (goodPoint_main_ge hM hn1 hg) (goodPoint_majorant_le_of_order hM δ hg hC₀ k₀)
  have hexp : Real.exp (-(boundConstant B N0 M * (n : ℝ) ^ 2)) ≤
      mainConstant B N0 M * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) /
          ChartScales.S n *
        SelectedPrimaryBounds.pulseEnvelope (l.2, l.1) (nativeCopy l n k p).2.2 :=
    exp_neg_le_mul_div_mul hs1 (exp_le_const hA hs1) (exp_le_epsilon_half n)
      (exp_neg_le_pulseEnvelope (l.2, l.1) hn1 (active_distance hg.active).2 hg.clock)
  linarith

/-! ## A label with a large mask, and good points from native coordinates -/

/-- A sum of squares equal to one over a finite set with at most `K` nonzero terms has a term
at least `1 / K`. -/
private theorem exists_sq_ge {ι : Type*} (s : Finset ι) (f : ι → ℝ) {K : ℕ} (hK : 0 < K)
    (hcard : ∀ t ⊆ s, (∀ i ∈ t, f i ≠ 0) → t.card ≤ K) (hsum : ∑ i ∈ s, f i ^ 2 = 1) :
    ∃ i ∈ s, 1 / (K : ℝ) ≤ f i ^ 2 := by
  classical
  by_contra hex
  have hcon : ∀ i ∈ s, f i ^ 2 < 1 / (K : ℝ) := fun i hi ↦
    lt_of_not_ge fun hge ↦ hex ⟨i, hi, hge⟩
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hst : ∑ i ∈ s.filter (fun i ↦ f i ≠ 0), f i ^ 2 = ∑ i ∈ s, f i ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : f i = 0 <;> simp [hi]
  have hne : (s.filter (fun i ↦ f i ≠ 0)).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    rw [hemp, Finset.sum_empty, hsum] at hst
    exact zero_ne_one hst
  have hlt : ∑ i ∈ s.filter (fun i ↦ f i ≠ 0), f i ^ 2 <
      ∑ _i ∈ s.filter (fun i ↦ f i ≠ 0), 1 / (K : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ hcon i (Finset.mem_of_mem_filter i hi)
  rw [hst, hsum, Finset.sum_const, nsmul_eq_mul] at hlt
  have hc : ((s.filter (fun i ↦ f i ≠ 0)).card : ℝ) ≤ K :=
    Nat.cast_le.2 (hcard _ (Finset.filter_subset _ _) fun i hi ↦ (Finset.mem_filter.1 hi).2)
  have h2 := mul_le_mul_of_nonneg_right hc (one_div_pos.2 hK').le
  rw [mul_one_div_cancel hK'.ne'] at h2
  linarith

/-- The wave index of harmonic zero of a label of the selected construction. -/
private def waveIndex (L : SelectedPrimary.Label B N0) : PhysicalWaveSum.WaveIndex 0 :=
  (⟨PartitionedCovariance.signedLabel
      (PrimaryGeometryAssembly.label SelectedPrimary.nominal L) 0,
    SelectedPrimaryBounds.label_large ((0, L) : SelectedPrimaryBounds.SignedLabel B N0)⟩,
    ⟨0, by simp⟩)

/-- Distinct labels have distinct wave indices. -/
private theorem waveIndex_injective :
    Function.Injective (waveIndex (B := B) (N0 := N0)) := by
  intro L M h
  have h1 : SelectedPrimaryCovariance.signedLabelOf
        ((L, 0) : SelectedPrimary.Label B N0 × Fin 2) =
      SelectedPrimaryCovariance.signedLabelOf (M, 0) :=
    congrArg (fun I : PhysicalWaveSum.WaveIndex 0 ↦ I.1.val) h
  exact congrArg Prod.fst (SelectedPrimaryCovariance.signedLabelOf_injective h1)

/-- At a chart point of the strip at most `2250` labels have a nonzero mask at the native point:
the labels whose regions meet at a point have distinct colours. -/
private theorem card_mask_le (n : ℕ) {x : Point}
    (hx : x ∈ SelectedInitialization.geometry.strip.domain)
    (t : Finset (SelectedPrimary.Label B N0))
    (ht : ∀ L ∈ t,
      SelectedPrimary.spatialMask L (SelectedPrimaryCovariance.nativePoint n x L) ≠ 0) :
    t.card ≤ 2250 := by
  classical
  have hT := SelectedInitialization.strip_time x hx
  have hq : 0 < SelectedPrimary.physicalScale n x :=
    mul_pos (ChartScales.Q_pos n) (SelectedPrimary.standardRegion.chartQ_pos
      ((BaseContextAssembly.nativeStrip_mem SelectedPrimary.nominal
        SelectedPrimary.standardRegion x).mp hx).1)
  have hcard := PhysicalWaveSum.waveRegion_card_le
    (D := CoordinateAlgebra.D SelectedPrimary.h) (H := 0)
    (z := (SelectedPrimary.physicalScale n x, SelectedPrimary.physicalPosition n x)) hq
    (t.image waveIndex) (fun I hI ↦ by
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 hI
      have hm := ht L hL
      rw [SelectedPrimaryCovariance.nativePoint_mask n hT L] at hm
      exact PhysicalWaveSum.physicalMask_support_subset _ _ hm)
  rw [Finset.card_image_of_injective _ waveIndex_injective] at hcard
  exact hcard.trans (le_of_eq (by rfl))

/-- **A label with a large mask.** In every band `n` above the threshold of the prepared geometry
and at every chart point `x` of the strip, some label that is active in band `n` has a mask of
absolute value at least `√(1 / 2250)` at the native point of `x`: the squares of the masks sum
to one and at most `2250` of them are nonzero.

Why it matters: it gives a wave that is present with a definite weight at any chart point,
which is the mask bound of a good point; the number `2250` is the number of colours of the
slot system.
Proof idea: the squared masks form a partition of unity (`partitionFactor_eq_one`), and the
labels whose regions meet at a point have distinct colours, so at most `2250` masks are nonzero
there. -/
theorem exists_label_mask {n : ℕ} (hn : (SelectedPrimary.choice B N0).prepared.N + 1 ≤ n)
    {x : Point} (hx : x ∈ SelectedInitialization.geometry.strip.domain) :
    ∃ L ∈ SelectedPrimaryCovariance.unsignedLabels B N0 n, Real.sqrt (1 / 2250) ≤
      |SelectedPrimary.spatialMask L (SelectedPrimaryCovariance.nativePoint n x L)| := by
  have hsum : ∑ L ∈ SelectedPrimaryCovariance.unsignedLabels B N0 n,
      SelectedPrimary.spatialMask L (SelectedPrimaryCovariance.nativePoint n x L) ^ 2 = 1 :=
    SelectedPrimaryCovariance.partitionFactor_eq_one B N0 n hx
      (SelectedPrimaryCovariance.physicalScale_tail B N0 hn hx)
  obtain ⟨L, hL, hge⟩ := exists_sq_ge (SelectedPrimaryCovariance.unsignedLabels B N0 n)
    (fun L ↦ SelectedPrimary.spatialMask L (SelectedPrimaryCovariance.nativePoint n x L))
    (K := 2250) (by norm_num) (fun t _ ht ↦ card_mask_le n hx t ht) hsum
  refine ⟨L, hL, ?_⟩
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by simpa using hge)

/-- **A good point from its native coordinates.** Let `x` be a chart point of the strip, `n ≥ 1`
a band, `L` a label active in band `n` whose mask at the native point of `x` is at least `c > 0`
in absolute value, and `k` a lattice copy in which the torus coordinate of `x` has transverse
coordinate `0` and a clock `v` of the switch-on window with `ψ'(v) = 15 / (2 ell)`. If `M` bounds
`max 1 (1 / δ(x))`, `1 / (c |cutoff 0|)` and the inverse of the moving weight of `x`, then
`GoodPoint B N0 M n (L, 0) x k`.

Why it matters: it is the instance of `GoodPoint`: the predicate is satisfied as soon as the
native coordinates of the point are `(0, v)` with a clock `v` where the cutoff switches on.
`NavierStokes.PhysicalOscillation.exists_goodPoint_graph_near` finds such points.
Proof idea: each field of `GoodPoint` is checked from the native coordinates `(0, v)`, the
bound of the mask and the three bounds by `M`. -/
theorem goodPoint_of_native {n : ℕ} (hn : 1 ≤ n) {x : Point}
    (hx : x ∈ SelectedInitialization.geometry.strip.domain) {L : SelectedPrimary.Label B N0}
    (hL : L ∈ SelectedPrimaryCovariance.unsignedLabels B N0 n) {c : ℝ} (hc0 : 0 < c)
    (hc : c ≤ |SelectedPrimary.spatialMask L (SelectedPrimaryCovariance.nativePoint n x L)|)
    {M : ℝ} (hM1 : max 1 (SelectedInitialization.geometry.strip.delta x)⁻¹ ≤ M)
    (hM2 : 1 / (c * |PartitionedCovariance.cutoff SelectedPrimary.slots.radius 0|) ≤ M)
    (hM3 : 1 / PrimaryTargetBounds.movingWeight SelectedPrimary.nominal
      (BaseContextAssembly.slowCoordinates x) ≤ M)
    (k : TorusInverse.Frequency) {v : ℝ}
    (hv : v ∈ Ioo ((SelectedPrimary.phases B N0 0).L L / 6)
      (3 * (SelectedPrimary.phases B N0 0).L L / 10))
    (hd : deriv (GaussianTailFlat.slotCutoff ((SelectedPrimary.phases B N0 0).L L)) v =
      15 / (2 * (SelectedPrimary.phases B N0 0).L L))
    (hcoord : (SelectedPrimary.geometry 0 L).coordinates k (SelectedPrimary.toAbsolute n x).2 =
      ((0 : ℝ), v)) :
    GoodPoint B N0 M n (L, 0) x k := by
  have hr := SelectedPrimary.slots.radius_pos
  have hT := SelectedInitialization.strip_time x hx
  have hR : 0 < x.1 := BaseContextAssembly.nativeStrip_radius SelectedPrimary.nominal
    SelectedPrimary.standardRegion hx
  have hell : 0 < (SelectedPrimary.phases B N0 0).L L :=
    (SelectedPrimary.phases B N0 0).L_pos L
  have hMpos : 0 < M := zero_lt_one.trans_le ((le_max_left _ _).trans hM1)
  -- The mask is not zero, the cutoff is not zero at `0`, and the moving weight is positive.
  have hm : SelectedPrimary.spatialMask L (SelectedPrimaryCovariance.nativePoint n x L) ≠ 0 :=
    abs_pos.1 (hc0.trans_le hc)
  have hcut : 0 < |PartitionedCovariance.cutoff SelectedPrimary.slots.radius 0| := by
    have h0 : (0 : ℝ) ∈
        Function.support (PartitionedCovariance.cutoff SelectedPrimary.slots.radius) := by
      rw [PartitionedCovariance.cutoff_support hr]
      exact ⟨by linarith, hr⟩
    exact abs_pos.2 h0
  have hslow := SelectedPrimary.spatialMask_native_support L _ hm
  have hstrip := (BaseContextAssembly.nativeStrip_mem SelectedPrimary.nominal
    SelectedPrimary.standardRegion x).mp hx
  have hw : 0 < PrimaryTargetBounds.movingWeight SelectedPrimary.nominal
      (BaseContextAssembly.slowCoordinates x) := by
    unfold PrimaryTargetBounds.movingWeight
    exact WeightedRadialPrimitive.zeta_pos _ _ (WeightedRadialPrimitive.logPosition_mem
      (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal) hstrip.2)
  have hweq : PrimaryTargetBounds.movingWeight SelectedPrimary.nominal
        (SelectedPrimaryCovariance.nativePoint n x L) =
      PrimaryTargetBounds.movingWeight SelectedPrimary.nominal
        (BaseContextAssembly.slowCoordinates x) := by
    unfold PrimaryTargetBounds.movingWeight
    rw [SelectedPrimaryCovariance.nativePoint_profileRadius n hT hR L]
  have hs1 : (1 : ℝ) ≤ ChartScales.S n := by
    unfold ChartScales.S
    exact one_le_pow₀ (by exact_mod_cast hn)
  have hcellT : ((0 : ℝ), v) ∈ SelectedGaussianCoverage.sourceCell SelectedPrimary.slots.radius
      (ChartScales.slotLength SelectedPrimary.slots.radius SelectedPrimary.h
        (BaseChartJets.cellBand L)) 1 := by
    change ((0 : ℝ) ∈ Icc (-SelectedPrimary.slots.radius) SelectedPrimary.slots.radius) ∧
      v ∈ Icc ((SelectedPrimary.phases B N0 0).L L / 1 / 6)
        (5 * ((SelectedPrimary.phases B N0 0).L L / 1) / 6)
    exact ⟨⟨by linarith, hr.le⟩, ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
  -- The copy point is the native slow point of `x` with the torus coordinates `(0, v)`.
  have hy : nativeCopy ((L, 0) : Index B N0) n k x =
      (SelectedPrimaryCovariance.nativePoint n x L, ((0 : ℝ), v)) :=
    Prod.ext rfl hcoord
  -- The remaining fields of `GoodPoint`, in the order of the structure: the label is active,
  -- the carrier, the core, the positive part, the chart carrier, the profile radius, the clock,
  -- the slope of the cutoff, the mask, the moving weight and the growth factor.
  refine ⟨?_, hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hact : ((L, (0 : Fin 2)) : Index B N0) ∈
        SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n := by
      rw [SelectedPrimaryCovariance.activeLabels_product]
      exact Finset.mem_product.2 ⟨hL, Finset.mem_univ _⟩
    exact hact
  · have hmem : nativeCopy ((L, 0) : Index B N0) n k x ∈
        SelectedGaussianCoverage.sourceMaskCore SelectedPrimary.certificate
          SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared L := by
      rw [hy]
      exact Set.mk_mem_prod hslow hcellT
    exact (Exists.intro k hmem : ∃ k : TorusInverse.Frequency,
      nativeCopy ((L, 0) : Index B N0) n k x ∈
        SelectedGaussianCoverage.sourceMaskCore SelectedPrimary.certificate
          SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared L)
  · rw [hy]
    change ((0 : ℝ) ∈ Icc (-SelectedPrimary.slots.radius) SelectedPrimary.slots.radius) ∧
      v ∈ Icc (0 : ℝ) ((SelectedPrimary.phases B N0 0).L L)
    exact ⟨⟨by linarith, hr.le⟩, ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
  · rw [hy]
    exact SelectedPrimaryCovariance.nativePoint_reference n hx L hm
  · rw [hy]
    exact SelectedGaussianCoverage.slowMaskCore_inside SelectedPrimary.certificate
      SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared L hslow
      (SelectedPrimaryCovariance.nativePoint_time n hT L)
  · rw [hy]
    change PrimaryTargetBounds.profileRadius SelectedPrimary.h
        (SelectedPrimaryCovariance.nativePoint n x L) ∈
      Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)
    rw [SelectedPrimaryCovariance.nativePoint_profileRadius n hT hR L]
    exact hstrip.2
  · rw [hy]
    change |v / (SelectedPrimary.phases B N0 0).L L - 1 / 2| ≤ 1 / 3
    have h1 : (1 : ℝ) / 6 ≤ v / (SelectedPrimary.phases B N0 0).L L :=
      (le_div_iff₀ hell).2 (by linarith [hv.1])
    have h2 : v / (SelectedPrimary.phases B N0 0).L L ≤ 3 / 10 :=
      (div_le_iff₀ hell).2 (by linarith [hv.2])
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [hy]
    change 15 / (2 * (SelectedPrimary.phases B N0 0).L L) ≤
      |deriv (GaussianTailFlat.slotCutoff ((SelectedPrimary.phases B N0 0).L L)) v|
    rw [hd]
    exact le_abs_self _
  · rw [hy]
    change 1 / M ≤
      |SelectedPrimary.spatialMask L (SelectedPrimaryCovariance.nativePoint n x L) *
        PartitionedCovariance.cutoff SelectedPrimary.slots.radius 0|
    rw [abs_mul]
    exact ((one_div_le hMpos (mul_pos hc0 hcut)).2 hM2).trans
      (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
  · rw [hy]
    change 1 / M ≤ PrimaryTargetBounds.movingWeight SelectedPrimary.nominal
      (SelectedPrimaryCovariance.nativePoint n x L)
    rw [hweq]
    exact (one_div_le hMpos hw).2 hM3
  · have hgr : SelectedInitialization.geometry.strip.growth n x =
        max 1 (ChartScales.S n) *
          max 1 (SelectedInitialization.geometry.strip.delta x)⁻¹ := rfl
    rw [hgr, max_eq_right hs1]
    exact (mul_le_mul_of_nonneg_left hM1 (zero_le_one.trans hs1)).trans_eq (mul_comm _ _)

end Bands

end NavierStokes.ResidualOscillation
