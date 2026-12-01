/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Normed.Operator.Prod
public import NavierStokes.Analysis.Flat.Primitive.Factor
public import NavierStokes.Profiles.Radial.Primitives.Transport
public import NavierStokes.Analysis.Calculus.WeightedClasses

/-!
# Uniform flat-weight estimates for radial primitives

The mean coefficient class of Definition 6.4 measures radial vanishing by the flat edge weight `ζ`
and the capped distance `δ` of equation (6.23), written here in the logarithmic coordinate
`x = log(X/Xa)` on `(0, L)`. The compactly supported primitive of Section 8.2 preserves weighted
bounds `‖D^j f‖ ≤ A ζ δ^{-p}` at every fixed order. The estimates behind this are endpoint-uniform
bounds for the left and right primitives, the same bounds for the transport primitives in every
auxiliary shift `M v`, and the identification of the compactified operator with the past and future
integrals on the two edge collars. The constants are independent of the point approaching either
edge and of the shift.

## Main definitions

* `delta`, `zeta`, `weight`: the capped distance, the flat weight and the radial weight.
* `logStripData`: the annulus with its explicit weights as a `StripData`.

## Main results

* `left_primitive_uniform`, `right_primitive_uniform`: the endpoint-uniform primitive bounds.
* `transport_past_left_uniform`, `transport_future_right_uniform`: the transport primitives obey
  the edge estimates uniformly in the shift.
* `compact_jet_eq_past_on_left`, `compact_jet_eq_neg_future_on_right`: on the edge collars the
  compactified operator is the past or the negative future integral.
* `logStrip_majorant_eq`: the class majorant of `logStripData` is a band amplitude times the
  logarithmic radial weight.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Definition 6.4 and the proof of Lemma 8.2, Step 1: the weights (6.23) and the edge-uniform
  bounds for the primitives.
-/

public section

noncomputable section

namespace NavierStokes.WeightedRadialPrimitive

open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open FlatCutoff

/-- The capped edge distance `min{1, x, L - x}` of equation (6.23). -/
@[expose] def delta (L x : ℝ) : ℝ := min 1 (min x (L - x))
/-- The flat edge weight `edge cL x · edge cR (L - x)` of equation (6.23). -/
@[expose] def zeta (cL cR L x : ℝ) : ℝ := edge cL x * edge cR (L - x)
/-- The radial weight `ζ / δ^m`. -/
@[expose] def weight (cL cR L : ℝ) (m : ℕ) (x : ℝ) : ℝ := zeta cL cR L x / delta L x ^ m
/-- The one-sided weight `edge c x / x^m`. -/
def singleWeight (c : ℝ) (m : ℕ) (x : ℝ) : ℝ := edge c x / x ^ m

/-- The capped distance is positive inside `(0, L)`. -/
theorem delta_pos {L x : ℝ} (hx : x ∈ Ioo 0 L) : 0 < delta L x :=
  lt_min zero_lt_one (lt_min hx.1 (sub_pos.mpr hx.2))

/-- The capped distance is at most one. -/
theorem delta_le_one (L x : ℝ) : delta L x ≤ 1 := min_le_left _ _
/-- The capped distance is at most the distance to the left endpoint. -/
theorem delta_le_left (L x : ℝ) : delta L x ≤ x :=
  (min_le_right _ _).trans (min_le_left _ _)
/-- The capped distance is at most the distance to the right endpoint. -/
theorem delta_le_right (L x : ℝ) : delta L x ≤ L - x :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- The flat weight is positive inside `(0, L)`. -/
theorem zeta_pos (cL cR : ℝ) {L x : ℝ} (hx : x ∈ Ioo 0 L) : 0 < zeta cL cR L x :=
  mul_pos (edge_pos cL hx.1) (edge_pos cR (sub_pos.mpr hx.2))

/-- The flat weight is continuous. -/
theorem zeta_continuous {cL cR : ℝ} (hL : 0 < cL) (hR : 0 < cR) (L : ℝ) :
    Continuous (zeta cL cR L) :=
  (edge_contDiff hL : ContDiff ℝ ∞ _).continuous.mul
    ((edge_contDiff hR : ContDiff ℝ ∞ _).continuous.comp (continuous_const.sub continuous_id))

/-- The radial weight is positive inside `(0, L)`. -/
theorem weight_pos (cL cR : ℝ) (m : ℕ) {L x : ℝ} (hx : x ∈ Ioo 0 L) :
    0 < weight cL cR L m x := div_pos (zeta_pos cL cR hx) (pow_pos (delta_pos hx) m)

/-- The flat weight is below each radial weight, since `δ ≤ 1`. -/
private theorem zeta_le_weight (cL cR : ℝ) (m : ℕ) {L x : ℝ} (hx : x ∈ Ioo 0 L) :
    zeta cL cR L x ≤ weight cL cR L m x := by
  apply (le_div_iff₀ (pow_pos (delta_pos hx) m)).mpr
  exact mul_le_of_le_one_right (zeta_pos cL cR hx).le
    (pow_le_one₀ (delta_pos hx).le (delta_le_one L x))

/-- The one-sided weight is nonnegative. -/
private theorem singleWeight_nonneg (c : ℝ) (m : ℕ) (x : ℝ) : 0 ≤ singleWeight c m x := by
  by_cases hx : x ≤ 0
  · simp [singleWeight, edge_of_nonpos c hx]
  · exact div_nonneg (edge_nonneg c x) (pow_nonneg (le_of_not_ge hx) m)

/-- The one-sided weight is continuous. -/
private theorem singleWeight_continuous {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Continuous (singleWeight c m) := (edge_div_pow_contDiff hc m : ContDiff ℝ ∞ _).continuous

/-- Compactness of the transformed improper integral gives one constant
for the primitive, uniformly down to the flat endpoint. -/
private theorem single_primitive_uniform {c : ℝ} (hc : 0 < c) (m : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≤ R →
      intervalIntegral (singleWeight c m) 0 x volume ≤ C * singleWeight c m x := by
  have hF : Continuous (FlatPrimitiveFactor.factor c m (fun _ ↦ 1)) :=
    (FlatPrimitiveFactor.factor_contDiff hc m contDiff_const).continuous
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF.continuousOn : ContinuousOn _ (Icc (0 : ℝ) R))
  let C := max C₀ 0
  refine ⟨C * R ^ 3, mul_nonneg (le_max_right _ _) (pow_nonneg hR.le _), ?_⟩
  intro x hx hxR
  have hfac : FlatPrimitiveFactor.factor c m (fun _ ↦ 1) x ≤ C :=
    (le_abs_self _).trans ((hC₀ x ⟨hx.le, hxR⟩).trans (le_max_left _ _))
  have hid : intervalIntegral (singleWeight c m) 0 x volume =
      (singleWeight c m x * x ^ 3) * FlatPrimitiveFactor.factor c m (fun _ ↦ 1) x := by
    unfold singleWeight
    simpa only [FlatPrimitive.primitive, FlatPrimitive.integrand, FlatPrimitive.scale,
      singleWeight, mul_one] using
      FlatPrimitiveFactor.primitive_eq_scale_mul_factor c m (fun _ ↦ 1) hx
  rw [hid]
  calc
    _ ≤ (singleWeight c m x * x ^ 3) * C :=
      mul_le_mul_of_nonneg_left hfac
        (mul_nonneg (singleWeight_nonneg c m x) (pow_nonneg hx.le _))
    _ ≤ (singleWeight c m x * R ^ 3) * C := by
      apply mul_le_mul_of_nonneg_right _ (show 0 ≤ C from le_max_right _ _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxR 3) (singleWeight_nonneg c m x)
    _ = (C * R ^ 3) * singleWeight c m x := by ring

/-- On the left half of `(0, L)` the capped distance is `min{1, x}`. -/
theorem delta_left_half {L x : ℝ} (hx : x ≤ L / 2) : delta L x = min 1 x := by
  unfold delta
  rw [min_eq_left (by linarith : x ≤ L - x)]

/-- The two-edge weight on the left half is controlled by two integrable
single-edge weights. This includes all powers of the clipped edge distance. -/
private theorem weight_le_left_majorant {cL cR L x : ℝ} (hcR : 0 ≤ cR)
    (m : ℕ) (hx : 0 < x) (hxL : x ≤ L / 2) :
    weight cL cR L m x ≤ singleWeight cL 0 x + singleWeight cL m x := by
  have he : edge cL x * edge cR (L - x) ≤ edge cL x :=
    mul_le_of_le_one_right (edge_nonneg cL x) (edge_le_one hcR _)
  unfold weight zeta
  rw [delta_left_half hxL]
  by_cases hx1 : x ≤ 1
  · rw [min_eq_right hx1]
    exact (div_le_div_of_nonneg_right he (pow_nonneg hx.le m)).trans
      (le_add_of_nonneg_left (singleWeight_nonneg cL 0 x))
  · rw [min_eq_left (le_of_not_ge hx1), one_pow, div_one]
    have h0 : singleWeight cL 0 x = edge cL x := by simp [singleWeight]
    apply he.trans
    rw [h0]
    exact le_add_of_nonneg_right (singleWeight_nonneg cL m x)

/-- Reflecting `x ↦ L - x` swaps the two edge constants. -/
private theorem weight_reflect (cL cR L : ℝ) (m : ℕ) (x : ℝ) :
    weight cL cR L m (L - x) = weight cR cL L m x := by
  simp only [weight, zeta, delta, sub_sub_cancel, mul_comm, min_comm (L - x) x]

/-- Dividing by the opposite-edge value at the midpoint is a fixed constant,
independent of the variable tending to the left endpoint. -/
private theorem left_single_le_weight {cL cR L x : ℝ} (hcR : 0 ≤ cR)
    (m : ℕ) (hx : 0 < x) (hxL : x ≤ L / 2) :
    singleWeight cL m x ≤ (edge cR (L / 2))⁻¹ * weight cL cR L m x := by
  have hL : 0 < L := by linarith
  have hxi : x ∈ Ioo 0 L := ⟨hx, by linarith⟩
  have hδ : 0 < delta L x := delta_pos hxi
  have he : edge cR (L / 2) ≤ edge cR (L - x) := edge_mono hcR (by linarith)
  have hem : 0 < edge cR (L / 2) := edge_pos cR (half_pos hL)
  have hp : singleWeight cL m x ≤ edge cL x / delta L x ^ m :=
    div_le_div_of_nonneg_left (edge_nonneg cL x) (pow_pos hδ m)
      (pow_le_pow_left₀ hδ.le (delta_le_left L x) m)
  have hr : 1 ≤ edge cR (L - x) / edge cR (L / 2) :=
    (le_div_iff₀ hem).mpr (by simpa using he)
  refine hp.trans ?_
  calc
    edge cL x / delta L x ^ m ≤
        (edge cL x / delta L x ^ m) * (edge cR (L - x) / edge cR (L / 2)) :=
      le_mul_of_one_le_right (div_nonneg (edge_nonneg cL x) (pow_nonneg hδ.le m)) hr
    _ = (edge cR (L / 2))⁻¹ * weight cL cR L m x := by cas

/-- A continuous majorant of the radial weight on the whole line, built from one-sided weights. -/
def wholeMajorant (cL cR L : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  singleWeight cL 0 x + singleWeight cL m x +
    (singleWeight cR 0 (L - x) + singleWeight cR m (L - x))

/-- The radial weight is below the whole-line majorant inside `(0, L)`. -/
theorem weight_le_wholeMajorant {cL cR L x : ℝ} (hcL : 0 ≤ cL) (hcR : 0 ≤ cR)
    (m : ℕ) (hx : x ∈ Ioo 0 L) :
    weight cL cR L m x ≤ wholeMajorant cL cR L m x := by
  by_cases hh : x ≤ L / 2
  · exact (weight_le_left_majorant hcR m hx.1 hh).trans
      (le_add_of_nonneg_right (add_nonneg (singleWeight_nonneg cR 0 _)
        (singleWeight_nonneg cR m _)))
  · have hr := weight_le_left_majorant (cL := cR) hcL m (sub_pos.mpr hx.2)
      (show L - x ≤ L / 2 by linarith)
    rw [weight_reflect] at hr
    exact hr.trans (le_add_of_nonneg_left
      (add_nonneg (singleWeight_nonneg cL 0 _) (singleWeight_nonneg cL m _)))

/-- The whole-line majorant is continuous. -/
theorem wholeMajorant_continuous {cL cR : ℝ} (hcL : 0 < cL) (hcR : 0 < cR)
    (L : ℝ) (m : ℕ) : Continuous (wholeMajorant cL cR L m) :=
  ((singleWeight_continuous hcL 0).add (singleWeight_continuous hcL m)).add
    (((singleWeight_continuous hcR 0).add (singleWeight_continuous hcR m)).comp
      (continuous_const.sub continuous_id))

/-- A single global bound for the weighted envelope on the whole finite shell. -/
theorem weight_uniform_bound {cL cR : ℝ} (hcL : 0 < cL) (hcR : 0 < cR)
    (L : ℝ) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ Ioo (0 : ℝ) L, weight cL cR L m x ≤ D := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((wholeMajorant_continuous hcL hcR L m).continuousOn :
      ContinuousOn _ (Icc (0 : ℝ) L))
  refine ⟨max D 0, le_max_right _ _, ?_⟩
  intro x hx
  exact (weight_le_wholeMajorant hcL.le hcR.le m hx).trans
    ((le_abs_self _).trans ((hD x ⟨hx.1.le, hx.2.le⟩).trans (le_max_left _ _)))

/-- Away from both endpoints the radial weights have a positive lower bound, uniformly in `m`. -/
theorem middle_weight_lower_bound {cL cR L ρ : ℝ}
    (hcL : 0 < cL) (hcR : 0 < cR) (hρ : 0 < ρ) :
    ∃ d : ℝ, 0 < d ∧ ∀ m : ℕ, ∀ x ∈ Icc ρ (L - ρ), d ≤ weight cL cR L m x := by
  obtain ⟨d, hd, hb⟩ := IsCompact.exists_forall_le' (a := (0 : ℝ)) isCompact_Icc
    (zeta_continuous hcL hcR L).continuousOn
    (fun x (hx : x ∈ Icc ρ (L - ρ)) ↦ zeta_pos cL cR
      (show x ∈ Ioo 0 L from ⟨lt_of_lt_of_le hρ hx.1, by linarith [hx.2]⟩))
  refine ⟨d, hd, ?_⟩
  intro m x hx
  exact (hb x hx).trans (zeta_le_weight cL cR m
    ⟨lt_of_lt_of_le hρ hx.1, by linarith [hx.2]⟩)

section Integrals

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The left inverse estimate is uniform at the endpoint, with no loss of
the polynomial edge exponent. It applies to arbitrary Banach-valued sources. -/
private theorem left_primitive_uniform
    {cL cR L : ℝ} (hcL : 0 < cL) (hcR : 0 < cR) (hL : 0 < L) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ → V) (A : ℝ), 0 ≤ A →
      (∀ s ∈ Ioo (0 : ℝ) L, ‖f s‖ ≤ A * weight cL cR L m s) →
      ∀ x : ℝ, 0 < x → x ≤ L / 2 →
        ‖intervalIntegral f 0 x volume‖ ≤ K * A * weight cL cR L m x := by
  obtain ⟨K₀, hK₀, hb₀⟩ := single_primitive_uniform hcL 0 (half_pos hL)
  obtain ⟨Kₘ, hKₘ, hbₘ⟩ := single_primitive_uniform hcL m (half_pos hL)
  let R := (edge cR (L / 2))⁻¹
  have hR : 0 ≤ R := inv_nonneg.mpr (edge_nonneg _ _)
  have left_base_le_weight {x : ℝ} (hx : 0 < x) (hxL : x ≤ L / 2) :
      singleWeight cL 0 x ≤ (edge cR (L / 2))⁻¹ * weight cL cR L m x := by
    have hxi : x ∈ Ioo 0 L := ⟨hx, by linarith⟩
    have h0 := left_single_le_weight (cL := cL) hcR.le 0 hx hxL
    have hw : weight cL cR L 0 x ≤ weight cL cR L m x := by
      simpa only [weight, pow_zero, div_one] using zeta_le_weight cL cR m hxi
    exact h0.trans (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr (edge_nonneg _ _)))
  refine ⟨(K₀ + Kₘ) * R, mul_nonneg (add_nonneg hK₀ hKₘ) hR, ?_⟩
  intro f A hA hf x hx hxL
  let g : ℝ → ℝ := fun s ↦ A * (singleWeight cL 0 s + singleWeight cL m s)
  have hgc : Continuous g :=
    continuous_const.mul ((singleWeight_continuous hcL 0).add (singleWeight_continuous hcL m))
  have hgn : ∀ s, 0 ≤ g s := fun s ↦ mul_nonneg hA
    (add_nonneg (singleWeight_nonneg cL 0 s) (singleWeight_nonneg cL m s))
  have hbound : ∀ᵐ s ∂volume.restrict (uIoc 0 x), ‖f s‖ ≤ g s := by
    rw [uIoc_of_le hx.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsL : s < L := by linarith [hs.2]
    exact (hf s ⟨hs.1, hsL⟩).trans (mul_le_mul_of_nonneg_left
      (weight_le_left_majorant hcR.le m hs.1 (hs.2.trans hxL)) hA)
  have hi := intervalIntegral.norm_integral_le_abs_of_norm_le hbound (hgc.intervalIntegrable 0 x)
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg_of_forall hx.le hgn)] at hi
  calc
    ‖intervalIntegral f 0 x volume‖ ≤ intervalIntegral g 0 x volume := hi
    _ = A * (intervalIntegral (singleWeight cL 0) 0 x volume +
        intervalIntegral (singleWeight cL m) 0 x volume) := by
      dsimp only [g]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((singleWeight_continuous hcL 0).intervalIntegrable 0 x)
          ((singleWeight_continuous hcL m).intervalIntegrable 0 x)]
    _ ≤ A * (K₀ * singleWeight cL 0 x + Kₘ * singleWeight cL m x) :=
      mul_le_mul_of_nonneg_left (add_le_add (hb₀ x hx hxL) (hbₘ x hx hxL)) hA
    _ ≤ A * (K₀ * (R * weight cL cR L m x) + Kₘ * (R * weight cL cR L m x)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (left_base_le_weight hx hxL) hK₀)
          (mul_le_mul_of_nonneg_left (left_single_le_weight hcR.le m hx hxL) hKₘ)) hA
    _ = (K₀ + Kₘ) * R * A * weight cL cR L m x := by ring

/-- Reflection gives the corresponding endpoint-uniform right inverse bound. -/
private theorem right_primitive_uniform
    {cL cR L : ℝ} (hcL : 0 < cL) (hcR : 0 < cR) (hL : 0 < L) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ → V) (A : ℝ), 0 ≤ A →
      (∀ s ∈ Ioo (0 : ℝ) L, ‖f s‖ ≤ A * weight cL cR L m s) →
      ∀ x : ℝ, L / 2 ≤ x → x < L →
        ‖intervalIntegral f x L volume‖ ≤ K * A * weight cL cR L m x := by
  obtain ⟨K, hK, hb⟩ := left_primitive_uniform (V := V) hcR hcL hL m
  refine ⟨K, hK, ?_⟩
  intro f A hA hf x hxL hx
  have hg : ∀ s ∈ Ioo (0 : ℝ) L,
      ‖f (L - s)‖ ≤ A * weight cR cL L m s := by
    intro s hs
    have h := hf (L - s) ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩
    simpa only [weight_reflect] using h
  have h := hb (fun s ↦ f (L - s)) A hA hg (L - x) (sub_pos.mpr hx) (by linarith)
  simpa only [intervalIntegral.integral_comp_sub_left, sub_sub_cancel, sub_zero,
    weight_reflect] using h

end Integrals

/-! ### Pullback to logarithmic edge distances on a fixed positive annulus -/

/-- The logarithmic length `log(b/a)` of the annulus. -/
@[expose] def logLength (a b : ℝ) : ℝ := Real.log (b / a)
/-- The logarithmic distance `log(X/a)` from the inner edge. -/
@[expose] def logPosition (a X : ℝ) : ℝ := Real.log (X / a)
/-- The radial weight in the logarithmic coordinate of the annulus `(a, b)`. -/
@[expose] def logWeight (cL cR a b : ℝ) (m : ℕ) (X : ℝ) : ℝ :=
  weight cL cR (logLength a b) m (logPosition a X)

/-- The logarithmic length is positive. -/
theorem logLength_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) : 0 < logLength a b :=
  Real.log_pos ((one_lt_div ha).mpr hab)

/-- The logarithmic position of a point of `(a, b)` lies in `(0, log(b/a))`. -/
theorem logPosition_mem {a b X : ℝ} (ha : 0 < a) (hX : X ∈ Ioo a b) :
    logPosition a X ∈ Ioo 0 (logLength a b) :=
  ⟨Real.log_pos ((one_lt_div ha).mpr hX.1),
    Real.log_lt_log (div_pos (lt_trans ha hX.1) ha) (div_lt_div_of_pos_right hX.2 ha)⟩

/-- The inverse `s ↦ a e^s` of the logarithmic position. -/
def expCoordinate (a s : ℝ) : ℝ := a * Real.exp s

/-- `expCoordinate` inverts `logPosition` on positive radii. -/
theorem expCoordinate_logPosition {a X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    expCoordinate a (logPosition a X) = X := by cas

section LogIntegrals

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The pullback `X f(X)` of a radial function to the logarithmic coordinate, with the Jacobian `X`.
-/
def expPullback (a : ℝ) (f : ℝ → V) (s : ℝ) : V :=
  expCoordinate a s • f (expCoordinate a s)

/-- Change of variables, including the radial integration Jacobian. -/
private theorem expPullback_integral (a : ℝ) (f : ℝ → V) (hf : Continuous f) (l r : ℝ) :
    intervalIntegral (expPullback a f) l r volume =
      intervalIntegral f (expCoordinate a l) (expCoordinate a r) volume := by
  have hd : ∀ s ∈ uIcc l r, HasDerivAt (expCoordinate a) (expCoordinate a s) s :=
    fun s _ ↦ (Real.hasDerivAt_exp s).const_mul a
  exact intervalIntegral.integral_deriv_smul_comp hd
    (continuous_const.mul Real.continuous_exp).continuousOn hf

/-- A weighted bound on `f` gives a weighted bound on its logarithmic pullback, with the extra
factor `b`. -/
private theorem expPullback_bound {a b cL cR A : ℝ} (ha : 0 < a) (hab : a < b)
    (m : ℕ) (f : ℝ → V)
    (hf : ∀ X ∈ Ioo a b, ‖f X‖ ≤ A * logWeight cL cR a b m X) :
    ∀ s ∈ Ioo 0 (logLength a b),
      ‖expPullback a f s‖ ≤ (b * A) * weight cL cR (logLength a b) m s := by
  intro s hs
  have hbpos := lt_trans ha hab
  have hX : expCoordinate a s ∈ Ioo a b := by
    have hhi := Real.exp_lt_exp.mpr hs.2
    rw [logLength, Real.exp_log (div_pos hbpos ha)] at hhi
    exact ⟨lt_mul_of_one_lt_right ha (Real.one_lt_exp_iff.mpr hs.1), (lt_div_iff₀' ha).mp hhi⟩
  have hlog : logPosition a (expCoordinate a s) = s := by cas
  have hXpos := lt_trans ha hX.1
  unfold expPullback
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hXpos]
  have h := mul_le_mul hX.2.le (hf _ hX) (norm_nonneg _) hbpos.le
  simpa only [logWeight, hlog, mul_assoc] using h

/-- The entire weighted source has uniformly bounded mass on the positive
annulus. This also bounds every interior subinterval. -/
private theorem log_interval_primitive_uniform
    {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : ℝ → V) (A : ℝ), 0 ≤ A →
      (∀ X ∈ Ioo a b, ‖f X‖ ≤ A * logWeight cL cR a b m X) →
      ∀ l r : ℝ, a ≤ l → l ≤ r → r ≤ b →
        ‖intervalIntegral f l r volume‖ ≤ D * A := by
  obtain ⟨D, hD, hbound⟩ := weight_uniform_bound hcL hcR (logLength a b) m
  refine ⟨D * (b - a), mul_nonneg hD (sub_pos.mpr hab).le, ?_⟩
  intro f A hA hf l r hal hlr hrb
  have hb : ∀ X ∈ Ioo l r, ‖f X‖ ≤ A * D := by
    intro X hX
    have hXi : X ∈ Ioo a b := ⟨hal.trans_lt hX.1, hX.2.trans_le hrb⟩
    exact (hf X hXi).trans
      (mul_le_mul_of_nonneg_left (hbound _ (logPosition_mem ha hXi)) hA)
  rw [intervalIntegral.integral_of_le hlr, integral_Ioc_eq_integral_Ioo]
  have hi := norm_setIntegral_le_of_norm_le_const
    (by simp only [Real.volume_Ioo, ENNReal.ofReal_lt_top] : volume (Ioo l r) < ⊤) hb
  rw [Real.volume_real_Ioo_of_le hlr] at hi
  calc
    _ ≤ (A * D) * (r - l) := hi
    _ ≤ (A * D) * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA hD)
    _ = (D * (b - a)) * A := by ring

end LogIntegrals

/-! ### Physical cutoffs and auxiliary shifts -/

section PhysicalIntegrals

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Any fixed pair of interior physical plateau thresholds gives positive
logarithmic collars. This derives the collars from the endpoints. -/
theorem exists_log_plateau_width
    {a b c d : ℝ} (ha : 0 < a) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (χ : ℝ → ℝ) (hleft : ∀ X, X ≤ c → χ X = 0)
    (hright : ∀ X, d ≤ X → χ X = 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ logLength a b / 2 ∧
      (∀ s, s ≤ ρ → χ (expCoordinate a s) = 0) ∧
      (∀ s, logLength a b - ρ ≤ s → χ (expCoordinate a s) = 1) := by
  have hab : a < b := hac.trans (hcd.trans hdb)
  have hc := logPosition_mem ha (show c ∈ Ioo a b from ⟨hac, hcd.trans hdb⟩)
  have hd := logPosition_mem ha (show d ∈ Ioo a b from ⟨hac.trans hcd, hdb⟩)
  let ρ := min (logPosition a c) (min (logLength a b - logPosition a d) (logLength a b / 2))
  have hρ : 0 < ρ := lt_min hc.1 (lt_min (sub_pos.mpr hd.2) (half_pos (logLength_pos ha hab)))
  have hρc : ρ ≤ logPosition a c := min_le_left _ _
  have hρd : ρ ≤ logLength a b - logPosition a d :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hρL : ρ ≤ logLength a b / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, hρ, hρL, ?_, ?_⟩
  · intro s hs
    apply hleft
    calc
      expCoordinate a s ≤ expCoordinate a (logPosition a c) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hs.trans hρc)) ha.le
      _ = c := expCoordinate_logPosition ha (ha.trans hac)
  · intro s hs
    apply hright
    calc
      d = expCoordinate a (logPosition a d) :=
          (expCoordinate_logPosition ha (ha.trans (hac.trans hcd))).symm
      _ ≤ expCoordinate a s :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A source slice along the affine shifted radial characteristic. -/
def radialSlice (M : ℝ) (v : E) (f : ℝ × E → V) (z : ℝ × E) (s : ℝ) : V :=
  f (s, z.2 + (M * (s - z.1)) • v)

omit [NormedSpace ℝ V] in
/-- The source along a transport line, parametrized by the radius, is continuous. -/
private theorem radialSlice_continuous {f : ℝ × E → V} (hf : Continuous f)
    (M : ℝ) (v : E) (z : ℝ × E) : Continuous (radialSlice M v f z) :=
  hf.comp (continuous_id.prodMk
    (continuous_const.add
        ((continuous_const.mul (continuous_id.sub continuous_const)).smul continuous_const)))

end PhysicalIntegrals

/-! ### The transport operator -/

section Transport

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The uncorrected past primitive obeys the left weighted estimate uniformly
in every auxiliary shift. -/
theorem transport_past_left_uniform
    {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℝ) (v : E) (f : ℝ × E → V), Continuous f →
      RadialAlias.RadiallySupported a b f → ∀ A : ℝ, 0 ≤ A →
      (∀ X ∈ Ioo a b, ∀ Y : E, ‖f (X, Y)‖ ≤ A * logWeight cL cR a b m X) →
      ∀ z : ℝ × E, z.1 ∈ Ioo a b → logPosition a z.1 ≤ logLength a b / 2 →
        ‖TransportPrimitive.pastIntegral M v f z‖ ≤ K * A * logWeight cL cR a b m z.1 := by
  obtain ⟨K, hK, hb⟩ := left_primitive_uniform (V := V) hcL hcR (logLength_pos ha hab) m
  refine ⟨K * b, mul_nonneg hK (lt_trans ha hab).le, ?_⟩
  intro M v f hf hs A hA hbound z hz hzhalf
  rw [TransportPrimitive.pastIntegral_eq_radialInterval hf hs]
  have h := hb (expPullback a (radialSlice M v f z)) (b * A) (mul_nonneg (lt_trans ha hab).le hA)
    (expPullback_bound ha hab m _ fun X hX ↦ hbound X hX _) (logPosition a z.1)
    (logPosition_mem ha hz).1 hzhalf
  rw [expPullback_integral a _ (radialSlice_continuous hf M v z),
    expCoordinate_logPosition ha (lt_trans ha hz.1)] at h
  simp only [expCoordinate, Real.exp_zero, mul_one, logWeight, mul_assoc] at h ⊢
  exact h

/-- The future primitive obeys the right weighted estimate. -/
theorem transport_future_right_uniform
    {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℝ) (v : E) (f : ℝ × E → V), Continuous f →
      RadialAlias.RadiallySupported a b f → ∀ A : ℝ, 0 ≤ A →
      (∀ X ∈ Ioo a b, ∀ Y : E, ‖f (X, Y)‖ ≤ A * logWeight cL cR a b m X) →
      ∀ z : ℝ × E, z.1 ∈ Ioo a b → logLength a b / 2 ≤ logPosition a z.1 →
        ‖TransportPrimitive.futureIntegral M v f z‖ ≤ K * A * logWeight cL cR a b m z.1 := by
  obtain ⟨K, hK, hb⟩ := right_primitive_uniform (V := V) hcL hcR (logLength_pos ha hab) m
  refine ⟨K * b, mul_nonneg hK (lt_trans ha hab).le, ?_⟩
  intro M v f hf hs A hA hbound z hz hzhalf
  rw [TransportPrimitive.futureIntegral_eq_radialInterval hf hs]
  have h := hb (expPullback a (radialSlice M v f z)) (b * A) (mul_nonneg (lt_trans ha hab).le hA)
    (expPullback_bound ha hab m _ fun X hX ↦ hbound X hX _) (logPosition a z.1) hzhalf
    (logPosition_mem ha hz).2
  rw [expPullback_integral a _ (radialSlice_continuous hf M v z),
    expCoordinate_logPosition ha (lt_trans ha hz.1),
    show expCoordinate a (logLength a b) = b from expCoordinate_logPosition ha (lt_trans ha hab)]
        at h
  simp only [logWeight, mul_assoc] at h ⊢
  exact h

/-- A common bound for past and total mass, uniform in every shift and in the
point in the annulus. It is used only on a compact interior collar. -/
theorem transport_mass_uniform
    {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (M : ℝ) (v : E) (f : ℝ × E → V), Continuous f →
      RadialAlias.RadiallySupported a b f → ∀ A : ℝ, 0 ≤ A →
      (∀ X ∈ Ioo a b, ∀ Y : E, ‖f (X, Y)‖ ≤ A * logWeight cL cR a b m X) →
      ∀ z : ℝ × E, z.1 ∈ Ioo a b →
        ‖TransportPrimitive.pastIntegral M v f z‖ ≤ D * A ∧
        ‖TransportPrimitive.totalIntegral M v f z‖ ≤ D * A := by
  obtain ⟨D, hD, hb⟩ := log_interval_primitive_uniform (V := V) ha hab hcL hcR m
  refine ⟨D, hD, ?_⟩
  intro M v f hf hs A hA hbound z hz
  have hsource : ∀ X ∈ Ioo a b,
      ‖radialSlice M v f z X‖ ≤ A * logWeight cL cR a b m X := fun X hX ↦ hbound X hX _
  rw [TransportPrimitive.pastIntegral_eq_radialInterval hf hs,
    TransportPrimitive.totalIntegral_eq_radialInterval hf hs]
  exact ⟨hb _ A hA hsource a z.1 le_rfl hz.1.le hz.2.le,
    hb _ A hA hsource a b le_rfl hab.le le_rfl⟩

/-- A smooth scalar radial cutoff has bounded Fréchet jets on the
entire strip, including its unbounded auxiliary directions. -/
theorem cutoff_finiteJet_bound (a b : ℝ) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ, j ≤ m → ∀ z : ℝ × E, z.1 ∈ Icc a b →
      ‖iteratedFDeriv ℝ j (fun y : ℝ × E ↦ χ y.1) z‖ ≤ B := by
  classical
  have hex : ∀ j : Fin (m + 1), ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Icc a b, ‖iteratedFDeriv ℝ (j : ℕ) χ x‖ ≤ C := by
    intro j
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hχ.continuous_iteratedFDeriv (m := (j : ℕ)) (Core.natCast_le_infty j)).continuousOn :
        ContinuousOn (iteratedFDeriv ℝ (j : ℕ) χ) (Icc a b))
    exact ⟨max C 0, le_max_right _ _, fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩
  choose C hC hb using hex
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ ↦ hC j), ?_⟩
  intro j hj z hz
  let j' : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hCj : C j' ≤ ∑ k, C k := Finset.single_le_sum (fun k _ ↦ hC k) (Finset.mem_univ j')
  have hcomp := (ContinuousLinearMap.fst ℝ ℝ E).iteratedFDeriv_comp_right hχ z
    (i := j) (Core.natCast_le_infty j)
  change iteratedFDeriv ℝ j (fun y : ℝ × E ↦ χ y.1) z = _ at hcomp
  rw [hcomp]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j χ z.1‖ *
        ∏ _ : Fin j, ‖ContinuousLinearMap.fst ℝ ℝ E‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ j χ z.1‖ * 1 := by norm_num
    _ = ‖iteratedFDeriv ℝ j χ z.1‖ := mul_one _
    _ ≤ C j' := hb j' z.1 hz
    _ ≤ ∑ k, C k := hCj

/-- On an open left logarithmic collar, every derivative of the
compactified operator equals the corresponding derivative of the past integral. -/
theorem compact_jet_eq_past_on_left
    {a M ρ : ℝ} {v : E} {f : ℝ × E → V} {χ : ℝ → ℝ}
    (ha : 0 < a) (hleft : ∀ s, s ≤ ρ → χ (expCoordinate a s) = 0)
    (z : ℝ × E) (hz : 0 < z.1) (hzρ : logPosition a z.1 < ρ) (j : ℕ) :
    iteratedFDeriv ℝ j (TransportPrimitive.compactIntegral χ M v f) z =
      iteratedFDeriv ℝ j (TransportPrimitive.pastIntegral M v f) z := by
  refine (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ j).eq_of_nhds
  have hp : ∀ᶠ y : ℝ × E in 𝓝 z, 0 < y.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds hz)
  have hlog : ContinuousAt (fun y : ℝ × E ↦ logPosition a y.1) z :=
    (continuous_fst.div_const a).continuousAt.log (div_ne_zero hz.ne' ha.ne')
  have hl : ∀ᶠ y : ℝ × E in 𝓝 z, logPosition a y.1 < ρ :=
    hlog.eventually (gt_mem_nhds hzρ)
  filter_upwards [hp, hl] with y hyp hyl
  have hc : χ y.1 = 0 := by
    simpa only [expCoordinate_logPosition ha hyp] using hleft (logPosition a y.1) hyl.le
  simp only [TransportPrimitive.compactIntegral, hc, zero_smul, sub_zero]

/-- On an open right logarithmic collar the compactified operator equals
the negative future integral, including all its derivatives. -/
theorem compact_jet_eq_neg_future_on_right
    {a b M ρ : ℝ} {v : E} {f : ℝ × E → V} {χ : ℝ → ℝ}
    (ha : 0 < a) (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f)
    (hright : ∀ s, logLength a b - ρ ≤ s → χ (expCoordinate a s) = 1)
    (z : ℝ × E) (hz : 0 < z.1) (hzρ : logLength a b - ρ < logPosition a z.1) (j : ℕ) :
    iteratedFDeriv ℝ j (TransportPrimitive.compactIntegral χ M v f) z =
      -iteratedFDeriv ℝ j (TransportPrimitive.futureIntegral M v f) z := by
  have heq : TransportPrimitive.compactIntegral χ M v f =ᶠ[𝓝 z]
      -TransportPrimitive.futureIntegral M v f := by
    have hp : ∀ᶠ y : ℝ × E in 𝓝 z, 0 < y.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds hz)
    have hlog : ContinuousAt (fun y : ℝ × E ↦ logPosition a y.1) z :=
      (continuous_fst.div_const a).continuousAt.log (div_ne_zero hz.ne' ha.ne')
    have hr : ∀ᶠ y : ℝ × E in 𝓝 z, logLength a b - ρ < logPosition a y.1 :=
      hlog.eventually (lt_mem_nhds hzρ)
    filter_upwards [hp, hr] with y hyp hyr
    have hc : χ y.1 = 1 := by
      simpa only [expCoordinate_logPosition ha hyp] using hright (logPosition a y.1) hyr.le
    exact TransportPrimitive.compactIntegral_eq_neg_future hf hs y hc
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_neg_apply]

end Transport

/-! ### The mean class of Definition 6.4 on an explicit annulus -/

section LogStrip

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `StripData` of the annulus `(a, b)` with the explicit logarithmic weights and the given
positive band scales. -/
@[expose] noncomputable def logStripData (a b cL cR : ℝ) (ha : 0 < a)
    (hcL : 0 < cL) (hcR : 0 < cR) (ε S : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hS : ∀ n, 1 ≤ S n) :
    WeightedClasses.StripData (ℝ × E) where
  domain := Prod.fst ⁻¹' Ioo a b
  isOpen_domain := isOpen_Ioo.preimage continuous_fst
  epsilon := ε
  epsilon_pos := hε
  epsilon_le_one := hεone
  slow := S
  one_le_slow := hS
  delta := fun z ↦ delta (logLength a b) (logPosition a z.1)
  delta_pos := fun _ hz ↦ delta_pos (logPosition_mem ha hz)
  zeta := fun z ↦ zeta cL cR (logLength a b) (logPosition a z.1)
  zeta_smooth := by
    have hlog : ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ logPosition a z.1)
        (Prod.fst ⁻¹' Ioo a b) :=
      (contDiffOn_fst.div_const a).log (fun z hz ↦ div_ne_zero (ha.trans hz.1).ne' ha.ne')
    exact ((edge_contDiff hcL : ContDiff ℝ ∞ _).comp_contDiffOn hlog).mul
      ((edge_contDiff hcR : ContDiff ℝ ∞ _).comp_contDiffOn (contDiffOn_const.sub hlog))
  zeta_nonneg := fun _ hz ↦ (zeta_pos cL cR (logPosition_mem ha hz)).le

/-- On the explicit strip, the library majorant is exactly a band amplitude
times the explicit logarithmic radial weight. -/
theorem logStrip_majorant_eq
    {a b cL cR : ℝ} (ha : 0 < a) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε S : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hS : ∀ n, 1 ≤ S n)
    (α C : ℝ) (p n : ℕ) (z : ℝ × E) (hz : z.1 ∈ Ioo a b) :
    WeightedClasses.majorant (logStripData a b cL cR ha hcL hcR ε S hε hεone hS)
      (fun _ y ↦ (logStripData a b cL cR ha hcL hcR ε S hε hεone hS).zeta y) α C p n z =
      (C * (ε n) ^ α * (S n) ^ p) * logWeight cL cR a b p z.1 := by
  have hi : 1 ≤ (delta (logLength a b) (logPosition a z.1))⁻¹ :=
    (one_le_inv₀ (delta_pos (logPosition_mem ha hz))).mpr (delta_le_one _ _)
  simp only [WeightedClasses.majorant, WeightedClasses.StripData.growth, logStripData,
    max_eq_right hi, mul_pow, inv_pow, logWeight, weight, div_eq_mul_inv]
  ring

end LogStrip

end NavierStokes.WeightedRadialPrimitive
