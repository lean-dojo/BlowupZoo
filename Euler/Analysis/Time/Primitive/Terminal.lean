/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.MeasureTheory.LpNorm

public import Euler.Analysis.Time.Lp.Linearity
import Euler.Analysis.Energy.Evolution.TerminalEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import PDE.Analysis.Evolution.Time.FundamentalTheorem

/-!
# The terminal primitive of a Bochner L² time field

The derivative is the input equivalence class.  Integration of its zero extension
constructs the continuous representative, its zero terminal trace, and its
almost-everywhere derivative.  No primitive or evolution solution is assumed.
Absolute continuity of the primitive is LeanPDE's theorem for vector-valued interval integrals.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.TerminalTimePrimitive

open MeasureTheory Set Euler.TimeLp Euler.TerminalEnergy
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The canonical time representative extended by zero outside the time interval. -/
@[expose] def zeroExtension (T : ℝ) (u : TimeLp T E) : ℝ → E :=
  (Icc (0 : ℝ) T).indicator u

omit [NormedSpace ℝ E] in
/-- Zero extension preserves square integrability. -/
private theorem zeroExtension_memLp (T : ℝ) (u : TimeLp T E) :
    MemLp (zeroExtension T u) 2 volume := by
  exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2 (Lp.memLp u)

omit [NormedSpace ℝ E] in
/-- The finite time interval makes the zero extension Bochner integrable. -/
theorem zeroExtension_integrable (T : ℝ) (u : TimeLp T E) :
    Integrable (zeroExtension T u) volume := by
  exact (show IntegrableOn (fun t ↦ u t) (Icc (0 : ℝ) T) volume from
    (Lp.memLp u).integrable (by norm_num)).integrable_indicator measurableSet_Icc

omit [NormedSpace ℝ E] in
/-- The zero extension is the original time field almost everywhere on its interval. -/
theorem zeroExtension_ae (T : ℝ) (u : TimeLp T E) :
    zeroExtension T u =ᵐ[timeMeasure T] fun t ↦ u t :=
  indicator_ae_eq_restrict measurableSet_Icc.nullMeasurableSet

/-- The real-valued-time representative, with terminal value zero. -/
@[expose] def realPrimitive (T : ℝ) (u : TimeLp T E) (t : ℝ) : E :=
  ∫ s in T..t, zeroExtension T u s

/-- The constructed primitive is continuous on all of real time. -/
theorem realPrimitive_continuous (T : ℝ) (u : TimeLp T E) :
    Continuous (realPrimitive T u) :=
  (zeroExtension_integrable T u).continuous_primitive T

/-- The terminal condition holds by construction. -/
@[simp] theorem realPrimitive_terminal (T : ℝ) (u : TimeLp T E) :
    realPrimitive T u T = 0 := by simp [realPrimitive]

/-- All increments are the Bochner integrals of the zero-extended derivative. -/
theorem realPrimitive_increment (T : ℝ) (u : TimeLp T E) (s t : ℝ) :
    realPrimitive T u t - realPrimitive T u s = ∫ r in s..t, zeroExtension T u r :=
  intervalIntegral.integral_interval_sub_left
    (zeroExtension_integrable T u).intervalIntegrable
    (zeroExtension_integrable T u).intervalIntegrable

/-- On the time interval this is exactly the terminal integral of the input field. -/
private theorem realPrimitive_eq_neg_integral (T : ℝ) (u : TimeLp T E)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    realPrimitive T u t = -(∫ s in t..T, u s) := by
  rw [realPrimitive, intervalIntegral.integral_symm]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.2] at hs
  change (Icc (0 : ℝ) T).indicator (fun x ↦ u x) s = u s
  exact Set.indicator_of_mem (show s ∈ Icc (0 : ℝ) T from ⟨ht.1.trans hs.1, hs.2⟩) _

/-- The constructed real-time representative has its derivative almost everywhere. -/
private theorem realPrimitive_hasDerivAt_ae_global [CompleteSpace E] (T : ℝ) (u : TimeLp T E) :
    ∀ᵐ t, HasDerivAt (realPrimitive T u) (zeroExtension T u t) t := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
    (zeroExtension_integrable T u).locallyIntegrable]
    with t ht using ht T

/-- Its derivative on the time interval is the original Bochner L² field. -/
theorem realPrimitive_hasDerivAt_ae [CompleteSpace E] (T : ℝ) (u : TimeLp T E) :
    ∀ᵐ t ∂timeMeasure T, HasDerivAt (realPrimitive T u) (u t) t := by
  filter_upwards [ae_mono Measure.restrict_le_self (realPrimitive_hasDerivAt_ae_global T u),
    zeroExtension_ae T u] with t ht he
  simpa only [he] using ht

/-- The continuous path on the prescribed time interval. -/
@[expose] def primitivePath (T : ℝ) (u : TimeLp T E) : C(Icc (0 : ℝ) T, E) :=
  ⟨fun t ↦ realPrimitive T u t, (realPrimitive_continuous T u).comp continuous_subtype_val⟩

omit [NormedSpace ℝ E] in
/-- The squared norm of the zero extension is integrable on all of real time. -/
private theorem zeroExtension_norm_sq_integrable (T : ℝ) (u : TimeLp T E) :
    Integrable (fun t ↦ ‖zeroExtension T u t‖ ^ 2) volume :=
  (zeroExtension_memLp T u).integrable_norm_pow (by norm_num)

omit [NormedSpace ℝ E] in
/-- Zero extension preserves the L² time energy. -/
private theorem zeroExtension_norm_sq_integral (T : ℝ) (u : TimeLp T E) :
    (∫ t, ‖zeroExtension T u t‖ ^ 2) = ‖u‖ ^ 2 := by
  calc
    (∫ t, ‖zeroExtension T u t‖ ^ 2) = ∫ t in Icc (0 : ℝ) T, ‖u t‖ ^ 2 := by
      rw [← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards with t
      by_cases ht : t ∈ Icc (0 : ℝ) T <;> simp [zeroExtension, ht]
    _ = ‖u‖ ^ 2 := (Lp.norm_sq_eq_integral_norm_sq u).symm

/-- The full L² energy bounds the integral over any ordered interval, including intervals
crossing the endpoints of the zero extension. -/
theorem zeroExtension_integral_norm_sq_le (T : ℝ) (u : TimeLp T E) {s t : ℝ}
    (hst : s ≤ t) :
    ‖∫ r in s..t, zeroExtension T u r‖ ^ 2 ≤ (t - s) * ‖u‖ ^ 2 := by
  have hlocal := norm_integral_sq_le_length_mul (zeroExtension T u) hst
    (zeroExtension_integrable T u).intervalIntegrable
    (zeroExtension_norm_sq_integrable T u).intervalIntegrable
  have hmono : (∫ r in s..t, ‖zeroExtension T u r‖ ^ 2) ≤ ‖u‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hst]
    exact (setIntegral_le_integral (zeroExtension_norm_sq_integrable T u)
      (Filter.Eventually.of_forall (fun r ↦ sq_nonneg ‖zeroExtension T u r‖))).trans_eq
      (zeroExtension_norm_sq_integral T u)
  exact hlocal.trans (mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hst))

/-- The sharp terminal trace bound at every time, with the global derivative energy. -/
private theorem realPrimitive_norm_sq_le (T : ℝ) (u : TimeLp T E) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) T) :
    ‖realPrimitive T u t‖ ^ 2 ≤ (T - t) * ‖u‖ ^ 2 := by
  rw [realPrimitive, intervalIntegral.integral_symm, norm_neg]
  exact zeroExtension_integral_norm_sq_le T u ht.2

/-- The pointwise square-root form of the sharp terminal trace estimate. -/
private theorem realPrimitive_norm_le (T : ℝ) (u : TimeLp T E) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) T) :
    ‖realPrimitive T u t‖ ≤ Real.sqrt (T - t) * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht.2)]
  exact realPrimitive_norm_sq_le T u t ht

open PDE.Analysis.Evolution in
/-- The constructed representative is absolutely continuous, also for vector-valued inputs. -/
theorem realPrimitive_absolutelyContinuous (T : ℝ) (u : TimeLp T E) :
    AbsolutelyContinuousOnInterval (realPrimitive T u) 0 T :=
  IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral_normedSpace
    (zeroExtension_integrable T u).intervalIntegrable right_mem_uIcc

omit [NormedSpace ℝ E] in
/-- The zero extension respects addition as an Lebesgue almost-everywhere identity. -/
private theorem zeroExtension_add_ae (T : ℝ) (u v : TimeLp T E) :
    zeroExtension T (u + v) =ᵐ[volume] fun t ↦ zeroExtension T u t + zeroExtension T v t := by
  have h := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc).mp (Lp.coeFn_add u v)
  filter_upwards [h] with t ht
  by_cases hm : t ∈ Icc (0 : ℝ) T
  · simpa [zeroExtension, hm] using ht
  · simp [zeroExtension, hm]

/-- The zero extension respects real scalar multiplication almost everywhere. -/
private theorem zeroExtension_smul_ae (T : ℝ) (a : ℝ) (u : TimeLp T E) :
    zeroExtension T (a • u) =ᵐ[volume] fun t ↦ a • zeroExtension T u t := by
  have h := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc).mp (Lp.coeFn_smul a u)
  filter_upwards [h] with t ht
  by_cases hm : t ∈ Icc (0 : ℝ) T
  · simpa [zeroExtension, hm] using ht
  · simp [zeroExtension, hm]

/-- The primitive path respects addition of L² equivalence classes. -/
theorem primitivePath_add (T : ℝ) (u v : TimeLp T E) :
    primitivePath T (u + v) = primitivePath T u + primitivePath T v := by
  ext t
  change (∫ r in T..t.val, zeroExtension T (u + v) r) =
    (∫ r in T..t.val, zeroExtension T u r) + (∫ r in T..t.val, zeroExtension T v r)
  rw [← intervalIntegral.integral_add (zeroExtension_integrable T u).intervalIntegrable
    (zeroExtension_integrable T v).intervalIntegrable]
  exact intervalIntegral.integral_congr_ae ((zeroExtension_add_ae T u v).mono (fun _ h _ ↦ h))

/-- The primitive path respects real scalar multiplication. -/
theorem primitivePath_smul (T : ℝ) (a : ℝ) (u : TimeLp T E) :
    primitivePath T (a • u) = a • primitivePath T u := by
  ext t
  change (∫ r in T..t.val, zeroExtension T (a • u) r) = a • (∫ r in T..t.val, zeroExtension T u r)
  rw [← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr_ae ((zeroExtension_smul_ae T a u).mono (fun _ h _ ↦ h))

/-- The continuous-path norm is bounded by the sharp terminal trace constant. -/
theorem primitivePath_norm_le (T : ℝ) (_hT : 0 ≤ T) (u : TimeLp T E) :
    ‖primitivePath T u‖ ≤ Real.sqrt T * ‖u‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2
  intro t
  exact (realPrimitive_norm_le T u t t.property).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_self T t.property.1)) (norm_nonneg _))

/-- Bounded terminal integration from Bochner L² fields to continuous paths. -/
@[expose] def terminalPrimitive (T : ℝ) (hT : 0 ≤ T) : TimeLp T E →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  ({ toFun := primitivePath T
     map_add' := primitivePath_add T
     map_smul' := fun a u ↦ by simpa only [RingHom.id_apply] using primitivePath_smul T a u } :
      TimeLp T E →ₗ[ℝ] C(Icc (0 : ℝ) T, E)).mkContinuous (Real.sqrt T) (primitivePath_norm_le T hT)

/-- Evaluation is the integral representative. -/
@[simp] theorem terminalPrimitive_apply (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E)
    (t : Icc (0 : ℝ) T) : terminalPrimitive T hT u t = realPrimitive T u t := by rfl

/-- The bounded primitive has exactly zero terminal trace. -/
theorem terminalPrimitive_terminal (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    terminalPrimitive T hT u ⟨T, hT, le_rfl⟩ = 0 := realPrimitive_terminal T u

/-- The sharp pointwise squared trace estimate for the bounded primitive. -/
private theorem terminalPrimitive_apply_norm_sq_le (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E)
    (t : Icc (0 : ℝ) T) : ‖terminalPrimitive T hT u t‖ ^ 2 ≤ (T - t.val) * ‖u‖ ^ 2 :=
  realPrimitive_norm_sq_le T u t t.property

/-- Evaluation at any interval point is a continuous linear map of the derivative. -/
@[expose] def evaluation (T : ℝ) (hT : 0 ≤ T) (t : Icc (0 : ℝ) T) : TimeLp T E →L[ℝ] E :=
  (ContinuousMap.evalCLM ℝ t).comp (terminalPrimitive T hT)

/-- The initial trace, with its zero-terminal normalization. -/
@[expose] def initialTrace (T : ℝ) (hT : 0 ≤ T) : TimeLp T E →L[ℝ] E :=
  evaluation T hT ⟨0, le_rfl, hT⟩

/-- The bounded primitive regarded as an Bochner L² time field. -/
@[expose] def primitiveTimeLp (T : ℝ) (hT : 0 ≤ T) : TimeLp T E →L[ℝ] TimeLp T E :=
  (pathLpOperator T hT).comp (terminalPrimitive T hT)

/-- The Bochner primitive is represented by the same continuous real-time function. -/
theorem primitiveTimeLp_ae (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    (primitiveTimeLp T hT u : ℝ → E) =ᵐ[timeMeasure T] realPrimitive T u := by
  change (pathLp T hT (terminalPrimitive T hT u) : ℝ → E) =ᵐ[timeMeasure T] realPrimitive T u
  filter_upwards [pathLp_ae T hT (terminalPrimitive T hT u),
    ae_restrict_mem measurableSet_Icc] with t ht hmem
  rw [ht]
  change realPrimitive T u (projIcc 0 T hT t) = realPrimitive T u t
  rw [projIcc_of_mem hT hmem]

/-- The explicit initial trace is the negative total integral of the derivative. -/
theorem initialTrace_eq_integral (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    initialTrace T hT u = -(∫ t in 0..T, u t) :=
  realPrimitive_eq_neg_integral T u 0 ⟨le_rfl, hT⟩

/-- The initial trace has the exact squared energy estimate. -/
theorem initialTrace_norm_sq_le (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    ‖initialTrace T hT u‖ ^ 2 ≤ T * ‖u‖ ^ 2 := by
  change ‖terminalPrimitive T hT u ⟨0, le_rfl, hT⟩‖ ^ 2 ≤ T * ‖u‖ ^ 2
  simpa only [sub_zero] using terminalPrimitive_apply_norm_sq_le T hT u ⟨0, le_rfl, hT⟩

/-- The operator norm of terminal integration is bounded by the square root of the interval length.
-/
theorem terminalPrimitive_norm_le (T : ℝ) (hT : 0 ≤ T) :
    ‖terminalPrimitive (E := E) T hT‖ ≤ Real.sqrt T :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (primitivePath_norm_le T hT)

/-- Evaluation retains the sharper bound corresponding to the remaining interval length. -/
private theorem evaluation_norm_le (T : ℝ) (hT : 0 ≤ T) (t : Icc (0 : ℝ) T) :
    ‖evaluation (E := E) T hT t‖ ≤ Real.sqrt (T - t.val) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  exact realPrimitive_norm_le T u t t.property

/-- The initial trace is a bounded map with the exact source trace constant. -/
theorem initialTrace_norm_le (T : ℝ) (hT : 0 ≤ T) :
    ‖initialTrace (E := E) T hT‖ ≤ Real.sqrt T := by
  change ‖evaluation (E := E) T hT ⟨0, le_rfl, hT⟩‖ ≤ Real.sqrt T
  simpa only [sub_zero] using evaluation_norm_le (E := E) T hT ⟨0, le_rfl, hT⟩

/-- The integral version of the terminal Poincaré estimate, for L² derivative data. -/
private theorem realPrimitive_poincare (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    (∫ t in 0..T, ‖realPrimitive T u t‖ ^ 2) ≤ T ^ 2 / 2 * ‖u‖ ^ 2 := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) hT
    (((realPrimitive_continuous T u).norm.pow 2).intervalIntegrable 0 T)
    (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable (a := 0)
        (b := T))
    (fun t ht ↦ realPrimitive_norm_sq_le T u t ht)
  have he : (∫ t in 0..T, (T - t) * ‖u‖ ^ 2) = T ^ 2 / 2 * ‖u‖ ^ 2 := by
    have hic : IntervalIntegrable (fun _ : ℝ ↦ T) volume 0 T := intervalIntegrable_const
    have hid : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 T :=
        continuous_id.intervalIntegrable 0 T
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub hic hid,
      intervalIntegral.integral_const, integral_id]
    simp only [sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), smul_eq_mul]
    ring
  exact hi.trans_eq he

/-- The sharp source Poincaré constant for the bounded Bochner primitive. -/
theorem primitiveTimeLp_norm_sq_le (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    ‖primitiveTimeLp T hT u‖ ^ 2 ≤ T ^ 2 / 2 * ‖u‖ ^ 2 := by
  rw [norm_sq_eq_intervalIntegral_of_ae T hT _ (primitiveTimeLp_ae T hT u)]
  exact realPrimitive_poincare T hT u

/-- The corresponding operator norm bound, suitable for composing variational forms. -/
theorem primitiveTimeLp_norm_le (T : ℝ) (hT : 0 ≤ T) :
    ‖primitiveTimeLp (E := E) T hT‖ ≤ Real.sqrt (T ^ 2 / 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact primitiveTimeLp_norm_sq_le T hT u

/-- Distinct derivative classes give distinct terminal-zero paths.
Thus Bochner L², equipped with the derivative norm, is a faithful Hilbert model
of these terminal H¹ paths when the target is a Hilbert space. -/
theorem terminalPrimitive_injective [CompleteSpace E] (T : ℝ) (hT : 0 ≤ T) :
    Function.Injective (terminalPrimitive (E := E) T hT) := by
  intro u v huv
  apply Lp.ext
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0 : ℝ) T := by
    change ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), t ∈ Ioo (0 : ℝ) T
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [realPrimitive_hasDerivAt_ae T u, realPrimitive_hasDerivAt_ae T v, hmem]
    with t hu hv ht
  have he : realPrimitive T u =ᶠ[𝓝 t] realPrimitive T v := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact congrArg (fun f : C(Icc (0 : ℝ) T, E) ↦ f ⟨s, hs.1.le, hs.2.le⟩) huv
  exact hu.unique (hv.congr_of_eventuallyEq he)

/-- Every absolutely continuous terminal-zero path with the prescribed L²
derivative is the constructed primitive.  This identifies arbitrary H¹
test paths with the derivative-coordinate model used by the variational form. -/
theorem eq_realPrimitive_of_ac_hasDerivAt_ae [CompleteSpace E]
    (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) (η : ℝ → E)
    (hη : AbsolutelyContinuousOnInterval η 0 T)
    (hder : ∀ᵐ t ∂timeMeasure T, HasDerivAt η (u t) t)
    (hterminal : η T = 0) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    η t = realPrimitive T u t := by
  have hdiff := hη.sub (realPrimitive_absolutelyContinuous T u)
  have hz : ∀ᵐ s ∂timeMeasure T, HasDerivAt (η - realPrimitive T u) 0 s := by
    filter_upwards [hder, realPrimitive_hasDerivAt_ae T u] with s hs hj
    simpa only [sub_self] using hs.sub hj
  have hz' : ∀ᵐ s, s ∈ uIcc (0 : ℝ) T → HasDerivAt (η - realPrimitive T u) 0 s := by
    rw [uIcc_of_le hT]
    exact (ae_restrict_iff' measurableSet_Icc).mp hz
  obtain ⟨c, hc⟩ := hdiff.const_of_ae_hasDerivAt_zero hz'
  have hc0 : c = 0 := by
    have he := hc T right_mem_uIcc
    simpa only [Pi.sub_apply, hterminal, realPrimitive_terminal, sub_self] using he.symm
  have he := hc t (by simpa only [uIcc_of_le hT] using ht)
  rw [hc0] at he
  exact sub_eq_zero.mp he

end Euler.TerminalTimePrimitive
