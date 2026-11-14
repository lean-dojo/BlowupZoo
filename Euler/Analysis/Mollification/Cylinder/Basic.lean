/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Cover.Geometry.Coordinates
import Euler.Analysis.Cylinder.Lifted.GradientSpace
import Euler.Analysis.Pressure.Regularity.JetIdentities
import Euler.Analysis.Pressure.Regularity.SpatialRegularity
public import Euler.Analysis.Sobolev.Pressure.SpatialInverse
public import Euler.Analysis.Transport.Flow.Noncompact
import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Approximate identities for the lifted L² translation action

Translations of the lifted cylinder act isometrically and strongly continuously on L².
Averaging the orbit of a field against the rescaled bumps `mollifierKernel n` gives the
mollifiers `mollify n`. They are linear contractions, commute with translations, converge
strongly to the identity, and have smooth orbits. Applied word by word to a spatial Sobolev jet
they give jets whose Sobolev norm converges to that of the original field.

## Main definitions

* `Euler.CylinderMollifier.mollifierKernel`: the rescaled smooth bumps.
* `Euler.CylinderMollifier.mollify`: the L² mollifier.
* `Euler.CylinderMollifier.mollifierOperator`: the mollifier as a bounded operator.
* `Euler.CylinderMollifier.mollifyJet`: the mollifier applied to a Sobolev jet.

## Main results

* `Euler.CylinderMollifier.mollify_tendsto`
* `Euler.CylinderMollifier.mollify_translation`
* `Euler.CylinderMollifier.mollifyJet_sobolevNorm_tendsto`
* `Euler.CylinderMollifier.mollify_orbit_contDiff`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderMollifier

open MeasureTheory InnerProductSpace Euler.LiftedGradientSpace Euler.CylinderCoordinates
  Euler.NoncompactTransport Euler.SpatialSobolevInverse
open scoped ContDiff ENNReal NNReal Topology Convolution

variable (period : ℝ) [Fact (0 < period)]

/-- Cylinder translations act strongly continuously on L². -/
theorem translation_continuous (f : LiftL2 period) :
    Continuous (fun a : LiftDomain period ↦ translation period a f) := by
  let g : LiftDomain period → C(LiftDomain period, LiftDomain period) :=
    fun a ↦ ⟨fun x ↦ x + a, continuous_id.add_const a⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (continuous_snd.add continuous_fst)
  have h := (continuous_const : Continuous (fun _ : LiftDomain period ↦ f)).compMeasurePreservingLp
    hg (fun a ↦ measurePreserving_translation period a) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  convert h using 1
  funext a
  rfl

omit [Fact (0 < period)] in
/-- The cover map sends zero to zero. -/
private theorem euclideanCover_zero : euclideanCover period 0 = 0 := by rfl

/-- The L² translation orbit in Euclidean covering coordinates. -/
@[expose] def orbit (f : LiftL2 period) (x : ℝ^4) : LiftL2 period :=
  translation period (euclideanCover period x) f

/-- The translation orbit of an L² field is continuous. -/
private theorem orbit_continuous (f : LiftL2 period) : Continuous (orbit period f) :=
  (translation_continuous period f).comp (euclideanCover_continuous period)

/-- Translation by zero is the identity. -/
@[simp]
private theorem orbit_zero (f : LiftL2 period) : orbit period f 0 = f := by
  simp [orbit, euclideanCover_zero, translation_zero]

/-- Translations preserve the L² norm. -/
private theorem orbit_norm (f : LiftL2 period) (x : ℝ^4) : ‖orbit period f x‖ = ‖f‖ :=
  translation_norm period _ f

/-- A normalized approximate-identity bump with radii tending to zero. -/
def mollifierBump (n : ℕ) : ContDiffBump (0 : ℝ^4) where
  rIn := cutoffScale n
  rOut := 2 * cutoffScale n
  rIn_pos := cutoffScale_pos n
  rIn_lt_rOut := by have h := cutoffScale_pos n; linarith

/-- The real smooth compact approximate-identity kernel. -/
@[expose] def mollifierKernel (n : ℕ) : ℝ^4 → ℝ := (mollifierBump n).normed volume

/-- The mollifier kernels are smooth. -/
private theorem mollifierKernel_smooth (n : ℕ) : ContDiff ℝ ∞ (mollifierKernel n) :=
  (mollifierBump n).contDiff_normed

/-- The mollifier kernels have compact support. -/
private theorem mollifierKernel_compact (n : ℕ) : HasCompactSupport (mollifierKernel n) :=
  (mollifierBump n).hasCompactSupport_normed

/-- The mollifier kernels are nonnegative. -/
private theorem mollifierKernel_nonneg (n : ℕ) (x : ℝ^4) : 0 ≤ mollifierKernel n x :=
  (mollifierBump n).nonneg_normed x

/-- Bochner convolution of the L² orbit with the smooth approximate identity. -/
@[expose] def smoothOrbit (n : ℕ) (f : LiftL2 period) : ℝ^4 → LiftL2 period :=
  convolution (mollifierKernel n) (orbit period f) (ContinuousLinearMap.lsmul ℝ ℝ) volume

/-- The L² mollification; its expected representative is the classical periodic convolution. -/
@[expose] def mollify (n : ℕ) (f : LiftL2 period) : LiftL2 period := smoothOrbit period n f 0

/-- The kernel-averaged orbit is a smooth function of the translation parameter. -/
private theorem smoothOrbit_contDiff (n : ℕ) (f : LiftL2 period) :
    ContDiff ℝ ∞ (smoothOrbit period n f) :=
  (mollifierKernel_compact n).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (mollifierKernel_smooth n) (orbit_continuous period f).locallyIntegrable

/-- These smoothings converge strongly in the cylinder L² space. -/
theorem mollify_tendsto (f : LiftL2 period) :
    Filter.Tendsto (fun n ↦ mollify period n f) Filter.atTop (𝓝 f) := by
  have hr : Filter.Tendsto (fun n ↦ (mollifierBump n).rOut) Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa only [mollifierBump, mul_zero] using cutoffScale_tendsto.const_mul 2
  have h :=
      ContDiffBump.convolution_tendsto_right_of_continuous (μ := (volume : Measure (ℝ^4)))
    hr (orbit_continuous period f) 0
  simpa only [orbit_zero, mollify, smoothOrbit, mollifierKernel] using h

/-- The mollifier is the Bochner average of the reflected orbit against the kernel. -/
theorem mollify_eq_integral (n : ℕ) (f : LiftL2 period) :
    mollify period n f = ∫ y : ℝ^4, mollifierKernel n y • orbit period f (-y) := by
  simp only [mollify, smoothOrbit, convolution_def, ContinuousLinearMap.lsmul_apply, zero_sub]

/-- The kernel-weighted reflected orbit is Bochner integrable. -/
theorem kernel_orbit_integrable (n : ℕ) (f : LiftL2 period) :
    Integrable (fun y : ℝ^4 ↦ mollifierKernel n y • orbit period f (-y)) :=
  ((mollifierKernel_smooth n).continuous.smul
        ((orbit_continuous period f).comp continuous_neg)).integrable_of_hasCompactSupport
    (mollifierKernel_compact n).smul_right

/-- Smoothing is contractive in the cylinder L² norm. -/
theorem mollify_norm_le (n : ℕ) (f : LiftL2 period) : ‖mollify period n f‖ ≤ ‖f‖ := by
  rw [mollify_eq_integral]
  have h := norm_integral_le_of_norm_le
    (((mollifierBump n).integrable_normed (μ := (volume : Measure (ℝ^4)))).mul_const ‖f‖)
    (f := fun y : ℝ^4 ↦ mollifierKernel n y • orbit period f (-y)) ?_
  · simpa only [integral_mul_const, mollifierKernel,
        (mollifierBump n).integral_normed, one_mul] using h
  apply Filter.Eventually.of_forall
  intro y
  rw [norm_smul, orbit_norm, Real.norm_eq_abs, abs_of_nonneg (mollifierKernel_nonneg n y)]
  exact le_rfl

/-- The mollifier is additive. -/
theorem mollify_add (n : ℕ) (f g : LiftL2 period) :
    mollify period n (f + g) = mollify period n f + mollify period n g := by
  simp only [mollify_eq_integral, orbit, map_add, smul_add]
  exact integral_add (kernel_orbit_integrable period n f) (kernel_orbit_integrable period n g)

/-- The mollifier commutes with real scalars. -/
theorem mollify_smul (n : ℕ) (c : ℝ) (f : LiftL2 period) :
    mollify period n (c • f) = c • mollify period n f := by
  simp only [mollify_eq_integral, orbit, map_smul]
  simp_rw [smul_comm (mollifierKernel n _) c]
  exact integral_smul c _

/-- The linear averaging map associated with a smooth compact kernel. -/
@[expose] def mollifierLinearMap (n : ℕ) : LiftL2 period →ₗ[ℝ] LiftL2 period where
  toFun := mollify period n
  map_add' := mollify_add period n
  map_smul' := mollify_smul period n

/-- The bounded L² approximate-identity operator, with operator norm at most one. -/
@[expose] def mollifierOperator (n : ℕ) : LiftL2 period →L[ℝ] LiftL2 period :=
  (mollifierLinearMap period n).mkContinuous 1 (fun f ↦ by
    change ‖mollify period n f‖ ≤ 1 * ‖f‖
    simpa using mollify_norm_le period n f)

/-- The mollifier operator is a contraction. -/
theorem mollifierOperator_norm_le (n : ℕ) : ‖mollifierOperator period n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f ↦ by
    change ‖mollify period n f‖ ≤ 1 * ‖f‖
    simpa using mollify_norm_le period n f)

/-- The averaging operator commutes with every spatial or angular translation. -/
theorem mollify_translation (n : ℕ) (a : LiftDomain period) (f : LiftL2 period) :
    translation period a (mollify period n f) = mollify period n (translation period a f) := by
  rw [mollify_eq_integral, mollify_eq_integral]
  change (translation period a).toContinuousLinearMap
    (∫ y : ℝ^4, mollifierKernel n y • orbit period f (-y)) = _
  rw [← (translation period a).toContinuousLinearMap.integral_comp_comm
        (kernel_orbit_integrable period n f)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  simp only [map_smul, orbit]
  change mollifierKernel n y •
      translation period a (translation period (euclideanCover period (-y)) f) = _
  rw [translation_add, translation_add, add_comm a]

/-- Smoothing produces strong Sobolev jets and commutes with every derivative word. -/
def mollifyJet {directions : Fin 4 → LiftTangent} {s : ℕ} {f : LiftL2 period}
    (J : SpatialJet period directions s f) (n : ℕ) :
    SpatialJet period directions s (mollify period n f) :=
  Euler.PressureJetIdentities.SpatialJet.map (mollifierOperator period n)
    (mollify_translation period n) J

/-- Every word of the mollified jet is the mollified word. -/
theorem mollifyJet_word {directions : Fin 4 → LiftTangent} {s k : ℕ} {f : LiftL2 period}
    (J : SpatialJet period directions s f) (n : ℕ) (w : Fin k → Fin 4) :
    (mollifyJet period J n).word w = mollify period n (J.word w) :=
  Euler.PressureJetIdentities.SpatialJet.map_word J (mollifierOperator period n)
    (mollify_translation period n) w

/-- Words of a difference of jets are differences of words. -/
theorem sub_word {directions : Fin 4 → LiftTangent} {s k : ℕ} {f g : LiftL2 period}
    (J : SpatialJet period directions s f) (K : SpatialJet period directions s g)
    (w : Fin k → Fin 4) : (J.sub K).word w = J.word w - K.word w := by
  induction s generalizing f g k with
  | zero => cases J; cases K; cases k <;> simp [SpatialJet.sub, SpatialJet.word]
  | succ s ih =>
    cases J with
    | succ df lower hd =>
      cases K with
      | succ dg lowerG hG =>
        cases k with
        | zero => simp
        | succ k =>
          simp only [SpatialJet.sub, SpatialJet.word_succ]
          exact ih (lower _) (lowerG _) _

/-- The same mollifiers converge in every finite Sobolev jet norm. -/
theorem mollifyJet_sobolevNorm_tendsto {directions : Fin 4 → LiftTangent}
    {s : ℕ} {f : LiftL2 period}
    (J : SpatialJet period directions s f) :
    Filter.Tendsto (fun n ↦ ((mollifyJet period J n).sub J).sobolevNorm) Filter.atTop (𝓝 0) := by
  have hword : ∀ k (w : Fin k → Fin 4), Filter.Tendsto
      (fun n ↦ ‖mollify period n (J.word w) - J.word w‖) Filter.atTop (𝓝 (0 : ℝ)) := by
    intro k w
    simpa using ((mollify_tendsto period (J.word w)).sub_const (J.word w)).norm
  have hlevel : ∀ k, Filter.Tendsto (fun n ↦ ∑ w : Fin k → Fin 4,
      ‖mollify period n (J.word w) - J.word w‖) Filter.atTop (𝓝 (0 : ℝ)) := by
    intro k
    simpa using tendsto_finsetSum (s := (Finset.univ : Finset (Fin k → Fin 4)))
        (fun w _ ↦ hword k w)
  have h := tendsto_finsetSum (s := Finset.range (s + 1)) (fun k _ ↦ hlevel k)
  simpa only [SpatialJet.sobolevNorm_eq_sum_words, sub_word, mollifyJet_word,
        Finset.sum_const_zero] using h

/-- The smooth Hilbert-valued convolution is the translation orbit of the mollified field. -/
private theorem smoothOrbit_eq_orbit_mollify (n : ℕ) (f : LiftL2 period) (x : ℝ^4) :
    smoothOrbit period n f x = orbit period (mollify period n f) x := by
  rw [orbit, mollify_eq_integral]
  change _ = (translation period (euclideanCover period x)).toContinuousLinearMap
    (∫ y : ℝ^4, mollifierKernel n y • orbit period f (-y))
  rw [← (translation period (euclideanCover period x)).toContinuousLinearMap.integral_comp_comm
    (kernel_orbit_integrable period n f)]
  simp only [smoothOrbit, convolution_def, ContinuousLinearMap.lsmul_apply]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  simp only [map_smul, orbit]
  change mollifierKernel n y • translation period (euclideanCover period (x - y)) f =
    mollifierKernel n y • translation period (euclideanCover period x)
      (translation period (euclideanCover period (-y)) f)
  rw [translation_add, ← euclideanCover_add, sub_eq_add_neg]

/-- Mollification produces C∞ vectors for the L² translation representation. -/
theorem mollify_orbit_contDiff (n : ℕ) (f : LiftL2 period) :
    ContDiff ℝ ∞ (orbit period (mollify period n f)) := by
  have heq : orbit period (mollify period n f) = smoothOrbit period n f := by
    funext x
    exact (smoothOrbit_eq_orbit_mollify period n f x).symm
  rw [heq]
  exact smoothOrbit_contDiff period n f

end Euler.CylinderMollifier

end
