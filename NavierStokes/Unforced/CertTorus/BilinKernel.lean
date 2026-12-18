/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertTorus.KernelStatementsIntegral
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.ENNReal.Basic

/-!
# The velocity of the bilinear term is a convolution with the Leray kernel

For `τ > 0` and `u` in `X`, the velocity of the bilinear term `bilinX τ u u` is almost everywhere
`-kernelConv τ (v ⊗ v)`, where `v` is the velocity of `u` and `kernelConv τ` convolves with the
Leray kernel. `Breakdown.FarField.bilinKernel_of_test_decay` derives this proposition,
`BilinKernel`, from the corresponding identity in `X` for test fields, `BilinTestKernel`, by
density. The density argument also uses `KernelConvTestDecay` and `KernelConvL3Pointwise`.
`Breakdown.FarField.integralEquationOfOrbit_holds` of
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed` uses it.

## Motivation

An orbit lives in the space `X` on the Fourier side, where the nonlinear term is `bilinX`,
defined by duality. The integral equation of a profile is written with the explicit kernel
`lerayKernel`. Is the velocity of `bilinX τ u u` the field `-kernelConv τ (v ⊗ v)`, with `v`
the velocity of `u`, for every `u` in `X`? This is the proposition `BilinKernel`. The module
proves it from the case of test fields. It serves the integral equation of an orbit, a step
of the proof that a weak profile gives a profile, which the chain from a cell system to the
statement on the torus uses (question `unforced`).

## The idea

Embedded test fields are dense in `X`. Take test fields `φₙ` with `embedX φₙ → u`. For a test
field the identity holds: `bilinX τ` of the embedded field is the embedding of
`-kernelConv τ (φₙ ⊗ φₙ)`, a decay field, whose velocity is the field itself. The map
`velocity : X → L⁶` is continuous, so the left sides converge in `L⁶` to the velocity of
`bilinX τ u u`, and a subsequence converges almost everywhere. On the right, the pointwise
bound `|kernelConv τ F (y)| ≤ C τ⁻¹ ‖F‖_{L³}` and the inequality of Hölder,
`‖a ⊗ a - b ⊗ b‖_{L³} ≤ ‖a - b‖_{L⁶} (‖a‖_{L⁶} + ‖b‖_{L⁶})`, give convergence of
`kernelConv τ (vₙ ⊗ vₙ) (y)` at every point `y`. The two limits agree almost everywhere.

## Main results

* **all** `Breakdown.FarField.bilinKernel_of_test_decay`: `BilinTestKernel`,
  `KernelConvTestDecay` and `KernelConvL3Pointwise` imply `BilinKernel`: for `τ > 0` and every
  `u` in `X`, `velocity (bilinX τ u u) = -kernelConv τ (v ⊗ v)` almost everywhere, where `v`
  is the velocity of `u`.
* **general lemma** `Breakdown.FarField.Internal.BilinKernel.kernelConv_tendsto`: if
  `kernelConv τ F` is defined and bounded at every point by `C τ⁻¹ ‖F‖_{L³}` for `F` in `L³`,
  and `wₙ → v` in `L⁶`, then `kernelConv τ (wₙ ⊗ wₙ) y → kernelConv τ (v ⊗ v) y` for every `y`.
* **general lemma** `Breakdown.FarField.Internal.BilinKernel.toReal_eLpNorm_tensor_sub_le`:
  `‖w ⊗ w - v ⊗ v‖_{L³} ≤ ‖w - v‖_{L⁶} ‖w‖ + ‖v‖ ‖w - v‖_{L⁶}` for `w`, `v` in `L⁶`.
* **general lemma** `Breakdown.FarField.Internal.BilinKernel.tensorField_memLp`: the tensor product
  of two fields in `L⁶` is in `L³`.
* **general lemma** `Breakdown.FarField.Internal.BilinKernel.kernelConv_sub`,
  `Breakdown.FarField.Internal.BilinKernel.kernelConv_tensor_congr_ae`: `kernelConv τ` of a
  difference is the difference when the integrals exist, and `kernelConv τ (a ⊗ a)` does not
  change when `a` changes on a set of measure zero.

There are 7 further lemmas on the tensor product of two fields.

## Relations

The propositions are defined in `NavierStokes.Unforced.CertTorus.KernelStatementsIdentify`,
which the module reaches through `NavierStokes.Unforced.CertTorus.KernelStatementsIntegral`.
The proof uses the density of test fields `Breakdown.Freq.testDense_holds` and
`Breakdown.Freq.velocityDecay_holds` of `NavierStokes.Unforced.FreqTr.Realization`. The
hypotheses are proved in `NavierStokes.Unforced.CertTorus.BilinTestKernel`,
`NavierStokes.Unforced.CertTorus.KernelConvTestDecay` and
`NavierStokes.Unforced.CertTorus.KernelConvL3Pointwise`.
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed` uses the theorem in
`Breakdown.FarField.integralEquationOfOrbit_holds`.

## What stays open

Nothing: the implication is proved as stated, for every element of `X`. Its three hypotheses
are proved in the modules named above.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace Breakdown.FarField

open Freq

namespace Internal.BilinKernel

theorem norm_tensor_le (p q : Space) : ‖(fun j k : Fin 3 => p j * q k)‖ ≤ ‖p‖ * ‖q‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  rw [norm_mul]
  exact mul_le_mul (PiLp.norm_apply_le p j) (PiLp.norm_apply_le q k) (norm_nonneg _) (norm_nonneg _)

theorem continuous_tensor :
    Continuous (fun r : Space × Space => (fun j k : Fin 3 => r.1 j * r.2 k)) := by
  refine continuous_pi fun j => continuous_pi fun k => ?_
  exact ((PiLp.continuous_apply 2 _ j).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 _ k).comp continuous_snd)

theorem tensor_nnnorm_le (a b : Space → Space) :
    ∀ᵐ z ∂(volume : Measure Space),
      ‖(fun j k : Fin 3 => a z j * b z k)‖₊ ≤ (1 : NNReal) * ‖a z‖₊ * ‖b z‖₊ :=
  Filter.Eventually.of_forall fun z => by
    rw [one_mul, ← NNReal.coe_le_coe]
    push_cast
    exact norm_tensor_le (a z) (b z)

theorem eLpNorm_tensorField_le {a b : Space → Space}
    (ha : AEStronglyMeasurable a volume) (hb : AEStronglyMeasurable b volume) :
    eLpNorm (tensorField a b) 3 volume ≤ eLpNorm a 6 volume * eLpNorm b 6 volume := by
  have := holderTriple_six_six_three
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm (p := 6) (q := 6) (r := 3)
    (fun p q : Space => (fun j k : Fin 3 => p j * q k)) 1 continuous_tensor ha hb (tensor_nnnorm_le a b)
  rw [ENNReal.coe_one, one_mul] at h
  exact h

/-- The tensor product of two fields in `L⁶` is in `L³`. -/
theorem tensorField_memLp {a b : Space → Space} (ha : MemLp a 6 volume) (hb : MemLp b 6 volume) :
    MemLp (tensorField a b) 3 volume :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (lt_of_le_of_lt (eLpNorm_tensorField_le ha.aestronglyMeasurable hb.aestronglyMeasurable)
    (ENNReal.mul_lt_top ha.eLpNorm_lt_top hb.eLpNorm_lt_top))

theorem kernelConv_sub (τ : ℝ) (F G : Space → Fin 3 → Fin 3 → ℝ) (y : Space)
    (hF : ∀ i : Fin 3, Integrable (fun z => ∑ j : Fin 3, ∑ k : Fin 3, lerayKernel i j k τ (y - z) * F z j k))
    (hG : ∀ i : Fin 3, Integrable (fun z => ∑ j : Fin 3, ∑ k : Fin 3, lerayKernel i j k τ (y - z) * G z j k)) :
    kernelConv τ (F - G) y = kernelConv τ F y - kernelConv τ G y := by
  unfold kernelConv
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul, ← integral_sub (hF i) (hG i)]
  congr 1
  congr 1
  funext z
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem kernelConv_tensor_congr_ae (τ : ℝ) {a b : Space → Space} (h : a =ᵐ[volume] b) (y : Space) :
    kernelConv τ (tensorField a a) y = kernelConv τ (tensorField b b) y := by
  unfold kernelConv
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_congr_ae (g := fun z => ∑ j : Fin 3, ∑ k : Fin 3,
    lerayKernel i j k τ (y - z) * tensorField b b z j k)]
  filter_upwards [h] with z hz
  simp only [tensorField, hz]

theorem tensor_sub_eq (a b : Space → Space) :
    tensorField a a - tensorField b b = tensorField (a - b) a + tensorField b (a - b) := by
  funext z j k
  simp only [tensorField, Pi.sub_apply, Pi.add_apply, PiLp.sub_apply]
  ring

/-- `‖w ⊗ w - v ⊗ v‖_{L³} ≤ ‖w - v‖_{L⁶} ‖w‖ + ‖v‖ ‖w - v‖_{L⁶}` for `w`, `v` in `L⁶`. -/
theorem toReal_eLpNorm_tensor_sub_le (w v : L6R) :
    (eLpNorm (tensorField (w : Space → Space) w - tensorField (v : Space → Space) v) 3 volume).toReal ≤
      (eLpNorm ((w : Space → Space) - (v : Space → Space)) 6 volume).toReal * ‖w‖ +
        ‖v‖ * (eLpNorm ((w : Space → Space) - (v : Space → Space)) 6 volume).toReal := by
  have hw := Lp.memLp w
  have hv := Lp.memLp v
  have hd : MemLp ((w : Space → Space) - (v : Space → Space)) 6 volume := hw.sub hv
  have ed : eLpNorm ((w : Space → Space) - (v : Space → Space)) 6 volume =
      ENNReal.ofReal (eLpNorm ((w : Space → Space) - (v : Space → Space)) 6 volume).toReal :=
    (ENNReal.ofReal_toReal hd.eLpNorm_lt_top.ne).symm
  have ew : eLpNorm (w : Space → Space) 6 volume = ENNReal.ofReal ‖w‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal hw.eLpNorm_lt_top.ne]
  have ev : eLpNorm (v : Space → Space) 6 volume = ENNReal.ofReal ‖v‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal hv.eLpNorm_lt_top.ne]
  have h0 : 0 ≤ (eLpNorm ((w : Space → Space) - (v : Space → Space)) 6 volume).toReal := ENNReal.toReal_nonneg
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [tensor_sub_eq]
  calc eLpNorm (tensorField ((w : Space → Space) - (v : Space → Space)) w + tensorField (v : Space → Space) ((w : Space → Space) - (v : Space → Space))) 3 volume
      ≤ eLpNorm (tensorField ((w : Space → Space) - (v : Space → Space)) w) 3 volume +
          eLpNorm (tensorField (v : Space → Space) ((w : Space → Space) - (v : Space → Space))) 3 volume :=
        eLpNorm_add_le (by norm_num)
    _ ≤ eLpNorm ((w : Space → Space) - (v : Space → Space)) 6 volume * eLpNorm (w : Space → Space) 6 volume +
          eLpNorm (v : Space → Space) 6 volume * eLpNorm ((w : Space → Space) - (v : Space → Space)) 6 volume :=
        add_le_add (eLpNorm_tensorField_le hd.aestronglyMeasurable hw.aestronglyMeasurable) (eLpNorm_tensorField_le hv.aestronglyMeasurable hd.aestronglyMeasurable)
    _ = ENNReal.ofReal ((eLpNorm ((w : Space → Space) - (v : Space → Space)) 6 volume).toReal * ‖w‖ +
          ‖v‖ * (eLpNorm ((w : Space → Space) - (v : Space → Space)) 6 volume).toReal) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul h0,
          ENNReal.ofReal_mul (norm_nonneg _), ← ed, ← ew, ← ev]

/-- If `wₙ → v` in `L⁶`, then `kernelConv τ (wₙ ⊗ wₙ) y → kernelConv τ (v ⊗ v) y` for every `y`,
under a pointwise bound on `kernelConv τ`. The bound assumed is that for every `F` in `L³` and every
point `y` the integrals that define `kernelConv τ F y` exist and
`‖kernelConv τ F y‖ ≤ C τ⁻¹ ‖F‖_{L³}`. -/
theorem kernelConv_tendsto {C τ : ℝ}
    (hC : ∀ F : Space → Fin 3 → Fin 3 → ℝ, MemLp F 3 volume → ∀ y : Space,
      (∀ i : Fin 3, Integrable (fun z => ∑ j : Fin 3, ∑ k : Fin 3, lerayKernel i j k τ (y - z) * F z j k)) ∧
        ‖kernelConv τ F y‖ ≤ C * τ ^ (-(1 : ℝ)) * (eLpNorm F 3 volume).toReal)
    {w : ℕ → L6R} {v : L6R} (hw : Tendsto w atTop (𝓝 v)) (y : Space) :
    Tendsto (fun n => kernelConv τ (tensorField (w n : Space → Space) (w n : Space → Space)) y) atTop
      (𝓝 (kernelConv τ (tensorField (v : Space → Space) (v : Space → Space)) y)) := by
  have hT : ∀ n, MemLp (tensorField (w n : Space → Space) (w n : Space → Space)) 3 volume :=
    fun n => tensorField_memLp (Lp.memLp _) (Lp.memLp _)
  have hTv : MemLp (tensorField (v : Space → Space) (v : Space → Space)) 3 volume :=
    tensorField_memLp (Lp.memLp _) (Lp.memLp _)
  have ha : Tendsto (fun n => (eLpNorm ((w n : Space → Space) - (v : Space → Space)) 6 volume).toReal) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' w v).mp hw
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at h2
    exact h2
  have hnorm : Tendsto (fun n => ‖w n‖) atTop (𝓝 ‖v‖) := (continuous_norm.tendsto v).comp hw
  have hb : Tendsto (fun n => (eLpNorm ((w n : Space → Space) - (v : Space → Space)) 6 volume).toReal * ‖w n‖ +
      ‖v‖ * (eLpNorm ((w n : Space → Space) - (v : Space → Space)) 6 volume).toReal) atTop (𝓝 0) := by
    simpa using (ha.mul hnorm).add (tendsto_const_nhds.mul ha)
  have hd : Tendsto (fun n => (eLpNorm (tensorField (w n : Space → Space) (w n : Space → Space) -
      tensorField (v : Space → Space) (v : Space → Space)) 3 volume).toReal) atTop (𝓝 0) :=
    squeeze_zero (fun n => ENNReal.toReal_nonneg) (fun n => toReal_eLpNorm_tensor_sub_le (w n) v) hb
  have hK : Tendsto (fun n => C * τ ^ (-(1 : ℝ)) * (eLpNorm (tensorField (w n : Space → Space)
      (w n : Space → Space) - tensorField (v : Space → Space) (v : Space → Space)) 3 volume).toReal)
      atTop (𝓝 0) := by
    simpa using hd.const_mul (C * τ ^ (-(1 : ℝ)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hK
  rw [← kernelConv_sub τ _ _ y (hC _ (hT n) y).1 (hC _ hTv y).1]
  exact (hC _ ((hT n).sub hTv) y).2

end Internal.BilinKernel

open Internal.BilinKernel in
/-- The velocity of `bilinX τ u u` is `-kernelConv τ (v ⊗ v)` almost everywhere, with `v` the
velocity of `u`. This holds for `τ > 0` and `u` in `X` if `bilinX τ (embedX φ) (embedX φ) = embedX
(-kernelConv τ (φ ⊗ φ))` for a test field `φ` (`BilinTestKernel`), `-kernelConv τ (φ ⊗ φ)` is a
decay field (`KernelConvTestDecay`), and `‖kernelConv τ F y‖ ≤ C τ⁻¹ ‖F‖_{L³}`
(`KernelConvL3Pointwise`). The proof takes test fields `φₙ` with `embedX φₙ → u`: the left sides
converge in `L⁶`, hence almost everywhere along a subsequence, the right sides converge at every
point by `Breakdown.FarField.Internal.BilinKernel.kernelConv_tendsto`, and the limits agree. -/
theorem bilinKernel_of_test_decay (hBT : BilinTestKernel) (hTD : KernelConvTestDecay)
    (hLp : KernelConvL3Pointwise) : BilinKernel := by
  obtain ⟨C, hC⟩ := hLp
  intro τ hτ u
  obtain ⟨x, hxs, hxu⟩ := mem_closure_iff_seq_limit.mp (testDense_holds.2 u)
  choose φ hφ hφx using fun n => testSpan_holds (x n) (hxs n)
  have hvn : Tendsto (fun n => velocity (x n)) atTop (𝓝 (velocity u)) :=
    (velocity.continuous.tendsto u).comp hxu
  have hc : Continuous fun w : X => velocity (bilinX τ w w) :=
    velocity.continuous.comp ((bilinX τ).continuous.clm_apply continuous_id)
  have hLn : Tendsto (fun n => velocity (bilinX τ (x n) (x n))) atTop
      (𝓝 (velocity (bilinX τ u u))) := (hc.tendsto u).comp hxu
  have hv : ∀ n, (velocity (x n) : Space → Space) =ᵐ[volume] φ n := by
    intro n
    have h := Freq.velocity_test velocity_holds (hφ n)
    rwa [hφx n] at h
  have hKn : ∀ n, (velocity (bilinX τ (x n) (x n)) : Space → Space) =ᵐ[volume]
      fun y => -kernelConv τ (tensorField (φ n) (φ n)) y := by
    intro n
    have h1 : bilinX τ (x n) (x n) =
        embedX (fun y => -kernelConv τ (tensorField (φ n) (φ n)) y) := by
      rw [← hφx n]
      exact hBT τ hτ (φ n) (hφ n)
    rw [h1]
    exact velocityDecay_holds _ (hTD τ hτ (φ n) (hφ n))
  have hmeas : TendstoInMeasure volume (fun n => (velocity (bilinX τ (x n) (x n)) : Space → Space))
      atTop (velocity (bilinX τ u u) : Space → Space) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 6) (by norm_num)
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hLn)
  have hsub := hmeas.exists_seq_tendsto_ae
  obtain ⟨ns, hns, hae⟩ := hsub
  have hall : ∀ᵐ y ∂(volume : Measure Space), ∀ n,
      (velocity (bilinX τ (x n) (x n)) : Space → Space) y =
        -kernelConv τ (tensorField (φ n) (φ n)) y := by
    rw [ae_all_iff]
    intro n
    exact hKn n
  filter_upwards [hae, hall] with y hy1 hy2
  have hR : Tendsto (fun i => (velocity (bilinX τ (x (ns i)) (x (ns i))) : Space → Space) y) atTop
      (𝓝 (-kernelConv τ (tensorField (velocity u : Space → Space) (velocity u : Space → Space)) y)) := by
    have h := ((kernelConv_tendsto (hC τ hτ) hvn y).comp hns.tendsto_atTop).neg
    refine h.congr fun i => ?_
    have e1 : kernelConv τ (tensorField (velocity (x (ns i)) : Space → Space)
        (velocity (x (ns i)) : Space → Space)) y = kernelConv τ (tensorField (φ (ns i)) (φ (ns i))) y :=
      kernelConv_tensor_congr_ae τ (hv (ns i)) y
    exact (congrArg Neg.neg e1).trans (hy2 (ns i)).symm
  exact tendsto_nhds_unique hy1 hR

end Breakdown.FarField
