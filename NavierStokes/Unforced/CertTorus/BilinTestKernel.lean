/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.KernelStatementsIntegral
import PDE.Analysis.Scalar.ElementaryBounds
public import PDE.Analysis.Complex.Definitions

/-!
# For a test field the bilinear term is the embedded convolution with the Leray kernel

For a test field `φ` and `τ > 0`, the bilinear term defined by duality on the Fourier side is an
explicit convolution with the Leray kernel: `bilinX τ (embedX φ) (embedX φ) = embedX (-kernelConv τ
(φ ⊗ φ))`. `Breakdown.FarField.bilinTestKernel_of_kernel` proves this proposition,
`BilinTestKernel`, from six other propositions, by pairing both sides with every embedded test
field. `Breakdown.FarField.bilinKernel_of_test_decay` then passes to all of `X`, on the level of
velocities, and `NavierStokes.Unforced.CertTorus.IntegralEquationClosed` uses both.

## Motivation

The bilinear term `bilinX τ` is defined on the Fourier side by duality. The integral equation
of a profile uses the explicit kernel `lerayKernel`. The two must be identified. This module
does it for test fields: `bilinX τ (embedX φ) (embedX φ) = embedX (-kernelConv τ (φ ⊗ φ))`,
the proposition `BilinTestKernel`. It serves the integral equation of an orbit, a step of the
proof that a weak profile gives a profile, which the chain from a cell system to the statement
on the torus uses (question `unforced`).

## The idea

Two elements of `X` are equal if they have the same inner product with every embedded test
field, because these are dense. Let `ψ` be a test field and `χ = -Δψ`. On the left, the
definition of `bilinX` and the fact that the heat flow of a test field is the convolution
`heatConv τ` with the heat kernel give
`⟨bilinX τ (embedX φ) (embedX φ), embedX ψ⟩ = -∫ Σⱼ φⱼ ⟨∂ⱼφ, heatConv τ χ⟩`. Since `φ` is
divergence free, an integration by parts turns this into `∫ Σₖ φₖ ⟨∂ₖ (heatConv τ χ), φ⟩`. On
the right, the inner product of two embedded fields is `∫ ⟨f, -Δψ⟩`, so one needs
`∫ ⟨kernelConv τ (φ ⊗ φ), χ⟩`. The theorem of Fubini and the contraction identity
`∫ Σᵢ K_{ijk}(τ, x - z) χᵢ(z) dz = ∂ₖ (heatConv τ χ)ⱼ (x)`, with the oddness of the kernel,
give `-∫ Σₖ φₖ ⟨∂ₖ (heatConv τ χ), φ⟩`. The two sides agree.

## Main results

* **all** `Breakdown.FarField.bilinTestKernel_of_kernel`: `HeatConvTest`, `KernelContraction`,
  `KernelConvTestDecay`, `LerayKernelOdd`, `LerayKernelBound` and `LerayKernelMeasurable` imply
  `BilinTestKernel`: for `τ > 0` and every test field `φ`,
  `bilinX τ (embedX φ) (embedX φ) = embedX (-kernelConv τ (φ ⊗ φ))`.
* **all** `Breakdown.FarField.Internal.KernelPairing.kernel_pair`: under the four hypotheses
  on the kernel, for test fields `φ`, `χ` and `τ > 0`,
  `∫ ⟨kernelConv τ (φ ⊗ φ), χ⟩ = -∫ Σₖ φₖ ⟨∂ₖ (heatConv τ χ), φ⟩`.
* **all** `Breakdown.FarField.Internal.KernelPairing.inner_bilin_test`: under `HeatConvTest`,
  for test fields `φ`, `ψ`, the formula for
  `⟨bilinX τ (embedX φ) (embedX φ), embedX ψ⟩` stated above.
* **all** `Breakdown.FarField.Internal.KernelPairing.advect_by_parts`: for a test field `φ`
  and a smooth field `g`, `∫ Σⱼ φⱼ ⟨∂ⱼφ, g⟩ = -∫ Σₖ φₖ ⟨∂ₖg, φ⟩`.
* **all** `Breakdown.FarField.Internal.KernelPairing.eq_of_inner_test`: two elements of `X`
  with the same inner product against every embedded test field are equal.
* **all** `Breakdown.FarField.Internal.KernelPairing.isLapOf_heat_embed`,
  `Breakdown.FarField.Internal.KernelPairing.phi_ae`: under `HeatConvTest`, for a test field
  `ψ`, `embedX (heatConv τ (-Δψ))` is minus the Laplacian of `heatX τ (embedX ψ)` (`IsSspOf`),
  and `phiX τ (embedX ψ) = heatConv τ (-Δψ)` almost everywhere.

There are 3 further lemmas on coordinates.

## Relations

The propositions are defined in `NavierStokes.Unforced.CertTorus.KernelStatementsIdentify`
and `NavierStokes.Unforced.CertTorus.KernelStatements`. The hypotheses are proved in
`NavierStokes.Unforced.CertTorus.HeatConvTest`,
`NavierStokes.Unforced.CertTorus.KernelContraction`,
`NavierStokes.Unforced.CertTorus.KernelConvTestDecay`,
`NavierStokes.Unforced.CertTorus.LerayKernelOdd`,
`NavierStokes.Unforced.CertTorus.LerayKernelBound` and
`NavierStokes.Unforced.CertTorus.LerayKernelContinuity`. The theorem is used in
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed`; its conclusion is a hypothesis of
`Breakdown.FarField.bilinKernel_of_test_decay`.

## What stays open

Nothing: the implication is proved as stated, for test fields. The passage to all elements of
`X` is made in `NavierStokes.Unforced.CertTorus.BilinKernel`.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ContDiff

noncomputable section

namespace Breakdown.FarField

open Freq

namespace Internal.KernelPairing

/-- Two elements of `X` with the same inner product against every embedded test field are equal. -/
theorem eq_of_inner_test {A B : X}
    (h : ∀ ψ, IsTestField ψ → inner ℝ A (embedX ψ) = inner ℝ B (embedX ψ)) : A = B := by
  have hsub : (testSpan : Set X) ⊆ {x | inner ℝ (A - B) x = 0} := by
    intro x hx
    obtain ⟨ψ, hψ, rfl⟩ := testSpan_holds x hx
    show inner ℝ (A - B) (embedX ψ) = 0
    rw [inner_sub_left, h ψ hψ, sub_self]
  have hcl : IsClosed {x : X | inner ℝ (A - B) x = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hall := hcl.closure_subset_iff.mpr hsub
  rw [testDense_holds.2.closure_eq] at hall
  have h0 : inner ℝ (A - B) (A - B) = 0 := hall (mem_univ _)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

theorem isLapOf_heat_embed (hHT : HeatConvTest) {τ : ℝ} (hτ : 0 < τ) {ψ : Space → Space}
    (hψ : IsTestField ψ) :
    IsSspOf (heatX τ (embedX ψ)) (embedX (heatConv τ (negSsp ψ))) := by
  have hχ := Freq.negSsp_isTestField hψ
  rw [← (hHT (negSsp ψ) hχ τ hτ).2]
  have e1 : ((heatX τ (embedX (negSsp ψ)) : X) : L2C) = heatL2 τ (embedX (negSsp ψ)) :=
    heat_holds.2.2.2.2.2 τ _
  have e2 : ((heatX τ (embedX ψ) : X) : L2C) = heatL2 τ (embedX ψ) :=
    heat_holds.2.2.2.2.2 τ _
  have a1 := Freq.Internal.Heat.heat_ae Breakdown.Freq.fieldOpRealized τ ((embedX (negSsp ψ) : X) : L2C)
  have a2 := Freq.Internal.Heat.heat_ae Breakdown.Freq.fieldOpRealized τ ((embedX ψ : X) : L2C)
  have a3 := embedNegSsp_holds ψ hψ
  unfold IsSspOf at a3 ⊢
  rw [e1, e2]
  filter_upwards [a1, a2, a3] with ξ h1 h2 h3
  rw [h1, h2, h3, smul_comm]

theorem phi_ae (hHT : HeatConvTest) {τ : ℝ} (hτ : 0 < τ) {ψ : Space → Space}
    (hψ : IsTestField ψ) :
    (phiX τ (embedX ψ) : Space → Space) =ᵐ[volume] heatConv τ (negSsp ψ) := by
  have hχ := Freq.negSsp_isTestField hψ
  have hd := (hHT (negSsp ψ) hχ τ hτ).1
  exact (phi_holds.2 τ hτ (embedX ψ) _ (isLapOf_heat_embed hHT hτ hψ)).trans
    (velocityDecay_holds _ hd)

/-- If `HeatConvTest` holds, then for test fields `φ`, `ψ` and `τ > 0`, `⟨bilinX τ (embedX φ)
(embedX φ), embedX ψ⟩ = -∫ Σⱼ φⱼ ⟨∂ⱼφ, heatConv τ (negSsp ψ)⟩`. Here `negSsp ψ` is `-Δψ`. -/
theorem inner_bilin_test (hHT : HeatConvTest) {τ : ℝ} (hτ : 0 < τ) {φ ψ : Space → Space}
    (hφ : IsTestField φ) (hψ : IsTestField ψ) :
    inner ℝ (bilinX τ (embedX φ) (embedX φ)) (embedX ψ) =
      -∫ x, ∑ j : Fin 3, φ x j * inner ℝ (partialField φ j x) (heatConv τ (negSsp ψ) x) := by
  rw [Freq.Internal.bilinX_spec bilin_holds.1 hτ]
  unfold bilinForm trilinear
  have hv := Freq.velocity_test velocity_holds hφ
  have hp : ∀ᵐ x ∂volume, ∀ j : Fin 3,
      (partialX j (embedX φ) : Space → Space) x = partialField φ j x := by
    rw [ae_all_iff]
    intro j
    exact partial_holds.1 φ (isDecayField_of_isTestField hφ) j
  have hw := phi_ae hHT hτ hψ
  have e : (∫ x, ∑ j : Fin 3, (velocity (embedX φ) : Space → Space) x j *
      inner ℝ ((partialX j (embedX φ) : Space → Space) x) ((phiX τ (embedX ψ) : Space → Space) x)) =
      ∫ x, ∑ j : Fin 3, φ x j * inner ℝ (partialField φ j x) (heatConv τ (negSsp ψ) x) := by
    apply integral_congr_ae
    filter_upwards [hv, hp, hw] with x a b c
    simp only [a, b, c]
  rw [e]
  ring

/-- For a test field `φ` and a smooth field `g`, `∫ Σⱼ φⱼ ⟨∂ⱼφ, g⟩ = -∫ Σₖ φₖ ⟨∂ₖg, φ⟩`. -/
theorem advect_by_parts {φ g : Space → Space} (hφ : IsTestField φ) (hg : ContDiff ℝ ∞ g) :
    ∫ x, ∑ j : Fin 3, φ x j * inner ℝ (partialField φ j x) (g x) =
      -∫ x, ∑ k : Fin 3, φ x k * inner ℝ (fderiv ℝ g x (unitVector k)) (φ x) := by
  have hφs := hφ.1
  have hφc := hφ.2.1
  have hcj : ∀ j : Fin 3, ContDiff ℝ ∞ (fun y => φ y j) := fun j =>
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp hφs
  have hfj : ∀ j : Fin 3, ContDiff ℝ ∞ (fun y => φ y j • g y) := fun j => (hcj j).smul hg
  have hderiv : ∀ (j : Fin 3) (x : Space), fderiv ℝ (fun y => φ y j • g y) x (unitVector j) =
      fderiv ℝ φ x (unitVector j) j • g x + φ x j • fderiv ℝ g x (unitVector j) := by
    intro j x
    have hc : DifferentiableAt ℝ (fun y => φ y j) x := (hcj j).differentiable (by simp) x
    have hd : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
    rw [fderiv_fun_smul hc hd, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, PDE.Analysis.fderiv_coordinate (hφs.differentiable (by simp) x), add_comm]
  have hibp : ∀ j : Fin 3, ∫ x, inner ℝ (φ x j • g x) (fderiv ℝ φ x (unitVector j)) =
      -∫ x, inner ℝ (fderiv ℝ (fun y => φ y j • g y) x (unitVector j)) (φ x) := by
    intro j
    have hgc : HasCompactSupport (fun y => fderiv ℝ φ y (unitVector j)) :=
      hφc.fderiv_apply (𝕜 := ℝ) _
    have key := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
      (μ := volume) (B := innerSL ℝ) (v := unitVector j) (f := fun y => φ y j • g y) (g := φ)
      (integrable_inner_compact_right
        (smooth_dir (hfj j) _).continuous hφs.continuous hφc)
      (integrable_inner_compact_right (hfj j).continuous
        (smooth_dir hφs _).continuous hgc)
      (integrable_inner_compact_right (hfj j).continuous
        hφs.continuous hφc)
      (fun x _ => ((hfj j).differentiable (by simp)) x)
      (fun x _ => (hφs.differentiable (by simp)) x)
    exact key
  have hint1 : ∀ j : Fin 3,
      Integrable (fun x => inner ℝ (φ x j • g x) (fderiv ℝ φ x (unitVector j))) := fun j =>
    integrable_inner_compact_right (hfj j).continuous
      (smooth_dir hφs _).continuous
      (hφc.fderiv_apply (𝕜 := ℝ) _)
  have hint2 : ∀ j : Fin 3,
      Integrable (fun x => inner ℝ (fderiv ℝ (fun y => φ y j • g y) x (unitVector j)) (φ x)) :=
    fun j => integrable_inner_compact_right
      (smooth_dir (hfj j) _).continuous hφs.continuous hφc
  have e1 : (fun x => ∑ j : Fin 3, φ x j * inner ℝ (partialField φ j x) (g x)) =
      fun x => ∑ j : Fin 3, inner ℝ (φ x j • g x) (fderiv ℝ φ x (unitVector j)) := by
    funext x
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [real_inner_smul_left, real_inner_comm]
    rfl
  rw [e1, integral_finsetSum _ (fun j _ => hint1 j)]
  simp_rw [hibp]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun j _ => hint2 j)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hdiv := hφ.2.2 x
  unfold divergenceAt at hdiv
  simp only [hderiv, inner_add_left, real_inner_smul_left, Finset.sum_add_distrib,
    ← Finset.sum_mul, hdiv, zero_mul, zero_add]

/-- For test fields `φ`, `χ` and `τ > 0`, `∫ ⟨kernelConv τ (φ ⊗ φ), χ⟩ = -∫ Σₖ φₖ ⟨∂ₖ (heatConv τ
χ), φ⟩`, if four propositions on the Leray kernel hold. They are `KernelContraction`,
`LerayKernelOdd`, `LerayKernelBound` and `LerayKernelMeasurable`. -/
theorem kernel_pair (hKC : KernelContraction) (hOdd : LerayKernelOdd) (hB : LerayKernelBound)
    (hM : LerayKernelMeasurable) {τ : ℝ} (hτ : 0 < τ) {φ χ : Space → Space}
    (hφ : IsTestField φ) (hχ : IsTestField χ) :
    ∫ y, inner ℝ (kernelConv τ (tensorField φ φ) y) (χ y) =
      -∫ z, ∑ k : Fin 3, φ z k * inner ℝ (fderiv ℝ (heatConv τ χ) z (unitVector k)) (φ z) := by
  obtain ⟨C, hC⟩ := hB
  have hMb : ∀ (i j k : Fin 3) (x : Space), |lerayKernel i j k τ x| ≤ |C| / Real.sqrt τ ^ 4 := by
    intro i j k x
    have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
    have hle : Real.sqrt τ ^ 4 ≤ (‖x‖ + Real.sqrt τ) ^ 4 :=
      pow_le_pow_left₀ hs.le (le_add_of_nonneg_left (norm_nonneg x)) 4
    calc |lerayKernel i j k τ x| ≤ C / (‖x‖ + Real.sqrt τ) ^ 4 := hC i j k τ x hτ
      _ ≤ |C| / (‖x‖ + Real.sqrt τ) ^ 4 :=
        div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| / Real.sqrt τ ^ 4 := div_le_div_of_nonneg_left (abs_nonneg C) (by positivity) hle
  have hKm : ∀ i j k : Fin 3, Measurable (lerayKernel i j k τ) := fun i j k =>
    (hM i j k).comp measurable_prodMk_left
  have hcont : ∀ {f : Space → Space}, Continuous f → ∀ j : Fin 3, Continuous (fun z => f z j) :=
    fun hf j => (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp hf
  have hcs : ∀ {f : Space → Space}, HasCompactSupport f → ∀ j : Fin 3,
      HasCompactSupport (fun z => f z j) :=
    fun hf j => hf.comp_left (g := fun v : Space => v j) (by simp)
  have hχi : ∀ i : Fin 3, Integrable (fun y => χ y i) := fun i =>
    (hcont hχ.1.continuous i).integrable_of_hasCompactSupport (hcs hχ.2.1 i)
  have hΦ : ∀ j k : Fin 3, Integrable (fun z => φ z j * φ z k) := fun j k =>
    ((hcont hφ.1.continuous j).mul (hcont hφ.1.continuous k)).integrable_of_hasCompactSupport
      (hcs hφ.2.1 j).mul_right
  have hKy : ∀ (i j k : Fin 3) (a : Space) (f : Space → ℝ), Integrable f →
      Integrable (fun z => lerayKernel i j k τ (a - z) * f z) := fun i j k a f hf =>
    hf.bdd_mul (f := fun z => lerayKernel i j k τ (a - z))
      ((hKm i j k).comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hMb i j k _)
  have hKz : ∀ (i j k : Fin 3) (a : Space) (f : Space → ℝ), Integrable f →
      Integrable (fun y => lerayKernel i j k τ (y - a) * f y) := fun i j k a f hf =>
    hf.bdd_mul (f := fun y => lerayKernel i j k τ (y - a))
      ((hKm i j k).comp (continuous_id.sub continuous_const).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hMb i j k _)
  let F : Space → Space → ℝ := fun y z => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      lerayKernel i j k τ (y - z) * (χ y i * (φ z j * φ z k))
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    show Integrable (fun p : Space × Space => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      lerayKernel i j k τ (p.1 - p.2) * (χ p.1 i * (φ p.2 j * φ p.2 k))) (volume.prod volume)
    refine integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      integrable_finsetSum _ (fun k _ => ?_)))
    exact ((hχi i).mul_prod (hΦ j k)).bdd_mul
      (f := fun p : Space × Space => lerayKernel i j k τ (p.1 - p.2))
      ((hKm i j k).comp (continuous_fst.sub continuous_snd).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hMb i j k _)
  have step1 : ∀ y, inner ℝ (kernelConv τ (tensorField φ φ) y) (χ y) = ∫ z, F y z := by
    intro y
    have hI : ∀ i : Fin 3, Integrable (fun z => (∑ j : Fin 3, ∑ k : Fin 3,
        lerayKernel i j k τ (y - z) * tensorField φ φ z j k) * χ y i) := fun i =>
      (integrable_finsetSum _ (fun j _ => integrable_finsetSum _
        (fun k _ => hKy i j k y _ (hΦ j k)))).mul_const _
    unfold kernelConv
    rw [sum_inner]
    simp only [real_inner_smul_left, unit_inner]
    rw [Finset.sum_congr rfl (fun i _ => (integral_mul_const (χ y i) _).symm),
      ← integral_finsetSum _ (fun i _ => hI i)]
    congr 1
    funext z
    simp only [F, tensorField, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun k _ => by ring)))
  have hcontr : ∀ (j k : Fin 3) (z : Space),
      ∫ y, ∑ i : Fin 3, lerayKernel i j k τ (y - z) * χ y i =
        -fderiv ℝ (heatConv τ χ) z (unitVector k) j := by
    intro j k z
    rw [← hKC τ hτ χ hχ j k z, ← integral_neg]
    congr 1
    funext y
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← neg_sub z y, hOdd i j k τ (z - y)]
    ring
  have step3 : ∀ z, ∫ y, F y z =
      -∑ k : Fin 3, φ z k * inner ℝ (fderiv ℝ (heatConv τ χ) z (unitVector k)) (φ z) := by
    intro z
    have hre : (fun y => F y z) = fun y => ∑ j : Fin 3, ∑ k : Fin 3, (φ z j * φ z k) *
        ∑ i : Fin 3, lerayKernel i j k τ (y - z) * χ y i := by
      funext y
      simp only [F, Fin.sum_univ_three]
      ring
    have hint : ∀ j k : Fin 3,
        Integrable (fun y => ∑ i : Fin 3, lerayKernel i j k τ (y - z) * χ y i) :=
      fun j k => integrable_finsetSum _ (fun i _ => hKz i j k z _ (hχi i))
    rw [hre, integral_finsetSum _ (fun j _ => integrable_finsetSum _
      (fun k _ => (hint j k).const_mul _))]
    rw [Finset.sum_congr rfl (fun j _ => integral_finsetSum _ (fun k _ => (hint j k).const_mul _))]
    simp only [integral_const_mul, hcontr]
    simp only [inner_eq_sum, Fin.sum_univ_three]
    ring
  calc ∫ y, inner ℝ (kernelConv τ (tensorField φ φ) y) (χ y) = ∫ y, ∫ z, F y z := by
        congr 1
        funext y
        exact step1 y
    _ = ∫ z, ∫ y, F y z := integral_integral_swap hF
    _ = ∫ z, -∑ k : Fin 3, φ z k * inner ℝ (fderiv ℝ (heatConv τ χ) z (unitVector k)) (φ z) := by
        congr 1
        funext z
        exact step3 z
    _ = _ := integral_neg _

end Internal.KernelPairing

open Internal.KernelPairing in
/-- `HeatConvTest`, `KernelContraction`, `KernelConvTestDecay`, `LerayKernelOdd`, `LerayKernelBound`
and `LerayKernelMeasurable` imply `BilinTestKernel`. The conclusion says: for `τ > 0` and every test
field `φ`, `bilinX τ (embedX φ) (embedX φ) = embedX (-kernelConv τ (φ ⊗ φ))`. -/
theorem bilinTestKernel_of_kernel :
    HeatConvTest → KernelContraction → KernelConvTestDecay → LerayKernelOdd →
      LerayKernelBound → LerayKernelMeasurable → BilinTestKernel := by
  intro hHT hKC hTD hOdd hB hM τ hτ φ hφ
  apply eq_of_inner_test
  intro ψ hψ
  have hχ := Freq.negSsp_isTestField hψ
  have hgd := (hHT (negSsp ψ) hχ τ hτ).1
  have hfd := hTD τ hτ φ hφ
  rw [inner_bilin_test hHT hτ hφ hψ, advect_by_parts hφ hgd.1,
    pairingEmbed embedNormLinear_holds.1 embedNormLinear_holds.2 _ _ hfd
      (isDecayField_of_isTestField hψ),
    pairingByParts _ _ hfd hψ]
  unfold fieldPairing
  simp only [inner_neg_left, integral_neg]
  rw [kernel_pair hKC hOdd hB hM hτ hφ hχ]

end Breakdown.FarField
