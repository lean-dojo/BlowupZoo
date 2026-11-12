/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import Euler.Analysis.Cylinder.Sobolev.Basic
import Euler.Analysis.Sobolev.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import PDE.FDeriv.PartialDeriv
public import PDE.Analysis.Calculus.LocalExtension
import PDE.FDeriv.PartialDeriv.Energy
public import Euler.Analysis.Sobolev.Products.Estimates

/-!
# Sobolev embeddings for smooth fields on `ℝ³`

The Fourier estimates of `Euler.Analysis.Sobolev.Basic` apply to Schwartz functions. Here they are
transferred to arbitrary smooth fields `f : ℝ³ → F` whose Fréchet derivatives up to a
fixed order lie in `L²`, with the physical norm
`‖f‖_{H^s} = ∑_{j ≤ s} ‖D^j f‖_{L²}` (`tensorSobolevNorm`). The transfer multiplies `f`
by a fixed bump around the point of evaluation (`localize`), which gives a Schwartz
function whose second directional derivatives are controlled by Leibniz's rule.
The results are the embedding `H² ↪ L^∞` (`smooth_pointwise_le_H2`) and its consequence
`‖Df(x)‖ ≤ 3 C ‖f‖_{H³}` (`smooth_fderiv_le_H3`, and `real_smooth_fderiv_le_H3` for real
vector fields). These are the embeddings `H³ ↪ C¹_b` used in the local theory of §5.1 and
in the continuation argument of §6.3 of the paper. The bump, equal to one on the unit ball and
supported in the ball of radius two, and the bound of an operator norm by its values on the
coordinate basis come from LeanPDE.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.1 and 6.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.1 and 20.
-/

public section

noncomputable section

section

namespace Euler.SmoothSobolev

open MeasureTheory FourierTransform Euler.Sobolev Euler.SobolevProducts PDE
open PDE.Analysis (standardBump)
open scoped SchwartzMap ENNReal NNReal ContDiff Topology LineDeriv

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The Fourier `H²` norm is bounded by the `L²` norms of `f` and of its pure second
derivatives: `‖f‖_{H²} ≤ ‖f‖_{L²} + (2π)^{-2} ∑ᵢ ‖∂ᵢ² f‖_{L²}`. The `2π` comes from Mathlib's
Fourier normalization. -/
private theorem sobolevNorm_two_le_pure_derivatives (d : ℕ) (f : 𝓢(ℝ^d, F)) :
    sobolevNorm d 2 f ≤
      ‖f.toLp 2‖ + (2 * Real.pi) ^ (-2 : ℤ) *
        ∑ i : Fin d, ‖(directional d 2 (EuclideanSpace.single i 1) f).toLp 2‖ := by
  let g : Option (Fin d) → 𝓢(ℝ^d, F) := fun i ↦ match i with
    | none => 𝓕 f
    | some i => ((2 * Real.pi) ^ (-2 : ℤ) : ℝ) •
        𝓕 (directional d 2 (EuclideanSpace.single i 1) f)
  have hpoint (ξ : ℝ^d) :
      ‖weightedFourier d 2 f ξ‖ ≤ 1 * ∑ i, ‖g i ξ‖ := by
    rw [weightedFourier_apply, norm_smul, Real.norm_of_nonneg (besselWeight_pos d 2 ξ).le]
    have hg : ∑ i, ‖g i ξ‖ = (1 + ∑ i, ‖ξ i‖ ^ 2) * ‖𝓕 f ξ‖ := by
      rw [Fintype.sum_option]
      simp only [g, smul_apply, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (-2 : ℤ)),
        fourier_directional_norm, EuclideanSpace.inner_single_right,
        starRingEnd_apply, star_trivial]
      have hp : (2 * Real.pi) ^ (-2 : ℤ) * (2 * Real.pi) ^ (2 : ℕ) = 1 := by norm_num
      simp_rw [← mul_assoc, hp, one_mul]
      rw [add_mul, one_mul, Finset.sum_mul]
    rw [hg]
    nlinarith [mul_le_mul_of_nonneg_right
      (le_of_eq (show besselWeight d 2 ξ = 1 + ∑ i, ‖ξ i‖ ^ 2 by
        norm_num [besselWeight, EuclideanSpace.norm_sq_eq]))
      (norm_nonneg (𝓕 f ξ))]
  have h := normLp_le_sum d (weightedFourier d 2 f) g 1
    (by norm_num) hpoint
  have hnorm : ∑ i, ‖(g i).toLp 2‖ = ‖f.toLp 2‖ +
      (2 * Real.pi) ^ (-2 : ℤ) * ∑ i : Fin d,
        ‖(directional d 2 (EuclideanSpace.single i 1) f).toLp 2‖ := by
    rw [Fintype.sum_option]
    simp only [g]
    change ‖(𝓕 f).toLp 2‖ + ∑ i,
      ‖SchwartzMap.toLpCLM ℝ F 2 volume (((2 * Real.pi) ^ (-2 : ℤ)) •
        𝓕 (directional d 2 (EuclideanSpace.single i 1) f))‖ = _
    simp only [map_smul, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (-2 : ℤ)),
      SchwartzMap.toLpCLM_apply, SchwartzMap.norm_fourier_toL2_eq, Finset.mul_sum]
  rw [hnorm, one_mul] at h
  exact h

/-- Pointwise `H²` embedding on `ℝ³` in terms of pure second derivatives:
`‖f(x)‖ ≤ C_{3,2} (‖f‖_{L²} + (2π)^{-2} ∑ᵢ ‖∂ᵢ² f‖_{L²})`. -/
theorem pointwise_le_L2_second_derivatives (f : 𝓢(ℝ^3, F)) (x : ℝ^3) :
    ‖f x‖ ≤ embeddingConstant 3 2 (by norm_num) *
      (‖f.toLp 2‖ + (2 * Real.pi) ^ (-2 : ℤ) *
        ∑ i : Fin 3, ‖(directional 3 2 (EuclideanSpace.single i 1) f).toLp 2‖) := by
  have hA := norm_apply_le_sobolevNorm 3 2 (by norm_num) f x
  have hB := mul_le_mul_of_nonneg_left (sobolevNorm_two_le_pure_derivatives 3 f)
    (show 0 ≤ embeddingConstant 3 2 (by norm_num) from norm_nonneg _)
  exact hA.trans hB

/-- The physical Sobolev norm `∑_{j ≤ s} ‖D^j f‖_{L²}` of a field on `ℝ³`, built from Fréchet
derivatives. Each term is the `toReal` of an `eLpNorm`, so it is only meaningful for fields
whose derivatives are in `L²`. -/
noncomputable def tensorSobolevNorm (s : ℕ) (f : ℝ^3 → F) : ℝ :=
  Finset.sum (Finset.range (s+1)) (fun j ↦ (eLpNorm (iteratedFDeriv ℝ j f) 2 volume).toReal)

omit [CompleteSpace F] in
/-- The physical Sobolev norm is monotone in the order. -/
private theorem tensorSobolevNorm_mono {s t : ℕ} (hst : s ≤ t) (f : ℝ^3 → F) :
    tensorSobolevNorm s f ≤ tensorSobolevNorm t f :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ ↦ ENNReal.toReal_nonneg)

/-- The pointwise sum `∑_{j ≤ s} ‖D^j f(x)‖` of derivative norms at `x`. -/
noncomputable def derivativeMagnitude (s : ℕ) (f : ℝ^3 → F) (x : ℝ^3) : ℝ :=
  Finset.sum (Finset.range (s+1)) (fun j ↦ ‖iteratedFDeriv ℝ j f x‖)

omit [CompleteSpace F] in
/-- The pointwise derivative magnitude is nonnegative. -/
private theorem derivativeMagnitude_nonneg (s : ℕ) (f : ℝ^3 → F) (x : ℝ^3) :
    0 ≤ derivativeMagnitude s f x := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)

omit [CompleteSpace F] in
/-- If `D^j f ∈ L²` for `j ≤ s`, the pointwise derivative magnitude is in `L²`. -/
theorem derivativeMagnitude_memLp (s : ℕ) (f : ℝ^3 → F)
    (hfL2 : ∀ j ≤ s, MemLp (iteratedFDeriv ℝ j f) 2 volume) :
    MemLp (derivativeMagnitude s f) 2 volume :=
  memLp_finsetSum _ (fun j hj ↦ (hfL2 j (by have := Finset.mem_range.1 hj; omega)).norm)

omit [CompleteSpace F] in
/-- The `L²` norm of the pointwise derivative magnitude is at most `‖f‖_{H^s}` (triangle
inequality). -/
private theorem derivativeMagnitude_L2_le (s : ℕ) (f : ℝ^3 → F)
    (hfL2 : ∀ j ≤ s, MemLp (iteratedFDeriv ℝ j f) 2 volume) :
    ‖(derivativeMagnitude_memLp s f hfL2).toLp (derivativeMagnitude s f)‖ ≤
      tensorSobolevNorm s f := by
  have he : derivativeMagnitude s f = ∑ j ∈ Finset.range (s + 1), fun x ↦
      ‖iteratedFDeriv ℝ j f x‖ := by
    funext x
    simp [derivativeMagnitude]
  have hA : eLpNorm (derivativeMagnitude s f) 2 volume ≤
      ∑ j ∈ Finset.range (s+1), eLpNorm (iteratedFDeriv ℝ j f) 2 volume := by
    rw [he]
    calc
      _ ≤ ∑ j ∈ Finset.range (s+1),
          eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ j f x‖) 2 volume :=
        eLpNorm_sum_le (by norm_num)
      _ = _ := Finset.sum_congr rfl fun j hj ↦
        eLpNorm_norm _ (hfL2 j (by have := Finset.mem_range.1 hj; omega)).aestronglyMeasurable
  have hfin (j : ℕ) (hj : j ∈ Finset.range (s+1)) : eLpNorm (iteratedFDeriv ℝ j f) 2 volume ≠ ⊤ :=
    (hfL2 j (by have := Finset.mem_range.1 hj; omega)).eLpNorm_ne_top
  have hB := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) hA
  rw [ENNReal.toReal_sum hfin] at hB
  rw [Lp.norm_toLp]
  exact hB

/-- The fixed bump `standardBump 3` as a Schwartz function. -/
noncomputable def unitBumpSchwartz : 𝓢(ℝ^3, ℝ) :=
  (standardBump 3).hasCompactSupport.toSchwartzMap (standardBump 3).contDiff

/-- The sup bound `sup |D^j χ|` of the fixed bump `χ`. -/
noncomputable def unitBumpBound (j : ℕ) : NNReal :=
  ⟨SchwartzMap.seminorm ℝ 0 j unitBumpSchwartz, apply_nonneg _ _⟩

/-- The Leibniz coefficient `∑_{j ≤ n} (n choose j) sup |D^j χ|` for localizing an order-`n`
derivative with the fixed bump. -/
noncomputable def unitBumpCoefficient (n : ℕ) : NNReal :=
  Finset.sum (Finset.range (n+1)) (fun j ↦ (n.choose j : ℝ≥0) * unitBumpBound j)

/-- The localization `z ↦ χ(z) f(x + z)` of a smooth field about `x`, a Schwartz function. -/
noncomputable def localize (f : ℝ^3 → F) (hf : ContDiff ℝ ∞ f)
    (x : ℝ^3) : 𝓢(ℝ^3, F) :=
  ((standardBump 3).hasCompactSupport.smul_right (f' := fun z ↦ f (x+z))).toSchwartzMap
    ((standardBump 3).contDiff.smul (hf.comp (contDiff_const.add contDiff_id)))

omit [CompleteSpace F] in
/-- Unfolding `localize`. -/
@[simp] private theorem localize_apply (f : ℝ^3 → F) (hf : ContDiff ℝ ∞ f) (x z : ℝ^3) :
    localize f hf x z = standardBump 3 z • f (x+z) := rfl

omit [CompleteSpace F] in
/-- The localization about `x` takes the value `f(x)` at the origin. -/
private theorem localize_zero (f : ℝ^3 → F) (hf : ContDiff ℝ ∞ f) (x : ℝ^3) :
    localize f hf x 0 = f x := by
  rw [localize_apply, (standardBump 3).one_of_mem_closedBall (by simp [standardBump]), one_smul,
    add_zero]

omit [CompleteSpace F] in
/-- Leibniz bound for the localization: `‖D^n (χ f(x + ·))(z)‖` is at most the bump coefficients
times the derivative magnitude of `f` at `x + z`. -/
private theorem localize_tensor_bound (n : ℕ) (f : ℝ^3 → F) (hf : ContDiff ℝ ∞ f) (x z : ℝ^3) :
    ‖iteratedFDeriv ℝ n (localize f hf x) z‖ ≤
      (unitBumpCoefficient n : ℝ) * derivativeMagnitude n f (x+z) := by
  have hshift : ContDiff ℝ ∞ (fun z ↦ f (x+z)) := hf.comp (contDiff_const.add contDiff_id)
  have hA := norm_iteratedFDeriv_smul_le (standardBump 3).contDiff
    hshift z (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  apply hA.trans
  have hb (j : ℕ) : ‖iteratedFDeriv ℝ j (standardBump 3) z‖ ≤ unitBumpBound j :=
    SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ unitBumpSchwartz j z
  have hd (j : ℕ) (_ : j ∈ Finset.range (n+1)) :
      ‖iteratedFDeriv ℝ (n-j) (fun z ↦ f (x+z)) z‖ ≤ derivativeMagnitude n f (x+z) := by
    rw [iteratedFDeriv_comp_add_left]
    exact Finset.single_le_sum (f := fun k ↦ ‖iteratedFDeriv ℝ k f (x+z)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.2 (by omega))
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℝ) * unitBumpBound j) *
        derivativeMagnitude n f (x + z) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hb j) (Nat.cast_nonneg _)) (hd j hj)
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (unitBumpBound j).coe_nonneg)
    _ = _ := by
      simp only [unitBumpCoefficient, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_natCast,
        Finset.sum_mul]

omit [CompleteSpace F] in
/-- A pure derivative `∂ᵢⁿ` of the localization has `L²` norm at most
`unitBumpCoefficient n · ‖f‖_{H^n}`. -/
private theorem localize_directional_L2_le (n : ℕ) (i : Fin 3) (f : ℝ^3 → F)
    (hf : ContDiff ℝ ∞ f) (hfL2 : ∀ j ≤ n, MemLp (iteratedFDeriv ℝ j f) 2 volume) (x : ℝ^3) :
    ‖(directional 3 n (EuclideanSpace.single i 1) (localize f hf x)).toLp 2‖ ≤
      (unitBumpCoefficient n : ℝ) * tensorSobolevNorm n f := by
  have hq := derivativeMagnitude_memLp n f hfL2
  have htrans := measurePreserving_add_left (volume : Measure (ℝ^3)) x
  have hqt : MemLp (fun z ↦ derivativeMagnitude n f (x + z)) 2 volume :=
      hq.comp_measurePreserving htrans
  have hb (z : ℝ^3) :
      ‖directional 3 n (EuclideanSpace.single i 1) (localize f hf x) z‖ ≤
        (unitBumpCoefficient n : ℝ) * ‖derivativeMagnitude n f (x+z)‖ := by
    rw [directional, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv,
      Real.norm_of_nonneg (derivativeMagnitude_nonneg n f (x+z))]
    have hA := (iteratedFDeriv ℝ n (localize f hf x) z).le_opNorm
      (fun _ : Fin n ↦ EuclideanSpace.single i (1 : ℝ))
    simp only [PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] at hA
    exact hA.trans (localize_tensor_bound n f hf x z)
  have hA := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (μ := (volume : Measure (ℝ^3)))
    (directional 3 n (EuclideanSpace.single i 1) (localize f hf x)).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall hb) 2
  have hfin : (unitBumpCoefficient n : ℝ≥0∞) *
      eLpNorm (fun z ↦ derivativeMagnitude n f (x+z)) 2 volume ≠ ⊤ := by finiteness
  have hB := ENNReal.toReal_mono hfin hA
  have he : eLpNorm (fun z ↦ derivativeMagnitude n f (x+z)) 2 volume =
      eLpNorm (derivativeMagnitude n f) 2 volume := by
    simpa only [Function.comp_def] using eLpNorm_comp_measurePreserving
      (p := (2 : ℝ≥0∞)) hq.aestronglyMeasurable htrans
  rw [he] at hB
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal] at hB
  rw [SchwartzMap.norm_toLp]
  have hC :=
      mul_le_mul_of_nonneg_left (derivativeMagnitude_L2_le n f hfL2)
      (unitBumpCoefficient n).coe_nonneg
  rw [Lp.norm_toLp] at hC
  exact hB.trans hC

/-- The `H² → L^∞` embedding constant on `ℝ³` for smooth fields:
`C_{3,2} (c₀ + 3 (2π)^{-2} c₂)`, where `c₀, c₂` are the bump Leibniz coefficients. -/
noncomputable def smoothEmbeddingConstant : ℝ :=
  embeddingConstant 3 2 (by norm_num) *
    ((unitBumpCoefficient 0 : ℝ) + (2 * Real.pi)^(-2 : ℤ) * 3 * unitBumpCoefficient 2)

/-- The smooth embedding constant is nonnegative. -/
theorem smoothEmbeddingConstant_nonneg : 0 ≤ smoothEmbeddingConstant := by
  have h : 0 ≤ embeddingConstant 3 2 (by norm_num) := norm_nonneg _
  unfold smoothEmbeddingConstant
  positivity

/-- The embedding `H² ↪ L^∞` on `ℝ³` for smooth fields with values in a complex Hilbert space:
`‖f(x)‖ ≤ C ‖f‖_{H²}`. -/
theorem smooth_pointwise_le_H2 (f : ℝ^3 → F) (hf : ContDiff ℝ ∞ f)
    (hfL2 : ∀ j ≤ 2, MemLp (iteratedFDeriv ℝ j f) 2 volume) (x : ℝ^3) :
    ‖f x‖ ≤ smoothEmbeddingConstant * tensorSobolevNorm 2 f := by
  have hzero := localize_directional_L2_le 0 0 f hf (fun j hj ↦ hfL2 j (by omega)) x
  have he : directional 3 0 (EuclideanSpace.single 0 1) (localize f hf x) = localize f hf x := by
    rfl
  rw [he] at hzero
  have hzero' :=
      hzero.trans (mul_le_mul_of_nonneg_left (tensorSobolevNorm_mono (show 0 ≤ 2 by omega) f)
    (unitBumpCoefficient 0).coe_nonneg)
  have htwo :
      (∑ i : Fin 3, ‖(directional 3 2 (EuclideanSpace.single i 1) (localize f hf x)).toLp 2‖) ≤
      3 * ((unitBumpCoefficient 2 : ℝ) * tensorSobolevNorm 2 f) := by
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) ↦
      localize_directional_L2_le 2 i f hf hfL2 x)
  have hA := pointwise_le_L2_second_derivatives (localize f hf x) 0
  rw [localize_zero] at hA
  have hB := add_le_add hzero' (mul_le_mul_of_nonneg_left htwo
    (zpow_nonneg (by positivity : (0 : ℝ) ≤ 2*Real.pi) (-2 : ℤ)))
  have hC :=
      mul_le_mul_of_nonneg_left hB (show 0 ≤ embeddingConstant 3 2 (by norm_num) from norm_nonneg _)
  have harith (C A B p S : ℝ) : C * (A*S+p*(3*(B*S))) = (C*(A+p*3*B))*S := by ring
  exact hA.trans (hC.trans_eq (harith _ _ _ _ _))

omit [CompleteSpace F] in
/-- `‖D^j ∂ᵢ f‖ ≤ ‖D^{j+1} f‖` pointwise. -/
private theorem partialDeriv_tensor_bound (j : ℕ) (i : Fin 3) (f : ℝ^3 → F)
    (hf : ContDiff ℝ ∞ f) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ j (∂[i] f) x‖ ≤ ‖iteratedFDeriv ℝ (j+1) f x‖ := by
  let L : (ℝ^3 →L[ℝ] F) →L[ℝ] F :=
    ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i 1)
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound (by norm_num)
    intro A
    simpa only [L, ContinuousLinearMap.apply_apply, PiLp.norm_single, norm_one,
          one_mul, mul_one] using
      A.le_opNorm (EuclideanSpace.single i (1 : ℝ))
  have hA := L.norm_iteratedFDeriv_comp_left (x := x)
    (hf.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).contDiffAt
    (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  change ‖iteratedFDeriv ℝ j (∂[i] f) x‖ ≤ _ at hA
  have hB := mul_le_mul_of_nonneg_right hL (norm_nonneg (iteratedFDeriv ℝ j (fderiv ℝ f) x))
  rw [one_mul, norm_iteratedFDeriv_fderiv] at hB
  rw [norm_iteratedFDeriv_fderiv] at hA
  exact hA.trans hB

omit [CompleteSpace F] in
/-- If `D^{j+1} f ∈ L²` then `D^j ∂ᵢ f ∈ L²`. -/
private theorem partialDeriv_tensor_memLp {j : ℕ} (i : Fin 3) (f : ℝ^3 → F)
    (hf : ContDiff ℝ ∞ f) (hfL2 : MemLp (iteratedFDeriv ℝ (j + 1) f) 2 volume) :
    MemLp (iteratedFDeriv ℝ j (∂[i] f)) 2 volume :=
  hfL2.of_le
      ((contDiff_top_partialDeriv (i := i) hf).continuous_iteratedFDeriv
        (by simp)).aestronglyMeasurable
    (Filter.Eventually.of_forall (partialDeriv_tensor_bound j i f hf))

omit [CompleteSpace F] in
/-- A coordinate derivative loses one order: `‖∂ᵢ f‖_{H²} ≤ ‖f‖_{H³}`. -/
private theorem partialDeriv_H2_le_H3 (i : Fin 3) (f : ℝ^3 → F)
    (hf : ContDiff ℝ ∞ f) (hfL2 : ∀ j ≤ 3, MemLp (iteratedFDeriv ℝ j f) 2 volume) :
    tensorSobolevNorm 2 (∂[i] f) ≤ tensorSobolevNorm 3 f := by
  have hA : tensorSobolevNorm 2 (∂[i] f) ≤
      ∑ j ∈ Finset.range 3, (eLpNorm (iteratedFDeriv ℝ (j+1) f) 2 volume).toReal := by
    apply Finset.sum_le_sum
    intro j hj
    have hj3 : j+1 ≤ 3 := by have := Finset.mem_range.1 hj; omega
    exact ENNReal.toReal_mono (hfL2 (j+1) hj3).eLpNorm_ne_top
      (eLpNorm_mono (partialDeriv_tensor_memLp i f hf (hfL2 (j+1) hj3)).aestronglyMeasurable
        (partialDeriv_tensor_bound j i f hf))
  refine hA.trans ?_
  unfold tensorSobolevNorm
  rw [Finset.sum_range_succ' _ 3]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- The embedding `H³ ↪ C¹_b` on `ℝ³`: `‖Df(x)‖ ≤ 3 C ‖f‖_{H³}`, with `C` the `H²` embedding
constant. The factor `3` is the number of coordinate directions. -/
private theorem smooth_fderiv_le_H3 (f : ℝ^3 → F) (hf : ContDiff ℝ ∞ f)
    (hfL2 : ∀ j ≤ 3, MemLp (iteratedFDeriv ℝ j f) 2 volume) (x : ℝ^3) :
    ‖fderiv ℝ f x‖ ≤ (3 * smoothEmbeddingConstant) * tensorSobolevNorm 3 f := by
  have hA := (fderiv ℝ f x).norm_le_sum_norm_apply_single
  have hB (i : Fin 3) : ‖∂[i] f x‖ ≤ smoothEmbeddingConstant * tensorSobolevNorm 3 f := by
    have hC :=
        smooth_pointwise_le_H2 (∂[i] f) (contDiff_top_partialDeriv (i := i) hf)
      (fun j hj ↦ partialDeriv_tensor_memLp i f hf (hfL2 (j+1) (by omega))) x
    exact hC.trans (mul_le_mul_of_nonneg_left (partialDeriv_H2_le_H3 i f hf hfL2)
      smoothEmbeddingConstant_nonneg)
  have hC := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) ↦ hB i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hC
  exact hA.trans (hC.trans_eq (mul_assoc _ _ _).symm)

/-- The physical Sobolev norm `∑_{j ≤ s} ‖D^j f‖_{L²}` of a real vector field `ℝ³ → ℝ^q`. -/
@[expose] noncomputable def realTensorSobolevNorm (q s : ℕ) (f : ℝ^3 → ℝ^q) : ℝ :=
  Finset.sum (Finset.range (s+1)) (fun j ↦ (eLpNorm (iteratedFDeriv ℝ j f) 2 volume).toReal)

/-- Complexifying the values does not change derivative norms. -/
private theorem complexification_tensor_norm (q j : ℕ) (f : ℝ^3 → ℝ^q)
    (hf : ContDiff ℝ ∞ f) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ j (complexify q ∘ f) x‖ = ‖iteratedFDeriv ℝ j f x‖ :=
  (complexify q).norm_iteratedFDeriv_comp_left hf.contDiffAt (by simp)

/-- Complexifying the values preserves `L²` membership of each derivative. -/
theorem complexification_tensor_memLp (q j : ℕ) (f : ℝ^3 → ℝ^q)
    (hf : ContDiff ℝ ∞ f) (hfL2 : MemLp (iteratedFDeriv ℝ j f) 2 volume) :
    MemLp (iteratedFDeriv ℝ j (complexify q ∘ f)) 2 volume := by
  have hc : Continuous (iteratedFDeriv ℝ j (complexify q ∘ f)) :=
    ((complexify q).contDiff.comp hf).continuous_iteratedFDeriv (by simp)
  apply hfL2.of_le hc.aestronglyMeasurable
  filter_upwards [] with x
  exact (complexification_tensor_norm q j f hf x).le

/-- Complexifying the values preserves the physical Sobolev norm. -/
theorem complexification_sobolevNorm (q s : ℕ) (f : ℝ^3 → ℝ^q)
    (hf : ContDiff ℝ ∞ f) :
    tensorSobolevNorm s (complexify q ∘ f) = realTensorSobolevNorm q s f := by
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact eLpNorm_congr_norm_ae
    (((complexify q).contDiff.comp hf).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
    (hf.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
    (Filter.Eventually.of_forall (complexification_tensor_norm q j f hf))

/-- The embedding `H³ ↪ C¹_b` for real vector fields on `ℝ³`: `‖Df(x)‖ ≤ 3 C ‖f‖_{H³}`. -/
theorem real_smooth_fderiv_le_H3 (q : ℕ) (f : ℝ^3 → ℝ^q) (hf : ContDiff ℝ ∞ f)
    (hfL2 : ∀ j ≤ 3, MemLp (iteratedFDeriv ℝ j f) 2 volume) (x : ℝ^3) :
    ‖fderiv ℝ f x‖ ≤ (3 * smoothEmbeddingConstant) * realTensorSobolevNorm q 3 f := by
  have h := smooth_fderiv_le_H3 (complexify q ∘ f) ((complexify q).contDiff.comp hf)
    (fun j hj ↦ complexification_tensor_memLp q j f hf (hfL2 j hj)) x
  have he : ‖fderiv ℝ (complexify q ∘ f) x‖ = ‖fderiv ℝ f x‖ := by
    simpa only [norm_iteratedFDeriv_one] using complexification_tensor_norm q 1 f hf x
  rw [he, complexification_sobolevNorm q 3 f hf] at h
  exact h

end Euler.SmoothSobolev

end

end
