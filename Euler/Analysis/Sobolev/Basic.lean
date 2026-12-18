/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import CAS.Notation

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.CStarAlgebra.Classes
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Fourier Sobolev norms on `ℝ^d`

For a Schwartz function `f` on `ℝ^d` the order-`s` Sobolev norm is
`‖f‖_{Hˢ} = ‖(1 + |ξ|²)^{s/2} 𝓕f(ξ)‖_{L²}`, with Mathlib's Fourier transform
`𝓕f(ξ) = ∫ e^{-2πi⟨x,ξ⟩} f(x) dx`. With this normalization the norm is equivalent to,
not equal to, the textbook `Hˢ` norm, which is why factors of `2π` appear when it is
compared with physical derivatives. The main result is the pointwise embedding
`‖f(x)‖ ≤ C_{d,s} ‖f‖_{Hˢ}` for `s > d/2` (`norm_apply_le_sobolevNorm`): Fourier inversion
bounds `f` by `‖𝓕f‖_{L¹}`, and Cauchy-Schwarz against the reciprocal weight, which lies in
`L²` exactly when `2s > d`, bounds that by the `Hˢ` norm. The constant `C_{d,s}` is the `L²`
norm of the reciprocal weight. The file also provides the coordinatewise complexification
isometry `ℝ^q → ℂ^q` used to apply these complex estimates to real fields.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

section

namespace Euler.Sobolev

open MeasureTheory FourierTransform
open scoped SchwartzMap ENNReal ContDiff

/-- The Fourier weight defining the inhomogeneous Sobolev order `s`. -/
@[expose] noncomputable def besselWeight (d : ℕ) (s : ℝ) (ξ : ℝ^d) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ (s / 2)

/-- The Bessel weight `ξ ↦ (1 + |ξ|²)^{s/2}` has temperate growth, so multiplying by it
preserves Schwartz space. -/
private theorem besselWeight_temperate (d : ℕ) (s : ℝ) :
    (besselWeight d s).HasTemperateGrowth :=
  Function.hasTemperateGrowth_one_add_norm_sq_rpow (ℝ^d) (s / 2)

/-- The Bessel weight is strictly positive. -/
theorem besselWeight_pos (d : ℕ) (s : ℝ) (ξ : ℝ^d) : 0 < besselWeight d s ξ := by cas

/-- The weights of orders `-s` and `s` are reciprocal: `⟨ξ⟩^{-s} ⟨ξ⟩^{s} = 1`. -/
private theorem besselWeight_neg_mul (d : ℕ) (s : ℝ) (ξ : ℝ^d) :
    besselWeight d (-s) ξ * besselWeight d s ξ = 1 := by cas

/-- The reciprocal weight `(1 + |ξ|²)^{-s/2}` is square integrable on `ℝ^d` when `d < 2s`. -/
theorem reciprocal_weight_memLp (d : ℕ) (s : ℝ) (hs : (d : ℝ) < 2 * s) :
    MemLp (besselWeight d (-s)) 2 (volume : Measure (ℝ^d)) := by
  have hm : AEStronglyMeasurable (besselWeight d (-s)) (volume : Measure (ℝ^d)) :=
    (besselWeight_temperate d (-s)).1.continuous.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).2
  have hi : Integrable (fun ξ : ℝ^d ↦ (1 + ‖ξ‖ ^ 2) ^ (-(2 * s) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (by simpa using hs)
  apply hi.congr
  filter_upwards with ξ
  dsimp only [besselWeight]
  rw [← Real.rpow_mul_natCast (by positivity)]
  congr 1
  push_cast
  ring

/-- The reciprocal Bessel weight `(1 + |ξ|²)^{-s/2}` as an element of `L²(ℝ^d)`, for `d < 2s`. -/
noncomputable def reciprocalWeightLp (d : ℕ) (s : ℝ) (hs : (d : ℝ) < 2 * s) :
    Lp ℝ 2 (volume : Measure (ℝ^d)) :=
  (reciprocal_weight_memLp d s hs).toLp (besselWeight d (-s))

/-- The Sobolev embedding constant `C_{d,s} = ‖(1 + |ξ|²)^{-s/2}‖_{L²}`, finite for `d < 2s`. -/
@[expose] noncomputable def embeddingConstant (d : ℕ) (s : ℝ) (hs : (d : ℝ) < 2 * s) : ℝ :=
  ‖reciprocalWeightLp d s hs‖

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The weighted transform `ξ ↦ (1 + |ξ|²)^{s/2} 𝓕f(ξ)`, again a Schwartz function. -/
noncomputable def weightedFourier (d : ℕ) (s : ℝ) (f : 𝓢(ℝ^d, F)) :
    𝓢(ℝ^d, F) :=
  SchwartzMap.smulLeftCLM F (besselWeight d s) (𝓕 f)

omit [CompleteSpace F] in
/-- Pointwise formula for the weighted transform. -/
theorem weightedFourier_apply (d : ℕ) (s : ℝ) (f : 𝓢(ℝ^d, F)) (ξ : ℝ^d) :
    weightedFourier d s f ξ = besselWeight d s ξ • 𝓕 f ξ := by
  simp [weightedFourier, SchwartzMap.smulLeftCLM_apply_apply (besselWeight_temperate d s)]

/-- The inhomogeneous Fourier Sobolev norm `‖f‖_{Hˢ} = ‖(1 + |ξ|²)^{s/2} 𝓕f‖_{L²}` of a Schwartz
function. It is equivalent to the usual `Hˢ` norm; the constants involve powers of `2π`
because of Mathlib's Fourier normalization. -/
@[expose] noncomputable def sobolevNorm (d : ℕ) (s : ℝ) (f : 𝓢(ℝ^d, F)) : ℝ :=
  ‖(weightedFourier d s f).toLp 2‖

/-- Fourier inversion: `‖f(x)‖ ≤ ‖𝓕f‖_{L¹}` for every point `x`. -/
private theorem norm_apply_le_fourier_L1 (d : ℕ) (f : 𝓢(ℝ^d, F)) (x : ℝ^d) :
    ‖f x‖ ≤ ‖(𝓕 f).toLp 1‖ := by
  have h := SchwartzMap.norm_fourier_apply_le_toLp_one (𝓕 f) (-x)
  have he : ‖f x‖ = ‖𝓕 (𝓕 f) (-x)‖ := by
    change ‖f x‖ = ‖(𝓕⁻ (𝓕 f)) x‖
    rw [fourierInv_fourier_eq]
  exact he ▸ h

omit [CompleteSpace F] in
/-- Cauchy-Schwarz against the reciprocal weight: `‖𝓕f‖_{L¹} ≤ C_{d,s} ‖f‖_{Hˢ}` for `d < 2s`. -/
private theorem fourier_L1_le_sobolevNorm (d : ℕ) (s : ℝ) (hs : (d : ℝ) < 2 * s)
    (f : 𝓢(ℝ^d, F)) :
    ‖(𝓕 f).toLp 1‖ ≤ embeddingConstant d s hs * sobolevNorm d s f := by
  have hid : (besselWeight d (-s) • (weightedFourier d s f : ℝ^d → F)) =
      ((𝓕 f : 𝓢(ℝ^d, F)) : ℝ^d → F) := by
    ext ξ
    simp only [Pi.smul_apply', weightedFourier_apply, smul_smul, besselWeight_neg_mul, one_smul]
  have hh := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    (reciprocal_weight_memLp d s hs).aestronglyMeasurable
    ((weightedFourier d s f).memLp 2 two_ne_zero volume).aestronglyMeasurable
  rw [hid] at hh
  have hfin : eLpNorm (besselWeight d (-s)) 2 volume *
      eLpNorm (weightedFourier d s f) 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top (reciprocal_weight_memLp d s hs).eLpNorm_ne_top
      ((weightedFourier d s f).memLp 2 two_ne_zero volume).eLpNorm_ne_top
  have h := ENNReal.toReal_mono hfin hh
  simpa only [SchwartzMap.norm_toLp, embeddingConstant, reciprocalWeightLp,
    Lp.norm_toLp, sobolevNorm, ENNReal.toReal_mul] using h

/-- The pointwise Sobolev embedding `‖f(x)‖ ≤ C_{d,s} ‖f‖_{Hˢ}` for `s > d/2`. -/
theorem norm_apply_le_sobolevNorm (d : ℕ) (s : ℝ) (hs : (d : ℝ) < 2 * s)
    (f : 𝓢(ℝ^d, F)) (x : ℝ^d) :
    ‖f x‖ ≤ embeddingConstant d s hs * sobolevNorm d s f :=
  (norm_apply_le_fourier_L1 d f x).trans (fourier_L1_le_sobolevNorm d s hs f)

/-- Coordinatewise complexification `ℝ^q → ℂ^q`, a real linear isometry. -/
noncomputable def complexify (q : ℕ) :
    ℝ^q →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin q) where
  toFun x := WithLp.toLp 2 (fun i ↦ (x i : ℂ))
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp [Complex.real_smul]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp

end Euler.Sobolev

end

end
