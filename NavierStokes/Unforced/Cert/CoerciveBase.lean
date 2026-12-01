/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveNodes
public import NavierStokes.Unforced.Cert.CoerciveStatementLemmas

/-!
# The base density of a mode: definitions and tools for its lower bound

The base density is the part of the density of the coercive theorem that does not depend on the
weights `epsW` and `muW`. We define the squared amplitudes of a mode of a field `v` and of its
derivatives, with the three parts of the base density, and
`Breakdown.Coercive.BaseDensityInternal.modeValues_baseDensity` shows that the base density at these
amplitudes is `expanded`. `Breakdown.Coercive.baseDensitySmoothHolds_of` of
`NavierStokes.Unforced.Cert.CoerciveSmoothBase` uses these definitions and lemmas to derive the
lower bound of the base density for smooth perturbations from two node propositions.

## Motivation

The density of the coercive theorem has a part that does not depend on the weights `epsW` and
`muW`: the base density, which comes from the energy identity alone. This module defines the
quantities in which the lower bound of the base density is stated and proves the tools of
algebra and of measure theory that its proof needs, for the coercive chain and the cell chain
(question `unforced`).

## The idea

For a perturbation `v` and a mode `ι` let `x₀², x₁², x_o², x₂², x_c²` be the squares of the
amplitudes of the velocity, the gradient, the curl, the second derivative and the gradient of
the curl. The base density with the two conversion weights `θD` and `θZ` splits as
`expanded = baseMain + secondDerivDefect θD + gradDefect θZ`, with
`baseMain = x_c² + ¼ x_o² - c (x₂² + w x₁²)`, `secondDerivDefect θ = θ (x₂² - x_c²) - ‖D²θ‖ x₁²`
and `gradDefect θ = θ (x₁² - x_o²) - ‖D²θ‖ x₀²`. Summed over the modes and integrated, `baseMain`
gives the vorticity energy `∫∫ |∇ω|² + ¼ |ω|²` minus `c` times the weighted energy. The two
defects have nonpositive integral, by the weighted curl identity
`∫ θ |curl u|² = ∫ θ |∇u|² - ∫ D²θ(u, u)` for divergence free `u`. So the vorticity energy minus
`c` times the weighted energy is at least the integral of the base density. This module holds
the definitions and the general lemmas; the proof for smooth perturbations is in
`NavierStokes.Unforced.Cert.CoerciveSmoothBase`.

## Main results

* **definition** `Breakdown.Coercive.BaseDensityInternal.velSq`,
  `Breakdown.Coercive.BaseDensityInternal.gradSq`,
  `Breakdown.Coercive.BaseDensityInternal.vortSq`,
  `Breakdown.Coercive.BaseDensityInternal.secondDerivModeSq`,
  `Breakdown.Coercive.BaseDensityInternal.vortGradSq`: the five squares of amplitudes of the
  mode `ι` of `v` at a time and a point.
* **definition** `Breakdown.Coercive.BaseDensityInternal.expanded`,
  `Breakdown.Coercive.BaseDensityInternal.baseMain`,
  `Breakdown.Coercive.BaseDensityInternal.secondDerivDefect`,
  `Breakdown.Coercive.BaseDensityInternal.gradDefect`: the base density in these squares and
  its three parts.
* **definition** `Breakdown.Coercive.BaseDensityInternal.mainPos`,
  `Breakdown.Coercive.BaseDensityInternal.mainNeg`,
  `Breakdown.Coercive.BaseDensityInternal.modeSum`: two functions with
  `mainPos - mainNeg = baseMain`, nonnegative when `w ≥ 0`; and the sum over the modes of the
  integral over a period and space of the positive part of a function.
* **general lemma** `Breakdown.Coercive.BaseDensityInternal.modeValues_baseDensity`: the base
  density evaluated at the amplitudes of the mode `ι` equals `expanded`.
* **general lemma** `Breakdown.Coercive.BaseDensityInternal.secondDerivQuad_le`: for a complex
  vector `x`, `Σᵢⱼ ∂ᵢ∂ⱼθ(y) Re (xᵢ conj xⱼ) ≤ ‖D²θ(y)‖ Σᵢ |xᵢ|²`.
* **general lemma** `Breakdown.Coercive.BaseDensityInternal.curl_covariant`: the curl of a matrix
  commutes with the rotation about the axis, in coordinates.
* **general lemma** `PDE.Analysis.add_ofReal_neg_le_of_add_le` (in `PDE.Analysis.ENNReal.Basic`),
  `Breakdown.Coercive.BaseDensityInternal.ennreal_le_of_integral_le`: two passages between an
  inequality of real integrals and the form with positive and negative parts kept apart.

There are 33 further definitions and lemmas: the quadratic form `secondDerivQuad`, the linear
map `curlLinear`, coordinates of the rotation about the axis, linearity and continuity of the
mode average, additivity of `modeSum`, continuity and measurability.

## Relations

The module uses `Breakdown.Coercive.baseDensity` of
`NavierStokes.Unforced.Cert.ExtendedCoerciveDefs` and `Breakdown.Coercive.modeValues` of
`NavierStokes.Unforced.Cert.CoerciveNodes`. `Breakdown.Coercive.baseDensitySmoothHolds_of` of
`NavierStokes.Unforced.Cert.CoerciveSmoothBase` proves the lower bound
(`Breakdown.Coercive.BaseDensitySmoothHolds`) with these definitions and lemmas.
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceDensityBase` and
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionActuator` use single lemmas.

## What stays open

Nothing is assumed: the lemmas are general. The lower bound of the base density itself is not
proved in this module.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace BaseDensityInternal

def velSq (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  cnormSq (modeVel ι v σ y)

def gradSq (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  cnormSq (modeGrad ι (gradField v) σ y)

def vortSq (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  cnormSq (curlOfGrad (modeGrad ι (gradField v) σ y))

def secondDerivModeSq (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  cnormSq (modeSecondDeriv ι (secondDerivField v) σ y)

def vortGradSq (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  cnormSq (curlGradOfSecondDeriv (modeSecondDeriv ι (secondDerivField v) σ y))

def modeSum (F : ℤ × ℤ → ℝ → Space → ℝ) : ℝ≥0∞ :=
  ∑' ι, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (F ι σ y)

def baseMain (c : ℝ) (w : Space → ℝ) (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  vortGradSq v ι σ y + 1 / 4 * vortSq v ι σ y - c * (secondDerivModeSq v ι σ y + w y * gradSq v ι σ y)

def secondDerivDefect (θ : Space → ℝ) (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  θ y * (secondDerivModeSq v ι σ y - vortGradSq v ι σ y) - ModeWeights.secondDerivNorm θ y * gradSq v ι σ y

def gradDefect (θ : Space → ℝ) (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  θ y * (gradSq v ι σ y - vortSq v ι σ y) - ModeWeights.secondDerivNorm θ y * velSq v ι σ y

def expanded (θD θZ : Space → ℝ) (c : ℝ) (w : Space → ℝ) (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ)
    (y : Space) : ℝ :=
  (θD y - c) * secondDerivModeSq v ι σ y + (1 - θD y) * vortGradSq v ι σ y
    + (1 / 4 - θZ y) * vortSq v ι σ y
    + (θZ y - ModeWeights.secondDerivNorm θD y - c * w y) * gradSq v ι σ y
    - ModeWeights.secondDerivNorm θZ y * velSq v ι σ y

theorem continuous_cnormSq {β : Type*} [Fintype β] {X : Type*} [TopologicalSpace X]
    {F : X → β → ℂ} (hF : Continuous F) : Continuous fun x => cnormSq (F x) :=
  continuous_finsetSum _ fun b _ => ((continuous_apply b).comp hF).norm.pow 2

theorem continuous_curlOfGrad {X : Type*} [TopologicalSpace X] {F : X → Fin 3 × Fin 3 → ℂ}
    (hF : Continuous F) : Continuous fun x => curlOfGrad (F x) :=
  continuous_pi fun _ => continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul ((continuous_apply _).comp hF)

theorem continuous_curlGradOfSecondDeriv {X : Type*} [TopologicalSpace X]
    {F : X → Fin 3 × Fin 3 × Fin 3 → ℂ} (hF : Continuous F) :
    Continuous fun x => curlGradOfSecondDeriv (F x) :=
  continuous_pi fun _ => continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul ((continuous_apply _).comp hF)

/-- The base density evaluated at the amplitudes of the mode `ι` of `v` equals `expanded`. In
symbols, `modeValues v ι σ y (baseDensity convD convZ d c w y) = expanded (convD d) (convZ d) c w v
ι σ y`. Here `expanded θD θZ c w v ι σ y` is a combination of the five squares of amplitudes
`velSq`, `gradSq`, `vortSq`, `secondDerivModeSq` and `vortGradSq` of the mode. -/
theorem modeValues_baseDensity {C : Type} (convD convZ : C → Space → ℝ) (d : C) (c : ℝ)
    (w : Space → ℝ) (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) :
    modeValues v ι σ y (baseDensity convD convZ d c w y) = expanded (convD d) (convZ d) c w v ι σ y := by
  simp only [modeValues, baseDensity, expanded, Real.sq_sqrt (cnorm_nonneg _), velSq, gradSq, vortSq,
    secondDerivModeSq, vortGradSq]


theorem modeAverage_eq_zero {β : Type*} (ι : ℤ × ℤ) (f : ℝ → ℝ → β → ℝ) (b : β)
    (h : ∀ τ φ, f τ φ b = 0) : modeAverage ι f b = 0 := by
  simp [modeAverage, h]

theorem top_add_le (n : ℕ) : ((n : WithTop ℕ∞) + 1) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast le_top

theorem continuous_modeAverage {X β : Type*} [TopologicalSpace X] (ι : ℤ × ℤ)
    (f : X → ℝ → ℝ → β → ℝ) (b : β) (hf : Continuous fun q : X × ℝ × ℝ => f q.1 q.2.1 q.2.2 b) :
    Continuous fun x => modeAverage ι (f x) b := by
  unfold modeAverage
  refine continuous_const.mul ?_
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x τ => ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I)) * ((f x τ φ b : ℝ) : ℂ))
    ?_ 0 1
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : X × ℝ) φ =>
      Complex.exp (-(((2 * Real.pi * ι.1 * p.2 + ι.2 * φ : ℝ) : ℂ) * Complex.I)) * ((f p.1 p.2 φ b : ℝ) : ℂ))
    ?_ 0 (2 * Real.pi)
  have h1 : Continuous fun q : (X × ℝ) × ℝ => f q.1.1 q.1.2 q.2 b :=
    hf.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have h2 : Continuous fun q : (X × ℝ) × ℝ =>
      Complex.exp (-(((2 * Real.pi * ι.1 * q.1.2 + ι.2 * q.2 : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  exact h2.mul (Complex.continuous_ofReal.comp h1)

def secondDerivQuad (θ : Space → ℝ) (y : Space) (x : Fin 3 → ℂ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, fderiv ℝ (fun x => fderiv ℝ θ x) y (unitVector i) (unitVector j) *
    (x i * (starRingEnd ℂ) (x j)).re

/-- For a complex vector `x`, `Σᵢⱼ ∂ᵢ∂ⱼθ(y) Re (xᵢ conj xⱼ) ≤ ‖D²θ(y)‖ Σᵢ |xᵢ|²`. -/
theorem secondDerivQuad_le (θ : Space → ℝ) (y : Space) (x : Fin 3 → ℂ) :
    secondDerivQuad θ y x ≤ ModeWeights.secondDerivNorm θ y * cnormSq x := by
  set A := fderiv ℝ (fun x => fderiv ℝ θ x) y with hAdef
  have hA : ‖A‖ = ModeWeights.secondDerivNorm θ y := by
    rw [hAdef, ModeWeights.secondDerivNorm, ← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  set a : Space := ∑ i : Fin 3, (x i).re • unitVector i with ha
  set b : Space := ∑ i : Fin 3, (x i).im • unitVector i with hb
  have key : secondDerivQuad θ y x = A a a + A b b := by
    simp only [secondDerivQuad, ha, hb,
      Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Fin.sum_univ_three, ← hAdef]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  have bound : ∀ u : Space, A u u ≤ ‖A‖ * ‖u‖ ^ 2 := fun u =>
    calc A u u ≤ ‖A u u‖ := le_abs_self _
      _ ≤ ‖A u‖ * ‖u‖ := (A u).le_opNorm u
      _ ≤ (‖A‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (A.le_opNorm u) (norm_nonneg _)
      _ = ‖A‖ * ‖u‖ ^ 2 := by ring
  have hc : cnormSq x = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [ha, hb, norm_coordVec, norm_coordVec, cnormSq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [key, hc, ← hA]
  linarith [bound a, bound b]

theorem ennreal_le_of_integral_le {D P N : Space → ℝ} (hD : Integrable D) (hP : Integrable P)
    (hN : Integrable N) (hP0 : ∀ y, 0 ≤ P y) (hN0 : ∀ y, 0 ≤ N y)
    (h : ∫ y, D y ≤ (∫ y, P y) - ∫ y, N y) :
    (∫⁻ y, ENNReal.ofReal (D y)) + ∫⁻ y, ENNReal.ofReal (N y)
      ≤ (∫⁻ y, ENNReal.ofReal (P y)) + ∫⁻ y, ENNReal.ofReal (-D y) := by
  have a1 := hD.lintegral_lt_top
  have a2 : (∫⁻ y, ENNReal.ofReal (-D y)) < ⊤ := hD.neg.lintegral_lt_top
  have a3 := hP.lintegral_lt_top
  have a4 := hN.lintegral_lt_top
  rw [← ENNReal.toReal_le_toReal (ENNReal.add_lt_top.2 ⟨a1, a4⟩).ne (ENNReal.add_lt_top.2 ⟨a3, a2⟩).ne,
    ENNReal.toReal_add a1.ne a4.ne, ENNReal.toReal_add a3.ne a2.ne]
  have e1 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hD
  have e2 := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hP0) hP.aestronglyMeasurable
  have e3 := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hN0) hN.aestronglyMeasurable
  linarith

theorem lintegral_tsum_swap {F : ℤ × ℤ → ℝ → Space → ℝ}
    (hF : ∀ ι, Measurable fun z : ℝ × Space => F ι z.1 z.2) :
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι, ENNReal.ofReal (F ι σ y)) = modeSum F := by
  unfold modeSum
  have my : ∀ ι σ, Measurable fun y => ENNReal.ofReal (F ι σ y) := fun ι σ =>
    ENNReal.measurable_ofReal.comp ((hF ι).comp (measurable_const.prodMk measurable_id))
  have mσ : ∀ ι, Measurable fun σ => ∫⁻ y, ENNReal.ofReal (F ι σ y) := fun ι =>
    (ENNReal.measurable_ofReal.comp (hF ι)).lintegral_prod_right'
  have h1 : ∀ σ, (∫⁻ y, ∑' ι, ENNReal.ofReal (F ι σ y)) = ∑' ι, ∫⁻ y, ENNReal.ofReal (F ι σ y) :=
    fun σ => lintegral_tsum fun ι => (my ι σ).aemeasurable
  simp_rw [h1]
  exact lintegral_tsum fun ι => (mσ ι).aemeasurable

theorem modeSum_add {F G : ℤ × ℤ → ℝ → Space → ℝ} (hF0 : ∀ ι σ y, 0 ≤ F ι σ y)
    (hG0 : ∀ ι σ y, 0 ≤ G ι σ y) (hF : ∀ ι, Measurable fun z : ℝ × Space => F ι z.1 z.2) :
    modeSum (fun ι σ y => F ι σ y + G ι σ y) = modeSum F + modeSum G := by
  unfold modeSum
  have my : ∀ ι σ, Measurable fun y => ENNReal.ofReal (F ι σ y) := fun ι σ =>
    ENNReal.measurable_ofReal.comp ((hF ι).comp (measurable_const.prodMk measurable_id))
  have mσ : ∀ ι, Measurable fun σ => ∫⁻ y, ENNReal.ofReal (F ι σ y) := fun ι =>
    (ENNReal.measurable_ofReal.comp (hF ι)).lintegral_prod_right'
  rw [← tsum_add]
  congr 1
  funext ι
  rw [← lintegral_add_left (mσ ι)]
  congr 1
  funext σ
  rw [← lintegral_add_left (my ι σ)]
  congr 1
  funext y
  exact ENNReal.ofReal_add (hF0 ι σ y) (hG0 ι σ y)

theorem modeSum_const_mul {F : ℤ × ℤ → ℝ → Space → ℝ} {k : ℝ} (hk : 0 ≤ k) :
    modeSum (fun ι σ y => k * F ι σ y) = ENNReal.ofReal k * modeSum F := by
  unfold modeSum
  rw [← ENNReal.tsum_mul_left]
  congr 1
  funext ι
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext σ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext y
  exact ENNReal.ofReal_mul hk


def mainPos (c : ℝ) (w : Space → ℝ) (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  vortGradSq v ι σ y + 1 / 4 * vortSq v ι σ y
    + max (-c) 0 * (secondDerivModeSq v ι σ y + w y * gradSq v ι σ y)

def mainNeg (c : ℝ) (w : Space → ℝ) (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  max c 0 * (secondDerivModeSq v ι σ y + w y * gradSq v ι σ y)

theorem squares_nonneg (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) :
    0 ≤ velSq v ι σ y ∧ 0 ≤ gradSq v ι σ y ∧ 0 ≤ vortSq v ι σ y ∧ 0 ≤ secondDerivModeSq v ι σ y ∧
      0 ≤ vortGradSq v ι σ y :=
  ⟨cnorm_nonneg _, cnorm_nonneg _, cnorm_nonneg _, cnorm_nonneg _, cnorm_nonneg _⟩

theorem continuous_secondDerivNorm {θ : Space → ℝ} (hθ : ContDiff ℝ 2 θ) :
    Continuous (ModeWeights.secondDerivNorm θ) :=
  (hθ.continuous_iteratedFDeriv (m := 2) le_rfl).norm

theorem measurable_inner {F : ℝ → Space → ℝ} (hF : Measurable fun z : ℝ × Space => F z.1 z.2) :
    Measurable fun σ => ∫⁻ y, ENNReal.ofReal (F σ y) :=
  (ENNReal.measurable_ofReal.comp hF).lintegral_prod_right'

def curlLinear : (Space →L[ℝ] Space) →ₗ[ℝ] Space where
  toFun := curlVec
  map_add' G K := by
    simp only [curlVec, add_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib,
      add_smul]
  map_smul' a G := by
    simp only [curlVec, smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.smul_sum, smul_smul, Finset.mul_sum]
    congr 1
    funext i
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem continuous_matSq {X : Type*} [TopologicalSpace X] {G : X → Space →L[ℝ] Space}
    (hG : Continuous G) : Continuous fun x => matSq (G x) :=
  continuous_finsetSum _ fun _i _ => (hG.clm_apply continuous_const).norm.pow 2

theorem periodLIntegral_add {f g : ℝ → Space → ℝ} (hf0 : ∀ σ y, 0 ≤ f σ y) (hg0 : ∀ σ y, 0 ≤ g σ y)
    (hf : Measurable fun z : ℝ × Space => f z.1 z.2) :
    periodLIntegral (fun σ y => f σ y + g σ y) = periodLIntegral f + periodLIntegral g := by
  unfold periodLIntegral
  have my : ∀ σ, Measurable fun y => ENNReal.ofReal (f σ y) := fun σ =>
    ENNReal.measurable_ofReal.comp (hf.comp (measurable_const.prodMk measurable_id))
  rw [← lintegral_add_left (measurable_inner hf)]
  congr 1
  funext σ
  rw [← lintegral_add_left (my σ)]
  congr 1
  funext y
  exact ENNReal.ofReal_add (hf0 σ y) (hg0 σ y)

theorem modeAverage_finset_sum {β κ : Type*} (ι : ℤ × ℤ) (s : Finset κ) (c : κ → ℝ) (g : κ → ℝ → ℝ → ℝ)
    (hg : ∀ k, Continuous fun p : ℝ × ℝ => g k p.1 p.2) (b : β) :
    modeAverage ι (fun τ φ (_ : β) => ∑ k ∈ s, c k * g k τ φ) b =
      ∑ k ∈ s, (c k : ℂ) * modeAverage ι (fun τ φ (_ : β) => g k τ φ) b := by
  unfold modeAverage
  have hEc : Continuous fun p : ℝ × ℝ =>
      Complex.exp (-(((2 * Real.pi * ι.1 * p.1 + ι.2 * p.2 : ℝ) : ℂ) * Complex.I)) := by fun_prop
  have hin : ∀ k τ, IntervalIntegrable (fun φ => Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I)) * ((g k τ φ : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
    fun k τ => (Continuous.mul (hEc.comp (Continuous.prodMk_right τ))
      (Complex.continuous_ofReal.comp ((hg k).comp (Continuous.prodMk_right τ)))).intervalIntegrable _ _
  have hout : ∀ k, IntervalIntegrable (fun τ => ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I)) * ((g k τ φ : ℝ) : ℂ))
      volume 0 1 := fun k =>
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun τ φ => Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I)) * ((g k τ φ : ℝ) : ℂ))
      (hEc.mul (Complex.continuous_ofReal.comp (hg k))) 0 (2 * Real.pi)).intervalIntegrable _ _
  have step1 : ∀ τ, (∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I)) * ((∑ k ∈ s, c k * g k τ φ : ℝ) : ℂ)) =
      ∑ k ∈ s, (c k : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I)) * ((g k τ φ : ℝ) : ℂ) := by
    intro τ
    have : (fun φ => Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I)) * ((∑ k ∈ s, c k * g k τ φ : ℝ) : ℂ)) =
        fun φ => ∑ k ∈ s, (c k : ℂ) * (Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I)) * ((g k τ φ : ℝ) : ℂ)) := by
      funext φ
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, intervalIntegral.integral_finsetSum fun k _ => (hin k τ).const_mul _]
    exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _
  simp_rw [step1]
  rw [intervalIntegral.integral_finsetSum fun k _ => (hout k).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul]
  ring

theorem axialRot_unit_zero (φ : ℝ) :
    axialRot φ (unitVector 0) = Real.cos φ • unitVector 0 + Real.sin φ • unitVector 1 := by
  apply space_ext <;> simp [rot_coord0, rot_coord1, rot_coord2, unitVector]

theorem axialRot_unit_one (φ : ℝ) :
    axialRot φ (unitVector 1) = (-Real.sin φ) • unitVector 0 + Real.cos φ • unitVector 1 := by
  apply space_ext <;> simp [rot_coord0, rot_coord1, rot_coord2, unitVector]

theorem curl_covariant_aux (K : Space →L[ℝ] Space) (φ : ℝ) :
    (axialRot (-φ) (curlVec K) 0 =
      ∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol 0 j l * axialRot (-φ) (K (axialRot φ (unitVector j))) l) ∧
    (axialRot (-φ) (curlVec K) 1 =
      ∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol 1 j l * axialRot (-φ) (K (axialRot φ (unitVector j))) l) ∧
    (axialRot (-φ) (curlVec K) 2 =
      ∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol 2 j l * axialRot (-φ) (K (axialRot φ (unitVector j))) l) := by
  have hs := Real.sin_sq_add_cos_sq φ
  simp only [Fin.sum_univ_three, axialRot_unit_zero, axialRot_unit_one, rot_axial, map_add, map_smul,
    rot_coord0, rot_coord1, rot_coord2, Real.cos_neg, Real.sin_neg, curlVec_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  norm_num [alternatingSymbol]
  refine ⟨by ring, by ring, ?_⟩
  linear_combination (K (unitVector 1) 0 - K (unitVector 0) 1) * hs

/-- The curl of a matrix commutes with the rotation about the axis: `axialRot (-φ) (curlVec K)` is
the curl of `axialRot (-φ) ∘ K ∘ axialRot φ`. In coordinates, `axialRot (-φ) (curlVec K) i = ∑ⱼ ∑ₗ
alternatingSymbol i j l * axialRot (-φ) (K (axialRot φ eⱼ)) l`. -/
theorem curl_covariant (K : Space →L[ℝ] Space) (φ : ℝ) (i : Fin 3) :
    axialRot (-φ) (curlVec K) i =
      ∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol i j l * axialRot (-φ) (K (axialRot φ (unitVector j))) l := by
  obtain ⟨h0, h1, h2⟩ := curl_covariant_aux K φ
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem integral_le_of_pointwise {f g : Space → ℝ} (hg : Integrable g) (hg0 : ∀ y, 0 ≤ g y)
    (h : ∀ y, f y ≤ g y) : ∫ y, f y ≤ ∫ y, g y := by
  by_cases hf : Integrable f
  · exact integral_mono hf hg h
  · rw [integral_undef hf]
    exact integral_nonneg hg0

end BaseDensityInternal

end Coercive

end Breakdown
