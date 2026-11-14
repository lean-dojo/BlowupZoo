/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Hypotheses
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The curl inversion operator and its divergence

Defines the operator of Lemma 0.2 and proves its first three steps. The input is
`EvenMeanZeroData`, the Newton gradient is `newtonGrad`, a cutoff is `IsCutoff` (with
`cutoff_exists`), its defect is `cutoffError`, and `BogovskiiOn` is a Bogovskii operator on an
annulus; together they give `recOp` and the operator `forceRec`. Step 1 shows that the Newton
gradient has divergence `F` and no curl (`contDiff_newtonGrad_div_curl`), step 2 that the defect is
supported in the annulus (`cutoffError_supportedIn_annulus`), and step 3 that `recOp` has
divergence exactly `F` and support in the disc of radius `2R` (`recOp_supportedIn_div_eq`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace CurlInversion

open PDE

/-- `F` is even, `F(-x) = F(x)` for every `x`. -/
@[expose] def IsEvenFn (F : R2 → ℝ) : Prop := ∀ x, F (-x) = F x

/-- The vector field `f` is odd, `f(-x) = -f(x)` for every `x`. -/
@[expose] def IsOddField (f : R2 → R2) : Prop := ∀ x, f (-x) = -f x

/-- Input of Lemma 0.2: `F` is smooth with compact support inside the open disc of radius `R`, even,
and of integral zero. -/
structure EvenMeanZeroData (R : ℝ) (F : R2 → ℝ) : Prop where
  /-- `F` is smooth and compactly supported in the open disc of radius `R`. -/
  smooth : IsSmoothSupportedIn (ball (0 : R2) R) F
  /-- `F` is even. -/
  even : IsEvenFn F
  /-- `F` has integral zero, as the curl of a compactly supported field must. -/
  meanZero : ∫ x, F x = 0

/-- The gradient `∇(G * F)` of the Newton potential of `F`, with `G(z) = log|z| / (2π)`. -/
@[expose] def newtonGrad (F : R2 → ℝ) (x : R2) : R2 :=
  (pd 0 (newtonPotential F) x) • e 0 + (pd 1 (newtonPotential F) x) • e 1

/-- A cutoff for radius `R`: smooth, equal to one on the closed disc of radius `3R/2`, with support
inside the open disc of radius `7R/4`. -/
structure IsCutoff (R : ℝ) (χ : R2 → ℝ) : Prop where
  /-- The cutoff is smooth. -/
  smooth : ContDiff ℝ ∞ χ
  /-- Its support lies in the open disc of radius `7R/4`. -/
  support : tsupport χ ⊆ ball (0 : R2) (7 / 4 * R)
  /-- It equals one on the closed disc of radius `3R/2`. -/
  eq_one : ∀ x ∈ closedBall (0 : R2) (3 / 2 * R), χ x = 1

/-- The defect `∇χ · ∇(G * F)` left in the divergence of `χ ∇(G * F)` by the cutoff. -/
@[expose] def cutoffError (χ : R2 → ℝ) (F : R2 → ℝ) (x : R2) : ℝ :=
  pd 0 χ x * (newtonGrad F x) 0 + pd 1 χ x * (newtonGrad F x) 1

/-- `B` is a Bogovskii operator on the annulus `r₁ < |x| < r₂`: linear on smooth data of mean zero
supported in the annulus, with `B g` smooth and supported in the annulus, `div (B g) = g`, and
`‖B g‖_{H^(m+1)} ≤ C_m ‖g‖_{H^m}` for every `m`. -/
@[expose] def BogovskiiOn (r₁ r₂ : ℝ) (B : (R2 → ℝ) → (R2 → R2)) : Prop :=
  (∀ g h : R2 → ℝ, ∀ a b : ℝ,
      IsSmoothSupportedIn (annulus r₁ r₂) g → IsSmoothSupportedIn (annulus r₁ r₂) h →
      ∫ x, g x = 0 → ∫ x, h x = 0 → B (a • g + b • h) = a • B g + b • B h) ∧
  (∀ g : R2 → ℝ, IsSmoothSupportedIn (annulus r₁ r₂) g → ∫ x, g x = 0 →
      IsSmoothSupportedIn (annulus r₁ r₂) (B g) ∧ ∀ x, div2 (B g) x = g x) ∧
  ∀ m : ℕ, ∃ C : ℝ≥0, ∀ g : R2 → ℝ, IsSmoothSupportedIn (annulus r₁ r₂) g → ∫ x, g x = 0 →
      sobolevNorm (m + 1) (B g) ≤ C * sobolevNorm m g

/-- The field `χ ∇(G * F) - B(cutoffError χ F)`, the Newton gradient cut off and corrected so that
its divergence is exactly `F`. -/
@[expose] def recOp (χ : R2 → ℝ) (B : (R2 → ℝ) → (R2 → R2)) (F : R2 → ℝ) (x : R2) : R2 :=
  χ x • newtonGrad F x - B (cutoffError χ F) x

/-- The operator of Lemma 0.2: the odd part `(J v(x) - J v(-x)) / 2` of the quarter turn of
`v = recOp χ B F`. -/
@[expose] def forceRec (χ : R2 → ℝ) (B : (R2 → ℝ) → (R2 → R2)) (F : R2 → ℝ) (x : R2) : R2 :=
  (1 / 2 : ℝ) • (Jrot (recOp χ B F x) - Jrot (recOp χ B F (-x)))

/-- From the hypothesis `BogovskiiAnnulusR2`, every annulus with `0 < r₁ < r₂` carries a Bogovskii
operator. -/
theorem bogovskiiOn_of_H2 (hB : BogovskiiAnnulusR2) (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₂ : r₁ < r₂) :
    ∃ B, BogovskiiOn r₁ r₂ B := by
  obtain ⟨B, hB1, hB2, hB3⟩ := hB r₁ r₂ h₁ h₂
  exact ⟨B, hB1, hB2, hB3⟩

/-- For `R > 0` there is an even cutoff, the product `f(x) f(-x)` of a smooth bump with radii
`13R/8` and `27R/16`. -/
theorem cutoff_exists (R : ℝ) (hR : 0 < R) : ∃ χ : R2 → ℝ, IsCutoff R χ ∧ IsEvenFn χ := by
  let f : ContDiffBump (0 : R2) := ⟨13 / 8 * R, 27 / 16 * R, by positivity, by nlinarith⟩
  refine ⟨fun x ↦ f x * f (-x), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact f.contDiff.mul (f.contDiff.comp contDiff_neg)
  · refine (tsupport_mul_subset_left).trans ?_
    rw [f.tsupport_eq]
    exact closedBall_subset_ball (by change 27 / 16 * R < 7 / 4 * R; nlinarith)
  · intro x hx
    have hx' : ‖x‖ ≤ 3 / 2 * R := by simpa [mem_closedBall, dist_zero_right] using hx
    have h1 : f x = 1 := f.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right]; change ‖x‖ ≤ 13 / 8 * R; nlinarith)
    have h2 : f (-x) = 1 := f.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, norm_neg]; change ‖x‖ ≤ 13 / 8 * R; nlinarith)
    simp [h1, h2]
  · intro x
    change f (-x) * f (-(-x)) = f x * f (-x)
    rw [neg_neg, mul_comm]

/-- Step 1. For smooth compactly supported `F`, the Newton gradient is smooth, its divergence is `F`
and its curl is zero. -/
theorem contDiff_newtonGrad_div_curl (hP : PotentialTheoryR2) (F : R2 → ℝ) (hF : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) :
    ContDiff ℝ ∞ (newtonGrad F) ∧ (∀ x, div2 (newtonGrad F) x = F x) ∧
      ∀ x, curl2 (newtonGrad F) x = 0 := by
  obtain ⟨hψ, hΔ, -⟩ := hP.newtonian F hF hc
  have h1 : ContDiff ℝ ∞ (fderiv ℝ (newtonPotential F)) := (contDiff_infty_iff_fderiv.mp hψ).2
  have hdf : Differentiable ℝ (fderiv ℝ (newtonPotential F)) := h1.differentiable (by simp)
  have hpd : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ pd i (newtonPotential F) x) := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp h1
  have h0 : (fun y ↦ (newtonGrad F y) 0) = fun y ↦ pd 0 (newtonPotential F) y := by
    funext y; simp [newtonGrad, e]
  have h1' : (fun y ↦ (newtonGrad F y) 1) = fun y ↦ pd 1 (newtonPotential F) y := by
    funext y; simp [newtonGrad, e]
  have hmix : ∀ (i j : Fin 2) (x : R2), pd i (fun y ↦ pd j (newtonPotential F) y) x
      = fderiv ℝ (fderiv ℝ (newtonPotential F)) x (e i) (e j) := by
    intro i j x
    change fderiv ℝ (fun y ↦ fderiv ℝ (newtonPotential F) y (e j)) x (e i) = _
    rw [fderiv_clm_apply (hdf x) (differentiableAt_const _)]
    simp
  refine ⟨?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · unfold newtonGrad
    exact ((hpd 0).smul contDiff_const).add ((hpd 1).smul contDiff_const)
  · unfold div2
    rw [h0, h1', ← hΔ x, biotSavart_curl_aux (newtonPotential F) hψ x]
  · have hsymm : IsSymmSndFDerivAt ℝ (newtonPotential F) x :=
      hψ.contDiffAt.isSymmSndFDerivAt (by norm_num)
    unfold curl2
    rw [h0, h1', hmix 0 1, hmix 1 0, hsymm (e 0) (e 1)]
    ring

/-- The gradient `z / (2π |z|^2)` of the Newton kernel is measurable. -/
private theorem lemma02_step2_bound_aux1 : Measurable gradG := by
  unfold gradG
  exact (measurable_const.mul ((measurable_norm.pow_const 2).inv)).smul measurable_id

/-- Away from the origin the gradient of the Newton kernel has length `1 / (2π |z|)`. -/
private theorem lemma02_step2_bound_aux2 (z : R2) (hz : z ≠ 0) : ‖gradG z‖ = (2 * π * ‖z‖)⁻¹ := by
  rw [← Kker_norm z hz]
  unfold Kker
  exact ((Kker_norm_aux 0 (gradG z)).2).symm

/-- Pointwise bound on the Newton gradient. If `F` is supported in the disc of radius `R` and
`|F| ≤ M`, then `|∇(G * F)| ≤ 4 R M` on the disc of radius `3R`. -/
theorem norm_newtonGrad_le (hP : PotentialTheoryR2) (R : ℝ) (hR : 0 < R) (F : R2 → ℝ)
    (hF : IsSmoothSupportedIn (ball (0 : R2) R) F) (M : ℝ) (hM : ∀ y, |F y| ≤ M) :
    ∀ x ∈ ball (0 : R2) (3 * R), ‖newtonGrad F x‖ ≤ 4 * R * M := by
  intro x hx
  obtain ⟨hFs, hFc, hFt⟩ := hF
  obtain ⟨-, -, hker⟩ := hP.newtonian F hFs hFc
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hx' : ‖x‖ < 3 * R := by simpa [mem_ball, dist_zero_right] using hx
  set g : R2 → ℝ := fun y ↦ M * (2 * π)⁻¹ * (ball x (4 * R)).indicator (fun y : R2 ↦ ‖x - y‖⁻¹) y
    with hgdef
  have hg_nonneg : ∀ y, 0 ≤ g y := fun y ↦ by
    have : 0 ≤ (ball x (4 * R)).indicator (fun y : R2 ↦ ‖x - y‖⁻¹) y :=
      indicator_nonneg (fun z _ ↦ by positivity) y
    positivity
  have hkey : ∀ y, ‖F y • gradG (x - y)‖ ≤ g y := by
    intro y
    by_cases hy : y ∈ ball (0 : R2) R
    · have hy' : ‖y‖ < R := by simpa [mem_ball, dist_zero_right] using hy
      have hyx : y ∈ ball x (4 * R) := by
        rw [mem_ball, dist_comm, dist_eq_norm]
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          _ < 4 * R := by linarith
      rw [hgdef]; simp only [indicator_of_mem hyx]
      rw [norm_smul, Real.norm_eq_abs]
      by_cases hxy : x = y
      · subst hxy
        have : gradG (0 : R2) = 0 := by simp [gradG]
        rw [sub_self, this, norm_zero, mul_zero]; positivity
      · rw [lemma02_step2_bound_aux2 (x - y) (sub_ne_zero.mpr hxy), mul_inv]
        calc |F y| * ((2 * π)⁻¹ * ‖x - y‖⁻¹) ≤ M * ((2 * π)⁻¹ * ‖x - y‖⁻¹) := by
              gcongr; exact hM y
          _ = M * (2 * π)⁻¹ * ‖x - y‖⁻¹ := by ring
    · have hζ0 : F y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hFt h))
      rw [hζ0, zero_smul, norm_zero]; exact hg_nonneg y
  obtain ⟨hI, hV⟩ := biotSavart_sup_aux3 x (4 * R) (by positivity)
  have hgi : Integrable g volume := by rw [hgdef]; exact hI.const_mul _
  have hmeas : AEStronglyMeasurable (fun y ↦ F y • gradG (x - y)) volume :=
    (hFs.continuous.aestronglyMeasurable).smul
      (lemma02_step2_bound_aux1.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hint : Integrable (fun y ↦ F y • gradG (x - y)) volume :=
    Integrable.mono' hgi hmeas (Eventually.of_forall hkey)
  have hvec : newtonGrad F x = ∫ y, F y • gradG (x - y) := by
    have hcomp : ∀ j : Fin 2, (∫ y, F y • gradG (x - y)) j = pd j (newtonPotential F) x := by
      intro j
      rw [hker x j]
      have h2 : (∫ y, F y • gradG (x - y)) j = ∫ y, (F y • gradG (x - y)) j := by
        simpa using ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hint).symm
      rw [h2]
      congr 1; funext y; simp [mul_comm]
    ext j
    rw [hcomp j]
    fin_cases j <;> simp [newtonGrad, e]
  rw [hvec]
  calc ‖∫ y, F y • gradG (x - y)‖ ≤ ∫ y, ‖F y • gradG (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, g y := integral_mono_of_nonneg (Eventually.of_forall fun y ↦ norm_nonneg _) hgi
        (Eventually.of_forall hkey)
    _ = M * (2 * π)⁻¹ * (2 * π * (4 * R)) := by rw [hgdef, integral_const_mul, hV]
    _ = 4 * R * M := by field_simp

/-- Each component of the Newton gradient of `F` is harmonic near every point outside the closed
disc of radius `R` that contains the support of `F`. -/
private theorem lemma02_step2_harmonic (hP : PotentialTheoryR2) (R : ℝ) (F : R2 → ℝ)
    (hF : IsSmoothSupportedIn (ball (0 : R2) R) F) (i : Fin 2) :
    HarmonicOnNhd (fun x ↦ newtonGrad F x i) (closedBall (0 : R2) R)ᶜ := by
  obtain ⟨hFs, hFc, hFt⟩ := hF
  obtain ⟨hψ, hΔ, -⟩ := hP.newtonian F hFs hFc
  have hcomp : (fun x ↦ newtonGrad F x i) = pd i (newtonPotential F) := by
    funext x; fin_cases i <;> simp [newtonGrad, e]
  rw [hcomp]
  have hpd : ContDiff ℝ ∞ (pd i (newtonPotential F)) := by
    change ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (newtonPotential F) x (e i))
    exact (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp (contDiff_infty_iff_fderiv.mp hψ).2
  intro x hx
  refine ⟨(hpd.of_le (by exact WithTop.coe_le_coe.mpr le_top)).contDiffAt, ?_⟩
  have hopen : IsOpen ((closedBall (0 : R2) R)ᶜ) := isClosed_closedBall.isOpen_compl
  filter_upwards [hopen.mem_nhds hx] with y hy
  rw [laplacian_pd_comm (newtonPotential F) hψ i y]
  have hΔF : Δ (newtonPotential F) = F := funext hΔ
  rw [hΔF]
  change fderiv ℝ F y (e i) = 0
  have hzero : F =ᶠ[𝓝 y] fun _ ↦ 0 := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hzt
    exact hz (ball_subset_closedBall (hFt hzt))
  rw [hzero.fderiv_eq]
  simp

/-- The derivative of a cutoff vanishes on the open disc of radius `3R/2`, where the cutoff is one,
and outside its support. -/
private theorem lemma02_step2_error_aux1 (R : ℝ) (χ : R2 → ℝ) (hχ : IsCutoff R χ) (y : R2) :
    (y ∈ ball (0 : R2) (3 / 2 * R) → fderiv ℝ χ y = 0) ∧ (y ∉ tsupport χ → fderiv ℝ χ y = 0) := by
  constructor
  · intro hy
    have hev : χ =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact hχ.eq_one z (ball_subset_closedBall hz)
    rw [hev.fderiv_eq]; simp
  · intro hy
    have hev : χ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    rw [hev.fderiv_eq]; simp

/-- Step 2. For `F` smooth, supported in the disc of radius `R` and of mean zero, the cutoff defect
is smooth with support in the annulus between `5R/4` and `15R/8`, and has integral zero. -/
theorem cutoffError_supportedIn_annulus (hP : PotentialTheoryR2) (R : ℝ) (hR : 0 < R) (χ : R2 → ℝ)
    (hχ : IsCutoff R χ) (F : R2 → ℝ) (hF : IsSmoothSupportedIn (ball (0 : R2) R) F)
    (h0 : ∫ x, F x = 0) :
    IsSmoothSupportedIn (annulus (5 / 4 * R) (15 / 8 * R)) (cutoffError χ F) ∧
      ∫ x, cutoffError χ F x = 0 := by
  obtain ⟨hws, hwdiv, -⟩ := contDiff_newtonGrad_div_curl hP F hF.1 hF.2.1
  have hwi : ∀ i : Fin 2, ContDiff ℝ ∞ (fun y ↦ (newtonGrad F y) i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hws
  have hpdχ : ∀ i : Fin 2, ContDiff ℝ ∞ (fun y ↦ pd i χ y) := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp (contDiff_infty_iff_fderiv.mp hχ.smooth).2
  have herr_def : cutoffError χ F = fun x ↦
      pd 0 χ x * (newtonGrad F x) 0 + pd 1 χ x * (newtonGrad F x) 1 := rfl
  have herr_s : ContDiff ℝ ∞ (cutoffError χ F) := by
    rw [herr_def]; exact ((hpdχ 0).mul (hwi 0)).add ((hpdχ 1).mul (hwi 1))
  have hχt : tsupport χ ⊆ ball (0 : R2) (7 / 4 * R) := hχ.support
  have hsupp : Function.support (cutoffError χ F) ⊆ tsupport χ ∩ (ball (0 : R2) (3 / 2 * R))ᶜ := by
    intro x hx
    rw [Function.mem_support, herr_def] at hx
    have hfd : fderiv ℝ χ x ≠ 0 := by
      intro h
      apply hx
      simp only [pd, h, zero_apply, zero_mul, add_zero]
    obtain ⟨h1, h2⟩ := lemma02_step2_error_aux1 R χ hχ x
    exact ⟨by_contra (fun h ↦ hfd (h2 h)), fun h ↦ hfd (h1 h)⟩
  have hclosed : IsClosed (tsupport χ ∩ (ball (0 : R2) (3 / 2 * R))ᶜ) :=
    (isClosed_tsupport χ).inter isOpen_ball.isClosed_compl
  have htsupp : tsupport (cutoffError χ F) ⊆ tsupport χ ∩ (ball (0 : R2) (3 / 2 * R))ᶜ :=
    closure_minimal hsupp hclosed
  have hann : tsupport (cutoffError χ F) ⊆ annulus (5 / 4 * R) (15 / 8 * R) := by
    intro x hx
    obtain ⟨h1, h2⟩ := htsupp hx
    have h1' : ‖x‖ < 7 / 4 * R := by simpa [mem_ball, dist_zero_right] using hχt h1
    have h2' : 3 / 2 * R ≤ ‖x‖ := by simpa [mem_ball, dist_zero_right] using h2
    simp only [annulus, mem_ofPred_eq]
    constructor <;> linarith
  have hcpt : HasCompactSupport (cutoffError χ F) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (7 / 4 * R)) (isClosed_tsupport _)
      (htsupp.trans (inter_subset_left.trans (hχt.trans ball_subset_closedBall)))
  refine ⟨⟨herr_s, hcpt, hann⟩, ?_⟩
  have hχc : HasCompactSupport χ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (7 / 4 * R)) (isClosed_tsupport _)
      (hχt.trans ball_subset_closedBall)
  have hχd : Differentiable ℝ χ := hχ.smooth.differentiable (by simp)
  have hwd : ∀ i : Fin 2, Differentiable ℝ (fun y ↦ (newtonGrad F y) i) := fun i ↦
    (hwi i).differentiable (by simp)
  have hpdχc : ∀ i : Fin 2, HasCompactSupport (fun y ↦ pd i χ y) := fun i ↦ hχc.fderiv_apply ℝ (e i)
  have hIBP : ∀ i : Fin 2, ∫ x, pd i χ x * (newtonGrad F x) i
      = -∫ x, χ x * pd i (fun y ↦ (newtonGrad F y) i) x := by
    intro i
    have h1 : Integrable (fun x ↦ fderiv ℝ (fun y ↦ (newtonGrad F y) i) x (e i) * χ x) volume := by
      apply Continuous.integrable_of_hasCompactSupport
      · exact (((hwi i).continuous_fderiv (by simp)).clm_apply continuous_const).mul
            hχ.smooth.continuous
      · exact hχc.mul_left
    have h2 : Integrable (fun x ↦ (newtonGrad F x) i * fderiv ℝ χ x (e i)) volume := by
      apply Continuous.integrable_of_hasCompactSupport
      · exact (hwi i).continuous.mul
            ((hχ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
      · exact (hpdχc i).mul_left
    have h3 : Integrable (fun x ↦ (newtonGrad F x) i * χ x) volume := by
      apply Continuous.integrable_of_hasCompactSupport
      · exact (hwi i).continuous.mul hχ.smooth.continuous
      · exact hχc.mul_left
    have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure R2))
      (f := fun y ↦ (newtonGrad F y) i) (g := χ) (v := e i) h1 h2 h3
      (fun x _ ↦ (hwd i x)) (fun x _ ↦ hχd x)
    have lhs : (fun x ↦ pd i χ x * (newtonGrad F x) i) = fun x ↦
        (newtonGrad F x) i * fderiv ℝ χ x (e i) := by
      funext x; unfold pd; ring
    have rhs : (fun x ↦ χ x * pd i (fun y ↦ (newtonGrad F y) i) x)
        = fun x ↦ fderiv ℝ (fun y ↦ (newtonGrad F y) i) x (e i) * χ x := by cas
    rw [lhs, rhs, key]
  have hint0 : Integrable (fun x ↦ pd 0 χ x * (newtonGrad F x) 0) volume :=
    ((hpdχ 0).continuous.mul (hwi 0).continuous).integrable_of_hasCompactSupport (hpdχc 0).mul_right
  have hint1 : Integrable (fun x ↦ pd 1 χ x * (newtonGrad F x) 1) volume :=
    ((hpdχ 1).continuous.mul (hwi 1).continuous).integrable_of_hasCompactSupport (hpdχc 1).mul_right
  have hdivw : ∀ x, pd 0 (fun y ↦ (newtonGrad F y) 0) x +
      pd 1 (fun y ↦ (newtonGrad F y) 1) x = F x :=
    fun x ↦ hwdiv x
  have hχF : ∀ x, χ x * F x = F x := by
    intro x
    by_cases hFx : F x = 0
    · simp [hFx]
    · have hxs : x ∈ closedBall (0 : R2) (3 / 2 * R) := by
        have : x ∈ ball (0 : R2) R := hF.2.2 (subset_tsupport _ (Function.mem_support.mpr hFx))
        rw [mem_ball, dist_zero_right] at this
        rw [mem_closedBall, dist_zero_right]; linarith
      rw [hχ.eq_one x hxs]; ring
  have hi0 : Integrable (fun x ↦ χ x * pd 0 (fun y ↦ (newtonGrad F y) 0) x) volume :=
    (hχ.smooth.continuous.mul
      (((hwi 0).continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hχc.mul_right
  have hi1 : Integrable (fun x ↦ χ x * pd 1 (fun y ↦ (newtonGrad F y) 1) x) volume :=
    (hχ.smooth.continuous.mul
      (((hwi 1).continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hχc.mul_right
  calc ∫ x, cutoffError χ F x
      = (∫ x, pd 0 χ x * (newtonGrad F x) 0) + ∫ x, pd 1 χ x * (newtonGrad F x) 1 := by
        rw [herr_def]; exact integral_add hint0 hint1
    _ = -((∫ x, χ x * pd 0 (fun y ↦ (newtonGrad F y) 0) x) + ∫ x,
        χ x * pd 1 (fun y ↦ (newtonGrad F y) 1) x) := by
        cas
    _ = -∫ x, χ x * F x := by
        rw [← integral_add hi0 hi1]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        change χ x * pd 0 (fun y ↦ (newtonGrad F y) 0) x +
            χ x * pd 1 (fun y ↦ (newtonGrad F y) 1) x =
            χ x * F x
        rw [← hdivw x]; ring
    _ = 0 := by grind

/-- The cutoff defect is bounded in every Sobolev space by the sup of `F`: for each `m` some
constant `C` gives `‖cutoffError χ F‖_{H^m} ≤ C M` whenever `F` is supported in the disc of radius
`R` and `|F| ≤ M`. -/
theorem lemma02_step2_sobolev (hP : PotentialTheoryR2) (R : ℝ) (hR : 0 < R) (χ : R2 → ℝ)
    (hχ : IsCutoff R χ) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ F : R2 → ℝ, IsSmoothSupportedIn (ball (0 : R2) R) F →
      ∀ M : ℝ, (∀ y, |F y| ≤ M) → sobolevNorm m (cutoffError χ F) ≤ C * ENNReal.ofReal M := by
  have hχt : tsupport χ ⊆ ball (0 : R2) (7 / 4 * R) := hχ.support
  have hχc : HasCompactSupport χ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (7 / 4 * R)) (isClosed_tsupport _)
      (hχt.trans ball_subset_closedBall)
  have hpdχ : ∀ i : Fin 2, ContDiff ℝ ∞ (fun y ↦ pd i χ y) := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp (contDiff_infty_iff_fderiv.mp hχ.smooth).2
  have hpdχc : ∀ i : Fin 2, HasCompactSupport (fun y ↦ pd i χ y) := fun i ↦ hχc.fderiv_apply ℝ (e i)
  have hA : ∀ (i : Fin 2) (k : ℕ), ∃ A : ℝ, 0 ≤ A ∧
      ∀ x, ‖iteratedFDeriv ℝ k (fun y ↦ pd i χ y) x‖ ≤ A := by
    intro i k
    obtain ⟨A, hA⟩ :=
      ((hpdχ i).continuous_iteratedFDeriv
          (by exact_mod_cast le_top)).bounded_above_of_compact_support
      ((hpdχc i).iteratedFDeriv k)
    exact ⟨max A 0, le_max_right _ _, fun x ↦ (hA x).trans (le_max_left _ _)⟩
  choose A hA0 hA using hA
  set Hc : ℕ → ℝ := fun l ↦ 2 ^ l * (2 * (l : ℝ) / (R / 4)) ^ l * (4 * R) with hHc
  have hHc0 : ∀ l, 0 ≤ Hc l := fun l ↦ by positivity
  set K : ℕ → ℝ := fun n ↦ ∑ i : Fin 2, ∑ k ∈ Finset.range (n + 1),
    (n.choose k : ℝ) * A i k * Hc (n - k) with hK
  have hK0 : ∀ n, 0 ≤ K n := fun n ↦ by
    apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro k _
    have := hA0 i k; have := hHc0 (n - k); positivity
  set Ω' : Set R2 := tsupport χ ∩ (ball (0 : R2) (3 / 2 * R))ᶜ
  have hΩ'meas : MeasurableSet Ω' :=
    (isClosed_tsupport χ).measurableSet.inter isOpen_ball.measurableSet.compl
  have hΩ'fin : volume Ω' < (⊤ : ℝ≥0∞) :=
    (measure_mono inter_subset_left).trans_lt hχc.measure_lt_top
  have hpow_fin : volume Ω' ^ (1 / (2 : ℝ)) < (⊤ : ℝ≥0∞) :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hΩ'fin.ne
  set Ctot : ℝ≥0∞ := ∑ n ∈ Finset.range (m + 1),
      ENNReal.ofReal (K n) * volume Ω' ^ (1 / (2 : ℝ)) with hCtot
  have hCtot_fin : Ctot ≠ (⊤ : ℝ≥0∞) := by
    apply (ENNReal.sum_lt_top.mpr fun n _ ↦ ?_).ne
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpow_fin
  refine ⟨Ctot.toNNReal, ?_⟩
  intro F hF M hM
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨hws, _, -⟩ := contDiff_newtonGrad_div_curl hP F hF.1 hF.2.1
  have hwi : ∀ i : Fin 2, ContDiff ℝ ∞ (fun y ↦ (newtonGrad F y) i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hws
  have hann_open : IsOpen (annulus R (3 * R)) := by
    change IsOpen {x : R2 | R < ‖x‖ ∧ ‖x‖ < 3 * R}
    exact isOpen_Ioo.preimage continuous_norm
  have hharm : ∀ i : Fin 2, HarmonicOnNhd (fun x ↦ (newtonGrad F x) i) (annulus R (3 * R)) := by
    intro i y hy
    apply lemma02_step2_harmonic hP R F hF i y
    simp only [annulus, mem_ofPred_eq] at hy
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; exact hy.1
  have hwbound : ∀ i : Fin 2, ∀ y ∈ annulus R (3 * R), |(newtonGrad F y) i| ≤ 4 * R * M := by
    intro i y hy
    simp only [annulus, mem_ofPred_eq] at hy
    have hb := norm_newtonGrad_le hP R hR F hF M hM y
        (by rw [mem_ball, dist_zero_right]; exact hy.2)
    exact (abs_apply_le_norm (newtonGrad F y) i).trans hb
  set S : Set R2 := {x | 3 / 2 * R ≤ ‖x‖ ∧ ‖x‖ ≤ 7 / 4 * R}
  have hSball : ∀ x ∈ S, closedBall x (R / 4) ⊆ annulus R (3 * R) := by
    intro x hx z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    simp only [annulus, mem_ofPred_eq]
    have h1 := norm_sub_norm_le z x
    have h2 := norm_sub_norm_le x z
    rw [norm_sub_rev] at h2
    constructor <;> linarith [hx.1, hx.2]
  have hDw : ∀ (i : Fin 2) (l : ℕ), ∀ x ∈ S,
      ‖iteratedFDeriv ℝ l (fun y ↦ (newtonGrad F y) i) x‖ ≤ Hc l * M := by
    intro i l x hx
    have h1 := (iteratedFDeriv_iterPartial (fun y ↦ (newtonGrad F y) i) (hwi i) x).2 l
    have : Nonempty {w : List (Fin 2) // w.length = l} := ⟨⟨List.replicate l 0, by simp⟩⟩
    have h2 : (⨆ w : {w : List (Fin 2) // w.length = l},
        |iteratedPartialDeriv w.1 (fun y ↦ (newtonGrad F y) i) x|)
        ≤ (2 * (l : ℝ) / (R / 4)) ^ l * (4 * R * M) := by
      apply ciSup_le
      intro w
      have := hP.harmonicInterior (fun y ↦ (newtonGrad F y) i) (annulus R (3 * R)) S
          (R / 4) (4 * R * M)
        (by positivity) hann_open (hharm i) hSball (hwbound i) w.1 x hx
      rw [w.2] at this
      exact this
    calc ‖iteratedFDeriv ℝ l (fun y ↦ (newtonGrad F y) i) x‖
        ≤ 2 ^ l * ⨆ w : {w : List (Fin 2) // w.length = l},
          |iteratedPartialDeriv w.1 (fun y ↦ (newtonGrad F y) i) x| := h1
      _ ≤ 2 ^ l * ((2 * (l : ℝ) / (R / 4)) ^ l * (4 * R * M)) := by gcongr
      _ = Hc l * M := by rw [hHc]; ring
  have hsupp : Function.support (cutoffError χ F) ⊆ Ω' := by
    intro x hx
    rw [Function.mem_support] at hx
    have hfd : fderiv ℝ χ x ≠ 0 := by
      intro h; apply hx
      simp only [cutoffError, pd, h, zero_apply, zero_mul, add_zero]
    obtain ⟨h1, h2⟩ := lemma02_step2_error_aux1 R χ hχ x
    exact ⟨by_contra (fun h ↦ hfd (h2 h)), fun h ↦ hfd (h1 h)⟩
  have htsupp : tsupport (cutoffError χ F) ⊆ Ω' :=
    closure_minimal hsupp ((isClosed_tsupport χ).inter isOpen_ball.isClosed_compl)
  have hΩ'S : Ω' ⊆ S := by
    intro x hx
    have h1' : ‖x‖ < 7 / 4 * R := by simpa [mem_ball, dist_zero_right] using hχt hx.1
    have h2' : 3 / 2 * R ≤ ‖x‖ := by simpa [mem_ball, dist_zero_right] using hx.2
    exact ⟨h2', h1'.le⟩
  have herr_fun : cutoffError χ F = (fun y ↦ pd 0 χ y * (newtonGrad F y) 0) + fun y ↦
      pd 1 χ y * (newtonGrad F y) 1 := by
    rfl
  have hprod_s : ∀ i : Fin 2, ContDiff ℝ ∞ (fun y ↦ pd i χ y * (newtonGrad F y) i) :=
    fun i ↦ (hpdχ i).mul (hwi i)
  have hpt : ∀ (n : ℕ) (x : R2), ‖iteratedFDeriv ℝ n (cutoffError χ F) x‖ ≤
      ‖Ω'.indicator (fun _ ↦ K n * M) x‖ := by
    intro n x
    by_cases hx : x ∈ Ω'
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (mul_nonneg (hK0 n) hM0)]
      have hxS := hΩ'S hx
      rw [herr_fun, iteratedFDeriv_add_apply
          ((hprod_s 0).of_le (by exact_mod_cast le_top)).contDiffAt
        ((hprod_s 1).of_le (by exact_mod_cast le_top)).contDiffAt]
      have hterm : ∀ i : Fin 2, ‖iteratedFDeriv ℝ n (fun y ↦ pd i χ y * (newtonGrad F y) i) x‖
          ≤ (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * A i k * Hc (n - k)) * M := by
        intro i
        have h1 := norm_iteratedFDeriv_mul_le (hpdχ i) (hwi i) x (n := n) (by exact_mod_cast le_top)
        refine h1.trans ?_
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro k _
        have := hA i k x; have := hDw i (n - k) x hxS; have := hA0 i k; have := hHc0 (n - k)
        calc (n.choose k : ℝ) * ‖iteratedFDeriv ℝ k (fun y ↦ pd i χ y) x‖ *
              ‖iteratedFDeriv ℝ (n - k) (fun y ↦ (newtonGrad F y) i) x‖
            ≤ (n.choose k : ℝ) * A i k * (Hc (n - k) * M) := by gcongr
          _ = (n.choose k : ℝ) * A i k * Hc (n - k) * M := by ring
      calc ‖iteratedFDeriv ℝ n (fun y ↦ pd 0 χ y * (newtonGrad F y) 0) x +
            iteratedFDeriv ℝ n (fun y ↦ pd 1 χ y * (newtonGrad F y) 1) x‖
          ≤ ‖iteratedFDeriv ℝ n (fun y ↦ pd 0 χ y * (newtonGrad F y) 0) x‖ +
            ‖iteratedFDeriv ℝ n (fun y ↦ pd 1 χ y * (newtonGrad F y) 1) x‖ := norm_add_le _ _
        _ ≤ (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * A 0 k * Hc (n - k)) * M +
            (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * A 1 k * Hc (n - k)) * M :=
            add_le_add (hterm 0) (hterm 1)
        _ = K n * M := by rw [hK]; simp only [Fin.sum_univ_two]; ring
    · rw [indicator_of_notMem hx, norm_zero]
      have hzero : iteratedFDeriv ℝ n (cutoffError χ F) x = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro h
        exact hx (htsupp (tsupport_iteratedFDeriv_subset n h))
      rw [hzero, norm_zero]
  have hsemi : ∀ n, sobolevSeminorm n (cutoffError χ F) ≤
      ENNReal.ofReal (K n) * volume Ω' ^ (1 / (2 : ℝ)) * ENNReal.ofReal M := by
    intro n
    calc sobolevSeminorm n (cutoffError χ F)
        = eLpNorm (iteratedFDeriv ℝ n (cutoffError χ F)) 2 volume := rfl
      _ ≤ eLpNorm (Ω'.indicator (fun _ ↦ K n * M)) 2 volume := by
          refine eLpNorm_mono ?_ (hpt n)
          rw [herr_fun]
          exact (((hprod_s 0).add (hprod_s 1)).continuous_iteratedFDeriv
            (by exact_mod_cast le_top)).aestronglyMeasurable
      _ = ‖K n * M‖ₑ * volume Ω' ^ (1 / (2 : ℝ≥0∞).toReal) :=
          eLpNorm_indicator_const hΩ'meas.nullMeasurableSet (by norm_num) (by norm_num)
      _ = ENNReal.ofReal (K n) * volume Ω' ^ (1 / (2 : ℝ)) * ENNReal.ofReal M := by
          rw [Real.enorm_eq_ofReal (mul_nonneg (hK0 n) hM0), ENNReal.ofReal_mul (hK0 n),
            ENNReal.toReal_ofNat]
          ring
  calc sobolevNorm m (cutoffError χ F)
      = ∑ n ∈ Finset.range (m + 1), sobolevSeminorm n (cutoffError χ F) := rfl
    _ ≤ ∑ n ∈ Finset.range (m + 1), ENNReal.ofReal (K n) * volume Ω' ^ (1 / (2 : ℝ)) *
        ENNReal.ofReal M :=
        Finset.sum_le_sum fun n _ ↦ hsemi n
    _ = Ctot * ENNReal.ofReal M := by rw [hCtot, Finset.sum_mul]
    _ = (Ctot.toNNReal : ℝ≥0∞) * ENNReal.ofReal M := by rw [ENNReal.coe_toNNReal hCtot_fin]

/-- The divergence of a difference of differentiable fields is the difference of the divergences. -/
private theorem lemma02_step3_aux (f g : R2 → R2) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : R2) :
    div2 (fun y ↦ f y - g y) x = div2 f x - div2 g x := by
  have hfi : ∀ i : Fin 2, Differentiable ℝ (fun y ↦ (f y) i) := fun i y ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp y (hf y)
  have hgi : ∀ i : Fin 2, Differentiable ℝ (fun y ↦ (g y) i) := fun i y ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp y (hg y)
  have hpd : ∀ i j : Fin 2, pd j (fun y ↦ (f y - g y) i) x = pd j (fun y ↦ (f y) i) x -
      pd j (fun y ↦ (g y) i) x := by
    intro i j
    change fderiv ℝ (fun y ↦ (f y - g y) i) x (e j) = _
    rw [show (fun y ↦ (f y - g y) i) = (fun y ↦ (f y) i) - fun y ↦ (g y) i from by funext y; simp,
      fderiv_sub (hfi i x) (hgi i x)]
    rfl
  unfold div2
  rw [hpd 0 0, hpd 1 1]
  ring

/-- Step 3. With a Bogovskii operator on the annulus between `5R/4` and `15R/8`, the field
`recOp χ B F` of an `F` of mean zero supported in the disc of radius `R` is smooth, supported in the
disc of radius `2R`, and has divergence `F`. -/
theorem recOp_supportedIn_div_eq (hP : PotentialTheoryR2) (R : ℝ) (hR : 0 < R) (χ : R2 → ℝ)
    (hχ : IsCutoff R χ)
    (B : (R2 → ℝ) → (R2 → R2)) (hBA : BogovskiiOn (5 / 4 * R) (15 / 8 * R) B) (F : R2 → ℝ)
    (hF : IsSmoothSupportedIn (ball (0 : R2) R) F) (h0 : ∫ x, F x = 0) :
    IsSmoothSupportedIn (ball (0 : R2) (2 * R)) (recOp χ B F) ∧
    ∀ x, div2 (recOp χ B F) x = F x := by
  obtain ⟨herr, herr0⟩ := cutoffError_supportedIn_annulus hP R hR χ hχ F hF h0
  obtain ⟨-, hB2, -⟩ := hBA
  obtain ⟨hBs, hBdiv⟩ := hB2 (cutoffError χ F) herr herr0
  obtain ⟨hws, hwdiv, -⟩ := contDiff_newtonGrad_div_curl hP F hF.1 hF.2.1
  have hrec : recOp χ B F = fun x ↦ χ x • newtonGrad F x - B (cutoffError χ F) x := rfl
  have hχw_s : ContDiff ℝ ∞ (fun x ↦ χ x • newtonGrad F x) := hχ.smooth.smul hws
  have hrec_s : ContDiff ℝ ∞ (recOp χ B F) := by rw [hrec]; exact hχw_s.sub hBs.1
  have hann : annulus (5 / 4 * R) (15 / 8 * R) ⊆ ball (0 : R2) (2 * R) := by
    intro y hy
    simp only [annulus, mem_ofPred_eq] at hy
    rw [mem_ball, dist_zero_right]
    linarith [hy.2]
  have ht1 : tsupport (fun x ↦ χ x • newtonGrad F x) ⊆ ball (0 : R2) (2 * R) :=
    (tsupport_smul_subset_left _ _).trans (hχ.support.trans (ball_subset_ball (by linarith)))
  have ht2 : tsupport (B (cutoffError χ F)) ⊆ ball (0 : R2) (2 * R) := hBs.2.2.trans hann
  have ht : tsupport (recOp χ B F) ⊆ ball (0 : R2) (2 * R) := by
    rw [hrec, show (fun x ↦ χ x • newtonGrad F x - B (cutoffError χ F) x)
        = (fun x ↦ χ x • newtonGrad F x) + fun x ↦ -(B (cutoffError χ F) x) from by rfl]
    refine (tsupport_add _ _).trans (union_subset ht1 ?_)
    rw [show (fun x ↦ -(B (cutoffError χ F) x)) = -(B (cutoffError χ F)) from rfl, tsupport_neg]
    exact ht2
  have hcpt : HasCompactSupport (recOp χ B F) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (2 * R)) (isClosed_tsupport _)
      (ht.trans ball_subset_closedBall)
  refine ⟨⟨hrec_s, hcpt, ht⟩, fun x ↦ ?_⟩
  have hwd : Differentiable ℝ (newtonGrad F) := hws.differentiable (by simp)
  have hχd : Differentiable ℝ χ := hχ.smooth.differentiable (by simp)
  have hwi : ∀ i : Fin 2, Differentiable ℝ (fun y ↦ (newtonGrad F y) i) := fun i y ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp y (hwd y)
  have hprod : ∀ i : Fin 2, pd i (fun y ↦ (χ y • newtonGrad F y) i) x
      = pd i χ x * (newtonGrad F x) i + χ x * pd i (fun y ↦ (newtonGrad F y) i) x := by
    intro i
    have hfun : (fun y ↦ (χ y • newtonGrad F y) i) = χ * fun y ↦ (newtonGrad F y) i := by rfl
    change fderiv ℝ (fun y ↦ (χ y • newtonGrad F y) i) x (e i) = _
    rw [hfun, fderiv_mul (hχd x) (hwi i x)]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    unfold pd; ring
  have hdivχw : div2 (fun y ↦ χ y • newtonGrad F y) x = cutoffError χ F x +
      χ x * div2 (newtonGrad F) x := by
    unfold div2 cutoffError
    rw [hprod 0, hprod 1]
    ring
  rw [hrec, lemma02_step3_aux _ _ (hχw_s.differentiable (by simp))
      (hBs.1.differentiable (by simp)) x,
    hdivχw, hBdiv x, hwdiv x]
  by_cases hFx : F x = 0
  · simp [hFx]
  · have hxs : x ∈ closedBall (0 : R2) (3 / 2 * R) := by
      have : x ∈ ball (0 : R2) R := hF.2.2 (subset_tsupport _ (Function.mem_support.mpr hFx))
      rw [mem_ball, dist_zero_right] at this
      rw [mem_closedBall, dist_zero_right]; linarith
    rw [hχ.eq_one x hxs]; ring

end CurlInversion
end BoussinesqBlowup
