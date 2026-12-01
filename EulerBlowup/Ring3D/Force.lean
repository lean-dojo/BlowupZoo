/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.Kit.MixedBounds
import PDE.Analysis.Calculus.Potential.Convex
import PDE.FDeriv.PartialDeriv.Support

import BoussinesqBlowup.Main
import EulerBlowup.Ring
import BoussinesqBlowup.Hypotheses
public import BoussinesqBlowup.CurlInversion.Basic
import BoussinesqBlowup.Kit.ParamLinearOp
import BoussinesqBlowup.Layer.Products
import BoussinesqBlowup.Lit.BogovskiiAnnulus
import BoussinesqBlowup.Lit.PotentialTheory
public import EulerBlowup.SolutionConstruction.DesignOutput
import PDE.Fluid.Incompressible.ParametricPressure
import PDE.FDeriv.Calculus
import CAS.CEGA
import BoussinesqBlowup.Layer.Force.Total.CurlInverse
import EulerBlowup.Ring3D.Cyl.Calculus
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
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
import Mathlib.Topology.UniformSpace.Uniformizable
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The meridional force and the pressure

The meridional part of the force in space is a pair `(F₁, F₂)` on the half-plane whose planar curl
is the vorticity residual `resOm`. We prove that the residual has the integral zero that such a pair
needs, build the pair with one linear curl inverse, and obtain the pressure from the Poincaré lemma
with a time parameter.

## Main definitions

* `RecData`: the data the curl inverse accepts, smooth, supported in a disc and of mean zero.
* `polRec`: the curl inverse, the planar operator `CurlInversion.recOp` with its Bogovskii
  correction, followed by the quarter turn `Jrot`.

## Main results

* `resOm_moment`: for every velocity law with `KaxiFacts` and every ring design, `resOm` has
  integral zero at every time.
* `res_support`: both residuals `resGam` and `resOm` of a ring design are supported in the core
  disc at every time.
* `force_recovery`: a linear operator that inverts the planar curl on `RecData R`, with values
  supported in the disc of radius `2R` and `C^k` norms bounded by those of the data.
* `force_recovery_param`: smooth forces `F₁`, `F₂` with planar curl `G` at every time, for a smooth
  `G` of integral zero supported in a disc.
* `gradient_of_curl_free3_param`: a field smooth in `(t, x)` and curl free at each time is the
  spatial gradient of a potential smooth in `(t, x)`.

## How it works

Such a pair exists only if the residual has integral zero at every time. In `resOm_moment` the
transport and stretching terms combine into `div (v ω)` because `div v = -v_r / r`, the torque is a
`z` derivative, and the time term is the derivative of `∫ ω = 0`. For `force_recovery` we take the
Bogovskii operator that `Lit.bogovskii_annulus_R2` gives on the annulus from `5R/4` to `15R/8`, so
that `CurlInversion.recOp` inverts the divergence, and the quarter turn `Jrot` makes it a curl
inverse. `force_recovery_param` applies this one operator at each time; it is linear with `C^k`
bounds, so smoothness in time passes from `G` to the forces (`Kit.paramLinearOp_contDiffOn`). For
the pressure, `gradient_of_curl_free3_param` takes `p(t, x) = ∫₀¹ ⟨x, E(t, s x)⟩ ds`, and LeanPDE's
`IncompressibleFlow.hasGradientAt_normalizedPressure` gives `∇p = E` at each time, because the
derivative of a curl-free field is symmetric. Book chapter 16, "A force from a vanishing moment" and
"The pressure", gives the details.

## References

* M. E. Bogovskii, *Solution of the first boundary value problem for the equation of continuity of
  an incompressible medium*, Dokl. Akad. Nauk SSSR 248 (1979), no. 5, 1037–1040 (Russian),
  [Math-Net.Ru](https://www.mathnet.ru/eng/dan43056); English translation in Sov. Math. Dokl. 20
  (1979), 1094–1098. The origin of the operator that `BogovskiiAnnulusR2` provides on every
  annulus.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring3D

open PDE

/-- The data the curl inverse accepts: smooth, supported in the open disc of radius `R`, with mean
zero. -/
structure RecData (R : ℝ) (g : R2 → ℝ) : Prop where
  /-- `g` is smooth with support in the open disc of radius `R`. -/
  smooth : IsSmoothSupportedIn (ball (0 : R2) R) g
  /-- `g` has integral zero. -/
  meanZero : ∫ x, g x = 0

/-- The curl inverse on the half-plane: the planar reconstruction operator `CurlInversion.recOp`
with cutoff `χ` and Bogovskii operator `B`, followed by the quarter turn `Jrot`. -/
def polRec (χ : R2 → ℝ) (B : (R2 → ℝ) → (R2 → R2)) (g : R2 → ℝ) (x : R2) : R2 :=
  Jrot (CurlInversion.recOp χ B g x)

/-- A linear operator `Rec` that inverts the planar curl on `RecData R`: `Rec g` is smooth,
supported in the disc of radius `2R`, has `curl2 (Rec g) = g`, and each `C^k` norm of `Rec g` is
bounded by a constant times that of `g`. -/
theorem force_recovery (R : ℝ) (hR : 0 < R) :
    ∃ Rec : (R2 → ℝ) → (R2 → R2),
      (∀ g₁ g₂ : R2 → ℝ, ∀ a b : ℝ, RecData R g₁ → RecData R g₂ →
          Rec (a • g₁ + b • g₂) = a • Rec g₁ + b • Rec g₂) ∧
      (∀ g : R2 → ℝ, RecData R g →
          IsSmoothSupportedIn (ball (0 : R2) (2 * R)) (Rec g) ∧ ∀ x, curl2 (Rec g) x = g x) ∧
      (∀ k : ℕ, ∃ C : ℝ≥0, ∀ g : R2 → ℝ, RecData R g →
          ∀ i : Fin 2, cnorm k (fun x ↦ Rec g x i) ≤ C * cnorm k g) := by
  have hP : PotentialTheoryR2 := Lit.potential_theory_R2
  obtain ⟨χ, hχ, -⟩ := CurlInversion.cutoff_exists R hR
  obtain ⟨B, hBA⟩ := CurlInversion.bogovskiiOn_of_H2 Lit.bogovskii_annulus_R2 (5 / 4 * R)
      (15 / 8 * R) (by positivity) (by nlinarith)
  have hrec : ∀ g : R2 → ℝ, RecData R g →
      IsSmoothSupportedIn (ball (0 : R2) (2 * R)) (CurlInversion.recOp χ B g) ∧
      ∀ x, div2 (CurlInversion.recOp χ B g) x = g x :=
    fun g hg ↦ CurlInversion.recOp_supportedIn_div_eq hP R hR χ hχ B hBA g hg.smooth hg.meanZero
  have hgj : ∀ g : R2 → ℝ, RecData R g →
      ∀ j : Fin 2, ContDiff ℝ ∞ (fun x ↦ CurlInversion.recOp χ B g x j) :=
    fun g hg j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (hrec g hg).1.1
  have hmono : ∀ (k : ℕ) (g : R2 → ℝ), cnorm k g ≤ cnorm (k + 1) g := by
    intro k g
    unfold cnorm Analysis.cnormOn
    exact iSup₂_le fun w hw ↦ le_iSup₂_of_le w (Nat.le_succ_of_le hw) le_rfl
  have hc0 : ∀ g : R2 → ℝ, (fun x ↦ polRec χ B g x 0) = fun x ↦
      (-1 : ℝ) * CurlInversion.recOp χ B g x 1 := by
    intro g; funext x; simp [polRec, Jrot, e]
  have hc1 : ∀ g : R2 → ℝ, (fun x ↦ polRec χ B g x 1) = fun x ↦ CurlInversion.recOp χ B g x 0 := by
    intro g; funext x; simp [polRec, Jrot, e]
  have hkey0 : ∃ C : ℝ≥0, ∀ g : R2 → ℝ, RecData R g →
      ∀ j : Fin 2, cnorm 0 (fun x ↦ CurlInversion.recOp χ B g x j) ≤ C * cnorm 0 g := by
    obtain ⟨CB, hCB⟩ := CurlInversion.cnorm_zero_bogovskii_cutoffError_le hP R hR χ hχ B hBA
    have hχt : tsupport χ ⊆ ball (0 : R2) (7 / 4 * R) := hχ.support
    have hχc : HasCompactSupport χ :=
      IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (7 / 4 * R)) (isClosed_tsupport _)
        (hχt.trans ball_subset_closedBall)
    obtain ⟨Aχ', hAχ'⟩ := hχ.smooth.continuous.bounded_above_of_compact_support hχc
    set Aχ := max Aχ' 0
    have hAχ : ∀ x, |χ x| ≤ Aχ := fun x ↦ by
      have := hAχ' x; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
    refine ⟨Real.toNNReal (Aχ * (4 * R)) + CB, ?_⟩
    intro g hg j
    have hgs := hg.smooth
    obtain ⟨_, hptg⟩ := CurlInversion.abs_le_cnorm_zero g hgs.1.continuous hgs.2.1
    set M : ℝ := (cnorm 0 g).toReal
    have hM : ∀ y, |g y| ≤ M := hptg
    have hMle : ENNReal.ofReal M ≤ cnorm 0 g := ENNReal.ofReal_toReal_le
    obtain ⟨hws, -, -⟩ := CurlInversion.contDiff_newtonGrad_div_curl hP g hgs.1 hgs.2.1
    have hχw_s : ContDiff ℝ ∞ (fun x ↦ χ x * (CurlInversion.newtonGrad g x) j) :=
      hχ.smooth.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hws)
    obtain ⟨-, hB2, -⟩ := hBA
    obtain ⟨herr, hm⟩ := CurlInversion.cutoffError_supportedIn_annulus hP R hR χ hχ g
        hgs hg.meanZero
    have hBs : ContDiff ℝ ∞ (B (CurlInversion.cutoffError χ g)) := (hB2 _ herr hm).1.1
    have hBj : ContDiff ℝ ∞ (fun x ↦ B (CurlInversion.cutoffError χ g) x j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hBs
    have hχw_pt : ∀ x, |χ x * (CurlInversion.newtonGrad g x) j| ≤ Aχ * (4 * R) * M := by
      intro x
      by_cases hx : x ∈ ball (0 : R2) (3 * R)
      · have hb := CurlInversion.norm_newtonGrad_le hP R hR g hgs M hM x hx
        have hcomp := (abs_apply_le_norm (CurlInversion.newtonGrad g x) j).trans hb
        rw [abs_mul]
        calc |χ x| * |(CurlInversion.newtonGrad g x) j| ≤ Aχ * (4 * R * M) := by
              gcongr; exacts [hAχ x]
          _ = Aχ * (4 * R) * M := by ring
      · have hχ0 : χ x = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro h; apply hx
          exact ball_subset_ball (by linarith) (hχt h)
        rw [hχ0, zero_mul, abs_zero]; positivity
    have hsplit : (fun x ↦ CurlInversion.recOp χ B g x j)
        = fun x ↦ χ x * (CurlInversion.newtonGrad g x) j -
          B (CurlInversion.cutoffError χ g) x j := by rfl
    have hcoe : ((Real.toNNReal (Aχ * (4 * R)) + CB : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (Aχ * (4 * R)) + CB := by
      rfl
    rw [hsplit, hcoe]
    calc cnorm 0 (fun x ↦ χ x * (CurlInversion.newtonGrad g x) j -
        B (CurlInversion.cutoffError χ g) x j)
        ≤ cnorm 0 (fun x ↦ χ x * (CurlInversion.newtonGrad g x) j) +
          cnorm 0 (fun x ↦ B (CurlInversion.cutoffError χ g) x j) :=
          (CurlInversion.cnormOn_sub_add_le hχw_s hBj).1
      _ ≤ ENNReal.ofReal (Aχ * (4 * R) * M) + CB * ENNReal.ofReal M :=
          add_le_add (CurlInversion.cnorm_zero_le_of_abs_le _ _ hχw_pt)
            (hCB g hgs hg.meanZero M hM j)
      _ = (ENNReal.ofReal (Aχ * (4 * R)) + CB) * ENNReal.ofReal M := by
          rw [ENNReal.ofReal_mul (by positivity), add_mul]
      _ ≤ (ENNReal.ofReal (Aχ * (4 * R)) + CB) * cnorm 0 g := mul_le_mul_right hMle _
  have hkey : ∀ k : ℕ, ∃ C : ℝ≥0, ∀ g : R2 → ℝ, RecData R g →
      ∀ j : Fin 2, cnorm k (fun x ↦ CurlInversion.recOp χ B g x j) ≤ C * cnorm k g := by
    intro k
    rcases k with _ | k'
    · exact hkey0
    · obtain ⟨C, hC⟩ := CurlInversion.cHolderNorm_recOp_le hP R hR χ hχ B hBA k' (1 / 2)
          (by norm_num) (by norm_num)
      refine ⟨C * 3, fun g hg j ↦ ?_⟩
      have hgs : ContDiff ℝ ∞ g := hg.smooth.1
      have hAB := hmono k' g
      have hint : cnorm (k' + 1) (fun x ↦ CurlInversion.recOp χ B g x j)
          ≤ (C * 3 : ℝ≥0) * cnorm k' g ^ (1 - (1 / 2 : ℝ)) * cnorm (k' + 1) g ^ (1 / 2 : ℝ) := by
        calc cnorm (k' + 1) (fun x ↦ CurlInversion.recOp χ B g x j)
            ≤ cHolderNorm (k' + 1) (1 / 2) (fun x ↦ CurlInversion.recOp χ B g x j) := by
              unfold cHolderNorm cHolderNormOn cnorm
              exact le_self_add
          _ ≤ C * cHolderNorm k' (1 / 2) g := hC g hg.smooth hg.meanZero j
          _ ≤ C * (3 * cnorm k' g ^ (1 - (1 / 2 : ℝ)) * cnorm (k' + 1) g ^ (1 / 2 : ℝ)) :=
              mul_le_mul_right (Layer.holder_interpolation g hgs k' (1 / 2)
                (by norm_num) (by norm_num)) _
          _ = ((C * 3 : ℝ≥0) : ℝ≥0∞) * cnorm k' g ^ (1 - (1 / 2 : ℝ)) * cnorm (k' + 1) g ^
              (1 / 2 : ℝ) := by
              cas
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hhalf] at hint
      calc cnorm (k' + 1) (fun x ↦ CurlInversion.recOp χ B g x j)
          ≤ (C * 3 : ℝ≥0) * cnorm k' g ^ (1 / 2 : ℝ) * cnorm (k' + 1) g ^ (1 / 2 : ℝ) := hint
        _ ≤ (C * 3 : ℝ≥0) * cnorm (k' + 1) g ^ (1 / 2 : ℝ) * cnorm (k' + 1) g ^ (1 / 2 : ℝ) :=
            mul_le_mul_left (mul_le_mul_right (ENNReal.rpow_le_rpow hAB (by norm_num)) _) _
        _ = (C * 3 : ℝ≥0) * cnorm (k' + 1) g := by
            rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            norm_num
  refine ⟨polRec χ B, ?_, ?_, ?_⟩
  · intro g₁ g₂ a b hg₁ hg₂
    obtain ⟨hlinB, -, -⟩ := hBA
    have h₁ := hg₁.smooth; have h₂ := hg₂.smooth
    obtain ⟨herr₁, hm₁⟩ := CurlInversion.cutoffError_supportedIn_annulus hP R hR χ hχ g₁
        h₁ hg₁.meanZero
    obtain ⟨herr₂, hm₂⟩ := CurlInversion.cutoffError_supportedIn_annulus hP R hR χ hχ g₂
        h₂ hg₂.meanZero
    obtain ⟨hng, hce⟩ := CurlInversion.newtonGrad_cutoffError_linear hP g₁ g₂ a b h₁.1
        h₁.2.1 h₂.1 h₂.2.1 χ
    have hBlin := hlinB (CurlInversion.cutoffError χ g₁) (CurlInversion.cutoffError χ g₂) a b
        herr₁ herr₂ hm₁ hm₂
    have hrlin : CurlInversion.recOp χ B (a • g₁ + b • g₂) = a • CurlInversion.recOp χ B g₁ +
        b • CurlInversion.recOp χ B g₂ := by
      funext x
      simp only [CurlInversion.recOp, hng, hce, hBlin, Pi.add_apply, Pi.smul_apply]
      module
    funext x
    simp only [polRec, hrlin, Pi.add_apply, Pi.smul_apply,
        (CurlInversion.Jrot_linear_apply _ _ _ _).1]
  · intro g hg
    obtain ⟨hrs, hrd⟩ := hrec g hg
    refine ⟨CurlInversion.isSmoothSupportedIn_Jrot _ _ hrs, fun x ↦ ?_⟩
    change curl2 (fun y ↦ Jrot (CurlInversion.recOp χ B g y)) x = g x
    rw [CurlInversion.curl_Jrot_eq_div]; exact hrd x
  · intro k
    obtain ⟨C, hC⟩ := hkey k
    refine ⟨C, fun g hg i ↦ ?_⟩
    fin_cases i
    · change cnorm k (fun x ↦ polRec χ B g x 0) ≤ _
      rw [hc0 g]
      calc cnorm k (fun x ↦ (-1 : ℝ) * CurlInversion.recOp χ B g x 1)
          ≤ ENNReal.ofReal |(-1 : ℝ)| * cnorm k (fun x ↦ CurlInversion.recOp χ B g x 1) :=
            CurlInversion.cnorm_const_mul_le k _ _ (hgj g hg 1)
        _ = cnorm k (fun x ↦ CurlInversion.recOp χ B g x 1) := by simp
        _ ≤ C * cnorm k g := hC g hg 1
    · change cnorm k (fun x ↦ polRec χ B g x 1) ≤ _
      rw [hc1 g]; exact hC g hg 0

/-- The support of a component of a vector field lies in the support of the field. -/
private theorem s_for_2_aux_tsupport_apply (f : R2 → R2) (i : Fin 2) :
    tsupport (fun y ↦ f y i) ⊆ tsupport f := by
  apply closure_mono
  intro y hy
  rw [Function.mem_support] at hy ⊢
  intro h
  apply hy
  rw [h]
  rfl

/-- `RecData R` is closed under linear combinations. -/
private theorem s_for_2_aux_D_comb (R : ℝ) (G H : R2 → ℝ) (c d : ℝ) (hG : RecData R G)
    (hH : RecData R H) :
    RecData R (c • G + d • H) := by
  obtain ⟨⟨hGs, hGc, hGt⟩, hGm⟩ := hG
  obtain ⟨⟨hHs, hHc, hHt⟩, hHm⟩ := hH
  refine ⟨⟨(hGs.const_smul c).add (hHs.const_smul d), (hGc.smul_left).add (hHc.smul_left), ?_⟩, ?_⟩
  · exact (Kit.tsupport_comb_subset G H c d).trans (Set.union_subset hGt hHt)
  · have hiG : Integrable G := hGs.continuous.integrable_of_hasCompactSupport hGc
    have hiH : Integrable H := hHs.continuous.integrable_of_hasCompactSupport hHc
    change ∫ x, (c • G + d • H) x = 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add (hiG.const_mul c) (hiH.const_mul d), integral_const_mul,
        integral_const_mul, hGm, hHm]
    ring

/-- Data step of `force_recovery_param`: every time derivative of a smooth, mean-zero source
supported in the disc of radius `ρ < R` is again `RecData R` at each time. -/
private theorem s_for_2_aux_data (R ρ τ : ℝ) (hτ0 : 0 < τ) (hρR : ρ < R) (F : ℝ → R2 → ℝ)
    (hj : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc 0 τ ×ˢ univ))
    (hρ : ∀ t ∈ Icc 0 τ, ∀ x : R2, ρ ≤ ‖x‖ → F t x = 0)
    (hmz : ∀ t ∈ Icc 0 τ, ∫ x, F t x = 0) :
    ∀ (j : ℕ), ∀ t ∈ Icc 0 τ,
      RecData R (fun x ↦ iteratedDerivWithin j (fun s ↦ F s x) (Icc 0 τ) t) := by
  have hFj := Kit.paramLinearOp_contDiffOn_aux_Fj 0 τ ρ hτ0 F hj hρ
  have hint := (Kit.integral_iteratedDerivWithin_comm 0 τ ρ hτ0 F hj hρ).2
  intro j t ht
  obtain ⟨hsm, hzero⟩ := hFj j
  have hslice : ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin j (fun s ↦ F s x) (Icc 0 τ) t) :=
    Kit.paramLinearOp_contDiffOn_aux_slice 0 τ (fun t y ↦
      iteratedDerivWithin j (fun s ↦ F s y) (Icc 0 τ) t) hsm t ht
  have hcs : HasCompactSupport (fun x ↦ iteratedDerivWithin j (fun s ↦ F s x) (Icc 0 τ) t) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R2) ρ) (fun x hx ↦ hzero t ht x ?_)
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le
  have hts : tsupport (fun x ↦ iteratedDerivWithin j (fun s ↦ F s x) (Icc 0 τ) t) ⊆
      Metric.ball (0 : R2) R := by
    refine (closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball hρR)
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    exact hx (hzero t ht x (le_of_lt (not_le.mp h)))
  refine ⟨⟨hslice, hcs, hts⟩, ?_⟩
  show ∫ x, iteratedDerivWithin j (fun s ↦ F s x) (Icc 0 τ) t = 0
  rw [← hint j t ht]
  rw [iteratedDerivWithin_congr (f := fun s ↦ ∫ x, F s x)
      (g := fun _ ↦ (0 : ℝ)) (fun s hs ↦ hmz s hs) ht]
  norm_num

/-- For a smooth force `G` supported in the disc of radius `R₀ < R` with integral zero at each time,
there are smooth forces `F₁`, `F₂` supported in the disc of radius `2R` with
`curl2 (F₁ e₀ + F₂ e₁) = G` at every time. -/
theorem force_recovery_param (R R₀ T : ℝ) (hR₀ : 0 < R₀) (hR : R₀ < R)
    (G : ℝ × R2 → ℝ) (hG : SmoothForce T G)
    (hsupp : ∀ t ∈ Ico 0 T, tsupport (fun y ↦ G (t, y)) ⊆ closedBall (0 : R2) R₀)
    (hmom : ∀ t ∈ Ico 0 T, ∫ y, G (t, y) = 0) :
    ∃ F₁ F₂ : ℝ × R2 → ℝ, SmoothForce T F₁ ∧ SmoothForce T F₂ ∧
      (∀ t ∈ Ico 0 T, tsupport (fun y ↦ F₁ (t, y)) ⊆ closedBall (0 : R2) (2 * R) ∧
        tsupport (fun y ↦ F₂ (t, y)) ⊆ closedBall (0 : R2) (2 * R)) ∧
      (∀ t ∈ Ico 0 T, ∀ x, curl2 (fun y ↦ (F₁ (t, y)) • e 0 + (F₂ (t, y)) • e 1) x = G (t, x)) := by
  have hRpos : 0 < R := hR₀.trans hR
  obtain ⟨Rec, hlin, hprop, hbdd⟩ := force_recovery R hRpos
  have hρR : (R₀ + R) / 2 < R := by linarith
  have hvan : ∀ t ∈ Ico 0 T, ∀ x : R2, R₀ < ‖x‖ → G (t, x) = 0 := by
    intro t ht x hx
    refine image_eq_zero_of_notMem_tsupport (f := fun y ↦ G (t, y)) (fun hmem ↦ ?_)
    have h := hsupp t ht hmem
    rw [Metric.mem_closedBall, dist_zero_right] at h
    linarith
  have hdata : ∀ t ∈ Ico 0 T, RecData R (fun y ↦ G (t, y)) := by
    intro t ht
    have hs : ContDiff ℝ ∞ (fun y ↦ G (t, y)) :=
      hG.smooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y ↦ ⟨ht, mem_univ y⟩)
    have hcs : HasCompactSupport (fun y ↦ G (t, y)) :=
      (isCompact_closedBall (0 : R2) R₀).of_isClosed_subset (isClosed_tsupport _) (hsupp t ht)
    exact ⟨⟨hs, hcs, (hsupp t ht).trans (Metric.closedBall_subset_ball hR)⟩, hmom t ht⟩
  have hsm : ∀ g : R2 → ℝ, RecData R g → ContDiff ℝ ∞ (Rec g) := fun g hg ↦ (hprop g hg).1.1
  have hbd : ∀ k : ℕ, ∃ C : ℝ≥0, ∀ g : R2 → ℝ, RecData R g →
      ∀ i : Fin 2, Analysis.cnorm k (fun x ↦ Rec g x i) ≤ C * Analysis.cnorm k g := by
    intro k
    obtain ⟨C, hC⟩ := hbdd k
    refine ⟨C, fun g hg i ↦ ?_⟩
    have h := hC g hg i
    rwa [BoussinesqBlowup.cnorm_eq_cm24, BoussinesqBlowup.cnorm_eq_cm24] at h
  choose Crec hCrec using hbd
  obtain ⟨hGloc, hGmix⟩ := smoothForce_mixed_bounds T G hG
  choose M _ hM using hGmix
  have hρ' : ∀ τ : ℝ, 0 < τ → τ < T → ∀ t ∈ Icc 0 τ, ∀ x : R2, (R₀ + R) / 2 ≤ ‖x‖ → G (t, x) = 0 :=
    fun τ _ hτ t ht x hx ↦ hvan t ⟨ht.1, lt_of_le_of_lt ht.2 hτ⟩ x (by linarith)
  have hmz' : ∀ τ : ℝ, 0 < τ → τ < T → ∀ t ∈ Icc 0 τ, ∫ x, G (t, x) = 0 :=
    fun τ _ hτ t ht ↦ hmom t ⟨ht.1, lt_of_le_of_lt ht.2 hτ⟩
  have hrec : ∀ τ : ℝ, 0 < τ → τ < T → ∀ i : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Rec (fun y ↦ G (z.1, y)) z.2 i) (Icc 0 τ ×ˢ univ) ∧
      ∀ j : ℕ, ∀ t ∈ Icc 0 τ, ∀ x : R2,
        iteratedDerivWithin j (fun s ↦ Rec (fun y ↦ G (s, y)) x i) (Icc 0 τ) t =
          Rec (fun y ↦ iteratedDerivWithin j (fun s ↦ G (s, y)) (Icc 0 τ) t) x i := by
    intro τ hτ0 hτ i
    exact Kit.paramLinearOp_contDiffOn (RecData R) (fun g x ↦ Rec g x i)
      (fun G' H c d hG' hH ↦ s_for_2_aux_D_comb R G' H c d hG' hH)
      (fun G' H c d hG' hH ↦ by
        funext x
        change Rec (c • G' + d • H) x i = (c • (fun x ↦ Rec G' x i) + d • (fun x ↦ Rec H x i)) x
        rw [hlin G' H c d hG' hH]
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
      (fun g hg ↦ contDiff_euclidean.1 (hsm g hg) i)
      (fun k ↦ ⟨Crec k, fun g hg ↦ hCrec k g hg i⟩)
      0 τ ((R₀ + R) / 2) (fun t y ↦ G (t, y)) (hGloc τ hτ0 hτ) (hρ' τ hτ0 hτ)
      (s_for_2_aux_data R ((R₀ + R) / 2) τ hτ0 hρR (fun t y ↦ G (t, y)) (hGloc τ hτ0 hτ)
            (hρ' τ hτ0 hτ) (hmz' τ hτ0 hτ))
  have hrowu : ∀ (i : Fin 2) (τ : ℝ), 0 < τ → τ < T → ∀ (j k : ℕ), ∀ t ∈ Icc 0 τ,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j (fun s ↦
        Rec (fun y ↦ G (s, y)) x i) (Icc 0 τ) t) ≤
        ENNReal.ofReal ((Crec k : ℝ) * M j k) := by
    intro i τ hτ0 hτ j k t ht
    have e1 : (fun x ↦ iteratedDerivWithin j (fun s ↦ Rec (fun y ↦ G (s, y)) x i) (Icc 0 τ) t) =
        fun x ↦ Rec (fun y ↦ iteratedDerivWithin j (fun s ↦ G (s, y)) (Icc 0 τ) t) x i :=
      funext fun x ↦ (hrec τ hτ0 hτ i).2 j t ht x
    have hD : RecData R (fun y ↦ iteratedDerivWithin j (fun s ↦ G (s, y)) (Icc 0 τ) t) :=
      s_for_2_aux_data R ((R₀ + R) / 2) τ hτ0 hρR (fun t y ↦ G (t, y))
        (hGloc τ hτ0 hτ) (hρ' τ hτ0 hτ)
        (hmz' τ hτ0 hτ) j t ht
    rw [e1]
    calc Analysis.cnorm k (fun x ↦
        Rec (fun y ↦ iteratedDerivWithin j (fun s ↦ G (s, y)) (Icc 0 τ) t) x i)
        ≤ Crec k * Analysis.cnorm k (fun y ↦
          iteratedDerivWithin j (fun s ↦ G (s, y)) (Icc 0 τ) t) :=
          hCrec k _ hD i
      _ ≤ Crec k * ENNReal.ofReal (M j k) := by gcongr; exact hM j k τ hτ0 hτ t ht
      _ = ENNReal.ofReal ((Crec k : ℝ) * M j k) := by norm_num
  have hbu : ∀ (i : Fin 2) (n : ℕ), ∀ z ∈ Ico 0 T ×ˢ (univ : Set R2),
      ‖iteratedFDerivWithin ℝ n (fun z : ℝ × R2 ↦ Rec (fun y ↦ G (z.1, y)) z.2 i)
        (Ico 0 T ×ˢ univ) z‖ ≤
        3 ^ n * ∑ j ∈ Finset.range (n + 1), |(Crec (n - j) : ℝ) * M j (n - j)| := by
    intro i n z hz
    have hτ0 : 0 < (z.1 + T) / 2 := by linarith [hz.1.1, hz.1.2]
    have hτ : (z.1 + T) / 2 < T := by linarith [hz.1.2]
    have hzτ : z.1 < (z.1 + T) / 2 := by linarith [hz.1.2]
    rw [Kit.iteratedFDerivWithin_slab_congr T _ hτ _ n z hzτ]
    exact Kit.norm_iteratedFDerivWithin_le_of_mixed 0 _ hτ0 (fun t x ↦ Rec (fun y ↦ G (t, y)) x i)
      (hrec _ hτ0 hτ i).1 (fun j k ↦ (Crec k : ℝ) * M j k) (fun j k t ht ↦
        hrowu i _ hτ0 hτ j k t ht) n z
      ⟨⟨hz.1.1, hzτ.le⟩, mem_univ _⟩
  have hzero : ∀ t ∈ Ico 0 T, ∀ x : R2, 2 * R ≤ ‖x‖ → Rec (fun y ↦ G (t, y)) x = 0 := by
    intro t ht x hx
    obtain ⟨⟨-, -, hsub⟩, -⟩ := hprop _ (hdata t ht)
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h := hsub hmem
    rw [Metric.mem_ball, dist_zero_right] at h
    linarith
  have hSF : ∀ i : Fin 2, SmoothForce T (fun z : ℝ × R2 ↦ Rec (fun y ↦ G (z.1, y)) z.2 i) := by
    intro i
    refine ⟨Kit.contDiffOn_Ico_of_Icc T _ (fun τ hτ0 hτ ↦ (hrec τ hτ0 hτ i).1),
        ⟨2 * R, fun t ht x hx ↦ ?_⟩,
      fun n ↦ ⟨_, hbu i n⟩⟩
    change Rec (fun y ↦ G (t, y)) x i = 0
    rw [hzero t ht x hx.le]
    rfl
  have hts : ∀ i : Fin 2, ∀ t ∈ Ico 0 T,
      tsupport (fun y ↦ Rec (fun y' ↦ G (t, y')) y i) ⊆ closedBall (0 : R2) (2 * R) := by
    intro i t ht
    refine (s_for_2_aux_tsupport_apply _ i).trans ?_
    exact (hprop _ (hdata t ht)).1.2.2.trans Metric.ball_subset_closedBall
  refine ⟨fun z ↦ Rec (fun y ↦ G (z.1, y)) z.2 0, fun z ↦
      Rec (fun y ↦ G (z.1, y)) z.2 1, hSF 0, hSF 1,
    fun t ht ↦ ⟨hts 0 t ht, hts 1 t ht⟩, fun t ht x ↦ ?_⟩
  have e1 : (fun y ↦ (Rec (fun y' ↦ G (t, y')) y 0) • e 0 + (Rec (fun y' ↦ G (t, y')) y 1) • e 1) =
      Rec (fun y' ↦ G (t, y')) := funext fun y ↦ (BoussinesqBlowup.eq_smul_e_add_smul_e _).symm
  change curl2 (fun y ↦ (Rec (fun y' ↦ G (t, y')) y 0) • e 0 +
      (Rec (fun y' ↦ G (t, y')) y 1) • e 1) x = G (t, x)
  rw [e1]
  exact (hprop _ (hdata t ht)).2 x

/-- A smooth cutoff of the radial slot, equal to 0 below `-3 r₀ / 4` and to 1 above `-r₀ / 2`. -/
private theorem s_for_2_auxm_cut (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ s, s ≤ -(3 * r₀ / 4) → χ s = 0) ∧
    (∀ s, -(r₀ / 2) ≤ s → χ s = 1) := by
  refine ⟨fun s ↦ Real.smoothTransition ((4 * s + 3 * r₀) / r₀), ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_id).add contDiff_const).div_const _)
  · intro s hs
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hr₀.le
    linarith
  · intro s hs
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hr₀]
    linarith

/-- A smooth function of the radial slot is smooth on the plane and has zero `z` derivative. -/
private theorem s_for_2_auxm_coord (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x : R2 ↦ g (x 1)) ∧ ∀ x : R2, pd 0 (fun y : R2 ↦ g (y 1)) x = 0 := by
  have h1 : ContDiff ℝ ∞ (fun x : R2 ↦ x 1) := contDiff_piLp_apply (p := 2)
  refine ⟨hg.comp h1, fun x ↦ ?_⟩
  have hd : HasFDerivAt (fun y : R2 ↦ g (y 1))
      ((fderiv ℝ g (x 1)).comp (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1)) x :=
    ((hg.differentiable (by simp)) (x 1)).hasFDerivAt.comp x (PiLp.hasFDerivAt_apply 2 x 1)
  unfold pd
  rw [hd.fderiv]
  simp [e]

/-- A point of the closed disc of radius `R₀` has radial slot at least `-R₀`. -/
private theorem s_for_2_auxm_ge (R₀ : ℝ) (y : R2) (hy : y ∈ closedBall (0 : R2) R₀) :
    -R₀ ≤ y 1 := by
  rw [mem_closedBall, dist_zero_right] at hy
  have h1 : ‖y 1‖ ≤ ‖y‖ := PiLp.norm_apply_le y 1
  have h2 : -(y 1) ≤ ‖y 1‖ := by rw [Real.norm_eq_abs]; exact neg_le_abs _
  linarith

/-- The cutoff times a function smooth on the half-plane is smooth on the whole plane. -/
private theorem s_for_2_auxm_glue (r₀ : ℝ) (hr₀ : 0 < r₀) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ s, s ≤ -(3 * r₀ / 4) → χ s = 0) (h : R2 → ℝ) (hh : ContDiffOn ℝ ∞ h (halfPlane r₀)) :
    ContDiff ℝ ∞ (fun x : R2 ↦ χ (x 1) * h x) := by
  have hc1 : Continuous (fun x : R2 ↦ x 1) :=
    (contDiff_piLp_apply (p := 2) (𝕜 := ℝ) (n := ∞)).continuous
  have hχ1 : ContDiff ℝ ∞ (fun x : R2 ↦ χ (x 1)) := (s_for_2_auxm_coord χ hχ).1
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : -r₀ < x 1
  · have hopen : IsOpen (halfPlane r₀) := isOpen_lt continuous_const hc1
    exact hχ1.contDiffAt.mul (hh.contDiffAt (hopen.mem_nhds hx))
  · have hV : IsOpen {y : R2 | y 1 < -(3 * r₀ / 4)} := isOpen_lt hc1 continuous_const
    have hxV : x ∈ {y : R2 | y 1 < -(3 * r₀ / 4)} := by grind
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hV.mem_nhds hxV) (fun y hy ↦ ?_))
    show χ (y 1) * h y = 0
    rw [hχ0 _ (le_of_lt hy), zero_mul]

/-- The moment condition: for every velocity law with `KaxiFacts` and every ring design, the
vorticity residual `resOm` has integral zero at every time. The stretching term `-(v_r / r) ω` is
what makes the transport term a divergence. -/
theorem resOm_moment {r₀ : ℝ} {K : (R2 → ℝ) → (R2 → R2)} (hK : KaxiFacts r₀ K)
    (D : RingDesignOutput r₀ K) : ∀ t ∈ Ico 0 D.T, ∫ x, resOm r₀ K D.Gam D.om t x = 0 := by
  intro t ht
  have hr₀ : 0 < r₀ := D.r₀_pos
  have hR₀r : D.R₀ < r₀ := by linarith [D.R₀_lt, D.R₀_pos]
  obtain ⟨χ, hχs, hχ0, hχ1⟩ := s_for_2_auxm_cut r₀ hr₀
  have hωs : ContDiff ℝ ∞ (D.om t) :=
    BoussinesqBlowup.contDiff_time_slice (g := D.om) D.smooth_om ht
  have hωc : HasCompactSupport (D.om t) :=
    (isCompact_closedBall (0 : R2) D.R₀).of_isClosed_subset (isClosed_tsupport _) (D.supp_om t ht)
  have hΓs : ContDiff ℝ ∞ (D.Gam t) :=
    BoussinesqBlowup.contDiff_time_slice (g := D.Gam) D.smooth_Gam ht
  have hΓc : HasCompactSupport (D.Gam t) :=
    (isCompact_closedBall (0 : R2) D.R₀).of_isClosed_subset (isClosed_tsupport _) (D.supp_Gam t ht)
  have hadm : AdmSrc r₀ (D.om t) := admSrc_of_supportedIn hR₀r _ ⟨hωs, hωc, D.supp_om t ht⟩
  have hvs : ContDiffOn ℝ ∞ (K (D.om t)) (halfPlane r₀) := hK.smooth _ hadm
  have hc1 : Continuous (fun x : R2 ↦ x 1) :=
    (contDiff_piLp_apply (p := 2) (𝕜 := ℝ) (n := ∞)).continuous
  have hUo : IsOpen {y : R2 | -(r₀ / 2) < y 1} := isOpen_lt continuous_const hc1
  have hBU : ∀ y ∈ closedBall (0 : R2) D.R₀, y ∈ {y : R2 | -(r₀ / 2) < y 1} := by
    intro y hy
    change -(r₀ / 2) < y 1
    linarith [s_for_2_auxm_ge D.R₀ y hy, D.R₀_lt]
  have hBH : ∀ y ∈ closedBall (0 : R2) D.R₀, y ∈ halfPlane r₀ := by
    intro y hy
    change -r₀ < y 1
    linarith [s_for_2_auxm_ge D.R₀ y hy, D.R₀_lt]
  have hχB : ∀ y ∈ closedBall (0 : R2) D.R₀, χ (y 1) = 1 := fun y hy ↦ hχ1 _ (le_of_lt (hBU y hy))
  have hws : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x : R2 ↦ χ (x 1) * K (D.om t) x i) := fun i ↦
    s_for_2_auxm_glue r₀ hr₀ χ hχs hχ0 (fun x ↦ K (D.om t) x i)
      ((contDiff_piLp_apply (p := 2) (𝕜 := ℝ) (n := ∞) (i := i)).comp_contDiffOn hvs)
  have hwU : ∀ i : Fin 2, ∀ x ∈ closedBall (0 : R2) D.R₀,
      pd i (fun y : R2 ↦ χ (y 1) * K (D.om t) y i) x = pd i (fun y ↦ K (D.om t) y i) x := by
    intro i x hx
    unfold pd
    rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hUo.mem_nhds (hBU x hx))
      (fun y hy ↦ by
        rw [hχ1 _ (le_of_lt hy), one_mul]))]
  have hB : ∀ x, advect (K (D.om t)) (D.om t) x =
      pd 0 (D.om t) x * (χ (x 1) * K (D.om t) x 0) +
        pd 1 (D.om t) x * (χ (x 1) * K (D.om t) x 1) := by
    intro x
    by_cases hx : x ∈ closedBall (0 : R2) D.R₀
    · simp only [advect, hχB x hx, one_mul]; ring
    · have hx' : x ∉ tsupport (D.om t) := fun h ↦ hx (D.supp_om t ht h)
      simp [advect, lerayQ_ker_auxPdZero _ x hx']
  have hC : ∀ x, (K (D.om t) x 1 / rr r₀ x) * D.om t x =
      -((pd 0 (fun y : R2 ↦ χ (y 1) * K (D.om t) y 0) x +
        pd 1 (fun y : R2 ↦ χ (y 1) * K (D.om t) y 1) x) *
        D.om t x) := by
    intro x
    by_cases hx : x ∈ closedBall (0 : R2) D.R₀
    · rw [hwU 0 x hx, hwU 1 x hx]
      have hdiv := KaxiFacts.div_eq hK _ hadm x (hBH x hx)
      unfold div2 at hdiv
      rw [hdiv]
      ring
    · have hx' : x ∉ tsupport (D.om t) := fun h ↦ hx (D.supp_om t ht h)
      rw [image_eq_zero_of_notMem_tsupport hx']
      ring
  have hgs : ContDiff ℝ ∞ (fun s : ℝ ↦ χ s * (r₀ + s)⁻¹ ^ 3) := by
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs : r₀ + s = 0
    · have hV : IsOpen (Iio (-(3 * r₀ / 4))) := isOpen_Iio
      have hsV : s ∈ Iio (-(3 * r₀ / 4)) := by change s < -(3 * r₀ / 4); linarith
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hV.mem_nhds hsV) (fun y hy ↦ ?_))
      show χ y * (r₀ + y)⁻¹ ^ 3 = 0
      rw [hχ0 _ (le_of_lt hy), zero_mul]
    · exact hχs.contDiffAt.mul (((contDiffAt_const.add contDiffAt_id).inv hs).pow 3)
  obtain ⟨hψs, hψd⟩ := s_for_2_auxm_coord _ hgs
  have hE : ∀ x, (rr r₀ x)⁻¹ ^ 3 * pd 0 (fun y ↦ (D.Gam t y) ^ 2) x =
      pd 0 (fun y ↦ (D.Gam t y) ^ 2) x * (χ (x 1) * (r₀ + x 1)⁻¹ ^ 3) := by
    intro x
    by_cases hx : x ∈ closedBall (0 : R2) D.R₀
    · rw [hχB x hx, one_mul, mul_comm]; rfl
    · have hsub : tsupport (fun y ↦ (D.Gam t y) ^ 2) ⊆ tsupport (D.Gam t) := by
        rw [show (fun y ↦ (D.Gam t y) ^ 2) = fun y ↦ D.Gam t y * D.Gam t y from funext fun y ↦ sq _]
        exact tsupport_mul_subset_left
      have hx' : x ∉ tsupport (fun y ↦ (D.Gam t y) ^ 2) := fun h ↦ hx (D.supp_Gam t ht (hsub h))
      rw [lerayQ_ker_auxPdZero _ x hx' 0]
      ring
  have hτ0 : 0 < (t + D.T) / 2 := by linarith [ht.1, ht.2]
  have hτT : (t + D.T) / 2 < D.T := by linarith [ht.2]
  have htτ : t < (t + D.T) / 2 := by linarith [ht.2]
  have htI : t ∈ Icc 0 ((t + D.T) / 2) := ⟨ht.1, htτ.le⟩
  have hj : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ D.om z.1 z.2) (Icc 0 ((t + D.T) / 2) ×ˢ univ) :=
    D.smooth_om.mono (Set.prod_mono (Icc_subset_Ico_right hτT) le_rfl)
  have hρ : ∀ s ∈ Icc 0 ((t + D.T) / 2), ∀ x : R2, D.R₀ + 1 ≤ ‖x‖ → D.om s x = 0 := by
    intro s hs x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h := D.supp_om s ⟨hs.1, lt_of_le_of_lt hs.2 hτT⟩ hmem
    rw [mem_closedBall, dist_zero_right] at h
    linarith
  obtain ⟨hA1s, hA1z⟩ := Kit.paramLinearOp_contDiffOn_aux_Fj 0 _ (D.R₀ + 1) hτ0 D.om hj hρ 1
  have hint := (Kit.integral_iteratedDerivWithin_comm 0 _ (D.R₀ + 1) hτ0 D.om hj hρ).2 1 t htI
  have hA : ∀ x, pdt D.om t x =
      iteratedDerivWithin 1 (fun s ↦ D.om s x) (Icc 0 ((t + D.T) / 2)) t := by
    intro x
    rw [iteratedDerivWithin_one]
    unfold pdt
    apply derivWithin_congr_set
    filter_upwards [isOpen_Iio.mem_nhds htτ] with s hs
    simp only [mem_Ici, mem_Icc]
    exact ⟨fun h ↦ ⟨h, le_of_lt hs⟩, fun h ↦ h.1⟩
  have hAs : ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin 1 (fun s ↦ D.om s x) (Icc 0 ((t + D.T) / 2)) t) :=
    Kit.paramLinearOp_contDiffOn_aux_slice 0 _
      (fun t' y ↦ iteratedDerivWithin 1 (fun s ↦ D.om s y) (Icc 0 ((t + D.T) / 2)) t') hA1s t htI
  have hAc : HasCompactSupport (fun x ↦
      iteratedDerivWithin 1 (fun s ↦ D.om s x) (Icc 0 ((t + D.T) / 2)) t) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R2) (D.R₀ + 1))
        (fun x hx ↦ hA1z t htI x ?_)
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le
  have hIA : ∫ x, iteratedDerivWithin 1 (fun s ↦ D.om s x) (Icc 0 ((t + D.T) / 2)) t = 0 := by
    rw [← hint]
    rw [iteratedDerivWithin_congr (f := fun s ↦ ∫ x, D.om s x) (g := fun _ ↦ (0 : ℝ))
      (fun s hs ↦ D.moment s ⟨And.left hs, lt_of_le_of_lt (And.right hs) hτT⟩) htI]
    simp
  have hiA : Integrable (fun x ↦
      iteratedDerivWithin 1 (fun s ↦ D.om s x) (Icc 0 ((t + D.T) / 2)) t) :=
    hAs.continuous.integrable_of_hasCompactSupport hAc
  have hiB : ∀ i : Fin 2, Integrable (fun x ↦
      pd i (D.om t) x * (χ (x 1) * K (D.om t) x i)) := fun i ↦
    ((contDiff_top_partialDeriv (i := i) hωs).continuous.mul
      (hws i).continuous).integrable_of_hasCompactSupport
      ((HasCompactSupport.partialDeriv hωc i).mul_right)
  have hiC : Integrable (fun x ↦
      -((pd 0 (fun y : R2 ↦ χ (y 1) * K (D.om t) y 0) x +
        pd 1 (fun y : R2 ↦ χ (y 1) * K (D.om t) y 1) x) *
        D.om t x)) :=
    ((((contDiff_top_partialDeriv (i := 0) (hws 0)).continuous.add
      (contDiff_top_partialDeriv (i := 1) (hws 1)).continuous).mul
        hωs.continuous).integrable_of_hasCompactSupport
      hωc.mul_left).neg
  have hΓ2s : ContDiff ℝ ∞ (fun y ↦ (D.Gam t y) ^ 2) := hΓs.pow 2
  have hΓ2c : HasCompactSupport (fun y ↦ (D.Gam t y) ^ 2) := by
    rw [show (fun y ↦ (D.Gam t y) ^ 2) = fun y ↦ D.Gam t y * D.Gam t y from funext fun y ↦ sq _]
    exact hΓc.mul_right
  have hiE : Integrable (fun x ↦ pd 0 (fun y ↦ (D.Gam t y) ^ 2) x * (χ (x 1) * (r₀ + x 1)⁻¹ ^ 3)) :=
    ((contDiff_top_partialDeriv (i := 0) hΓ2s).continuous.mul
      hψs.continuous).integrable_of_hasCompactSupport
      ((HasCompactSupport.partialDeriv hΓ2c 0).mul_right)
  have hIB : ∀ i : Fin 2, ∫ x, pd i (D.om t) x * (χ (x 1) * K (D.om t) x i) =
      -∫ x, D.om t x * pd i (fun y : R2 ↦ χ (y 1) * K (D.om t) y i) x := by
    intro i
    rw [lerayQ_ker_auxIBP (D.om t) _ hωs hωc (hws i) i, neg_neg]
  have hIE : ∫ x, pd 0 (fun y ↦ (D.Gam t y) ^ 2) x * (χ (x 1) * (r₀ + x 1)⁻¹ ^ 3) = 0 := by
    have h := lerayQ_ker_auxIBP (fun y ↦ (D.Gam t y) ^ 2) _ hΓ2s hΓ2c hψs 0
    simp only [hψd, mul_zero, integral_zero] at h
    linarith
  have hres : (fun x ↦ resOm r₀ K D.Gam D.om t x) = fun x ↦
      iteratedDerivWithin 1 (fun s ↦ D.om s x) (Icc 0 ((t + D.T) / 2)) t +
      (pd 0 (D.om t) x * (χ (x 1) * K (D.om t) x 0) +
        pd 1 (D.om t) x * (χ (x 1) * K (D.om t) x 1)) -
      -((pd 0 (fun y : R2 ↦ χ (y 1) * K (D.om t) y 0) x +
        pd 1 (fun y : R2 ↦ χ (y 1) * K (D.om t) y 1) x) *
        D.om t x) -
      pd 0 (fun y ↦ (D.Gam t y) ^ 2) x * (χ (x 1) * (r₀ + x 1)⁻¹ ^ 3) := by
    funext x
    unfold resOm
    rw [hA x, hB x, hC x, hE x]
  have hiBs : Integrable (fun x ↦
      pd 0 (D.om t) x * (χ (x 1) * K (D.om t) x 0) +
        pd 1 (D.om t) x * (χ (x 1) * K (D.om t) x 1)) :=
    (hiB 0).add (hiB 1)
  have hiAB : Integrable (fun x ↦
      iteratedDerivWithin 1 (fun s ↦ D.om s x) (Icc 0 ((t + D.T) / 2)) t +
      (pd 0 (D.om t) x * (χ (x 1) * K (D.om t) x 0) +
        pd 1 (D.om t) x * (χ (x 1) * K (D.om t) x 1))) :=
    hiA.add hiBs
  have hiABC : Integrable (fun x ↦
      iteratedDerivWithin 1 (fun s ↦ D.om s x) (Icc 0 ((t + D.T) / 2)) t +
      (pd 0 (D.om t) x * (χ (x 1) * K (D.om t) x 0) +
        pd 1 (D.om t) x * (χ (x 1) * K (D.om t) x 1)) -
      -((pd 0 (fun y : R2 ↦ χ (y 1) * K (D.om t) y 0) x +
        pd 1 (fun y : R2 ↦ χ (y 1) * K (D.om t) y 1) x) *
        D.om t x)) :=
    hiAB.sub hiC
  have hi0 : Integrable (fun x ↦ D.om t x * pd 0 (fun y : R2 ↦ χ (y 1) * K (D.om t) y 0) x) :=
    (hωs.continuous.mul
      (contDiff_top_partialDeriv (i := 0) (hws 0)).continuous).integrable_of_hasCompactSupport
      hωc.mul_right
  have hi1 : Integrable (fun x ↦ D.om t x * pd 1 (fun y : R2 ↦ χ (y 1) * K (D.om t) y 1) x) :=
    (hωs.continuous.mul
      (contDiff_top_partialDeriv (i := 1) (hws 1)).continuous).integrable_of_hasCompactSupport
      hωc.mul_right
  have hBC : ∫ x, (pd 0 (D.om t) x * (χ (x 1) * K (D.om t) x 0) +
      pd 1 (D.om t) x * (χ (x 1) * K (D.om t) x 1)) =
      ∫ x, -((pd 0 (fun y : R2 ↦ χ (y 1) * K (D.om t) y 0) x +
        pd 1 (fun y : R2 ↦ χ (y 1) * K (D.om t) y 1) x) * D.om t x) := by
    have hi0n : Integrable (fun x ↦
        -(D.om t x * pd 0 (fun y : R2 ↦ χ (y 1) * K (D.om t) y 0) x)) := hi0.neg
    have hi1n : Integrable (fun x ↦
        -(D.om t x * pd 1 (fun y : R2 ↦ χ (y 1) * K (D.om t) y 1) x)) := hi1.neg
    rw [integral_add (hiB 0) (hiB 1), hIB 0, hIB 1, ← integral_neg, ← integral_neg,
        ← integral_add hi0n hi1n]
    congr 1
    funext x
    ring
  rw [hres, integral_sub hiABC hiE, integral_sub hiAB hiC, integral_add hiA hiBs, hIA, hIE, hBC]
  ring

/-- A function that vanishes near `x` has zero partial derivatives at `x`. -/
private theorem res_support_aux_pd (g : R2 → ℝ) (x : R2)
    (hg : g =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ))) (i : Fin 2) :
    pd i g x = 0 :=
  (hg.partialDeriv i).self_of_nhds.trans (partialDeriv_const 0)
/-- Outside the closed disc that contains its supports, a field vanishes near the point at every
time. -/
private theorem res_support_aux_ev {T R₀ : ℝ} (G : ℝ → R2 → ℝ)
    (hG : ∀ t ∈ Ico 0 T, tsupport (G t) ⊆ closedBall (0 : R2) R₀)
    (x : R2) (hx : x ∉ closedBall (0 : R2) R₀) :
    ∀ τ ∈ Ico 0 T, G τ =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
  intro τ hτ
  have h : x ∉ tsupport (G τ) := fun h ↦ hx (hG τ hτ h)
  rw [notMem_tsupport_iff_eventuallyEq] at h
  exact h
/-- Both residuals `resGam` and `resOm` of a ring design are supported in the core disc of radius
`R₀` at every time. -/
theorem res_support {r₀ : ℝ} {K : (R2 → ℝ) → (R2 → R2)} (D : RingDesignOutput r₀ K) :
    ∀ t ∈ Ico 0 D.T, tsupport (fun y ↦ resGam K D.Gam D.om t y) ⊆ closedBall (0 : R2) D.R₀ ∧
      tsupport (fun y ↦ resOm r₀ K D.Gam D.om t y) ⊆ closedBall (0 : R2) D.R₀ := by
  intro t ht
  have hzero : ∀ x : R2, x ∉ closedBall (0 : R2) D.R₀ →
      resGam K D.Gam D.om t x = 0 ∧ resOm r₀ K D.Gam D.om t x = 0 := by
    intro x hx
    have hG := res_support_aux_ev D.Gam D.supp_Gam x hx
    have hO := res_support_aux_ev D.om D.supp_om x hx
    have hGt : ∀ τ ∈ Ico 0 D.T, D.Gam τ x = 0 := fun τ hτ ↦ (hG τ hτ).self_of_nhds
    have hOt : ∀ τ ∈ Ico 0 D.T, D.om τ x = 0 := fun τ hτ ↦ (hO τ hτ).self_of_nhds
    have h1 : pdt D.Gam t x = 0 := pdt_eq_zero_of_forall_mem_Ico D.Gam D.T t ht x hGt
    have h2 : pdt D.om t x = 0 := pdt_eq_zero_of_forall_mem_Ico D.om D.T t ht x hOt
    have h3 : ∀ i, pd i (D.Gam t) x = 0 := res_support_aux_pd (D.Gam t) x (hG t ht)
    have h4 : ∀ i, pd i (D.om t) x = 0 := res_support_aux_pd (D.om t) x (hO t ht)
    have hsq : (fun y ↦ (D.Gam t y) ^ 2) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hG t ht] with y hy
      rw [hy]; ring
    have h5 : pd 0 (fun y ↦ (D.Gam t y) ^ 2) x = 0 := res_support_aux_pd _ x hsq 0
    refine ⟨?_, ?_⟩
    · unfold resGam advect
      rw [h1, h3 0, h3 1]; ring
    · unfold resOm advect
      rw [h2, h4 0, h4 1, hOt t ht, h5]; ring
  refine ⟨closure_minimal (fun x hx ↦ ?_) isClosed_closedBall,
    closure_minimal (fun x hx ↦ ?_) isClosed_closedBall⟩
  · by_contra hxB
    exact hx (hzero x hxB).1
  · by_contra hxB
    exact hx (hzero x hxB).2

/-- The components of the standard basis vector `e3 i` of `R^3`. -/
private theorem s_for_4_aux_e3 (i k : Fin 3) : e3 i k = if k = i then 1 else 0 := by
  simp [e3]

/-- A vanishing curl gives the three symmetry relations between the partial derivatives. -/
private theorem s_for_4_aux_curl (u : R3 → R3) (x : R3) (h : curl3 u x = 0) :
    pd3 1 (fun y ↦ (u y) 2) x = pd3 2 (fun y ↦ (u y) 1) x ∧
    pd3 2 (fun y ↦ (u y) 0) x = pd3 0 (fun y ↦ (u y) 2) x ∧
    pd3 0 (fun y ↦ (u y) 1) x = pd3 1 (fun y ↦ (u y) 0) x := by
  unfold curl3 at h
  have h0 := congrArg (fun w : R3 ↦ w 0) h
  have h1 := congrArg (fun w : R3 ↦ w 1) h
  have h2 := congrArg (fun w : R3 ↦ w 2) h
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul, s_for_4_aux_e3] at h0 h1 h2
  simp (decide := true) only [ite_true, ite_false, mul_one,
      mul_zero, add_zero, zero_add] at h0 h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Poincaré lemma in `R^3`: a smooth curl-free field `v` is the gradient of
`x ↦ ∫₀¹ ⟨x, v(t x)⟩ dt`. -/
private theorem s_for_4_aux_grad (v : R3 → R3) (hv : ContDiff ℝ ∞ v)
    (hcurl : ∀ x, curl3 v x = 0) :
    ∀ x, ∀ i : Fin 3, pd3 i (fun y ↦ ∫ t in (0 : ℝ)..1, inner ℝ y (v (t • y))) x = v x i := by
  intro x i
  have hp : (fun y ↦ ∫ t in (0 : ℝ)..1, inner ℝ y (v (t • y))) =
      IncompressibleFlow.normalizedPressure 0 (fun _ ↦ v) 0 := by
    funext y
    rw [IncompressibleFlow.normalizedPressure, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc]
    simp [AffineMap.lineMap_apply_module, real_inner_comm]
  have hcomm : ∀ y (j k : Fin 3), pd3 j (fun z ↦ v z k) y = pd3 k (fun z ↦ v z j) y := by
    intro y j k
    obtain ⟨h12, h20, h01⟩ := s_for_4_aux_curl v y (hcurl y)
    fin_cases j <;> fin_cases k <;> first | rfl | assumption | exact .symm ‹_›
  have hg := IncompressibleFlow.hasGradientAt_normalizedPressure (g := fun _ ↦ v) convex_univ
    isOpen_univ (mem_univ 0) 0 (hv.differentiable (by simp)).differentiableOn
    (fun y _ ↦ EuclideanSpace.inner_fderiv_apply_comm_of_partialDeriv_comm v y
      (hv.differentiable (by simp) y) (hcomm y)) (mem_univ x)
  unfold pd3
  rw [hp, hg.hasFDerivAt.fderiv]
  simp [e3, EuclideanSpace.inner_single_right]

/-- Poincaré lemma with a time parameter: a field smooth in `(t, x)` on `S × R^3`, curl-free at each
time, is the spatial gradient of a potential `p` smooth in `(t, x)`. -/
theorem gradient_of_curl_free3_param (S : Set ℝ) (hS : Convex ℝ S) (hSo : (interior S).Nonempty)
    (E : ℝ → R3 → R3) (hE : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ E z.1 z.2) (S ×ˢ univ))
    (hcurl : ∀ t ∈ S, ∀ x, curl3 (E t) x = 0) :
    ∃ p : ℝ → R3 → ℝ, ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ p z.1 z.2) (S ×ˢ univ) ∧
      ∀ t ∈ S, ∀ x, ∀ i : Fin 3, pd3 i (p t) x = E t x i := by
  refine ⟨fun t x ↦ ∫ s in (0 : ℝ)..1, inner ℝ x (E t (s • x)), ?_, ?_⟩
  · rintro ⟨t0, x0⟩ ⟨ht0, -⟩
    obtain ⟨c, d, hcd, ht0J, hJS, hJn⟩ :=
      Kit.gradient_of_curl_free_param_aux_interval S hS hSo t0 ht0
    have hsm := Kit.gradient_of_curl_free_param_aux_smooth c d hcd E
      (hE.mono (Set.prod_mono hJS subset_rfl))
    have hw := hsm (t0, x0) ⟨ht0J, mem_univ _⟩
    refine hw.mono_of_mem_nhdsWithin ?_
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact Filter.prod_mem_prod hJn univ_mem
  · intro t ht x i
    have hw : ContDiff ℝ ∞ (E t) := by
      have h := hE.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x (_ : x ∈ (univ : Set R3)) ↦ show ((t, x) : ℝ × R3) ∈ S ×ˢ univ from ⟨ht, mem_univ x⟩)
      exact contDiffOn_univ.1 h
    exact s_for_4_aux_grad (E t) hw (hcurl t ht) x i

end Ring3D
end EulerBlowup
