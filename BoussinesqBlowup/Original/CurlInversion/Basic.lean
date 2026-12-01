/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.MeasureTheory.Measure.Haar.Unique


import BoussinesqBlowup.Original.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Set.Finite.List
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import BoussinesqBlowup.Original.CurlInversion.Basic.Construction
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Lemma 0.2: inverting the curl with compact support

Lemma 0.2 of the manuscript gives a linear operator `Rec` that sends a smooth even function `F` of
mean zero supported in the disc of radius `R` (`EvenMeanZeroData`) to a smooth odd field supported
in the disc of radius `2R` whose curl is `F`, gaining one derivative in every Hölder norm `C^{k,α}`
and bounded in `C^0` (`exists_odd_curl_inverse`). It turns the vorticity residual of the
construction into the velocity force, and the linearity is what lets it commute with time
derivatives in Lemma 7.51.

The chain rule for the reflection `y ↦ g (-y)` (`pd_comp_neg`) also gives the parity of partial
derivatives: those of an odd function are even and those of an even function are odd
(`pd_neg_of_odd`, `pd_neg_of_even`).

## How it works

We invert the curl through the divergence, since the quarter turn of a field with divergence `F`
has curl `F` (`curl_Jrot_eq_div`). The gradient of the Newton potential of `F` has divergence `F`
but need not have compact support, so we multiply it by a cutoff `χ` equal to one near the support
of `F`. The defect `cutoffError` that the cutoff leaves in the divergence is supported in an
annulus and has integral zero because `F` has mean zero, and a Bogovskii operator on the annulus
removes it. The corrected field is `recOp`, and `forceRec` is the odd part of its quarter turn,
which still has curl `F` because `F` is even. Every step is linear in `F`. The definitions and the
steps on divergence and support (steps 1 to 3) are in
`BoussinesqBlowup.CurlInversion.Basic.Construction`. The Hölder gain of step 4
(`cHolderNorm_recOp_le`) comes from the calculus of `C^j` and `C^{m,γ}` norms on sets and the
`C^0` bound on the Bogovskii correction (`cnorm_zero_bogovskii_cutoffError_le`). The analytic
inputs enter as the hypotheses `PotentialTheoryR2` and `BogovskiiAnnulusR2`.

## References

* M. E. Bogovskii, *Solution of the first boundary value problem for the equation of continuity of
  an incompressible medium*, Dokl. Akad. Nauk SSSR 248 (1979), no. 5, 1037–1040 (Russian),
  [Math-Net.Ru](https://www.mathnet.ru/eng/dan43056); English translation in Sov. Math. Dokl. 20
  (1979), 1094–1098. The origin of the operator that `BogovskiiAnnulusR2` provides on every
  annulus.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace CurlInversion

open PDE

/-- A partial derivative is additive, subtractive and homogeneous on differentiable functions. -/
private theorem pd_add_sub_smul {f g : R2 → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (i : Fin 2) :
    pd i (f + g) = pd i f + pd i g ∧ pd i (f - g) = pd i f - pd i g ∧
    ∀ c : ℝ, pd i (c • f) = c • pd i f :=
  ⟨hf.partialDeriv_add hg i, hf.partialDeriv_sub hg i, fun c ↦ funext fun _ ↦
    partialDeriv_const_smul c⟩

/-- Every iterated partial derivative is additive, subtractive and homogeneous on smooth
functions. -/
theorem iteratedPartialDeriv_add_sub_smul {f g : R2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    ∀ w : List (Fin 2), iteratedPartialDeriv w (f + g) = iteratedPartialDeriv w f +
      iteratedPartialDeriv w g ∧
      iteratedPartialDeriv w (f - g) = iteratedPartialDeriv w f - iteratedPartialDeriv w g ∧
      ∀ c : ℝ, iteratedPartialDeriv w (c • f) = c • iteratedPartialDeriv w f := fun w ↦ by
  exact ⟨iteratedPartialDeriv_add_of_contDiff w (contDiff_infty.1 hf _) (contDiff_infty.1 hg _),
    iteratedPartialDeriv_sub_of_contDiff w (contDiff_infty.1 hf _) (contDiff_infty.1 hg _),
    fun c ↦ iteratedPartialDeriv_const_smul c w f⟩

/-- The `C^j` norm on `S` is at most `r` when every derivative of order at most `j` is bounded by
`r` on `S`. -/
theorem cnormOn_le_of_forall_le {S : Set R2} {j : ℕ} {g : R2 → ℝ} {r : ℝ≥0∞}
    (h : ∀ w : List (Fin 2), w.length ≤ j → ∀ x ∈ S, (‖iteratedPartialDeriv w g x‖₊ : ℝ≥0∞) ≤ r) :
    Analysis.cnormOn S j g ≤ r := by
  unfold Analysis.cnormOn
  exact iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun x ↦ iSup_le fun hx ↦ h w hw x hx

/-- Each derivative of order at most `j` at a point of `S` is bounded by the `C^j` norm on `S`. -/
theorem iteratedPartialDeriv_le_cnormOn {S : Set R2} {j : ℕ} {g : R2 → ℝ} (w : List (Fin 2))
    (hw : w.length ≤ j) (x : R2) (hx : x ∈ S) : (‖iteratedPartialDeriv w g x‖₊ : ℝ≥0∞) ≤
      Analysis.cnormOn S j g := by
  unfold Analysis.cnormOn
  exact le_iSup_of_le w (le_iSup_of_le hw (le_iSup_of_le x (le_iSup_of_le hx le_rfl)))

/-- The Hölder seminorm on `S` is at most `r` when every difference quotient
`|g x - g y| / |x - y|^γ` on `S` is. -/
private theorem holderSeminormOn_le_of_forall_le {S : Set R2} {γ : ℝ} {g : R2 → ℝ} {r : ℝ≥0∞}
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (‖g x - g y‖₊ : ℝ≥0∞) / ENNReal.ofReal (‖x - y‖ ^ γ) ≤ r) :
    holderSeminormOn S γ g ≤ r := by
  unfold holderSeminormOn
  exact iSup_le fun x ↦ iSup_le fun hx ↦ iSup_le fun y ↦ iSup_le fun hy ↦ iSup_le fun hxy ↦
      h x hx y hy hxy

/-- Every difference quotient `|g x - g y| / |x - y|^γ` on `S` is bounded by the Hölder seminorm on
`S`. -/
private theorem nnnorm_sub_div_le_holderSeminormOn {S : Set R2} {γ : ℝ} {g : R2 → ℝ} (x : R2)
    (hx : x ∈ S) (y : R2)
    (hy : y ∈ S) (hxy : x ≠ y) :
    (‖g x - g y‖₊ : ℝ≥0∞) / ENNReal.ofReal (‖x - y‖ ^ γ) ≤ holderSeminormOn S γ g := by
  unfold holderSeminormOn
  exact le_iSup_of_le x (le_iSup_of_le hx
      (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le hxy le_rfl))))

/-- Triangle inequality for the `C^j` norm on `S`, for differences and sums of smooth functions. -/
theorem cnormOn_sub_add_le {S : Set R2} {j : ℕ} {f g : R2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : Analysis.cnormOn S j (f - g) ≤ Analysis.cnormOn S j f +
      Analysis.cnormOn S j g ∧
      Analysis.cnormOn S j (f + g) ≤ Analysis.cnormOn S j f + Analysis.cnormOn S j g := by
  constructor
  · refine cnormOn_le_of_forall_le fun w hw x hx ↦ ?_
    rw [(iteratedPartialDeriv_add_sub_smul hf hg w).2.1, Pi.sub_apply]
    calc (‖iteratedPartialDeriv w f x - iteratedPartialDeriv w g x‖₊ : ℝ≥0∞)
        ≤ (‖iteratedPartialDeriv w f x‖₊ : ℝ≥0∞) + (‖iteratedPartialDeriv w g x‖₊ : ℝ≥0∞) := by
          rw [← ENNReal.coe_add]; exact ENNReal.coe_le_coe.mpr (nnNorm_sub_le _ _)
      _ ≤ _ := add_le_add (iteratedPartialDeriv_le_cnormOn w hw x hx)
          (iteratedPartialDeriv_le_cnormOn w hw x hx)
  · refine cnormOn_le_of_forall_le fun w hw x hx ↦ ?_
    rw [(iteratedPartialDeriv_add_sub_smul hf hg w).1, Pi.add_apply]
    calc (‖iteratedPartialDeriv w f x + iteratedPartialDeriv w g x‖₊ : ℝ≥0∞)
        ≤ (‖iteratedPartialDeriv w f x‖₊ : ℝ≥0∞) + (‖iteratedPartialDeriv w g x‖₊ : ℝ≥0∞) := by
          rw [← ENNReal.coe_add]; exact ENNReal.coe_le_coe.mpr (nnNorm_add_le _ _)
      _ ≤ _ := add_le_add (iteratedPartialDeriv_le_cnormOn w hw x hx)
          (iteratedPartialDeriv_le_cnormOn w hw x hx)

/-- Triangle inequality for the Hölder seminorm on `S`, for differences and sums. -/
private theorem holderSeminormOn_sub_add_le {S : Set R2} {γ : ℝ} (f g : R2 → ℝ) :
    holderSeminormOn S γ (f - g) ≤ holderSeminormOn S γ f + holderSeminormOn S γ g ∧
    holderSeminormOn S γ (f + g) ≤ holderSeminormOn S γ f + holderSeminormOn S γ g := by
  constructor
  · refine holderSeminormOn_le_of_forall_le fun x hx y hy hxy ↦ ?_
    simp only [Pi.sub_apply]
    calc (‖f x - g x - (f y - g y)‖₊ : ℝ≥0∞) / ENNReal.ofReal (‖x - y‖ ^ γ)
        ≤ ((‖f x - f y‖₊ : ℝ≥0∞) + (‖g x - g y‖₊ : ℝ≥0∞)) / ENNReal.ofReal (‖x - y‖ ^ γ) := by
          apply ENNReal.div_le_div_right
          rw [← ENNReal.coe_add]; apply ENNReal.coe_le_coe.mpr
          rw [show f x - g x - (f y - g y) = (f x - f y) - (g x - g y) by ring];
              exact nnNorm_sub_le _ _
      _ = _ := ENNReal.add_div
      _ ≤ _ := add_le_add (nnnorm_sub_div_le_holderSeminormOn x hx y hy hxy)
          (nnnorm_sub_div_le_holderSeminormOn x hx y hy hxy)
  · refine holderSeminormOn_le_of_forall_le fun x hx y hy hxy ↦ ?_
    simp only [Pi.add_apply]
    calc (‖f x + g x - (f y + g y)‖₊ : ℝ≥0∞) / ENNReal.ofReal (‖x - y‖ ^ γ)
        ≤ ((‖f x - f y‖₊ : ℝ≥0∞) + (‖g x - g y‖₊ : ℝ≥0∞)) / ENNReal.ofReal (‖x - y‖ ^ γ) := by
          apply ENNReal.div_le_div_right
          rw [← ENNReal.coe_add]; apply ENNReal.coe_le_coe.mpr
          rw [show f x + g x - (f y + g y) = (f x - f y) + (g x - g y) by ring];
              exact nnNorm_add_le _ _
      _ = _ := ENNReal.add_div
      _ ≤ _ := add_le_add (nnnorm_sub_div_le_holderSeminormOn x hx y hy hxy)
          (nnnorm_sub_div_le_holderSeminormOn x hx y hy hxy)

/-- Triangle inequality for the `C^{m,γ}` norm on `S`, for differences and sums of smooth
functions. -/
private theorem cHolderNormOn_sub_add_le {S : Set R2} {m : ℕ} {γ : ℝ} {f g : R2 → ℝ}
    (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : cHolderNormOn S m γ (f - g) ≤ cHolderNormOn S m γ f +
      cHolderNormOn S m γ g ∧
      cHolderNormOn S m γ (f + g) ≤ cHolderNormOn S m γ f + cHolderNormOn S m γ g := by
  unfold cHolderNormOn
  obtain ⟨c1, c2⟩ := cnormOn_sub_add_le (S := S) (j := m) hf hg
  constructor
  · have hs : (⨆ (w : List (Fin 2)) (_ : w.length = m),
        holderSeminormOn S γ (iteratedPartialDeriv w (f - g)))
        ≤ (⨆ (w : List (Fin 2)) (_ : w.length = m), holderSeminormOn S γ (iteratedPartialDeriv w f))
          + (⨆ (w : List (Fin 2)) (_ : w.length = m),
            holderSeminormOn S γ (iteratedPartialDeriv w g)) := by
      refine iSup_le fun w ↦ iSup_le fun hw ↦ ?_
      rw [(iteratedPartialDeriv_add_sub_smul hf hg w).2.1]
      refine (holderSeminormOn_sub_add_le _ _).1.trans (add_le_add ?_ ?_)
      · exact le_iSup_of_le w (le_iSup_of_le hw le_rfl)
      · exact le_iSup_of_le w (le_iSup_of_le hw le_rfl)
    calc _ ≤ (Analysis.cnormOn S m f + Analysis.cnormOn S m g) +
          ((⨆ (w : List (Fin 2)) (_ : w.length = m),
          holderSeminormOn S γ (iteratedPartialDeriv w f)) +
            (⨆ (w : List (Fin 2)) (_ : w.length = m),
          holderSeminormOn S γ (iteratedPartialDeriv w g))) := add_le_add c1 hs
      _ = _ := by ring
  · have hs : (⨆ (w : List (Fin 2)) (_ : w.length = m),
        holderSeminormOn S γ (iteratedPartialDeriv w (f + g)))
        ≤ (⨆ (w : List (Fin 2)) (_ : w.length = m), holderSeminormOn S γ (iteratedPartialDeriv w f))
          + (⨆ (w : List (Fin 2)) (_ : w.length = m),
            holderSeminormOn S γ (iteratedPartialDeriv w g)) := by
      refine iSup_le fun w ↦ iSup_le fun hw ↦ ?_
      rw [(iteratedPartialDeriv_add_sub_smul hf hg w).1]
      refine (holderSeminormOn_sub_add_le _ _).2.trans (add_le_add ?_ ?_)
      · exact le_iSup_of_le w (le_iSup_of_le hw le_rfl)
      · exact le_iSup_of_le w (le_iSup_of_le hw le_rfl)
    calc _ ≤ (Analysis.cnormOn S m f + Analysis.cnormOn S m g) +
          ((⨆ (w : List (Fin 2)) (_ : w.length = m),
          holderSeminormOn S γ (iteratedPartialDeriv w f)) +
            (⨆ (w : List (Fin 2)) (_ : w.length = m),
          holderSeminormOn S γ (iteratedPartialDeriv w g))) := add_le_add c2 hs
      _ = _ := by ring

/-- The `C^0` norm on `S` is at most the `C^m` norm, which is at most the `C^{m,γ}` norm, and it
bounds `|g|` at every point of `S`. -/
private theorem nnnorm_le_cnormOn_zero_le_cnormOn_le_cHolderNormOn (S : Set R2) (m : ℕ) (γ : ℝ)
    (g : R2 → ℝ) :
    Analysis.cnormOn S 0 g ≤ Analysis.cnormOn S m g ∧ Analysis.cnormOn S m g ≤
      cHolderNormOn S m γ g ∧
    ∀ x ∈ S, (‖g x‖₊ : ℝ≥0∞) ≤ Analysis.cnormOn S 0 g := by
  refine ⟨?_, ?_, fun x hx ↦ ?_⟩
  · exact cnormOn_le_of_forall_le fun w hw x hx ↦
        iteratedPartialDeriv_le_cnormOn w (hw.trans (Nat.zero_le _)) x hx
  · unfold cHolderNormOn; exact le_self_add
  · exact iteratedPartialDeriv_le_cnormOn (g := g) [] (le_rfl) x hx

/-- The `H^n` norm of a component of a smooth vector field is at most the `H^n` norm of the
field. -/
private theorem sobolevNorm_component_le {f : R2 → R2} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (i : Fin 2) :
    sobolevNorm n (fun x ↦ f x i) ≤ sobolevNorm n f := by
  unfold sobolevNorm
  refine Finset.sum_le_sum fun j _ ↦ ?_
  unfold sobolevSeminorm
  have e : (fun x ↦ f x i) = (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) ∘ f := by rfl
  refine eLpNorm_mono ?_ fun x ↦ ?_
  · rw [e]
    exact (((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp hf).continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).aestronglyMeasurable
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_left _ hf.contDiffAt (by exact_mod_cast le_top)]
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
  rw [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  calc ‖(EuclideanSpace.proj i : R2 →L[ℝ] ℝ) (iteratedFDeriv ℝ j f x v)‖
      = |iteratedFDeriv ℝ j f x v i| := by simp [Real.norm_eq_abs]
    _ ≤ ‖iteratedFDeriv ℝ j f x v‖ := abs_apply_le_norm _ _
    _ ≤ ‖iteratedFDeriv ℝ j f x‖ * ∏ k, ‖v k‖ := ContinuousMultilinearMap.le_opNorm _ _

/-- Each component of a smooth field with compact support is smooth with compact support. -/
private theorem contDiff_and_hasCompactSupport_component {Ω : Set R2} {f : R2 → R2}
    (hf : IsSmoothSupportedIn Ω f) (i : Fin 2) :
    ContDiff ℝ ∞ (fun x ↦ f x i) ∧ HasCompactSupport (fun x ↦ f x i) := by
  obtain ⟨h1, h2, -⟩ := hf
  refine ⟨?_, h2.mono fun x hx ↦ ?_⟩
  · have e : (fun x ↦ f x i) = (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) ∘ f := by funext y; simp
    rw [e]; exact (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp h1
  · intro h0
    apply hx
    change f x i = 0
    rw [h0]; rfl

/-- Chain rule for the reflection: the partial derivative of `y ↦ g(-y)` at `x` is minus that of `g`
at `-x`. -/
theorem pd_comp_neg (g : R2 → ℝ) (i : Fin 2) (x : R2) :
    pd i (fun y ↦ g (-y)) x = -pd i g (-x) := by
  unfold pd
  have h1 : fderiv ℝ (fun y ↦ g (-y)) x
      = (fderiv ℝ g (-x)).comp ((ContinuousLinearEquiv.neg ℝ : R2 ≃L[ℝ] R2) : R2 →L[ℝ] R2) :=
    ContinuousLinearEquiv.comp_right_fderiv (iso := (ContinuousLinearEquiv.neg ℝ : R2 ≃L[ℝ] R2))
      (f := g) (x := x)
  rw [h1]
  simp

/-- The partial derivatives of an odd function are even. -/
theorem pd_neg_of_odd {g : R2 → ℝ} (hg : ∀ y, g (-y) = -g y) (i : Fin 2) (x : R2) :
    pd i g (-x) = pd i g x := by
  have h1 := pd_comp_neg g i x
  have h2 : (fun y ↦ g (-y)) = fun y ↦ -g y := funext hg
  have hneg : pd i (fun y ↦ -g y) x = -pd i g x := by
    unfold pd; rw [show (fun y ↦ -g y) = -g from rfl, fderiv_neg]; rfl
  rw [h2, hneg] at h1
  linarith

/-- The partial derivatives of an even function are odd. -/
theorem pd_neg_of_even {g : R2 → ℝ} (hg : ∀ y, g (-y) = g y) (i : Fin 2) (x : R2) :
    pd i g (-x) = -pd i g x := by
  have h1 := pd_comp_neg g i x
  rw [show (fun y ↦ g (-y)) = g from funext hg] at h1
  linarith

/-- The reflection `y ↦ g(-y)` of a smooth function is smooth. -/
private theorem contDiff_comp_neg {g : R2 → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun y ↦ g (-y)) :=
  hg.comp contDiff_neg

/-- An iterated partial derivative of order `n` of `y ↦ g(-y)` is `(-1)^n` times the same derivative
of `g` at `-x`. -/
private theorem iteratedPartialDeriv_comp_neg {g : R2 → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∀ w : List (Fin 2), iteratedPartialDeriv w (fun y ↦ g (-y)) = fun x ↦
      (-1) ^ w.length * iteratedPartialDeriv w g (-x)
  | [] => by funext x; simp [iteratedPartialDeriv_word_pd]
  | i :: w => by
      funext x
      change pd i (iteratedPartialDeriv w (fun y ↦ g (-y))) x =
          (-1) ^ (w.length + 1) * pd i (iteratedPartialDeriv w g) (-x)
      rw [iteratedPartialDeriv_comp_neg hg w]
      set h := iteratedPartialDeriv w g
      have hhd : ContDiff ℝ ∞ h := contDiff_top_iteratedPartialDeriv hg w
      have hrd : Differentiable ℝ (fun y ↦ h (-y)) :=
        (contDiff_comp_neg hhd).differentiable (by simp)
      have e : (fun x ↦ (-1 : ℝ) ^ w.length * h (-x)) =
          ((-1 : ℝ) ^ w.length) • (fun y ↦ h (-y)) := rfl
      rw [e, (pd_add_sub_smul hrd hrd i).2.2, Pi.smul_apply, smul_eq_mul,
          pd_comp_neg]
      ring

/-- Iterated partial derivatives commute with multiplication by a constant. -/
private theorem iteratedPartialDeriv_const_mul {g : R2 → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ)
    (w : List (Fin 2)) :
    iteratedPartialDeriv w (fun x ↦ c * g x) = fun x ↦ c * iteratedPartialDeriv w g x :=
  (iteratedPartialDeriv_add_sub_smul hg hg w).2.2 c

/-- `‖c φ‖_{C^j} ≤ |c| ‖φ‖_{C^j}` for smooth `φ`. -/
theorem cnorm_const_mul_le (j : ℕ) (c : ℝ) (φ : R2 → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    cnorm j (fun x ↦ c * φ x) ≤ ENNReal.ofReal |c| * cnorm j φ := by
  unfold cnorm
  refine cnormOn_le_of_forall_le fun w hw x hx ↦ ?_
  rw [iteratedPartialDeriv_const_mul hφ c w]
  have e : (‖c * iteratedPartialDeriv w φ x‖₊ : ℝ≥0∞) =
      ENNReal.ofReal |c| * (‖iteratedPartialDeriv w φ x‖₊ : ℝ≥0∞) := by
    rw [nnNorm_mul, ENNReal.coe_mul]
    congr 1
    rw [← Real.norm_eq_abs, ofReal_norm, eNorm_eq_nnNorm]
  rw [e]
  exact mul_le_mul_right (iteratedPartialDeriv_le_cnormOn w hw x hx) _

/-- Reflection `x ↦ -x` does not increase the `C^j` norm. -/
private theorem cnorm_comp_neg_le (j : ℕ) (φ : R2 → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    cnorm j (fun x ↦ φ (-x)) ≤ cnorm j φ := by
  unfold cnorm
  refine cnormOn_le_of_forall_le fun w hw x _ ↦ ?_
  rw [iteratedPartialDeriv_comp_neg hφ w]
  have e : (‖(-1 : ℝ) ^ w.length * iteratedPartialDeriv w φ (-x)‖₊ : ℝ≥0∞) =
      (‖iteratedPartialDeriv w φ (-x)‖₊ : ℝ≥0∞) := by
    norm_num
  rw [e]
  exact iteratedPartialDeriv_le_cnormOn w hw (-x) (mem_univ _)

/-- The Hölder seminorm of `c g` is at most `|c|` times that of `g`. -/
private theorem holderSeminormOn_const_mul_le (γ c : ℝ) (g : R2 → ℝ) :
    holderSeminormOn univ γ (fun x ↦ c * g x) ≤ ENNReal.ofReal |c| * holderSeminormOn univ γ g := by
  refine holderSeminormOn_le_of_forall_le fun x hx y hy hxy ↦ ?_
  have e : (‖c * g x - c * g y‖₊ : ℝ≥0∞) = ENNReal.ofReal |c| * (‖g x - g y‖₊ : ℝ≥0∞) := by
    rw [← mul_sub, nnNorm_mul, ENNReal.coe_mul]
    congr 1
    rw [← Real.norm_eq_abs, ofReal_norm, eNorm_eq_nnNorm]
  rw [e, mul_div_assoc]
  exact mul_le_mul_right (nnnorm_sub_div_le_holderSeminormOn x hx y hy hxy) _

/-- The Hölder seminorm of `(-1)^n g(-x)` is at most that of `g`. -/
private theorem holderSeminormOn_neg_one_pow_mul_comp_neg_le (γ : ℝ) (g : R2 → ℝ) (n : ℕ) :
    holderSeminormOn univ γ (fun x ↦ (-1 : ℝ) ^ n * g (-x)) ≤ holderSeminormOn univ γ g := by
  refine holderSeminormOn_le_of_forall_le fun x _ y _ hxy ↦ ?_
  have e : (‖(-1 : ℝ) ^ n * g (-x) - (-1 : ℝ) ^ n * g (-y)‖₊ : ℝ≥0∞) =
      (‖g (-x) - g (-y)‖₊ : ℝ≥0∞) := by
    rw [← mul_sub, nnNorm_mul, nnNorm_pow, nnNorm_neg, nnNorm_one, one_pow, one_mul]
  have e2 : ‖x - y‖ = ‖-x - -y‖ := by rw [← norm_neg]; congr 1; abel
  rw [e, e2]
  exact nnnorm_sub_div_le_holderSeminormOn (-x) (mem_univ _) (-y) (mem_univ _) (fun h ↦
      hxy (neg_injective h))

/-- `‖c φ‖_{C^{m,γ}} ≤ |c| ‖φ‖_{C^{m,γ}}` for smooth `φ`. -/
private theorem cHolderNorm_const_mul_le (m : ℕ) (γ c : ℝ) (φ : R2 → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    cHolderNorm m γ (fun x ↦ c * φ x) ≤ ENNReal.ofReal |c| * cHolderNorm m γ φ := by
  unfold cHolderNorm cHolderNormOn
  rw [mul_add]
  refine add_le_add (cnorm_const_mul_le m c φ hφ) ?_
  refine iSup_le fun w ↦ iSup_le fun hw ↦ ?_
  rw [iteratedPartialDeriv_const_mul hφ c w]
  have hle : holderSeminormOn univ γ (iteratedPartialDeriv w φ)
      ≤ ⨆ (w : List (Fin 2)) (_ : w.length = m),
        holderSeminormOn univ γ (iteratedPartialDeriv w φ) :=
    le_iSup_of_le w (le_iSup_of_le hw le_rfl)
  exact (holderSeminormOn_const_mul_le γ c _).trans (mul_le_mul_right hle _)

/-- Reflection `x ↦ -x` does not increase the `C^{m,γ}` norm. -/
private theorem cHolderNorm_comp_neg_le (m : ℕ) (γ : ℝ) (φ : R2 → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    cHolderNorm m γ (fun x ↦ φ (-x)) ≤ cHolderNorm m γ φ := by
  unfold cHolderNorm cHolderNormOn
  refine add_le_add (cnorm_comp_neg_le m φ hφ) ?_
  refine iSup_le fun w ↦ iSup_le fun hw ↦ ?_
  rw [iteratedPartialDeriv_comp_neg hφ w]
  exact (holderSeminormOn_neg_one_pow_mul_comp_neg_le γ _ _).trans
      (le_iSup_of_le w (le_iSup_of_le hw le_rfl))

/-- The `C^0` norm is at most the `C^{m,γ}` norm. -/
private theorem cnorm_zero_le_cHolderNorm (m : ℕ) (γ : ℝ) (φ : R2 → ℝ) :
    cnorm 0 φ ≤ cHolderNorm m γ φ := by
  obtain ⟨c0, c1, -⟩ := nnnorm_le_cnormOn_zero_le_cnormOn_le_cHolderNormOn (univ : Set R2) m γ φ
  exact c0.trans c1

/-- A pointwise bound `|φ| ≤ M` bounds the `C^0` norm by `M`. -/
theorem cnorm_zero_le_of_abs_le (φ : R2 → ℝ) (M : ℝ) (hM : ∀ x, |φ x| ≤ M) :
    cnorm 0 φ ≤ ENNReal.ofReal M := by
  refine cnormOn_le_of_forall_le fun w hw x _ ↦ ?_
  have : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
  subst this
  change (‖φ x‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal M
  rw [← eNorm_eq_nnNorm, ← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (hM x)

/-- A continuous compactly supported function has finite `C^0` norm, and that norm bounds `|φ|`
everywhere. -/
theorem abs_le_cnorm_zero (φ : R2 → ℝ) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) :
    cnorm 0 φ ≠ ⊤ ∧ ∀ x, |φ x| ≤ (cnorm 0 φ).toReal := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hc
  have h1 : cnorm 0 φ ≤ ENNReal.ofReal C :=
    cnorm_zero_le_of_abs_le φ C fun x ↦ (Real.norm_eq_abs _).symm.le.trans (hC x)
  have hfin : cnorm 0 φ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  refine ⟨hfin, fun x ↦ ?_⟩
  have h :=
      (nnnorm_le_cnormOn_zero_le_cnormOn_le_cHolderNormOn (univ : Set R2) 0 0 φ).2.2 x (mem_univ x)
  have := ENNReal.toReal_mono hfin h
  simpa [Real.norm_eq_abs] using this

/-- `C^0` bound for the Bogovskii correction: some constant `C` gives
`‖B(cutoffError χ F)_j‖_{C^0} ≤ C M` for every `F` of mean zero supported in the disc of radius `R`
with `|F| ≤ M`. -/
theorem cnorm_zero_bogovskii_cutoffError_le (hP : PotentialTheoryR2) (R : ℝ)
    (hR : 0 < R) (χ : R2 → ℝ)
    (hχ : IsCutoff R χ)
    (B : (R2 → ℝ) → (R2 → R2)) (hBA : BogovskiiOn (5 / 4 * R) (15 / 8 * R) B) :
    ∃ C : ℝ≥0, ∀ F : R2 → ℝ, IsSmoothSupportedIn (ball (0 : R2) R) F → ∫ x, F x = 0 →
      ∀ M : ℝ, (∀ y, |F y| ≤ M) →
        ∀ j : Fin 2, cnorm 0 (fun x ↦ B (cutoffError χ F) x j) ≤ C * ENNReal.ofReal M := by
  obtain ⟨CE, hCE⟩ := hP.sobolevEmbedding 0 (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨CB, hCB⟩ := hBA.2.2 1
  obtain ⟨C2, hC2⟩ := sobolevNorm_cutoffError_le hP R hR χ hχ 1
  refine ⟨CE * CB * C2, ?_⟩
  intro F hF h0 M hM j
  obtain ⟨herr, hint⟩ := cutoffError_supportedIn_annulus hP R hR χ hχ F hF h0
  obtain ⟨hBs, -⟩ := hBA.2.1 _ herr hint
  obtain ⟨hci, hcc⟩ := contDiff_and_hasCompactSupport_component hBs j
  have h1 := hCE _ hci hcc
  have h2 := sobolevNorm_component_le hBs.1 (0 + 2) j
  have h3 := hCB _ herr hint
  have h4 := hC2 F hF M hM
  calc cnorm 0 (fun x ↦ B (cutoffError χ F) x j)
      ≤ cHolderNorm 0 (1 / 2) (fun x ↦ B (cutoffError χ F) x j) :=
        cnorm_zero_le_cHolderNorm 0 (1 / 2) _
    _ ≤ CE * sobolevNorm (0 + 2) (fun x ↦ B (cutoffError χ F) x j) := h1
    _ ≤ CE * (CB * (C2 * ENNReal.ofReal M)) := by
        refine mul_le_mul_right (h2.trans (h3.trans (mul_le_mul_right h4 _))) _
    _ = (CE * CB * C2 : ℝ≥0) * ENNReal.ofReal M := by push_cast; ring

/-- Every iterated partial derivative of `f` vanishes outside the support of `f`. -/
theorem iteratedPartialDeriv_eq_zero_of_notMem (f : R2 → ℝ) (w : List (Fin 2)) (x : R2)
    (hx : x ∉ tsupport f) :
    iteratedPartialDeriv w f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx ((tsupport_iteratedPartialDeriv_subset w f) h)

/-- A smooth compactly supported function has a common bound `K ≥ 0` for all its derivatives of
order at most `j`. -/
theorem exists_bound_iteratedPartialDeriv {f : R2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : List (Fin 2), w.length ≤ j → ∀ x, |iteratedPartialDeriv w f x| ≤ K := by
  have hcw : ∀ w : List (Fin 2), HasCompactSupport (iteratedPartialDeriv w f) := fun w ↦
    hc.mono' ((subset_tsupport _).trans (tsupport_iteratedPartialDeriv_subset w f))
  have hb : ∀ w : List (Fin 2), ∃ C, ∀ x, ‖iteratedPartialDeriv w f x‖ ≤ C := fun w ↦
    (contDiff_top_iteratedPartialDeriv hf w).continuous.bounded_above_of_compact_support (hcw w)
  choose B hB using hb
  have hS := List.finite_length_le (Fin 2) j
  refine ⟨∑ w ∈ hS.toFinset, |B w|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  intro w hw x
  have h1 : |iteratedPartialDeriv w f x| ≤ |B w| :=
    ((Real.norm_eq_abs _).symm.le.trans (hB w x)).trans (le_abs_self _)
  exact h1.trans (Finset.single_le_sum (f := fun w ↦ |B w|) (fun _ _ ↦ abs_nonneg _)
    (hS.mem_toFinset.mpr (by simpa using hw)))

/-- Mean value bound. If both partial derivatives of a differentiable `h` are bounded by `L` on a
convex set `U`, then `|h x - h y| ≤ 2 L |x - y|` on `U`. -/
private theorem abs_sub_le_of_abs_pd_le {h : R2 → ℝ} {U : Set R2} {L : ℝ} (hU : Convex ℝ U)
    (hd : Differentiable ℝ h)
    (hb : ∀ z ∈ U, |pd 0 h z| ≤ L ∧ |pd 1 h z| ≤ L) :
    ∀ x ∈ U, ∀ y ∈ U, |h x - h y| ≤ 2 * L * ‖x - y‖ := by
  intro x hx y hy
  have key := hU.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := h) (C := 2 * L)
    (fun z _ ↦ hd z) (fun z hz ↦ ?_) hy hx
  · rwa [Real.norm_eq_abs] at key
  · obtain ⟨b0, b1⟩ := hb z hz
    have := norm_le_abs_apply_e_add (fderiv ℝ h z)
    unfold pd at b0 b1
    linarith

/-- A sum over a list of differentiable functions is differentiable. -/
private theorem differentiable_list_sum {ι : Type*} (F : ι → R2 → ℝ)
    (hF : ∀ p, Differentiable ℝ (F p)) :
    ∀ L : List ι, Differentiable ℝ (fun y ↦ (L.map fun p ↦ F p y).sum)
  | [] => by simp
  | p :: L => by
      have e : (fun y ↦ ((p :: L).map fun p ↦ F p y).sum) = fun y ↦
          F p y + (fun y ↦ (L.map fun p ↦ F p y).sum) y := by
        rfl
      rw [e]; exact (hF p).add (differentiable_list_sum F hF L)

/-- A partial derivative of a sum over a list of differentiable functions is the sum of the partial
derivatives. -/
private theorem pd_list_sum {ι : Type*} (F : ι → R2 → ℝ)
    (hF : ∀ p, Differentiable ℝ (F p)) (i : Fin 2)
    (x : R2) : ∀ L : List ι, pd i (fun y ↦ (L.map fun p ↦ F p y).sum) x =
      (L.map fun p ↦ pd i (F p) x).sum
  | [] => by simp [pd]
  | p :: L => by
      have e : (fun y ↦ ((p :: L).map fun p ↦ F p y).sum) =
          (F p) + (fun y ↦ (L.map fun p ↦ F p y).sum) := by
        rfl
      rw [e, (pd_add_sub_smul (hF p) (differentiable_list_sum F hF L) i).1,
          Pi.add_apply,
        pd_list_sum F hF i x L]
      simp

/-- Leibniz rule for words of partial derivatives. An iterated derivative along `w` of `f g` is a
sum of `2 ^ |w|` products `∂^u f ∂^v g` with `|u| + |v| = |w|`. -/
private theorem exists_iteratedPartialDeriv_mul_eq_sum {f g : R2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    ∀ w : List (Fin 2), ∃ L : List (List (Fin 2) × List (Fin 2)), L.length = 2 ^ w.length ∧
      (∀ p ∈ L, p.1.length + p.2.length = w.length) ∧
      ∀ x, iteratedPartialDeriv w (fun y ↦ f y * g y) x =
        (L.map fun p ↦ iteratedPartialDeriv p.1 f x * iteratedPartialDeriv p.2 g x).sum
  | [] => ⟨[([], [])], by simp, by simp, fun x ↦ by simp [iteratedPartialDeriv_word_pd]⟩
  | i :: w => by
      obtain ⟨L, hL1, hL2, hL3⟩ := exists_iteratedPartialDeriv_mul_eq_sum hf hg w
      refine ⟨L.flatMap fun p ↦ [(i :: p.1, p.2), (p.1, i :: p.2)], ?_, ?_, ?_⟩
      · rw [List.length_flatMap]; simp [hL1, pow_succ]
      · intro p hp
        rw [List.mem_flatMap] at hp
        obtain ⟨q, hq, hpq⟩ := hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpq
        have := hL2 q hq
        rcases hpq with rfl | rfl <;> simp <;> omega
      · intro x
        have e : iteratedPartialDeriv w (fun y ↦ f y * g y) = fun y ↦
            (L.map fun p ↦ iteratedPartialDeriv p.1 f y * iteratedPartialDeriv p.2 g y).sum :=
          funext (hL3)
        have hdf : ∀ v : List (Fin 2), Differentiable ℝ (iteratedPartialDeriv v f) := fun v ↦
          (contDiff_top_iteratedPartialDeriv hf v).differentiable (by simp)
        have hdg : ∀ v : List (Fin 2), Differentiable ℝ (iteratedPartialDeriv v g) := fun v ↦
          (contDiff_top_iteratedPartialDeriv hg v).differentiable (by simp)
        change pd i (iteratedPartialDeriv w (fun y ↦ f y * g y)) x = _
        rw [e, pd_list_sum (fun p y ↦
            iteratedPartialDeriv p.1 f y * iteratedPartialDeriv p.2 g y)
          (fun p ↦ (hdf p.1).mul (hdg p.2)) i x L,
          Analysis.sum_map_flatMap_pair (fun q : List (Fin 2) × List (Fin 2) ↦
            iteratedPartialDeriv q.1 f x * iteratedPartialDeriv q.2 g x)
            (fun p ↦ (i :: p.1, p.2)) (fun p ↦ (p.1, i :: p.2)) L]
        congr 1
        refine List.map_congr_left fun p _ ↦ ?_
        rw [pd_mul (hdf p.1 _) (hdg p.2 _)]
        rfl

/-- A sum over a list of differences is the difference of the sums. -/
private theorem list_sum_map_sub {ι : Type*} (Φ Ψ : ι → ℝ) :
    ∀ L : List ι, (L.map fun p ↦ Φ p - Ψ p).sum = (L.map Φ).sum - (L.map Ψ).sum
  | [] => by simp
  | p :: L => by simp [list_sum_map_sub Φ Ψ L]; ring

/-- A sum over a list of terms bounded by `b` in absolute value is bounded by the length of the list
times `b`. -/
theorem abs_list_sum_le_length_mul {ι : Type*} (Φ : ι → ℝ) (b : ℝ) :
    ∀ L : List ι, (∀ p ∈ L, |Φ p| ≤ b) → |(L.map Φ).sum| ≤ L.length * b
  | [], _ => by simp
  | p :: L, h => by
      rw [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := h p (by simp)
      have h2 := abs_list_sum_le_length_mul Φ b L (fun q hq ↦ h q (by simp [hq]))
      calc |Φ p + (L.map Φ).sum| ≤ |Φ p| + |(L.map Φ).sum| := abs_add_le _ _
        _ ≤ b + L.length * b := add_le_add h1 h2
        _ = ((L.length + 1 : ℕ) : ℝ) * b := by push_cast; ring

/-- Product estimate behind the cutoff step. If the derivatives of `χ` up to order `m + 1` are
bounded by `K`, `χ` is supported in the disc of radius `7R/4`, and on the disc of radius `2R` the
derivatives of `g` up to order `m` are bounded by `n` and those of order `m` are `α`-Hölder with
constant `n`, then the derivatives of `χ g` up to order `m` are bounded by `2^m K n` everywhere and
those of order `m` are `α`-Hölder with constant `2^m K (1 + 4 (4R)^(1-α) + (4/R)^α) n`. -/
private theorem abs_iteratedPartialDeriv_cutoff_mul_le (R : ℝ) (hR : 0 < R) (χ : R2 → ℝ)
    (hχs : ContDiff ℝ ∞ χ) (hχt : tsupport χ ⊆ ball (0 : R2) (7 / 4 * R)) (m : ℕ) (α : ℝ)
    (hα : 0 < α) (hα' : α ≤ 1)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ v : List (Fin 2), v.length ≤ m + 1 →
      ∀ x, |iteratedPartialDeriv v χ x| ≤ K)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℝ) (hn0 : 0 ≤ n)
    (hn1 : ∀ v : List (Fin 2), v.length ≤ m → ∀ x ∈ ball (0 : R2) (2 * R),
      |iteratedPartialDeriv v g x| ≤ n)
    (hn2 : ∀ v : List (Fin 2), v.length = m → ∀ x ∈ ball (0 : R2) (2 * R),
      ∀ y ∈ ball (0 : R2) (2 * R),
      |iteratedPartialDeriv v g x - iteratedPartialDeriv v g y| ≤ n * ‖x - y‖ ^ α) :
    (∀ w : List (Fin 2), w.length ≤ m →
          ∀ x, |iteratedPartialDeriv w (fun y ↦ χ y * g y) x| ≤ 2 ^ m * K * n) ∧
    (∀ w : List (Fin 2), w.length = m → ∀ x y,
      |iteratedPartialDeriv w (fun y ↦ χ y * g y) x - iteratedPartialDeriv w (fun y ↦ χ y * g y) y|
        ≤ 2 ^ m * K * (1 + 4 * (4 * R) ^ (1 - α) + (4 / R) ^ α) * n * ‖x - y‖ ^ α) := by
  set U := ball (0 : R2) (2 * R) with hU
  have hsub : tsupport χ ⊆ U := hχt.trans (ball_subset_ball (by linarith))
  have hts : tsupport (fun y ↦ χ y * g y) ⊆ tsupport χ :=
    closure_minimal ((Function.support_mul_subset_left χ g).trans (subset_tsupport χ))
      (isClosed_tsupport χ)
  have hzero : ∀ w : List (Fin 2), ∀ x, x ∉ tsupport χ →
      iteratedPartialDeriv w (fun y ↦ χ y * g y) x = 0 :=
    fun w x hx ↦ iteratedPartialDeriv_eq_zero_of_notMem _ w x (fun h ↦ hx (hts h))
  have hdχ : ∀ v : List (Fin 2), Differentiable ℝ (iteratedPartialDeriv v χ) := fun v ↦
    (contDiff_top_iteratedPartialDeriv hχs v).differentiable (by simp)
  have hdg : ∀ v : List (Fin 2), Differentiable ℝ (iteratedPartialDeriv v g) := fun v ↦
    (contDiff_top_iteratedPartialDeriv hg v).differentiable (by simp)
  have hLχ : ∀ v : List (Fin 2), v.length ≤ m → ∀ x y : R2,
      |iteratedPartialDeriv v χ x - iteratedPartialDeriv v χ y| ≤ 2 * K * ‖x - y‖ := by
    intro v hv x y
    exact abs_sub_le_of_abs_pd_le convex_univ (hdχ v) (fun z _ ↦
      ⟨hK (0 :: v) (by simp; omega) z, hK (1 :: v) (by simp; omega) z⟩) x (mem_univ
        _) y (mem_univ _)
  have hLg : ∀ v : List (Fin 2), v.length < m → ∀ x ∈ U, ∀ y ∈ U,
      |iteratedPartialDeriv v g x - iteratedPartialDeriv v g y| ≤ 2 * n * ‖x - y‖ := by
    intro v hv x hx y hy
    exact abs_sub_le_of_abs_pd_le (convex_ball _ _) (hdg v) (fun z hz ↦
      ⟨hn1 (0 :: v) (by simp; omega) z hz, hn1 (1 :: v) (by simp; omega) z hz⟩) x hx y hy
  have h2m : ∀ w : List (Fin 2), w.length ≤ m → ((2 : ℝ) ^ w.length) ≤ 2 ^ m := fun w hw ↦
    pow_le_pow_right₀ (by norm_num) hw
  have hsup : ∀ w : List (Fin 2), w.length ≤ m →
      ∀ x, |iteratedPartialDeriv w (fun y ↦ χ y * g y) x| ≤ 2 ^ m * K * n := by
    intro w hw x
    by_cases hxU : x ∈ U
    · obtain ⟨L, hL1, hL2, hL3⟩ := exists_iteratedPartialDeriv_mul_eq_sum hχs hg w
      rw [hL3 x]
      have hb := abs_list_sum_le_length_mul (fun p : List (Fin 2) × List (Fin 2) ↦
        iteratedPartialDeriv p.1 χ x * iteratedPartialDeriv p.2 g x) (K * n) L (fun p hp ↦ by
          have := hL2 p hp
          rw [abs_mul]
          exact mul_le_mul (hK p.1 (by omega) x) (hn1 p.2 (by omega) x hxU) (abs_nonneg _) hK0)
      rw [hL1] at hb
      push_cast at hb
      calc _ ≤ (2 : ℝ) ^ w.length * (K * n) := hb
        _ ≤ 2 ^ m * (K * n) := mul_le_mul_of_nonneg_right (h2m w hw) (by positivity)
        _ = _ := by ring
    · rw [hzero w x (fun h ↦ hxU (hsub h)), abs_zero]; positivity
  refine ⟨hsup, ?_⟩
  intro w hw x y
  set T := iteratedPartialDeriv w (fun y ↦ χ y * g y) with hT
  set c := 2 ^ m * K * (1 + 4 * (4 * R) ^ (1 - α) + (4 / R) ^ α) * n with hc
  have hR4 : 0 < (4 * R) ^ (1 - α) := Real.rpow_pos_of_pos (by linarith) _
  have hDα : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  have hfar : ∀ a b : R2, a ∈ tsupport χ → b ∉ U → |T a - T b| ≤ c * ‖a - b‖ ^ α := by
    intro a b ha hb
    have hTb : T b = 0 := hzero w b (fun h ↦ hb (hsub h))
    rw [hTb, sub_zero]
    have ha' : ‖a‖ < 7 / 4 * R := by have := hχt ha; rwa [mem_ball_zero_iff] at this
    have hb' : 2 * R ≤ ‖b‖ := by rw [hU, mem_ball_zero_iff, not_lt] at hb; exact hb
    have hD : R / 4 ≤ ‖a - b‖ := by
      have := norm_sub_norm_le b a
      rw [norm_sub_rev] at this
      linarith
    have hDα' : 0 ≤ ‖a - b‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have h1 : 1 ≤ (4 / R) ^ α * ‖a - b‖ ^ α := by
      rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
      apply Real.one_le_rpow _ hα.le
      rw [div_mul_eq_mul_div, le_div_iff₀ hR]; linarith
    calc |T a| ≤ 2 ^ m * K * n := hsup w hw.le a
      _ ≤ 2 ^ m * K * n * ((4 / R) ^ α * ‖a - b‖ ^ α) := le_mul_of_one_le_right (by positivity) h1
      _ = (2 ^ m * K * (4 / R) ^ α * n) * ‖a - b‖ ^ α := by ring
      _ ≤ c * ‖a - b‖ ^ α := by
          apply mul_le_mul_of_nonneg_right _ hDα'
          rw [hc]
          apply mul_le_mul_of_nonneg_right _ hn0
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
  by_cases hxU : x ∈ U
  · by_cases hyU : y ∈ U
    · obtain ⟨L, hL1, hL2, hL3⟩ := exists_iteratedPartialDeriv_mul_eq_sum hχs hg w
      have hxy4 : ‖x - y‖ ≤ 4 * R := by
        have hx' : ‖x‖ < 2 * R := by simpa [hU] using hxU
        have hy' : ‖y‖ < 2 * R := by simpa [hU] using hyU
        linarith [norm_sub_le x y]
      have hD1 : ‖x - y‖ ≤ (4 * R) ^ (1 - α) * ‖x - y‖ ^ α := by
        rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
        · rw [← h0, Real.zero_rpow hα.ne', mul_zero]
        · have e : ‖x - y‖ = ‖x - y‖ ^ (1 - α) * ‖x - y‖ ^ α := by cas
          conv_lhs => rw [e]
          exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (norm_nonneg _) hxy4 (by linarith)) hDα
      have hterm : ∀ p ∈ L, |iteratedPartialDeriv p.1 χ x * iteratedPartialDeriv p.2 g x -
          iteratedPartialDeriv p.1 χ y * iteratedPartialDeriv p.2 g y|
          ≤ K * (1 + 4 * (4 * R) ^ (1 - α)) * n * ‖x - y‖ ^ α := by
        intro p hp
        have hl := hL2 p hp
        set f := iteratedPartialDeriv p.1 χ
        set h := iteratedPartialDeriv p.2 g
        have e : f x * h x - f y * h y = f x * (h x - h y) + h y * (f x - f y) := by ring
        have hfx : |f x| ≤ K := hK p.1 (by omega) x
        have hhy : |h y| ≤ n := hn1 p.2 (by omega) y hyU
        have hfL : |f x - f y| ≤ 2 * K * ‖x - y‖ := hLχ p.1 (by omega) x y
        have hhH : |h x - h y| ≤ n * ‖x - y‖ ^ α + 2 * n * ‖x - y‖ := by
          rcases Nat.lt_or_ge p.2.length m with hlt | hge
          · have := hLg p.2 hlt x hxU y hyU
            have : 0 ≤ n * ‖x - y‖ ^ α := by positivity
            linarith
          · have := hn2 p.2 (by omega) x hxU y hyU
            have : 0 ≤ 2 * n * ‖x - y‖ := by positivity
            linarith
        rw [e]
        calc |f x * (h x - h y) + h y * (f x - f y)|
            ≤ |f x| * |h x - h y| + |h y| * |f x - f y| := by
              refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
          _ ≤ K * (n * ‖x - y‖ ^ α + 2 * n * ‖x - y‖) + n * (2 * K * ‖x - y‖) :=
              add_le_add (mul_le_mul hfx hhH (abs_nonneg _) hK0)
                (mul_le_mul hhy hfL (abs_nonneg _) hn0)
          _ = K * n * ‖x - y‖ ^ α + 4 * K * n * ‖x - y‖ := by ring
          _ ≤ K * n * ‖x - y‖ ^ α + 4 * K * n * ((4 * R) ^ (1 - α) * ‖x - y‖ ^ α) := by
              have : 0 ≤ 4 * K * n := by positivity
              nlinarith [hD1]
          _ = _ := by ring
      have hb := abs_list_sum_le_length_mul (fun p : List (Fin 2) × List (Fin 2) ↦
        iteratedPartialDeriv p.1 χ x * iteratedPartialDeriv p.2 g x - iteratedPartialDeriv p.1 χ y *
          iteratedPartialDeriv p.2 g y) _ L hterm
      rw [hL1, hw] at hb
      push_cast at hb
      have e : T x - T y = (L.map fun p : List (Fin 2) × List (Fin 2) ↦
          iteratedPartialDeriv p.1 χ x * iteratedPartialDeriv p.2 g x -
            iteratedPartialDeriv p.1 χ y * iteratedPartialDeriv p.2 g y).sum := by
        rw [hT, hL3 x, hL3 y, list_sum_map_sub]
      rw [e]
      refine hb.trans ?_
      rw [hc]
      have : 0 ≤ 2 ^ m * K * (4 / R) ^ α * n * ‖x - y‖ ^ α := by positivity
      nlinarith
    · by_cases hxs : x ∈ tsupport χ
      · exact hfar x y hxs hyU
      · rw [hT, hzero w x hxs, hzero w y (fun h ↦ hyU (hsub h))];
            simp only [sub_self, abs_zero, ge_iff_le]; positivity
  · by_cases hyU : y ∈ U
    · by_cases hys : y ∈ tsupport χ
      · rw [abs_sub_comm, norm_sub_rev]; exact hfar y x hys hxU
      · rw [hT, hzero w y hys, hzero w x (fun h ↦ hxU (hsub h))];
            simp only [sub_self, abs_zero, ge_iff_le]; positivity
    · rw [hT, hzero w x (fun h ↦ hxU (hsub h)), hzero w y (fun h ↦ hyU (hsub h))];
          simp only [sub_self, abs_zero, ge_iff_le]; positivity

/-- Hölder gain of the Bogovskii correction. For `0 < α < 1` some constant `C` gives
`‖B(cutoffError χ F)_i‖_{C^{k+1,α}} ≤ C ‖F‖_{C^{k,α}}` for every `F` of mean zero supported in the
disc of radius `R`, through the Sobolev gain of `B`, the Sobolev bound on the defect and Sobolev
embedding. -/
private theorem cHolderNorm_bogovskii_cutoffError_le (hP : PotentialTheoryR2) (R : ℝ) (hR : 0 < R)
    (χ : R2 → ℝ) (hχ : IsCutoff R χ) (B : (R2 → ℝ) → (R2 → R2))
    (hBA : BogovskiiOn (5 / 4 * R) (15 / 8 * R) B) (k : ℕ) (α : ℝ) (hα : 0 < α) (hα' : α < 1) :
    ∃ C : ℝ≥0, ∀ F : R2 → ℝ, IsSmoothSupportedIn (ball (0 : R2) R) F → ∫ x, F x = 0 →
      ∀ i : Fin 2, cHolderNorm (k + 1) α (fun x ↦ B (cutoffError χ F) x i) ≤
        C * cHolderNorm k α F := by
  obtain ⟨CE, hCE⟩ := hP.sobolevEmbedding (k + 1) α hα hα'
  obtain ⟨CB, hCB⟩ := hBA.2.2 (k + 2)
  obtain ⟨C2, hC2⟩ := sobolevNorm_cutoffError_le hP R hR χ hχ (k + 2)
  refine ⟨CE * CB * C2 + 1, ?_⟩
  intro F hF h0 i
  obtain ⟨herr, hint⟩ := cutoffError_supportedIn_annulus hP R hR χ hχ F hF h0
  obtain ⟨hBs, -⟩ := hBA.2.1 _ herr hint
  obtain ⟨hci, hcc⟩ := contDiff_and_hasCompactSupport_component hBs i
  have h1 := hCE _ hci hcc
  have h2 := sobolevNorm_component_le hBs.1 (k + 1 + 2) i
  have h3 := hCB _ herr hint
  have e23 : k + 1 + 2 = k + 2 + 1 := by ring
  rw [e23] at h2
  rcases eq_or_ne (cHolderNorm k α F) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (by simp)]; exact le_top
  set M := (cHolderNorm k α F).toReal with hM
  have hFM : ∀ y, |F y| ≤ M := by
    intro y
    obtain ⟨c0, c1, c2⟩ := nnnorm_le_cnormOn_zero_le_cnormOn_le_cHolderNormOn (univ : Set R2) k α F
    have h := ((c2 y (mem_univ y)).trans c0).trans c1
    have h' : (‖F y‖₊ : ℝ≥0∞) ≤ cHolderNorm k α F := h
    have := ENNReal.toReal_mono hfin h'
    simpa [Real.norm_eq_abs] using this
  have h4 := hC2 F hF M hFM
  have hM' : ENNReal.ofReal M = cHolderNorm k α F := by rw [hM, ENNReal.ofReal_toReal hfin]
  rw [hM'] at h4
  calc cHolderNorm (k + 1) α (fun x ↦ B (cutoffError χ F) x i)
      ≤ CE * sobolevNorm (k + 1 + 2) (fun x ↦ B (cutoffError χ F) x i) := h1
    _ ≤ CE * (CB * (C2 * cHolderNorm k α F)) := by
        refine mul_le_mul_right (h2.trans (h3.trans (mul_le_mul_right h4 _))) _
    _ = (CE * CB * C2 : ℝ≥0) * cHolderNorm k α F := by push_cast; ring
    _ ≤ _ := by
        refine mul_le_mul_left ?_ _
        exact_mod_cast le_self_add

/-- Multiplication by the cutoff is bounded from `C^{m,α}` on the disc of radius `2R` to `C^{m,α}`
on the plane, with a nonzero constant. -/
private theorem cHolderNorm_cutoff_mul_le (R : ℝ) (hR : 0 < R) (χ : R2 → ℝ) (hχ : IsCutoff R χ)
    (m : ℕ) (α : ℝ)
    (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ C : ℝ≥0, C ≠ 0 ∧ ∀ g : R2 → ℝ, ContDiff ℝ ∞ g →
      cHolderNorm m α (fun x ↦ χ x * g x) ≤ C * cHolderNormOn (ball (0 : R2) (2 * R)) m α g := by
  have hcpt : HasCompactSupport χ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (7 / 4 * R))
    (isClosed_tsupport χ) (hχ.support.trans ball_subset_closedBall)
  obtain ⟨K, hK0, hK⟩ := exists_bound_iteratedPartialDeriv hχ.smooth hcpt (m + 1)
  set Cst := 2 ^ m * K * (2 + 4 * (4 * R) ^ (1 - α) + (4 / R) ^ α) + 1 with hCst
  have hCst0 : 0 < Cst := by rw [hCst]; positivity
  refine ⟨Real.toNNReal Cst, by simpa using hCst0, ?_⟩
  intro g hg
  set U := ball (0 : R2) (2 * R)
  set N := cHolderNormOn U m α g with hN
  have eC : ((Real.toNNReal Cst : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal Cst := rfl
  rcases eq_or_ne N ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (by simpa using hCst0)]; exact le_top
  set n := N.toReal with hn
  have hn0 : 0 ≤ n := ENNReal.toReal_nonneg
  have hcn : Analysis.cnormOn U m g ≤ N :=
      (nnnorm_le_cnormOn_zero_le_cnormOn_le_cHolderNormOn U m α g).2.1
  have hn1 : ∀ v : List (Fin 2), v.length ≤ m → ∀ x ∈ U, |iteratedPartialDeriv v g x| ≤ n := by
    intro v hv x hx
    have h := (iteratedPartialDeriv_le_cnormOn (g := g) v hv x hx).trans hcn
    have := ENNReal.toReal_mono hfin h
    simpa [Real.norm_eq_abs] using this
  have hn2 : ∀ v : List (Fin 2), v.length = m → ∀ x ∈ U, ∀ y ∈ U,
      |iteratedPartialDeriv v g x - iteratedPartialDeriv v g y| ≤ n * ‖x - y‖ ^ α := by
    intro v hv x hx y hy
    by_cases hxy : x = y
    · subst hxy; simp [Real.zero_rpow hα.ne']
    have hq := nnnorm_sub_div_le_holderSeminormOn (g := iteratedPartialDeriv v g)
        (γ := α) x hx y hy hxy
    have hq' : (‖iteratedPartialDeriv v g x - iteratedPartialDeriv v g y‖₊ : ℝ≥0∞) /
        ENNReal.ofReal (‖x - y‖ ^ α) ≤ N := by
      refine hq.trans ?_
      rw [hN]; unfold cHolderNormOn
      exact le_add_self.trans' (le_iSup_of_le v (le_iSup_of_le hv le_rfl))
    have hpos : 0 < ‖x - y‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
    have hb0 : ENNReal.ofReal (‖x - y‖ ^ α) ≠ 0 := by simpa using hpos
    have h2 := (ENNReal.div_le_iff hb0 ENNReal.ofReal_ne_top).mp hq'
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top) h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos.le] at h3
    simpa [Real.norm_eq_abs] using h3
  obtain ⟨hsup, hhol⟩ := abs_iteratedPartialDeriv_cutoff_mul_le R hR χ hχ.smooth
      hχ.support m α hα hα' K
      hK0 hK g hg n hn0
    hn1 hn2
  set c := 2 ^ m * K * (1 + 4 * (4 * R) ^ (1 - α) + (4 / R) ^ α) with hc
  have hA : Analysis.cnormOn univ m (fun x ↦ χ x * g x) ≤ ENNReal.ofReal (2 ^ m * K * n) := by
    refine cnormOn_le_of_forall_le fun w hw x _ ↦ ?_
    rw [← eNorm_eq_nnNorm, ← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hsup w hw x)
  have hB : (⨆ (w : List (Fin 2)) (_ : w.length = m),
      holderSeminormOn univ α (iteratedPartialDeriv w (fun x ↦ χ x * g x)))
      ≤ ENNReal.ofReal (c * n) := by
    refine iSup_le fun w ↦ iSup_le fun hw ↦ holderSeminormOn_le_of_forall_le fun x _ y _ _ ↦ ?_
    apply ENNReal.div_le_of_le_mul
    rw [← ENNReal.ofReal_mul (by rw [hc]; positivity), ← eNorm_eq_nnNorm,
        ← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (by have := hhol w hw x y; rw [hc]; linarith)
  unfold cHolderNorm cHolderNormOn
  calc Analysis.cnormOn univ m (fun x ↦ χ x * g x)
        + (⨆ (w : List (Fin 2)) (_ : w.length = m),
          holderSeminormOn univ α (iteratedPartialDeriv w (fun x ↦ χ x * g x)))
      ≤ ENNReal.ofReal (2 ^ m * K * n) + ENNReal.ofReal (c * n) := add_le_add hA hB
    _ = ENNReal.ofReal ((2 ^ m * K + c) * n) := by
        rw [← ENNReal.ofReal_add (by positivity) (by rw [hc]; positivity)]; ring_nf
    _ ≤ ENNReal.ofReal (Cst * n) := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ hn0
        rw [hCst, hc]; nlinarith
    _ = (Real.toNNReal Cst : ℝ≥0∞) * N := by
        rw [ENNReal.ofReal_mul hCst0.le, eC, hn, ENNReal.ofReal_toReal hfin]

/-- The component `i` of `recOp χ B F` at `x` is `χ ∂_i(G * F) - B(cutoffError χ F)_i`. -/
private theorem recOp_apply (χ : R2 → ℝ) (B : (R2 → ℝ) → (R2 → R2)) (F : R2 → ℝ)
    (i : Fin 2) (x : R2) :
    recOp χ B F x i = χ x * pd i (newtonPotential F) x - B (cutoffError χ F) x i := by
  unfold recOp newtonGrad
  fin_cases i <;> simp [e]

/-- Step 4, the Hölder gain. For `0 < α < 1` some constant `C` gives
`‖(recOp χ B F)_i‖_{C^{k+1,α}} ≤ C ‖F‖_{C^{k,α}}` for every `F` of mean zero supported in the disc
of radius `R`. -/
theorem cHolderNorm_recOp_le (hP : PotentialTheoryR2) (R : ℝ) (hR : 0 < R) (χ : R2 → ℝ)
    (hχ : IsCutoff R χ)
    (B : (R2 → ℝ) → (R2 → R2)) (hBA : BogovskiiOn (5 / 4 * R) (15 / 8 * R) B)
    (k : ℕ) (α : ℝ) (hα : 0 < α) (hα' : α < 1) :
    ∃ C : ℝ≥0, ∀ F : R2 → ℝ, IsSmoothSupportedIn (ball (0 : R2) R) F → ∫ x, F x = 0 →
      ∀ i : Fin 2, cHolderNorm (k + 1) α (fun x ↦ recOp χ B F x i) ≤ C * cHolderNorm k α F := by
  obtain ⟨CS, hCS⟩ := hP.schauder R hR k α hα hα'
  obtain ⟨CL, -, hCL⟩ := cHolderNorm_cutoff_mul_le R hR χ hχ (k + 1) α hα hα'.le
  obtain ⟨CBg, hCBg⟩ := cHolderNorm_bogovskii_cutoffError_le hP R hR χ hχ B hBA k α hα hα'
  refine ⟨CL * CS + CBg, ?_⟩
  intro F hF h0 i
  have hN := (hP.newtonian F hF.1 hF.2.1).1
  have hw : ContDiff ℝ ∞ (pd i (newtonPotential F)) := contDiff_top_partialDeriv (i := i) hN
  have hχw : ContDiff ℝ ∞ (fun x ↦ χ x * pd i (newtonPotential F) x) := hχ.smooth.mul hw
  obtain ⟨herr, hint⟩ := cutoffError_supportedIn_annulus hP R hR χ hχ F hF h0
  obtain ⟨hBs, -⟩ := hBA.2.1 _ herr hint
  obtain ⟨hbi, -⟩ := contDiff_and_hasCompactSupport_component hBs i
  have e : (fun x ↦ recOp χ B F x i) = fun x ↦
      (χ x * pd i (newtonPotential F) x) - B (cutoffError χ F) x i := by
    funext x; exact recOp_apply χ B F i x
  rw [e]
  calc cHolderNorm (k + 1) α (fun x ↦ χ x * pd i (newtonPotential F) x - B (cutoffError χ F) x i)
      ≤ cHolderNorm (k + 1) α (fun x ↦ χ x * pd i (newtonPotential F) x)
        + cHolderNorm (k + 1) α (fun x ↦ B (cutoffError χ F) x i) :=
        (cHolderNormOn_sub_add_le hχw hbi).1
    _ ≤ CL * cHolderNormOn (ball (0 : R2) (2 * R)) (k + 1) α (pd i (newtonPotential F))
        + CBg * cHolderNorm k α F := add_le_add (hCL _ hw) (hCBg F hF h0 i)
    _ ≤ CL * (CS * cHolderNorm k α F) + CBg * cHolderNorm k α F :=
        add_le_add (mul_le_mul_right (hCS F hF i) _) le_rfl
    _ = ((CL * CS + CBg : ℝ≥0) : ℝ≥0∞) * cHolderNorm k α F := by push_cast; ring

/-- The quarter turn turns divergence into curl: `curl (J v) = div v`. -/
theorem curl_Jrot_eq_div (v : R2 → R2) : ∀ x, curl2 (fun y ↦ Jrot (v y)) x = div2 v x := by
  intro x
  have h0 : (fun y ↦ (Jrot (v y)) 0) = fun y ↦ -((v y) 1) := by
    funext y; simp [Jrot, e]
  have h1 : (fun y ↦ (Jrot (v y)) 1) = fun y ↦ (v y) 0 := by
    funext y; simp [Jrot, e]
  have hneg : pd 1 (fun y ↦ -((v y) 1)) x = -(pd 1 (fun y ↦ (v y) 1) x) := by
    change fderiv ℝ (fun y ↦ -((v y) 1)) x (e 1) = _
    rw [show (fun y ↦ -((v y) 1)) = -(fun y ↦ (v y) 1) from rfl, fderiv_neg]
    rfl
  unfold curl2 div2
  rw [h0, h1, hneg]
  ring

/-- Step 5, the odd part. If `f` is smooth and supported in the disc of radius `2R` with curl `F`,
and `F` is even, then `(f(x) - f(-x)) / 2` is odd, smooth, supported in the same disc, and still has
curl `F`. -/
private theorem curl_oddPart_eq_of_isEvenFn (R : ℝ) (f : R2 → R2) (F : R2 → ℝ)
    (hf : IsSmoothSupportedIn (ball (0 : R2) (2 * R)) f) (hcurl : ∀ x, curl2 f x = F x)
    (hF : IsEvenFn F) :
    IsOddField (fun x ↦ (1 / 2 : ℝ) • (f x - f (-x))) ∧
      IsSmoothSupportedIn (ball (0 : R2) (2 * R)) (fun x ↦ (1 / 2 : ℝ) • (f x - f (-x))) ∧
      ∀ x, curl2 (fun y ↦ (1 / 2 : ℝ) • (f y - f (-y))) x = F x := by
  obtain ⟨hfs, _, hft⟩ := hf
  have hfd : Differentiable ℝ f := hfs.differentiable (by simp)
  have hneg_s : ContDiff ℝ ∞ (fun x ↦ f (-x)) := hfs.comp contDiff_neg
  have hgs : ContDiff ℝ ∞ (fun x ↦ (1 / 2 : ℝ) • (f x - f (-x))) :=
    (hfs.sub hneg_s).const_smul (1 / 2 : ℝ)
  obtain ⟨r', hr', hsub⟩ := exists_lt_subset_ball (isClosed_tsupport f) hft
  have hzero : ∀ y : R2, r' ≤ ‖y‖ → f y = 0 := by
    intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have := hsub h
    rw [mem_ball, dist_zero_right] at this
    linarith
  have hsupp : Function.support (fun x ↦ (1 / 2 : ℝ) • (f x - f (-x))) ⊆ ball (0 : R2) r' := by
    intro y hy
    rw [mem_ball, dist_zero_right]
    by_contra h
    rw [not_lt] at h
    apply hy
    simp [hzero y h, hzero (-y) (by rwa [norm_neg])]
  have htsupp : tsupport (fun x ↦ (1 / 2 : ℝ) • (f x - f (-x))) ⊆ closedBall (0 : R2) r' :=
    closure_minimal (hsupp.trans ball_subset_closedBall) isClosed_closedBall
  refine ⟨?_, ⟨hgs, ?_, htsupp.trans (closedBall_subset_ball hr')⟩, ?_⟩
  · intro x
    change (1 / 2 : ℝ) • (f (-x) - f (-(-x))) = -((1 / 2 : ℝ) • (f x - f (-x)))
    rw [neg_neg, ← smul_neg, neg_sub]
  · exact IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) r')
        (isClosed_tsupport _) htsupp
  · intro x
    have hdi : ∀ i : Fin 2, Differentiable ℝ (fun y ↦ (f y) i) := fun i y ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp y (hfd y)
    have hfnd : Differentiable ℝ (fun y : R2 ↦ f (-y)) := hneg_s.differentiable (by simp)
    have hdni : ∀ i : Fin 2, Differentiable ℝ (fun y ↦ (f (-y)) i) := fun i y ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp y (hfnd y)
    have hcomp : ∀ i : Fin 2, (fun y ↦ ((1 / 2 : ℝ) • (f y - f (-y))) i)
        = fun y ↦ (1 / 2 : ℝ) * ((f y) i - (f (-y)) i) := by norm_num
    have hpd : ∀ i j : Fin 2, pd j (fun y ↦ ((1 / 2 : ℝ) • (f y - f (-y))) i) x
        = (1 / 2 : ℝ) * (pd j (fun y ↦ (f y) i) x - pd j (fun y ↦ (f (-y)) i) x) := by
      intro i j
      rw [hcomp i]
      change fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * ((f y) i - (f (-y)) i)) x (e j) = _
      rw [show (fun y ↦ (1 / 2 : ℝ) * ((f y) i - (f (-y)) i))
          = (1 / 2 : ℝ) • ((fun y ↦ (f y) i) - fun y ↦
            (f (-y)) i) from by funext y; simp [smul_eq_mul],
        fderiv_const_smul ((hdi i x).sub (hdni i x)), fderiv_sub (hdi i x) (hdni i x)]
      rfl
    unfold curl2
    rw [hpd 1 0, hpd 0 1, pd_comp_neg (fun y ↦ f y 1) 0 x,
      pd_comp_neg (fun y ↦ f y 0) 1 x]
    have h1 := hcurl x
    have h2 := hcurl (-x)
    unfold curl2 at h1 h2
    rw [hF x] at h2
    linarith

/-- The quarter turn `J` is linear, with components `(J u)_0 = -u_1` and `(J u)_1 = u_0`. -/
theorem Jrot_linear_apply (u v : R2) (a b : ℝ) :
    Jrot (a • u + b • v) = a • Jrot u + b • Jrot v ∧ Jrot u 0 = -(u 1) ∧ Jrot u 1 = u 0 := by
  refine ⟨?_, by simp [Jrot, e], by simp [Jrot, e]⟩
  ext i; fin_cases i <;> simp [Jrot, e]; ring

/-- The quarter turn of a field that is smooth and compactly supported in `S` is again smooth and
compactly supported in `S`. -/
theorem isSmoothSupportedIn_Jrot (S : Set R2) (g : R2 → R2) (hg : IsSmoothSupportedIn S g) :
    IsSmoothSupportedIn S (fun x ↦ Jrot (g x)) := by
  obtain ⟨hs, hc, ht⟩ := hg
  have hsm : ContDiff ℝ ∞ (fun x ↦ Jrot (g x)) := by
    change ContDiff ℝ ∞ (fun x ↦ -((g x) 1) • e 0 + ((g x) 0) • e 1)
    have hj : ∀ j : Fin 2, ContDiff ℝ ∞ (fun x ↦ (g x) j) := fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hs
    have h0 := hj 0
    have h1 := hj 1
    exact (h1.neg.smul contDiff_const).add (h0.smul contDiff_const)
  have hsupp : Function.support (fun x ↦ Jrot (g x)) ⊆ Function.support g := by
    intro x hx
    rw [Function.mem_support] at hx ⊢
    intro h; apply hx; simp [h, Jrot]
  have htsupp : tsupport (fun x ↦ Jrot (g x)) ⊆ tsupport g := closure_mono hsupp
  exact ⟨hsm, IsCompact.of_isClosed_subset hc (isClosed_tsupport _) htsupp, htsupp.trans ht⟩

/-- The Newton potential is linear on smooth compactly supported functions. -/
private theorem newtonPotential_linear (F₁ F₂ : R2 → ℝ) (a b : ℝ) (h₁ : ContDiff ℝ ∞ F₁)
    (c₁ : HasCompactSupport F₁)
    (h₂ : ContDiff ℝ ∞ F₂) (c₂ : HasCompactSupport F₂) :
    newtonPotential (a • F₁ + b • F₂) = a • newtonPotential F₁ + b • newtonPotential F₂ := by
  have hint : ∀ (F : R2 → ℝ), ContDiff ℝ ∞ F → HasCompactSupport F → ∀ x : R2,
      Integrable (fun y ↦ Gfun (x - y) * F y) volume := by
    intro F hF hc x
    have := hc.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) (μ := volume) hF.continuous
      Gfun_locallyIntegrable x
    unfold ConvolutionExistsAt at this
    refine this.congr (Eventually.of_forall fun y ↦ ?_)
    simp [mul_comm]
  funext x
  simp only [newtonPotential, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e1 : (fun y ↦ Gfun (x - y) * (a * F₁ y + b * F₂ y))
      = fun y ↦ a * (Gfun (x - y) * F₁ y) + b * (Gfun (x - y) * F₂ y) := by funext y; ring
  rw [e1, integral_add ((hint F₁ h₁ c₁ x).const_mul a) ((hint F₂ h₂ c₂ x).const_mul b),
    integral_const_mul, integral_const_mul]

/-- The Newton gradient and the cutoff defect are linear on smooth compactly supported functions. -/
theorem newtonGrad_cutoffError_linear (hP : PotentialTheoryR2) (F₁ F₂ : R2 → ℝ) (a b : ℝ)
    (h₁ : ContDiff ℝ ∞ F₁)
    (c₁ : HasCompactSupport F₁) (h₂ : ContDiff ℝ ∞ F₂) (c₂ : HasCompactSupport F₂) (χ : R2 → ℝ) :
    newtonGrad (a • F₁ + b • F₂) = a • newtonGrad F₁ + b • newtonGrad F₂ ∧
    cutoffError χ (a • F₁ + b • F₂) = a • cutoffError χ F₁ + b • cutoffError χ F₂ := by
  have hd₁ : Differentiable ℝ (newtonPotential F₁) :=
    (hP.newtonian F₁ h₁ c₁).1.differentiable (by simp)
  have hd₂ : Differentiable ℝ (newtonPotential F₂) :=
    (hP.newtonian F₂ h₂ c₂).1.differentiable (by simp)
  have hpd : ∀ i x, pd i (newtonPotential (a • F₁ + b • F₂)) x
      = a * pd i (newtonPotential F₁) x + b * pd i (newtonPotential F₂) x := by
    intro i x
    rw [newtonPotential_linear F₁ F₂ a b h₁ c₁ h₂ c₂]
    unfold pd
    rw [fderiv_add ((hd₁ x).const_smul a) ((hd₂ x).const_smul b),
      fderiv_const_smul (hd₁ x), fderiv_const_smul (hd₂ x)]
    simp
  have hng : newtonGrad (a • F₁ + b • F₂) = a • newtonGrad F₁ + b • newtonGrad F₂ := by
    funext x
    simp only [newtonGrad, Pi.add_apply, Pi.smul_apply, hpd]
    module
  refine ⟨hng, ?_⟩
  funext x
  simp only [cutoffError, hng, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      PiLp.add_apply, PiLp.smul_apply]
  ring

/-- Lemma 0.2. Given the Bogovskii and potential theory hypotheses and `R > 0`, there is an operator
`Rec`, linear on the data of `EvenMeanZeroData R`, such that for such `F` the field `Rec F` is
smooth with support in the disc of radius `2R`, odd, and has curl `F`. For `0 < α < 1` and every `k`
some constant bounds the `C^{k+1,α}` norm of each component of `Rec F` by the `C^{k,α}` norm of `F`,
and some constant bounds its `C^0` norm by that of `F`. -/
theorem exists_odd_curl_inverse (hB : BogovskiiAnnulusR2) (hP : PotentialTheoryR2)
    (R : ℝ) (hR : 0 < R) :
    ∃ Rec : (R2 → ℝ) → (R2 → R2),
      (∀ F₁ F₂ : R2 → ℝ, ∀ a b : ℝ, EvenMeanZeroData R F₁ → EvenMeanZeroData R F₂ →
          Rec (a • F₁ + b • F₂) = a • Rec F₁ + b • Rec F₂) ∧
      (∀ F : R2 → ℝ, EvenMeanZeroData R F →
          IsSmoothSupportedIn (ball (0 : R2) (2 * R)) (Rec F) ∧ IsOddField (Rec F) ∧
          ∀ x, curl2 (Rec F) x = F x) ∧
      (∀ (k : ℕ) (α : ℝ), 0 < α → α < 1 → ∃ C : ℝ≥0, ∀ F : R2 → ℝ, EvenMeanZeroData R F →
          ∀ i : Fin 2, cHolderNorm (k + 1) α (fun x ↦ Rec F x i) ≤ C * cHolderNorm k α F) ∧
      ∃ C₀ : ℝ≥0, ∀ F : R2 → ℝ, EvenMeanZeroData R F →
          ∀ i : Fin 2, cnorm 0 (fun x ↦ Rec F x i) ≤ C₀ * cnorm 0 F := by
  obtain ⟨χ, hχ, -⟩ := cutoff_exists R hR
  obtain ⟨B, hBA⟩ := bogovskiiOn_of_H2 hB (5 / 4 * R) (15 / 8 * R) (by positivity) (by nlinarith)
  have hrec : ∀ F : R2 → ℝ, EvenMeanZeroData R F →
      IsSmoothSupportedIn (ball (0 : R2) (2 * R)) (recOp χ B F) ∧ ∀ x, div2 (recOp χ B F) x = F x :=
    fun F hF ↦ recOp_supportedIn_div_eq hP R hR χ hχ B hBA F hF.smooth hF.meanZero
  have hfr : ∀ F : R2 → ℝ, forceRec χ B F
      = fun x ↦ (1 / 2 : ℝ) • ((fun y ↦ Jrot (recOp χ B F y)) x -
        (fun y ↦ Jrot (recOp χ B F y)) (-x)) :=
    fun F ↦ rfl
  have hprops : ∀ F : R2 → ℝ, EvenMeanZeroData R F →
      IsOddField (forceRec χ B F) ∧ IsSmoothSupportedIn (ball (0 : R2) (2 * R)) (forceRec χ B F) ∧
      ∀ x, curl2 (forceRec χ B F) x = F x := by
    intro F hF
    obtain ⟨hrs, hrd⟩ := hrec F hF
    have hf : IsSmoothSupportedIn (ball (0 : R2) (2 * R)) (fun y ↦ Jrot (recOp χ B F y)) :=
      isSmoothSupportedIn_Jrot _ _ hrs
    have hcurl : ∀ x, curl2 (fun y ↦ Jrot (recOp χ B F y)) x = F x := by
      intro x; rw [curl_Jrot_eq_div]; exact hrd x
    rw [hfr F]
    exact curl_oddPart_eq_of_isEvenFn R _ F hf hcurl hF.even
  refine ⟨forceRec χ B, ?_, fun F hF ↦
      ⟨(hprops F hF).2.1, (hprops F hF).1, (hprops F hF).2.2⟩, ?_, ?_⟩
  · intro F₁ F₂ a b hF₁ hF₂
    obtain ⟨hlinB, -, -⟩ := hBA
    have h₁ := hF₁.smooth; have h₂ := hF₂.smooth
    obtain ⟨herr₁, hm₁⟩ := cutoffError_supportedIn_annulus hP R hR χ hχ F₁ h₁ hF₁.meanZero
    obtain ⟨herr₂, hm₂⟩ := cutoffError_supportedIn_annulus hP R hR χ hχ F₂ h₂ hF₂.meanZero
    obtain ⟨hng, hce⟩ := newtonGrad_cutoffError_linear hP F₁ F₂ a b h₁.1 h₁.2.1 h₂.1 h₂.2.1 χ
    have hBlin := hlinB (cutoffError χ F₁) (cutoffError χ F₂) a b herr₁ herr₂ hm₁ hm₂
    have hrlin : recOp χ B (a • F₁ + b • F₂) = a • recOp χ B F₁ + b • recOp χ B F₂ := by
      funext x
      simp only [recOp, hng, hce, hBlin, Pi.add_apply, Pi.smul_apply]
      module
    funext x
    simp only [forceRec, hrlin, Pi.add_apply, Pi.smul_apply, (Jrot_linear_apply _ _ _ _).1]
    module
  · intro k α hα hα'
    obtain ⟨C, hC⟩ := cHolderNorm_recOp_le hP R hR χ hχ B hBA k α hα hα'
    refine ⟨C, fun F hF i ↦ ?_⟩
    obtain ⟨hrs, -⟩ := hrec F hF
    have hgj : ∀ j : Fin 2, ContDiff ℝ ∞ (fun x ↦ recOp χ B F x j) := fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hrs.1
    have hgrj : ∀ j : Fin 2, ContDiff ℝ ∞ (fun x ↦ recOp χ B F (-x) j) :=
      fun j ↦ (hgj j).comp contDiff_neg
    have hhalf : ∀ a : ℝ≥0∞, ENNReal.ofReal |(1 / 2 : ℝ)| * (a + a) = a := by
      intro a
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← two_mul, ← mul_assoc,
        show ENNReal.ofReal (1 / 2) * 2 = 1 from by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]; simp,
        one_mul]
    have hstep : ∀ j : Fin 2,
        cHolderNorm (k + 1) α (fun x ↦ (1 / 2 : ℝ) * (recOp χ B F (-x) j - recOp χ B F x j))
          ≤ C * cHolderNorm k α F ∧
        cHolderNorm (k + 1) α (fun x ↦ (1 / 2 : ℝ) * (recOp χ B F x j - recOp χ B F (-x) j))
          ≤ C * cHolderNorm k α F := by
      intro j
      have hb := hC F hF.smooth hF.meanZero j
      have hrefl := cHolderNorm_comp_neg_le (k + 1) α (fun x ↦ recOp χ B F x j) (hgj j)
      constructor
      · calc cHolderNorm (k + 1) α (fun x ↦ (1 / 2 : ℝ) * (recOp χ B F (-x) j - recOp χ B F x j))
            ≤ ENNReal.ofReal |(1 / 2 : ℝ)| * cHolderNorm (k + 1) α (fun x ↦
              recOp χ B F (-x) j - recOp χ B F x j) :=
              cHolderNorm_const_mul_le _ _ _ _ ((hgrj j).sub (hgj j))
          _ ≤ ENNReal.ofReal |(1 / 2 : ℝ)| * (cHolderNorm (k + 1) α (fun x ↦ recOp χ B F (-x) j)
              + cHolderNorm (k + 1) α (fun x ↦ recOp χ B F x j)) := by
              gcongr; exact (cHolderNormOn_sub_add_le (hgrj j) (hgj j)).1
          _ ≤ ENNReal.ofReal |(1 / 2 : ℝ)| * (cHolderNorm (k + 1) α (fun x ↦ recOp χ B F x j)
              + cHolderNorm (k + 1) α (fun x ↦ recOp χ B F x j)) := by gcongr
          _ = cHolderNorm (k + 1) α (fun x ↦ recOp χ B F x j) := hhalf _
          _ ≤ C * cHolderNorm k α F := hb
      · calc cHolderNorm (k + 1) α (fun x ↦ (1 / 2 : ℝ) * (recOp χ B F x j - recOp χ B F (-x) j))
            ≤ ENNReal.ofReal |(1 / 2 : ℝ)| * cHolderNorm (k + 1) α (fun x ↦
              recOp χ B F x j - recOp χ B F (-x) j) :=
              cHolderNorm_const_mul_le _ _ _ _ ((hgj j).sub (hgrj j))
          _ ≤ ENNReal.ofReal |(1 / 2 : ℝ)| * (cHolderNorm (k + 1) α (fun x ↦ recOp χ B F x j)
              + cHolderNorm (k + 1) α (fun x ↦ recOp χ B F (-x) j)) := by
              gcongr; exact (cHolderNormOn_sub_add_le (hgj j) (hgrj j)).1
          _ ≤ ENNReal.ofReal |(1 / 2 : ℝ)| * (cHolderNorm (k + 1) α (fun x ↦ recOp χ B F x j)
              + cHolderNorm (k + 1) α (fun x ↦ recOp χ B F x j)) := by gcongr
          _ = cHolderNorm (k + 1) α (fun x ↦ recOp χ B F x j) := hhalf _
          _ ≤ C * cHolderNorm k α F := hb
    have hfun0 : (fun x ↦ forceRec χ B F x 0) = fun x ↦
        (1 / 2 : ℝ) * (recOp χ B F (-x) 1 - recOp χ B F x 1) := by
      funext x; simp [forceRec, Jrot, e]; ring
    have hfun1 : (fun x ↦ forceRec χ B F x 1) = fun x ↦
        (1 / 2 : ℝ) * (recOp χ B F x 0 - recOp χ B F (-x) 0) := by
      funext x; simp [forceRec, Jrot, e, mul_sub]
    fin_cases i
    · change cHolderNorm (k + 1) α (fun x ↦ forceRec χ B F x 0) ≤ _
      rw [hfun0]; exact (hstep 1).1
    · change cHolderNorm (k + 1) α (fun x ↦ forceRec χ B F x 1) ≤ _
      rw [hfun1]; exact (hstep 0).2
  · obtain ⟨CB, hCB⟩ := cnorm_zero_bogovskii_cutoffError_le hP R hR χ hχ B hBA
    have hχt : tsupport χ ⊆ ball (0 : R2) (7 / 4 * R) := hχ.support
    have hχc : HasCompactSupport χ :=
      IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (7 / 4 * R)) (isClosed_tsupport _)
        (hχt.trans ball_subset_closedBall)
    obtain ⟨Aχ', hAχ'⟩ := hχ.smooth.continuous.bounded_above_of_compact_support hχc
    set Aχ := max Aχ' 0
    have hAχ : ∀ x, |χ x| ≤ Aχ := fun x ↦ by
      have := hAχ' x; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
    refine ⟨Real.toNNReal (Aχ * (4 * R)) + CB, ?_⟩
    intro F hF i
    obtain ⟨hrs, -⟩ := hrec F hF
    have hFs := hF.smooth
    obtain ⟨_, hptF⟩ := abs_le_cnorm_zero F hFs.1.continuous hFs.2.1
    set M : ℝ := (cnorm 0 F).toReal
    have hM : ∀ y, |F y| ≤ M := hptF
    have hMle : ENNReal.ofReal M ≤ cnorm 0 F := ENNReal.ofReal_toReal_le
    obtain ⟨hws, -, -⟩ := contDiff_newtonGrad_div_curl hP F hFs.1 hFs.2.1
    have hgj : ∀ j : Fin 2, ContDiff ℝ ∞ (fun x ↦ recOp χ B F x j) := fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hrs.1
    have hgrj : ∀ j : Fin 2, ContDiff ℝ ∞ (fun x ↦ recOp χ B F (-x) j) :=
      fun j ↦ (hgj j).comp contDiff_neg
    have hχw_s : ∀ j : Fin 2, ContDiff ℝ ∞ (fun x ↦ χ x * (newtonGrad F x) j) := fun j ↦
      hχ.smooth.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hws)
    obtain ⟨-, hB2, -⟩ := hBA
    obtain ⟨herr, hm⟩ := cutoffError_supportedIn_annulus hP R hR χ hχ F hFs hF.meanZero
    have hBs : ContDiff ℝ ∞ (B (cutoffError χ F)) := (hB2 _ herr hm).1.1
    have hBj : ∀ j : Fin 2, ContDiff ℝ ∞ (fun x ↦ B (cutoffError χ F) x j) := fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hBs
    have hχw_pt : ∀ j : Fin 2, ∀ x, |χ x * (newtonGrad F x) j| ≤ Aχ * (4 * R) * M := by
      intro j x
      by_cases hx : x ∈ ball (0 : R2) (3 * R)
      · have hb := norm_newtonGrad_le hP R hR F hFs M hM x hx
        have hcomp := (abs_apply_le_norm (newtonGrad F x) j).trans hb
        rw [abs_mul]
        calc |χ x| * |(newtonGrad F x) j| ≤ Aχ * (4 * R * M) := by
              gcongr; exacts [hAχ x]
          _ = Aχ * (4 * R) * M := by ring
      · have hχ0 : χ x = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro h; apply hx
          exact ball_subset_ball (by linarith) (hχt h)
        rw [hχ0, zero_mul, abs_zero]; positivity
    have hrec_c0 : ∀ j : Fin 2, cnorm 0 (fun x ↦ recOp χ B F x j)
        ≤ (ENNReal.ofReal (Aχ * (4 * R)) + CB) * ENNReal.ofReal M := by
      intro j
      have hsplit : (fun x ↦ recOp χ B F x j) = fun x ↦
          χ x * (newtonGrad F x) j - B (cutoffError χ F) x j := by
        rfl
      rw [hsplit]
      calc cnorm 0 (fun x ↦ χ x * (newtonGrad F x) j - B (cutoffError χ F) x j)
          ≤ cnorm 0 (fun x ↦ χ x * (newtonGrad F x) j) +
            cnorm 0 (fun x ↦ B (cutoffError χ F) x j) :=
            (cnormOn_sub_add_le (hχw_s j) (hBj j)).1
        _ ≤ ENNReal.ofReal (Aχ * (4 * R) * M) + CB * ENNReal.ofReal M :=
            add_le_add (cnorm_zero_le_of_abs_le _ _ (hχw_pt j))
              (hCB F hFs hF.meanZero M hM j)
        _ = (ENNReal.ofReal (Aχ * (4 * R)) + CB) * ENNReal.ofReal M := by
            rw [ENNReal.ofReal_mul (by positivity), add_mul]
    have hhalf : ∀ a : ℝ≥0∞, ENNReal.ofReal |(1 / 2 : ℝ)| * (a + a) = a := by
      intro a
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← two_mul, ← mul_assoc,
        show ENNReal.ofReal (1 / 2) * 2 = 1 from by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]; simp,
        one_mul]
    have hstep : ∀ j : Fin 2,
        cnorm 0 (fun x ↦ (1 / 2 : ℝ) * (recOp χ B F (-x) j - recOp χ B F x j)) ≤
          cnorm 0 (fun x ↦ recOp χ B F x j) ∧
        cnorm 0 (fun x ↦ (1 / 2 : ℝ) * (recOp χ B F x j - recOp χ B F (-x) j)) ≤
          cnorm 0 (fun x ↦ recOp χ B F x j) := by
      intro j
      have hrefl := cnorm_comp_neg_le 0 (fun x ↦ recOp χ B F x j) (hgj j)
      constructor
      · calc cnorm 0 (fun x ↦ (1 / 2 : ℝ) * (recOp χ B F (-x) j - recOp χ B F x j))
            ≤ ENNReal.ofReal |(1 / 2 : ℝ)| * cnorm 0 (fun x ↦
              recOp χ B F (-x) j - recOp χ B F x j) :=
              cnorm_const_mul_le 0 _ _ ((hgrj j).sub (hgj j))
          _ ≤ ENNReal.ofReal |(1 / 2 : ℝ)| * (cnorm 0 (fun x ↦ recOp χ B F (-x) j) +
              cnorm 0 (fun x ↦ recOp χ B F x j)) := by
              gcongr; exact (cnormOn_sub_add_le (hgrj j) (hgj j)).1
          _ ≤ ENNReal.ofReal |(1 / 2 : ℝ)| *
              (cnorm 0 (fun x ↦ recOp χ B F x j) + cnorm 0 (fun x ↦ recOp χ B F x j)) := by
              gcongr
          _ = cnorm 0 (fun x ↦ recOp χ B F x j) := hhalf _
      · calc cnorm 0 (fun x ↦ (1 / 2 : ℝ) * (recOp χ B F x j - recOp χ B F (-x) j))
            ≤ ENNReal.ofReal |(1 / 2 : ℝ)| * cnorm 0 (fun x ↦
              recOp χ B F x j - recOp χ B F (-x) j) :=
              cnorm_const_mul_le 0 _ _ ((hgj j).sub (hgrj j))
          _ ≤ ENNReal.ofReal |(1 / 2 : ℝ)| *
              (cnorm 0 (fun x ↦ recOp χ B F x j) + cnorm 0 (fun x ↦ recOp χ B F (-x) j)) := by
              gcongr; exact (cnormOn_sub_add_le (hgj j) (hgrj j)).1
          _ ≤ ENNReal.ofReal |(1 / 2 : ℝ)| *
              (cnorm 0 (fun x ↦ recOp χ B F x j) + cnorm 0 (fun x ↦ recOp χ B F x j)) := by
              gcongr
          _ = cnorm 0 (fun x ↦ recOp χ B F x j) := hhalf _
    have hcoe : ((Real.toNNReal (Aχ * (4 * R)) + CB : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (Aχ * (4 * R)) + CB := by
      rfl
    have hfinal : ∀ j : Fin 2, cnorm 0 (fun x ↦ recOp χ B F x j)
        ≤ ((Real.toNNReal (Aχ * (4 * R)) + CB : ℝ≥0) : ℝ≥0∞) * cnorm 0 F := by
      intro j
      rw [hcoe]
      exact (hrec_c0 j).trans (mul_le_mul_right hMle _)
    have hfun0 : (fun x ↦ forceRec χ B F x 0) = fun x ↦
        (1 / 2 : ℝ) * (recOp χ B F (-x) 1 - recOp χ B F x 1) := by
      funext x; simp [forceRec, Jrot, e]; ring
    have hfun1 : (fun x ↦ forceRec χ B F x 1) = fun x ↦
        (1 / 2 : ℝ) * (recOp χ B F x 0 - recOp χ B F (-x) 0) := by
      funext x; simp [forceRec, Jrot, e, mul_sub]
    fin_cases i
    · change cnorm 0 (fun x ↦ forceRec χ B F x 0) ≤ _
      rw [hfun0]; exact (hstep 1).1.trans (hfinal 1)
    · change cnorm 0 (fun x ↦ forceRec χ B F x 1) ≤ _
      rw [hfun1]; exact (hstep 0).2.trans (hfinal 0)

end CurlInversion
end BoussinesqBlowup
