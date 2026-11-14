/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import PDE.Analysis.Calculus.Gradient
import PDE.Analysis.Calculus.Laplacian.Regularity
import PDE.FDeriv.Laplacian.Intrinsic

import Euler.Analysis.Transport.Flow.Noncompact
import Euler.Mean.Harmonic.Energy.CutoffEnergy
public import Euler.Mean.Solenoidal.VectorIdentities
import Euler.Analysis.Lp.SpatialCutoff
import PDE.Analysis.MeasureTheory.Integral.NonnegativeLimit
import PDE.FDeriv.PartialDeriv.Support.Iterated

/-!
# Energy recovery from compact vorticity

Let `u` be a smooth field of finite energy whose curl is compactly supported. Then each component
has compactly supported Laplacian, and localized Dirichlet identities show that the gradient and all
higher derivatives are square integrable, with explicit bounds. Only classical smoothness and a
compactly supported cutoff are used, not a Sobolev hypothesis on `u`. This recovers the Sobolev
regularity needed to compare a classical solution with the solutions of the local theory in §5.1.
Smoothness of partial derivatives is LeanPDE's `contDiff_top_partialDeriv`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace EulerComparatorRecovery

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanHarmonic EulerMeanVectorIdentities EulerMeanCutoffCurl EulerLpTranslation Filter
open PDE.Analysis (contDiff_top_gradient)
open scoped ContDiff Topology Gradient
open PDE (contDiff_top_iteratedPartialDeriv contDiff_top_partialDeriv gradient_apply_eq_partialDeriv
    iteratedPartialDeriv)

/-- The source term retained in the localized Dirichlet identity. -/
private theorem localized_dirichlet_identity (η h : ℝ^3 → ℝ)
    (hcη : HasCompactSupport η) (hη : ContDiff ℝ ∞ η) (hh : ContDiff ℝ ∞ h) :
    (∫ x, ‖∇ (η * h) x‖ ^ 2) =
      (∫ x, h x ^ 2 * ‖∇ η x‖ ^ 2) -
        ∫ x, η x ^ 2 * (h x * Δ h x) := by
  have hcA : HasCompactSupport (fun x ↦ ‖∇ (η * h) x‖ ^ 2) :=
    (hcη.mul_right (f' := h)).gradient.comp_left
      (g := fun v : ℝ^3 ↦ ‖v‖ ^ 2) (by simp)
  have hA : Integrable (fun x ↦ ‖∇ (η * h) x‖ ^ 2) :=
    ((contDiff_top_gradient (hη.mul hh)).continuous.norm.pow 2).integrable_of_hasCompactSupport hcA
  have hC := integrable_square_gradient_cutoff η h hcη hη hh.continuous
  have hip := gradient_test_integration_by_parts (∇ h) (contDiff_top_gradient hh)
    (η * (η * h)) (hcη.mul_right (f' := η * h)) (hη.mul (hη.mul hh))
  simp only [Pi.mul_apply, divergence_gradient_eq_laplacian h hh] at hip
  have hrewrite : (fun x ↦ ⟪∇ (η * (η * h)) x, ∇ h x⟫_ℝ) =
      (fun x ↦ ‖∇ (η * h) x‖ ^ 2 - h x ^ 2 * ‖∇ η x‖ ^ 2) := by
    funext x
    linarith [localized_gradient_identity η h hη hh x]
  have hsource : (fun x ↦ η x * (η x * h x) * Δ h x) =
      (fun x ↦ η x ^ 2 * (h x * Δ h x)) := by funext x; ring
  rw [hrewrite, integral_sub hA hC, hsource] at hip
  linarith

/-- A smooth square-integrable function whose Laplacian has compact support
has square-integrable first derivatives. The proof first localizes and only
then invokes Fatou; no derivative integrability is assumed. -/
private theorem gradient_energy_recovery (M : ℝ)
    (hgrad : ∀ n x, ‖∇ (cutoff n) x‖ ≤ M)
    (h : ℝ^3 → ℝ) (hh : ContDiff ℝ ∞ h) (hL2 : MemLp h 2 volume)
    (hcΔ : HasCompactSupport (Δ h)) :
    MemLp (∇ h) 2 volume ∧
      (∫ x, ‖∇ h x‖ ^ 2) ≤
        M ^ 2 * (∫ x, h x ^ 2) + ∫ x, |h x * Δ h x| := by
  have hs : Integrable (fun x ↦ |h x * Δ h x|) :=
    (hh.continuous.mul
        (hh.laplacian (k := 0) (by simp)).continuous).abs.integrable_of_hasCompactSupport
      ((hcΔ.mul_left (f := h)).comp_left (g := abs) (abs_zero))
  have hs2 : Integrable (fun x ↦ h x ^ 2) := hL2.integrable_sq
  let F (n : ℕ) (x : ℝ^3) : ℝ := ‖∇ (cutoff n * h) x‖ ^ 2
  have hF (n : ℕ) : Integrable (F n) := by
    have hc : HasCompactSupport (fun x ↦ ‖∇ (cutoff n * h) x‖ ^ 2) :=
      ((cutoff_compact n).mul_right (f' := h)).gradient.comp_left
        (g := fun v : ℝ^3 ↦ ‖v‖ ^ 2) (by simp)
    exact ((contDiff_top_gradient ((cutoff_smooth n).mul hh)).continuous.norm.pow
        2).integrable_of_hasCompactSupport hc
  have hFbound (n : ℕ) : (∫ x, F n x) ≤ M ^ 2 * (∫ x, h x ^ 2) +
      ∫ x, |h x * Δ h x| := by
    have hcut := integrable_square_gradient_cutoff (cutoff n) h
      (cutoff_compact n) (cutoff_smooth n) hh.continuous
    have hsource : Integrable (fun x ↦ cutoff n x ^ 2 * (h x * Δ h x)) := by
      have hc : HasCompactSupport (fun x ↦ cutoff n x ^ 2 * (h x * Δ h x)) :=
        ((cutoff_compact n).comp_left (g := fun s : ℝ ↦ s ^ 2) (by simp)).mul_right
          (f' := fun x ↦ h x * Δ h x)
      exact (((cutoff_smooth n).continuous.pow 2).mul
        (hh.continuous.mul
            (hh.laplacian (k := 0) (by simp)).continuous)).integrable_of_hasCompactSupport hc
    have hc : (∫ x, h x ^ 2 * ‖∇ (cutoff n) x‖ ^ 2) ≤
        M ^ 2 * ∫ x, h x ^ 2 := by
      rw [← integral_const_mul]
      apply integral_mono hcut (hs2.const_mul (M ^ 2))
      intro x
      have hp := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hgrad n x) 2) (sq_nonneg (h x))
      nlinarith
    have hp : -(∫ x, cutoff n x ^ 2 * (h x * Δ h x)) ≤ ∫ x, |h x * Δ h x| := by
      rw [← integral_neg]
      apply integral_mono hsource.neg hs
      intro x
      have hη := cutoff_bounds n x
      have hη2 : cutoff n x ^ 2 ≤ 1 := by nlinarith
      have hz := sq_nonneg (cutoff n x)
      have ha := neg_le_abs (h x * Δ h x)
      calc
        -(cutoff n x ^ 2 * (h x * Δ h x)) = cutoff n x ^ 2 * (-(h x * Δ h x)) := by ring
        _ ≤ cutoff n x ^ 2 * |h x * Δ h x| := mul_le_mul_of_nonneg_left ha hz
        _ ≤ |h x * Δ h x| := by nlinarith [abs_nonneg (h x * Δ h x)]
    change (∫ x, ‖∇ (cutoff n * h) x‖ ^ 2) ≤ _
    rw [localized_dirichlet_identity (cutoff n) h (cutoff_compact n) (cutoff_smooth n) hh]
    linarith
  have hlim (x : ℝ^3) : Tendsto (fun n ↦ F n x) atTop (𝓝 (‖∇ h x‖ ^ 2)) := by
    have hd := cutoffField_fderiv_tendsto h hh x
    have he (n : ℕ) : cutoffField h n = cutoff n * h := by rfl
    simp_rw [he] at hd
    have hg := (toDual ℝ ℝ^3).symm.continuous.continuousAt.tendsto.comp hd
    simpa only [F, gradient, Function.comp_def] using hg.norm.pow 2
  have hfatou := integrable_and_integral_le_of_nonnegative_limit hF
    (fun n ↦ .of_forall fun x ↦ sq_nonneg _) (.of_forall hFbound) (.of_forall hlim)
  exact ⟨(memLp_two_iff_integrable_sq_norm
    (contDiff_top_gradient hh).continuous.aestronglyMeasurable).mpr hfatou.1, hfatou.2⟩

/-- A single fixed cutoff constant works for every scalar field. -/
private theorem exists_gradient_energy_bound : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (h : ℝ^3 → ℝ), ContDiff ℝ ∞ h → MemLp h 2 volume →
      HasCompactSupport (Δ h) →
      MemLp (∇ h) 2 volume ∧
        (∫ x, ‖∇ h x‖ ^ 2) ≤
          M ^ 2 * (∫ x, h x ^ 2) + ∫ x, |h x * Δ h x| := by
  obtain ⟨M, hM0, hM⟩ := cutoff_derivative_bound
  have hgrad (n : ℕ) (x : ℝ^3) : ‖∇ (cutoff n) x‖ ≤ M := by
    simpa only [gradient, LinearIsometryEquiv.norm_map] using
      (hM n x).trans ((mul_le_mul_of_nonneg_left
        (Euler.NoncompactTransport.cutoffScale_le_one n) hM0).trans_eq (mul_one M))
  exact ⟨M, hM0, fun h hh hL2 hcΔ ↦ gradient_energy_recovery M hgrad h hh hL2 hcΔ⟩

/-- A smooth square-integrable function with compactly supported Laplacian has square-integrable
gradient. -/
private theorem gradient_memLp_of_laplacian_compact (h : ℝ^3 → ℝ)
    (hh : ContDiff ℝ ∞ h) (hL2 : MemLp h 2 volume) (hcΔ : HasCompactSupport (Δ h)) :
    MemLp (∇ h) 2 volume := by
  obtain ⟨M, _, hM⟩ := exists_gradient_energy_bound
  exact (hM h hh hL2 hcΔ).1

/-- A convenient quadratic estimate for uniform-in-time bootstrapping: the
constant is independent of the field and of the support of its Laplacian. -/
private theorem exists_gradient_energy_square_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (h : ℝ^3 → ℝ), ContDiff ℝ ∞ h → MemLp h 2 volume →
      HasCompactSupport (Δ h) →
        (∫ x, ‖∇ h x‖ ^ 2) ≤
          C * (∫ x, h x ^ 2) + ∫ x, (Δ h x) ^ 2 := by
  obtain ⟨M, _, hM⟩ := exists_gradient_energy_bound
  refine ⟨M ^ 2 + 1, by positivity, ?_⟩
  intro h hh hL2 hcΔ
  have hs : Integrable (fun x ↦ |h x * Δ h x|) :=
    (hh.continuous.mul
        (hh.laplacian (k := 0) (by simp)).continuous).abs.integrable_of_hasCompactSupport
      ((hcΔ.mul_left (f := h)).comp_left (g := abs) abs_zero)
  have hΔL2 : MemLp (Δ h) 2 volume :=
    (hh.laplacian (k := 0) (by simp)).continuous.memLp_of_hasCompactSupport hcΔ
  have hb : (∫ x, |h x * Δ h x|) ≤ (∫ x, h x ^ 2) + ∫ x, (Δ h x) ^ 2 := by
    rw [← integral_add hL2.integrable_sq hΔL2.integrable_sq]
    apply integral_mono hs (hL2.integrable_sq.add hΔL2.integrable_sq)
    intro x
    change |h x * Δ h x| ≤ h x ^ 2 + (Δ h x) ^ 2
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (h x - Δ h x), sq_nonneg (h x + Δ h x)]
  linarith [(hM h hh hL2 hcΔ).2]

/-- Compact vorticity forces the Laplacian to be compactly supported. No
integrability hypothesis on derivatives of the velocity is used here. -/
private theorem laplacian_compact_of_curl_compact (u : ℝ^3 → ℝ^3)
    (hu : ContDiff ℝ ∞ u) (hdiv : ∀ x, divergence u x = 0)
    (hc : HasCompactSupport (vectorCurl u)) : HasCompactSupport (Δ u) := by
  have he : Δ u = -vectorCurl (vectorCurl u) := by
    have hi := vectorCurl_vectorCurl u hu
    have hg : ∇ (divergence u) = 0 := by
      rw [show divergence u = (fun _ : ℝ^3 ↦ (0 : ℝ)) from funext hdiv]
      funext x
      exact gradient_fun_const x 0
    rw [hg, zero_sub] at hi
    rw [hi, neg_neg]
  rw [he]
  exact (vectorCurl_compact _ hc).neg

/-- The Laplacian commutes with every finite coordinate derivative word. -/
private theorem laplacian_iteratedPartialDeriv (word : List (Fin 3)) (h : ℝ^3 → ℝ)
    (hh : ContDiff ℝ ∞ h) :
    Δ (iteratedPartialDeriv word h) = iteratedPartialDeriv word (Δ h) := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    change Δ (∂[i] (iteratedPartialDeriv word h)) = ∂[i] (iteratedPartialDeriv word (Δ h))
    rw [← ih]
    exact (InnerProductSpace.partialDeriv_laplacian i
      ((contDiff_top_iteratedPartialDeriv hh word).of_le (by simp))).symm

/-- Every coordinate derivative of a smooth L² scalar with compact Laplacian
is L², proved inductively from the noncircular first-derivative estimate. -/
private theorem iteratedPartialDeriv_memLp_of_laplacian_compact (h : ℝ^3 → ℝ)
    (hh : ContDiff ℝ ∞ h) (hL2 : MemLp h 2 volume) (hcΔ : HasCompactSupport (Δ h))
    (word : List (Fin 3)) : MemLp (iteratedPartialDeriv word h) 2 volume := by
  induction word with
  | nil => exact hL2
  | cons i word ih =>
    have hs := contDiff_top_iteratedPartialDeriv hh word
    have hc : HasCompactSupport (Δ (iteratedPartialDeriv word h)) := by
      rw [laplacian_iteratedPartialDeriv word h hh]
      exact hcΔ.iteratedPartialDeriv word
    have hg := gradient_memLp_of_laplacian_compact _ hs ih hc
    change MemLp (∂[i] (iteratedPartialDeriv word h)) 2 volume
    apply hg.of_le (contDiff_top_partialDeriv (i := i) hs).continuous.aestronglyMeasurable
    exact Eventually.of_forall (fun x ↦ by
      rw [← gradient_apply_eq_partialDeriv]
      exact PiLp.norm_apply_le _ i)

/-- Recursive bounds separate the original finite energy from compactly
supported derivatives of the Laplacian. -/
def wordEnergyBound (C : ℝ) (h : ℝ^3 → ℝ) : List (Fin 3) → ℝ
  | [] => ∫ x, h x ^ 2
  | _ :: word => C * wordEnergyBound C h word +
      ∫ x, iteratedPartialDeriv word (Δ h) x ^ 2

/-- One-step energy bound for a coordinate derivative in terms of the function and its
Laplacian. -/
private theorem iteratedPartialDeriv_energy_le (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ (f : ℝ^3 → ℝ), ContDiff ℝ ∞ f → MemLp f 2 volume →
      HasCompactSupport (Δ f) →
      (∫ x, ‖∇ f x‖ ^ 2) ≤ C * (∫ x, f x ^ 2) + ∫ x, (Δ f x) ^ 2)
    (h : ℝ^3 → ℝ) (hh : ContDiff ℝ ∞ h) (hL2 : MemLp h 2 volume)
    (hcΔ : HasCompactSupport (Δ h)) (word : List (Fin 3)) :
    (∫ x, iteratedPartialDeriv word h x ^ 2) ≤ wordEnergyBound C h word := by
  induction word with
  | nil => exact le_rfl
  | cons i word ih =>
    have hs := contDiff_top_iteratedPartialDeriv hh word
    have hm := iteratedPartialDeriv_memLp_of_laplacian_compact h hh hL2 hcΔ word
    have hc : HasCompactSupport (Δ (iteratedPartialDeriv word h)) := by
      rw [laplacian_iteratedPartialDeriv word h hh]
      exact hcΔ.iteratedPartialDeriv word
    have hg := gradient_memLp_of_laplacian_compact _ hs hm hc
    have hp :=
      (iteratedPartialDeriv_memLp_of_laplacian_compact h hh hL2 hcΔ (i :: word)).integrable_sq
    have hmono : (∫ x, iteratedPartialDeriv (i :: word) h x ^ 2) ≤
        ∫ x, ‖∇ (iteratedPartialDeriv word h) x‖ ^ 2 := by
      apply integral_mono hp ((memLp_two_iff_integrable_sq_norm
        (contDiff_top_gradient hs).continuous.aestronglyMeasurable).mp hg)
      intro x
      exact partialDeriv_sq_le_gradient_sq (iteratedPartialDeriv word h) i x
    have hb := hC (iteratedPartialDeriv word h) hs hm hc
    rw [laplacian_iteratedPartialDeriv word h hh] at hb
    change (∫ x, iteratedPartialDeriv (i :: word) h x ^ 2) ≤
      C * wordEnergyBound C h word + ∫ x, iteratedPartialDeriv word (Δ h) x ^ 2
    have hi := mul_le_mul_of_nonneg_left ih hC0
    linarith

/-- Uniform finite energy and uniform energies of the compact Laplacian jets
give uniform energies of every velocity jet. The parameter set is arbitrary,
so this applies directly to a compact time interval. -/
private theorem iteratedPartialDeriv_energy_uniform {ι : Type*} (h : ι → ℝ^3 → ℝ)
    (hs : ∀ t, ContDiff ℝ ∞ (h t)) (hL2 : ∀ t, MemLp (h t) 2 volume)
    (hcΔ : ∀ t, HasCompactSupport (Δ (h t)))
    (h0 : ∃ B : ℝ, ∀ t, (∫ x, h t x ^ 2) ≤ B)
    (hsource : ∀ word : List (Fin 3), ∃ B : ℝ,
      ∀ t, (∫ x, iteratedPartialDeriv word (Δ (h t)) x ^ 2) ≤ B)
    (word : List (Fin 3)) :
    ∃ B : ℝ, ∀ t, (∫ x, iteratedPartialDeriv word (h t) x ^ 2) ≤ B := by
  obtain ⟨C, hC0, hC⟩ := exists_gradient_energy_square_bound
  have hbounds (w : List (Fin 3)) : ∃ B : ℝ, ∀ t, wordEnergyBound C (h t) w ≤ B := by
    induction w with
    | nil => exact h0
    | cons i w ih =>
      obtain ⟨B, hB⟩ := ih
      obtain ⟨A, hA⟩ := hsource w
      refine ⟨C * B + A, ?_⟩
      intro t
      change C * wordEnergyBound C (h t) w + ∫ x, iteratedPartialDeriv w (Δ (h t)) x ^ 2 ≤
        C * B + A
      have hi := mul_le_mul_of_nonneg_left (hB t) hC0
      linarith [hA t]
  obtain ⟨B, hB⟩ := hbounds word
  exact ⟨B, fun t ↦ (iteratedPartialDeriv_energy_le C hC0 hC (h t) (hs t)
    (hL2 t) (hcΔ t) word).trans (hB t)⟩

/-- Every scalar coordinate derivative of a divergence-free smooth finite
energy velocity with compact vorticity is square integrable. -/
theorem component_iteratedPartialDeriv_memLp (u : ℝ^3 → ℝ^3)
    (hu : ContDiff ℝ ∞ u) (hL2 : MemLp u 2 volume)
    (hdiv : ∀ x, divergence u x = 0) (hc : HasCompactSupport (vectorCurl u))
    (j : Fin 3) (word : List (Fin 3)) :
    MemLp (iteratedPartialDeriv word (fun x ↦ u x j)) 2 volume := by
  have hs : ContDiff ℝ ∞ (fun x ↦ u x j) := (contDiff_piLp 2).mp hu j
  have hcomp : MemLp (fun x ↦ u x j) 2 volume :=
    hL2.of_le hs.continuous.aestronglyMeasurable
        (Eventually.of_forall (fun x ↦ PiLp.norm_apply_le _ j))
  have hΔ : HasCompactSupport (Δ (fun x ↦ u x j)) := by
    have he : Δ (fun x ↦ u x j) = fun x ↦ (Δ u x) j :=
      funext (fun x ↦ (vector_laplacian_coordinate u hu x j).symm)
    rw [he]
    exact (laplacian_compact_of_curl_compact u hu hdiv hc).comp_left
      (g := fun v : ℝ^3 ↦ v j) rfl
  exact iteratedPartialDeriv_memLp_of_laplacian_compact _ hs hcomp hΔ word

/-- Uniform velocity energy and uniform compact Laplacian-jet energies give
uniform bounds for every scalar coordinate jet of a divergence-free velocity. -/
theorem component_iteratedPartialDeriv_energy_uniform {ι : Type*} (u : ι → ℝ^3 → ℝ^3)
    (hu : ∀ t, ContDiff ℝ ∞ (u t)) (hL2 : ∀ t, MemLp (u t) 2 volume)
    (hdiv : ∀ t x, divergence (u t) x = 0)
    (hc : ∀ t, HasCompactSupport (vectorCurl (u t)))
    (h0 : ∃ B : ℝ, ∀ t, (∫ x, ‖u t x‖ ^ 2) ≤ B)
    (hsource : ∀ (j : Fin 3) (word : List (Fin 3)), ∃ B : ℝ,
      ∀ t, (∫ x, iteratedPartialDeriv word (fun y ↦ Δ (u t) y j) x ^ 2) ≤ B)
    (j : Fin 3) (word : List (Fin 3)) :
    ∃ B : ℝ, ∀ t, (∫ x, iteratedPartialDeriv word (fun y ↦ u t y j) x ^ 2) ≤ B := by
  let h (t : ι) (x : ℝ^3) : ℝ := u t x j
  have hs (t : ι) : ContDiff ℝ ∞ (h t) := (contDiff_piLp 2).mp (hu t) j
  have hm (t : ι) : MemLp (h t) 2 volume :=
    (hL2 t).of_le (hs t).continuous.aestronglyMeasurable
      (Eventually.of_forall (fun x ↦ PiLp.norm_apply_le _ j))
  have he (t : ι) : Δ (h t) = fun x ↦ Δ (u t) x j :=
    funext (fun x ↦ (vector_laplacian_coordinate (u t) (hu t) x j).symm)
  have hΔ (t : ι) : HasCompactSupport (Δ (h t)) := by
    rw [he t]
    exact (laplacian_compact_of_curl_compact (u t) (hu t) (hdiv t) (hc t)).comp_left
      (g := fun v : ℝ^3 ↦ v j) rfl
  have hz : ∃ B : ℝ, ∀ t, (∫ x, h t x ^ 2) ≤ B := by
    obtain ⟨B, hB⟩ := h0
    refine ⟨B, fun t ↦ le_trans ?_ (hB t)⟩
    apply integral_mono (hm t).integrable_sq
      ((memLp_two_iff_integrable_sq_norm (hu t).continuous.aestronglyMeasurable).mp (hL2 t))
    intro x
    simpa only [h, Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (u t x) j) 2
  have hsrc (w : List (Fin 3)) :
      ∃ B : ℝ, ∀ t, (∫ x, iteratedPartialDeriv w (Δ (h t)) x ^ 2) ≤ B := by
    simpa only [he] using hsource j w
  exact iteratedPartialDeriv_energy_uniform h hs hm hΔ hz hsrc word

end EulerComparatorRecovery
