/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.StrainBudget
public import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
import PDE.Analysis.Integration.QuadrantDivergence
import PDE.FDeriv.Calculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The strain pairing and the transport of the strain kernel

## Motivation

The strain functional `c_ω` is an integral against a singular kernel, and the equation of `W₁`
contains a transport term `b·∇W₁`. How is the pairing of the transport term with the kernel
written without derivatives of `W₁`? This module defines the strain pairing and proves the
integration by parts (5.69) on the quadrant (step 4 of the outline, the bootstrap: the bound of
the forcing of the strain scalars; the pairing is also used in step 3; question `bb-steps`).

## The idea

Chen and Hou control the strain functional `c_ω(f) = -(4/π) ⟨f, f_*⟩`, `f_*(y) = y₁ y₂ / |y|⁴`,
through the ODEs of the pairings `⟨g, q f_*⟩` with a cutoff `q` (Part I, Section 5.6). The
transport terms of the equations are moved onto the kernel by integration by parts over the
quadrant (Part I (5.69)):
`-∫ (c x + V)·∇g q f_* = ∫ g div((c x + V) q f_*) = ∫ g (c f_* x·∇q + V·∇(q f_*))` for a
divergence-free `V`, because `div(x f_*) = 0`: `f_*` is homogeneous of degree `-2`. The boundary
terms on the two axes, at the corner and at infinity vanish when the majorant
`|g| |q| |c x + V| / |x|³` is integrable.

## Main results

* `strainPairing q g = ∫_{ℝ²₊₊} q f_* g`, the pairing `⟨g, q f_*⟩` (definition).
* `strainAtOrigin_mul_eq`, `strainAtOrigin_eq`: `c_ω(g q) = -(4/π) ⟨g, q f_*⟩` (all functions).
* `advectiveDerivative_id_strainKernel`: `x·∇f_* = -2 f_*` off the origin (one explicit kernel).
* `abs_strainKernel_le_div`: `|f_*(y)| ≤ yⱼ / |y|³` on the quadrant.
* `divergence_smul_transport_eq`: `div((c x + V) q f_*) = transportedKernel c V q` where `V` is
  divergence free (all differentiable `q`, `V`).
* `strainPairing_transport_eq`: the integration by parts (5.69) (all `g`, `q` and divergence-free
  `V` that are `C¹` on the quadrant, with the three integrability hypotheses).

## Relations

The kernel `strainKernel` and the functional `strainAtOrigin` are defined in
`Interfaces/Norms.lean`, and `transportedKernel` in `Interfaces/StrainBudget.lean`. The
divergence theorem on the quadrant with an integrable majorant of the boundary terms is of
PDEAtlas (`PDE/Analysis/Integration/QuadrantDivergence.lean`).

`Stability/StrainForcing.lean` uses `strainPairing_transport_eq` for the bound of the strain
forcing, `Stability/StrainOde.lean` and `Stability/StrainComponents.lean` use the pairing for the
strain equations, and `Stability/StrainIntegrability.lean` and
`Stability/StrainPairingTransport.lean` use the bounds of the kernel. For 3D Euler,
`EulerBlowup/Boundary/Stability/StrainForcingEstimate.lean` uses the integration by parts.

## What stays open

The integrability of both sides and of the majorant are hypotheses of the integration by parts;
`Stability/StrainIntegrability.lean` derives them from pointwise bounds.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter PDE
open scoped Topology

set_option linter.missingDocs true

/-- The pairing `⟨g, q f_*⟩ = ∫_{ℝ²₊₊} q f_* g` of Part I, Section 5.6, with `f_*` the strain
kernel and `q` a weight, for instance `χ_ode` or `1`. -/
def strainPairing (q g : ℝ^2 → ℝ) : ℝ :=
  ∫ y in quadrant, q y * strainKernel y * g y

/-- `c_ω(g q) = -(4/π) ⟨g, q f_*⟩`. -/
theorem strainAtOrigin_mul_eq (q g : ℝ^2 → ℝ) :
    strainAtOrigin (fun y ↦ g y * q y) = -(4 / Real.pi) * strainPairing q g := by
  unfold strainAtOrigin strainPairing
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only; ring)

/-- `c_ω(g) = -(4/π) ⟨g, f_*⟩`. -/
theorem strainAtOrigin_eq (g : ℝ^2 → ℝ) :
    strainAtOrigin g = -(4 / Real.pi) * strainPairing 1 g := by
  rw [← strainAtOrigin_mul_eq]
  simp

/-- The strain kernel is smooth off the origin. -/
theorem contDiffOn_strainKernel {n : ℕ∞} : ContDiffOn ℝ n strainKernel {y | y ≠ 0} := by
  have h4 : strainKernel = fun y : ℝ^2 ↦ y 0 * y 1 / (‖y‖ ^ 2) ^ 2 := by
    funext y
    rw [strainKernel, ← pow_mul]
  rw [h4]
  refine (((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.mul
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff).contDiffOn).div
    ((contDiff_norm_sq ℝ).pow 2).contDiffOn fun y hy ↦ ?_
  exact pow_ne_zero 2 (pow_ne_zero 2 (norm_ne_zero_iff.2 hy))

/-- `f_*(t y) = t⁻² f_*(y)` for `t ≠ 0`. -/
theorem strainKernel_smul {t : ℝ} (ht : t ≠ 0) (y : ℝ^2) :
    strainKernel (t • y) = (t ^ 2)⁻¹ * strainKernel y := by
  unfold strainKernel
  rw [norm_smul, Real.norm_eq_abs, mul_pow, show |t| ^ 4 = (t ^ 2) ^ 2 by
    rw [show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]]
  simp only [PiLp.smul_apply, smul_eq_mul]
  by_cases hy : ‖y‖ = 0
  · simp [hy]
  · field_simp

/-- **Euler's identity for the strain kernel**: `x·∇f_*(x) = -2 f_*(x)` off the origin, so
`div(x f_*) = 2 f_* + x·∇f_* = 0` (Part I (5.69)). -/
theorem advectiveDerivative_id_strainKernel {y : ℝ^2} (hy : y ≠ 0) :
    advectiveDerivative id strainKernel y = -2 * strainKernel y := by
  have hd : DifferentiableAt ℝ strainKernel y :=
    (contDiffOn_strainKernel (n := 1)).differentiableOn one_ne_zero y hy |>.differentiableAt
      (isOpen_ne.mem_nhds hy)
  have h1 : HasDerivAt (fun t : ℝ ↦ strainKernel (t • y)) (fderiv ℝ strainKernel y y) 1 := by
    have hs : HasDerivAt (fun t : ℝ ↦ t • y) y 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
    have hf : HasFDerivAt strainKernel (fderiv ℝ strainKernel ((1 : ℝ) • y)) ((1 : ℝ) • y) := by
      rw [one_smul]; exact hd.hasFDerivAt
    simpa [one_smul, Function.comp_def] using hf.comp_hasDerivAt (1 : ℝ) hs
  have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹ * strainKernel y) (-2 * strainKernel y) 1 := by
    have := ((hasDerivAt_pow 2 (1 : ℝ)).inv (by norm_num)).mul_const (strainKernel y)
    convert this using 1
    norm_num
  have heq : (fun t : ℝ ↦ strainKernel (t • y)) =ᶠ[𝓝 1]
      fun t ↦ (t ^ 2)⁻¹ * strainKernel y := by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with t ht
    exact strainKernel_smul ht y
  unfold advectiveDerivative
  exact h1.unique (h2.congr_of_eventuallyEq heq)

/-- `|f_*(y)| ≤ yⱼ / |y|³` on the quadrant. -/
theorem abs_strainKernel_le_div {y : ℝ^2} (hy : y ∈ quadrant) (j : Fin 2) :
    |strainKernel y| ≤ y j / ‖y‖ ^ 3 := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
  have hj : 0 < y j := by fin_cases j; exacts [hy.1, hy.2]
  have h01 : |y 0 * y 1| ≤ y j * ‖y‖ := by
    rw [abs_mul]
    fin_cases j
    · rw [abs_of_pos hy.1]
      exact mul_le_mul_of_nonneg_left
        ((by simpa using PiLp.norm_apply_le y 1 : |y 1| ≤ ‖y‖)) hy.1.le
    · rw [abs_of_pos hy.2, mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((by simpa using PiLp.norm_apply_le y 0 : |y 0| ≤ ‖y‖)) hy.2.le
  rw [strainKernel, abs_div, abs_of_pos (by positivity : 0 < ‖y‖ ^ 4), div_le_div_iff₀
    (by positivity) (by positivity)]
  calc |y 0 * y 1| * ‖y‖ ^ 3 ≤ y j * ‖y‖ * ‖y‖ ^ 3 := by gcongr
    _ = y j * ‖y‖ ^ 4 := by ring

/-- `div((c x + V) q f_*) = transportedKernel c V q` at a point `y ≠ 0` where `q` and `V` are
differentiable and `div V = 0`. -/
theorem divergence_smul_transport_eq {c : ℝ} {V : ℝ^2 → ℝ^2} {q : ℝ^2 → ℝ} {y : ℝ^2}
    (hy : y ≠ 0) (hq : DifferentiableAt ℝ q y) (hV : DifferentiableAt ℝ V y)
    (hdiv : divergence V y = 0) :
    divergence (fun z ↦ (q z * strainKernel z) • (c • z + V z)) y =
      transportedKernel c V q y := by
  have hk : DifferentiableAt ℝ strainKernel y :=
    (contDiffOn_strainKernel (n := 1)).differentiableOn one_ne_zero y hy |>.differentiableAt
      (isOpen_ne.mem_nhds hy)
  have hh : DifferentiableAt ℝ (fun z ↦ q z * strainKernel z) y := hq.mul hk
  have hVi : ∀ i : Fin 2, DifferentiableAt ℝ (fun z ↦ V z i) y := fun i ↦
    (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).differentiableAt.comp y hV
  have hci : ∀ i : Fin 2, DifferentiableAt ℝ (fun z : ℝ^2 ↦ c * z i + V z i) y := fun i ↦
    ((EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).differentiableAt.const_mul c).add (hVi i)
  have hcomp : ∀ i : Fin 2, (fun z ↦ ((q z * strainKernel z) • (c • z + V z)) i) =
      fun z ↦ (q z * strainKernel z) * (c * z i + V z i) := fun i ↦ by
    funext z
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  have hci' : ∀ i : Fin 2, ∂[i] (fun z : ℝ^2 ↦ c * z i) y = c := fun i ↦ by
    have h : HasFDerivAt (fun z : ℝ^2 ↦ c * z i) (c • (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ)) y :=
      ((EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).hasFDerivAt).const_mul c
    unfold partialDeriv
    rw [h.fderiv]
    simp [EuclideanSpace.proj]
  have hlin : ∀ i : Fin 2, ∂[i] (fun z : ℝ^2 ↦ c * z i + V z i) y = c + ∂[i] (fun z ↦ V z i) y :=
    fun i ↦ by
      rw [partialDeriv_add (f := fun z : ℝ^2 ↦ c * z i) (g := fun z ↦ V z i)
        ((EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).differentiableAt.const_mul c) (hVi i), hci' i]
  have hsplit : ∀ i : Fin 2, ∂[i] (fun z ↦ ((q z * strainKernel z) • (c • z + V z)) i) y =
      (c * y i + V y i) * ∂[i] (fun z ↦ q z * strainKernel z) y +
        q y * strainKernel y * c + q y * strainKernel y * ∂[i] (fun z ↦ V z i) y := fun i ↦ by
    rw [hcomp i, partialDeriv_mul hh (hci i), hlin i]
    ring
  have hprod : ∀ i : Fin 2, ∂[i] (fun z ↦ q z * strainKernel z) y =
      ∂[i] q y * strainKernel y + q y * ∂[i] strainKernel y := fun i ↦ partialDeriv_mul hq hk
  have heuler := advectiveDerivative_id_strainKernel hy
  rw [advectiveDerivative_eq_sum_mul_partialDeriv] at heuler
  unfold divergence at hdiv ⊢
  unfold transportedKernel
  rw [advectiveDerivative_eq_sum_mul_partialDeriv, advectiveDerivative_eq_sum_mul_partialDeriv]
  simp only [Fin.sum_univ_two, id] at hdiv heuler ⊢
  simp only [hsplit, hprod]
  linear_combination (q y * strainKernel y) * hdiv + c * q y * heuler

/-- **Integration by parts of the transport term**, Part I (5.69): for `g`, `q` and a
divergence-free `V` that are `C¹` on the quadrant, `⟨-(c x + V)·∇g, q f_*⟩ = ∫ K g` with
`K = transportedKernel c V q = c f_* (x·∇q) + V·∇(q f_*)`. The hypotheses are the integrability of
both sides and of the majorant `|g| |q| |c x + V| / |x|³`, which removes the boundary terms on the
axes, at the corner and at infinity. After it no derivative of `g` is under the integral, so the
pairing is bounded by pointwise bounds of `g`. Proof: the integration by parts on the quadrant
`PDE.Analysis.integral_quadrant_mul_advectiveDerivative_eq_neg` of PDEAtlas, with
`divergence_smul_transport_eq` for the divergence of `(c x + V) q f_*`; `abs_strainKernel_le_div`
bounds the boundary terms by the majorant. -/
theorem strainPairing_transport_eq {c : ℝ} {V : ℝ^2 → ℝ^2} {q g : ℝ^2 → ℝ}
    (hg : ContDiffOn ℝ 1 g quadrant) (hq : ContDiffOn ℝ 1 q quadrant)
    (hV : ContDiffOn ℝ 1 V quadrant) (hdiv : ∀ y ∈ quadrant, divergence V y = 0)
    (h₁ : IntegrableOn (fun y ↦ q y * strainKernel y *
      advectiveDerivative (fun z ↦ c • z + V z) g y) quadrant)
    (h₂ : IntegrableOn (fun y ↦ transportedKernel c V q y * g y) quadrant)
    (hm : IntegrableOn (fun y ↦ |g y| * |q y| * ‖c • y + V y‖ / ‖y‖ ^ 3) quadrant) :
    strainPairing q (fun y ↦ -advectiveDerivative (fun z ↦ c • z + V z) g y) =
      ∫ y in quadrant, transportedKernel c V q y * g y := by
  have hk : ContDiffOn ℝ 1 strainKernel quadrant :=
    (contDiffOn_strainKernel (n := 1)).mono fun y hy ↦ ne_zero_of_mem_quadrant hy
  have hb : ContDiffOn ℝ 1 (fun z : ℝ^2 ↦ c • z + V z) quadrant :=
    (contDiffOn_id.const_smul c).add hV
  have hdivK : ∀ y ∈ quadrant, g y * divergence (fun z ↦ (q z * strainKernel z) •
      (c • z + V z)) y = transportedKernel c V q y * g y := fun y hy ↦ by
    have hn : quadrant ∈ 𝓝 y := isOpen_quadrant.mem_nhds hy
    rw [divergence_smul_transport_eq (ne_zero_of_mem_quadrant hy)
      ((hq.contDiffAt hn).differentiableAt one_ne_zero)
      ((hV.contDiffAt hn).differentiableAt one_ne_zero) (hdiv y hy), mul_comm]
  have h₂' : IntegrableOn (fun y ↦ g y * divergence (fun z ↦ (q z * strainKernel z) •
      (c • z + V z)) y) quadrant :=
    h₂.congr_fun (fun y hy ↦ (hdivK y hy).symm) isOpen_quadrant.measurableSet
  have hibp : ∫ y in quadrant, q y * strainKernel y *
      advectiveDerivative (fun z ↦ c • z + V z) g y =
      -∫ y in quadrant, g y * divergence (fun z ↦ (q z * strainKernel z) • (c • z + V z)) y :=
    PDE.Analysis.integral_quadrant_mul_advectiveDerivative_eq_neg (g := g)
    (h := fun z ↦ q z * strainKernel z) (V := fun z ↦ c • z + V z) hg (hq.mul hk) hb h₁ h₂' hm
    fun j y hy ↦ by
      have hyj : 0 < y j := by fin_cases j; exacts [hy.1, hy.2]
      have hn : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
      have hbj : |(c • y + V y) j| ≤ ‖c • y + V y‖ := by
        simpa using PiLp.norm_apply_le (c • y + V y) j
      have hkj := abs_strainKernel_le_div hy j
      rw [abs_mul, abs_mul, abs_mul]
      calc |g y| * (|q y| * |strainKernel y|) * |(c • y + V y) j|
          ≤ |g y| * (|q y| * (y j / ‖y‖ ^ 3)) * ‖c • y + V y‖ := by gcongr
        _ = y j * (|g y| * |q y| * ‖c • y + V y‖ / ‖y‖ ^ 3) := by ring
  unfold strainPairing
  rw [setIntegral_congr_fun isOpen_quadrant.measurableSet hdivK] at hibp
  simp only [mul_neg, integral_neg]
  rw [hibp, neg_neg]

end Boussinesq.BoundaryBlowup
