/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file preserves the public kernel utilities from the former Perturbation
module. The active scalar stability estimates use ReferencePerturbation.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optional variation-of-constants utilities

These definitions and the normalized-Wronskian variation-of-constants theorem
retain the original public interfaces. They are available through the legacy
`Euler.Amplification.Stability.Perturbation` import, while the active proof
imports `ReferencePerturbation` directly.
-/

public noncomputable section

namespace Euler.PacketPerturbation

open Set Filter Real
open scoped Topology

/-- The Wronskian flux of two solutions of `(D u')' = c u` is conserved, the identity (4.25). -/
private theorem flux_wronskian_constant
    {D c u u₁ v v₁ : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (u₁ t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (v₁ t) t)
    (hfu : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ D s * u₁ s) (c t * u t) t)
    (hfv : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ D s * v₁ s) (c t * v t) t) :
    ∀ t ∈ Icc a b,
      u t * (D t * v₁ t) - (D t * u₁ t) * v t =
        u a * (D a * v₁ a) - (D a * u₁ a) * v a := by
  have hw : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ u s * (D s * v₁ s) - (D s * u₁ s) * v s) 0 t := by
    intro t ht
    apply (((hu t ht).mul (hfv t ht)).sub ((hfu t ht).mul (hv t ht))).congr_deriv
    ring
  exact constant_of_has_deriv_right_zero
    (HasDerivAt.continuousOn hw)
    (fun t ht ↦ (hw t (Ico_subset_Icc_self ht)).hasDerivWithinAt)

/-- The Wronskian of a homogeneous solution and a forced solution obeys an
exact first-order forcing identity. -/
private theorem forced_wronskian_derivative
    {D c u u₁ Y Y₁ f g : ℝ → ℝ} {t : ℝ}
    (hu : HasDerivAt u (u₁ t) t)
    (hfu : HasDerivAt (fun s ↦ D s * u₁ s) (c t * u t) t)
    (hY : HasDerivAt Y (Y₁ t + f t) t)
    (hfY : HasDerivAt (fun s ↦ D s * Y₁ s) (c t * Y t + D t * g t) t) :
    HasDerivAt (fun s ↦ u s * (D s * Y₁ s) - (D s * u₁ s) * Y s)
      (D t * (u t * g t - u₁ t * f t)) t := by
  apply ((hu.mul hfY).sub (hfu.mul hY)).congr_deriv
  ring

/-- The integrated forced Wronskian identity. -/
private theorem forced_wronskian_integral
    {D c u u₁ Y Y₁ f g : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (u₁ t) t)
    (hfu : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ D s * u₁ s) (c t * u t) t)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t + f t) t)
    (hfY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ D s * Y₁ s) (c t * Y t + D t * g t) t)
    (hDc : ContinuousOn D (Icc a b)) (hu₁c : ContinuousOn u₁ (Icc a b))
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b)) :
    ∀ t ∈ Icc a b,
      u t * (D t * Y₁ t) - (D t * u₁ t) * Y t =
        u a * (D a * Y₁ a) - (D a * u₁ a) * Y a +
          ∫ s in a..t, D s * (u s * g s - u₁ s * f s) := by
  intro t ht
  have huc : ContinuousOn u (Icc a b) := HasDerivAt.continuousOn hu
  have hcont := hDc.mul ((huc.mul hgc).sub (hu₁c.mul hfc))
  have hsubset : uIcc a t ⊆ Icc a b := uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  have hint := (hcont.mono hsubset).intervalIntegrable (μ := MeasureTheory.volume)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ forced_wronskian_derivative (hu s (hsubset hs)) (hfu s (hsubset hs))
      (hY s (hsubset hs)) (hfY s (hsubset hs))) hint
  linarith

/-- Variation of constants from two homogeneous solutions whose Wronskian
flux is normalized to one. This handles forcing in both state components. -/
theorem forced_variation_of_constants
    {D c u u₁ v v₁ Y Y₁ f g : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (u₁ t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (v₁ t) t)
    (hfu : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ D s * u₁ s) (c t * u t) t)
    (hfv : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ D s * v₁ s) (c t * v t) t)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t + f t) t)
    (hfY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ D s * Y₁ s) (c t * Y t + D t * g t) t)
    (hDc : ContinuousOn D (Icc a b)) (hu₁c : ContinuousOn u₁ (Icc a b))
    (hv₁c : ContinuousOn v₁ (Icc a b))
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hW0 : u a * (D a * v₁ a) - (D a * u₁ a) * v a = 1) :
    ∀ t ∈ Icc a b,
      let A := u a * (D a * Y₁ a) - (D a * u₁ a) * Y a +
        ∫ s in a..t, D s * (u s * g s - u₁ s * f s)
      let B := v a * (D a * Y₁ a) - (D a * v₁ a) * Y a +
        ∫ s in a..t, D s * (v s * g s - v₁ s * f s)
      Y t = v t * A - u t * B ∧ Y₁ t = v₁ t * A - u₁ t * B := by
  intro t ht
  have hWu := forced_wronskian_integral hu hfu hY hfY hDc hu₁c hfc hgc t ht
  have hWv := forced_wronskian_integral hv hfv hY hfY hDc hv₁c hfc hgc t ht
  have hW := flux_wronskian_constant hu hv hfu hfv t ht
  rw [hW0] at hW
  dsimp only
  rw [← hWu, ← hWv]
  constructor
  · nlinarith [congrArg (fun r : ℝ ↦ r * Y t) hW]
  · nlinarith [congrArg (fun r : ℝ ↦ r * Y₁ t) hW]

/-- First displacement component of the scalar fundamental propagator. -/
def kernel11 (D u u₁ v v₁ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  D s * (u t * v₁ s - v t * u₁ s)

/-- First velocity component of the scalar fundamental propagator. -/
def kernel12 (D u v : ℝ → ℝ) (t s : ℝ) : ℝ :=
  D s * (v t * u s - u t * v s)

/-- Second displacement component of the scalar fundamental propagator. -/
def kernel21 (D u₁ v₁ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  D s * (u₁ t * v₁ s - v₁ t * u₁ s)

/-- Second velocity component of the scalar fundamental propagator. -/
def kernel22 (D u u₁ v v₁ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  D s * (v₁ t * u s - u₁ t * v s)

end Euler.PacketPerturbation
