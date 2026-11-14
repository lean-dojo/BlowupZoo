/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Coefficients.Cofactor.Gevrey
public import Euler.Transverse.Packets.Data.Basic

/-!
# Coefficient bounds from the parent deformation

Hypothesis (i) of §3.2 asks for bounds on `F`, `F⁻¹`, `F_t`, `F_tt`, `M` and `H`. For a
volume-preserving parent, `det F = 1` gives `F⁻¹ = cof(F)ᵀ` (§4.1 (ii)), so the
inverse is bounded by `1 + 3C²` from a bound `C` on `F` alone. The strain `M = F_t F⁻¹` and the
pressure Hessian `H = -F_tt F⁻¹` (Jacobi) then inherit bounds with polynomial constants. No bound on
a derivative of the inverse is an input. `inverseBound_le_of_frame`, `frameBound_le_of_frame`,
`frameLower_inv_le_of_frame` and `normalLower_inv_le_of_frame` transfer these bounds to the
frame, inverse and lower bounds recorded in the packet data.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.2 and 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2, 2.1, 3.1 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketCofactor

open Set ContinuousLinearMap Euler.PacketPiola Euler.Gevrey
open scoped ContDiff BoundedContinuousFunction

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup EndSpace := inferInstance
private local instance : NormedSpace ℝ EndSpace := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ EndSpace) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ EndSpace) := inferInstance
private local instance : NormedAddCommGroup C(K, ℝ^3 →ᵇ EndSpace) := inferInstance
private local instance : NormedSpace ℝ C(K, ℝ^3 →ᵇ EndSpace) := inferInstance

/-- A pointwise bound on a smooth time field bounds its path norm. -/
theorem coefficientPath_norm_le (F : SmoothTimeField K ℝ^3 EndSpace)
    (C : ℝ) (hC : 0 ≤ C) (hF : ∀ t x, ‖F.field t x‖ ≤ C) : ‖F.field‖ ≤ C :=
  (ContinuousMap.norm_le F.field hC).2 (fun t ↦ (BoundedContinuousFunction.norm_le hC).2 (hF t))

/-- The zeroth term of a Gevrey majorant bounds the path norm. -/
theorem coefficientPath_norm_le_of_gevrey (F : SmoothTimeField K ℝ^3 EndSpace)
    (R C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n t x, ‖iteratedFDeriv ℝ n (F.field t : ℝ^3 → EndSpace) x‖ ≤ C * majorant R 0 n) :
    ‖F.field‖ ≤ C := by
  apply coefficientPath_norm_le F C hC
  intro t x
  simpa only [norm_iteratedFDeriv_zero, majorant, Nat.zero_add, Nat.factorial_zero,
    Nat.cast_one, pow_zero, mul_one, one_pow] using hF 0 t x

/-- With determinant one, the inverse path is bounded by `1 + 3C²`. -/
theorem coefficientInverse_norm_le (F : SmoothTimeField K ℝ^3 EndSpace)
    (I : C(K, ℝ^3 →ᵇ EndSpace))
    (hdet : ∀ t x, (operatorMatrix (F.field t x)).det = 1)
    (hI : ∀ t x v, I t x (F.field t x v) = v)
    (C : ℝ) (hF : ∀ t x, ‖F.field t x‖ ≤ C) :
    letI : NormedAddCommGroup EndSpace := inferInstance
    letI : NormedSpace ℝ EndSpace := inferInstance
    letI : NormedAddCommGroup (ℝ^3 →ᵇ EndSpace) := inferInstance
    letI : NormedSpace ℝ (ℝ^3 →ᵇ EndSpace) := inferInstance
    letI : NormedAddCommGroup C(K, ℝ^3 →ᵇ EndSpace) := inferInstance
    ‖I‖ ≤ 3*C^2 := by
  apply (ContinuousMap.norm_le I (by positivity)).2
  intro t
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  rw [inverse_eq_adjugate (F.field t x) (I t x) (hdet t x) (hI t x)]
  exact (adjugate_norm _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hF t x) 2) (by norm_num))

/-- With determinant one, the inverse satisfies the Gevrey bound with polynomial amplitude. -/
theorem coefficientInverse_bound (F : SmoothTimeField K ℝ^3 EndSpace)
    (I : C(K, ℝ^3 →ᵇ EndSpace))
    (hdet : ∀ t x, (operatorMatrix (F.field t x)).det = 1)
    (hI : ∀ t x v, I t x (F.field t x v) = v)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hF : ∀ n t x, ‖iteratedFDeriv ℝ n (F.field t : ℝ^3 → EndSpace) x‖ ≤ C * majorant R 0 n)
    (n : ℕ) (t : K) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (I t : ℝ^3 → EndSpace) x‖ ≤ (9*C^2)*majorant R 0 n :=
  inverse_bound (F.field t) (I t) (F.smooth t) (hdet t) (hI t)
    R C hR hC (fun n x ↦ hF n t x) n x

/-- The strain `M = F_t F⁻¹` satisfies the Gevrey bound with polynomial amplitude. -/
theorem coefficientStrain_bound (F F₁ M : SmoothTimeField K ℝ^3 EndSpace)
    (hdet : ∀ t x, (operatorMatrix (F.field t x)).det = 1)
    (h₁ : ∀ t x v, F₁.field t x v = M.field t x (F.field t x v))
    (R C C₁ : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
    (hF : ∀ n t x, ‖iteratedFDeriv ℝ n (F.field t : ℝ^3 → EndSpace) x‖ ≤ C * majorant R 0 n)
    (hF₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (F₁.field t : ℝ^3 → EndSpace) x‖ ≤ C₁ * majorant R 0 n)
    (n : ℕ) (t : K) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (M.field t : ℝ^3 → EndSpace) x‖ ≤ (27*C^2*C₁)*majorant R 0 n :=
  strain_bound (F.field t) (F₁.field t) (M.field t) (F.smooth t) (F₁.smooth t)
    (hdet t) (h₁ t) R C C₁ hR hC hC₁ (fun n x ↦ hF n t x) (fun n x ↦ hF₁ n t x) n x

/-- The pressure Hessian `H = -F_tt F⁻¹` satisfies the Gevrey bound with polynomial amplitude. -/
theorem coefficientCurvature_bound (F F₂ H : SmoothTimeField K ℝ^3 EndSpace)
    (hdet : ∀ t x, (operatorMatrix (F.field t x)).det = 1)
    (h₂ : ∀ t x v, F₂.field t x v = -(H.field t x (F.field t x v)))
    (R C C₂ : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂)
    (hF : ∀ n t x, ‖iteratedFDeriv ℝ n (F.field t : ℝ^3 → EndSpace) x‖ ≤ C * majorant R 0 n)
    (hF₂ : ∀ n t x, ‖iteratedFDeriv ℝ n (F₂.field t : ℝ^3 → EndSpace) x‖ ≤ C₂ * majorant R 0 n)
    (n : ℕ) (t : K) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (H.field t : ℝ^3 → EndSpace) x‖ ≤ (27*C^2*C₂)*majorant R 0 n :=
  curvature_bound (F.field t) (F₂.field t) (H.field t) (F.smooth t) (F₂.smooth t)
    (hdet t) (h₂ t) R C C₂ hR hC hC₂ (fun n x ↦ hF n t x) (fun n x ↦ hF₂ n t x) n x

end Euler.PacketCofactor

namespace Euler.TransversePacketProvider.Data

open Set Euler.PacketCofactor Euler.PacketPiola
open scoped BoundedContinuousFunction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)

/-- The inverse bound of the data is at most `1 + 3C²`. -/
theorem inverseBound_le_of_frame (C : ℝ)
    (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
    (hF : ∀ t x, ‖D.F.field t x‖ ≤ C) : D.inverseBound ≤ 1+3*C^2 := by
  change 1+‖D.FInv.field‖ ≤ 1+3*C^2
  exact add_le_add le_rfl (coefficientInverse_norm_le D.F D.FInv.field hdet D.inverse_left C hF)

/-- The frame bound of the data is at most `1 + C`. -/
theorem frameBound_le_of_frame (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ t x, ‖D.F.field t x‖ ≤ C) : D.frameBound ≤ 1+C := by
  change 1+‖D.F.field‖ ≤ 1+C
  exact add_le_add le_rfl (coefficientPath_norm_le D.F C hC hF)

/-- The inverse of the frame lower bound is at most `(1 + 3C²)²`. -/
theorem frameLower_inv_le_of_frame (C : ℝ)
    (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
    (hF : ∀ t x, ‖D.F.field t x‖ ≤ C) : D.frameLower⁻¹ ≤ (1+3*C^2)^2 := by
  change (D.inverseBound⁻¹^2)⁻¹ ≤ _
  rw [← inv_pow, inv_inv]
  exact pow_le_pow_left₀ D.inverseBound_pos.le (D.inverseBound_le_of_frame C hdet hF) 2

/-- The inverse of the normal lower bound is at most `(1 + C)²`. -/
theorem normalLower_inv_le_of_frame (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ t x, ‖D.F.field t x‖ ≤ C) : D.normalLower⁻¹ ≤ (1+C)^2 := by
  change (D.frameBound⁻¹^2)⁻¹ ≤ _
  rw [← inv_pow, inv_inv]
  exact pow_le_pow_left₀ D.frameBound_pos.le (D.frameBound_le_of_frame C hC hF) 2

end Euler.TransversePacketProvider.Data
