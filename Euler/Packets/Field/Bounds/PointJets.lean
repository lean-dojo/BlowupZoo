/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import CAS.Notation

public import Euler.Packets.Grades.Finite.Support
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Positivity.Finset

/-!
# Grade expansion of the packet momentum residual

The momentum equation of the normalized packet has a slow part `∂ₜu + M u + F⁻ᵀ∇p + (F⁻¹u)·∇u`
and a fast part `κ⁻¹ (∂_θ p m + ⟨m, u⟩ ∂_θ u)` that loses one power of `κ`. Inserting the finite
expansions `u = ∑ κⁿ uₙ`, `p = ∑ κⁿ pₙ` gives a polynomial in `κ` whose coefficients are the
grade equations of §3. The algebra is proved for abstract linear and bilinear operators, and then
instantiated with value and first-derivative jets at a space-time point. No Euler solve is
assumed here.

## Main definitions

* `Euler.PacketResidual.residual`, `Euler.PacketResidual.coefficient`: the momentum residual of
  finite expansions and its grade coefficients.
* `Euler.PacketPointJets.linearPart`, `Euler.PacketPointJets.slowPressure`,
  `Euler.PacketPointJets.fastPressure`, `Euler.PacketPointJets.slowAdvection`,
  `Euler.PacketPointJets.fastAdvection`: the packet operators on first jets.

## Main results

* `Euler.PacketResidual.residual_eq_evaluate`: the residual is the polynomial of its coefficients.
* `Euler.PacketResidual.packet_residual_eq_tail`: after cancellation of the low grades, only the
  grades `N + 1` to `2N + 2` remain.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 9 to 13.
-/

public section

noncomputable section

namespace Euler.PacketResidual

open Finset Euler.FiniteGrades

variable {V Q W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup Q] [Module ℝ Q] [AddCommGroup W] [Module ℝ W]

/-- The momentum residual of finite expansions `u`, `p` with slow operators `L, G, B` and fast
operators `H, C`. -/
@[expose] def residual (M : ℕ) (κ : ℝ) (L : V →ₗ[ℝ] W) (G H : Q →ₗ[ℝ] W)
    (B C : V →ₗ[ℝ] V →ₗ[ℝ] W) (u : ℕ → V) (p : ℕ → Q) : W :=
  L (evaluate M κ u) + G (evaluate M κ p) + κ⁻¹ • H (evaluate M κ p) +
    B (evaluate M κ u) (evaluate M κ u) + κ⁻¹ • C (evaluate M κ u) (evaluate M κ u)

/-- The grade `n` coefficient of the momentum residual; the fast terms are shifted down by one
grade. -/
@[expose] def coefficient (M : ℕ) (L : V →ₗ[ℝ] W) (G H : Q →ₗ[ℝ] W)
    (B C : V →ₗ[ℝ] V →ₗ[ℝ] W) (u : ℕ → V) (p : ℕ → Q) (n : ℕ) : W :=
  truncate M (fun j ↦ L (u j)) n + truncate M (fun j ↦ G (p j)) n +
    shiftDown M (fun j ↦ H (p j)) n + convolution M B u u n +
    shiftDown (2*M) (convolution M C u u) n

/-- When `u 0 = 0` and `H (p 0) = 0`, the fast terms lose one grade without producing a negative
one, and the residual is the polynomial `∑_{n ≤ 2M} κⁿ cₙ` of its grade coefficients. -/
private theorem residual_eq_evaluate (M : ℕ) (κ : ℝ) (hκ : κ ≠ 0)
    (L : V →ₗ[ℝ] W) (G H : Q →ₗ[ℝ] W) (B C : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (u : ℕ → V) (p : ℕ → Q) (hu : u 0 = 0) (hp : H (p 0) = 0) :
    residual M κ L G H B C u p = evaluate (2*M) κ (coefficient M L G H B C u p) := by
  have hL := evaluate_truncate_extend M (2*M) (by omega) κ (fun j ↦ L (u j))
  have hG := evaluate_truncate_extend M (2*M) (by omega) κ (fun j ↦ G (p j))
  have hH := inverse_evaluate_shiftDown_extend M (2*M) (by omega) κ hκ (fun j ↦ H (p j)) hp
  have hC := inverse_evaluate_shiftDown (2*M) κ hκ (convolution M C u u)
    (convolution_zero M C u u hu)
  unfold residual
  rw [bilinear_evaluate M κ B u u, bilinear_evaluate M κ C u u]
  rw [map_evaluate M κ L u, map_evaluate M κ G p, map_evaluate M κ H p]
  rw [← hL, ← hG, hH, hC]
  simp only [coefficient, evaluate, smul_add, sum_add_distrib]

/-- If the coefficients below grade `K` vanish, the residual is the sum over the grades `K`
to `2M`. -/
private theorem residual_eq_tail (M K : ℕ) (κ : ℝ) (hκ : κ ≠ 0)
    (L : V →ₗ[ℝ] W) (G H : Q →ₗ[ℝ] W) (B C : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (u : ℕ → V) (p : ℕ → Q) (hu : u 0 = 0) (hp : H (p 0) = 0)
    (hcancel : ∀ n < K, coefficient M L G H B C u p n = 0) :
    residual M κ L G H B C u p =
      ∑ n ∈ Ico K (2*M+1), κ^n • coefficient M L G H B C u p n := by
  rw [residual_eq_evaluate M κ hκ L G H B C u p hu hp]
  exact evaluate_eq_tail (2*M) K κ _ hcancel

/-- For `N` profiles plus the last divergence corrector, cancellation of the grades up to `N`
leaves the grades `N + 1` to `2N + 2`. -/
theorem packet_residual_eq_tail (N : ℕ) (κ : ℝ) (hκ : κ ≠ 0)
    (L : V →ₗ[ℝ] W) (G H : Q →ₗ[ℝ] W) (B C : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (u : ℕ → V) (p : ℕ → Q) (hu : u 0 = 0) (hp : H (p 0) = 0)
    (hcancel : ∀ n ≤ N, coefficient (N + 1) L G H B C u p n = 0) :
    residual (N+1) κ L G H B C u p =
      ∑ n ∈ Ico (N+1) (2*N+3), κ^n • coefficient (N+1) L G H B C u p n := by
  have h := residual_eq_tail (N+1) (N+1) κ hκ L G H B C u p hu hp
    (fun n hn ↦ hcancel n (by omega))
  simpa only [show 2*(N+1)+1 = 2*N+3 by omega] using h

end Euler.PacketResidual

end

/-! The linear and bilinear packet operators on space-time value/derivative jets. -/

noncomputable section

namespace Euler.PacketPointJets

open InnerProductSpace Euler.FiniteGrades

/-- The space-time-angle domain `(t, x, θ)`. -/
abbrev Domain := ℝ × (ℝ^3 × ℝ)
/-- The value and first derivative of a function on `Domain`. -/
abbrev Jet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E × (Domain →L[ℝ] E)
/-- First jets of vector fields. -/
abbrev VectorJet := Jet ℝ^3
/-- First jets of scalar fields. -/
abbrev ScalarJet := Jet ℝ

/-- The unit time direction in `Domain`. -/
@[expose] def timeDirection : Domain := (1, (0, 0))
/-- The unit angle direction in `Domain`. -/
@[expose] def angleDirection : Domain := (0, (0, 1))

/-- The inclusion of `ℝ^3` into the spatial slot of `Domain`. -/
@[expose] def spatialInjection : ℝ^3 →L[ℝ] Domain :=
  (0 : ℝ^3 →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℝ^3).prod (0 : ℝ^3 →L[ℝ] ℝ))

/-- The linear slow term `∂ₜu + M u` on vector jets. -/
@[expose] def linearPart (M : ℝ^3 →L[ℝ] ℝ^3) : VectorJet →ₗ[ℝ] ℝ^3 where
  toFun J := J.2 timeDirection + M J.1
  map_add' J K := by simp [add_add_add_comm]
  map_smul' c J := by simp [smul_add]

/-- The slow pressure gradient `F⁻ᵀ ∇ₓp` on scalar jets. -/
@[expose] def slowPressure (FInv : ℝ^3 →L[ℝ] ℝ^3) : ScalarJet →ₗ[ℝ] ℝ^3 where
  toFun J := FInv.adjoint ((toDual ℝ ℝ^3).symm (J.2.comp spatialInjection))
  map_add' J K := by simp [ContinuousLinearMap.add_comp]
  map_smul' c J := by simp [ContinuousLinearMap.smul_comp]

/-- The fast pressure term `∂_θ p · m` on scalar jets. -/
@[expose] def fastPressure (m : ℝ^3) : ScalarJet →ₗ[ℝ] ℝ^3 where
  toFun J := J.2 angleDirection • m
  map_add' J K := by simp [add_smul]
  map_smul' c J := by simp [smul_smul]

/-- The slow advection `(F⁻¹u)·∇ₓ v` on pairs of vector jets. -/
@[expose] def slowAdvection (FInv : ℝ^3 →L[ℝ] ℝ^3) : VectorJet →ₗ[ℝ] VectorJet →ₗ[ℝ] ℝ^3 where
  toFun J :=
    { toFun := fun K ↦ K.2 (spatialInjection (FInv J.1))
      map_add' K H := by simp
      map_smul' c K := by simp }
  map_add' J K := by
    apply LinearMap.ext
    intro H
    simp
  map_smul' c J := by
    apply LinearMap.ext
    intro K
    simp

/-- The fast advection `⟨m, u⟩ ∂_θ v` on pairs of vector jets. -/
@[expose] def fastAdvection (m : ℝ^3) : VectorJet →ₗ[ℝ] VectorJet →ₗ[ℝ] ℝ^3 where
  toFun J :=
    { toFun := fun K ↦ ⟪m, J.1⟫_ℝ • K.2 angleDirection
      map_add' K H := by simp [smul_add]
      map_smul' c K := by simp [smul_smul, mul_comm] }
  map_add' J K := by
    apply LinearMap.ext
    intro H
    simp [inner_add_right, add_smul]
  map_smul' c J := by
    apply LinearMap.ext
    intro K
    simp [inner_smul_right, smul_smul]

/-- The finite packet sum `∑ₙ κⁿ uₙ(z)` through degree `M`. -/
@[expose] def fieldSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℕ) (κ : ℝ) (u : ℕ → Domain → E) (z : Domain) : E :=
  evaluate M κ (fun n ↦ u n z)

end Euler.PacketPointJets

end
