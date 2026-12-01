/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.TwoScale
import AffineCore.Skeleton.Proofs.TwoScale.MaterialDerivLift
import AffineCore.Skeleton.Proofs.Planar.OwnedOmegaNatural

/-!
# Lemma 2.3, part I2: the Poisson bracket in natural coordinates

For lifts `y ↦ Ψ (t, N ⟪M⁻ᵀ p, y⟫, M⁻¹ y)` with `M` of determinant one, the bracket `∇^⊥ψ · ∇φ` of
two lifted functions is the lift of `brN N p Ψ Φ`, which is `N` times the phase-envelope bracket
`Js p` plus the envelope bracket `brA`. The result is `BracketLiftStatement.proof`. It is the
identity behind the transport term of the vorticity and temperature equations of a layer.
-/

public section

noncomputable section

open Real Set InnerProductSpace
open BoussinesqBlowup

namespace AffineCore.TwoScale

open AffineCore.CascadeClasses (dd dirA natural dperp Js brA)

namespace BracketLiftStatement

/-- The partial derivative `∂_i` of a lift at a fixed time is
`N ζ_i ∂_S Φ + ∑ₖ (M⁻¹ e_i)ₖ ∂_{A k} Φ` at the natural point, for `Φ` of class `C^1` near it. -/
private theorem pd_natural (N : ℝ) (ζ : R2) (Minv : Mat2) (U : Set (ℝ × ℝ × R2))
    (Φ : ℝ × ℝ × R2 → ℝ) (t : ℝ) (x : R2) (i : Fin 2)
    (hU : IsOpen U) (hz : (t, N * inner ℝ ζ x, Minv x) ∈ U) (hΦ : ContDiffOn ℝ 1 Φ U) :
    pd i (fun y ↦ natural N (fun _ ↦ ζ) (fun _ ↦ Minv) Φ (t, y)) x
      = N * ζ i * dS Φ (t, N * inner ℝ ζ x, Minv x)
        + ∑ k : Fin 2, (Minv (e i)) k * dA k Φ (t, N * inner ℝ ζ x, Minv x) := by
  have hi : inner ℝ ζ (e i) = ζ i := by
    unfold e
    rw [EuclideanSpace.inner_single_right]
    simp
  unfold pd
  rw [TwoScale.MaterialDerivLiftStatement.fderiv_natural_apply N ζ Minv U Φ t x (e i) hU hz hΦ, hi]

/-- Coordinate `i` of the covector `M⁻ᵀ p` is `(M⁻¹)₀ᵢ p₀ + (M⁻¹)₁ᵢ p₁`. -/
private theorem covec_coord (Minv : Mat2) (p : R2) (i : Fin 2) :
    covec Minv p i = Mat2.entry Minv 0 i * p 0 + Mat2.entry Minv 1 i * p 1 :=
  AffineCore.Planar.OwnedOmegaNaturalStatement.covec_coord Minv p i

end BracketLiftStatement

open TwoScale.BracketLiftStatement in
/-- Lemma 2.3 (I2). Under `TransferData` (two-sided inverse, `det M = 1`, natural point in the open
set `U`) and `C^1` profiles, `⟪∇^⊥ ψ, ∇ φ⟫` of the lifts equals `brN N p Ψ Φ` at the natural point.
The determinant condition is what makes the envelope bracket come out with no extra factor. -/
theorem BracketLiftStatement.proof : BracketLiftStatement := by
  intro M Minv p N U Ψ Φ t x hT hΨ hΦ
  obtain ⟨hinv, hdet, hU, hz⟩ := hT
  have hXΨ := fun i ↦ pd_natural N (covec Minv p) Minv U Ψ t x i hU hz hΨ
  have hXΦ := fun i ↦ pd_natural N (covec Minv p) Minv U Φ t x i hU hz hΦ
  have hd : Mat2.entry Minv 0 0 * Mat2.entry Minv 1 1 - Mat2.entry Minv 0 1 *
      Mat2.entry Minv 1 0 = 1 :=
    AffineCore.Planar.OwnedOmegaNaturalStatement.det_inv_eq_one M Minv hinv hdet
  rw [inner_coord]
  unfold perpGrad
  simp only [Fin.sum_univ_two, hXΨ, hXΦ, (BoussinesqBlowup.e_comb_apply _ _).1,
      (BoussinesqBlowup.e_comb_apply _ _).2]
  unfold brN Js brA
  simp only [dd_s_eq_dS, dd_a_eq_dA]
  rw [AffineCore.Planar.OwnedOmegaNaturalStatement.dperp_eq,
      AffineCore.Planar.OwnedOmegaNaturalStatement.dperp_eq]
  simp only [covec_coord]
  unfold Mat2.entry at hd ⊢
  linear_combination (N * (dS Ψ (t, N * inner ℝ (covec Minv p) x, Minv x)
        * (-(p 1) * dA 0 Φ (t, N * inner ℝ (covec Minv p) x, Minv x)
            + p 0 * dA 1 Φ (t, N * inner ℝ (covec Minv p) x, Minv x))
      - dS Φ (t, N * inner ℝ (covec Minv p) x, Minv x)
        * (-(p 1) * dA 0 Ψ (t, N * inner ℝ (covec Minv p) x, Minv x)
            + p 0 * dA 1 Ψ (t, N * inner ℝ (covec Minv p) x, Minv x)))
    + (-(dA 1 Ψ (t, N * inner ℝ (covec Minv p) x, Minv x)
          * dA 0 Φ (t, N * inner ℝ (covec Minv p) x, Minv x))
        + dA 0 Ψ (t, N * inner ℝ (covec Minv p) x, Minv x)
          * dA 1 Φ (t, N * inner ℝ (covec Minv p) x, Minv x))) * hd

end AffineCore.TwoScale
