/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Flat.Cutoff
public import NavierStokes.Analysis.Smooth.Covariance

/-!
# Covariance amplitudes across an exponential-flat edge

The positive covariance solve of Proposition 7.5 carries over to a field that switches on through an
exponentially flat edge. The normalized matrix and target are smooth and lie in the strict cone of
`SmoothCovariance`. Column `i` is then multiplied by `edge κᵢ` and the target by `edge σ`, so the
matrix is singular on the half-line `x ≤ 0`. Exact inverse and square-root identities leave a
positive factor `edge (σ - κᵢ)` whenever `κᵢ < σ`; the squared-factor convention `κᵢ = 2 λᵢ` is
covered by `λᵢ < σ / 2`. The identities hold at every real point, including the half-line where the
matrix is singular.

## Main definitions

* `edgeMatrix`, `edgeTarget`: the matrix and target switched on through the edge.
* `inverseCoefficients`, `primaryAmplitude`, `signedAmplitude`: the solved coefficients.

## Main results

* `inverseCoefficients_factor`: exact cancellation of the column exponentials.
* `inverse_reconstruct`: the inverse reconstructs the target at every real point.
* `signed_cross_reconstruct`: the cross covariance of the primary and signed amplitudes.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.5: positive amplitudes for a target with a flat edge weight, extended by zero at the
  shell edges as in Step 3 of its proof.
-/

public section

noncomputable section

namespace NavierStokes.FlatCovariance

open Matrix Set
open FlatCutoff (edge)
open scoped ContDiff Topology

/-- Multiplication of column `j` by its scalar factor `c j`. -/
@[expose] def columns (G : Mat2) (c : Vec2) : Mat2 := fun i j ↦ c j * G i j

/-- The target multiplied by the scalar `r`. -/
@[expose] def scaledTarget (r : ℝ) (T : Vec2) : Vec2 := fun i ↦ r * T i

/-- The edge-degenerate covariance matrix. -/
@[expose] def edgeMatrix (κ : Vec2) (G : ℝ → Mat2) (x : ℝ) : Mat2 :=
  columns (G x) (fun j ↦ edge (κ j) x)

/-- The target multiplied by `edge σ x`. -/
@[expose] def edgeTarget (σ : ℝ) (T : ℝ → Vec2) (x : ℝ) : Vec2 :=
  scaledTarget (edge σ x) (T x)

/-- The matrix-inverse solve, also defined at the zero edge. -/
@[expose] def inverseCoefficients (σ : ℝ) (κ : Vec2) (G : ℝ → Mat2) (T : ℝ → Vec2)
    (x : ℝ) : Vec2 :=
  (edgeMatrix κ G x)⁻¹.mulVec (edgeTarget σ T x)

/-- The primary amplitudes, the positive square roots of the inverse coefficients. -/
@[expose] def primaryAmplitude (σ : ℝ) (κ : Vec2) (G : ℝ → Mat2) (T : ℝ → Vec2)
    (x : ℝ) : Vec2 :=
  fun i ↦ Real.sqrt (inverseCoefficients σ κ G T x i)

/-- The signed covariance update divides by the fixed positive primary. -/
@[expose] def signedAmplitude (σ τ : ℝ) (κ : Vec2) (G : ℝ → Mat2)
    (T R : ℝ → Vec2) (x : ℝ) : Vec2 :=
  fun i ↦ inverseCoefficients τ κ G R x i / (2 * primaryAmplitude σ κ G T x i)

/-- Scaling the columns by `c` multiplies the determinant by `c 0 * c 1`. -/
theorem determinant_columns (G : Mat2) (c : Vec2) :
    (columns G c).det = c 0 * c 1 * G.det := by
  simp only [Matrix.det_fin_two, columns]
  ring

/-- Cramer's formula records the exact effect of individual column factors. -/
theorem weights_columns (G : Mat2) (c : Vec2) (T : Vec2) (r : ℝ)
    (hG : G.det ≠ 0) (hc : ∀ i, c i ≠ 0) (i : Fin 2) :
    SmoothCovariance.weights (columns G c) (scaledTarget r T) i =
      (r / c i) * SmoothCovariance.weights G T i := by
  have hc0 := hc 0
  have hc1 := hc 1
  fin_cases i <;>
    simp only [SmoothCovariance.weights, determinant_columns,
      SmoothCovariance.cramerNumerator, columns, scaledTarget,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one] <;>
    field_simp

/-- For `x > 0` the edge matrix is invertible when the normalized matrix is. -/
private theorem edgeMatrix_det_ne_zero {κ : Vec2} {G : ℝ → Mat2} {x : ℝ}
    (hG : (G x).det ≠ 0) (hx : 0 < x) : (edgeMatrix κ G x).det ≠ 0 := by
  rw [edgeMatrix, determinant_columns]
  exact mul_ne_zero (mul_ne_zero (FlatCutoff.edge_pos _ hx).ne' (FlatCutoff.edge_pos _ hx).ne') hG

/-- On the half-line `x ≤ 0` the inverse coefficients vanish. -/
private theorem inverseCoefficients_of_nonpos (σ : ℝ) (κ : Vec2)
    (G : ℝ → Mat2) (T : ℝ → Vec2) {x : ℝ} (hx : x ≤ 0) :
    inverseCoefficients σ κ G T x = 0 := by
  have ht : edgeTarget σ T x = 0 := by
    ext i
    simp [edgeTarget, scaledTarget, FlatCutoff.edge_of_nonpos σ hx]
  simp [inverseCoefficients, ht]

/-- Exact cancellation of the column exponential in the inverse.
This identity includes the edge and the full zero half-line. -/
private theorem inverseCoefficients_factor (σ : ℝ) (κ : Vec2)
    (G : ℝ → Mat2) (T : ℝ → Vec2) {x : ℝ} (hG : (G x).det ≠ 0) (i : Fin 2) :
    inverseCoefficients σ κ G T x i =
      edge (σ - κ i) x * SmoothCovariance.weights (G x) (T x) i := by
  by_cases hx : x ≤ 0
  · simp [inverseCoefficients_of_nonpos σ κ G T hx,
      FlatCutoff.edge_of_nonpos (σ - κ i) hx]
  · have hp : 0 < x := lt_of_not_ge hx
    have hs := SmoothCovariance.inverse_formula (edgeMatrix κ G x) (edgeTarget σ T x)
      (edgeMatrix_det_ne_zero hG hp)
    change ((edgeMatrix κ G x)⁻¹.mulVec (edgeTarget σ T x)) i = _
    rw [hs]
    dsimp only [edgeMatrix, edgeTarget]
    rw [weights_columns (G x) (fun j ↦ edge (κ j) x) (T x) (edge σ x) hG
      (fun j ↦ ne_of_gt (FlatCutoff.edge_pos (κ j) hp)) i]
    rw [congrFun (FlatCutoff.edge_div_edge σ (κ i)) x]

/-- The inverse still reconstructs its target at every real point, including
the zero half-line where the matrix itself is singular. -/
private theorem inverse_reconstruct (σ : ℝ) (κ : Vec2)
    (G : ℝ → Mat2) (T : ℝ → Vec2) {x : ℝ} (hG : (G x).det ≠ 0) :
    (edgeMatrix κ G x).mulVec (inverseCoefficients σ κ G T x) = edgeTarget σ T x := by
  by_cases hx : x ≤ 0
  · rw [inverseCoefficients_of_nonpos σ κ G T hx, Matrix.mulVec_zero]
    ext i
    simp [edgeTarget, scaledTarget, FlatCutoff.edge_of_nonpos σ hx]
  · have hp : 0 < x := lt_of_not_ge hx
    unfold inverseCoefficients
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (edgeMatrix_det_ne_zero hG hp)),
      Matrix.one_mulVec]

/-- Exact two-sided cross covariance of the primary and signed increment: on the strict cone the
primary amplitudes are positive inside the edge, so `2 aᵢ bᵢ` is the inverse solve for `R`. -/
theorem signed_cross_reconstruct {σ τ : ℝ} {κ : Vec2}
    {G : ℝ → Mat2} {T R : ℝ → Vec2} {x : ℝ}
    (hcone : SmoothCovariance.StrictCone (G x) (T x)) :
    (edgeMatrix κ G x).mulVec
        (fun i ↦ 2 * primaryAmplitude σ κ G T x i * signedAmplitude σ τ κ G T R x i) =
      edgeTarget τ R x := by
  have hcross :
      (fun i ↦ 2 * primaryAmplitude σ κ G T x i * signedAmplitude σ τ κ G T R x i) =
        inverseCoefficients τ κ G R x := by
    funext i
    by_cases hx : x ≤ 0
    · simp [primaryAmplitude, inverseCoefficients_of_nonpos _ κ G _ hx]
    · have ha : primaryAmplitude σ κ G T x i ≠ 0 := by
        refine (Real.sqrt_pos.mpr ?_).ne'
        rw [inverseCoefficients_factor σ κ G T hcone.det_ne_zero i]
        exact mul_pos (FlatCutoff.edge_pos _ (not_le.mp hx)) (hcone.weights_pos i)
      unfold signedAmplitude
      field_simp
  rw [hcross]
  exact inverse_reconstruct τ κ G R hcone.det_ne_zero

end NavierStokes.FlatCovariance
