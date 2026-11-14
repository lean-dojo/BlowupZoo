/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Smooth.CovarianceSlots

/-!
# Smooth positive covariance solves

Section 4 and Proposition 7.5 represent the required stress as `T = c₁ v₁ + c₂ v₂` with
`c₁, c₂ > 0`, the columns `v₁, v₂` being the covariance vectors of two pulse families. That
representation is a two-by-two linear solve. The signed areas in Cramer's rule define a strict cone
`StrictCone H T`, equivalent to positivity of both weights. On that cone the weights have positive
square roots, the amplitudes, whose squares reconstruct the target. A compact family has a uniform
positive lower bound for the determinant and the weights, and a uniform radius within which
perturbing both the matrix and the target keeps the weights positive.

## Main definitions

* `weights`: the Cramer solution of the two-by-two system.
* `StrictCone`: the cone of data with positive weights.
* `amplitudes`: the positive square roots of the weights.

## Main results

* `weights_pos_iff`: the strict cone is positivity of both weights.
* `reconstruct_amplitudes`: the squared amplitudes solve `H (a²) = T`.
* `compact_uniform_positive`: uniform lower bounds on a compact family.
* `compact_perturbation_stability`: a uniform perturbation radius on a compact subset of the cone.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.5: the positive solve `y = H⁻¹ T₀,∗` and its square roots `a_σ`, as in Step 2 of its
  proof.
-/

public section

noncomputable section

/-- Real two-by-two matrices, the covariance columns. -/
abbrev NavierStokes.Mat2 := Matrix (Fin 2) (Fin 2) ℝ
/-- Vectors in `ℝ²`, the stress targets. -/
abbrev NavierStokes.Vec2 := Fin 2 → ℝ

namespace NavierStokes.SmoothCovariance

open Matrix Set
open scoped ContDiff Topology

/-- The entrywise sup norm on `Mat2`, the norm of every metric statement in `SmoothCovariance`. -/
local instance : NormedAddCommGroup Mat2 :=
  inferInstanceAs (NormedAddCommGroup (Fin 2 → Fin 2 → ℝ))

/-- A matrix-target pair. -/
abbrev Datum := Mat2 × Vec2

/-- Oriented areas obtained by replacing each column by the target. -/
@[expose] def cramerNumerator (H : Mat2) (T : Vec2) : Vec2 :=
  ![T 0 * H 1 1 - H 0 1 * T 1, H 0 0 * T 1 - T 0 * H 1 0]

/-- Cramer's explicit formula, including Lean's total division convention. -/
@[expose] def weights (H : Mat2) (T : Vec2) : Vec2 :=
  fun i ↦ cramerNumerator H T i / H.det

/-- Both target-column oriented areas have the same nonzero orientation as
the two original columns. The definition uses only polynomial inequalities. -/
def StrictCone (H : Mat2) (T : Vec2) : Prop :=
  0 < cramerNumerator H T 0 * H.det ∧
  0 < cramerNumerator H T 1 * H.det

/-- The positive square roots of the Cramer weights, the pulse amplitudes. -/
@[expose] def amplitudes (H : Mat2) (T : Vec2) : Vec2 :=
  fun i ↦ Real.sqrt (weights H T i)

/-- The strict cone forces a nonzero determinant. -/
theorem StrictCone.det_ne_zero {H : Mat2} {T : Vec2} (h : StrictCone H T) :
    H.det ≠ 0 :=
  (mul_ne_zero_iff.mp (ne_of_gt h.1)).2

/-- Both Cramer weights are positive exactly on the strict cone. -/
theorem weights_pos_iff (H : Mat2) (T : Vec2) :
    (∀ i, 0 < weights H T i) ↔ StrictCone H T := by
  refine ⟨fun h ↦ ⟨mul_pos_iff.mpr (div_pos_iff.mp (h 0)),
    mul_pos_iff.mpr (div_pos_iff.mp (h 1))⟩, fun h i ↦ ?_⟩
  fin_cases i
  exacts [div_pos_iff.mpr (mul_pos_iff.mp h.1), div_pos_iff.mpr (mul_pos_iff.mp h.2)]

/-- On the strict cone each Cramer weight is positive. -/
theorem StrictCone.weights_pos {H : Mat2} {T : Vec2} (h : StrictCone H T) (i : Fin 2) :
    0 < weights H T i :=
  (weights_pos_iff H T).mpr h i

/-- For a nonzero determinant the Cramer weights solve `H w = T`. -/
theorem reconstruct (H : Mat2) (T : Vec2) (hdet : H.det ≠ 0) :
    H.mulVec (weights H T) = T := by
  have hc : H.mulVec (cramerNumerator H T) = H.det • T := by
    ext i
    fin_cases i <;>
      simp [cramerNumerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.det_fin_two] <;> ring
  have hw : weights H T = H.det⁻¹ • cramerNumerator H T := by
    funext i
    simp only [weights, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hw, Matrix.mulVec_smul, hc, smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- For a nonzero determinant the inverse solution equals the Cramer weights. -/
theorem inverse_formula (H : Mat2) (T : Vec2) (hdet : H.det ≠ 0) :
    H⁻¹.mulVec T = weights H T := by
  nth_rw 1 [← reconstruct H T hdet]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

/-- On the strict cone each amplitude is positive. -/
theorem StrictCone.amplitudes_pos {H : Mat2} {T : Vec2}
    (h : StrictCone H T) (i : Fin 2) : 0 < amplitudes H T i :=
  Real.sqrt_pos.mpr (h.weights_pos i)

/-- On the strict cone the squared amplitudes solve `H (a²) = T`. -/
theorem reconstruct_amplitudes {H : Mat2} {T : Vec2} (h : StrictCone H T) :
    H.mulVec (fun i ↦ amplitudes H T i ^ 2) = T := by
  rw [show (fun i ↦ amplitudes H T i ^ 2) = weights H T from
    funext fun i ↦ Real.sq_sqrt (h.weights_pos i).le]
  exact reconstruct H T h.det_ne_zero

/-- The signed-column model lies in the strict cone when `|a t| < b m` and all scales are
positive. -/
theorem signed_model_strictCone {a b sm sp m t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hm : 0 < sm) (hp : 0 < sp)
    (hcone : |a * t| < b * m) :
    StrictCone (Covariance.signedMatrix a b sm sp) (Covariance.target m t) := by
  apply (weights_pos_iff _ _).mp
  rw [← inverse_formula _ _ (Covariance.determinant_ne_zero ha hb hm hp),
    Covariance.inverse_formula m t ha hb hm hp]
  exact Covariance.coefficients_pos ha hb hm hp hcone

section Compact

variable {X : Type*} [TopologicalSpace X]
variable {K : Set X} {H : X → Mat2} {T : X → Vec2}

/-- The determinant of a continuous matrix family is continuous. -/
private theorem continuousOn_determinant
    (hH : ∀ i j, ContinuousOn (fun x ↦ H x i j) K) :
    ContinuousOn (fun x ↦ (H x).det) K := by fun_prop

/-- The Cramer numerators of continuous data are continuous. -/
private theorem continuousOn_numerator
    (hH : ∀ i j, ContinuousOn (fun x ↦ H x i j) K)
    (hT : ∀ i, ContinuousOn (fun x ↦ T x i) K) (i : Fin 2) :
    ContinuousOn (fun x ↦ cramerNumerator (H x) (T x) i) K := by
  fin_cases i
  · simpa [Pi.mul_apply, Pi.sub_apply, cramerNumerator] using
      ((hT 0).fun_mul (hH 1 1)).fun_sub ((hH 0 1).fun_mul (hT 1))
  · simpa [Pi.mul_apply, Pi.sub_apply, cramerNumerator] using
      ((hH 0 0).fun_mul (hT 1)).fun_sub ((hT 0).fun_mul (hH 1 0))

/-- Compactness supplies a common lower bound for the determinant
magnitude and both solution coordinates, including an empty parameter set. -/
theorem compact_uniform_positive (hK : IsCompact K)
    (hH : ∀ i j, ContinuousOn (fun x ↦ H x i j) K)
    (hT : ∀ i, ContinuousOn (fun x ↦ T x i) K)
    (hcone : ∀ x ∈ K, StrictCone (H x) (T x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K,
      δ ≤ |(H x).det| ∧ ∀ i, δ ≤ weights (H x) (T x) i := by
  have hw (i : Fin 2) : ContinuousOn (fun x ↦ weights (H x) (T x) i) K :=
    (continuousOn_numerator hH hT i).div (continuousOn_determinant hH) fun x hx ↦
      (hcone x hx).det_ne_zero
  let margin : X → ℝ := fun x ↦ min |(H x).det|
    (min (weights (H x) (T x) 0) (weights (H x) (T x) 1))
  have hm : ContinuousOn margin K :=
    continuous_min.comp_continuousOn ((continuousOn_determinant hH).abs.prodMk
      (continuous_min.comp_continuousOn ((hw 0).prodMk (hw 1))))
  obtain ⟨δ, hδ, hbound⟩ := hK.exists_forall_le' hm fun x hx ↦
    lt_min (abs_pos.mpr ((hcone x hx).det_ne_zero))
      (lt_min ((hcone x hx).weights_pos 0) ((hcone x hx).weights_pos 1))
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  refine ⟨(hbound x hx).trans (min_le_left _ _), fun i ↦ ?_⟩
  fin_cases i
  exacts [(hbound x hx).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (hbound x hx).trans ((min_le_right _ _).trans (min_le_right _ _))]

end Compact

/-- The strict area inequalities define an open set of matrix-target pairs. -/
def strictConeRegion : Set Datum := {z | StrictCone z.1 z.2}

/-- The strict cone region is open in the space of matrix-target pairs. -/
private theorem isOpen_strictConeRegion : IsOpen strictConeRegion := by
  have hH : ∀ i j, Continuous (fun z : Datum ↦ z.1 i j) := fun i j ↦
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have hT : ∀ i, Continuous (fun z : Datum ↦ z.2 i) := fun i ↦
    (continuous_apply i).comp continuous_snd
  have hd : Continuous (fun z : Datum ↦ z.1.det) :=
    continuousOn_univ.mp (continuousOn_determinant fun i j ↦ (hH i j).continuousOn)
  have hn (i) : Continuous (fun z : Datum ↦ cramerNumerator z.1 z.2 i) :=
    continuousOn_univ.mp (continuousOn_numerator
      (fun i j ↦ (hH i j).continuousOn) (fun i ↦ (hT i).continuousOn) i)
  exact (isOpen_lt continuous_const ((hn 0).fun_mul hd)).inter
    (isOpen_lt continuous_const ((hn 1).fun_mul hd))

/-- A single positive perturbation radius works for every datum in a compact
subset of the strict cone. The perturbed data may be arbitrary matrices. -/
theorem compact_perturbation_stability {S : Set Datum} (hS : IsCompact S)
    (hcone : S ⊆ strictConeRegion) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ S, ∀ z' : Datum,
      dist z' z ≤ ρ → StrictCone z'.1 z'.2 := by
  obtain ⟨ρ, hρ, hsub⟩ :=
    hS.exists_cthickening_subset_open isOpen_strictConeRegion hcone
  exact ⟨ρ, hρ, fun z hz z' hdist ↦
    hsub (Metric.mem_cthickening_of_dist_le z' z ρ S hz hdist)⟩

end NavierStokes.SmoothCovariance
