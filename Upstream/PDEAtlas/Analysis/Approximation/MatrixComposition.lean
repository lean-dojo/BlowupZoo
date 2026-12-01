/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Approximation.MatrixRectangle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The cell estimate of Section 7.4 for sums and reparametrizations of matrix functions

## Motivation

The estimate of Section 7.4 of Hou, Wang and Yang (arXiv:2509.25116v3, pp. 67-68) bounds the
quadratic form of a symmetric matrix function on a cell by its values at the corners and the
Frobenius norms of its two pure second derivatives (`MatrixCellBound`). Inside the ball of
(4.71) the matrix is `G(β, θ) + Q(κ tan β, θ)`: a matrix of tables plus a matrix of
trigonometric sums in another radial variable. Does the estimate apply to such a sum, and with
which bounds?

## The idea

`MatrixCellBound` asks for derivatives and Frobenius bounds on one cell only, so it is closed
under two operations. For a sum the bounds add, by the triangle inequality of the Frobenius
norm. For a reparametrization `u ↦ S (φ u) θ` of the first variable the second derivative is
`S_tt φ'² + S_t φ''`, so the bound is `F₂ P₁ + F₁ P₂` with a bound `F₁` of the first derivative
of `S`, `φ'² ≤ P₁` and `|φ''| ≤ P₂`. For `φ = κ tan` on `[a, b] ⊂ [0, π/2)` the derivatives are
`κ (1 + tan²)` and `κ (2 tan + 2 tan³)`, both increasing, so `tan b ≤ T` gives the bound. On a
rectangle with a uniform grid the estimate then holds for any matrix function that has a
`MatrixCellBound` on every cell.

## Main results

* `sum_sum_sq_mul_add_mul_le`, `sum_sum_sq_add_le` (all real matrices): the Frobenius norm of
  `p A + q B` is at most `D P + E R` when those of `A`, `B` are at most `D`, `E` and `|p| ≤ P`,
  `|q| ≤ R`; the triangle inequality in the squared form.
* `MatrixCellBound.add` (all matrix functions on a cell): the sum of two matrix functions, with
  the sums of the bounds.
* `MatrixCellBound.comp_left` (all matrix functions, all reparametrizations with two
  derivatives inside the cell): the bound `(F₂ P₁ + F₁ P₂, Dθθ)`.
* `MatrixCellBound.comp_const_mul_tan` (all `κ > 0`, all cells `[a, b] ⊂ [0, π/2)`): the case
  `φ = κ tan`, with the bound `F₂ (κ (1 + T²))² + F₁ κ (2T + 2T³)` for `tan b ≤ T`.
* `le_dotProduct_mulVec_of_uniform_cells` (all matrix functions with a `MatrixCellBound` on
  every cell of a uniform grid): the lower bound of the form on the rectangle.
* `TrigMatrix.le_dotProduct_mulVec_add_comp_tan_of_grid` (all pairs `G`, `S` of matrices of
  trigonometric sums, all `κ > 0`, all bands `[a, a + n₀ k₀] ⊂ [0, π/2)` with a uniform grid):
  the lower bound of the form of `G(β, θ) + S(κ tan β, θ)` from its values at the nodes, with
  the cost `((D₀ + F₂ (κ (1 + T²))² + F₁ κ (2T + 2T³)) k₀² + (D₁ + E₁) k₁²) / 8`.

## Relations

`MatrixCellBound` and `MatrixCellBound.le_dotProduct_mulVec` are those of
`MatrixInterpolation.lean`; `TrigMatrix.matrixCellBound` (`MatrixRectangle.lean`) gives the
bound for a matrix of trigonometric sums, and `TrigMatrix.le_dotProduct_mulVec_of_grid` is
`le_dotProduct_mulVec_of_uniform_cells` for such a matrix, with the same proof. `comp_left` is
the matrix form of PDEAtlas's `TrigPoly2.abs_eval_comp_sub_bilinearInterpolant_le`, with
hypotheses on the cell only, since the tangent has no derivative at `π/2`. The bound of
`comp_const_mul_tan` is the expression of `PDE.Analysis.faaDiBrunoBound_const_mul_tan_two`
(`TanDerivBounds.lean`). The Cauchy-Schwarz step is that of SymLean's
`CAS.Analysis.Matrix.abs_quadForm_le_of_frobenius`; the triangle inequality is that of Mathlib's
Frobenius norm of a matrix, in the squared form that `MatrixCellBound` uses. In PDEAtlas `add`,
`comp_left` and the two Frobenius lemmas belong in `MatrixInterpolation`, and the grid lemma in
`MatrixRectangle`.

## What stays open

`add` and `comp_const_mul_tan` are used by BlowupZoo's certificate of the bound (4.71) inside
the ball, on one rectangle of the mesh of `Q` at a time. The two grid lemmas,
`le_dotProduct_mulVec_of_uniform_cells` and the band lemma, have no user. Their upper twins
are not stated. The band lemma takes the bound `F₁` of the first derivative of `S` as a
hypothesis on `deriv`.
-/

@[expose] public section

open Set Finset Matrix

namespace PDE.Analysis.Approximation

variable {ι : Type*} [Fintype ι]

/-! ### The Frobenius norm of a combination of two matrices -/

/-- **The Frobenius norm of `p A + q B`.** If the Frobenius norms of `A` and `B` are at most
`D` and `E`, and `|p| ≤ P`, `|q| ≤ R`, then the Frobenius norm of `p A + q B` is at most
`D P + E R`. The mixed sum is bounded by Cauchy-Schwarz over all index pairs. -/
theorem sum_sum_sq_mul_add_mul_le {A B : Matrix ι ι ℝ} {D E p q P R : ℝ} (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hA : ∑ i, ∑ j, A i j ^ 2 ≤ D ^ 2) (hB : ∑ i, ∑ j, B i j ^ 2 ≤ E ^ 2)
    (hp : |p| ≤ P) (hq : |q| ≤ R) :
    ∑ i, ∑ j, (A i j * p + B i j * q) ^ 2 ≤ (D * P + E * R) ^ 2 := by
  have hA0 : 0 ≤ ∑ i, ∑ j, A i j ^ 2 := sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ sq_nonneg _
  have hB0 : 0 ≤ ∑ i, ∑ j, B i j ^ 2 := sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ sq_nonneg _
  have hP : 0 ≤ P := (abs_nonneg p).trans hp
  have hR : 0 ≤ R := (abs_nonneg q).trans hq
  -- Cauchy-Schwarz over all pairs of indices
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (ι × ι)))
    (f := fun k ↦ A k.1 k.2) (g := fun k ↦ B k.1 k.2)
  simp only [← Finset.univ_product_univ, Finset.sum_product] at hcs
  have hx : |∑ i, ∑ j, A i j * B i j| ≤ D * E := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hD hE)).mp
    rw [sq_abs, mul_pow]
    exact hcs.trans (mul_le_mul hA hB hB0 (sq_nonneg D))
  have hexp : ∑ i, ∑ j, (A i j * p + B i j * q) ^ 2 =
      p ^ 2 * (∑ i, ∑ j, A i j ^ 2) + 2 * (p * q) * (∑ i, ∑ j, A i j * B i j) +
        q ^ 2 * ∑ i, ∑ j, B i j ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have hp2 : p ^ 2 ≤ P ^ 2 := by
    rw [← sq_abs p]
    exact pow_le_pow_left₀ (abs_nonneg p) hp 2
  have hq2 : q ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs q]
    exact pow_le_pow_left₀ (abs_nonneg q) hq 2
  have h1 : p ^ 2 * (∑ i, ∑ j, A i j ^ 2) ≤ P ^ 2 * D ^ 2 :=
    mul_le_mul hp2 hA hA0 (sq_nonneg P)
  have h2 : q ^ 2 * (∑ i, ∑ j, B i j ^ 2) ≤ R ^ 2 * E ^ 2 :=
    mul_le_mul hq2 hB hB0 (sq_nonneg R)
  have h3 : (p * q) * (∑ i, ∑ j, A i j * B i j) ≤ (P * R) * (D * E) :=
    (le_abs_self _).trans (by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hp hq (abs_nonneg q) hP) hx (abs_nonneg _)
        (mul_nonneg hP hR))
  rw [hexp]
  nlinarith [h1, h2, h3]

/-- **The triangle inequality of the Frobenius norm**, in the form of `MatrixCellBound`. -/
theorem sum_sum_sq_add_le {A B : Matrix ι ι ℝ} {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hA : ∑ i, ∑ j, A i j ^ 2 ≤ D ^ 2) (hB : ∑ i, ∑ j, B i j ^ 2 ≤ E ^ 2) :
    ∑ i, ∑ j, (A + B) i j ^ 2 ≤ (D + E) ^ 2 := by
  have h := sum_sum_sq_mul_add_mul_le hD hE hA hB (p := 1) (q := 1) (P := 1) (R := 1)
    abs_one.le abs_one.le
  simpa only [mul_one, Matrix.add_apply] using h

namespace MatrixCellBound

variable {Q Qs Qss Qθ Qθθ R Rs Rss Rθ Rθθ : ℝ → ℝ → Matrix ι ι ℝ}
  {a b c d Dss Dθθ Ess Eθθ : ℝ}

/-! ### The sum of two matrix functions -/

/-- **The sum of two matrix functions on a cell.** If `Q` and `R` satisfy `MatrixCellBound` on
the same cell with the bounds `(Dss, Dθθ)` and `(Ess, Eθθ)`, then `Q + R` satisfies it with the
sums of the derivatives and the bounds `(Dss + Ess, Dθθ + Eθθ)`. -/
theorem add (hQ : MatrixCellBound Q Qs Qss Qθ Qθθ a b c d Dss Dθθ)
    (hR : MatrixCellBound R Rs Rss Rθ Rθθ a b c d Ess Eθθ) :
    MatrixCellBound (fun s θ ↦ Q s θ + R s θ) (fun s θ ↦ Qs s θ + Rs s θ)
      (fun s θ ↦ Qss s θ + Rss s θ) (fun s θ ↦ Qθ s θ + Rθ s θ)
      (fun s θ ↦ Qθθ s θ + Rθθ s θ) a b c d (Dss + Ess) (Dθθ + Eθθ) where
  -- `(A + B) i j` is `A i j + B i j` by `rfl`; the `change` lines state the entries
  contS i j θ hθ := by
    change ContinuousOn (fun s ↦ Q s θ i j + R s θ i j) (Set.Icc a b)
    exact (hQ.contS i j θ hθ).add (hR.contS i j θ hθ)
  derivS i j θ hθ s hs := by
    change HasDerivAt (fun z ↦ Q z θ i j + R z θ i j) (Qs s θ i j + Rs s θ i j) s
    exact (hQ.derivS i j θ hθ s hs).add (hR.derivS i j θ hθ s hs)
  derivSS i j θ hθ s hs := by
    change HasDerivAt (fun z ↦ Qs z θ i j + Rs z θ i j) (Qss s θ i j + Rss s θ i j) s
    exact (hQ.derivSS i j θ hθ s hs).add (hR.derivSS i j θ hθ s hs)
  boundS θ hθ s hs :=
    sum_sum_sq_add_le hQ.nonnegS hR.nonnegS (hQ.boundS θ hθ s hs) (hR.boundS θ hθ s hs)
  contθ i j s hs := by
    change ContinuousOn (fun θ ↦ Q s θ i j + R s θ i j) (Set.Icc c d)
    exact (hQ.contθ i j s hs).add (hR.contθ i j s hs)
  derivθ i j s hs θ hθ := by
    change HasDerivAt (fun z ↦ Q s z i j + R s z i j) (Qθ s θ i j + Rθ s θ i j) θ
    exact (hQ.derivθ i j s hs θ hθ).add (hR.derivθ i j s hs θ hθ)
  derivθθ i j s hs θ hθ := by
    change HasDerivAt (fun z ↦ Qθ s z i j + Rθ s z i j) (Qθθ s θ i j + Rθθ s θ i j) θ
    exact (hQ.derivθθ i j s hs θ hθ).add (hR.derivθθ i j s hs θ hθ)
  boundθ s hs θ hθ :=
    sum_sum_sq_add_le hQ.nonnegθ hR.nonnegθ (hQ.boundθ s hs θ hθ) (hR.boundθ s hs θ hθ)
  nonnegS := add_nonneg hQ.nonnegS hR.nonnegS
  nonnegθ := add_nonneg hQ.nonnegθ hR.nonnegθ

/-! ### A reparametrization of the first variable -/

variable {S St Stt Sθ Sθθ : ℝ → ℝ → Matrix ι ι ℝ} {φ φ' φ'' : ℝ → ℝ}
  {a' b' F₁ F₂ P₁ P₂ : ℝ}

/-- **A matrix function along a reparametrization of its first variable.** Let `S` satisfy
`MatrixCellBound` on the cell `[a', b'] × [c, d]` with the bounds `(F₂, Dθθ)`, and let the
Frobenius norm of its first derivative `St` be at most `F₁` there. Let `φ` map `[a, b]` into
`[a', b']` and `(a, b)` into `(a', b')`, with the derivatives `φ'` and `φ''` inside `(a, b)`,
`φ'² ≤ P₁` and `|φ''| ≤ P₂`. Then `(u, θ) ↦ S (φ u) θ` satisfies `MatrixCellBound` on
`[a, b] × [c, d]` with the bounds `(F₂ P₁ + F₁ P₂, Dθθ)`: the second derivative in `u` is
`Stt (φ u) φ'(u)² + St (φ u) φ''(u)`. This is the matrix form of
`PDE.Analysis.TrigPoly2.abs_eval_comp_sub_bilinearInterpolant_le`, with hypotheses on the cell
only. -/
theorem comp_left (hS : MatrixCellBound S St Stt Sθ Sθθ a' b' c d F₂ Dθθ)
    (hF₁ : ∀ θ ∈ Set.Icc c d, ∀ t ∈ Set.Ioo a' b', ∑ i, ∑ j, St t θ i j ^ 2 ≤ F₁ ^ 2)
    (hF₁0 : 0 ≤ F₁) (hφc : ContinuousOn φ (Set.Icc a b))
    (hmaps : ∀ u ∈ Set.Icc a b, φ u ∈ Set.Icc a' b')
    (hmaps' : ∀ u ∈ Set.Ioo a b, φ u ∈ Set.Ioo a' b')
    (hφ : ∀ u ∈ Set.Ioo a b, HasDerivAt φ (φ' u) u)
    (hφ' : ∀ u ∈ Set.Ioo a b, HasDerivAt φ' (φ'' u) u)
    (hP₁ : ∀ u ∈ Set.Ioo a b, φ' u ^ 2 ≤ P₁) (hP₂ : ∀ u ∈ Set.Ioo a b, |φ'' u| ≤ P₂)
    (hP₁0 : 0 ≤ P₁) (hP₂0 : 0 ≤ P₂) :
    MatrixCellBound (fun u θ ↦ S (φ u) θ)
      (fun u θ ↦ Matrix.of fun i j ↦ St (φ u) θ i j * φ' u)
      (fun u θ ↦ Matrix.of fun i j ↦ Stt (φ u) θ i j * φ' u ^ 2 + St (φ u) θ i j * φ'' u)
      (fun u θ ↦ Sθ (φ u) θ) (fun u θ ↦ Sθθ (φ u) θ) a b c d (F₂ * P₁ + F₁ * P₂) Dθθ where
  contS i j θ hθ := (hS.contS i j θ hθ).comp hφc hmaps
  derivS i j θ hθ u hu :=
    (hS.derivS i j θ hθ (φ u) (hmaps' u hu)).comp u (hφ u hu)
  derivSS i j θ hθ u hu := by
    have h1 : HasDerivAt (fun z ↦ St (φ z) θ i j) (Stt (φ u) θ i j * φ' u) u :=
      (hS.derivSS i j θ hθ (φ u) (hmaps' u hu)).comp u (hφ u hu)
    exact (h1.mul (hφ' u hu)).congr_deriv (by rw [Matrix.of_apply]; ring)
  boundS θ hθ u hu :=
    sum_sum_sq_mul_add_mul_le hS.nonnegS hF₁0 (hS.boundS θ hθ (φ u) (hmaps' u hu))
      (hF₁ θ hθ (φ u) (hmaps' u hu))
      (by rw [abs_of_nonneg (sq_nonneg _)]; exact hP₁ u hu) (hP₂ u hu)
  contθ i j u hu := hS.contθ i j (φ u) (hmaps u hu)
  derivθ i j u hu θ hθ := hS.derivθ i j (φ u) (hmaps u hu) θ hθ
  derivθθ i j u hu θ hθ := hS.derivθθ i j (φ u) (hmaps u hu) θ hθ
  boundθ u hu θ hθ := hS.boundθ (φ u) (hmaps u hu) θ hθ
  nonnegS := add_nonneg (mul_nonneg hS.nonnegS hP₁0) (mul_nonneg hF₁0 hP₂0)
  nonnegθ := hS.nonnegθ

/-- **A matrix function of `κ tan β`.** Let `0 < κ`, `0 ≤ a < b < π/2` and `tan b ≤ T`. Let `S`
satisfy `MatrixCellBound` on `[κ tan a, κ tan b] × [c, d]` with the bounds `(F₂, Dθθ)`, and let
the Frobenius norm of its first derivative `St` be at most `F₁` there. Then
`(β, θ) ↦ S (κ tan β) θ` satisfies `MatrixCellBound` on `[a, b] × [c, d]` with the bounds

`(F₂ (κ (1 + T²))² + F₁ κ (2T + 2T³), Dθθ)`.

For `T = tan b` this is `F₂ (κ sec² b)² + F₁ · 2 κ sec² b tan b`: the tangent and
`1 + tan² = sec²` are increasing on `[0, π/2)`. The expression is the one of
`PDE.Analysis.faaDiBrunoBound_const_mul_tan_two`. -/
theorem comp_const_mul_tan {κ T : ℝ} (hκ : 0 < κ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b < Real.pi / 2) (hT : Real.tan b ≤ T)
    (hS : MatrixCellBound S St Stt Sθ Sθθ (κ * Real.tan a) (κ * Real.tan b) c d F₂ Dθθ)
    (hF₁ : ∀ θ ∈ Set.Icc c d, ∀ t ∈ Set.Ioo (κ * Real.tan a) (κ * Real.tan b),
      ∑ i, ∑ j, St t θ i j ^ 2 ≤ F₁ ^ 2) (hF₁0 : 0 ≤ F₁) :
    MatrixCellBound (fun β θ ↦ S (κ * Real.tan β) θ)
      (fun β θ ↦ Matrix.of fun i j ↦ St (κ * Real.tan β) θ i j * (κ * (1 + Real.tan β ^ 2)))
      (fun β θ ↦ Matrix.of fun i j ↦
        Stt (κ * Real.tan β) θ i j * (κ * (1 + Real.tan β ^ 2)) ^ 2 +
          St (κ * Real.tan β) θ i j * (κ * (2 * Real.tan β + 2 * Real.tan β ^ 3)))
      (fun β θ ↦ Sθ (κ * Real.tan β) θ) (fun β θ ↦ Sθθ (κ * Real.tan β) θ) a b c d
      (F₂ * (κ * (1 + T ^ 2)) ^ 2 + F₁ * (κ * (2 * T + 2 * T ^ 3))) Dθθ := by
  have hπ := Real.pi_pos
  -- every point of the closed cell is in `(-π/2, π/2)`
  have hI : ∀ u ∈ Set.Icc a b, u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun u hu ↦
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcos : ∀ u ∈ Set.Icc a b, Real.cos u ≠ 0 := fun u hu ↦
    (Real.cos_pos_of_mem_Ioo (hI u hu)).ne'
  -- `tan' = 1 + tan²`
  have htan : ∀ u ∈ Set.Icc a b, HasDerivAt Real.tan (1 + Real.tan u ^ 2) u := fun u hu ↦ by
    have h := Real.hasDerivAt_tan (hcos u hu)
    rwa [show 1 / Real.cos u ^ 2 = 1 + Real.tan u ^ 2 by
      rw [← Real.inv_one_add_tan_sq (hcos u hu), one_div, inv_inv]] at h
  -- the tangent on the cell: `0 ≤ tan u ≤ tan b ≤ T`
  have htan0 : ∀ u ∈ Set.Icc a b, 0 ≤ Real.tan u := fun u hu ↦
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (ha.trans hu.1) (hu.2.trans hb.le)
  have hmono : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u ≤ v → Real.tan u ≤ Real.tan v :=
    fun u hu v hv huv ↦ Real.strictMonoOn_tan.monotoneOn (hI u hu) (hI v hv) huv
  have hb' : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
  have ha' : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have htanT : ∀ u ∈ Set.Icc a b, Real.tan u ≤ T := fun u hu ↦
    (hmono u hu b hb' hu.2).trans hT
  have hT0 : 0 ≤ T := (htan0 b hb').trans hT
  refine comp_left (φ := fun β ↦ κ * Real.tan β) (φ' := fun β ↦ κ * (1 + Real.tan β ^ 2))
    (φ'' := fun β ↦ κ * (2 * Real.tan β + 2 * Real.tan β ^ 3)) hS hF₁ hF₁0 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by positivity) (by positivity)
  · -- continuity of `κ tan` on `[a, b]`
    exact continuousOn_const.mul (Real.continuousOn_tan_Ioo.mono fun u hu ↦ hI u hu)
  · -- `[a, b]` goes into `[κ tan a, κ tan b]`
    exact fun u hu ↦ ⟨mul_le_mul_of_nonneg_left (hmono a ha' u hu hu.1) hκ.le,
      mul_le_mul_of_nonneg_left (hmono u hu b hb' hu.2) hκ.le⟩
  · -- `(a, b)` goes into `(κ tan a, κ tan b)`
    exact fun u hu ↦
      ⟨mul_lt_mul_of_pos_left
          (Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two ha (hu.2.trans hb) hu.1) hκ,
        mul_lt_mul_of_pos_left
          (Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (ha.trans hu.1.le) hb hu.2) hκ⟩
  · -- the first derivative of `κ tan`
    exact fun u hu ↦ (htan u (Set.Ioo_subset_Icc_self hu)).const_mul κ
  · -- the second derivative: `(κ (1 + tan²))' = κ (2 tan + 2 tan³)`
    intro u hu
    have h := (((htan u (Set.Ioo_subset_Icc_self hu)).pow 2).const_add 1).const_mul κ
    convert h using 1
    ring
  · -- `(κ (1 + tan² u))² ≤ (κ (1 + T²))²`
    intro u hu
    have hu' := Set.Ioo_subset_Icc_self hu
    have h0 := htan0 u hu'
    have h1 := htanT u hu'
    have h2 : Real.tan u ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ h0 h1 2
    change (κ * (1 + Real.tan u ^ 2)) ^ 2 ≤ (κ * (1 + T ^ 2)) ^ 2
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) hκ.le) 2
  · -- `|κ (2 tan u + 2 tan³ u)| ≤ κ (2T + 2T³)`
    intro u hu
    have hu' := Set.Ioo_subset_Icc_self hu
    have h0 := htan0 u hu'
    have h1 := htanT u hu'
    have h3 : Real.tan u ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ h0 h1 3
    change |κ * (2 * Real.tan u + 2 * Real.tan u ^ 3)| ≤ κ * (2 * T + 2 * T ^ 3)
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hκ.le

end MatrixCellBound

/-! ### The estimate on a rectangle with a uniform grid, for any matrix function -/

/-- **The estimate of Section 7.4 on a rectangle with a uniform grid, for any matrix function.**
If `Q` satisfies `MatrixCellBound` with the same bounds `(D₀, D₁)` on every cell of a uniform
grid of `n₀ × n₁` cells of sides `k₀`, `k₁`, and `m |x|² ≤ xᵀ Q x` at the nodes, then
`(m - (D₀ k₀² + D₁ k₁²) / 8) |x|² ≤ xᵀ Q x` on the rectangle. The proof is the one of
`TrigMatrix.le_dotProduct_mulVec_of_grid` (`MatrixRectangle.lean`), which becomes the
case `hcell := fun i _ j _ ↦ h.matrixCellBound …`. -/
theorem le_dotProduct_mulVec_of_uniform_cells {Q Qs Qss Qθ Qθθ : ℝ → ℝ → Matrix ι ι ℝ}
    {a c k₀ k₁ D₀ D₁ m : ℝ} {n₀ n₁ : ℕ} (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hk₀ : 0 < k₀)
    (hk₁ : 0 < k₁)
    (hcell : ∀ i < n₀, ∀ j < n₁, MatrixCellBound Q Qs Qss Qθ Qθθ (a + i * k₀)
      (a + i * k₀ + k₀) (c + j * k₁) (c + j * k₁ + k₁) D₀ D₁)
    (x : ι → ℝ)
    (hv : ∀ i ≤ n₀, ∀ j ≤ n₁, m * (x ⬝ᵥ x) ≤ x ⬝ᵥ Q (a + i * k₀) (c + j * k₁) *ᵥ x)
    {s θ : ℝ} (hs : s ∈ Icc a (a + n₀ * k₀)) (hθ : θ ∈ Icc c (c + n₁ * k₁)) :
    (m - (D₀ * k₀ ^ 2 + D₁ * k₁ ^ 2) / 8) * (x ⬝ᵥ x) ≤ x ⬝ᵥ Q s θ *ᵥ x := by
  obtain ⟨i, hi, hsi⟩ := exists_uniform_cell hn₀ hk₀ hs
  obtain ⟨j, hj, hθj⟩ := exists_uniform_cell hn₁ hk₁ hθ
  have hsi' : s ∈ Icc (a + i * k₀) (a + i * k₀ + k₀) := ⟨hsi.1, by linarith [hsi.2]⟩
  have hθj' : θ ∈ Icc (c + j * k₁) (c + j * k₁ + k₁) := ⟨hθj.1, by linarith [hθj.2]⟩
  have e₀ : a + ((i + 1 : ℕ) : ℝ) * k₀ = a + i * k₀ + k₀ := by push_cast; ring
  have e₁ : c + ((j + 1 : ℕ) : ℝ) * k₁ = c + j * k₁ + k₁ := by push_cast; ring
  have h01 := hv i hi.le (j + 1) hj
  have h10 := hv (i + 1) hi j hj.le
  have h11 := hv (i + 1) hi (j + 1) hj
  rw [e₁] at h01 h11
  rw [e₀] at h10 h11
  have key := (hcell i hi j hj).le_dotProduct_mulVec (by linarith) (by linarith) x (m := m)
    (hv i hi.le j hj.le) h01 h10 h11 hsi' hθj'
  rwa [show a + i * k₀ + k₀ - (a + i * k₀) = k₀ by ring,
    show c + j * k₁ + k₁ - (c + j * k₁) = k₁ by ring] at key

/-! ### A matrix of trigonometric sums plus a matrix of trigonometric sums of `κ tan β` -/

/-- **The estimate of Section 7.4 for `G(β, θ) + S(κ tan β, θ)` on a band.** `G` and `S` are
matrices of trigonometric sums. On the band `[a, a + n₀ k₀] × [c, c + n₁ k₁]`, with `0 ≤ a`,
`a + n₀ k₀ < π/2` and `tan (a + n₀ k₀) ≤ T`, let the Frobenius norms of `∂ββ G` and `∂θθ G` be
at most `D₀` and `D₁`, and on the image `[κ tan a, κ tan (a + n₀ k₀)] × [c, c + n₁ k₁]` let
those of `∂t S`, `∂tt S` and `∂θθ S` be at most `F₁`, `F₂` and `E₁`. If
`m |x|² ≤ xᵀ (G + S ∘ κ tan) x` at the nodes of the uniform grid of `n₀ × n₁` cells, then on
the band the form is at least
`(m - ((D₀ + F₂ (κ (1 + T²))² + F₁ κ (2T + 2T³)) k₀² + (D₁ + E₁) k₁²) / 8) |x|²`.
Each cell has the `MatrixCellBound` of `G` plus that of `S` along `κ tan`. -/
theorem TrigMatrix.le_dotProduct_mulVec_add_comp_tan_of_grid
    {G TG ΘG S TS ΘS : ℝ → ℝ → Matrix ι ι ℝ} {M₀ M₁ N₀ N₁ : ℝ}
    (hG : TrigMatrix G TG ΘG M₀ M₁) (hS : TrigMatrix S TS ΘS N₀ N₁)
    {κ T a c k₀ k₁ D₀ D₁ F₁ F₂ E₁ m : ℝ} {n₀ n₁ : ℕ} (hκ : 0 < κ) (ha : 0 ≤ a)
    (hb : a + n₀ * k₀ < Real.pi / 2) (hT : Real.tan (a + n₀ * k₀) ≤ T)
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hk₀ : 0 < k₀) (hk₁ : 0 < k₁)
    (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) (hF₁ : 0 ≤ F₁) (hF₂ : 0 ≤ F₂) (hE₁ : 0 ≤ E₁)
    (hTG : ∀ β ∈ Icc a (a + n₀ * k₀), ∀ θ ∈ Icc c (c + n₁ * k₁),
      ∑ i, ∑ j, TG β θ i j ^ 2 ≤ D₀ ^ 2)
    (hΘG : ∀ β ∈ Icc a (a + n₀ * k₀), ∀ θ ∈ Icc c (c + n₁ * k₁),
      ∑ i, ∑ j, ΘG β θ i j ^ 2 ≤ D₁ ^ 2)
    (hS₁ : ∀ t ∈ Icc (κ * Real.tan a) (κ * Real.tan (a + n₀ * k₀)),
      ∀ θ ∈ Icc c (c + n₁ * k₁), ∑ i, ∑ j, deriv (fun z ↦ S z θ i j) t ^ 2 ≤ F₁ ^ 2)
    (hS₂ : ∀ t ∈ Icc (κ * Real.tan a) (κ * Real.tan (a + n₀ * k₀)),
      ∀ θ ∈ Icc c (c + n₁ * k₁), ∑ i, ∑ j, TS t θ i j ^ 2 ≤ F₂ ^ 2)
    (hSΘ : ∀ t ∈ Icc (κ * Real.tan a) (κ * Real.tan (a + n₀ * k₀)),
      ∀ θ ∈ Icc c (c + n₁ * k₁), ∑ i, ∑ j, ΘS t θ i j ^ 2 ≤ E₁ ^ 2)
    (x : ι → ℝ)
    (hv : ∀ i ≤ n₀, ∀ j ≤ n₁, m * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (G (a + i * k₀) (c + j * k₁) + S (κ * Real.tan (a + i * k₀)) (c + j * k₁)) *ᵥ x)
    {β θ : ℝ} (hβ : β ∈ Icc a (a + n₀ * k₀)) (hθ : θ ∈ Icc c (c + n₁ * k₁)) :
    (m - ((D₀ + (F₂ * (κ * (1 + T ^ 2)) ^ 2 + F₁ * (κ * (2 * T + 2 * T ^ 3)))) * k₀ ^ 2 +
        (D₁ + E₁) * k₁ ^ 2) / 8) * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (G β θ + S (κ * Real.tan β) θ) *ᵥ x := by
  have hπ := Real.pi_pos
  -- the cells lie in the band
  have hcellβ : ∀ i < n₀, a ≤ a + i * k₀ ∧ a + i * k₀ + k₀ ≤ a + n₀ * k₀ := fun i hi ↦ by
    have h1 : (i : ℝ) + 1 ≤ n₀ := by exact_mod_cast hi
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hk₀.le), by nlinarith⟩
  have hcellθ : ∀ j < n₁, c ≤ c + j * k₁ ∧ c + j * k₁ + k₁ ≤ c + n₁ * k₁ := fun j hj ↦ by
    have h1 : (j : ℝ) + 1 ≤ n₁ := by exact_mod_cast hj
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hk₁.le), by nlinarith⟩
  -- the tangent is monotone on the band, which lies in `[0, π/2)`
  have hI : ∀ u ∈ Icc a (a + n₀ * k₀), u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun u hu ↦
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hmono : ∀ u ∈ Icc a (a + n₀ * k₀), ∀ v ∈ Icc a (a + n₀ * k₀), u ≤ v →
      Real.tan u ≤ Real.tan v :=
    fun u hu v hv huv ↦ Real.strictMonoOn_tan.monotoneOn (hI u hu) (hI v hv) huv
  have hEnd : a ≤ a + n₀ * k₀ := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n₀) hk₀.le)
  -- every cell has the bound of `G` plus the bound of `S` along `κ tan`
  obtain ⟨Qs, Qss, Qθ, Qθθ, hcell⟩ : ∃ Qs Qss Qθ Qθθ : ℝ → ℝ → Matrix ι ι ℝ, ∀ i < n₀, ∀ j < n₁,
      MatrixCellBound (fun β θ ↦ G β θ + S (κ * Real.tan β) θ) Qs Qss Qθ Qθθ (a + i * k₀)
        (a + i * k₀ + k₀) (c + j * k₁) (c + j * k₁ + k₁)
        (D₀ + (F₂ * (κ * (1 + T ^ 2)) ^ 2 + F₁ * (κ * (2 * T + 2 * T ^ 3)))) (D₁ + E₁) :=
    ⟨_, _, _, _, fun i hi j hj ↦ by
      obtain ⟨hai, hbi⟩ := hcellβ i hi
      obtain ⟨hcj, hdj⟩ := hcellθ j hj
      have hA : a + i * k₀ ∈ Icc a (a + n₀ * k₀) := ⟨hai, by linarith⟩
      have hB : a + i * k₀ + k₀ ∈ Icc a (a + n₀ * k₀) := ⟨by linarith, hbi⟩
      have hTi : Real.tan (a + i * k₀ + k₀) ≤ T := (hmono _ hB _ ⟨hEnd, le_rfl⟩ hbi).trans hT
      have hβsub : ∀ s ∈ Icc (a + i * k₀) (a + i * k₀ + k₀), s ∈ Icc a (a + n₀ * k₀) :=
        fun s hs ↦ ⟨hai.trans hs.1, hs.2.trans hbi⟩
      have hθsub : ∀ v ∈ Icc (c + j * k₁) (c + j * k₁ + k₁), v ∈ Icc c (c + n₁ * k₁) :=
        fun v hv ↦ ⟨hcj.trans hv.1, hv.2.trans hdj⟩
      have htsub : ∀ t ∈ Icc (κ * Real.tan (a + i * k₀)) (κ * Real.tan (a + i * k₀ + k₀)),
          t ∈ Icc (κ * Real.tan a) (κ * Real.tan (a + n₀ * k₀)) := fun t ht ↦
        ⟨(mul_le_mul_of_nonneg_left (hmono _ ⟨le_rfl, hEnd⟩ _ hA hai) hκ.le).trans ht.1,
          ht.2.trans (mul_le_mul_of_nonneg_left (hmono _ hB _ ⟨hEnd, le_rfl⟩ hbi) hκ.le)⟩
      have cG := hG.matrixCellBound (a := a + i * k₀) (b := a + i * k₀ + k₀) (c := c + j * k₁)
        (d := c + j * k₁ + k₁) hD₀ hD₁
        (fun s hs v hv ↦ hTG s (hβsub s hs) v (hθsub v hv))
        (fun s hs v hv ↦ hΘG s (hβsub s hs) v (hθsub v hv))
      have cS := hS.matrixCellBound (a := κ * Real.tan (a + i * k₀))
        (b := κ * Real.tan (a + i * k₀ + k₀)) (c := c + j * k₁) (d := c + j * k₁ + k₁) hF₂ hE₁
        (fun t ht v hv ↦ hS₂ t (htsub t ht) v (hθsub v hv))
        (fun t ht v hv ↦ hSΘ t (htsub t ht) v (hθsub v hv))
      exact cG.add (cS.comp_const_mul_tan hκ (ha.trans hai) (by linarith) (hbi.trans_lt hb) hTi
        (fun v hv t ht ↦ hS₁ t (htsub t (Ioo_subset_Icc_self ht)) v (hθsub v hv)) hF₁)⟩
  exact le_dotProduct_mulVec_of_uniform_cells hn₀ hn₁ hk₀ hk₁ hcell x hv hβ hθ

end PDE.Analysis.Approximation
