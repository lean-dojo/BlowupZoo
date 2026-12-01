/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.Levels

/-!
# Calculus kit for Lemma 5.5

Lemma 5.5 expands the residual of a layer, a sum of levels, into the sources of the level recursion
graded by level. This kit supplies the steps of that expansion on `P3`: derivatives of finite sums,
smoothness of the operators `D1` and `DeltaM`, bilinearity of the Jacobian `Js` and the bracket
`brA` over finite sums, the projection `Pne` onto zero `s` mean, and the regrouping of a double sum
over `i, j ≤ J` by the grade `g = i + j` (`gradePairs`, `sum_square_eq_sum_grade`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.GradedSumCalculus

open AffineCore.CascadeClasses

/-- A directional derivative of a finite sum of functions differentiable at `x` is the sum of the
derivatives. -/
theorem dd_finsetSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    (s : Finset ι) {φ : ι → P3 → E} {x : P3} (h : ∀ i ∈ s, DifferentiableAt ℝ (φ i) x) (v : P3) :
    dd v (fun y ↦ ∑ i ∈ s, φ i y) x = ∑ i ∈ s, dd v (φ i) x := by
  simp only [dd, fderiv_fun_sum h, FunLike.coe_sum, Finset.sum_apply]

/-- On an open set, the directional derivative of a finite sum of smooth functions is the sum of
their derivatives. -/
theorem dd_finsetSum_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    {U : Set P3} (hU : IsOpen U) (s : Finset ι) {φ : ι → P3 → E}
    (h : ∀ i ∈ s, ContDiffOn ℝ ∞ (φ i) U) (v : P3) :
    EqOn (dd v (fun y ↦ ∑ i ∈ s, φ i y)) (fun y ↦ ∑ i ∈ s, dd v (φ i) y) U :=
  fun _ hx ↦ dd_finsetSum s (fun i hi ↦ differentiableAt_of_contDiffOn hU (h i hi) hx) v

/-- On an open set, a second directional derivative of a finite sum of smooth functions is the sum
of their second derivatives. -/
theorem dd_dd_finsetSum_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    {U : Set P3} (hU : IsOpen U) (s : Finset ι) {φ : ι → P3 → E}
    (h : ∀ i ∈ s, ContDiffOn ℝ ∞ (φ i) U) (v v' : P3) :
    EqOn (dd v (dd v' (fun y ↦ ∑ i ∈ s, φ i y))) (fun y ↦ ∑ i ∈ s, dd v (dd v' (φ i)) y) U := by
  intro x hx
  rw [dd_congr hU (dd_finsetSum_eqOn hU s h v') v hx]
  exact dd_finsetSum s (fun i hi ↦
      differentiableAt_of_contDiffOn hU (contDiffOn_dd hU (h i hi) v') hx) v

/-- On an open set, a derivative along a direction with no time part passes through a factor `c(t)`.
-/
theorem dd_tmul_of_fst_zero {U : Set P3} (hU : IsOpen U) {c : ℝ → ℝ} {φ : P3 → ℝ}
    (hc : ∀ x ∈ U, DifferentiableAt ℝ c x.1) (hφ : ContDiffOn ℝ ∞ φ U) {v : P3} (hv : v.1 = 0) :
    EqOn (dd v (fun y ↦ c y.1 * φ y)) (fun y ↦ c y.1 * dd v φ y) U := by
  intro x hx
  have hd := differentiableAt_of_contDiffOn hU hφ hx
  have hct : DifferentiableAt ℝ (tlift c) x := (hc x hx).comp x differentiableAt_fst
  have e := dd_bilin (ContinuousLinearMap.mul ℝ ℝ) hct hd v
  simp only [ContinuousLinearMap.mul_apply'] at e
  rw [show (fun y : P3 ↦ c y.1 * φ y) = fun y ↦ tlift c y * φ y from rfl, e, dd_tlift (hc x hx), hv]
  simp [tlift]

/-- `D1 cp Ψ` is smooth on the slab for smooth coefficients `cp` and smooth `Ψ`. -/
theorem contDiffOn_D1 {D : Frame} {cp : Fin 2 → ℝ → ℝ} (hcp : ∀ k, ContDiffOn ℝ ∞ (cp k) D.cdom)
    {Ψ : P3 → ℝ} (hΨ : ContDiffOn ℝ ∞ Ψ D.slab) : ContDiffOn ℝ ∞ (D1 cp Ψ) D.slab := by
  have hU := D.isOpen_slab
  have h0 :=
    (contDiffOn_tlift (hcp 0)).mul (contDiffOn_dd hU (contDiffOn_dd hU hΨ Ltr.s.vec) (Ltr.a 0).vec)
  have h1 :=
    (contDiffOn_tlift (hcp 1)).mul (contDiffOn_dd hU (contDiffOn_dd hU hΨ Ltr.s.vec) (Ltr.a 1).vec)
  exact contDiffOn_const.mul (h0.add h1)

/-- `DeltaM Cm Ψ` is smooth on the slab for smooth coefficients `Cm` and smooth `Ψ`. -/
theorem contDiffOn_DeltaM {D : Frame} {Cm : Fin 2 → Fin 2 → ℝ → ℝ}
    (hCm : ∀ k l, ContDiffOn ℝ ∞ (Cm k l) D.cdom) {Ψ : P3 → ℝ} (hΨ : ContDiffOn ℝ ∞ Ψ D.slab) :
    ContDiffOn ℝ ∞ (DeltaM Cm Ψ) D.slab := by
  have hU := D.isOpen_slab
  unfold DeltaM
  refine ContDiffOn.sum (fun k _ ↦ ContDiffOn.sum (fun l _ ↦ ?_))
  exact (contDiffOn_tlift (hCm k l)).mul (contDiffOn_dd hU (contDiffOn_dd hU hΨ _) _)

/-- On an open set, the Jacobian `Js` of two finite sums of smooth functions is the double sum of
the Jacobians. -/
theorem Js_finsetSum_eqOn {ι κ : Type*} {U : Set P3} (hU : IsOpen U) (s : Finset ι) (t : Finset κ)
    {φ : ι → P3 → ℝ} {ψ : κ → P3 → ℝ} (hφ : ∀ i ∈ s, ContDiffOn ℝ ∞ (φ i) U)
    (hψ : ∀ j ∈ t, ContDiffOn ℝ ∞ (ψ j) U) (p : R2) :
    EqOn (Js p (fun y ↦ ∑ i ∈ s, φ i y) (fun y ↦ ∑ j ∈ t, ψ j y))
      (fun y ↦ ∑ i ∈ s, ∑ j ∈ t, Js p (φ i) (ψ j) y) U := by
  intro x hx
  simp only [Js, dperp]
  rw [dd_finsetSum_eqOn hU s hφ _ hx, dd_finsetSum_eqOn hU t hψ _ hx,
    dd_finsetSum_eqOn hU s hφ _ hx, dd_finsetSum_eqOn hU t hψ _ hx]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := t) (t := s)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [← Finset.sum_sub_distrib]

/-- On an open set, the bracket `brA` of two finite sums of smooth functions is the double sum of
the brackets. -/
theorem brA_finsetSum_eqOn {ι κ : Type*} {U : Set P3} (hU : IsOpen U) (s : Finset ι) (t : Finset κ)
    {φ : ι → P3 → ℝ} {ψ : κ → P3 → ℝ} (hφ : ∀ i ∈ s, ContDiffOn ℝ ∞ (φ i) U)
    (hψ : ∀ j ∈ t, ContDiffOn ℝ ∞ (ψ j) U) :
    EqOn (brA (fun y ↦ ∑ i ∈ s, φ i y) (fun y ↦ ∑ j ∈ t, ψ j y))
      (fun y ↦ ∑ i ∈ s, ∑ j ∈ t, brA (φ i) (ψ j) y) U := by
  intro x hx
  simp only [brA]
  rw [dd_finsetSum_eqOn hU s hφ _ hx, dd_finsetSum_eqOn hU t hψ _ hx,
    dd_finsetSum_eqOn hU s hφ _ hx, dd_finsetSum_eqOn hU t hψ _ hx]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]

/-- On the slab, `D1 cp` of a finite sum of smooth functions is the sum. -/
theorem D1_finsetSum_eqOn {ι : Type*} {D : Frame} (cp : Fin 2 → ℝ → ℝ) (s : Finset ι)
    {φ : ι → P3 → ℝ} (h : ∀ i ∈ s, ContDiffOn ℝ ∞ (φ i) D.slab) :
    EqOn (D1 cp (fun y ↦ ∑ i ∈ s, φ i y)) (fun y ↦ ∑ i ∈ s, D1 cp (φ i) y) D.slab := by
  intro x hx
  have hU := D.isOpen_slab
  simp only [D1]
  rw [dd_dd_finsetSum_eqOn hU s h _ _ hx, dd_dd_finsetSum_eqOn hU s h _ _ hx,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]

/-- On the slab, `DeltaM Cm` of a finite sum of smooth functions is the sum. -/
theorem DeltaM_finsetSum_eqOn {ι : Type*} {D : Frame} (Cm : Fin 2 → Fin 2 → ℝ → ℝ) (s : Finset ι)
    {φ : ι → P3 → ℝ} (h : ∀ i ∈ s, ContDiffOn ℝ ∞ (φ i) D.slab) :
    EqOn (DeltaM Cm (fun y ↦ ∑ i ∈ s, φ i y)) (fun y ↦ ∑ i ∈ s, DeltaM Cm (φ i) y) D.slab := by
  intro x hx
  have hU := D.isOpen_slab
  simp only [DeltaM]
  have hrw : ∀ k l : Fin 2,
      Cm k l x.1 * dd (Ltr.a k).vec (dd (Ltr.a l).vec (fun y ↦ ∑ i ∈ s, φ i y)) x
      = ∑ i ∈ s, Cm k l x.1 * dd (Ltr.a k).vec (dd (Ltr.a l).vec (φ i)) x := by
    intro k l
    rw [dd_dd_finsetSum_eqOn hU s h _ _ hx, Finset.mul_sum]
  simp only [hrw]
  calc ∑ k : Fin 2, ∑ l : Fin 2, ∑ i ∈ s, Cm k l x.1 * dd (Ltr.a k).vec (dd (Ltr.a l).vec (φ i)) x
      = ∑ k : Fin 2, ∑ i ∈ s, ∑ l : Fin 2,
        Cm k l x.1 * dd (Ltr.a k).vec (dd (Ltr.a l).vec (φ i)) x :=
        Finset.sum_congr rfl (fun k _ ↦ Finset.sum_comm)
    _ = ∑ i ∈ s, ∑ k : Fin 2, ∑ l : Fin 2,
        Cm k l x.1 * dd (Ltr.a k).vec (dd (Ltr.a l).vec (φ i)) x :=
        Finset.sum_comm

/-- A directional derivative passes through a constant factor. -/
theorem dd_const_mul (c : ℝ) (φ : P3 → ℝ) (v x : P3) :
    dd v (fun y ↦ c * φ y) x = c * dd v φ x := by
  by_cases hc : c = 0
  · subst hc; simp [dd]
  · have : Invertible c := invertibleOfNonzero hc
    have h := fderiv_const_smul_of_invertible (𝕜 := ℝ) (f := φ) (x := x) c
    change fderiv ℝ (c • φ) x v = c * fderiv ℝ φ x v
    rw [h]; rfl

/-- The product of a smooth coefficient of time and a smooth function is smooth on the slab. -/
theorem contDiffOn_tcoef_mul {D : Frame} {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c D.cdom) {φ : P3 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ D.slab) : ContDiffOn ℝ ∞ (fun y ↦ c y.1 * φ y) D.slab :=
  (contDiffOn_tlift hc).mul hφ

/-- `φ - Pne φ` is the `s` mean of `φ`. -/
theorem self_sub_Pne {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : P3 → E) (x : P3) : φ x - Pne φ x = smean φ x := by
  simp [Pne]

/-- `Pne` is a projection: `Pne (Pne φ) = Pne φ` where the `s` slice of `φ` is continuous. -/
theorem Pne_Pne {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : P3 → E} {x : P3} (hφ : SliceCont φ x) : Pne (Pne φ) x = Pne φ x := by
  rw [Pne, smean_Pne hφ, sub_zero]

/-- `Pne` commutes with scalar multiplication. -/
private theorem Pne_const_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (φ : P3 → E) (x : P3) : Pne (fun y ↦ c • φ y) x = c • Pne φ x := by
  simp only [Pne, smean_const_smul, smul_sub]

/-- `Pne` commutes with multiplication by a constant. -/
theorem Pne_const_mul (c : ℝ) (φ : P3 → ℝ) (x : P3) : Pne (fun y ↦ c * φ y) x = c * Pne φ x := by
  have := Pne_const_smul c φ x
  simpa only [smul_eq_mul] using this

/-- The pairs `(i, j)` with `i, j ≤ J` and `i + j = g`. -/
def gradePairs (J g : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (J + 1) ×ˢ Finset.range (J + 1)).filter (fun q ↦ q.1 + q.2 = g)

/-- Membership in `gradePairs J g`. -/
theorem mem_gradePairs {J g : ℕ} {q : ℕ × ℕ} :
    q ∈ gradePairs J g ↔ q.1 + q.2 = g ∧ q.1 ≤ J ∧ q.2 ≤ J := by
  simp only [gradePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- For `g ≤ J`, the pairs of grade `g` are `(i, g - i)` for `i ≤ g`. -/
private theorem gradePairs_of_le {J g : ℕ} (hg : g ≤ J) :
    gradePairs J g = (Finset.range (g + 1)).map
      ⟨fun i ↦ (i, g - i), show Function.Injective _ from fun _ _ h ↦ (Prod.ext_iff.1 h).1⟩ := by
  ext q
  simp only [mem_gradePairs, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨h1, _, _⟩
    exact ⟨q.1, by omega, Prod.ext rfl (by simp only; omega)⟩
  · rintro ⟨i, hi, rfl⟩
    simp only
    omega

/-- For `g ≤ J`, a sum over the pairs of grade `g` is `∑_(i ≤ g) f i (g - i)`. -/
theorem sum_gradePairs_of_le {M : Type*} [AddCommMonoid M] {J g : ℕ} (hg : g ≤ J) (f : ℕ → ℕ → M) :
    ∑ q ∈ gradePairs J g, f q.1 q.2 = ∑ i ∈ Finset.range (g + 1), f i (g - i) := by
  rw [gradePairs_of_le hg, Finset.sum_map]
  rfl

/-- A double sum over `i, j ≤ J` equals the sum over grades `g ≤ 2J` of the sums over the pairs of
grade `g`. -/
theorem sum_square_eq_sum_grade {M : Type*} [AddCommMonoid M] (J : ℕ) (f : ℕ → ℕ → M) :
    ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1), f i j
      = ∑ g ∈ Finset.range (2 * J + 1), ∑ q ∈ gradePairs J g, f q.1 q.2 := by
  rw [← Finset.sum_product' (Finset.range (J + 1)) (Finset.range (J + 1)) f]
  unfold gradePairs
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.range (J + 1) ×ˢ Finset.range (J + 1))
    (t := Finset.range (2 * J + 1)) (g := fun q : ℕ × ℕ ↦ q.1 + q.2) ?_ (fun q ↦ f q.1 q.2)]
  intro q hq
  simp only [Finset.mem_product, Finset.mem_range] at hq ⊢
  omega

end AffineCore.Construction.Cascade.GradedSumCalculus
