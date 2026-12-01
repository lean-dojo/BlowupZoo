/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperParentCoefficientStatements.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.ParentCoframeEstimates
public import Euler.Torus.Fourier.HolderTail

/-!
# Proposition 5.1: the coefficients of a parent and compositions with its flow

## Motivation

How large are the label derivatives of the coefficients of the two linear problems?
The two linear problems of a step, the mean equation and the transverse equation, have
coefficients built from the deformation `D_aX` of the parent, its gradient `M = (∇U)∘X` along the
flow and the transported wave vector `κ`. Proposition 5.1 of the paper (Subsection 5.2) bounds
every label derivative of these coefficients by a constant times a power of the parent bound
`D` whose exponent grows linearly with the order, and bounds the composition of a field with
the flow in the same way. In the norms of Appendix D, in which each label derivative carries
the small radius `ℓ`, this growth is absorbed: the coefficients have norm `C_n D^C` with an
exponent that does not depend on the order, which is what Lemma D.3 needs.

## The idea

Differentiate the flow equation `∂ₜ D_aX = M D_aX` in the label. The derivative of order `n` of
`X` solves a linear equation with the same propagator and a source made of lower derivatives of
`X` and derivatives of `U` up to the order `n`. The propagator has norm at most `D²`, a
derivative of `U` of order `k` costs `Dᵏ` because `U` has frequencies at most of the order of `D`,
and the time is at most one. Induction gives the bound `C_n D^(5n-4)` for the derivatives of `X`.
The chain rule then bounds a composition `f∘X`, and the product and inverse rules give the
other coefficients: the inverse deformation, `κ/λ`, `λ²/|κ|²` and the projection `P_κ`. A bound
`|c|_m ≤ C_m D^(pm+c)` together with `ℓ Dᵖ ≤ 1` gives `∑_{m ≤ n} ℓᵐ |c|_m ≤ (∑ C_m) Dᶜ`.

## Main results

* **definition** `TorusEuler.ParentLabelJetBound`: the bound `|Dᵐf(t)| ≤ C m · D^(pm + c)` for
  all orders `m` and all times of `[0, T]`, the form (D.6) with the two exponents `p` and `c`.
* **family** `TorusEuler.paperProposition51_parentCoefficients`: given a table `R`, there are
  constants `C m` such that for every smooth periodic parent on `[0, T]`, `T ≤ 1`, with
  `|D_aX|`, `|(D_aX)⁻¹| ≤ D`, `D ≥ 1`, and `|DʲU| ≤ R n · Dʲ` for `1 ≤ j ≤ n`, and every wave vector
  with `|κ(t₀, 0)| = λ > 0`: the six coefficients `D_aX`, `(D_aX)⁻¹`, `M`, `κ/λ`, `λ²/|κ|²` and
  `P_κ` satisfy `|Dᵐc| ≤ C m · D^(16m + 16)` for all `m`.
* **family** `TorusEuler.paperProposition51_parentComposition`: given tables `R` and `C'`, there
  are constants `C m` such that for every such parent and every field `f` that is smooth at each
  time with `|Dᵐf| ≤ C' m · A · Dᵐ` for all `m`: `|Dᵐ(f∘X)| ≤ C m · A · D^(6m)`. This is (5.7).
* **lemma** `TorusEuler.ParentLabelJetBound.weighted_sum_le`: if `f` has the bound with exponents
  `p`, `c` and `ℓ Dᵖ ≤ 1`, `D ≥ 1`, then `∑_{j ≤ n} ℓʲ sup |Dʲf(t)| ≤ (∑_{j ≤ n} C j) · Dᶜ` at each
  time of `[0, T]`. This is the first bound of (5.8).
* **lemma** `TorusEuler.paperProposition51_weightedComposition`: if `|Dʲf| ≤ C j · A · D^(6j)` and
  `ℓ D⁶ ≤ 1`, then `∑_{j ≤ n} ℓʲ sup |Dʲf(t)| ≤ (∑_{j ≤ n} C j) · A`. With the composition bound
  this is the second bound of (5.8).

## Relations

The coefficient bounds are `TorusEuler.exists_parent_coefficientJetBounds`
(`Euler.Torus.Flow.ParentCoframeEstimates`), which gives each coefficient its own exponent; this
module replaces them by the common exponent `16m + 16`. The bound for the derivatives of the
flow is `TorusEuler.exists_forward_flowJetBounds` (`Euler.Torus.Flow.HigherVariations`), the chain
rule for a composition is `TorusEuler.norm_iteratedFDeriv_parentComposition_le`
(`Euler.Torus.Flow.CoframeDerivativeBounds`), and the two weighted sums are
`TorusEuler.sum_weighted_labelJets_le_of_power` (`Euler.Torus.Flow.ParentCoframeEstimates`).
`Euler.Torus.Paper.PhysicalStepStatements` lists these statements in its index of Section 5. No
module uses them in a proof, and neither main theorem uses this module: the working bounds are
used directly.

## What stays open

The paper assumes that the parent has frequencies at most `2D`. Here the consequence
`|DʲU| ≤ R n · Dʲ` is the hypothesis; `TorusEuler.exists_parentVelocityJetBounds`
(`Euler.Torus.Induction.ParentVelocityEstimates`) derives it from the frequency bound. The
absolute exponent `C` of the paper is `16` for the coefficients and `6` for a composition. The
sup norms are taken at each time and for the full derivative of order `m`, not as a sum over
multi-indices; the constants `C m` absorb the difference. The constants are not computed.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

/-- An order-`m` label jet estimate of the form in (D.6): for every order `m`, every time `t` of
`[0, T]` and every label `x`, the derivative of order `m` of `f(t)` has norm at most
`C m · D^(p·m + c)`. With `p = c` this is `|f|_m ≤ C_m D^(p(m+1))`, the bound (D.6) of the paper for
a coefficient; Proposition 5.1 is stated with it. -/
def ParentLabelJetBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T D : ℝ) (f : ℝ → Vec3 → E) (C : ℕ → ℝ) (p c : ℕ) : Prop :=
  ∀ m t, t ∈ Icc 0 T → ∀ x, ‖iteratedFDeriv ℝ m (f t) x‖ ≤ C m * D ^ (p * m + c)

/-- Summing the radius-weighted suprema removes the order-dependent power
from a coefficient jet, leaving its zeroth-order power.

Statement: if `|Dʲf(t)| ≤ C j · D^(p·j + c)` for all `j` on `[0, T]`, with `C j ≥ 0`, `D ≥ 1`,
`ℓ ≥ 0` and `ℓ Dᵖ ≤ 1`, then at each time `t ∈ [0, T]` and for every `n`,
`∑_{j ≤ n} ℓʲ sup_x |Dʲf(t)(x)| ≤ (∑_{j ≤ n} C j) · Dᶜ`. This is Lemma D.2(c) and the first bound
of (5.8): in the norm with the weight `ℓ` per derivative a coefficient costs `Dᶜ` at every
order. Each term satisfies `ℓʲ D^(p·j) ≤ 1`. -/
theorem ParentLabelJetBound.weighted_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T D ℓ : ℝ} {f : ℝ → Vec3 → E} {C : ℕ → ℝ} {p c : ℕ}
    (hf : ParentLabelJetBound T D f C p c) (hC : ∀ j, 0 ≤ C j)
    (hD : 1 ≤ D) (hℓ : 0 ≤ ℓ) (hscale : ℓ * D ^ p ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 T) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), ℓ ^ j * spatialSupNorm (iteratedFDeriv ℝ j (f t))) ≤
      (∑ j ∈ Finset.range (n + 1), C j) * D ^ c := by
  apply sum_weighted_labelJets_le_of_power (show 0 ≤ D ^ c by positivity)
    (zero_le_one.trans hD) hℓ hscale (fun j _ => hC j)
  intro j _
  rw [mul_assoc, ← pow_add, add_comm c]
  exact ciSup_le (hf j t ht)

/-- The actual forward and inverse coframes, strain, normalized covector,
inverse covector length, and projection have a common absolute slope and
zeroth-order exponent, as in Proposition 5.1.

Statement. Given a table `R ≥ 0`, there are constants `C m ≥ 0` with the following property. Let
`U` be a smooth periodic velocity on `[0, T]`, `0 < T ≤ 1`, with label flow `X`, with
`|D_aX| ≤ D`, `|(D_aX)⁻¹| ≤ D`, `D ≥ 1`, and `|DʲU| ≤ R n · Dʲ` for `1 ≤ j ≤ n`. Let `k` be a vector
whose transported wave vector `κ = (D_aX)⁻ᵀ k` has length `freq > 0` at the origin at a time
`t₀ ∈ [0, T]`. Then each of `D_aX`, `(D_aX)⁻¹`, `M = (∇U)∘X`, `κ/freq`, `freq²/|κ|²` and the
projection `P_κ = κ ⊗ κ / |κ|²` satisfies `|Dᵐc(t)| ≤ C m · D^(16m + 16)` for all orders `m` on
`[0, T]`. This is the first assertion of Proposition 5.1, the bound (D.6) with the exponent `16`.

Use. With `weighted_sum_le` it gives the coefficient bound of (5.8).

Proof. The working theorem gives the six bounds with exponents at most `16m + 16`; since
`D ≥ 1` they can be raised to the common one. -/
theorem paperProposition51_parentCoefficients (R : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ {U : Velocity} {X : ℝ → Velocity} {T D : ℝ}, 0 < T → T ≤ 1 → 1 ≤ D →
        IsLabelFlowOn U X (Icc 0 T) →
        ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)) →
        (∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t)) →
        (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X 0 t) a‖ ≤ D) →
        (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X t 0) (X 0 t a)‖ ≤ D) →
        (∀ n j : ℕ, 1 ≤ j → j ≤ n → ∀ t ∈ Icc 0 T, ∀ x,
          ‖iteratedFDeriv ℝ j (U t) x‖ ≤ R n * D ^ j) →
        ∀ (k : Vec3) {freq t₀ : ℝ}, 0 < freq → t₀ ∈ Icc 0 T →
          ‖labelWaveVector X 0 0 k t₀‖ = freq →
          let F := fun t => fderiv ℝ (X 0 t)
          let G := fun t a => fderiv ℝ (X t 0) (X 0 t a)
          let M := fun t a => fderiv ℝ (U t) (X 0 t a)
          let κ := fun t a => labelWaveVector X 0 a k t
          ParentLabelJetBound T D F C 16 16 ∧ ParentLabelJetBound T D G C 16 16 ∧
          ParentLabelJetBound T D M C 16 16 ∧ ParentLabelJetBound T D (fun t a => freq⁻¹ • κ t a) C 16 16 ∧
          ParentLabelJetBound T D (fun t a => freq ^ 2 / ‖κ t a‖ ^ 2) C 16 16 ∧
          ParentLabelJetBound T D
            (fun t a => (‖κ t a‖ ^ 2)⁻¹ • InnerProductSpace.rankOne ℝ (κ t a) (κ t a)) C 16 16 := by
  obtain ⟨C, hC, hBound⟩ := exists_parent_coefficientJetBounds R hR
  refine ⟨C, hC, ?_⟩
  intro U X T D hT hT₁ hD hX hU hPer hF hG hUjet k freq t₀ hfreq ht₀ hκ
  have h (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (x : Vec3) :=
    hBound hT hT₁ hD hX hU hPer hF hG hUjet k hfreq ht₀ hκ m t ht x
  have widen (m : ℕ) {p : ℕ} (hp : p ≤ 16 * m + 16) :
      C m * D ^ p ≤ C m * D ^ (16 * m + 16) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hp) (hC m)
  exact ⟨fun m t ht x => (h m t ht x).1.trans (widen m (by omega)),
    fun m t ht x => (h m t ht x).2.1.trans (widen m (by omega)),
    fun m t ht x => (h m t ht x).2.2.2.1.trans (widen m (by omega)),
    fun m t ht x => (h m t ht x).2.2.2.2.1.trans (widen m (by omega)),
    fun m t ht x => (h m t ht x).2.2.2.2.2.1.trans (widen m (by omega)),
    fun m t ht x => (h m t ht x).2.2.2.2.2.2.trans (widen m (by omega))⟩

/-- The composition estimate of Proposition 5.1 holds for every field
with Bernstein-scale spatial jets, with constants chosen before the field
and the parent. The weighted consequence uses the same order budget.

Statement. Given tables `R ≥ 0` and `C' ≥ 0`, there are constants `C m ≥ 0` with the following
property. Let `U` be a smooth periodic velocity on `[0, T]`, `0 < T ≤ 1`, with label flow `X`, with
`|D_aX|`, `|(D_aX)⁻¹| ≤ D`, `D ≥ 1`, and `|DʲU| ≤ R n · Dʲ` for `1 ≤ j ≤ n`. Let `f` be a field with
values in a normed space, smooth at each time of `[0, T]`, with `|Dᵐf(t)| ≤ C' m · A · Dᵐ` for all
`m`, where `A ≥ 0`. Then `|Dᵐ(f(t)∘X(t))| ≤ C m · A · D^(6m)` for all `m` on `[0, T]`. This is
(5.7), with the exponent `6`.

Use. It applies to the residual of the parent, whose derivatives of order `m` cost `Dᵐ` by its
Fourier support; this gives (5.10).

Proof. By the chain rule the derivative of order `m` of `f∘X` is a sum of derivatives of `f` of
order `i ≤ m` applied to products of derivatives of `X`, and the derivatives of `X` of order `i`
are at most `C_i D^(5i-4)`. -/
theorem paperProposition51_parentComposition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R C' : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) (hC' : ∀ n, 0 ≤ C' n) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ {U : Velocity} {X : ℝ → Velocity} {T D : ℝ}, 0 < T → T ≤ 1 → 1 ≤ D →
        IsLabelFlowOn U X (Icc 0 T) →
        ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)) →
        (∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t)) →
        (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X 0 t) a‖ ≤ D) →
        (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X t 0) (X 0 t a)‖ ≤ D) →
        (∀ n j : ℕ, 1 ≤ j → j ≤ n → ∀ t ∈ Icc 0 T, ∀ x,
          ‖iteratedFDeriv ℝ j (U t) x‖ ≤ R n * D ^ j) →
        ∀ (f : ℝ → Vec3 → E) {A : ℝ}, 0 ≤ A →
          (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (f t)) →
          ParentLabelJetBound T D f (fun j => C' j * A) 1 0 →
          ParentLabelJetBound T D (fun t => f t ∘ X 0 t) (fun j => C j * A) 6 0 := by
  obtain ⟨Cf, hCf, hFlow⟩ := exists_forward_flowJetBounds R hR
  let B (m : ℕ) := 1 + ∑ j ∈ Finset.range (m + 1), Cf j
  let K (m : ℕ) := ∑ j ∈ Finset.range (m + 1), C' j
  have hB (m : ℕ) : 1 ≤ B m :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hCf j)
  have hK (m : ℕ) : 0 ≤ K m := Finset.sum_nonneg fun j _ => hC' j
  let C (m : ℕ) := (m.factorial : ℝ) * K m * B m ^ m
  refine ⟨C, fun m => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hK m))
    (pow_nonneg (zero_le_one.trans (hB m)) _), ?_⟩
  intro U X T D hT hT₁ hD hX hU hPer hF hG hUjets f A hA hf hJets m t ht x
  have hXreg := (hX.labelJets_evolve m hT hU hPer).1 t ht
  have hCcomp := norm_iteratedFDeriv_parentComposition_le ((hf t ht).of_le (by simp)) hXreg x hD
    (hB m) (hK m) hA (fun i hi him => ?_) (fun i him => ?_)
  · simpa only [C, add_zero] using hCcomp
  · have hCi : Cf i ≤ B m :=
      (Finset.single_le_sum (fun j _ => hCf j) (Finset.mem_range.mpr (Nat.lt_succ_of_le him))).trans
        (le_add_of_nonneg_left zero_le_one)
    have hjet := hFlow hT hT₁ hD hX hU hPer hF hG
      (fun n _ j hj hjn => hUjets n j ((by decide : 1 ≤ 2).trans hj) hjn) i hi t ht x
    exact hjet.trans (mul_le_mul hCi (pow_le_pow_right₀ hD (Nat.sub_le _ _))
      (by positivity) (zero_le_one.trans (hB m)))
  · have hCi : C' i ≤ K m :=
      Finset.single_le_sum (fun j _ => hC' j) (Finset.mem_range.mpr (Nat.lt_succ_of_le him))
    refine (hJets i t ht (X 0 t x)).trans ?_
    simp only [one_mul, add_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCi hA) (by positivity)

/-- Weighted composition bound (5.8), with the amplitude retained outside
the finite sum of the pure-order constants.

Statement: if `|Dʲf(t)| ≤ C j · A · D^(6j)` for all `j` on `[0, T]`, with `C j ≥ 0`, `A ≥ 0`,
`D ≥ 1`, `ℓ ≥ 0` and `ℓ D⁶ ≤ 1`, then at each time `t ∈ [0, T]` and for every `n`,
`∑_{j ≤ n} ℓʲ sup_x |Dʲf(t)(x)| ≤ (∑_{j ≤ n} C j) · A`. For `f = g∘X` with the composition bound
above this is `‖g∘X‖_[n] ≤ C_n A`, the second bound of (5.8), with no power of `D`. -/
theorem paperProposition51_weightedComposition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T D ℓ A : ℝ} {f : ℝ → Vec3 → E} {C : ℕ → ℝ}
    (hD : 1 ≤ D) (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A) (hscale : ℓ * D ^ (6 : ℕ) ≤ 1)
    (hC : ∀ n, 0 ≤ C n) (hf : ParentLabelJetBound T D f (fun j => C j * A) 6 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), ℓ ^ j * spatialSupNorm (iteratedFDeriv ℝ j (f t))) ≤
      (∑ j ∈ Finset.range (n + 1), C j) * A := by
  apply sum_weighted_labelJets_le_of_power hA (zero_le_one.trans hD) hℓ hscale (fun j _ => hC j)
  intro j _
  apply ciSup_le
  simpa only [add_zero] using hf j t ht

end TorusEuler
