/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.CrossRadialBounds
public import NavierStokes.Nonuniqueness.Exact.OddFields.BallStageSound
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallDerivs

/-!
# Derivative bounds of the radial factors of a stored odd field of scale `22`

## Motivation

The remainder of the radial rule for the cross matrix `X` of the pairings of `Q ψ̄_a` with the
odd inverse fields `Φ_b` (Hou, Wang and Yang, arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46,
for `Θ_s^v ≤ 33.6`) needs bounds of the derivatives of the radial function of a cross pair.
`Forcing.iteratedDerivBoundOn_crossRadialFun_Icc` reduces them to bounds of the derivatives of
the radial factors `columnRadialFactor c l` of the stored field. How large are these, in terms
of the stored numerators of the field?

## The idea

For a field with data rows (`FieldRows`), `cos β` times a column sum at `β` is the sum over the
terms `k` of the first stage of a numerator over `stageScale c l · 2^D` times the number
`ballMode M β c k` (`sum_stageData_mul_ballMode`). So the radial factor of a column is the sum
over `k` of that coefficient times `r · ballMode M (arctan (r / 22)) c k`. A number `ballMode`
is `cos β` times a sine or a cosine of a multiple of `β` over `2^10`, or, for the polar
component, `cos β` times three of them with the weights of the divergence over `2^11`. Each
product `cos β sin (n β)`, `cos β cos (n β)` is a trigonometric sum in `β` of norm `1` and
degree `n + 1`, so its composition with `β = arctan (r / 22)` has the derivative bounds
`∏_{t<e} (n + 1 + 2t) / 22` on the whole line. The weights add up to at most
`(4M + 10) / 2^11` and the degrees are at most `2M + 3`. The factor `r` has the bounds
`32 (1/32)^j` on `[0, 32]`, and the Leibniz rule gives the bounds `ballRadialBound M` of
`r · ballMode`. The bounds of the radial factor are these times the sum of the absolute
coefficients of the column.

## Main results

* `Forcing.ArctanMode u D` (definition): `u ∘ arctan (· / 22)` is smooth with the derivative
  bounds `∏_{t<e} (D + 2t) / 22` on every set.
* `Forcing.arctanMode_cos_mul_sin`, `arctanMode_cos_mul_cos` (scope: all frequencies `n`):
  `cos β sin (n β)` and `cos β cos (n β)` are such functions with `D = n + 1`.
* `Forcing.ArctanMode.combination` (all triples of such functions, all weights): the bounds of
  a combination of three of them.
* `Forcing.contDiff_ballMode_arctan`, `iteratedDerivBoundOn_ballMode_arctan` (all `M`, all
  components, all terms `k < stageCount M c`, all sets): the numbers `ballMode` along
  `β = arctan (r / 22)` are smooth with the bounds `(4M+10)/2^11 ∏_{t<e} (2M+3+2t)/22`.
* `Forcing.ballRadialBound` (definition), `iteratedDerivBoundOn_mul_ballMode_arctan`: the
  bounds of `r · ballMode` on `[0, 32]`.
* `Forcing.columnRadialFactor_eq_sum`, `iteratedDerivBoundOn_columnRadialFactor` (all stored
  odd fields of scale `22` with `M` radial modes, 150 columns and `FieldRows`, all components
  and columns): the radial factor as a sum over the terms of the first stage, and its bounds
  on `[0, 32]`, the sum of the absolute coefficients of the column times `ballRadialBound M`.

## Relations

Uses `OddFields.sum_stageData_mul_ballMode` (`Exact/OddFields/BallStageSound.lean`),
`ballMode`, `ballMode_sin`, `ballMode_cos`, `ballMode_one_lt`, `ballMode_one_ge`,
`two_mul_cos_pred_mode` (`Exact/OddFields/BallStageCoefs.lean`), `fourDivergence_false`,
`fourDivergence_true` (`Exact/OddFields/StageCoefs.lean`), `stageCount_eq`
(`Exact/OddFields/StageSlots.lean`), level 8's `iteratedDerivBoundOn_trigTerms_arctan`,
`contDiff_trigTermsEval_arctan`, `cosOneTerms` (`Profile/FiniteRank/IntermediateBallDerivs.lean`),
PDEAtlas's `trigTermsEval_trigTermsMul`, `trigTermsNorm_trigTermsMul`, `trigTermsDegree_le`,
`IteratedDerivBoundOn.mul`, `add`, `const_mul`, `iteratedDerivBoundOn_pow`, and
`CandidateCoefficients.columnRadialFactor` (`Exact/Forcing/CrossRadial.lean`). Level 8's twin
for its tables is `iteratedDerivBoundOn_interRadialFactor`
(`Profile/FiniteRank/IntermediateBallDerivs.lean`). `Exact/Forcing/CrossRadialSums.lean` puts
the bounds into `iteratedDerivBoundOn_crossRadialFun_Icc`.

## What stays open

Nothing in these statements. The bound of a term is the same for all terms of a field: the
weight `(4M+10)/2^11` and the degree `2M+3` of the largest one.
-/

@[expose] public noncomputable section

open Real CAS.Numerics
open PDE.Analysis
open NavierStokes.Nonuniqueness.FiniteRank (cosOneTerms trigTermsEval_cosOneTerms
  trigTermsNorm_cosOneTerms trigTermsDegree_cosOneTerms trigTermsDegree_trigTermsMul_le
  contDiff_trigTermsEval_arctan iteratedDerivBoundOn_trigTerms_arctan)
open NavierStokes.SpectralProfile.Eigenpair
open NavierStokes.Nonuniqueness.Exact.OddFields
open scoped ContDiff

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-! ### Functions of `β` along `β = arctan (r / 22)` -/

/-- **A function of `β` with the bounds of a trigonometric sum of norm `1` and degree `D`
along the radius**: `r ↦ u (arctan (r / 22))` is smooth on the line, and its derivative of
order `e` is at most `∏_{t<e} (D + 2t) / 22` on every set. -/
structure ArctanMode (u : ℝ → ℝ) (D : ℕ) : Prop where
  /-- The composition with `arctan (r / 22)` is smooth. -/
  smooth : ContDiff ℝ ∞ fun r : ℝ ↦ u (Real.arctan (r / 22))
  /-- The derivative bounds of the composition. -/
  bound : ∀ s : Set ℝ, IteratedDerivBoundOn (fun r ↦ u (Real.arctan (r / 22))) s
    fun e ↦ ∏ t ∈ Finset.range e, ((D + 2 * t : ℕ) : ℝ) / 22

/-- A larger degree gives larger bounds. -/
theorem ArctanMode.mono {u : ℝ → ℝ} {D D' : ℕ} (h : ArctanMode u D) (hD : D ≤ D') :
    ArctanMode u D' :=
  ⟨h.smooth, fun s ↦ (h.bound s).mono fun e ↦
    Finset.prod_le_prod₀ (fun t _ ↦ by positivity) fun t _ ↦
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hD (2 * t))
        (by norm_num)⟩

/-- Equal functions have the same bounds. -/
theorem ArctanMode.congr {u v : ℝ → ℝ} {D : ℕ} (h : ArctanMode u D) (huv : u = v) :
    ArctanMode v D :=
  huv ▸ h

/-- **`cos β` times one trigonometric term of coefficient `1` and frequency `n`** has, along
`β = arctan (r / 22)`, the bounds of degree `n + 1`: the product is a list of terms of norm `1`
and degree at most `n + 1`, and level 8's `iteratedDerivBoundOn_trigTerms_arctan` applies. -/
theorem arctanMode_cos_mul_term (isSin : Bool) (n : ℕ) :
    ArctanMode (fun β ↦ Real.cos β * (⟨1, (n : ℤ), isSin⟩ : TrigTerm).eval β) (n + 1) := by
  have heval : ∀ β : ℝ,
      trigTermsEval (trigTermsMul cosOneTerms [(⟨1, (n : ℤ), isSin⟩ : TrigTerm)]) β =
        Real.cos β * (⟨1, (n : ℤ), isSin⟩ : TrigTerm).eval β := fun β ↦ by
    rw [trigTermsEval_trigTermsMul, trigTermsEval_cosOneTerms, trigTermsEval_cons,
      trigTermsEval_nil, add_zero]
  have hnorm : trigTermsNorm (trigTermsMul cosOneTerms [(⟨1, (n : ℤ), isSin⟩ : TrigTerm)]) =
      1 := by
    rw [trigTermsNorm_trigTermsMul, trigTermsNorm_cosOneTerms, one_mul]
    simp [trigTermsNorm]
  have h1 : trigTermsDegree [(⟨1, (n : ℤ), isSin⟩ : TrigTerm)] ≤ n :=
    trigTermsDegree_le fun t ht ↦ by
      rw [List.mem_singleton.mp ht]
      simp
  have hdeg : trigTermsDegree (trigTermsMul cosOneTerms [(⟨1, (n : ℤ), isSin⟩ : TrigTerm)]) ≤
      n + 1 := by
    have h2 := trigTermsDegree_trigTermsMul_le cosOneTerms [(⟨1, (n : ℤ), isSin⟩ : TrigTerm)]
    rw [trigTermsDegree_cosOneTerms] at h2
    omega
  have hfun : (fun r : ℝ ↦ trigTermsEval
      (trigTermsMul cosOneTerms [(⟨1, (n : ℤ), isSin⟩ : TrigTerm)]) (Real.arctan (r / 22))) =
      fun r : ℝ ↦ Real.cos (Real.arctan (r / 22)) *
        (⟨1, (n : ℤ), isSin⟩ : TrigTerm).eval (Real.arctan (r / 22)) :=
    funext fun r ↦ heval _
  refine ⟨?_, fun s ↦ ?_⟩
  · have h := contDiff_trigTermsEval_arctan
      (trigTermsMul cosOneTerms [(⟨1, (n : ℤ), isSin⟩ : TrigTerm)]) 22
    rw [hfun] at h
    exact h
  · have h := iteratedDerivBoundOn_trigTerms_arctan
      (trigTermsMul cosOneTerms [(⟨1, (n : ℤ), isSin⟩ : TrigTerm)]) hdeg s
    rw [hfun, hnorm] at h
    refine h.mono fun e ↦ le_of_eq ?_
    rw [Rat.cast_one, one_mul]

/-- `cos β sin (n β)` has, along `β = arctan (r / 22)`, the bounds of degree `n + 1`. -/
theorem arctanMode_cos_mul_sin (n : ℕ) :
    ArctanMode (fun β ↦ Real.cos β * Real.sin ((n : ℝ) * β)) (n + 1) :=
  (arctanMode_cos_mul_term true n).congr (funext fun β ↦ by simp [TrigTerm.eval])

/-- `cos β cos (n β)` has, along `β = arctan (r / 22)`, the bounds of degree `n + 1`. -/
theorem arctanMode_cos_mul_cos (n : ℕ) :
    ArctanMode (fun β ↦ Real.cos β * Real.cos ((n : ℝ) * β)) (n + 1) :=
  (arctanMode_cos_mul_term false n).congr (funext fun β ↦ by simp [TrigTerm.eval])

/-- **A combination of three functions with the bounds of degree `D`**, with weights whose
absolute values add up to at most `W`: along `β = arctan (r / 22)` it is smooth, and its
derivative of order `e` is at most `W ∏_{t<e} (D + 2t) / 22` on every set. Bounds add along
sums and a constant factor multiplies them by its absolute value. -/
theorem ArctanMode.combination {u₁ u₂ u₃ : ℝ → ℝ} {D : ℕ} (h₁ : ArctanMode u₁ D)
    (h₂ : ArctanMode u₂ D) (h₃ : ArctanMode u₃ D) (a₁ a₂ a₃ : ℝ) {g : ℝ → ℝ}
    (hg : ∀ β, g β = a₁ * u₁ β + a₂ * u₂ β + a₃ * u₃ β) {W : ℝ}
    (hW : |a₁| + |a₂| + |a₃| ≤ W) :
    ContDiff ℝ ∞ (fun r : ℝ ↦ g (Real.arctan (r / 22))) ∧
      ∀ s : Set ℝ, IteratedDerivBoundOn (fun r ↦ g (Real.arctan (r / 22))) s
        fun e ↦ W * ∏ t ∈ Finset.range e, ((D + 2 * t : ℕ) : ℝ) / 22 := by
  have hfun : (fun r : ℝ ↦ g (Real.arctan (r / 22))) = fun r : ℝ ↦
      a₁ * u₁ (Real.arctan (r / 22)) + a₂ * u₂ (Real.arctan (r / 22)) +
        a₃ * u₃ (Real.arctan (r / 22)) :=
    funext fun r ↦ hg _
  have c₁ : ContDiff ℝ ∞ fun r : ℝ ↦ a₁ * u₁ (Real.arctan (r / 22)) :=
    contDiff_const.mul h₁.smooth
  have c₂ : ContDiff ℝ ∞ fun r : ℝ ↦ a₂ * u₂ (Real.arctan (r / 22)) :=
    contDiff_const.mul h₂.smooth
  have c₃ : ContDiff ℝ ∞ fun r : ℝ ↦ a₃ * u₃ (Real.arctan (r / 22)) :=
    contDiff_const.mul h₃.smooth
  have c₁₂ : ContDiff ℝ ∞ fun r : ℝ ↦
      a₁ * u₁ (Real.arctan (r / 22)) + a₂ * u₂ (Real.arctan (r / 22)) := c₁.add c₂
  rw [hfun]
  refine ⟨c₁₂.add c₃, fun s ↦ ?_⟩
  have b := (((h₁.bound s).const_mul a₁).add c₁ c₂ ((h₂.bound s).const_mul a₂)).add c₁₂ c₃
    ((h₃.bound s).const_mul a₃)
  refine b.mono fun e ↦ ?_
  have hP : 0 ≤ ∏ t ∈ Finset.range e, ((D + 2 * t : ℕ) : ℝ) / 22 :=
    Finset.prod_nonneg fun t _ ↦ by positivity
  have h := mul_le_mul_of_nonneg_right hW hP
  linarith

/-! ### The numbers `ballMode` along the radius -/

/-- Three nonnegative weights over `P > 0`, the third with a minus sign, have absolute values
that add up to their sum over `P`. -/
theorem abs_add_abs_add_abs_neg_le {x y z P B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hP : 0 < P) (h : x + y + z ≤ B) : |x / P| + |y / P| + |-(z / P)| ≤ B / P := by
  rw [abs_of_nonneg (div_nonneg hx hP.le), abs_of_nonneg (div_nonneg hy hP.le), abs_neg,
    abs_of_nonneg (div_nonneg hz hP.le), ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hP.le

/-- **The numbers `ballMode` along `β = arctan (r / 22)` are smooth with the bounds
`(4M+10)/2^11 ∏_{t<e} (2M+3+2t)/22`**, for every `M`, every component `c`, every term
`k < stageCount M c` and every set. A number is `cos β` times a sine or a cosine over `2^10`, or
`cos β` times the three terms of the divergence over `2^11`; each is a combination of at most
three functions `cos β sin (n β)` or `cos β cos (n β)` with `n + 1 ≤ 2M + 3` and weights that
add up to at most `(4M+10)/2^11`. -/
theorem ballMode_arctan_bounds {M c k : ℕ} (hk : k < stageCount M c) :
    ContDiff ℝ ∞ (fun r : ℝ ↦ ballMode M (Real.arctan (r / 22)) c k) ∧
      ∀ s : Set ℝ, IteratedDerivBoundOn (fun r ↦ ballMode M (Real.arctan (r / 22)) c k) s
        fun e ↦ (4 * (M : ℝ) + 10) / 2 ^ 11 *
          ∏ t ∈ Finset.range e, ((2 * M + 3 + 2 * t : ℕ) : ℝ) / 22 := by
  rw [stageCount_eq] at hk
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hone : (1 : ℝ) / 2 ^ 10 ≤ (4 * (M : ℝ) + 10) / 2 ^ 11 := by
    rw [show (1 : ℝ) / 2 ^ 10 = 2 / 2 ^ 11 by norm_num]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  by_cases h1 : c = 1
  · have h2 : ¬c = 2 := by omega
    rw [ite_eq_right h2] at hk
    by_cases hkM : k < M
    · -- the polar component, later columns: three sines
      have hkR : (k : ℝ) + 1 ≤ M := by exact_mod_cast hkM
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      exact ArctanMode.combination (g := fun β ↦ ballMode M β c k) (D := 2 * M + 3)
        (W := (4 * (M : ℝ) + 10) / 2 ^ 11)
        ((arctanMode_cos_mul_sin (2 * k + 2)).mono (by omega))
        ((arctanMode_cos_mul_sin (2 * k + 4)).mono (by omega))
        ((arctanMode_cos_mul_sin (2 * k)).mono (by omega))
        (6 / 2 ^ 11) ((2 * (k : ℝ) + 3) / 2 ^ 11) (-((2 * (k : ℝ) + 1) / 2 ^ 11))
        (fun β ↦ by
          rw [ballMode_one_lt β h1 hkM, fourDivergence_false]
          push_cast
          ring)
        (abs_add_abs_add_abs_neg_le (by norm_num) (by linarith) (by linarith) (by positivity)
          (by linarith))
    · -- the polar component, first column: three cosines
      have hMk : M ≤ k := by omega
      have hmR : ((k - M : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast (by omega : k - M + 1 ≤ M)
      have hm0 : (0 : ℝ) ≤ ((k - M : ℕ) : ℝ) := Nat.cast_nonneg _
      have h2m : ((2 * (k - M) : ℕ) : ℝ) = 2 * ((k - M : ℕ) : ℝ) := by push_cast; rfl
      exact ArctanMode.combination (g := fun β ↦ ballMode M β c k) (D := 2 * M + 3)
        (W := (4 * (M : ℝ) + 10) / 2 ^ 11)
        ((arctanMode_cos_mul_cos (2 * (k - M) + 1)).mono (by omega))
        ((arctanMode_cos_mul_cos (2 * (k - M) + 3)).mono (by omega))
        ((arctanMode_cos_mul_cos (2 * (k - M - 1) + 1)).mono (by omega))
        (6 / 2 ^ 11) ((2 * ((k - M : ℕ) : ℝ) + 2) / 2 ^ 11)
        (-(((2 * (k - M) : ℕ) : ℝ) / 2 ^ 11))
        (fun β ↦ by
          rw [ballMode_one_ge β h1 hMk, fourDivergence_true,
            ← two_mul_cos_pred_mode (k - M) β]
          push_cast
          ring)
        (abs_add_abs_add_abs_neg_le (by norm_num) (by linarith) (by rw [h2m]; linarith)
          (by positivity) (by rw [h2m]; linarith))
  · by_cases hs : c = 2 ∨ k < M
    · -- the swirl and the later columns of the radial component: one sine
      have hkM : k < M := by
        rcases hs with h2 | h
        · rw [ite_eq_left h2] at hk
          exact hk
        · exact h
      exact ArctanMode.combination (g := fun β ↦ ballMode M β c k) (D := 2 * M + 3)
        (W := (4 * (M : ℝ) + 10) / 2 ^ 11)
        ((arctanMode_cos_mul_sin (2 * k + 2)).mono (by omega))
        ((arctanMode_cos_mul_sin (2 * k + 2)).mono (by omega))
        ((arctanMode_cos_mul_sin (2 * k + 2)).mono (by omega))
        (1 / 2 ^ 10) 0 0
        (fun β ↦ by
          rw [ballMode_sin β h1 hs]
          push_cast
          ring)
        (by rw [abs_zero, add_zero, add_zero, abs_of_pos (by positivity)]; exact hone)
    · -- the first column of the radial component: one cosine
      have h2 : ¬c = 2 := fun h ↦ hs (Or.inl h)
      have hMk : M ≤ k := by omega
      rw [ite_eq_right h2] at hk
      exact ArctanMode.combination (g := fun β ↦ ballMode M β c k) (D := 2 * M + 3)
        (W := (4 * (M : ℝ) + 10) / 2 ^ 11)
        ((arctanMode_cos_mul_cos (2 * (k - M) + 1)).mono (by omega))
        ((arctanMode_cos_mul_cos (2 * (k - M) + 1)).mono (by omega))
        ((arctanMode_cos_mul_cos (2 * (k - M) + 1)).mono (by omega))
        (1 / 2 ^ 10) 0 0
        (fun β ↦ by
          rw [ballMode_cos β h1 h2 hMk]
          push_cast
          ring)
        (by rw [abs_zero, add_zero, add_zero, abs_of_pos (by positivity)]; exact hone)

/-- The numbers `ballMode` along `β = arctan (r / 22)` are smooth in `r`: the first part of
`ballMode_arctan_bounds`. -/
theorem contDiff_ballMode_arctan {M c k : ℕ} (hk : k < stageCount M c) :
    ContDiff ℝ ∞ fun r : ℝ ↦ ballMode M (Real.arctan (r / 22)) c k :=
  (ballMode_arctan_bounds hk).1

/-- The derivative bounds of the numbers `ballMode` along `β = arctan (r / 22)`: the second
part of `ballMode_arctan_bounds`. -/
theorem iteratedDerivBoundOn_ballMode_arctan {M c k : ℕ} (hk : k < stageCount M c)
    (s : Set ℝ) :
    IteratedDerivBoundOn (fun r ↦ ballMode M (Real.arctan (r / 22)) c k) s fun e ↦
      (4 * (M : ℝ) + 10) / 2 ^ 11 * ∏ t ∈ Finset.range e, ((2 * M + 3 + 2 * t : ℕ) : ℝ) / 22 :=
  (ballMode_arctan_bounds hk).2 s

/-! ### The factor `r` and the radial factors of the columns -/

/-- On `[0, 32]` the function `r` has the derivative bounds `32 (1/32)^j`. -/
theorem iteratedDerivBoundOn_id_Icc :
    IteratedDerivBoundOn (fun r : ℝ ↦ r) (Set.Icc 0 32) fun j ↦ 32 * (1 / 32) ^ j := by
  have h := iteratedDerivBoundOn_pow (by norm_num : (0 : ℝ) < 32) (s := Set.Icc 0 32)
    (fun x hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2) 1
  refine (h.congr (funext fun r ↦ pow_one r)).mono fun j ↦ le_of_eq ?_
  norm_num

/-- **The derivative bounds of `r · ballMode` on `[0, 32]`** for a field with `M` radial
modes: the binomial convolution of the bounds `32 (1/32)^j` of `r` with the bounds
`(4M+10)/2^11 ∏_{t<e} (2M+3+2t)/22` of the numbers `ballMode` along the radius. -/
def ballRadialBound (M n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (32 * (1 / 32) ^ j) *
    ((4 * (M : ℝ) + 10) / 2 ^ 11 *
      ∏ t ∈ Finset.range (n - j), ((2 * M + 3 + 2 * t : ℕ) : ℝ) / 22)

/-- `r` times a number `ballMode` along `β = arctan (r / 22)` is smooth in `r`. -/
theorem contDiff_mul_ballMode_arctan {M c k : ℕ} (hk : k < stageCount M c) :
    ContDiff ℝ ∞ fun r : ℝ ↦ r * ballMode M (Real.arctan (r / 22)) c k :=
  contDiff_id.mul (contDiff_ballMode_arctan hk)

/-- **The derivative bounds of `r · ballMode` on `[0, 32]`**, for every `M`, every component
and every term `k < stageCount M c`: `ballRadialBound M`, by the Leibniz rule. -/
theorem iteratedDerivBoundOn_mul_ballMode_arctan {M c k : ℕ} (hk : k < stageCount M c) :
    IteratedDerivBoundOn (fun r ↦ r * ballMode M (Real.arctan (r / 22)) c k) (Set.Icc 0 32)
      (ballRadialBound M) :=
  iteratedDerivBoundOn_id_Icc.mul (contDiff_id : ContDiff ℝ ∞ fun r : ℝ ↦ r)
    (contDiff_ballMode_arctan hk) (iteratedDerivBoundOn_ballMode_arctan hk (Set.Icc 0 32))

/-- **The radial factor of a column as a sum over the terms of the first stage**, for a stored
odd field of scale `22` with data rows, every component, every column and every `r`: the sum
over `k` of the numerator of the data row over `stageScale c l · 2^D`, times
`r · ballMode M (arctan (r / 22)) c k`. It is `sum_stageData_mul_ballMode` times `r`. -/
theorem columnRadialFactor_eq_sum {M : ℕ} {B : CandidateCoefficients M 150} {D w d : ℕ}
    {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (hs : B.scale = 22) (c : Fin 3)
    (l : Fin 150) (r : ℝ) :
    B.columnRadialFactor c l r =
      ∑ k : Fin (stageCount M c),
        (signedSlot w l (stageData w M rad sw c k) : ℝ) / (stageScale c l * 2 ^ D) *
          (r * ballMode M (Real.arctan (r / 22)) c k) := by
  unfold CandidateCoefficients.columnRadialFactor
  rw [hs, ← sum_stageData_mul_ballMode hB c l (Real.arctan (r / 22)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **The derivative bounds of the radial factor of a column on `[0, 32]`**, for a stored odd
field of scale `22` with `M` radial modes, 150 columns and data rows, every component and
every column: the sum over the terms of the first stage of the absolute values of the
numerators over `stageScale c l · 2^D`, times `ballRadialBound M`. Bounds add along the sum of
`columnRadialFactor_eq_sum`, and each term has the bounds of
`iteratedDerivBoundOn_mul_ballMode_arctan`. -/
theorem iteratedDerivBoundOn_columnRadialFactor {M : ℕ} {B : CandidateCoefficients M 150}
    {D w d : ℕ} {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (hs : B.scale = 22)
    (c : Fin 3) (l : Fin 150) :
    IteratedDerivBoundOn (B.columnRadialFactor c l) (Set.Icc 0 32) fun n ↦
      (∑ k : Fin (stageCount M c),
        |(signedSlot w l (stageData w M rad sw c k) : ℝ) / (stageScale c l * 2 ^ D)|) *
          ballRadialBound M n := by
  have hsum : IteratedDerivBoundOn (fun r : ℝ ↦ ∑ k : Fin (stageCount M c),
      (signedSlot w l (stageData w M rad sw c k) : ℝ) / (stageScale c l * 2 ^ D) *
        (r * ballMode M (Real.arctan (r / 22)) c k)) (Set.Icc 0 32) fun n ↦
      ∑ k : Fin (stageCount M c),
        |(signedSlot w l (stageData w M rad sw c k) : ℝ) / (stageScale c l * 2 ^ D)| *
          ballRadialBound M n :=
    Ball.IteratedDerivBoundOn.finsetSum
      (fun k _ ↦ contDiff_const.mul (contDiff_mul_ballMode_arctan k.isLt))
      fun k _ ↦ (iteratedDerivBoundOn_mul_ballMode_arctan k.isLt).const_mul _
  refine (hsum.congr (funext fun r ↦ (columnRadialFactor_eq_sum hB hs c l r).symm)).mono
    fun n ↦ le_of_eq ?_
  exact (Finset.sum_mul _ _ _).symm

end NavierStokes.Nonuniqueness.Exact.Forcing
