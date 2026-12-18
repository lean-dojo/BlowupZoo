/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Moments.SeparatedBumps
import NavierStokes.Profiles.Uniform.AngularReset
public import NavierStokes.Analysis.Calculus.JetBounds
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import CAS.CEGA

/-!
# Five profile moments on a reserved positive patch

Five profile edits on a reserved patch change the five integrated moments of (4.15) by a
prescribed debt. They give the five moment corrections on `e⁻⁶ < x < e⁻⁵` in the proof of
Proposition B.8, with angular exponent `b = 1/10`, and the five moment equations (4.42) of
Step 3 of the proof of Theorem 4.6, with `b = -1/2 - λ`. Two axial bumps sit in the left
half of the patch and three angular bumps in the right half, so the two
edits have disjoint supports. Their power moments are independent when the
exponents are distinct (Lemma A.1). For the background `U = G`, `E = A x^b` they are distinct
when `b` is not `-1/2`, `1/2` or `3/2` (`GoodExponent`), the condition of Corollary A.3.
Factoring out the positive amplitude `A` and the axial
background `G` turns the physical moment map into a fixed linear
isomorphism plus a quadratic term (`normalizedMap_identity`), ready for the
small-debt solve of Lemma A.2.

## Main definitions

* `GoodExponent`: the angular exponent avoids coincident moment powers.
* `u`, `e`: the axial and angular edits.
* `normalizedMap`: the normalized moment changes.
* `physicalMoments`, `physicalDebt`: the physical moment changes and debt.

## Main results

* `normalizedMap_identity`: the normalized map is linear plus quadratic.
* `exists_normalized_repair`: one nonlinear inverse for all amplitudes and backgrounds.
* `physicalMoments_eq`: the physical moments through the normalized ones.
* `local_profile_change`: the profile change on the patch.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Corollary A.3: the five-moment map of two `U` bumps and three `E` bumps, solved by
  Lemma A.2.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory
open scoped BigOperators ContDiff Topology

namespace NavierStokes.FiveProfileMoments

open Core (PositiveInterval)
open SeparatedBumps

/-- Coefficients of the two axial and three angular bumps. -/
abbrev Coeff := (Fin 2 → ℝ) × (Fin 3 → ℝ)
/-- The five moment debts. -/
abbrev Debt := Fin 5 → ℝ

/-- The angular exponent `b` avoids the values where two moment powers coincide. -/
def GoodExponent (b : ℝ) : Prop := b ≠ -1 / 2 ∧ b ≠ 1 / 2 ∧ b ≠ 3 / 2

/-- `1 / 10` is a good exponent: it is none of `-1 / 2`, `1 / 2` and `3 / 2`. -/
theorem good_initial : GoodExponent (1 / 10 : ℝ) := by norm_num [GoodExponent]

/-- Outgoing exponents `-1/2 - λ` with `λ > 0` are good. -/
theorem good_outgoing (lam : ℝ) (hlam : 0 < lam) : GoodExponent (-1 / 2 - lam) := by
  unfold GoodExponent
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The power weights `0, b + 1/2` of the axial moments. -/
noncomputable def axialPowers (b : ℝ) : Fin 2 → ℝ := ![0, b + 1 / 2]
/-- The power weights `1/2, b, b - 1` of the angular moments. -/
noncomputable def angularPowers (b : ℝ) : Fin 3 → ℝ := ![1 / 2, b, b - 1]

/-- The axial powers are distinct for a good exponent. -/
theorem axialPowers_injective (b : ℝ) (hb : GoodExponent b) : Injective (axialPowers b) := by
  intro i j hij
  by_contra hne
  fin_cases i <;> fin_cases j <;> norm_num [axialPowers] at hij <;> norm_num at hne
  all_goals exact hb.1 (by linarith)

/-- The angular powers are distinct for a good exponent. -/
theorem angularPowers_injective (b : ℝ) (hb : GoodExponent b) : Injective (angularPowers b) := by
  intro i j hij
  by_contra hne
  fin_cases i <;> fin_cases j <;> norm_num [angularPowers] at hij <;> norm_num at hne
  all_goals first | exact hb.2.1 (by linarith) | exact hb.2.2 (by linarith)

/-- The axial edit on the left half of the patch. -/
@[expose]
noncomputable def u (P : PositiveInterval) (c : Coeff) : ℝ → ℝ := correction P.leftHalf c.1
/-- The angular edit on the right half of the patch. -/
@[expose]
noncomputable def e (P : PositiveInterval) (c : Coeff) : ℝ → ℝ := correction P.rightHalf c.2

/-- The two edits have disjoint supports. -/
private theorem u_mul_e (P : PositiveInterval) (c d : Coeff) (x : ℝ) : u P c x * e P d x = 0 := by
  by_cases hu : u P c x = 0
  · simp [hu]
  by_cases he : e P d x = 0
  · simp [he]
  have hu' := correction_tsupport P.leftHalf c.1 (subset_tsupport _ hu)
  have he' := correction_tsupport P.rightHalf d.2 (subset_tsupport _ he)
  exact False.elim ((not_lt_of_ge he'.1.le) hu'.2)

/-- The axial edit is supported inside the patch. -/
private theorem u_tsupport_patch (P : PositiveInterval)
    (c : Coeff) : tsupport (u P c) ⊆ Ioo P.left P.right := by
  intro x hx
  have hs := correction_tsupport P.leftHalf c.1 hx
  have hm : P.leftHalf.right < P.right := by
    dsimp [PositiveInterval.leftHalf, PositiveInterval.mid]; linarith [P.ordered]
  exact ⟨hs.1, hs.2.trans hm⟩

/-- The angular edit is supported inside the patch. -/
private theorem e_tsupport_patch (P : PositiveInterval)
    (c : Coeff) : tsupport (e P c) ⊆ Ioo P.left P.right := by
  intro x hx
  have hs := correction_tsupport P.rightHalf c.2 hx
  have hm : P.left < P.rightHalf.left := by
    dsimp [PositiveInterval.rightHalf, PositiveInterval.mid]; linarith [P.ordered]
  exact ⟨hm.trans hs.1, hs.2⟩

/-- The axial edit vanishes outside the patch `(P.left, P.right)`. -/
theorem u_zero_outside (P : PositiveInterval) (c : Coeff) {x : ℝ}
    (hx : x ∉ Ioo P.left P.right) : u P c x = 0 :=
  Classical.byContradiction (fun hn ↦ hx (u_tsupport_patch P c (subset_tsupport _ hn)))

/-- The angular edit vanishes outside the patch `(P.left, P.right)`. -/
theorem e_zero_outside (P : PositiveInterval) (c : Coeff) {x : ℝ}
    (hx : x ∉ Ioo P.left P.right) : e P c x = 0 :=
  Classical.byContradiction (fun hn ↦ hx (e_tsupport_patch P c (subset_tsupport _ hn)))

/-- The linear part of the moment map: power moments of the two edits. -/
noncomputable def linearEquiv (P : PositiveInterval) (b : ℝ)
    (hb : GoodExponent b) : Coeff ≃L[ℝ] Coeff :=
  (matrixEquiv P.leftHalf (axialPowers b) (axialPowers_injective b hb)).prodCongr
    (matrixEquiv P.rightHalf (angularPowers b) (angularPowers_injective b hb))

/-- The quadratic part of the normalized moment map. -/
noncomputable def quadraticBilin (P : PositiveInterval) : Coeff →ₗ[ℝ] Coeff →ₗ[ℝ] Coeff :=
  LinearMap.mk₂ ℝ (fun c d ↦ (0, ![0,
      (1 / 2) * ∑ j, squareMoment P.rightHalf 0 j * c.2 j * d.2 j -
        ∑ i, squareMoment P.leftHalf 0 i * c.1 i * d.1 i,
      (1 / 2) * ∑ j, squareMoment P.rightHalf (-1) j * c.2 j * d.2 j]))
    (fun _ _ _ ↦ by ext i <;> fin_cases i <;> simp [Fin.sum_univ_two, Fin.sum_univ_three] <;> ring)
    (fun _ _ _ ↦ by ext i <;> fin_cases i <;> simp [Fin.sum_univ_two, Fin.sum_univ_three] <;> ring)
    (fun _ _ _ ↦ by ext i <;> fin_cases i <;> simp [Fin.sum_univ_two, Fin.sum_univ_three] <;> ring)
    (fun _ _ _ ↦ by ext i <;> fin_cases i <;> simp [Fin.sum_univ_two, Fin.sum_univ_three] <;> ring)

/-- The quadratic part as a continuous bilinear map. -/
noncomputable def quadraticCLM (P : PositiveInterval) : Coeff →L[ℝ] Coeff →L[ℝ] Coeff :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Coeff)
        (F' := Coeff)).toLinearMap.comp (quadraticBilin P))

/-- The five normalized moment changes produced by the coefficients `c`. -/
noncomputable def normalizedMap (P : PositiveInterval) (b : ℝ) (c : Coeff) : Coeff :=
  (![∫ x, u P c x, ∫ x, x ^ (b + 1 / 2) * u P c x],
    ![∫ x, x ^ (1 / 2 : ℝ) * e P c x,
      (∫ x, x ^ b * e P c x) + (1 / 2) * (∫ x, (e P c x) ^ 2) - ∫ x, (u P c x) ^ 2,
      (∫ x, x ^ (b - 1) * e P c x) + (1 / 2) * (∫ x, x ^ (-1 : ℝ) * (e P c x) ^ 2)])

/-- The normalized moment map is its linear part plus its quadratic part. -/
private theorem normalizedMap_identity (P : PositiveInterval) (b : ℝ) (hb : GoodExponent b)
    (c : Coeff) :
    linearEquiv P b hb c + quadraticCLM P c c = normalizedMap P b c := by
  have hUS := correction_square_moment P.leftHalf 0 c.1
  have hES := correction_square_moment P.rightHalf 0 c.2
  have hEP := correction_square_moment P.rightHalf (-1) c.2
  simp only [Real.rpow_zero, one_mul] at hUS hES
  apply Prod.ext
  · ext i
    change matrixEquiv P.leftHalf (axialPowers b) (axialPowers_injective b hb) c.1 i + _ = _
    rw [matrixEquiv_apply]
    fin_cases i <;> simp [quadraticCLM, quadraticBilin, normalizedMap, axialPowers, u]
  · ext i
    change matrixEquiv P.rightHalf (angularPowers b) (angularPowers_injective b hb) c.2 i + _ = _
    rw [matrixEquiv_apply]
    fin_cases i <;> simp [quadraticCLM, quadraticBilin, normalizedMap, angularPowers,
      u, e, hUS, hES, hEP, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

/-- Each derivative of the edits is linear in the coefficients. -/
private theorem spatial_jet_bound (P : PositiveInterval) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Coeff) (x : ℝ),
      |iteratedDeriv k (u P c) x| ≤ C * ‖c‖ ∧ |iteratedDeriv k (e P c) x| ≤ C * ‖c‖ := by
  obtain ⟨CU, hCU, hU⟩ := correction_derivative_bound (n := 2) P.leftHalf k
  obtain ⟨CE, hCE, hE⟩ := correction_derivative_bound (n := 3) P.rightHalf k
  refine ⟨CU + CE + 1, by linarith, fun c x ↦ ⟨?_, ?_⟩⟩
  · exact (hU c.1 x).trans ((mul_le_mul_of_nonneg_left (norm_fst_le c) hCU).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg c)))
  · exact (hE c.2 x).trans ((mul_le_mul_of_nonneg_left (norm_snd_le c) hCE).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg c)))

/-- Uniform version of `spatial_jet_bound` for derivatives up to order `N`. -/
private theorem finite_spatial_jet_bound (P : PositiveInterval) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ≤ N, ∀ (c : Coeff) (x : ℝ),
      |iteratedDeriv k (u P c) x| ≤ C * ‖c‖ ∧ |iteratedDeriv k (e P c) x| ≤ C * ‖c‖ := by
  choose C hC hbound using spatial_jet_bound P
  refine ⟨1 + ∑ k ∈ Finset.range (N + 1), C k,
    by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range (N + 1)) ↦ (hC k).le],
    fun k hk c x ↦ ?_⟩
  have hCK : C k ≤ 1 + ∑ k ∈ Finset.range (N + 1), C k := by
    linarith [Finset.single_le_sum (fun j _ ↦ (hC j).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
  exact ⟨(hbound k c x).1.trans (mul_le_mul_of_nonneg_right hCK (norm_nonneg c)),
    (hbound k c x).2.trans (mul_le_mul_of_nonneg_right hCK (norm_nonneg c))⟩

/-- One fixed nonlinear inverse works for all amplitudes and constant axial
backgrounds, because they have been factored out of the moments. -/
theorem exists_normalized_repair (P : PositiveInterval) (b : ℝ) (hb : GoodExponent b) :
    ∃ (g : Coeff → Coeff) (ε C : ℝ), 0 < ε ∧ 0 < C ∧
      ContDiffOn ℝ ∞ g (Metric.ball 0 ε) ∧ g 0 = 0 ∧
      ∀ d ∈ Metric.ball (0 : Coeff) ε,
        normalizedMap P b (g d) = d ∧ ‖g d‖ ≤ C * ‖d‖ ∧ ‖fderiv ℝ g d‖ ≤ C ∧
        ∀ x : ℝ, 0 < x → 0 < x ^ b + e P (g d) x := by
  obtain ⟨D, hD, hjet⟩ := spatial_jet_bound P 0
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Icc P.rightHalf.left P.rightHalf.right, m ≤ x ^ b :=
    isCompact_Icc.exists_forall_le' (continuousOn_id.rpow_const fun x hx ↦
      Or.inl (P.rightHalf.left_pos.trans_le hx.1).ne')
      fun x hx ↦ Real.rpow_pos_of_pos (P.rightHalf.left_pos.trans_le hx.1) b
  obtain ⟨g, ε, C, hε, hC, hg, hzero, hspec⟩ := UniformAngularReset.exists_positive_solver
    (linearEquiv P b hb) (quadraticCLM P) (e P) (fun x ↦ x ^ b)
    (Icc P.rightHalf.left P.rightHalf.right) hD.le hm (fun c x ↦ (hjet c x).2)
    (fun c x hc ↦ correction_support P.rightHalf c.2 hc) hmin
    (fun x hx ↦ Real.rpow_pos_of_pos hx b)
  refine ⟨g, ε, C, hε, hC, hg, hzero, fun d hd ↦ ?_⟩
  obtain ⟨heq, hnorm, hderiv, -, hpos⟩ := hspec d hd
  change linearEquiv P b hb (g d) + quadraticCLM P (g d) (g d) = d at heq
  rw [normalizedMap_identity] at heq
  exact ⟨heq, hnorm, hderiv, hpos⟩

/-- The edited axial profile `G + A u`. -/
noncomputable def physicalU (P : PositiveInterval) (A G : ℝ) (c : Coeff) (x : ℝ) : ℝ :=
    G + A * u P c x
/-- The edited angular profile `A (x ^ b + e)`. -/
@[expose] noncomputable def physicalE (P : PositiveInterval) (b A : ℝ) (c : Coeff) (x : ℝ) : ℝ :=
    A * (x ^ b + e P c x)

/-- The five moment densities of the edited profiles minus those of the background. -/
noncomputable def physicalDensity (P : PositiveInterval) (b A G : ℝ) (c : Coeff) (x : ℝ) : Debt :=
  ![physicalU P A G c x - G,
    Real.sqrt (2 * x) * (physicalE P b A c x - A * x ^ b),
    physicalU P A G c x * Real.sqrt (2 * x) * physicalE P b A c x -
        G * Real.sqrt (2 * x) * (A * x ^ b),
    (physicalU P A G c x ^ 2 - physicalE P b A c x ^ 2 / 2) - (G ^ 2 - (A * x ^ b) ^ 2 / 2),
    (physicalE P b A c x ^ 2 - (A * x ^ b) ^ 2) / (2 * x)]

/-- The five physical moment changes. -/
@[expose] noncomputable def physicalMoments (P : PositiveInterval) (b A G : ℝ) (c : Coeff) : Debt :=
  fun i ↦ ∫ x, physicalDensity P b A G c x i

/-- The physical debt produced by normalized moments `z` at amplitude `A` and
background `G`. -/
noncomputable def physicalDebt (A G : ℝ) (z : Coeff) : Debt :=
  ![A * z.1 0, Real.sqrt 2 * A * z.2 0,
    Real.sqrt 2 * A ^ 2 * z.1 1 + G * (Real.sqrt 2 * A * z.2 0),
    2 * G * A * z.1 0 - A ^ 2 * z.2 1, A ^ 2 * z.2 2]

/-- The inverse of `physicalDebt`. -/
@[expose] noncomputable def normalizedDebt (A G : ℝ) (d : Debt) : Coeff :=
  (![d 0 / A, (d 2 - G * d 1) / (Real.sqrt 2 * A ^ 2)],
    ![d 1 / (Real.sqrt 2 * A), (2 * G * d 0 - d 3) / A ^ 2, d 4 / A ^ 2])

/-- `physicalDebt` inverts `normalizedDebt`. -/
theorem physical_normalized_debt (A G : ℝ) (hA : A ≠ 0) (d : Debt) :
    physicalDebt A G (normalizedDebt A G d) = d := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  ext i
  fin_cases i <;> simp [physicalDebt, normalizedDebt] <;> field_simp
  all_goals ring

/-- `physicalDebt` as a continuous linear equivalence. -/
private noncomputable def physicalEquiv (A G : ℝ) (hA : A ≠ 0) : Coeff ≃L[ℝ] Debt :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := physicalDebt A G
      invFun := normalizedDebt A G
      left_inv := fun c ↦ by
        have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
        apply Prod.ext
        · ext i
          fin_cases i <;> simp [physicalDebt, normalizedDebt] <;> field_simp
        · ext i
          fin_cases i <;> simp [physicalDebt, normalizedDebt] <;> field_simp
          ring
      right_inv := physical_normalized_debt A G hA
      map_add' := fun c d ↦ by ext i; fin_cases i <;> simp [physicalDebt] <;> ring
      map_smul' := fun r c ↦ by ext i; fin_cases i <;> simp [physicalDebt, smul_eq_mul] <;> ring }

/-- The normalized moment densities. -/
noncomputable def normalizedDensity (P : PositiveInterval) (b : ℝ) (c : Coeff) (x : ℝ) : Coeff :=
  (![u P c x, x ^ (b + 1 / 2) * u P c x],
    ![x ^ (1 / 2 : ℝ) * e P c x,
      x ^ b * e P c x + (1 / 2) * e P c x ^ 2 - u P c x ^ 2,
      x ^ (b - 1) * e P c x + (1 / 2) * (x ^ (-1 : ℝ) * e P c x ^ 2)])

/-- The physical density is the physical debt of the normalized density. -/
private theorem physicalDensity_eq (P : PositiveInterval) (b A G : ℝ) (c : Coeff) (x : ℝ) :
    physicalDensity P b A G c x = physicalDebt A G (normalizedDensity P b c x) := by
  by_cases hx : 0 < x
  · have hs : Real.sqrt (2 * x) = Real.sqrt 2 * x ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow x]
    have hplus : x ^ (b + 1 / 2) = x ^ b * x ^ (1 / 2 : ℝ) := Real.rpow_add hx _ _
    have hminus : x ^ (b - 1) = x ^ b * x⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one]
    have hJ : physicalU P A G c x * Real.sqrt (2 * x) * physicalE P b A c x -
        G * Real.sqrt (2 * x) * (A * x ^ b) =
        A ^ 2 * (Real.sqrt (2 * x) * x ^ b) * u P c x + G * A * Real.sqrt (2 * x) * e P c x := by
      calc
        _ = A ^ 2 * (Real.sqrt (2 * x) * x ^ b) * u P c x + G * A * Real.sqrt (2 * x) * e P c x +
            (A ^ 2 * Real.sqrt (2 * x)) * (u P c x * e P c x) := by cas
        _ = _ := by rw [u_mul_e]; ring
    ext i
    fin_cases i
    · simp [physicalDensity, physicalDebt, normalizedDensity, physicalU]
    · simp [physicalDensity, physicalDebt, normalizedDensity, physicalE, hs]
      ring
    · simp only [physicalDensity, physicalDebt, normalizedDensity]
      change physicalU P A G c x * Real.sqrt (2 * x) * physicalE P b A c x -
        G * Real.sqrt (2 * x) * (A * x ^ b) =
          Real.sqrt 2 * A ^ 2 * (x ^ (b + 1 / 2) * u P c x) +
            G * (Real.sqrt 2 * A * (x ^ (1 / 2 : ℝ) * e P c x))
      rw [hJ, hs, hplus]
      ring
    · simp [physicalDensity, physicalDebt, normalizedDensity, physicalU, physicalE]
      ring
    · simp [physicalDensity, physicalDebt, normalizedDensity, physicalE, hminus, Real.rpow_neg_one]
      field_simp [hx.ne'] ; ring
  · have hx' : x ∉ Ioo P.left P.right := fun h ↦ hx (P.left_pos.trans h.1)
    have hu := u_zero_outside P c hx'
    have he := e_zero_outside P c hx'
    ext i
    fin_cases i <;> simp [physicalDensity, physicalDebt, normalizedDensity,
        physicalU, physicalE, hu, he]

/-- The normalized density is integrable. -/
private theorem normalizedDensity_integrable (P : PositiveInterval) (b : ℝ) (c : Coeff) :
    Integrable (normalizedDensity P b c) := by
  have hu := weighted_correction_integrable P.leftHalf 0 c.1
  have huu := weighted_square_integrable P.leftHalf 0 c.1
  have hee := weighted_square_integrable P.rightHalf 0 c.2
  simp only [Real.rpow_zero, one_mul] at hu huu hee
  apply Integrable.prodMk
  · apply Integrable.of_eval
    intro i
    fin_cases i
    · exact hu
    · exact weighted_correction_integrable P.leftHalf (b + 1 / 2) c.1
  · apply Integrable.of_eval
    intro i
    fin_cases i
    · exact weighted_correction_integrable P.rightHalf (1 / 2) c.2
    · exact ((weighted_correction_integrable P.rightHalf b c.2).add (hee.const_mul (1 / 2))).sub huu
    · exact (weighted_correction_integrable P.rightHalf (b - 1) c.2).add
        ((weighted_square_integrable P.rightHalf (-1) c.2).const_mul (1 / 2))

/-- The physical moments are the physical debt of the normalized moments. -/
theorem physicalMoments_eq (P : PositiveInterval) (b A G : ℝ) (c : Coeff) :
    physicalMoments P b A G c = physicalDebt A G (normalizedMap P b c) := by
  -- `physicalDebt A G` is linear for every `A`, hence a continuous linear map.
  let L : Coeff →L[ℝ] Debt := LinearMap.toContinuousLinearMap
    { toFun := physicalDebt A G
      map_add' := fun c d ↦ by ext i; fin_cases i <;> simp [physicalDebt] <;> ring
      map_smul' := fun r c ↦ by ext i; fin_cases i <;> simp [physicalDebt, smul_eq_mul] <;> ring }
  have hi := normalizedDensity_integrable P b c
  have hn : (∫ x, normalizedDensity P b c x) = normalizedMap P b c := by
    have huu := weighted_square_integrable P.leftHalf 0 c.1
    have hee := weighted_square_integrable P.rightHalf 0 c.2
    simp only [Real.rpow_zero, one_mul] at huu hee
    apply Prod.ext
    · ext i
      rw [fst_integral hi, eval_integral hi.fst.eval i]
      fin_cases i <;> rfl
    · ext i
      rw [snd_integral hi, eval_integral hi.snd.eval i]
      fin_cases i
      · rfl
      · change (∫ x, x ^ b * e P c x + (1 / 2) * e P c x ^ 2 - u P c x ^ 2) = _
        unfold u e
        have hs := integral_sub ((weighted_correction_integrable P.rightHalf b c.2).add
            (hee.const_mul (1 / 2))) huu
        simp only [Pi.add_apply] at hs
        rw [hs, integral_add (weighted_correction_integrable P.rightHalf b c.2)
            (hee.const_mul (1 / 2)), integral_const_mul]
        rfl
      · change (∫ x, x ^ (b - 1) * e P c x + (1 / 2) * (x ^ (-1 : ℝ) * e P c x ^ 2)) = _
        unfold e
        rw [integral_add (weighted_correction_integrable P.rightHalf (b - 1) c.2)
          ((weighted_square_integrable P.rightHalf (-1) c.2).const_mul (1 / 2)), integral_const_mul]
        rfl
  have h := L.integral_comp_comm hi
  rw [hn] at h
  ext i
  have hc := congrFun h i
  rw [eval_integral (L.integrable_comp hi).eval i] at hc
  change (∫ x, physicalDensity P b A G c x i) = _
  simp only [physicalDensity_eq]
  exact hc

/-- The physical density vanishes outside the patch. -/
theorem physicalDensity_zero_outside (P : PositiveInterval) (b A G : ℝ) (c : Coeff) {x : ℝ}
    (hx : x ∉ Ioo P.left P.right) : physicalDensity P b A G c x = 0 := by
  have hu := u_zero_outside P c hx
  have he := e_zero_outside P c hx
  rw [physicalDensity_eq]
  ext i
  fin_cases i <;> simp [physicalDebt, normalizedDensity, hu, he]

/-- Each physical density is integrable. -/
theorem physicalDensity_integrable (P : PositiveInterval) (b A G : ℝ) (hA : A ≠ 0)
    (c : Coeff) (i : Fin 5) :
    Integrable (fun x ↦ physicalDensity P b A G c x i) := by
  have hi := (physicalEquiv A G hA).toContinuousLinearMap.integrable_comp
    (normalizedDensity_integrable P b c)
  have he := (ContinuousLinearMap.proj i : Debt →L[ℝ] ℝ).integrable_comp hi
  simp only [physicalDensity_eq]
  exact he

/-- The normalized debt is smooth in smooth parameters. -/
theorem normalizedDebt_contDiffOn {S : Set ℝ} {A G : ℝ → ℝ} {d : ℝ → Debt}
    (hA : ContDiffOn ℝ ∞ A S) (hG : ContDiffOn ℝ ∞ G S) (hd : ContDiffOn ℝ ∞ d S)
    (hAn : ∀ p ∈ S, A p ≠ 0) :
    ContDiffOn ℝ ∞ (fun p ↦ normalizedDebt (A p) (G p) (d p)) S := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  apply ContDiffOn.prodMk
  · apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · exact (contDiffOn_pi.mp hd 0).div hA hAn
    · exact ((contDiffOn_pi.mp hd 2).sub (hG.mul (contDiffOn_pi.mp hd 1))).div
        (contDiffOn_const.mul (hA.pow 2)) (fun p hp ↦ mul_ne_zero hs (pow_ne_zero 2 (hAn p hp)))
  · apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · exact (contDiffOn_pi.mp hd 1).div (contDiffOn_const.mul hA)
          (fun p hp ↦ mul_ne_zero hs (hAn p hp))
    · exact (((contDiffOn_const.mul hG).mul (contDiffOn_pi.mp hd 0)).sub
          (contDiffOn_pi.mp hd 3)).div
        (hA.pow 2) (fun p hp ↦ pow_ne_zero 2 (hAn p hp))
    · exact (contDiffOn_pi.mp hd 4).div (hA.pow 2) (fun p hp ↦ pow_ne_zero 2 (hAn p hp))

/-- For smooth `A`, `G` and `d` with `A` nowhere zero, `p ↦ normalizedDebt (A p) (G p) (d p)`
is smooth. -/
theorem normalizedDebt_contDiff {A G : ℝ → ℝ} {d : ℝ → Debt}
    (hA : ContDiff ℝ ∞ A) (hG : ContDiff ℝ ∞ G) (hd : ContDiff ℝ ∞ d)
    (hAn : ∀ p, A p ≠ 0) : ContDiff ℝ ∞ (fun p ↦ normalizedDebt (A p) (G p) (d p)) :=
  contDiffOn_univ.mp
      (normalizedDebt_contDiffOn hA.contDiffOn hG.contDiffOn hd.contDiffOn (fun p _ ↦ hAn p))

/-- A smooth solver has bounded jets up to order `N` on the half ball. -/
theorem smooth_solver_jet_bound {g : Coeff → Coeff} {r : ℝ} (hr : 0 < r)
    (hg : ContDiffOn ℝ ∞ g (Metric.ball 0 r)) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ k ≤ N, ∀ z ∈ Metric.closedBall (0 : Coeff) (r / 2),
      ‖iteratedFDeriv ℝ k g z‖ ≤ B := by
  have hsub : Metric.closedBall (0 : Coeff) (r / 2) ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball (by linarith)
  have hsingle : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ Metric.closedBall (0 : Coeff) (r / 2), ‖iteratedFDeriv ℝ k g z‖ ≤ B := by
    intro k
    have hc := hg.continuousOn_iteratedFDerivWithin (m := k)
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)) Metric.isOpen_ball.uniqueDiffOn
    have he : ContinuousOn (iteratedFDeriv ℝ k g) (Metric.closedBall (0 : Coeff) (r / 2)) := by
      apply (hc.mono hsub).congr
      intro z hz
      exact (iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball (hsub hz)).symm
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Coeff) (r / 2)).exists_bound_of_continuousOn he
    exact ⟨max B 0, le_max_right _ _, fun z hz ↦ (hB z hz).trans (le_max_left _ _)⟩
  choose B hB hbound using hsingle
  refine ⟨1 + ∑ k ∈ Finset.range (N + 1), B k, ?_, ?_⟩
  · have hs := Finset.sum_nonneg (s := Finset.range (N + 1)) (fun k _ ↦ hB k)
    linarith
  · intro k hk z hz
    have hs := Finset.single_le_sum (fun j _ ↦ hB j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact (hbound k z hz).trans (by linarith)

/-- Higher parameter jets of the nonlinear branch are small when
the corresponding normalized-debt jets are small. The stronger input scale
`tau^(N+1)` gives a simple uniform linear output scale for every order `≤N`.
No derivatives of the solution are supplied as hypotheses. -/
theorem smooth_solver_parameter_jets {g : Coeff → Coeff} {r C : ℝ}
    (hg : ContDiffOn ℝ ∞ g (Metric.ball 0 r))
    (hvalue : ∀ z ∈ Metric.ball (0 : Coeff) r, ‖g z‖ ≤ C * ‖z‖) (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℝ → Coeff), ContDiff ℝ ∞ f →
      ∀ (tau x : ℝ), 0 < tau → tau ≤ min 1 (r / 2) →
        (∀ j ≤ N, ‖iteratedFDeriv ℝ j f x‖ ≤ tau ^ (N + 1)) →
        ∀ k ≤ N, ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤ K * tau := by
  rcases le_or_gt r 0 with hr | hr
  · -- No scale satisfies `0 < τ ≤ r / 2`.
    refine ⟨1, one_pos, fun _ _ tau _ htau hmax _ _ _ ↦ ?_⟩
    have htr : tau ≤ r / 2 := hmax.trans (min_le_right _ _)
    linarith
  obtain ⟨B, hB, hgb⟩ := smooth_solver_jet_bound hr hg N
  let K : ℝ := max C 0 + (N.factorial : ℝ) * B
  have hK : 0 < K := by
    dsimp only [K]
    exact add_pos_of_nonneg_of_pos (le_max_right C 0) (by positivity)
  refine ⟨K, hK, ?_⟩
  intro f hf tau x htau hmax hfj k hk
  have ht1 : tau ≤ 1 := hmax.trans (min_le_left _ _)
  have htr : tau ≤ r / 2 := hmax.trans (min_le_right _ _)
  have hpow : tau ^ (N + 1) ≤ tau := by
    simpa only [pow_one] using pow_le_pow_of_le_one htau.le ht1 (show 1 ≤ N + 1 by omega)
  have hfx : ‖f x‖ ≤ tau := by
    simpa only [norm_iteratedFDeriv_zero] using (hfj 0 (Nat.zero_le N)).trans hpow
  have hxclosed : f x ∈ Metric.closedBall (0 : Coeff) (r / 2) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hfx.trans htr
  have hxball : f x ∈ Metric.ball (0 : Coeff) r := by
    simpa only [Metric.mem_ball, dist_zero_right] using hfx.trans_lt
        (lt_of_le_of_lt htr (by linarith))
  by_cases hk0 : k = 0
  · subst k
    rw [norm_iteratedFDeriv_zero]
    exact (((hvalue _ hxball).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left hfx (le_max_right C 0))).trans
      (mul_le_mul_of_nonneg_right
        (by dsimp [K]; exact le_add_of_nonneg_right (by positivity)) htau.le)
  let V : Set ℝ := f ⁻¹' Metric.ball (0 : Coeff) r
  have hV : IsOpen V := Metric.isOpen_ball.preimage hf.continuous
  have hxV : x ∈ V := hxball
  have hchain := norm_iteratedFDerivWithin_comp_le hg hf.contDiffOn
    (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)) Metric.isOpen_ball.uniqueDiffOn hV.uniqueDiffOn
    (show MapsTo f V (Metric.ball 0 r) from fun _ hy ↦ hy) hxV (C := B) (D := tau)
    (fun j hj ↦ ?_) (fun j _ hjk ↦ ?_)
  · rw [iteratedFDerivWithin_of_isOpen k hV hxV] at hchain
    have hfac : (k.factorial : ℝ) * B ≤ (N.factorial : ℝ) * B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) hB.le
    have hp : tau ^ k ≤ tau := by
      simpa only [pow_one] using pow_le_pow_of_le_one htau.le ht1 (show 1 ≤ k by omega)
    exact (hchain.trans (mul_le_mul hfac hp (pow_nonneg htau.le k) (by positivity))).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith [le_max_right C 0]) htau.le)
  · rw [iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball hxball]
    exact hgb j (hj.trans hk) _ hxclosed
  · rw [iteratedFDerivWithin_of_isOpen j hV hxV]
    exact (hfj j (hjk.trans hk)).trans
      (pow_le_pow_of_le_one htau.le ht1 (by omega : j ≤ N + 1))

/-- Evaluate the `k`-th derivative of a bump combination at `x`. -/
noncomputable def jetEval {n : ℕ} (P : PositiveInterval) (k : ℕ) (x : ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ ∑ i, c i * iteratedDeriv k (bump P i) x
      map_add' := fun c d ↦ by simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }

/-- Evaluate the `k`-th derivative of the axial edit. -/
noncomputable def uJetEval (P : PositiveInterval) (k : ℕ) (x : ℝ) : Coeff →L[ℝ] ℝ :=
  (jetEval P.leftHalf k x).comp (ContinuousLinearMap.fst ℝ _ _)

/-- Evaluate the `k`-th derivative of the angular edit. -/
private noncomputable def eJetEval (P : PositiveInterval) (k : ℕ) (x : ℝ) : Coeff →L[ℝ] ℝ :=
  (jetEval P.rightHalf k x).comp (ContinuousLinearMap.snd ℝ _ _)

/-- Every mixed parameter/radial jet of the fixed bump family is
controlled by the corresponding parameter jet of its coefficients. -/
theorem mixed_jet_bound (P : PositiveInterval) (N : ℕ) :
    ∃ J : ℝ, 0 < J ∧ ∀ k ≤ N, ∀ (m : ℕ) (v : ℝ → Coeff) (eta : ℝ),
      ContDiffAt ℝ ∞ v eta → ∀ x : ℝ,
        ‖iteratedFDeriv ℝ m (fun p ↦ iteratedDeriv k (u P (v p)) x) eta‖ ≤
          J * ‖iteratedFDeriv ℝ m v eta‖ ∧
        ‖iteratedFDeriv ℝ m (fun p ↦ iteratedDeriv k (e P (v p)) x) eta‖ ≤
          J * ‖iteratedFDeriv ℝ m v eta‖ := by
  obtain ⟨J, hJ, hjets⟩ := finite_spatial_jet_bound P N
  refine ⟨J, hJ, ?_⟩
  intro k hk m v eta hv x
  have uJetEval_apply (c : Coeff) : uJetEval P k x c = iteratedDeriv k (u P c) x :=
    (correction_iteratedDeriv P.leftHalf c.1 k x).symm
  have eJetEval_apply (c : Coeff) : eJetEval P k x c = iteratedDeriv k (e P c) x :=
    (correction_iteratedDeriv P.rightHalf c.2 k x).symm
  have hL (L : Coeff →L[ℝ] ℝ) : ‖iteratedFDeriv ℝ m (L ∘ v) eta‖ ≤
      ‖L‖ * ‖iteratedFDeriv ℝ m v eta‖ := by
    rw [L.iteratedFDeriv_comp_left hv (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))]
    exact L.norm_compContinuousMultilinearMap_le _
  have hU : ‖uJetEval P k x‖ ≤ J := by
    apply ContinuousLinearMap.opNorm_le_bound _ hJ.le
    intro c
    simpa only [uJetEval_apply, Real.norm_eq_abs] using (hjets k hk c x).1
  have hE : ‖eJetEval P k x‖ ≤ J := by
    apply ContinuousLinearMap.opNorm_le_bound _ hJ.le
    intro c
    simpa only [eJetEval_apply, Real.norm_eq_abs] using (hjets k hk c x).2
  have heU : (fun p ↦ iteratedDeriv k (u P (v p)) x) = uJetEval P k x ∘ v :=
    funext (fun p ↦ (uJetEval_apply (v p)).symm)
  have heE : (fun p ↦ iteratedDeriv k (e P (v p)) x) = eJetEval P k x ∘ v :=
    funext (fun p ↦ (eJetEval_apply (v p)).symm)
  rw [heU, heE]
  exact ⟨(hL _).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _)),
    (hL _).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))⟩

/-- The scaled edits are supported inside the patch. -/
theorem physical_edits_tsupport (P : PositiveInterval) (A : ℝ) (c : Coeff) :
    tsupport (fun x ↦ A * u P c x) ⊆ Ioo P.left P.right ∧
    tsupport (fun x ↦ A * e P c x) ⊆ Ioo P.left P.right :=
  ⟨tsupport_mul_subset_right.trans (u_tsupport_patch P c),
    tsupport_mul_subset_right.trans (e_tsupport_patch P c)⟩

/-- The moment density change from editing profiles `U, E` by `dU, dE`. -/
@[expose] noncomputable def profileChangeDensity (U E dU dE : ℝ → ℝ) (x : ℝ) : Debt :=
  ![(U x + dU x) - U x,
    Real.sqrt (2 * x) * ((E x + dE x) - E x),
    (U x + dU x) * Real.sqrt (2 * x) * (E x + dE x) - U x * Real.sqrt (2 * x) * E x,
    ((U x + dU x) ^ 2 - (E x + dE x) ^ 2 / 2) - ((U x) ^ 2 - (E x) ^ 2 / 2),
    ((E x + dE x) ^ 2 - (E x) ^ 2) / (2 * x)]

/-- Only agreement with the power background on the reserved patch is needed;
the profiles outside the patch are arbitrary and are preserved exactly. -/
theorem local_profile_change (P : PositiveInterval) (b A G : ℝ) (c : Coeff) (U E : ℝ → ℝ)
    (hU : ∀ x ∈ Ioo P.left P.right, U x = G)
    (hE : ∀ x ∈ Ioo P.left P.right, E x = A * x ^ b) (x : ℝ) :
    profileChangeDensity U E (fun y ↦ A * u P c y) (fun y ↦ A * e P c y) x =
      physicalDensity P b A G c x := by
  by_cases hx : x ∈ Ioo P.left P.right
  · ext i
    fin_cases i <;> dsimp only [profileChangeDensity, physicalDensity, physicalU, physicalE] <;>
      simp only [hU x hx, hE x hx] <;> ring_nf
  · rw [physicalDensity_zero_outside P b A G c hx]
    ext i
    fin_cases i <;> simp [profileChangeDensity, u_zero_outside P c hx, e_zero_outside P c hx]

/-- `normalizedDebt` as a continuous linear map. -/
private noncomputable def normalizationCLM (A G : ℝ) : Debt →L[ℝ] Coeff :=
  ∑ i : Fin 5, ContinuousLinearMap.smulRightL ℝ ℝ ℝ Debt Coeff
    (ContinuousLinearMap.proj i) (normalizedDebt A G (Pi.single i 1))

/-- The fixed smooth weights in the normalization preserve smallness of every
finite parameter jet. This bridges physical row estimates to the nonlinear
solver's normalized-debt estimates. -/
theorem compact_normalizedDebt_jets (S : Set ℝ) (hS : IsCompact S) {A G : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hG : ContDiff ℝ ∞ G) (hAn : ∀ p, A p ≠ 0) (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℝ → Debt, ContDiff ℝ ∞ d → ∀ D : ℝ, 0 ≤ D →
      JetBounds.FiniteJetBound N d S D →
      JetBounds.FiniteJetBound N (fun p ↦ normalizedDebt (A p) (G p) (d p)) S (K * D) := by
  have hF : ContDiff ℝ ∞ (fun p ↦ normalizationCLM (A p) (G p)) :=
    ContDiff.sum fun i _ ↦
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Debt Coeff
        (ContinuousLinearMap.proj i)).contDiff.comp
        (normalizedDebt_contDiff hA hG contDiff_const hAn)
  obtain ⟨B, hB, hFb⟩ := JetBounds.exists_finiteJetBound (m := N) hS
    (fun _ _ ↦ hF.contDiffAt.of_le (by simp))
  refine ⟨(2 : ℝ) ^ N * B, by positivity, ?_⟩
  intro d hd D hD hdb n hn p hp
  have heq : (fun p ↦ normalizedDebt (A p) (G p) (d p)) =
      fun p ↦ normalizationCLM (A p) (G p) (d p) :=
    funext fun p ↦ by
      ext i <;> fin_cases i <;> simp [normalizationCLM, normalizedDebt, Fin.sum_univ_five] <;> ring
  rw [heq]
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun p ↦ normalizationCLM (A p) (G p)) p‖ *
          ‖iteratedFDeriv ℝ (n - i) d p‖ :=
      norm_iteratedFDeriv_clm_apply hF hd p (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B * D := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hFb i (hin.trans hn) p hp) (Nat.cast_nonneg _))
        (hdb (n - i) ((Nat.sub_le _ _).trans hn) p hp) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ n * B * D := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose n
    _ ≤ ((2 : ℝ) ^ N * B) * D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hn) hB.le) hD

end NavierStokes.FiveProfileMoments
