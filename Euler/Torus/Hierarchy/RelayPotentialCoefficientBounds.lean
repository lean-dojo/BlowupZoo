/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyRelayPotentialCoefficientBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.LinearRelayBounds
public import Euler.Torus.Hierarchy.WaveCompletionBounds

/-!
# Bounds for the potential and pressure coefficients of the linear term of a level

Four coefficients of the linear term of a level are rational in the wave vector `κ` and the strain
`M`, and their weighted derivatives of every order are at most a constant times `D^15`.
`TorusEuler.exists_hierarchyRelayPotentialCoefficientBounds` gives the constants `K n`, if
`ℓ D^16 ≤ 1`, `D ≥ 1` and the derivatives of `M`, `κ` and `1/|κ|²` obey bounds by powers of `D`.
These are `‖Dʲ M‖ ≤ C j D^(6j+1)`, `‖Dʲ κ‖ ≤ C j D^(7j+2)` and `‖Dʲ (1/|κ|²)‖ ≤ C j D^(16j+4)` for
`j ≤ n`. `Euler.Torus.Hierarchy.TwistedRelayCoefficientBudget` applies it.

## Motivation

The potential `Q[V] = -∂ₛ⁻¹ (κ × V) / |κ|²` of a divergence correction, its time derivative (5.33)
and the pressure (5.16) of the transverse equation are primitives in the phase of coefficients
applied to the oscillation `V` and to its source. The coefficients are rational expressions in
the wave vector and in the strain `M` of the parent. How large are they, with all their label
derivatives, in powers of the parent bound `D`? This module proves that the four coefficients,
taken at the normalized wave vector `κ / λ`, have finite weighted budgets with one fixed
exponent: a constant times `D^15` at every order. It is the part of Proposition 5.1 of the
paper (Section 5.2), with Lemma D.2, that the estimates (5.31) and (5.32) of Lemma 5.5 use.
Through Theorem 5.6 these estimates bound the residual of each new approximate solution in the
proof of Theorem 1.1.

## The idea

Call a family of smooth fields of the label admissible with offset `p` if its derivative of
order `j` is at most `C D^(16j + p)`. This is the form (D.6) of the paper, with slope sixteen.
The class is stable under the operations that build the coefficients: a linear map of norm at
most one keeps the offset and the constant; a bilinear map of norm at most one adds the offsets
and multiplies the constants, with a factor `2ⁿ` from Leibniz' rule; sums and differences add
the constants. The inputs are the strain `M` with offset one, the wave vector with offset two
and `1 / |κ|²` with offset four. The largest offset reached is fifteen, in the term
`(κ · Mκ) (κ ×) / |κ|⁴` of the time derivative of the potential. Finally the weighted norm puts
`ℓ^j` on the `j`-th label derivative, and `ℓ D^16 ≤ 1` cancels the slope. This last step is
Lemma D.2(c).

## Main results

* **definition** `TorusEuler.RelayLabelJets`: a family `f t` of smooth fields of the label, over
  any index set, with `‖Dʲ(f t)‖ ≤ C * D ^ (16 * j + p)` for `j ≤ n`, and `C ≥ 0`.
* **lemma** `TorusEuler.RelayLabelJets.bilinear`: for `D ≥ 1` and a bilinear map of norm at most
  one, the product of two such families with offsets `p`, `q` and constants `C`, `B` has offset
  `p + q` and constant `2ⁿ C B`. This is Lemma D.2(a).
* **lemma** `TorusEuler.RelayLabelJets.coefficients`: if `ℓ ≥ 0`, `D ≥ 1`, `ℓ * D ^ 16 ≤ 1` and
  `C ≤ K`, such a family has all weighted derivatives of order at most `n` bounded by
  `K * D ^ p`. This is Lemma D.2(c).
* **lemma** `TorusEuler.exists_hierarchyRelayPotentialCoefficientBounds`: for every table of
  constants `C j ≥ 0` there are constants `K n ≥ 0` such that, for every index set of times,
  `ℓ ≥ 0`, `D ≥ 1` with `ℓ * D ^ 16 ≤ 1`, every `n` and all smooth families `M t`, `κ t` with `κ`
  nowhere zero and, for `j ≤ n`, `‖Dʲ M‖ ≤ C j * D ^ (6 * j + 1)`,
  `‖Dʲ κ‖ ≤ C j * D ^ (7 * j + 2)` and `‖Dʲ (1 / |κ|²)‖ ≤ C j * D ^ (16 * j + 4)`: the four
  coefficients `hierarchyRelayPotentialCoefficient`, `hierarchyRelayTimeAmplitudeCoefficient`,
  `hierarchyRelayPressureAmplitudeCoefficient` and `hierarchyRelayPressureSourceCoefficient`
  have all weighted derivatives of order at most `n` bounded by `K n * D ^ 15`.

## Relations

The four coefficients and `TorusEuler.HierarchyRelayCoefficientJets` are defined in
`Euler.Torus.Hierarchy.LinearRelayBounds`, and the product rule at one point is
`TorusEuler.norm_iteratedFDeriv_bilinear_scaled_le` (`Euler.Torus.Flow.CoframeDerivativeBounds`).
The three hypotheses have the form of the bounds for `M`, for `κ / λ` and for `λ² / |κ|²` in
`TorusEuler.exists_parent_coefficientJetBounds` (`Euler.Torus.Flow.ParentCoframeEstimates`), the
Lean form of Proposition 5.1. In `Euler.Torus.Hierarchy.TwistedRelayCoefficientBudget` the main
result is applied to the coefficients of a parent and joined with the bounds for the coframe
coefficients of `Euler.Torus.Hierarchy.RelayCoframeCoefficientBounds`. The cross product as a
bounded linear map of the wave vector is `TorusEuler.cross3LeftCLM`, with norm at most one by
`TorusEuler.norm_cross3LeftCLM_le` (`Euler.Torus.Hierarchy.WaveCompletionBounds`).

## What stays open

The derivative bounds for `M`, `κ` and `1 / |κ|²` are hypotheses. The constants `K n` depend on
the table `C` and on `n` only, and the exponent fifteen is not claimed to be the smallest.
-/

@[expose] public section

open ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

universe u

private theorem norm_evalRelayMap_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ‖(ContinuousLinearMap.apply ℝ F : E →L[ℝ] (E →L[ℝ] F) →L[ℝ] F).flip‖ ≤ 1 := by
  simp only [ContinuousLinearMap.opNorm_flip, ContinuousLinearMap.apply]
  apply opNorm_le_bound _ zero_le_one
  intro v
  simp only [ContinuousLinearMap.coe_id', id, one_mul]
  rfl

/-- A family `f t` of fields of the label, for `t` in an index set `X`, is smooth and its
derivative of order `j ≤ n` has norm at most `C * D ^ (16 * j + p)` at every label, with `C ≥ 0`.
This is the form (D.6) of the paper for a coefficient, with the slope sixteen in the order and
the offset `p`. The lemmas of this namespace say how the offset and the constant change under
the operations that build the coefficients of the linear term, and `coefficients` turns the
bound into a bound for the weighted derivatives. -/
structure RelayLabelJets {X : Type u} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ℝ) (n p : ℕ) (C : ℝ) (f : X → Vec3 → E) : Prop where
  smooth : ∀ t, ContDiff ℝ ∞ (f t)
  nonneg : 0 ≤ C
  le : ∀ t j, j ≤ n → ∀ a, ‖iteratedFDeriv ℝ j (f t) a‖ ≤ C * D ^ (16 * j + p)

namespace RelayLabelJets

variable {X : Type u} {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {D C B : ℝ} {n p q : ℕ} {f : X → Vec3 → E} {g : X → Vec3 → F}

/-- Composing with a linear map of norm at most one keeps the offset `p` and the constant
`C`. -/
protected theorem map (hf : RelayLabelJets D n p C f) (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) :
    RelayLabelJets D n p C (fun t a => L (f t a)) := by
  refine ⟨fun t => L.contDiff.comp (hf.smooth t), hf.nonneg, ?_⟩
  intro t j hj a
  exact (L.norm_iteratedFDeriv_comp_left (hf.smooth t).contDiffAt (by simp)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (hf.le t j hj a))

/-- The product rule, Lemma D.2(a) of the paper: for `D ≥ 1` and a bilinear map `L` of norm at
most one, if `f` has offset `p` and constant `C` and `g` has offset `q` and constant `B`, then
`L (f, g)` has offset `p + q` and constant `2 ^ n * (C * B)`. Every coefficient of the linear
term that is a product is bounded with this lemma. The proof is Leibniz' rule at each order
`j ≤ n`, in the form `norm_iteratedFDeriv_bilinear_scaled_le`. -/
protected theorem bilinear (hf : RelayLabelJets D n p C f) (hg : RelayLabelJets D n q B g)
    (L : E →L[ℝ] F →L[ℝ] G) (hL : ‖L‖ ≤ 1) (hD : 1 ≤ D) :
    RelayLabelJets D n (p + q) ((2 : ℝ) ^ n * (C * B)) (fun t a => L (f t a) (g t a)) := by
  refine ⟨fun t => (L.contDiff.comp (hf.smooth t)).clm_apply (hg.smooth t),
    mul_nonneg (by positivity) (mul_nonneg hf.nonneg hg.nonneg), ?_⟩
  intro t j hj a
  have hb := norm_iteratedFDeriv_bilinear_scaled_le L hL
    ((hf.smooth t).of_le (by simp : (j : ℕ∞ω) ≤ ∞))
    ((hg.smooth t).of_le (by simp : (j : ℕ∞ω) ≤ ∞)) a
    (p := 16) (fun i hi => hf.le t i (hi.trans hj) a) (fun i hi => hg.le t i (hi.trans hj) a)
  have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
  refine hb.trans ?_
  rw [add_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow (mul_nonneg hf.nonneg hg.nonneg))
    (pow_nonneg (zero_le_one.trans hD) _)

/-- The sum of two families with the same offset has that offset and the sum of the
constants. -/
protected theorem add (hf : RelayLabelJets D n p C f) {g : X → Vec3 → E}
    (hg : RelayLabelJets D n p B g) :
    RelayLabelJets D n p (C + B) (fun t a => f t a + g t a) := by
  refine ⟨fun t => (hf.smooth t).add (hg.smooth t), add_nonneg hf.nonneg hg.nonneg, ?_⟩
  intro t j hj a
  rw [fun_iteratedFDeriv_add_apply ((hf.smooth t).contDiffAt.of_le (by simp))
    ((hg.smooth t).contDiffAt.of_le (by simp))]
  exact (norm_add_le _ _).trans <| by simpa only [add_mul] using add_le_add (hf.le t j hj a) (hg.le t j hj a)

/-- The difference of two families with the same offset has that offset and the sum of the
constants. -/
protected theorem sub (hf : RelayLabelJets D n p C f) {g : X → Vec3 → E}
    (hg : RelayLabelJets D n p B g) :
    RelayLabelJets D n p (C + B) (fun t a => f t a - g t a) := by
  refine ⟨fun t => (hf.smooth t).sub (hg.smooth t), add_nonneg hf.nonneg hg.nonneg, ?_⟩
  intro t j hj a
  rw [fun_iteratedFDeriv_sub_apply ((hf.smooth t).contDiffAt.of_le (by simp))
    ((hg.smooth t).contDiffAt.of_le (by simp))]
  exact (norm_sub_le _ _).trans <| by simpa only [add_mul] using add_le_add (hf.le t j hj a) (hg.le t j hj a)

/-- Multiplying by a real number `s` keeps the offset and multiplies the constant by `|s|`. -/
protected theorem const_smul (hf : RelayLabelJets D n p C f) (s : ℝ) :
    RelayLabelJets D n p (‖s‖ * C) (fun t a => s • f t a) := by
  let L : E →L[ℝ] E := s • ContinuousLinearMap.id ℝ E
  refine ⟨fun t => (hf.smooth t).const_smul s, mul_nonneg (norm_nonneg _) hf.nonneg, ?_⟩
  intro t j hj a
  have hL : ‖L‖ ≤ ‖s‖ := by
    change ‖s • ContinuousLinearMap.id ℝ E‖ ≤ ‖s‖
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_id_le (𝕜 := ℝ) (E := E))
  calc
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j (f t) a‖ :=
      L.norm_iteratedFDeriv_comp_left (hf.smooth t).contDiffAt (by simp)
    _ ≤ ‖s‖ * (C * D ^ (16 * j + p)) :=
      mul_le_mul hL (hf.le t j hj a) (norm_nonneg _) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

/-- For `D ≥ 1` the offset may be raised: a family with offset `p` has every offset `q ≥ p`,
with the same constant. -/
protected theorem mono_power (hf : RelayLabelJets D n p C f) (hD : 1 ≤ D) (hpq : p ≤ q) :
    RelayLabelJets D n q C f := by
  refine ⟨hf.smooth, hf.nonneg, fun t j hj a => (hf.le t j hj a).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (by omega)) hf.nonneg

/-- The scaling step, Lemma D.2(c) of the paper: if `ℓ ≥ 0`, `D ≥ 1`, `ℓ * D ^ 16 ≤ 1` and
`C ≤ K`, then a family with offset `p` and constant `C` has all weighted label and phase
derivatives of order at most `n` bounded by `K * D ^ p`, in the sense of
`HierarchyRelayCoefficientJets`. So the exponent of `D` in the weighted norm does not depend on
the order. The weight `ℓ ^ j` of the `j`-th derivative cancels the factor `D ^ (16 * j)`. -/
protected theorem coefficients (hf : RelayLabelJets D n p C f)
    {ℓ h K : ℝ} (hℓ : 0 ≤ ℓ) (hD : 1 ≤ D) (hscale : ℓ * D ^ (16 : ℕ) ≤ 1)
    (hK : C ≤ K) :
    HierarchyRelayCoefficientJets ℓ h n (K * D ^ p) f := by
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  refine ⟨fun t => (hf.smooth t).comp contDiff_fst,
    hierarchyRelayWordBound_of_phaseIndependent hℓ
      (mul_nonneg (hf.nonneg.trans hK) (pow_nonneg hD₀ _)) hf.smooth ?_⟩
  intro t j hj a
  calc
    _ ≤ ℓ ^ j * (C * D ^ (16 * j + p)) :=
      mul_le_mul_of_nonneg_left (hf.le t j hj a) (pow_nonneg hℓ _)
    _ = (ℓ * D ^ (16 : ℕ)) ^ j * (C * D ^ p) := by rw [mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ C * D ^ p := mul_le_of_le_one_left (mul_nonneg hf.nonneg (pow_nonneg hD₀ _))
      (pow_le_one₀ (mul_nonneg hℓ (pow_nonneg hD₀ _)) hscale)
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (pow_nonneg hD₀ _)

end RelayLabelJets

set_option maxHeartbeats 3000000 in
/-- The four normalized potential and pressure coefficients have a common
finite mixed-derivative budget. The exponent fifteen is independent of
the derivative order and of the time set.

Statement: for every table of constants `C j ≥ 0` there are constants `K n ≥ 0` with the
following property. Let `ℓ ≥ 0` and `D ≥ 1` with `ℓ * D ^ 16 ≤ 1`, and let `M t` and `κ t` be
smooth fields of the label, for `t` in any index set, with `κ` nowhere zero and, for `j ≤ n`,
`‖Dʲ M‖ ≤ C j * D ^ (6 * j + 1)`, `‖Dʲ κ‖ ≤ C j * D ^ (7 * j + 2)` and
`‖Dʲ (1 / ‖κ‖²)‖ ≤ C j * D ^ (16 * j + 4)`. Then the coefficient `-(κ ×) / ‖κ‖²` of the potential,
the coefficient of its time derivative in (5.33), and the two coefficients of the phase
derivative of the pressure in (5.16) have all weighted derivatives of order at most `n` bounded
by `K n * D ^ 15`.

These are four of the seven coefficient bounds behind the estimates (5.31) and (5.32) of
Lemma 5.5 of the paper. In `Euler.Torus.Hierarchy.TwistedRelayCoefficientBudget` they are
applied to the normalized wave vector of a parent. The proof builds each coefficient from `M`,
`κ` and `1 / ‖κ‖²` by the rules of `RelayLabelJets`, reaches offsets at most fifteen, and ends
with `RelayLabelJets.coefficients`. -/
theorem exists_hierarchyRelayPotentialCoefficientBounds
    (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧
      ∀ {X : Type u} {ℓ h D : ℝ}, 0 ≤ ℓ → 1 ≤ D → ℓ * D ^ (16 : ℕ) ≤ 1 →
        ∀ (n : ℕ) (M : X → Vec3 → (Vec3 →L[ℝ] Vec3)) (κ : X → Vec3 → Vec3),
          (∀ t, ContDiff ℝ ∞ (M t)) → (∀ t, ContDiff ℝ ∞ (κ t)) →
          (∀ t a, κ t a ≠ 0) →
          (∀ t j, j ≤ n → ∀ a, ‖iteratedFDeriv ℝ j (M t) a‖ ≤ C j * D ^ (6 * j + 1)) →
          (∀ t j, j ≤ n → ∀ a, ‖iteratedFDeriv ℝ j (κ t) a‖ ≤ C j * D ^ (7 * j + 2)) →
          (∀ t j, j ≤ n → ∀ a,
            ‖iteratedFDeriv ℝ j (fun b => (‖κ t b‖ ^ 2)⁻¹) a‖ ≤ C j * D ^ (16 * j + 4)) →
          HierarchyRelayCoefficientJets ℓ h n (K n * D ^ 15)
            (fun t a => hierarchyRelayPotentialCoefficient (κ t a)) ∧
          HierarchyRelayCoefficientJets ℓ h n (K n * D ^ 15)
            (fun t a => hierarchyRelayTimeAmplitudeCoefficient (M t a) (κ t a)) ∧
          HierarchyRelayCoefficientJets ℓ h n (K n * D ^ 15)
            (fun t a => hierarchyRelayPressureAmplitudeCoefficient (M t a) (κ t a)) ∧
          HierarchyRelayCoefficientJets ℓ h n (K n * D ^ 15)
            (fun t a => hierarchyRelayPressureSourceCoefficient (κ t a)) := by
  let S (n : ℕ) := ∑ j ∈ Finset.range (n + 1), C j
  let L (n : ℕ) : ℝ := 2 ^ n
  let K (n : ℕ) := 2 * L n * S n ^ 2 + 4 * L n ^ 2 * S n ^ 3 + 2 * L n ^ 5 * S n ^ 6
  have hS (n : ℕ) : 0 ≤ S n := Finset.sum_nonneg fun j _ => hC j
  have hL (n : ℕ) : 0 ≤ L n := by dsimp only [L]; positivity
  have hSK (n j : ℕ) (hj : j ≤ n) : C j ≤ S n :=
    Finset.single_le_sum (fun j _ => hC j) (Finset.mem_range.mpr (by omega))
  refine ⟨K, fun n => by have := hS n; have := hL n; dsimp only [K]; positivity, ?_⟩
  intro X ℓ h D hℓ hD hscale n M κ hMs hκs hκnz hM hκ hInv
  let V := Vec3 →L[ℝ] Vec3
  let W := Vec3 →L[ℝ] ℝ
  let T : V →L[ℝ] V :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Vec3) (F := Vec3)).toContinuousLinearEquiv.toContinuousLinearMap
  let I : Vec3 →L[ℝ] W := innerSL ℝ
  let evV : V →L[ℝ] Vec3 →L[ℝ] Vec3 := (ContinuousLinearMap.apply ℝ Vec3).flip
  let evW : W →L[ℝ] Vec3 →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ).flip
  let invSquare (t : X) (a : Vec3) := (‖κ t a‖ ^ 2)⁻¹
  let A := S n
  let B := L n
  have hA : 0 ≤ A := hS n
  have hB : 0 ≤ B := hL n
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hT : ‖T‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    exact le_of_eq (ContinuousLinearMap.adjoint.norm_map v)
  have hI : ‖I‖ ≤ 1 := norm_innerSL_le ℝ
  have hMJets : RelayLabelJets D n 1 A M := by
    refine ⟨hMs, hA, fun t j hj a => (hM t j hj a).trans ?_⟩
    exact mul_le_mul (hSK n j hj) (pow_le_pow_right₀ hD (by omega))
      (pow_nonneg hD₀ _) hA
  have hκJets : RelayLabelJets D n 2 A κ := by
    refine ⟨hκs, hA, fun t j hj a => (hκ t j hj a).trans ?_⟩
    exact mul_le_mul (hSK n j hj) (pow_le_pow_right₀ hD (by omega))
      (pow_nonneg hD₀ _) hA
  have hInvJets : RelayLabelJets D n 4 A invSquare := by
    refine ⟨fun t => ?_, hA, fun t j hj a => (hInv t j hj a).trans ?_⟩
    · change ContDiff ℝ ∞ (fun a => (‖κ t a‖ ^ 2)⁻¹)
      exact ((hκs t).norm_sq ℝ).inv
        (fun a => pow_ne_zero _ (norm_ne_zero_iff.mpr (hκnz t a)))
    · exact mul_le_mul_of_nonneg_right (hSK n j hj) (pow_nonneg hD₀ _)
  have hCross := hκJets.map cross3LeftCLM norm_cross3LeftCLM_le
  have hDot := hκJets.map I hI
  have hAdj := hMJets.map T hT
  have hκM := hMJets.bilinear hκJets evV norm_evalRelayMap_le hD
  have hκAdj := hAdj.bilinear hκJets evV norm_evalRelayMap_le hD
  have hFirst := hκAdj.map cross3LeftCLM norm_cross3LeftCLM_le
  have hSecond := hCross.bilinear hMJets (compL ℝ Vec3 Vec3 Vec3) (norm_compL_le _ _ _ _) hD
  have hCrossSum := hFirst.add hSecond
  have hTimeLinear := hInvJets.bilinear hCrossSum (lsmul ℝ ℝ) opNorm_lsmul_le hD
  have hDotM := hDot.bilinear hκM evW norm_evalRelayMap_le hD
  have hInvTwice := hInvJets.bilinear hInvJets (lsmul ℝ ℝ) opNorm_lsmul_le hD
  have hTimeScalar := hInvTwice.bilinear hDotM (lsmul ℝ ℝ) opNorm_lsmul_le hD
  have hTimeCubic := (hTimeScalar.bilinear hCross (lsmul ℝ ℝ) opNorm_lsmul_le hD).const_smul 2
  have hPressureLin := hDot.bilinear hMJets (compL ℝ Vec3 Vec3 ℝ) (norm_compL_le _ _ _ _) hD
  have hPot := (hInvJets.bilinear hCross (lsmul ℝ ℝ) opNorm_lsmul_le hD).const_smul (-1)
  have hPressureAmp := (hInvJets.bilinear hPressureLin (lsmul ℝ ℝ) opNorm_lsmul_le hD).const_smul (-2)
  have hPressureSrc := hInvJets.bilinear hDot (lsmul ℝ ℝ) opNorm_lsmul_le hD
  have hTime := ((hTimeLinear.mono_power (q := 15) hD (by decide)).sub hTimeCubic)
  have hPot' : RelayLabelJets D n 15 (B * A ^ 2) (fun t a => hierarchyRelayPotentialCoefficient (κ t a)) := by
    have h := hPot.mono_power (q := 15) hD (by decide)
    convert h using 1
    · dsimp only [B, L]; rw [Real.norm_eq_abs, abs_neg, abs_one]; ring
    · funext t a
      simp [hierarchyRelayPotentialCoefficient, invSquare, cross3LeftCLM_apply, smul_smul]
  have hTime' : RelayLabelJets D n 15 (2 * B ^ 2 * A ^ 3 + 2 * B ^ 5 * A ^ 6)
      (fun t a => hierarchyRelayTimeAmplitudeCoefficient (M t a) (κ t a)) := by
    convert hTime using 1
    · dsimp only [B, L]; rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
    · funext t a
      simp only [hierarchyRelayTimeAmplitudeCoefficient, invSquare, cross3LeftCLM_apply,
        lsmul_apply, compL_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply,
        T, I, evV, evW, LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
        smul_smul, smul_eq_mul]
      congr 2
      change 2 * ⟪κ t a, M t a (κ t a)⟫_ℝ / (‖κ t a‖ ^ 2) ^ 2 =
        2 * ((‖κ t a‖ ^ 2)⁻¹ * (‖κ t a‖ ^ 2)⁻¹ * ⟪κ t a, M t a (κ t a)⟫_ℝ)
      rw [div_eq_mul_inv, ← inv_pow, pow_two]
      ring
  have hPressureAmp' : RelayLabelJets D n 15 (2 * B ^ 2 * A ^ 3)
      (fun t a => hierarchyRelayPressureAmplitudeCoefficient (M t a) (κ t a)) := by
    have h := hPressureAmp.mono_power (q := 15) hD (by decide)
    convert h using 1
    · dsimp only [B, L]; rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
    · funext t a
      simp [hierarchyRelayPressureAmplitudeCoefficient, invSquare, I, smul_smul]
      rfl
  have hPressureSrc' : RelayLabelJets D n 15 (B * A ^ 2)
      (fun t a => hierarchyRelayPressureSourceCoefficient (κ t a)) := by
    have h := hPressureSrc.mono_power (q := 15) hD (by decide)
    convert h using 1
    · dsimp only [B, L]; ring
    · funext t a
      rfl
  have hP₁ : 0 ≤ B * A ^ 2 := by positivity
  have hP₂ : 0 ≤ 2 * B ^ 2 * A ^ 3 := by positivity
  have hP₃ : 0 ≤ 2 * B ^ 5 * A ^ 6 := by positivity
  have hPotK : B * A ^ 2 ≤ K n := by
    change B * A ^ 2 ≤ 2 * B * A ^ 2 + 4 * B ^ 2 * A ^ 3 + 2 * B ^ 5 * A ^ 6
    nlinarith only [hP₁, hP₂, hP₃]
  have hTimeK : 2 * B ^ 2 * A ^ 3 + 2 * B ^ 5 * A ^ 6 ≤ K n := by
    change _ ≤ 2 * B * A ^ 2 + 4 * B ^ 2 * A ^ 3 + 2 * B ^ 5 * A ^ 6
    nlinarith only [hP₁, hP₂]
  have hPressK : 2 * B ^ 2 * A ^ 3 ≤ K n := by
    change _ ≤ 2 * B * A ^ 2 + 4 * B ^ 2 * A ^ 3 + 2 * B ^ 5 * A ^ 6
    nlinarith only [hP₁, hP₂, hP₃]
  exact ⟨hPot'.coefficients hℓ hD hscale hPotK, hTime'.coefficients hℓ hD hscale hTimeK,
    hPressureAmp'.coefficients hℓ hD hscale hPressK, hPressureSrc'.coefficients hℓ hD hscale hPotK⟩

end

end TorusEuler
