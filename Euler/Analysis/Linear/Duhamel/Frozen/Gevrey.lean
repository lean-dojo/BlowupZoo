/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Continuous.Path.Calculus

public import Euler.Analysis.Linear.Duhamel.Gevrey
public import Euler.Analysis.Parameters.Sobolev.Algebra.Coefficient
import Euler.Analysis.Parameters.Sobolev.Algebra.Linear

/-!
# A frozen bounded-operator equation for the forward solve

At a chosen parameter `x`, Duhamel's formula gives an equation whose coefficient
is the identity minus the fixed Green operator applied to the coefficient difference.
At `x` this coefficient is the identity, so the fixed-Sobolev inverse estimate
can use the identity inverse.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

section

noncomputable section

namespace Euler.LinearDuhamel

open Set ContinuousLinearMap Euler.ContinuousTimeIntegral Euler.ContinuousPathCalculus
open scoped ContDiff

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T) (B : P → C(Icc (0 : ℝ) T, E →L[ℝ] E))
  (U : ∀ x, Evolution T hT (B x))
  (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)

private local instance : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T, E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T, E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T, E →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T, E →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (C(Icc (0 : ℝ) T, E) →L[ℝ] C(Icc (0 : ℝ) T, E)) :=
    inferInstance
private local instance : NormedSpace ℝ (C(Icc (0 : ℝ) T, E) →L[ℝ] C(Icc (0 : ℝ) T, E)) :=
    inferInstance

/-- The exact frozen coefficient, using the weighted Green operator. -/
@[expose] def frozenOperator (x y : P) : C(Icc (0 : ℝ) T, E) →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  ContinuousLinearMap.id ℝ _ -
      ((U x).weightedForcing g hg).comp (multiplier (B y) - multiplier (B x))

/-- The exact transformed data under the fixed homogeneous and Green operators. -/
def frozenForcing (f : P → C(Icc (0 : ℝ) T, E)) (a₀ : P → E) (x y : P) : C(Icc (0 : ℝ) T, E) :=
  (U x).weightedInitial g hg (a₀ y) + (U x).weightedForcing g hg (f y)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The frozen coefficient at its base parameter is the identity. -/
theorem frozenOperator_self (x : P) :
    frozenOperator T hT B U g hg x x = ContinuousLinearMap.id ℝ _ := by
  simp only [frozenOperator, sub_self, comp_zero, sub_zero]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The normalized Duhamel solution satisfies this bounded-operator equation. -/
theorem frozenOperator_equation (f : P → C(Icc (0 : ℝ) T, E)) (a₀ : P → E) (x y : P) :
    frozenOperator T hT B U g hg x y ((U y).weightedSolution g hg (f y) (a₀ y)) =
      frozenForcing T hT B U g hg f a₀ x y := by
  have hd : multiplier (B y - B x) = multiplier (B y) - multiplier (B x) := by rfl
  have h := (U x).weighted_frozen_solution g hg (U y) (f y) (a₀ y)
  rw [hd, map_add] at h
  change (U y).weightedSolution g hg (f y) (a₀ y) -
      (U x).weightedForcing g hg ((multiplier (B y) - multiplier (B x))
        ((U y).weightedSolution g hg (f y) (a₀ y))) = _
  exact sub_eq_iff_eq_add.mpr (by simpa only [frozenForcing, add_assoc] using h)

/-- The frozen coefficient is smooth in the translated coefficients. -/
theorem frozenOperator_contDiff (hB : ContDiff ℝ ∞ B) (x : P) :
    ContDiff ℝ ∞ (frozenOperator T hT B U g hg x) :=
  contDiff_const.sub (contDiff_const.clm_comp ((contDiff_multiplier B hB).sub contDiff_const))

/-- The transformed data retain the parameter smoothness of the original data. -/
theorem frozenForcing_contDiff (f : P → C(Icc (0 : ℝ) T, E)) (a₀ : P → E)
    (hf : ContDiff ℝ ∞ f) (ha₀ : ContDiff ℝ ∞ a₀) (x : P) :
    ContDiff ℝ ∞ (frozenForcing T hT B U g hg f a₀ x) :=
  (((U x).weightedInitial g hg).contDiff.comp ha₀).add
    (((U x).weightedForcing g hg).contDiff.comp hf)

end Euler.LinearDuhamel

end

end

section

/-!
# Quantitative bounds for the frozen forward equation

The frozen coefficient has a polynomial tensor multiplier bound derived
from the original coefficient and the H3 Green bound. Its fixed-Sobolev
forcing block is bounded directly by the original initial/forcing blocks.
No profile extremum, inverse amplitude, or raw weighted primitive is used.
-/

noncomputable section

namespace Euler.LinearDuhamel

open Set ContinuousLinearMap Euler.ContinuousTimeIntegral Euler.ContinuousPathCalculus
  Euler.OperatorGevreyCalculus Euler.Gevrey Euler.ParameterWordGevrey
open scoped ContDiff

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T) (B : P → C(Icc (0 : ℝ) T, E →L[ℝ] E))
  (U : ∀ x, Evolution T hT (B x))
  (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)

private local instance : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T, E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T, E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T, E →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T, E →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (C(Icc (0 : ℝ) T, E) →L[ℝ] C(Icc (0 : ℝ) T, E)) :=
    inferInstance
private local instance : NormedSpace ℝ (C(Icc (0 : ℝ) T, E) →L[ℝ] C(Icc (0 : ℝ) T, E)) :=
    inferInstance

/-- The frozen coefficient amplitude is polynomial in the original coefficient and H3 constant. -/
@[expose] def frozenAmplitude (T C CB : ℝ) : ℝ := 1 + 2 * C * T * CB

/-- Derivatives of the frozen coefficient have the stated polynomial bound. -/
theorem frozenOperator_bound (hB : ContDiff ℝ ∞ B)
    (hg₀ : g ⟨0, le_rfl, hT⟩ = 1) (C CB Rc : ℝ) (hC : 0 ≤ C) (hCB : 0 ≤ CB) (hRc : 0 ≤ Rc)
    (hBb : ∀ n y, ‖iteratedFDeriv ℝ n B y‖ ≤ CB * majorant Rc 0 n)
    (x : P) (hU : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ‖(U x).propagator t s‖ ≤ C * g t / g s)
    (n : ℕ) (y : P) :
    ‖iteratedFDeriv ℝ n (frozenOperator T hT B U g hg x) y‖ ≤
      frozenAmplitude T C CB * majorant Rc 0 n := by
  let K := (U x).weightedForcing g hg
  let D := (fun z ↦ multiplier (B z)) - fun _ ↦ multiplier (B x)
  have hM := contDiff_multiplier B hB
  have hD : ContDiff ℝ ∞ D := hM.sub contDiff_const
  have hMb := multiplier_bound B hB Rc CB hRc hCB 0 hBb
  have hMx : ‖multiplier (B x)‖ ≤ CB := by
    simpa only [norm_iteratedFDeriv_zero, majorant, Nat.add_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] using hMb 0 x
  have hDb := sub_bound (fun z ↦ multiplier (B z)) (fun _ : P ↦ multiplier (B x))
    hM contDiff_const Rc CB CB 0 hMb (const_bound (multiplier (B x)) Rc CB hRc hMx)
  have hKb : ‖K‖ ≤ C * T := (U x).weightedForcing_norm g hg hg₀ C hC hU
  have hKD (j : ℕ) (z : P) : ‖iteratedFDeriv ℝ j (fun w ↦ K.comp (D w)) z‖ ≤
      (2 * C * T * CB) * majorant Rc 0 j := by
    have h := clm_comp_const_left_bound K D hD Rc (CB + CB) hRc (by positivity) 0 hDb j z
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (majorant_nonneg Rc hRc 0 j)
    calc
      ‖K‖ * (CB + CB) ≤ (C * T) * (CB + CB) := mul_le_mul_of_nonneg_right hKb (by positivity)
      _ = 2 * C * T * CB := by ring
  have h := sub_bound (fun _ : P ↦ ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) T, E))
    (fun z ↦ K.comp (D z)) contDiff_const (contDiff_const.clm_comp hD)
    Rc 1 (2 * C * T * CB) 0
    (const_bound (ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) T, E)) Rc 1 hRc norm_id_le) hKD n y
  exact h

/-- The transformed right side preserves the original fixed-Sobolev external radius. -/
theorem frozenForcing_block_bound {ι : Type*} [Fintype ι] (directions : ι → P) (q : ℕ)
    (f : P → C(Icc (0 : ℝ) T, E)) (a₀ : P → E)
    (hf : ContDiff ℝ ∞ f) (ha₀ : ContDiff ℝ ∞ a₀)
    (hg₀ : g ⟨0, le_rfl, hT⟩ = 1) (C A D R : ℝ) (hC : 0 ≤ C)
    (x : P) (hU : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ‖(U x).propagator t s‖ ≤ C * g t / g s)
    (d : ℕ) (hfa : ∀ n, block directions q f n x ≤ D * majorant R d n)
    (haa : ∀ n, block directions q a₀ n x ≤ A * majorant R d n) (n : ℕ) :
    block directions q (frozenForcing T hT B U g hg f a₀ x) n x ≤
      (C * A + C * T * D) * majorant R d n := by
  let H := (U x).weightedInitial g hg
  let K := (U x).weightedForcing g hg
  have hH := block_comp_clm_le directions q H a₀ ha₀ n x
  have hK := block_comp_clm_le directions q K f hf n x
  have hs := block_add_le directions q (H ∘ a₀) (K ∘ f)
    (H.contDiff.comp ha₀) (K.contDiff.comp hf) n x
  apply hs.trans
  calc
    _ ≤ C * (A * majorant R d n) + (C * T) * (D * majorant R d n) := add_le_add
      (hH.trans (mul_le_mul ((U x).weightedInitial_norm g hg hg₀ C hC hU)
        (haa n) (block_nonneg directions q a₀ n x) hC))
      (hK.trans (mul_le_mul ((U x).weightedForcing_norm g hg hg₀ C hC hU)
        (hfa n) (block_nonneg directions q f n x) (mul_nonneg hC hT)))
    _ = _ := by ring

end Euler.LinearDuhamel

end

end
