/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalTimeCutoffSpatial.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Induction.TruncatedChildStage

/-!
# The truncation error of a product of two different fields

The tensor `E(g,h) = S_Λ g ⊗ S_Λ h - S_Λ (g ⊗ h)` measures how far the Fourier cutoff `S_Λ` is from
commuting with the product of two fields. `TorusEuler.exists_terminalCutoffStress_holder`: for
`P ≥ 2`, `div E(g,h)` is at most a constant times `Λ^(2-P)` times the product of the `C^{P,1/2}`
norms of `g` and `h`, in `C^{1,1/2}`. Here `E(g,h)` is `TorusEuler.terminalCutoffStress`, for a
smooth symbol that is one on the unit ball and zero beyond radius two.
`Euler.Torus.Terminal.TimeCutoffBounds` applies it to pairs of time derivatives of the approximate
solution.

## Motivation

In the proof of Proposition 5.11 of the paper the residual of the truncated field `S_Λ V` contains
the three tensors of (5.58), which add up to `S_Λ V ⊗ S_Λ V - S_Λ (V ⊗ V)`, and the paper bounds
them by `C Λ^(2 - P) ‖V‖²` in `C^{2,1/2}`, with the norm of `C^{P,1/2}` on the right. When the
residual is differentiated in time, as in the auxiliary note on terminal smoothness (Section 2,
the paragraph on the residual and the new velocity), the Leibniz rule produces the same
expression with two different fields, a time derivative of `V` in each slot. Does the bound hold
for two different fields? This module defines the expression for a pair of fields and proves
the bound. The module serves the auxiliary theorem on terminal smoothness, not Theorem 1.1.

## The idea

For two fields `g`, `h` on the torus put `E(g, h) = S_Λ g ⊗ S_Λ h - S_Λ (g ⊗ h)`. Add and subtract
to write `E(g, h) = (S_Λ g - g) ⊗ S_Λ h + g ⊗ (S_Λ h - h) + (g ⊗ h - S_Λ (g ⊗ h))`. Each of the
three terms contains the difference between a field and its cutoff. By the tail estimate (B.2)
of the paper this difference is at most `C Λ^(2 - P)` times the `C^{P,1/2}` norm of the field, in
`C^{2,1/2}`. The other factor of each product is bounded in `C^{2,1/2}` by the product estimate
(5.59), and the cutoff is bounded on `C^{2,1/2}`. The divergence costs one derivative, so
`div E(g, h)` is at most `A Λ^(2 - P) ‖g‖ ‖h‖` in `C^{1,1/2}`.

## Main results

* **definition** `TorusEuler.terminalCutoffVector`: the Fourier cutoff `S_Λ g` of a continuous
  vector field `g` on the torus, as a periodic field on `ℝ³`.
* **definition** `TorusEuler.terminalCutoffStress`: the tensor field `E(g, h)` above on `ℝ³`, for
  two continuous vector fields `g`, `h` on the torus, a symbol `ψ` and a frequency `Λ`.
* **lemma** `TorusEuler.terminalCutoffVector_holder`: let `ψ` be smooth, equal to one on the unit
  ball and to zero outside the ball of radius two, and `Λ > 0`. If `g` is of class `C^{m,1/2}`,
  then so is `S_Λ g`, with norm at most `1 + C` times that of `g`, where `C` is the constant of
  the tail estimate at the order `m`.
* **lemma** `TorusEuler.exists_terminalCutoffStress_holder`: for such `ψ` and every `P ≥ 2` there
  is `A ≥ 0` such that for all `Λ > 0` and all `g`, `h` of class `C^{P,1/2}`, the divergence of
  `E(g, h)` is of class `C^{1,1/2}` with norm at most `A Λ^(2 - P)` times the product of the
  `C^{P,1/2}` norms of `g` and `h`.

## Relations

The cutoff is `TorusEuler.realVectorFourierCutoff` (`Euler.Torus.Fourier.PhysicalCutoffEstimates`)
and the cutoff of a tensor is `TorusEuler.momentumTensorFourierCutoff`
(`Euler.Torus.Fourier.TruncationFourierCommutation`). The tail estimates are
`TorusEuler.spatialHolderHalfNorm_cutoffVelocityDifference`
(`Euler.Torus.Induction.TruncatedChildStage`) for vector fields and
`TorusEuler.spatialHolderHalfNorm_realTensorCutoffTail`
(`Euler.Torus.Fourier.TruncatedParentResidual`) for tensors. The second lemma is the bound of
Proposition 5.11 for the three tensors of (5.58), stated for two fields instead of one.

The definitions are used in `Euler.Torus.Terminal.TimeCutoffResidual`, where the time derivative
of the residual of a truncated field is written as a binomial sum of terms `E(g, h)`. The two
lemmas are used by `TorusEuler.exists_terminalTimeCutoffResidualBudget`
(`Euler.Torus.Terminal.TimeCutoffBounds`).

## What stays open

The constant `A` depends on the symbol and on `P`, and it is not computed. The lemmas are at a
fixed time; the time derivatives and the Leray projection are treated in the modules named
above.
-/

@[expose] public section

open Set UnitAddTorus
open scoped ContDiff SchwartzMap

namespace TorusEuler

noncomputable section

local notation "Labels" => UnitAddTorus (Fin 3)

/-- The Fourier cutoff `S_Λ g` of a continuous vector field `g` on the torus, with the symbol `ψ`
and the frequency `Λ`, read as a periodic vector field on `ℝ³`. The time derivatives of a
truncated field and of its residual are expressed with it. -/
def terminalCutoffVector (ψ : Vec3 → ℝ) (Λ : ℝ) (g : C(Labels, Vec3)) : Vec3 → Vec3 :=
  fun x => realVectorFourierCutoff ψ Λ g (toUnitTorus x)

/-- The tensor product `g ⊗ h` of two continuous vector fields on the torus, as a continuous
tensor field on the torus. It is the argument of the Fourier cutoff in the second term of
`terminalCutoffStress`. -/
def cutoffMomentumTensor (g h : C(Labels, Vec3)) : C(Labels, MomentumTensor) :=
  ⟨fun z => momentumTensor (g z) (h z), (momentumTensor.continuous.comp g.continuous).clm_apply h.continuous⟩

/-- The unprojected quadratic cutoff stress with independent left and right inputs.

For two continuous vector fields `g` and `h` on the torus this is the tensor field
`E(g, h) = S_Λ g ⊗ S_Λ h - S_Λ (g ⊗ h)` on `ℝ³`: the product of the cutoffs minus the cutoff of the
product. With `g = h = V` its divergence, added to the cutoff of the residual of `V` and projected
on divergence-free fields, is the residual of the truncated field `S_Λ V`, formula (5.58) of the
paper. With two different inputs it is a term of the Leibniz rule for the time derivatives of
that residual. -/
def terminalCutoffStress (ψ : Vec3 → ℝ) (Λ : ℝ) (g h : C(Labels, Vec3)) : Vec3 → MomentumTensor :=
  fun x => momentumTensor (terminalCutoffVector ψ Λ g x) (terminalCutoffVector ψ Λ h x) -
    momentumTensorFourierCutoff ψ Λ (cutoffMomentumTensor g h) (toUnitTorus x)

/-- The Fourier cutoff is bounded on each space `C^{m,1/2}`. Let `ψ` be a smooth symbol that
vanishes outside the ball of radius two and equals one on the unit ball, and let `Λ > 0`. If the
lift to `ℝ³` of a continuous vector field `g` on the torus is of class `C^{m,1/2}`, then so is
`S_Λ g`, and its norm is at most `1 + C` times the norm of `g`, where `C` is the constant of the
tail estimate for the cutoff at the order `m`. The constant does not depend on `Λ`.

The bounds for the time derivatives of a truncated velocity and of its residual use this at the
orders `0`, `1` and `2`. The proof writes `S_Λ g = (S_Λ g - g) + g` and applies the tail estimate
without gain of order to the first term. -/
theorem terminalCutoffVector_holder {ψ : Vec3 → ℝ}
    (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ)
    (hunit : ∀ ξ, ‖ξ‖ ≤ 1 → ψ ξ = 1) {Λ : ℝ} (hΛ : 0 < Λ)
    (g : C(Labels, Vec3)) {m : ℕ} (hg : SpatialHolderHalf m (fun x => g (toUnitTorus x))) :
    SpatialHolderHalf m (terminalCutoffVector ψ Λ g) ∧
      spatialHolderHalfNorm m (terminalCutoffVector ψ Λ g) ≤
        (1 + cutoffHolderTailUniformConstant (cutoffSchwartzKernel hψ hs) m) *
          spatialHolderHalfNorm m (fun x => g (toUnitTorus x)) := by
  have htail := spatialHolderHalfNorm_cutoffVelocityDifference hψ hs hunit hΛ g le_rfl hg
  dsimp only at htail
  rw [sub_self, zpow_zero, mul_one] at htail
  have hsum := spatialHolderHalf_add_exact htail.1 hg
  rw [sub_add_cancel] at hsum
  refine ⟨hsum.1, hsum.2.trans ((add_le_add htail.2 le_rfl).trans_eq ?_)⟩
  ring

/-- The two-frequency input estimate for each Leibniz term of the differentiated cutoff stress.

Let `ψ` be a smooth symbol that vanishes outside the ball of radius two and equals one on the
unit ball, and let `depth ≥ 2`. Then there is a constant `A ≥ 0` such that for every `Λ > 0` and
all continuous vector fields `g`, `h` on the torus whose lifts are of class `C^{depth,1/2}`, the
divergence of `terminalCutoffStress ψ Λ g h` is of class `C^{1,1/2}`, with norm at most
`A · Λ^(2 - depth)` times the product of the `C^{depth,1/2}` norms of `g` and `h`.

This is the bound of the proof of Proposition 5.11 of the paper for the three tensors of (5.58),
for two different fields, and each term of the time derivative of the residual of a truncated
field is bounded by it. The proof splits the expression into
`(S_Λ g - g) ⊗ S_Λ h + g ⊗ (S_Λ h - h) + (g ⊗ h - S_Λ (g ⊗ h))`, bounds each term in `C^{2,1/2}` by
the tail estimate at the order `depth` and the product estimate, and takes the divergence. -/
theorem exists_terminalCutoffStress_holder {ψ : Vec3 → ℝ}
    (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ)
    (hunit : ∀ ξ, ‖ξ‖ ≤ 1 → ψ ξ = 1) (depth : ℕ) (hd : 2 ≤ depth) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {Λ : ℝ}, 0 < Λ → ∀ g h : C(Labels, Vec3),
      SpatialHolderHalf depth (fun x => g (toUnitTorus x)) →
      SpatialHolderHalf depth (fun x => h (toUnitTorus x)) →
      let d := momentumTensorDivergence ∘ fderiv ℝ (terminalCutoffStress ψ Λ g h)
      SpatialHolderHalf 1 d ∧ spatialHolderHalfNorm 1 d ≤
        A * Λ ^ ((2 : ℤ) - depth) * spatialHolderHalfNorm depth (fun x => g (toUnitTorus x)) *
          spatialHolderHalfNorm depth (fun x => h (toUnitTorus x)) := by
  let C m := cutoffHolderTailUniformConstant (cutoffSchwartzKernel hψ hs) m
  let B := momentumTensor
  let D := momentumTensorDivergence
  let J : MomentumTensor →L[ℝ] (Fin 3 → ComplexEuclideanVec3) :=
    ContinuousLinearMap.piMap fun _ => periodicComplexifyVector
  let R : (Fin 3 → ComplexEuclideanVec3) →L[ℝ] MomentumTensor :=
    ContinuousLinearMap.piMap fun _ => periodicRealPartVector
  let c m := 3 * ((m : ℕ) + 1 : ℝ) * ‖B‖ * (2 : ℝ)^m
  let A := ‖D‖ * 36 * (c 2 * C depth * (1 + C 2) + c 2 * C depth + ‖R‖ * ‖J‖ * C depth * c depth)
  have hC m : 0 ≤ C m := cutoffHolderTailUniformConstant_nonneg' _ m
  have hc m : 0 ≤ c m := by dsimp only [c]; positivity
  have hC2 : 0 ≤ 1 + C 2 := add_nonneg zero_le_one (hC 2)
  refine ⟨A, ?_, ?_⟩
  · dsimp only [A]
    have hterm₁ := mul_nonneg (mul_nonneg (hc 2) (hC depth)) hC2
    have hterm₂ := mul_nonneg (hc 2) (hC depth)
    have hterm₃ := mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg R) (norm_nonneg J)) (hC depth)) (hc depth)
    exact mul_nonneg (by positivity : 0 ≤ ‖D‖ * (36 : ℝ)) (add_nonneg (add_nonneg hterm₁ hterm₂) hterm₃)
  intro Λ hΛ g h hg hh d
  let V := fun x => g (toUnitTorus x)
  let W := fun x => h (toUnitTorus x)
  let SV := terminalCutoffVector ψ Λ g
  let SW := terminalCutoffVector ψ Λ h
  let τ := Λ ^ ((2 : ℤ) - depth)
  let M := spatialHolderHalfNorm depth V
  let N := spatialHolderHalfNorm depth W
  let gVW := cutoffMomentumTensor g h
  let a := fun x => B ((SV - V) x) (SW x)
  let b := fun x => B (V x) ((SW - W) x)
  let e := (fun x => gVW (toUnitTorus x)) - (fun x => momentumTensorFourierCutoff ψ Λ gVW (toUnitTorus x))
  -- the splitting into three terms, each with a difference between a field and its cutoff
  have hStress : terminalCutoffStress ψ Λ g h = a + b + e := by
    funext x
    simp only [terminalCutoffStress, a, b, e, V, W, SV, SW, gVW, B, Pi.add_apply, Pi.sub_apply,
      cutoffMomentumTensor, ContinuousMap.coe_mk, map_sub, sub_apply]
    abel
  -- the tail estimates for `g`, `h` and `g ⊗ h` at the order `depth`, measured in `C^{2,1/2}`
  have hv := spatialHolderHalfNorm_cutoffVelocityDifference hψ hs hunit hΛ g hd hg
  have hw := spatialHolderHalfNorm_cutoffVelocityDifference hψ hs hunit hΛ h hd hh
  have hV₂ := spatialHolderHalf_mono hd hg
  have hW₂ := spatialHolderHalf_mono hd hh
  have hSW := terminalCutoffVector_holder hψ hs hunit hΛ h hW₂.1
  have hSWN := hSW.2.trans (mul_le_mul_of_nonneg_left hW₂.2 hC2)
  have hProduct := spatialHolderHalf_bilinear B hg hh
  have hRJ (q : MomentumTensor) : R (J q) = q :=
    funext fun k => periodicRealPartVector_complexifyVector (q k)
  have he := spatialHolderHalfNorm_realTensorCutoffTail J R hRJ hψ hs hunit hΛ gVW hd hProduct.1
  have ha := spatialHolderHalf_bilinear B hv.1 hSW.1
  have hb := spatialHolderHalf_bilinear B hV₂.1 hw.1
  change SpatialHolderHalf 2 a ∧ _ at ha
  change SpatialHolderHalf 2 b ∧ _ at hb
  change SpatialHolderHalf 2 e ∧ _ at he
  have hM : 0 ≤ M := (norm_nonneg _).trans (norm_iteratedFDeriv_le_spatialHolderHalfNorm hg (Nat.zero_le _) 0)
  have hN : 0 ≤ N := (norm_nonneg _).trans (norm_iteratedFDeriv_le_spatialHolderHalfNorm hh (Nat.zero_le _) 0)
  have hτ : 0 ≤ τ := zpow_nonneg hΛ.le _
  have hvN : spatialHolderHalfNorm 2 (SV - V) ≤ C depth * τ * M := by
    change spatialHolderHalfNorm 2 ((fun x => realVectorFourierCutoff ψ Λ g (toUnitTorus x)) - V) ≤ _
    simpa only [Nat.cast_ofNat] using hv.2
  have hwN : spatialHolderHalfNorm 2 (SW - W) ≤ C depth * τ * N := by
    change spatialHolderHalfNorm 2 ((fun x => realVectorFourierCutoff ψ Λ h (toUnitTorus x)) - W) ≤ _
    simpa only [Nat.cast_ofNat] using hw.2
  -- the three terms in `C^{2,1/2}`, by the product estimate
  have hA₂ : spatialHolderHalfNorm 2 a ≤ c 2 * (C depth * τ * M) * ((1 + C 2) * N) := by
    refine ha.2.trans ?_
    have hS₀ : 0 ≤ spatialHolderHalfNorm 2 SW :=
      (norm_nonneg _).trans (norm_iteratedFDeriv_le_spatialHolderHalfNorm hSW.1 (Nat.zero_le _) 0)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hvN (hc 2)) hSWN hS₀
      (mul_nonneg (hc 2) (mul_nonneg (mul_nonneg (hC depth) hτ) hM))
  have hB₂ : spatialHolderHalfNorm 2 b ≤ c 2 * M * (C depth * τ * N) := by
    refine hb.2.trans ?_
    have hW₀ : 0 ≤ spatialHolderHalfNorm 2 (SW - W) :=
      (norm_nonneg _).trans (norm_iteratedFDeriv_le_spatialHolderHalfNorm hw.1 (Nat.zero_le _) 0)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hV₂.2 (hc 2)) hwN hW₀ (mul_nonneg (hc 2) hM)
  have hFactor : 0 ≤ ‖R‖ * ‖J‖ * C depth * τ :=
    mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg R) (norm_nonneg J)) (hC depth)) hτ
  have hE₂ : spatialHolderHalfNorm 2 e ≤ ‖R‖ * ‖J‖ * C depth * τ * (c depth * M * N) :=
    (by simpa only [Nat.cast_ofNat, e, momentumTensorFourierCutoff, J, R, C, τ] using he.2 : spatialHolderHalfNorm 2 e ≤
      ‖R‖ * ‖J‖ * C depth * τ * spatialHolderHalfNorm depth (fun x => gVW (toUnitTorus x))).trans
        (mul_le_mul_of_nonneg_left hProduct.2 hFactor)
  have hAB := spatialHolderHalf_add ha.1 hb.1
  have hABE := spatialHolderHalf_add hAB.1 he.1
  norm_num at hAB hABE
  -- the divergence costs one order, and the three bounds add up to the constant `A`
  have hd' := spatialHolderHalf_contraction_fderiv D hABE.1
  dsimp only [d]
  rw [hStress]
  refine ⟨hd'.1, hd'.2.trans ?_⟩
  change ‖D‖ * spatialHolderHalfNorm 2 (a + b + e) ≤ A * τ * M * N
  have hVec : spatialHolderHalfNorm 2 (a + b + e) ≤
      36 * (c 2 * C depth * (1 + C 2) + c 2 * C depth + ‖R‖ * ‖J‖ * C depth * c depth) * τ * M * N := by
    refine hABE.2.trans ?_
    have h₁ := add_le_add (hAB.2.trans (mul_le_mul_of_nonneg_left (add_le_add hA₂ hB₂) (by norm_num))) hE₂
    refine (mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans ?_
    have hnE : 0 ≤ ‖R‖ * ‖J‖ * C depth * τ * (c depth * M * N) :=
      mul_nonneg hFactor (mul_nonneg (mul_nonneg (hc depth) hM) hN)
    -- Every stress component is bounded with the largest triangle constant.
    have hsix : (6 : ℝ) * (‖R‖ * ‖J‖ * C depth * τ * (c depth * M * N)) ≤
        36 * (‖R‖ * ‖J‖ * C depth * τ * (c depth * M * N)) := by
      exact mul_le_mul_of_nonneg_right (by norm_num) hnE
    let shared := 36 * (c 2 * (C depth * τ * M) * ((1 + C 2) * N) + c 2 * M * (C depth * τ * N))
    convert add_le_add (le_refl shared) hsix using 1 <;> dsimp only [shared, τ, M, N] <;> ring
  exact (mul_le_mul_of_nonneg_left hVec (norm_nonneg D)).trans_eq (by dsimp only [A]; ring)

end

end TorusEuler
