/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalFlowTimeCoefficients.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.ParentCoframeEstimates
public import Euler.Torus.Terminal.CoefficientTimeEvolution
public import Euler.Torus.Terminal.MaterialCoefficientBounds

/-!
# Time derivatives of the flow gradient, its inverse, the strain along the flow and the wave vector

A step over a smooth periodic parent `U` with flow `X` has the coefficients `DₐX`, `(DₐX)⁻¹`,
`(∇U) ∘ X` and the normalized wave vector `κ/λ`. `TorusEuler.exists_terminalFlowLinearJetBounds`: if
`|DₐX|, |(DₐX)⁻¹| ≤ D` and `U` satisfies `TerminalMixedJetBound 0 T q 1 D A W`, all four satisfy it
with the slope `16` and the amplitude `terminalFlowTimeAmplitude q D A`. It also asks for `T ≤ 1`,
`D ≥ 1`, `A ≥ 1` and `|Dʲ U| ≤ R n * D^j` for `1 ≤ j ≤ n`.
`Euler.Torus.Terminal.StageCoefficientBounds` applies it to a stage.

## Motivation

A step of the construction over a parent `U` with flow `X` has the coefficients `DₐX`,
`(DₐX)⁻¹`, `M = (∇U) ∘ X` and the normalized transported wave vector `κ/λ`. Section 2 of the
auxiliary note states, in the paragraph on the time derivatives of the coefficients, that their
time derivatives up to the order `q` are bounded at every order of label derivatives by a power
of the frequency of the parent whose exponent depends only on `q`. Is that so for the flow of
every smooth periodic velocity with the bounds of a parent? This module proves it for these
four coefficients, in the pointwise form. The bounds feed the time estimates of the expansion
in the proof of the auxiliary theorem on terminal smoothness.

## The idea

The time derivatives of a field read along the flow are its material derivatives read along
the flow. So the time derivatives of `M` come from the material derivatives of `∇U`, which
involve the time derivatives of `U` up to the order `q`, and from the label derivatives of the
flow. The gradient of the flow and its inverse solve the linear equations `∂ₜ DₐX = M DₐX` and
`∂ₜ (DₐX)⁻¹ = -(DₐX)⁻¹ M`, so each of their time derivatives costs one more amplitude of `M`.
The normalized wave vector is the transpose of `(DₐX)⁻¹` applied to a fixed vector of norm at
most `D`. Each bound has the form of `TerminalMixedJetBound`: a constant depending on the number
of label derivatives, a fixed number of powers of `D` for each label derivative, and an
amplitude that is a polynomial in `D` and in the amplitude `A` of the velocity, of a degree
that depends on `q` only.

## Main results

* **all** `TorusEuler.exists_terminalFlowLinearJetBounds`: for every `q` and every two sequences
  of constants `R`, `W` there are constants `C n` such that the following holds for every flow
  `X` on `[0, T]`, `0 < T ≤ 1`, of a velocity `U` that is smooth on the slab and periodic. If
  `DₐX` and its inverse are bounded by `D ≥ 1`, the space derivatives of order `j ≥ 1` of `U` are
  at most `R n * D ^ j` for `j ≤ n`, and `U` satisfies `TerminalMixedJetBound 0 T q 1 D A W` with
  `A ≥ 1`, then for every label wave vector whose transported wave vector `κ` has length `λ > 0`
  at the origin at some time of `[0, T]`, the four fields `DₐX`, `(DₐX)⁻¹`, `(∇U) ∘ X` and `κ/λ`
  satisfy `TerminalMixedJetBound 0 T q 16 D cap C` with `cap = terminalFlowTimeAmplitude q D A`.
* **definition** `TorusEuler.terminalFlowTimeAmplitude`: the amplitude
  `G + D * G ^ q + D² * G ^ q` with `G = A * D * (1 + D * A) ^ q`.

## Relations

The proof combines `TorusEuler.exists_forward_flowJetBounds` (label derivatives of the flow) and
`TorusEuler.exists_parent_coefficientJetBounds` (the coefficients without time derivatives), both
from `Euler.Torus.Flow`, with `TorusEuler.exists_terminalMaterialPullbackCost` (a field read
along the flow), `TorusEuler.terminalMixedJetBound_of_linearODE` and
`IsLabelFlowOn.terminal_hasDerivWithinAt_inverseDeformation` (the two linear equations), and
`TerminalMixedJetBound.apply_clm` (the wave vector). It is applied to the parent of a stage in
`Euler.Torus.Terminal.StageCoefficientBounds`. The remaining coefficients of the note are treated
in `Euler.Torus.Terminal.ReciprocalTimeBounds` (the reciprocal of the squared wave vector) and in
`Euler.Torus.Terminal.MeanFlowCoefficientBounds` (the coefficients of the mean equation).

## What stays open

The bounds for the flow gradient, for the space derivatives of the velocity and for its time
derivatives are hypotheses. For a stage they come from the induction of the main theorem and
from `Euler.Torus.Terminal.ParentTime`. The slope `16` and the amplitude are not sharp, and the
constants `C n` are not computed.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "End" => (Vec3 →L[ℝ] Vec3)

/-- A fixed polynomial amplitude for the time jets of the material
gradient and the two deformation matrices. With `G = A * D * (1 + D * A) ^ q`, the amplitude of
the gradient of the velocity read along the flow, the value is `G + D * G ^ q + D * (D * G ^ q)`:
the second term is the amplitude of the gradient of the flow and of its inverse, the third that
of the normalized wave vector. It is a polynomial in the scale `D` and in the amplitude `A` of
the velocity whose degree depends only on the time order `q`. -/
def terminalFlowTimeAmplitude (q : ℕ) (D A : ℝ) : ℝ :=
  let grad := A * D * (1 + D * A) ^ q
  let cof := D * grad ^ q
  grad + cof + D * cof

set_option maxHeartbeats 1300000 in
/-- The actual material gradient, forward and inverse deformation, and
normalized transported covector have a common spatial slope for all time
orders through `q`. The label cost and the parent polynomial are selected
before the individual flow and frequencies. Precisely: for all nonnegative sequences `R`, `W`
and every `q` there are constants `C n ≥ 0` such that, for every flow `X` on `[0, T]`,
`0 < T ≤ 1`, of a velocity `U` that is smooth on the slab and periodic, the following holds.
Suppose that the gradient of the flow and its inverse have norm at most `D ≥ 1`, that the space
derivatives of order `1 ≤ j ≤ n` of `U` are at most `R n * D ^ j`, and that `U` satisfies
`TerminalMixedJetBound 0 T q 1 D A W` with `A ≥ 1`. Let `k` be a label wave vector whose
transported wave vector at the origin has length `freq > 0` at a time of `[0, T]`. Then the
gradient of the flow, its inverse at the transported point, the gradient of `U` read along the
flow, and the transported wave vector divided by `freq` all satisfy
`TerminalMixedJetBound 0 T q 16 D cap C` with `cap = terminalFlowTimeAmplitude q D A`. These are
the coefficients `DₐX`, `(DₐX)⁻¹`, `M` and `κ/λ` of the auxiliary note, and the theorem is the
pointwise form of its bound for their time derivatives. It is applied to the parent of every
stage (`Euler.Torus.Terminal.StageCoefficientBounds`).

The proof bounds `M` by the material derivatives of `∇U` read along the flow, then the gradient
of the flow and its inverse through their linear equations with the coefficient `M`, and the
wave vector as a linear image of the inverse. -/
theorem exists_terminalFlowLinearJetBounds (R W : ℕ → ℝ)
    (hR : ∀ n, 0 ≤ R n) (hW : ∀ n, 0 ≤ W n) (q : ℕ) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ {U : Velocity} {X : ℝ → Velocity} {T D A : ℝ},
      0 < T → T ≤ 1 → 1 ≤ D → 1 ≤ A →
      IsLabelFlowOn U X (Icc 0 T) →
      ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)) →
      (∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t)) →
      (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (X 0 t) x‖ ≤ D) →
      (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (X t 0) (X 0 t x)‖ ≤ D) →
      (∀ n j : ℕ, 1 ≤ j → j ≤ n → ∀ t ∈ Icc 0 T, ∀ x,
        ‖iteratedFDeriv ℝ j (U t) x‖ ≤ R n * D ^ j) →
      TerminalMixedJetBound 0 T q 1 D A W U →
      ∀ (k : Vec3) {freq t₀ : ℝ}, 0 < freq → t₀ ∈ Icc 0 T →
        ‖labelWaveVector X 0 0 k t₀‖ = freq →
        let cap := terminalFlowTimeAmplitude q D A
        let F (t : ℝ) (x : Vec3) := fderiv ℝ (X 0 t) x
        let G (t : ℝ) (x : Vec3) := fderiv ℝ (X t 0) (X 0 t x)
        let M (t : ℝ) (x : Vec3) := fderiv ℝ (U t) (X 0 t x)
        let κ (t : ℝ) (x : Vec3) := freq⁻¹ • labelWaveVector X 0 x k t
        TerminalMixedJetBound 0 T q 16 D cap C F ∧
        TerminalMixedJetBound 0 T q 16 D cap C G ∧
        TerminalMixedJetBound 0 T q 16 D cap C M ∧
        TerminalMixedJetBound 0 T q 16 D cap C κ := by
  -- constants for the label derivatives of the flow, for the coefficients without time
  -- derivatives, and for a field read along the flow
  obtain ⟨Xcost, hXcost, hFlow⟩ := exists_forward_flowJetBounds R hR
  obtain ⟨S, hS, hBase⟩ := exists_parent_coefficientJetBounds R hR
  obtain ⟨Mcost, hMcost, hMat⟩ := exists_terminalMaterialPullbackCost (E := End)
    W (fun n => W (n+1)) Xcost hW (fun n => hW (n+1)) hXcost q
  let B : End →L[ℝ] End →L[ℝ] End := ContinuousLinearMap.compL ℝ Vec3 Vec3 Vec3
  have : IsTopologicalAddGroup Vec3 := inferInstance
  let B' : End →L[ℝ] End →L[ℝ] End := -B.flip
  let Fcost := terminalLinearODECost B Mcost S q
  let Gcost := terminalLinearODECost B' Mcost S q
  have hFcost (n : ℕ) : 0 ≤ Fcost n := terminalLinearODECost_nonneg B hMcost hS q n
  have hGcost (n : ℕ) : 0 ≤ Gcost n := terminalLinearODECost_nonneg B' hMcost hS q n
  let C (n : ℕ) := Fcost n + Gcost n + Mcost n
  refine ⟨C, fun n => add_nonneg (add_nonneg (hFcost n) (hGcost n)) (hMcost n), ?_⟩
  intro U X T D A hT hT₁ hD hA hX hU hper hF hG hSpatial hTime k freq t₀ hf ht₀ hk cap F G M κ
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hZero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  let AM := A * D * (1 + D * A)^q
  let AF := D * AM^q
  have hAM : 1 ≤ AM :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hD)
      (one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hD₀ hA₀)))
  have hAM₀ : 0 ≤ AM := zero_le_one.trans hAM
  have hAF : 0 ≤ AF := mul_nonneg hD₀ (pow_nonneg hAM₀ _)
  have hcap₀ : 0 ≤ cap := by change 0 ≤ AM + AF + D * AF; positivity
  have hSpace := terminal_contDiffOn_spaceDerivative hT hU
  -- the label derivatives of the flow map
  have hXjets (j : ℕ) (hj : 1 ≤ j) (t : ℝ) (ht : t ∈ Icc 0 T) (x : Vec3) :
      ‖iteratedFDeriv ℝ j (X 0 t) x‖ ≤ Xcost j * D ^ (5 * j) := by
    refine (hFlow hT hT₁ hD hX hU hper hF hG
      (fun n _ i hi hin => hSpatial n i (by omega) hin) j hj t ht x).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (Nat.sub_le _ _)) (hXcost j)
  -- the gradient of the velocity, and its time derivatives along the flow: the bound for `M`
  have hMixedGrad : TerminalMixedJetBound 0 T q 1 D (A * D) (fun n => W (n+1))
      (fun t x => fderiv ℝ (U t) x) := by
    simpa only [pow_one] using hTime.spaceDerivative hT hU
  have hM : TerminalMixedJetBound 0 T q 16 D AM Mcost M :=
    (hMat (f := fun t x => fderiv ℝ (U t) x) hT hD (mul_nonneg hA₀ hD₀) hA₀ hX hU hSpace hper hTime hMixedGrad hXjets).mono_slope
      hD hAM₀ hMcost (by decide : 6 ≤ 16)
  have hFreg := hX.contDiffOn_forwardLabelDerivative hT hU hper
  have hGreg := hX.contDiffOn_inverseLabelDerivative hT hU hper
  have hMreg := hX.contDiffOn_materialGradient hT hU hper
  -- the gradient of the flow and its inverse, without time derivatives
  have hF₀ : TerminalMixedJetBound 0 T 0 16 D D S F := by
    apply TerminalMixedJetBound.of_zero
    intro n t ht x
    have h := (hBase hT hT₁ hD hX hU hper hF hG hSpatial k hf ht₀ hk n t ht x).1
    calc
      _ ≤ S n * D ^ (5 * n + 1) := h
      _ ≤ S n * D ^ (16 * n + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (by omega)) (hS n)
      _ = _ := by rw [pow_add, pow_one]; ring
  have hG₀ : TerminalMixedJetBound 0 T 0 16 D D S G := by
    apply TerminalMixedJetBound.of_zero
    intro n t ht x
    have h := (hBase hT hT₁ hD hX hU hper hF hG hSpatial k hf ht₀ hk n t ht x).2.1
    calc
      _ ≤ S n * D ^ (7 * n + 1) := h
      _ ≤ S n * D ^ (16 * n + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (by omega)) (hS n)
      _ = _ := by rw [pow_add, pow_one]; ring
  -- their time derivatives, from the two linear equations with the coefficient `M`
  have hFq : TerminalMixedJetBound 0 T q 16 D AF Fcost F :=
    terminalMixedJetBound_of_linearODE (f := M) (g := F) B hT hD₀ hAM hD₀ hMcost hS hMreg hFreg
      (fun t ht x => ((hX.labelDerivative_evolves hT (hU.of_le (by simp)) hper hZero x).2 t ht).derivWithin
        (uniqueDiffOn_Icc hT t ht)) hF₀ q hM
  have hGq : TerminalMixedJetBound 0 T q 16 D AF Gcost G :=
    terminalMixedJetBound_of_linearODE (f := M) (g := G) B' hT hD₀ hAM hD₀ hMcost hS hMreg hGreg
      (fun t ht x => (hX.terminal_hasDerivWithinAt_inverseDeformation hT hU hper ht x).derivWithin
        (uniqueDiffOn_Icc hT t ht)) hG₀ q hM
  -- the normalized wave vector: the transpose of the inverse applied to the fixed vector `k/λ`
  let kNorm := freq⁻¹ • k
  let adj := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Vec3) (F := Vec3))
  let L : End →L[ℝ] Vec3 := (ContinuousLinearMap.apply ℝ Vec3 kNorm).comp
    adj.toContinuousLinearEquiv.toContinuousLinearMap
  have hkn : ‖kNorm‖ ≤ D := by
    have h := (hX.norm_normalizedLabelWaveVector_bounds hT (hU.of_le (by simp)) hper ht₀ ht₀ 0 k hD hf hk
      (hF t₀ ht₀ 0) (hG t₀ ht₀ 0) (hF t₀ ht₀ 0) (hG t₀ ht₀ 0)).1
    simpa only [kNorm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hf), div_eq_mul_inv, mul_comm] using h
  have hnormL : ‖L‖ ≤ D := L.opNorm_le_bound hD₀ fun v => by
    change ‖adj v kNorm‖ ≤ D * ‖v‖
    calc
      _ ≤ ‖adj v‖ * ‖kNorm‖ := (adj v).le_opNorm _
      _ ≤ ‖v‖ * D := by rw [adj.norm_map]; exact mul_le_mul_of_nonneg_left hkn (norm_nonneg _)
      _ = _ := mul_comm _ _
  have hκq : TerminalMixedJetBound 0 T q 16 D (D * AF) Gcost κ := by
    have hh := hGq.apply_clm hT hGreg L
    intro i hi n t ht x
    have hκeq (r : ℝ) (y : Vec3) : L (G r y) = κ r y := by
      change (G r y).adjoint (freq⁻¹ • k) = freq⁻¹ • labelWaveVector X 0 y k r
      exact labelWaveVector_smul X 0 r y k freq⁻¹
    refine ((hh.congr (fun r _ y => hκeq r y)) i hi n t ht x).trans ?_
    exact mul_le_mul_of_nonneg_right (by
      rw [show ‖L‖ * Gcost n * AF = Gcost n * (‖L‖ * AF) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnormL hAF) (hGcost n))
      (pow_nonneg hD₀ _)
  -- enlarge the four bounds to the common amplitude and the common constants
  have hcapF : AF ≤ cap := by change AF ≤ AM + AF + D * AF; linarith [mul_nonneg hD₀ hAF]
  have hcapM : AM ≤ cap := by change AM ≤ AM + AF + D * AF; linarith [mul_nonneg hD₀ hAF]
  have hcapκ : D * AF ≤ cap := by change D * AF ≤ AM + AF + D * AF; linarith
  exact ⟨(hFq.mono_amplitude hD₀ hFcost hcapF).mono_constant hD₀ hcap₀
      (fun n => by dsimp only [C]; linarith [hGcost n, hMcost n]),
    (hGq.mono_amplitude hD₀ hGcost hcapF).mono_constant hD₀ hcap₀
      (fun n => by dsimp only [C]; linarith [hFcost n, hMcost n]),
    (hM.mono_amplitude hD₀ hMcost hcapM).mono_constant hD₀ hcap₀
      (fun n => by dsimp only [C]; linarith [hFcost n, hGcost n]),
    (hκq.mono_amplitude hD₀ hGcost hcapκ).mono_constant hD₀ hcap₀
      (fun n => by dsimp only [C]; linarith [hFcost n, hMcost n])⟩

end

end TorusEuler
