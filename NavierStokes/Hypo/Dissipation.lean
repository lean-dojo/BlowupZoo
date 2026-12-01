/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Hypo.Flow
import Euler.LocalTheory.Sobolev.HelmholtzField
import Euler.LocalTheory.Regularized.Mollifier
import Euler.LocalTheory.Evolution.Uniqueness

/-!
# Dissipation operators on smooth square-integrable fields

## Motivation

Question `unforced` (from Hou's second question), thought experiment `hypo`: which operators can
stand in the place of the viscous term when one asks what a dissipation does to the unforced
Euler blowup of level 6? This module defines the class of these operators, builds its first
instances and defines the flows of a dissipative equation. It is a module of definitions and
general lemmas: the comparison theorems of `NavierStokes/Hypo/Vanishing.lean`,
`NavierStokes/Hypo/Damped.lean`, `NavierStokes/Hypo/SmallOrder.lean` and
`NavierStokes/Hypo/Normalization.lean`, which answer the questions `unforced` and
`perturbation`, use it.

## The idea

In the energy method a dissipation enters through four properties only. The operator is
additive on differences, so the difference of two solutions meets the operator applied to the
difference. It commutes with the coordinate derivatives, so every derivative of the difference
is treated like the difference. It is nonnegative in `L²`, so a nonnegative multiple of it
removes energy from every derivative, and its term can be dropped from an upper bound. It keeps
the continuity in time of the fields, so its image is an admissible source and is bounded along
a flow on a closed time interval.

The class of smooth fields on `ℝ³` all of whose derivatives are square integrable
(`SmoothL2Field`) is the class of the local theory of level 6. A `Dissipation` is an operator
`𝓛` on that class with the four properties:

* it is additive on differences;
* it commutes with the coordinate derivatives (`∂^w 𝓛A = 𝓛 ∂^w A` in `L²`, for every word `w`);
* it is nonnegative: `⟨A, 𝓛A⟩ ≥ 0` in `L²`;
* it maps a path of fields whose jets are continuous in `L²` to such a path.

On paper, a Fourier multiplier whose symbol is measurable, real, even, nonnegative and bounded
by a polynomial has these properties (the symbol must be even because the fields are real); in
particular `(-Δ)^s` for every `s ≥ 0`. The properties do not assert coercivity, smoothing or a
positive order.

A flow solves the dissipative equation when its source is `-ν 𝓛u`. For two flows the energy
production of the difference of the sources then splits into two parts: minus `ν` times the
production of `𝓛` on the difference of the velocities, which has a sign for `ν ≥ 0`, and the
production of the residual of the reference flow in the equation of the other flow. So only
the residual of the reference costs.

## Main results

* **definition** `NavierStokes.Hypo.Dissipation`: an operator on the smooth fields all of whose
  derivatives are square integrable that is additive on differences, commutes with the word
  derivatives, is nonnegative in `L²` and keeps continuity of jet paths over closed time
  intervals.
* **definition** `NavierStokes.Hypo.Dissipation.zero` and `NavierStokes.Hypo.Dissipation.id`: no
  dissipation, and the damping `𝓛u = u` (order zero).
* **definition** `NavierStokes.Hypo.Dissipation.laplacian`: `𝓛u = -Δu` (order two, the viscosity
  of the Navier–Stokes equations).
* **definition** `NavierStokes.Hypo.Dissipation.ofMultiplier`: `𝓛u = Bu` for a bounded operator
  `B` on `L²` that commutes with translations (`NavierStokes.Hypo.Multiplier`) and is
  nonnegative.
* **definition** `NavierStokes.Hypo.Dissipation.ofKernel`: the case
  `𝓛u(x) = ∫ k(y) (u(x) - u(x - y)) dy` of an integrable kernel `k ≥ 0` (a dissipation by jumps
  with a finite jump measure). Its symbol is `∫ k(y) (1 - e^{-i y · ξ}) dy`, with real part
  `∫ k(y) (1 - cos (y · ξ)) dy`; for an even kernel the symbol is that real part (`ξ` in radians
  per unit length; in the convention of Mathlib's Fourier transform it is `levySymbol k` of
  `NavierStokes/Hypo/FourierMultiplier.lean`). The symbol is bounded.
* **definition** `NavierStokes.Hypo.Dissipation.truncatedFractional`: the kernel `‖y‖^{-(3+2s)}`
  cut off below a length `ε`, for `s > 0` and `ε > 0`. For `0 < s < 1` it is the singular integral
  of the fractional Laplacian, not normalized, with the jumps shorter than `ε` removed.
* **definition** `NavierStokes.Hypo.Dissipation.add` and `NavierStokes.Hypo.Dissipation.smul`:
  sums and nonnegative multiples.
* **definition** `NavierStokes.Hypo.Flow.IsDissipative`: `F.IsDissipative 𝓛 ν` says that the flow
  `F` of `NavierStokes/Hypo/Flow.lean` solves `∂ₜu + (u · ∇)u + ∇p = -ν 𝓛u`, `div u = 0`, that is,
  its source is `-ν 𝓛u`. The definition allows every real `ν`; the term is a dissipation for
  `ν ≥ 0`, and the energy lemmas assume that. `NavierStokes.Hypo.Flow.residual` is the residual
  `ν 𝓛u + g_U` of a flow `U` with the source `g_U` in that equation.
* **all** `NavierStokes.Hypo.Flow.IsDissipative.production_sourceDifference_le`: for every
  dissipation operator, `ν ≥ 0`, a solution `V` and any reference flow `U`, the production of
  the source difference is at most `80 √E₃(V - U) √E₃(R)`, where `R = ν 𝓛u + g_U` is the residual
  of the reference in the equation of `V`.
* **all** `NavierStokes.Hypo.Flow.IsDissipative.production_sourceDifference_nonpos`: for every
  dissipation operator, `ν ≥ 0` and two solutions of the same equation, the production of the
  source difference is at most zero.

## Relations

* The module uses `NavierStokes.Hypo.Flow` and the lemmas on the energy production of
  `NavierStokes/Hypo/Flow.lean`: `NavierStokes.Hypo.integerEnergyProduction_add`,
  `NavierStokes.Hypo.integerEnergyProduction_scale` and
  `NavierStokes.Hypo.abs_integerEnergyProduction_le`.
* The lift of a bounded translation-commuting operator to smooth fields follows the lift of the
  Leray projection in `Euler/LocalTheory/Sobolev/HelmholtzField.lean` and uses its lemma
  `jetLp_eq_word_reassembly`.
* `NavierStokes.Hypo.Dissipation.ofKernel` uses the convolution operator
  `PDE.Analysis.convolutionL2CLM` of the PDE library, with
  `PDE.Analysis.norm_convolutionL2CLM_le` and `PDE.Analysis.translateL2_convolutionL2CLM`.
* `NavierStokes/Hypo/FracLaplacian.lean` constructs the fractional Laplacian as a singular
  integral, without its normalizing constant (`NavierStokes.Hypo.Dissipation.fractional`), and
  more generally the dissipation by jumps with a Lévy kernel
  (`NavierStokes.Hypo.Dissipation.ofLevyKernel`). For an even integrable kernel that
  construction gives `NavierStokes.Hypo.Dissipation.ofKernel`
  (`NavierStokes.Hypo.Dissipation.ofKernel_eq_ofLevyKernel` there, proved with
  `NavierStokes.Hypo.Dissipation.ext`).
* `NavierStokes/Hypo/Vanishing.lean` uses
  `NavierStokes.Hypo.Flow.IsDissipative.production_sourceDifference_le` for the residual
  stability `NavierStokes.Hypo.Flow.IsDissipative.h3_le_of_residual`, and
  `NavierStokes.Hypo.Flow.IsDissipative.production_sourceDifference_nonpos` for
  `NavierStokes.Hypo.Flow.IsDissipative.norm_fderiv_le_of_close`. In both the estimate is
  `NavierStokes.Hypo.Flow.h3_stability`.
* `NavierStokes/Hypo/Damped.lean` uses `NavierStokes.Hypo.Dissipation.id`,
  `NavierStokes.Hypo.Dissipation.add`, `NavierStokes.Hypo.Dissipation.smul` and
  `NavierStokes.Hypo.Dissipation.exists_sqrt_wordEnergy_le`.

## What stays open

The fractional Laplacian `(-Δ)^s`, `0 < s < 1`, is not bounded on `L²` and is not constructed in
this module. That a Fourier multiplier with a symbol as above is a dissipation operator is a
statement on paper: only bounded operators that commute with translations are lifted here, and
the symbol of `NavierStokes.Hypo.Dissipation.ofKernel` is not computed in this module. The four
properties do not assert coercivity, smoothing or a positive order, so no theorem about the
class gains derivatives. No solution of a dissipative equation with `ν > 0` is constructed
here: `NavierStokes.Hypo.Flow.IsDissipative` is a property of a given flow. The Euler evolutions
have it with the coefficient zero (`NavierStokes.Hypo.Flow.ofEvolution_isDissipative`), and the
damped flows of `NavierStokes/Hypo/Damped.lean` have it for the damping
(`NavierStokes.Hypo.Flow.damped_isDissipative`).
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal EulerMeanClassical
  EulerOrdinarySobolev Euler.VolterraConvolution Euler.MeanSmoothRepresentative
  Euler.ParameterWordGevrey Euler.LpFiniteTensor Finset
open scoped ContDiff Topology

namespace NavierStokes.Hypo

private local instance : NormedAddCommGroup ℝ^3 := inferInstance
private local instance : NormedSpace ℝ ℝ^3 := inferInstance

/-! ### Derivatives: commutation, differences, and the Laplacian of a field -/

/-- Two directional derivatives of a smooth field commute. -/
theorem directionalField_comm (A : SmoothL2Field ℝ^3) (u v : ℝ^3) :
    (A.directionalField u).directionalField v = (A.directionalField v).directionalField u := by
  apply field_ext
  funext x
  have hdf := (((A.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x).hasFDerivAt
  have hu : fderiv ℝ (fun y ↦ fderiv ℝ A.field y u) x v = fderiv ℝ (fderiv ℝ A.field) x v u := by
    rw [(hdf.clm_apply (hasFDerivAt_const u x)).fderiv]
    simp
  have hv : fderiv ℝ (fun y ↦ fderiv ℝ A.field y v) x u = fderiv ℝ (fderiv ℝ A.field) x u v := by
    rw [(hdf.clm_apply (hasFDerivAt_const v x)).fderiv]
    simp
  have hs := (A.smooth.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) u v
  change fderiv ℝ (fun y ↦ fderiv ℝ A.field y u) x v = fderiv ℝ (fun y ↦ fderiv ℝ A.field y v) x u
  rw [hu, hv]
  exact hs.symm

/-- A word derivative commutes with a directional derivative. -/
theorem wordField_directionalField (A : SmoothL2Field ℝ^3) (v : ℝ^3) :
    ∀ {n : ℕ} (w : Fin n → Fin 3),
      wordField (A.directionalField v) w = (wordField A w).directionalField v
  | 0, _ => rfl
  | n + 1, w => by
    change (wordField (A.directionalField v) (Fin.tail w)).directionalField (basisVector (w 0)) =
      ((wordField A (Fin.tail w)).directionalField (basisVector (w 0))).directionalField v
    rw [wordField_directionalField A v (Fin.tail w), directionalField_comm]

/-- The second derivative `∂ᵢ∂ᵢA` in the coordinate direction `i`. -/
def secondField (A : SmoothL2Field ℝ^3) (i : Fin 3) : SmoothL2Field ℝ^3 :=
  (A.directionalField (basisVector i)).directionalField (basisVector i)

/-- A word derivative commutes with `∂ᵢ∂ᵢ`. -/
theorem wordField_secondField (A : SmoothL2Field ℝ^3) (i : Fin 3) {n : ℕ} (w : Fin n → Fin 3) :
    wordField (secondField A i) w = secondField (wordField A w) i := by
  rw [secondField, wordField_directionalField, wordField_directionalField, secondField]

/-- `⟨A, ∂ᵢ∂ᵢA⟩ = -‖∂ᵢA‖²` in `L²`. -/
theorem inner_secondField (A : SmoothL2Field ℝ^3) (i : Fin 3) :
    ⟪A.toLp, (secondField A i).toLp⟫_ℝ = -‖(A.directionalField (basisVector i)).toLp‖ ^ 2 := by
  have h := field_directional_inner A (A.directionalField (basisVector i)) (basisVector i)
  rw [real_inner_self_eq_norm_sq] at h
  rw [secondField]
  linarith

/-- The jets of a directional derivative are continuous along a path with continuous jets. -/
theorem continuous_jetLp_directionalField {K : Type*} [TopologicalSpace K]
    (A : K → SmoothL2Field ℝ^3) (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n)) (v : ℝ^3) (n : ℕ) :
    Continuous (fun t ↦ ((A t).directionalField v).jetLp n) :=
  continuous_jetLp_mapField _ _ (continuous_jetLp_derivative A hA) n

/-- The Laplacian `ΔA = ∑ᵢ ∂ᵢ∂ᵢA` of a smooth field. -/
def laplacianField (A : SmoothL2Field ℝ^3) : SmoothL2Field ℝ^3 :=
  addField (addField (secondField A 0) (secondField A 1)) (secondField A 2)

/-- The directional derivative of a difference. -/
theorem directionalField_fieldSub (A B : SmoothL2Field ℝ^3) (v : ℝ^3) :
    (fieldSub A B).directionalField v = fieldSub (A.directionalField v) (B.directionalField v) := by
  apply field_ext
  funext x
  have hf : (fieldSub A B).field = A.field - B.field := funext (fieldSub_field A B)
  rw [directionalField_field, fieldSub_field, directionalField_field, directionalField_field, hf,
    fderiv_sub (A.smooth.differentiable (by simp) x) (B.smooth.differentiable (by simp) x)]
  rfl

/-- The second derivative of a difference. -/
theorem secondField_fieldSub (A B : SmoothL2Field ℝ^3) (i : Fin 3) :
    secondField (fieldSub A B) i = fieldSub (secondField A i) (secondField B i) := by
  rw [secondField, directionalField_fieldSub, directionalField_fieldSub, secondField, secondField]

/-! ### Bounded operators that commute with translations -/

/-- The translation `u ↦ u(· + a)` of `Euler/Analysis/Lp/Translation.lean` is the translation by
`-a` of the PDE library, for every value space. -/
theorem translation_eq_translateL2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : ℝ^3)
    (u : L2Space V) :
    EulerLpTranslation.translation a u = PDE.Analysis.translateL2 ℝ (-a) u :=
  (PDE.Analysis.translateL2_neg_eq ℝ a u).symm

/-- A bounded operator on `L²(ℝ³; ℝ³)` that commutes with the translations. -/
structure Multiplier where
  /-- The operator. -/
  toCLM : L2 →L[ℝ] L2
  /-- It commutes with every translation. -/
  comm : ∀ (a : ℝ^3) (u : L2),
    EulerMeanSolenoidal.translation a (toCLM u) = toCLM (EulerMeanSolenoidal.translation a u)

namespace Multiplier

/-- The image of a smooth field has a smooth translation orbit. -/
theorem orbit (B : Multiplier) (A : SmoothL2Field ℝ^3) : SmoothOrbit (B.toCLM A.toLp) := by
  have he : (fun a : ℝ^3 ↦ EulerMeanSolenoidal.translation a (B.toCLM A.toLp)) =
      B.toCLM ∘ (fun a : ℝ^3 ↦ EulerMeanSolenoidal.translation a A.toLp) :=
    funext (fun a ↦ B.comm a A.toLp)
  change ContDiff ℝ ∞ _
  rw [he]
  exact B.toCLM.contDiff.comp A.translation_contDiff

/-- The image of a smooth field, as a smooth field. -/
def field (B : Multiplier) (A : SmoothL2Field ℝ^3) : SmoothL2Field ℝ^3 :=
  smoothL2Field (B.toCLM A.toLp) (B.orbit A)

/-- The `L²` class of `B.field A` is `B A`. -/
@[simp] theorem field_toLp (B : Multiplier) (A : SmoothL2Field ℝ^3) :
    (B.field A).toLp = B.toCLM A.toLp := smoothL2Field_toLp _ _

/-- Word derivatives commute with the operator. -/
theorem field_word (B : Multiplier) (A : SmoothL2Field ℝ^3) {n : ℕ} (w : Fin n → Fin 3) :
    (wordField (B.field A) w).toLp = B.toCLM (wordField A w).toLp := by
  rw [word_toLp_eq_orbit, field_toLp, word_toLp_eq_orbit,
    ← wordDerivative_comp_clm basisVector B.toCLM _ A.translation_contDiff]
  congr 2
  funext a
  exact B.comm a A.toLp

/-- The operator preserves continuity of jet paths. -/
theorem field_continuous (B : Multiplier) {K : Type*} [TopologicalSpace K]
    (A : K → SmoothL2Field ℝ^3) (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n)) (n : ℕ) :
    Continuous (fun t ↦ (B.field (A t)).jetLp n) := by
  simp_rw [jetLp_eq_word_reassembly, field_word]
  apply (tensorLpReassembly (V := ℝ^3) (volume : Measure ℝ^3) n).continuous.comp
  apply continuous_pi
  intro w
  apply B.toCLM.continuous.comp
  have h := (ordinaryWordPath A hA w).continuous
  exact h.congr (ordinaryWordPath_apply A hA w)

end Multiplier

/-! ### Dissipation operators -/

/-- A dissipation operator on the smooth fields all of whose derivatives are square integrable:
additive on differences, commuting with the coordinate derivatives, nonnegative in `L²`, and
continuous along paths with continuous jets. -/
structure Dissipation where
  /-- The operator. -/
  op : SmoothL2Field ℝ^3 → SmoothL2Field ℝ^3
  /-- The operator is additive on differences, in `L²`. -/
  map_sub : ∀ A B, (op (fieldSub A B)).toLp = (op A).toLp - (op B).toLp
  /-- The operator commutes with the word derivatives, in `L²`. -/
  word : ∀ (A : SmoothL2Field ℝ^3) {n : ℕ} (w : Fin n → Fin 3),
    (wordField (op A) w).toLp = (op (wordField A w)).toLp
  /-- The operator is nonnegative. -/
  nonneg : ∀ A, 0 ≤ ⟪A.toLp, (op A).toLp⟫_ℝ
  /-- The operator preserves continuity of jet paths parametrized by a closed time interval. -/
  continuous : ∀ {T : ℝ} (A : Icc (0 : ℝ) T → SmoothL2Field ℝ^3),
    (∀ n, Continuous (fun t ↦ (A t).jetLp n)) → ∀ n, Continuous (fun t ↦ (op (A t)).jetLp n)

/-- The word derivative of a difference is the difference of the word derivatives. -/
theorem wordField_fieldSub (A B : SmoothL2Field ℝ^3) {n : ℕ} (w : Fin n → Fin 3) :
    wordField (fieldSub A B) w = fieldSub (wordField A w) (wordField B w) := by
  rw [fieldSub, wordField_add, wordField_neg, fieldSub]

/-- Every word derivative of the zero field is zero in `L²`. -/
theorem wordField_zeroField_toLp {n : ℕ} (w : Fin n → Fin 3) :
    (wordField (zeroField : SmoothL2Field ℝ^3) w).toLp = 0 := by
  have h0 : (zeroField : SmoothL2Field ℝ^3) =
      mapField ((0 : ℝ) • ContinuousLinearMap.id ℝ ℝ^3) zeroField := by
    apply field_ext
    funext x
    change (0 : ℝ^3) = (0 : ℝ) • (0 : ℝ^3)
    rw [zero_smul]
  rw [h0, wordField_map]
  change (scaleField 0 (wordField zeroField w)).toLp = 0
  rw [scaleField_toLp, zero_smul]

namespace Dissipation

/-- Two dissipation operators that agree in `L²` on every smooth field are equal. -/
theorem ext {𝓛 𝓜 : Dissipation} (h : ∀ A, (𝓛.op A).toLp = (𝓜.op A).toLp) :
    𝓛 = 𝓜 := by
  obtain ⟨f, _, _, _, _⟩ := 𝓛
  obtain ⟨g, _, _, _, _⟩ := 𝓜
  have hfg : f = g := funext fun A ↦ EulerOrdinarySobolev.smoothField_eq_of_toLp_eq _ _ (h A)
  subst hfg
  rfl

/-- The energy production of a field against its image is nonnegative, at every order: the
dissipation removes energy from every derivative. -/
theorem production_nonneg (𝓛 : Dissipation) (m : ℕ) (A : SmoothL2Field ℝ^3) :
    0 ≤ integerEnergyProduction m A (𝓛.op A) := by
  unfold integerEnergyProduction
  refine mul_nonneg (by norm_num) (sum_nonneg fun n _ ↦ sum_nonneg fun w _ ↦ ?_)
  rw [𝓛.word A w]
  exact 𝓛.nonneg _

/-- The production against the image of a difference splits. -/
theorem production_sub (𝓛 : Dissipation) (m : ℕ) (W A B : SmoothL2Field ℝ^3) :
    integerEnergyProduction m W (𝓛.op (fieldSub A B)) =
      integerEnergyProduction m W (𝓛.op A) - integerEnergyProduction m W (𝓛.op B) := by
  unfold integerEnergyProduction
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [𝓛.word (fieldSub A B) w, wordField_fieldSub, 𝓛.map_sub, ← 𝓛.word A w, ← 𝓛.word B w,
    inner_sub_right]

/-- Along a path of fields over a closed time interval whose jets are continuous in `L²`, the
three-word energy of the image under `𝓛` is bounded. -/
theorem exists_sqrt_wordEnergy_le (𝓛 : Dissipation) {T : ℝ}
    (A : Icc (0 : ℝ) T → SmoothL2Field ℝ^3) (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n)) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t, Real.sqrt (wordEnergy 3 (𝓛.op (A t))) ≤ N := by
  let g : C(Icc (0 : ℝ) T, ℝ) := ⟨fun t ↦ Real.sqrt (wordEnergy 3 (𝓛.op (A t))),
    (wordEnergy_continuous _ (𝓛.continuous A hA) 3).sqrt⟩
  refine ⟨‖g‖, norm_nonneg _, fun t ↦ ?_⟩
  have h := g.norm_coe_le_norm t
  change ‖Real.sqrt (wordEnergy 3 (𝓛.op (A t)))‖ ≤ ‖g‖ at h
  rwa [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h

/-- No dissipation. -/
protected def zero : Dissipation where
  op := fun _ ↦ zeroField
  map_sub := fun _ _ ↦ by simp only [toLp_zeroField, sub_zero]
  word := fun _ _ w ↦ by rw [wordField_zeroField_toLp, toLp_zeroField]
  nonneg := fun A ↦ by simp only [toLp_zeroField, inner_zero_right, le_refl]
  continuous := fun _ _ _ ↦ continuous_const

/-- The damping `𝓛u = u`, a dissipation of order zero. -/
protected def id : Dissipation where
  op := fun A ↦ A
  map_sub := fun A B ↦ toLp_fieldSub A B
  word := fun _ _ _ ↦ rfl
  nonneg := fun _ ↦ real_inner_self_nonneg
  continuous := fun _ hA n ↦ hA n

/-- The sum of two dissipation operators. -/
protected def add (𝓛 𝓜 : Dissipation) : Dissipation where
  op := fun A ↦ addField (𝓛.op A) (𝓜.op A)
  map_sub := fun A B ↦ by
    rw [toLp_addField, toLp_addField, toLp_addField, 𝓛.map_sub, 𝓜.map_sub]
    abel
  word := fun A n w ↦ by
    rw [wordField_add, toLp_addField, toLp_addField, 𝓛.word, 𝓜.word]
  nonneg := fun A ↦ by
    rw [toLp_addField, inner_add_right]
    exact add_nonneg (𝓛.nonneg A) (𝓜.nonneg A)
  continuous := fun A hA n ↦
    continuous_jetLp_addField _ _ (𝓛.continuous A hA) (𝓜.continuous A hA) n

/-- A nonnegative multiple of a dissipation operator. -/
protected def smul (c : ℝ) (hc : 0 ≤ c) (𝓛 : Dissipation) : Dissipation where
  op := fun A ↦ scaleField c (𝓛.op A)
  map_sub := fun A B ↦ by
    rw [scaleField_toLp, scaleField_toLp, scaleField_toLp, 𝓛.map_sub, smul_sub]
  word := fun A n w ↦ by
    rw [show scaleField c (𝓛.op A) = mapField (c • ContinuousLinearMap.id ℝ ℝ^3) (𝓛.op A) from rfl,
      wordField_map]
    change (scaleField c (wordField (𝓛.op A) w)).toLp = (scaleField c (𝓛.op (wordField A w))).toLp
    rw [scaleField_toLp, scaleField_toLp, 𝓛.word]
  nonneg := fun A ↦ by
    rw [scaleField_toLp, inner_smul_right]
    exact mul_nonneg hc (𝓛.nonneg A)
  continuous := fun A hA n ↦ scaleField_continuous c _ (𝓛.continuous A hA) n

/-- A bounded operator on `L²` that commutes with translations and is nonnegative is a
dissipation operator. -/
def ofMultiplier (B : Multiplier) (hB : ∀ u : L2, 0 ≤ ⟪u, B.toCLM u⟫_ℝ) : Dissipation where
  op := B.field
  map_sub := fun A C ↦ by
    rw [B.field_toLp, B.field_toLp, B.field_toLp, toLp_fieldSub, _root_.map_sub]
  word := fun A n w ↦ by rw [B.field_word, B.field_toLp]
  nonneg := fun A ↦ by
    rw [B.field_toLp]
    exact hB _
  continuous := fun A hA n ↦ B.field_continuous A hA n

/-- The viscosity `𝓛u = -Δu`, a dissipation of order two. -/
def laplacian : Dissipation where
  op := fun A ↦ fieldNeg (laplacianField A)
  map_sub := fun A B ↦ by
    simp only [laplacianField, secondField_fieldSub, toLp_fieldNeg, toLp_addField, toLp_fieldSub]
    abel
  word := fun A n w ↦ by
    simp only [laplacianField, wordField_neg, wordField_add, wordField_secondField]
  nonneg := fun A ↦ by
    simp only [laplacianField, toLp_fieldNeg, toLp_addField, inner_neg_right, inner_add_right,
      inner_secondField]
    nlinarith [sq_nonneg ‖(A.directionalField (basisVector 0)).toLp‖,
      sq_nonneg ‖(A.directionalField (basisVector 1)).toLp‖,
      sq_nonneg ‖(A.directionalField (basisVector 2)).toLp‖]
  continuous := fun A hA n ↦ by
    have hs (i : Fin 3) : ∀ n, Continuous (fun t ↦ (secondField (A t) i).jetLp n) :=
      continuous_jetLp_directionalField _
        (continuous_jetLp_directionalField A hA (basisVector i)) (basisVector i)
    exact continuous_jetLp_mapField _ _
      (continuous_jetLp_addField _ _ (continuous_jetLp_addField _ _ (hs 0) (hs 1)) (hs 2)) n

/-! ### Dissipation by jumps with a finite jump measure -/

/-- The operator `u ↦ (∫ k) u - k * u`, that is `x ↦ ∫ k(y) (u(x) - u(x - y)) dy`, of an
integrable kernel `k`. It commutes with the translations. -/
def kernelMultiplier (k : ℝ^3 → ℝ) (hk : Integrable k) : Multiplier where
  toCLM := (∫ y, k y) • ContinuousLinearMap.id ℝ L2 - PDE.Analysis.convolutionL2CLM k hk
  comm := fun a u ↦ by
    have h (v : L2) : EulerMeanSolenoidal.translation a v = PDE.Analysis.translateL2 ℝ (-a) v :=
      translation_eq_translateL2 a v
    simp only [h, sub_apply, smul_apply, ContinuousLinearMap.id_apply, _root_.map_sub, map_smul,
      PDE.Analysis.translateL2_convolutionL2CLM]

/-- The value of `kernelMultiplier`. -/
theorem kernelMultiplier_apply (k : ℝ^3 → ℝ) (hk : Integrable k) (u : L2) :
    (kernelMultiplier k hk).toCLM u =
      (∫ y, k y) • u - (PDE.Analysis.convolutionL2CLM k hk : L2 →L[ℝ] L2) u := by
  simp only [kernelMultiplier, sub_apply, smul_apply, ContinuousLinearMap.id_apply]

/-- For a nonnegative integrable kernel the operator `u ↦ (∫ k) u - k * u` is nonnegative: the
convolution has norm at most `∫ k`. -/
theorem kernelMultiplier_nonneg (k : ℝ^3 → ℝ) (hk : Integrable k) (hk0 : ∀ y, 0 ≤ k y) (u : L2) :
    0 ≤ ⟪u, (kernelMultiplier k hk).toCLM u⟫_ℝ := by
  let C : L2 →L[ℝ] L2 := PDE.Analysis.convolutionL2CLM k hk
  have hnorm : ‖C‖ ≤ ∫ y, k y :=
    (PDE.Analysis.norm_convolutionL2CLM_le k hk).trans_eq
      (integral_congr_ae (Eventually.of_forall fun y ↦ Real.norm_of_nonneg (hk0 y)))
  have hc : ⟪u, C u⟫_ℝ ≤ (∫ y, k y) * ‖u‖ ^ 2 := by
    calc ⟪u, C u⟫_ℝ ≤ ‖u‖ * ‖C u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * ((∫ y, k y) * ‖u‖) :=
          mul_le_mul_of_nonneg_left (C.le_of_opNorm_le hnorm u) (norm_nonneg _)
      _ = (∫ y, k y) * ‖u‖ ^ 2 := by ring
  rw [kernelMultiplier_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

/-- The dissipation `𝓛u(x) = ∫ k(y) (u(x) - u(x - y)) dy` of a nonnegative integrable kernel:
jumps with the finite jump measure `k(y) dy`. Its symbol `∫ k(y) (1 - e^{-i y · ξ}) dy` is bounded
by `2 ∫ k`, so the operator is bounded on `L²`. -/
def ofKernel (k : ℝ^3 → ℝ) (hk : Integrable k) (hk0 : ∀ y, 0 ≤ k y) : Dissipation :=
  ofMultiplier (kernelMultiplier k hk) (kernelMultiplier_nonneg k hk hk0)

/-- The power kernel `‖y‖^{-(3 + 2s)}` cut off below the length `ε`. For `0 < s < 1` it is the
kernel of the singular integral of the fractional Laplacian `(-Δ)^s`, without its normalizing
constant, with the jumps shorter than `ε` removed. -/
def truncatedKernel (s ε : ℝ) (y : ℝ^3) : ℝ :=
  if ε ≤ ‖y‖ then ‖y‖ ^ (-(3 + 2 * s)) else 0

/-- The truncated kernel is nonnegative. -/
theorem truncatedKernel_nonneg (s ε : ℝ) (y : ℝ^3) : 0 ≤ truncatedKernel s ε y := by
  unfold truncatedKernel
  split_ifs
  · exact Real.rpow_nonneg (norm_nonneg y) _
  · exact le_rfl

/-- The truncated kernel is integrable for `s > 0` and `ε > 0`. -/
theorem truncatedKernel_integrable {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    Integrable (truncatedKernel s ε) := by
  have hr : (Module.finrank ℝ ℝ^3 : ℝ) < 3 + 2 * s := by
    rw [finrank_euclideanSpace_fin]
    norm_num
    linarith
  have hbase := (integrable_one_add_norm (E := ℝ^3) (μ := volume) hr).const_mul
    (((1 + ε) / ε) ^ (3 + 2 * s))
  have hmeas : Measurable (truncatedKernel s ε) := by
    unfold truncatedKernel
    exact Measurable.ite (measurableSet_le measurable_const measurable_norm)
      (measurable_norm.pow_const _) measurable_const
  refine hbase.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (truncatedKernel_nonneg s ε y)]
  unfold truncatedKernel
  have hpos : 0 < (1 + ε) / ε := by positivity
  split_ifs with hy
  · have hy0 : 0 < ‖y‖ := hε.trans_le hy
    have hle : 1 + ‖y‖ ≤ (1 + ε) / ε * ‖y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]
      nlinarith
    have h1 : (1 + ‖y‖) ^ (3 + 2 * s) ≤ ((1 + ε) / ε * ‖y‖) ^ (3 + 2 * s) :=
      Real.rpow_le_rpow (by positivity) hle (by linarith)
    rw [Real.mul_rpow hpos.le hy0.le] at h1
    rw [Real.rpow_neg hy0.le, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖y‖)]
    rw [inv_eq_one_div, le_mul_inv_iff₀ (Real.rpow_pos_of_pos (by positivity) _),
      div_mul_eq_mul_div, one_mul, div_le_iff₀ (Real.rpow_pos_of_pos hy0 _)]
    exact h1
  · positivity

/-- The jump operator of the truncated power kernel,
`𝓛u(x) = ∫_{‖y‖ ≥ ε} (u(x) - u(x - y)) ‖y‖^{-(3 + 2s)} dy`, for `s > 0` and `ε > 0`. For `0 < s < 1`
it is the singular integral of the fractional Laplacian of order `2s`, not normalized, with the
jumps shorter than `ε` removed. -/
def truncatedFractional (s ε : ℝ) (hs : 0 < s) (hε : 0 < ε) : Dissipation :=
  ofKernel (truncatedKernel s ε) (truncatedKernel_integrable hs hε) (truncatedKernel_nonneg s ε)

end Dissipation

/-! ### Flows of a dissipative equation -/

namespace Flow

variable {T : ℝ} {hT : 0 ≤ T}

/-- The flow solves `∂ₜu + (u · ∇)u + ∇p = -ν 𝓛u`: its source is `-ν 𝓛u` at every time. Every
real `ν` is allowed; the term is a dissipation for `ν ≥ 0`. -/
def IsDissipative (F : Flow T hT) (𝓛 : Dissipation) (ν : ℝ) : Prop :=
  ∀ t, F.source t = scaleField (-ν) (𝓛.op (F.velocity t))

/-- The residual `ν 𝓛u + g` of a flow with velocity `u` and source `g` in the equation with the
dissipation `ν 𝓛`. It vanishes when the flow solves that equation
(`IsDissipative.wordEnergy_residual`). -/
def residual (U : Flow T hT) (𝓛 : Dissipation) (ν : ℝ) (t : Icc (0 : ℝ) T) :
    SmoothL2Field ℝ^3 :=
  addField (scaleField ν (𝓛.op (U.velocity t))) (U.source t)

/-- The residual of a flow in the equation that it solves vanishes: its word energies are
zero. -/
theorem IsDissipative.wordEnergy_residual {U : Flow T hT} {𝓛 : Dissipation} {ν : ℝ}
    (hU : U.IsDissipative 𝓛 ν) (m : ℕ) (t : Icc (0 : ℝ) T) :
    wordEnergy m (U.residual 𝓛 ν t) = 0 := by
  have h : U.residual 𝓛 ν t = scaleField 0 (𝓛.op (U.velocity t)) := by
    apply field_ext
    funext x
    rw [residual, hU t]
    change ν • (𝓛.op (U.velocity t)).field x + (-ν) • (𝓛.op (U.velocity t)).field x = (0 : ℝ) • _
    module
  rw [h, wordEnergy_scaleField]
  ring

/-- The production of the source difference of a reference flow `U` and a dissipative flow `V`
is minus `ν` times the production of `𝓛(v - u)`, minus the production of the residual of `U`. -/
theorem IsDissipative.production_sourceDifference {U V : Flow T hT} {𝓛 : Dissipation} {ν : ℝ}
    (hV : V.IsDissipative 𝓛 ν) (t : Icc (0 : ℝ) T) :
    integerEnergyProduction 3 (U.difference V t) (U.sourceDifference V t) =
      -ν * integerEnergyProduction 3 (U.difference V t) (𝓛.op (U.difference V t)) -
        integerEnergyProduction 3 (U.difference V t) (U.residual 𝓛 ν t) := by
  have hsplit := 𝓛.production_sub 3 (U.difference V t) (V.velocity t) (U.velocity t)
  rw [sourceDifference, hV t, integerEnergyProduction_sub, integerEnergyProduction_scale,
    residual, integerEnergyProduction_add, integerEnergyProduction_scale]
  change integerEnergyProduction 3 (U.difference V t) (𝓛.op (U.difference V t)) = _ at hsplit
  rw [hsplit]
  ring

/-- For a dissipative flow `V`, `ν ≥ 0` and any reference flow `U`, the production of the source
difference is at most `80 √E₃(v - u) √E₃(R)`, with `R` the residual of `U`. The dissipation of
the difference has a sign and is dropped. It holds for every dissipation operator.

Why it matters: in the stability estimate only the residual of the reference flow costs. This
is the hypothesis of `Flow.h3_stability` with `ρ = 40 √E₃(R)`.
Proof idea: `IsDissipative.production_sourceDifference` splits the production. The part of `𝓛`
on the difference is nonnegative (`Dissipation.production_nonneg`) and enters with the factor
`-ν ≤ 0`; the part of the residual is bounded by `abs_integerEnergyProduction_le`. -/
theorem IsDissipative.production_sourceDifference_le {U V : Flow T hT} {𝓛 : Dissipation} {ν : ℝ}
    (hν : 0 ≤ ν) (hV : V.IsDissipative 𝓛 ν) (t : Icc (0 : ℝ) T) :
    integerEnergyProduction 3 (U.difference V t) (U.sourceDifference V t) ≤
      80 * Real.sqrt (wordEnergy 3 (U.difference V t)) *
        Real.sqrt (wordEnergy 3 (U.residual 𝓛 ν t)) := by
  rw [hV.production_sourceDifference t]
  have h1 := 𝓛.production_nonneg 3 (U.difference V t)
  have h2 := abs_integerEnergyProduction_le (U.difference V t) (U.residual 𝓛 ν t)
  have h3 := neg_abs_le (integerEnergyProduction 3 (U.difference V t) (U.residual 𝓛 ν t))
  nlinarith [mul_nonneg hν h1]

/-- For two flows of the same dissipative equation with `ν ≥ 0` the production of the source
difference is at most zero. It holds for every dissipation operator.

Why it matters: two solutions of one dissipative equation satisfy the hypothesis of
`Flow.h3_stability` with `ρ = 0`, so the `H³` stability of the Euler equations holds for them
with the same constants.
Proof idea: the residual of `U` in its own equation is zero, so the production is `-ν` times
the production of `𝓛` on the difference, which is nonnegative
(`Dissipation.production_nonneg`). -/
theorem IsDissipative.production_sourceDifference_nonpos {U V : Flow T hT} {𝓛 : Dissipation}
    {ν : ℝ} (hν : 0 ≤ ν) (hU : U.IsDissipative 𝓛 ν) (hV : V.IsDissipative 𝓛 ν)
    (t : Icc (0 : ℝ) T) :
    integerEnergyProduction 3 (U.difference V t) (U.sourceDifference V t) ≤ 0 := by
  rw [hV.production_sourceDifference t, residual, hU t, integerEnergyProduction_add,
    integerEnergyProduction_scale, integerEnergyProduction_scale]
  have h1 := 𝓛.production_nonneg 3 (U.difference V t)
  nlinarith [mul_nonneg hν h1]

/-- An Euler evolution solves every dissipative equation with coefficient zero. -/
theorem ofEvolution_isDissipative (U : Evolution T hT) (𝓛 : Dissipation) :
    (ofEvolution U).IsDissipative 𝓛 0 := by
  intro t
  apply field_ext
  funext x
  simp only [ofEvolution_source, zeroField_field, scaleField_field, neg_zero, zero_smul]

/-- The restriction of a dissipative flow is dissipative. -/
theorem IsDissipative.restrict {U : Flow T hT} {𝓛 : Dissipation} {ν : ℝ}
    (hU : U.IsDissipative 𝓛 ν) (S : ℝ) (hS : 0 ≤ S) (hST : S ≤ T) :
    (U.restrict S hS hST).IsDissipative 𝓛 ν :=
  fun t ↦ hU ⟨t, t.property.1, t.property.2.trans hST⟩

end Flow

end NavierStokes.Hypo
