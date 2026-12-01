/-
Authors: Levent Alpöge, Tristan Buckmaster

The lemmas of this file come from modules of the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419), where each was proved in
several modules. They are included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.Defs
public import NavierStokes.Unforced.Space.Coord
public import NavierStokes.Unforced.Space.Measure

/-!
# Basic lemmas on the definitions of `FracCert/Defs.lean`

The proofs of the library keep using small facts about the definitions of
`NavierStokes.Unforced.FracCert.Defs`, for example that the reflection `mirror` and the rotation
`turnStep` are linear and keep the norm. A typical one is `Breakdown.SteadyCert.memLp_grad`: a field
`G` of linear maps is in `L²` if it is almost everywhere strongly measurable and `y ↦ entrySq (G y)`
is integrable. We prove each of them once here, and
`NavierStokes.Unforced.FracCert.SecondOrderComplete`, `NavierStokes.Unforced.FracCert.HeldUnique`
and `NavierStokes.Unforced.FracCert.LinearSolveCore` are among the modules that use them.

## Motivation

Which basic facts about the definitions of `NavierStokes.Unforced.FracCert.Defs` (The steady
fractional certificate: classes of fields, data, conditions and the hypothesis) do the proofs of the
library use again and again? This module proves each of them once. The statement module holds its
definitions in the order of the statement file and has no lemma of this kind, so they are collected
here (question `unforced`).

## The idea

Each lemma is a short consequence of a definition: it unfolds the definition and closes the goal by
`simp`, `positivity`, `fun_prop` or a measurability argument, or by a computation of a few lines.
The definitions that occur most often in the statements are `Breakdown.SteadyCert.entrySq`,
`Breakdown.unitVector`, `Breakdown.SteadyCert.mirror`, `Breakdown.SteadyCert.IsTestScalar`,
`Breakdown.SteadyCert.turnStep` and `Breakdown.SteadyCert.IsSecondOrderField`.

## Main results

* **general lemma** `Breakdown.SteadyCert.entrySq_nonneg`: for every continuous linear map `A` on
  `ℝ³`, `entrySq A = ∑ i, ‖A (unitVector i)‖ ^ 2` is nonnegative (used in 26 modules).
* **general lemma** `Breakdown.SteadyCert.memLp_grad`: if a field `G` of linear maps on `ℝ³` is
  almost everywhere strongly measurable and `y ↦ entrySq (G y)` is integrable, then `G` is in `L²`,
  for the operator norm of linear maps (used in 16 modules).
* **general lemma** `Breakdown.SteadyCert.G_sq_le`: for every continuous linear map `M` on `ℝ³` and
  each index `i`, the squared norm of the column `M (unitVector i)` is at most `entrySq M`, the sum
  of the three squared column norms (used in 12 modules).
* **general lemma** `Breakdown.SteadyCert.entrySq_cont'`: the function `entrySq`, which sends a
  continuous linear map `G` on `ℝ³` to `∑ i, ‖G (unitVector i)‖ ^ 2`, is continuous (used in 10
  modules).
* **general lemma** `Breakdown.SteadyCert.mirror_mirror`: the reflection `mirror`, which changes the
  sign of the third coordinate, is an involution: `mirror (mirror y) = y` for every `y` in `ℝ³`
  (used in 10 modules).
* **general lemma** `Breakdown.SteadyCert.apply_le`: for every continuous linear map `A` on `ℝ³` and
  every vector `x`, `‖A x‖ ≤ √(entrySq A) * ‖x‖` (used in 9 modules).
* **general lemma** `Breakdown.SteadyCert.memLp_negSecondTrace`: for a second order field
  `(v, G, H)` (`IsSecondOrderField m v G H`), the field `negSecondTrace H`, which is
  `y ↦ -∑ j, H y (unitVector j) (unitVector j)`, is in `L²` (used in 9 modules).
* **general lemma** `Breakdown.SteadyCert.norm_sq_le`: for every continuous linear map `L` on `ℝ³`,
  `‖L‖ ^ 2 ≤ 3 * entrySq L`, where `entrySq L = ∑ i, ‖L (unitVector i)‖ ^ 2` (used in 7 modules).

There are 71 further lemmas of the same kind. Each has its own docstring.

* **general lemma** `Breakdown.SteadyCert.mirror_smul`, `Breakdown.SteadyCert.turnStep_smul`,
  `Breakdown.SteadyCert.testScalar_deriv`, `Breakdown.SteadyCert.testVectorField_memLp`, in the last
  section of the file: basic facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.FracCert.Defs`, `NavierStokes.Unforced.Space.Coord` and
`NavierStokes.Unforced.Space.Measure`. 146 modules of the library use at least one of its lemmas;
those that use the most are `NavierStokes.Unforced.FracCert.SecondOrderComplete`,
`NavierStokes.Unforced.FracCert.HeldUnique` and `NavierStokes.Unforced.FracCert.LinearSolveCore`.

## What stays open

Nothing is left unproved. The lemmas are specific to the definitions of the statement module and
have no use outside this library.
-/

@[expose] public section

noncomputable section

namespace Breakdown.SteadyCert

section

open MeasureTheory

/-- For every `u` in `ℝ³` and each index `i`, `mirror u i = (if i = 2 then -1 else 1) * u i`: the
reflection multiplies the third coordinate by `-1` and leaves the other two unchanged. -/
theorem rs_mirror_coord (u : Space) (i : Fin 3) : mirror u i = (if i = 2 then -1 else 1) * u i := by
  fin_cases i <;> simp [mirror]

/-- For every continuous linear map `A` on `ℝ³` and every vector `x`,
`‖A x‖ ≤ √(entrySq A) * ‖x‖`. The vector is expanded in the standard basis and the
Cauchy-Schwarz inequality is applied to the three terms. -/
theorem apply_le (A : Space →L[ℝ] Space) (x : Space) :
    ‖A x‖ ≤ Real.sqrt (entrySq A) * ‖x‖ := by
  have hx : x = ∑ j : Fin 3, x j • Breakdown.unitVector j := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x]
    simp [Breakdown.unitVector, EuclideanSpace.basisFun_apply]
  have h1 : ‖A x‖ ≤ ∑ j : Fin 3, |x j| * ‖A (Breakdown.unitVector j)‖ := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, norm_smul, Real.norm_eq_abs]
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => |x j|) (fun j => ‖A (Breakdown.unitVector j)‖)
  have h3 : ‖x‖ = Real.sqrt (∑ j : Fin 3, |x j| ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs]
  calc ‖A x‖ ≤ _ := h1
    _ ≤ _ := h2
    _ = Real.sqrt (entrySq A) * ‖x‖ := by rw [h3, entrySq, mul_comm]

/-- The rotation `turnStep m` by the angle `2 * π / m` about the third axis is additive:
`turnStep m (a + b) = turnStep m a + turnStep m b` for all `a`, `b` in `ℝ³`. -/
theorem turnStep_add (m : ℕ) (a b : Space) : turnStep m (a + b) = turnStep m a + turnStep m b := by
  ext i
  fin_cases i <;> simp [turnStep] <;> ring

/-- The function `entrySq`, which sends a continuous linear map `G` on `ℝ³` to
`∑ i, ‖G (unitVector i)‖ ^ 2`, is continuous. Evaluation at a fixed vector is continuous and
the sum is finite. -/
theorem entrySq_cont' : Continuous entrySq :=
  continuous_finsetSum _ fun i _ => ((ContinuousLinearMap.apply ℝ Space (unitVector i)).continuous.norm.pow 2)

/-- The rotation `turnStep m` about the third axis fixes the origin: `turnStep m 0 = 0` for every
`m`. -/
theorem turnStep_zero (m : ℕ) : turnStep m 0 = 0 := by
  ext i
  fin_cases i <;> simp [turnStep]

/-- The reflection `mirror` of `ℝ³` fixes the origin: `mirror 0 = 0`. -/
theorem mirror_zero : mirror 0 = 0 := by
  ext i
  fin_cases i <;> simp [mirror]

/-- The reflection `mirror` is self-adjoint for the inner product of `ℝ³`:
`inner ℝ x (mirror u) = inner ℝ (mirror x) u` for all `x`, `u`. -/
theorem inner_mirror_right (x u : Space) : inner ℝ x (mirror u) = inner ℝ (mirror x) u := by
  simp [mirror, PiLp.inner_apply, Fin.sum_univ_three]

end

section

open MeasureTheory
open scoped ContDiff

/-- For a second order field `(v, G, H)` (`IsSecondOrderField m v G H`), the field
`negSecondTrace H`, which is `y ↦ -∑ j, H y (unitVector j) (unitVector j)`, is in `L²`. Every
entry `y ↦ H y (unitVector i) (unitVector j)` is in `L²`. -/
theorem memLp_negSecondTrace {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H) :
    MemLp (negSecondTrace H) 2 volume := by
  have hc : ∀ i j : Fin 3, MemLp (fun y => H y (unitVector i) (unitVector j)) 2 volume := by
    intro i j
    have hm : AEStronglyMeasurable (fun y => H y (unitVector i) (unitVector j)) volume :=
      (hs.measurable_second.apply_continuousLinearMap (unitVector i)).apply_continuousLinearMap (unitVector j)
    refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
    refine hs.second_two.mono' (hm.norm.pow 2) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (Finset.single_le_sum (f := fun b => ‖H y (unitVector i) (unitVector b)‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a => ∑ b : Fin 3, ‖H y (unitVector a) (unitVector b)‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i))
  exact (memLp_finsetSum Finset.univ fun j _ => hc j j).neg

/-- The reflection `mirror`, which changes the sign of the third coordinate, is additive:
`mirror (a + b) = mirror a + mirror b` for all `a`, `b` in `ℝ³`. -/
theorem mirror_add (a b : Space) : mirror (a + b) = mirror a + mirror b := by
  ext i
  fin_cases i <;> simp [mirror]; ring

/-- The reflection `mirror`, which changes the sign of the third coordinate, preserves the norm:
`‖mirror y‖ = ‖y‖` for every `y` in `ℝ³`. -/
theorem mirror_norm (y : Space) : ‖mirror y‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [mirror, Fin.sum_univ_three]

/-- For a scalar test function `φ` on `ℝ³` and every vector `v`, the directional derivative
`y ↦ fderiv ℝ φ y v` is continuous. -/
theorem dir_continuous {φ : Space → ℝ} (hφ : IsTestScalar φ) (v : Space) :
    Continuous fun y => fderiv ℝ φ y v :=
  (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const

/-- For a scalar test function `φ` on `ℝ³` and every vector `v`, the directional derivative
`y ↦ fderiv ℝ φ y v` has compact support. -/
theorem dir_support {φ : Space → ℝ} (hφ : IsTestScalar φ) (v : Space) :
    HasCompactSupport fun y => fderiv ℝ φ y v :=
  (hφ.2.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space →L[ℝ] ℝ => L v) (by simp)

/-- If each column `y ↦ Dψ y (unitVector j)` of a field `Dψ` of linear maps on `ℝ³` is in `L²`,
then `y ↦ entrySq (Dψ y)`, the sum of the squared norms of the three columns, is integrable.
Each column contributes an integrable squared norm. -/
theorem entry_int_of {Dψ : Space → (Space →L[ℝ] Space)}
    (h : ∀ j : Fin 3, MemLp (fun y => Dψ y (unitVector j)) 2 volume) :
    Integrable (fun y => entrySq (Dψ y)) := by
  unfold entrySq
  exact integrable_finsetSum _ fun j _ => (memLp_two_iff_integrable_sq_norm (h j).aestronglyMeasurable).1 (h j)

/-- For every continuous linear map `A` on `ℝ³`, `entrySq A = ∑ i, ‖A (unitVector i)‖ ^ 2` is
nonnegative. -/
theorem entrySq_nonneg (A : Space →L[ℝ] Space) : 0 ≤ entrySq A := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- For every continuous linear map `M` on `ℝ³` and each index `i`, the squared norm of the column
`M (unitVector i)` is at most `entrySq M`, the sum of the three squared column norms. -/
theorem G_sq_le (M : Space →L[ℝ] Space) (i : Fin 3) : ‖M (unitVector i)‖ ^ 2 ≤ entrySq M :=
  Finset.single_le_sum (f := fun i => ‖M (unitVector i)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- With `θ = 2 * π / m`, the rotated point `turnStep m y` has the coordinates
`cos θ * y 0 - sin θ * y 1`, `sin θ * y 0 + cos θ * y 1` and `y 2`, in this order. -/
theorem turnStep_apply (m : ℕ) (y : Space) :
    (turnStep m y) 0 = Real.cos (2 * Real.pi / m) * y 0 - Real.sin (2 * Real.pi / m) * y 1 ∧
    (turnStep m y) 1 = Real.sin (2 * Real.pi / m) * y 0 + Real.cos (2 * Real.pi / m) * y 1 ∧
    (turnStep m y) 2 = y 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [turnStep]

end

open MeasureTheory in
open scoped ContDiff Convolution Pointwise in
/-- For a second order field `(v, G, H)` (`IsSecondOrderField m v G H`) and each index `j`, the
field of linear maps `y ↦ H y (unitVector j)` is locally integrable on `ℝ³`. Each entry
`y ↦ H y (unitVector j) (unitVector i)` is in `L²`, hence locally integrable. -/
theorem locHc {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H) (j : Fin 3) :
    LocallyIntegrable (fun y => H y (unitVector j)) volume :=
  loc_of_cols (hs.measurable_second.apply_continuousLinearMap (unitVector j)) fun i =>
    (memLp_col2 hs.measurable_second hs.second_two j i).locallyIntegrable (by norm_num)

section

open MeasureTheory
open scoped ContDiff ENNReal

/-- If `Q : ℝ³ → ℝ³` is almost everywhere strongly measurable and `y ↦ ‖Q y‖ ^ 2` is integrable on
every compact set, then for each index `j` the function `y ↦ inner ℝ (Q y) (unitVector j) ^ 2`
is integrable on every compact set. It is bounded by `‖Q y‖ ^ 2`, since `unitVector j` has norm
one. -/
theorem comp_sq_int {Q : Space → Space} (hQ : IsLocalSquareIntegrable (fun y => ‖Q y‖ ^ 2))
    (hQm : AEStronglyMeasurable Q volume) (j : Fin 3) :
    ∀ K : Set Space, IsCompact K → IntegrableOn (fun y => inner ℝ (Q y) (Breakdown.unitVector j) ^ 2) K := by
  intro K hK
  refine Integrable.mono' (hQ K hK) ((hQm.inner aestronglyMeasurable_const).pow 2).restrict
    (Filter.Eventually.of_forall fun y => ?_)
  have h := norm_inner_le_norm (𝕜 := ℝ) (Q y) (Breakdown.unitVector j)
  rw [norm_unitVector, mul_one, Real.norm_eq_abs] at h
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h0 : 0 ≤ |inner ℝ (Q y) (Breakdown.unitVector j)| := abs_nonneg _
  calc inner ℝ (Q y) (Breakdown.unitVector j) ^ 2 = |inner ℝ (Q y) (Breakdown.unitVector j)| ^ 2 := (sq_abs _).symm
    _ ≤ ‖Q y‖ ^ 2 := pow_le_pow_left₀ h0 h 2

/-- If a field `G` of linear maps on `ℝ³` is almost everywhere strongly measurable and
`y ↦ entrySq (G y)` is integrable, then each column `y ↦ G y (unitVector j)` is locally
integrable. The column is in `L²`, because its squared norm is at most `entrySq (G y)`. -/
theorem li_col (G : Space → (Space →L[ℝ] Space)) (hm : AEStronglyMeasurable G volume)
    (h2 : Integrable (fun y => entrySq (G y))) (j : Fin 3) :
    LocallyIntegrable (fun y => G y (unitVector j)) volume := by
  have hmj := hm.apply_continuousLinearMap (unitVector j)
  have hL : MemLp (fun y => G y (unitVector j)) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hmj).2 (h2.mono' (hmj.norm.pow 2) (ae_of_all _ fun y => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (f := fun i => ‖G y (unitVector i)‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)
  exact hL.locallyIntegrable (by norm_num)

/-- For continuous linear maps `A`, `B` on `ℝ³`, `entrySq (A - B) ≤ 2 * entrySq A + 2 * entrySq B`.
In each column, `‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2` by the triangle inequality. -/
theorem entrySq_sub_le (A B : Space →L[ℝ] Space) : entrySq (A - B) ≤ 2 * entrySq A + 2 * entrySq B := by
  unfold entrySq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sub_apply]
  have h := norm_sub_le (A (unitVector i)) (B (unitVector i))
  nlinarith [norm_nonneg (A (unitVector i) - B (unitVector i)), norm_nonneg (A (unitVector i)),
    norm_nonneg (B (unitVector i)), sq_nonneg (‖A (unitVector i)‖ - ‖B (unitVector i)‖)]

/-- For continuous linear maps `A`, `B` on `ℝ³`, the sum
`entryInner A B = ∑ i, inner ℝ (A (unitVector i)) (B (unitVector i))` satisfies
`|entryInner A B| ≤ √(entrySq A) * √(entrySq B)`. By the Cauchy-Schwarz inequality in each
column and then for the sum over the three columns. -/
theorem entryInner_le (A B : Space →L[ℝ] Space) :
    |entryInner A B| ≤ Real.sqrt (entrySq A) * Real.sqrt (entrySq B) := by
  unfold entryInner entrySq
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => abs_real_inner_le_norm (A (unitVector i)) (B (unitVector i))).trans ?_
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- For every continuous linear map `L` on `ℝ³`, `‖L‖ ^ 2 ≤ 3 * entrySq L`, where
`entrySq L = ∑ i, ‖L (unitVector i)‖ ^ 2`. The operator norm is at most the sum of the norms of
the three columns, and the square of a sum of three terms is at most three times the sum of
the squares. -/
theorem norm_sq_le (L : Space →L[ℝ] Space) : ‖L‖ ^ 2 ≤ 3 * entrySq L := by
  have h1 := norm_le_sum L
  have h0 := norm_nonneg L
  unfold entrySq
  simp only [Fin.sum_univ_three] at h1 ⊢
  have a0 := norm_nonneg (L (unitVector 0))
  have a1 := norm_nonneg (L (unitVector 1))
  have a2 := norm_nonneg (L (unitVector 2))
  nlinarith [sq_nonneg (‖L (unitVector 0)‖ - ‖L (unitVector 1)‖),
    sq_nonneg (‖L (unitVector 0)‖ - ‖L (unitVector 2)‖),
    sq_nonneg (‖L (unitVector 1)‖ - ‖L (unitVector 2)‖)]

/-- The constant field `fun _ => 0` on `ℝ³` is a gradient field (`IsGradientField`), with the zero
function as potential. -/
theorem grad_zero : IsGradientField (fun _ => (0 : Space)) := by
  refine ⟨fun _ => 0, fun K _ => by simp, fun K _ => by simp, aestronglyMeasurable_const, ?_⟩
  intro φ _ j
  simp

/-- If two fields `G`, `χ` of linear maps on `ℝ³` are almost everywhere strongly measurable and
`y ↦ entrySq (G y)`, `y ↦ entrySq (χ y)` are integrable, then `y ↦ entryInner (G y) (χ y)` is
integrable. Each of its three terms is bounded by `entrySq (G y) + entrySq (χ y)`. -/
theorem entryInner_int {G χ : Space → (Space →L[ℝ] Space)} (hG : AEStronglyMeasurable G volume)
    (hχ : AEStronglyMeasurable χ volume) (hG2 : Integrable fun y => SteadyCert.entrySq (G y))
    (hχ2 : Integrable fun y => SteadyCert.entrySq (χ y)) : Integrable fun y => entryInner (G y) (χ y) := by
  unfold entryInner
  refine integrable_finsetSum _ fun i _ => ?_
  refine Integrable.mono' (hG2.add hχ2) ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact ((ContinuousLinearMap.apply ℝ Space (Breakdown.unitVector i)).continuous.comp_aestronglyMeasurable hG).inner
      ((ContinuousLinearMap.apply ℝ Space (Breakdown.unitVector i)).continuous.comp_aestronglyMeasurable hχ)
  · have a1 : ‖G y (Breakdown.unitVector i)‖ ^ 2 ≤ SteadyCert.entrySq (G y) :=
      Finset.single_le_sum (f := fun j => ‖G y (Breakdown.unitVector j)‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have a2 : ‖χ y (Breakdown.unitVector i)‖ ^ 2 ≤ SteadyCert.entrySq (χ y) :=
      Finset.single_le_sum (f := fun j => ‖χ y (Breakdown.unitVector j)‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have a3 := norm_inner_le_norm (𝕜 := ℝ) (G y (Breakdown.unitVector i)) (χ y (Breakdown.unitVector i))
    have a4 := two_mul_le_add_sq ‖G y (Breakdown.unitVector i)‖ ‖χ y (Breakdown.unitVector i)‖
    simp only [Pi.add_apply]
    nlinarith [norm_nonneg (G y (Breakdown.unitVector i)), norm_nonneg (χ y (Breakdown.unitVector i))]

/-- The reflection `mirror` changes the sign of the third coordinate: `mirror y 2 = -y 2` for
every `y` in `ℝ³`. -/
theorem mirror_two (y : Space) : mirror y 2 = -y 2 := by simp [mirror]

/-- For a scalar test function `φ` on `ℝ³` (smooth with compact support) and each index `j`, the
partial derivative `y ↦ fderiv ℝ φ y (unitVector j)` is continuous. -/
theorem deriv_test_continuous {φ : Space → ℝ} (hφ : IsTestScalar φ) (j : Fin 3) :
    Continuous (fun y => fderiv ℝ φ y (unitVector j)) :=
  (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const

/-- For a scalar test function `φ` on `ℝ³` (smooth with compact support) and each index `j`, the
partial derivative `y ↦ fderiv ℝ φ y (unitVector j)` has compact support. -/
theorem test_deriv_supp {φ : Space → ℝ} (hφ : IsTestScalar φ) (j : Fin 3) :
    HasCompactSupport (fun y => fderiv ℝ φ y (unitVector j)) :=
  hφ.2.fderiv_apply (𝕜 := ℝ) (unitVector j)

/-- Let `X` be an almost everywhere strongly measurable vector field on `ℝ³` with `‖X y‖ ^ 2`
integrable on every compact set, and let `e` be in `L²` with `e y = 0` whenever `R < ‖y‖`, for
some real `R`. Then `y ↦ inner ℝ (X y) (e y)` is integrable. On the closed ball of radius `R` it
is bounded by `‖X y‖ ^ 2 + ‖e y‖ ^ 2`, and outside it is zero. -/
theorem int_inner_loc {X e : Breakdown.Space → Breakdown.Space} (hX : AEStronglyMeasurable X volume)
    (h2 : IsLocalSquareIntegrable (fun y => ‖X y‖ ^ 2)) (he : MemLp e 2 volume)
    (hs : ∃ R : ℝ, ∀ y, R < ‖y‖ → e y = 0) : Integrable (fun y => inner ℝ (X y) (e y)) volume := by
  obtain ⟨R, hR⟩ := hs
  have hB : Integrable ((Metric.closedBall (0 : Breakdown.Space) R).indicator (fun y => ‖X y‖ ^ 2)) volume :=
    (h2 _ (isCompact_closedBall 0 R)).integrable_indicator Metric.isClosed_closedBall.measurableSet
  have hE : Integrable (fun y => ‖e y‖ ^ 2) volume := (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).1 he
  refine Integrable.mono' (hB.add hE) (hX.inner he.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Metric.closedBall (0 : Breakdown.Space) R
  · rw [Pi.add_apply, Set.indicator_of_mem hy, Real.norm_eq_abs]
    calc |inner ℝ (X y) (e y)| ≤ ‖X y‖ * ‖e y‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖X y‖ ^ 2 + ‖e y‖ ^ 2 := by
        nlinarith [norm_nonneg (X y), norm_nonneg (e y), sq_nonneg (‖X y‖ - ‖e y‖)]
  · have hlt : R < ‖y‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy
    rw [hR y hlt, inner_zero_right, norm_zero]
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _) (by positivity)

/-- The trace `K ↦ secondTrace K = ∑ j, K (unitVector j) (unitVector j)` is continuous on the space
of continuous bilinear maps of `ℝ³` with values in `ℝ³`. -/
theorem trace_cont : Continuous (fun K : Space →L[ℝ] Space →L[ℝ] Space => secondTrace K) := by
  unfold secondTrace; fun_prop

/-- For data `d` with `IsFracCert α d` and all fields `G`, `H`, the energy `d.energy G H`, which is
`(∫ y, ‖secondTrace (H y)‖ ^ 2) + ∫ y, d.weight y * entrySq (G y)`, is nonnegative. Both
integrands are nonnegative, since `d.weight y ≥ d.weightMin > 0`. -/
theorem energy_nonneg' {k N : ℕ} (d : FracCertData k N) {α : ℝ} (hd : IsFracCert α d)
    (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) : 0 ≤ d.energy G H := by
  unfold FracCertData.energy weightedEnergy
  refine add_nonneg (integral_nonneg fun y => sq_nonneg _) (integral_nonneg fun y => ?_)
  refine mul_nonneg ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _)
  exact le_trans hd.weightMin_pos.le (hd.weight_lower y)

/-- For vector fields `F`, `E` on `ℝ³` in `L²`, the pairing `l2Pair F E = ∫ y, inner ℝ (F y) (E y)`
equals the inner product `inner ℝ (hF.toLp F) (hE.toLp E)` of their classes in the space `L²`.
The class of a field agrees with the field almost everywhere. -/
theorem pair_eq_inner {F E : Space → Space} (hF : MemLp F 2 volume) (hE : MemLp E 2 volume) :
    l2Pair F E = inner ℝ (hF.toLp F) (hE.toLp E) := by
  rw [MeasureTheory.L2.inner_def, l2Pair]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp, hE.coeFn_toLp] with y h1 h2
  rw [h1, h2]

/-- For every real `c` and every vector field `f` on `ℝ³`,
`l2Norm (fun y => c • f y) = |c| * l2Norm f`, where `l2Norm f = √(∫ y, ‖f y‖ ^ 2)`. The factor
`c ^ 2` comes out of the integral, and `√(c ^ 2) = |c|`. -/
theorem norm_smul' (c : ℝ) (f : Space → Space) : l2Norm (fun y => c • f y) = |c| * l2Norm f := by
  unfold l2Norm
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- For every `m` and every `y` in `ℝ³`, the second coordinate of the rotated point `turnStep m y`
is `turnStep m y 1 = sin (2 * π / m) * y 0 + cos (2 * π / m) * y 1`. -/
theorem turn1 (m : ℕ) (y : Space) : turnStep m y 1 = Real.sin (2 * Real.pi / m) * y 0 + Real.cos (2 * Real.pi / m) * y 1 := by
  simp [turnStep]

/-- For every `m` and every `y` in `ℝ³`, the first coordinate of the rotated point `turnStep m y`
is `turnStep m y 0 = cos (2 * π / m) * y 0 - sin (2 * π / m) * y 1`. -/
theorem turn0 (m : ℕ) (y : Space) : turnStep m y 0 = Real.cos (2 * Real.pi / m) * y 0 - Real.sin (2 * Real.pi / m) * y 1 := by
  simp [turnStep]

/-- The rotation `turnStep m` about the third axis leaves the third coordinate unchanged:
`turnStep m y 2 = y 2` for every `m` and every `y` in `ℝ³`. -/
theorem turn2 (m : ℕ) (y : Space) : turnStep m y 2 = y 2 := by
  simp [turnStep]

/-- The reflection `mirror` leaves the second coordinate unchanged: `mirror y 1 = y 1` for every
`y` in `ℝ³`. -/
theorem mir1 (y : Space) : mirror y 1 = y 1 := by simp [mirror]

/-- The reflection `mirror` leaves the first coordinate unchanged: `mirror y 0 = y 0` for every
`y` in `ℝ³`. -/
theorem mir0 (y : Space) : mirror y 0 = y 0 := by simp [mirror]

/-- The drift field respects differences: for reals `α`, `a`, fields `v`, `u`, `G`, `K` and every
point `y`, `driftField α a (v - u) (G - K) y = driftField α a v G y - driftField α a u K y`.
Each term of the drift is linear in `(v, G)`, and `axialTurn` commutes with subtraction. -/
theorem drift_sub (α a : ℝ) (v u : Space → Space) (G K : Space → (Space →L[ℝ] Space)) (y : Space) :
    driftField α a (fun y => v y - u y) (fun y => G y - K y) y = driftField α a v G y - driftField α a u K y := by
  have hT : Breakdown.axialTurn (v y - u y) = Breakdown.axialTurn (v y) - Breakdown.axialTurn (u y) := by
    ext i
    fin_cases i <;> simp [Breakdown.axialTurn]; ring
  simp only [driftField, FunLike.coe_sub, Pi.sub_apply, hT, smul_sub]
  abel

/-- The map `K ↦ entrySq K = ∑ i, ‖K (unitVector i)‖ ^ 2` is continuous on the space of continuous
linear maps of `ℝ³`. -/
theorem entry_cont : Continuous (fun K : Space →L[ℝ] Space => entrySq K) := by
  unfold entrySq; fun_prop

/-- Each component `z ↦ Φ z c` of a test vector field `Φ` on `ℝ³` (smooth with compact support) is
a scalar test function. -/
theorem comp_test {Φ : Space → Space} (hΦ : IsTestVectorField Φ) (c : Fin 3) :
    IsTestScalar (fun z => Φ z c) := by
  refine ⟨(EuclideanSpace.proj c : Space →L[ℝ] ℝ).contDiff.comp hΦ.1, ?_⟩
  exact hΦ.2.comp_left (g := fun w : Space => w c) (by simp)

/-- The gradient `gradientAt φ` of a scalar test function `φ` on `ℝ³` is continuous. It is the sum
over `i` of the continuous partial derivative along `unitVector i` times `unitVector i`. -/
theorem continuous_grad {φ : Space → ℝ} (hφ : IsTestScalar φ) : Continuous (gradientAt φ) := by
  unfold gradientAt
  exact continuous_finsetSum _ fun i _ =>
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).smul continuous_const

/-- For every `y` in `ℝ³`, the reflection `mirror y` has the coordinates `mirror y 0 = y 0`,
`mirror y 1 = y 1` and `mirror y 2 = -y 2`. -/
theorem mirror_coords (y : Space) : mirror y 0 = y 0 ∧ mirror y 1 = y 1 ∧ mirror y 2 = -y 2 := by
  simp [mirror]

end

open MeasureTheory Filter Topology in
/-- For every `r : Fin k → ℝ`, the box `box r = {p | ∀ i, |p i| ≤ r i}` is a compact subset of
`Fin k → ℝ`. It is the product of the closed intervals `[-r i, r i]`. -/
theorem box_compact {k : ℕ} (r : Fin k → ℝ) : IsCompact (SteadyCert.box r) := by
  have : SteadyCert.box r = Set.pi Set.univ (fun i => Set.Icc (-r i) (r i)) := by
    ext q; simp [SteadyCert.box, abs_le, Pi.le_def, forall_and]
  rw [this]
  exact isCompact_univ_pi (fun i => isCompact_Icc)

section

open MeasureTheory Filter Topology
open scoped ContDiff

/-- A continuously differentiable vector field `w` on `ℝ³` has its derivative as weak gradient:
`IsWeakGradientOf w (fun y => fderiv ℝ w y)`. By integration by parts against a scalar test
function, whose compact support makes the three integrands integrable. -/
theorem weak_of_C1 {w : Space → Space} (hw : ContDiff ℝ 1 w) : IsWeakGradientOf w (fun y => fderiv ℝ w y) := by
  intro φ hφ j
  obtain ⟨hφs, hφc⟩ := hφ
  have hφd : Differentiable ℝ φ := hφs.differentiable (by simp)
  have hwd : Differentiable ℝ w := hw.differentiable one_ne_zero
  have hφ' : Continuous (fun y => fderiv ℝ φ y) := hφs.continuous_fderiv (by simp)
  have hw' : Continuous (fun y => fderiv ℝ w y) := hw.continuous_fderiv one_ne_zero
  have i1 : Integrable (fun y => fderiv ℝ φ y (unitVector j) • w y) :=
    ((hφ'.clm_apply continuous_const).smul hw.continuous).integrable_of_hasCompactSupport
      ((hφc.fderiv_apply (𝕜 := ℝ) (unitVector j)).smul_right)
  have i2 : Integrable (fun y => φ y • fderiv ℝ w y (unitVector j)) :=
    (hφs.continuous.smul (hw'.clm_apply continuous_const)).integrable_of_hasCompactSupport hφc.smul_right
  have i3 : Integrable (fun y => φ y • w y) :=
    (hφs.continuous.smul hw.continuous).integrable_of_hasCompactSupport hφc.smul_right
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable i1 i2 i3 (fun x _ => hφd x)
    (fun x _ => hwd x)
  rw [h, neg_neg]

/-- The reflection `mirror`, which changes the sign of the third coordinate, commutes with
subtraction: `mirror (a - b) = mirror a - mirror b` for all `a`, `b` in `ℝ³`. -/
theorem mirror_sub (a b : Space) : mirror (a - b) = mirror a - mirror b := by
  ext i
  fin_cases i <;> simp [mirror]; ring

end

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal Convolution in
/-- If `G` is the weak gradient of `v` in the sense of `IsWeakGradient`, then `IsWeakGradientOf v G`
holds: for every scalar test function `φ` and each `j`,
`∫ y, fderiv ℝ φ y (unitVector j) • v y = -∫ y, φ y • G y (unitVector j)`. The definition
`IsWeakGradient` states the same identity with the sign on the other side. -/
theorem weakOf_of {v : Space → Space} {G : Space → (Space →L[ℝ] Space)} (hg : IsWeakGradient v G) :
    IsWeakGradientOf v G := fun φ hφ j => by
  rw [hg.2.2 φ hφ j, neg_neg]

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal Convolution Pointwise in
/-- If a field `G` of linear maps on `ℝ³` is almost everywhere strongly measurable and
`y ↦ entrySq (G y)` is integrable, then each column `y ↦ G y (unitVector j)` is in `L²`. The
squared norm of one column is at most `entrySq (G y)`. -/
theorem memLp_col {G : Space → (Space →L[ℝ] Space)} (hm : AEStronglyMeasurable G volume)
    (hi : Integrable (fun y => entrySq (G y))) (j : Fin 3) : MemLp (fun y => G y (unitVector j)) 2 volume := by
  have hmj : AEStronglyMeasurable (fun y => G y (unitVector j)) volume := hm.apply_continuousLinearMap (unitVector j)
  refine (memLp_two_iff_integrable_sq_norm hmj).2 (hi.mono' (hmj.norm.pow 2) (Eventually.of_forall fun y => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact Finset.single_le_sum (f := fun i => ‖G y (unitVector i)‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)

section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal Convolution

/-- Let `g : ℝ³ → ℝ³` be locally integrable with weak partial derivatives `c j`: for every scalar
test function `ψ` and each `j`, `∫ y, fderiv ℝ ψ y (unitVector j) • g y = -∫ y, ψ y • c j y`.
Let `ρ = φ.normed volume` for a bump function `φ` centered at `0`. Then the derivative of
`ρ ⋆ g` at `y` along `unitVector j` is `(ρ ⋆ c j) y`, by the identity for `s ↦ ρ (y - s)`. -/
theorem mollify_fderiv_apply (φ : ContDiffBump (0 : Breakdown.Space)) (g : Breakdown.Space → Breakdown.Space)
    (c : Fin 3 → Breakdown.Space → Breakdown.Space) (hloc : LocallyIntegrable g volume)
    (hw : ∀ ψ : Breakdown.Space → ℝ, SteadyCert.IsTestScalar ψ → ∀ j : Fin 3,
      ∫ y, (fderiv ℝ ψ y (Breakdown.unitVector j)) • g y = -∫ y, ψ y • c j y) (y : Breakdown.Space) (j : Fin 3) :
    fderiv ℝ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) y (Breakdown.unitVector j) =
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] c j) y := by
  have hcf : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  have hcd : ContDiff ℝ ∞ (φ.normed volume) := φ.contDiff_normed
  have hd1 : ContDiff ℝ 1 (φ.normed volume) := hcd.of_le (by simp)
  have hder := hcf.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hd1 hloc y
  rw [hder.fderiv]
  have hex := (hcf.fderiv (𝕜 := ℝ)).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Breakdown.Space →L[ℝ] Breakdown.Space).precompL Breakdown.Space)
    (hcd.continuous_fderiv (by simp)) hloc y
  rw [convolution_eq_swap, ContinuousLinearMap.integral_apply hex.integrable_swap, convolution_eq_swap]
  simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply]
  set ψ : Breakdown.Space → ℝ := fun s => φ.normed volume (y - s) with hψ
  have hψt : SteadyCert.IsTestScalar ψ := by
    refine ⟨hcd.comp (contDiff_const.sub contDiff_id), ?_⟩
    exact hcf.comp_homeomorph (Homeomorph.subLeft y)
  have hψd : ∀ s, fderiv ℝ ψ s (Breakdown.unitVector j) = -fderiv ℝ (φ.normed volume) (y - s) (Breakdown.unitVector j) := by
    intro s
    have h1 : HasFDerivAt (φ.normed volume) (fderiv ℝ (φ.normed volume) (y - s)) (y - s) :=
      ((hcd.differentiable (by simp)) (y - s)).hasFDerivAt
    have h2 : HasFDerivAt ψ ((fderiv ℝ (φ.normed volume) (y - s)).comp (-ContinuousLinearMap.id ℝ Breakdown.Space)) s :=
      h1.comp s ((hasFDerivAt_id s).const_sub y)
    rw [h2.fderiv]
    simp
  have hwj := hw ψ hψt j
  simp only [hψd, neg_smul, integral_neg] at hwj
  exact neg_injective hwj

/-- Let `v : ℝ³ → ℝ³` be in `L⁶` with weak gradient `G` (`IsWeakGradientOf v G`), and let
`ρ = φ.normed volume` for a bump function `φ` centered at `0`. Then the derivative of the
convolution `ρ ⋆ v` at `y` along `unitVector j` is the convolution of `ρ` with the column
`z ↦ G z (unitVector j)` at `y`. The weak gradient identity is applied to `s ↦ ρ (y - s)`. -/
theorem conv_fderiv_apply (φ : ContDiffBump (0 : Breakdown.Space)) (v : Breakdown.Space → Breakdown.Space)
    (G : Breakdown.Space → (Breakdown.Space →L[ℝ] Breakdown.Space)) (h6 : MemLp v 6 volume) (hw : IsWeakGradientOf v G) (y : Breakdown.Space) (j : Fin 3) :
    fderiv ℝ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) y (Breakdown.unitVector j) =
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun z => G z (Breakdown.unitVector j)) y := by
  have hloc : LocallyIntegrable v volume := h6.locallyIntegrable (by norm_num)
  have hcf : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  have hcd : ContDiff ℝ ∞ (φ.normed volume) := φ.contDiff_normed
  have hd1 : ContDiff ℝ 1 (φ.normed volume) := hcd.of_le (by simp)
  have hder := hcf.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hd1 hloc y
  rw [hder.fderiv]
  have hex := (hcf.fderiv (𝕜 := ℝ)).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Breakdown.Space →L[ℝ] Breakdown.Space).precompL Breakdown.Space)
    (hcd.continuous_fderiv (by simp)) hloc y
  rw [convolution_eq_swap, ContinuousLinearMap.integral_apply hex.integrable_swap, convolution_eq_swap]
  simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply]
  set ψ : Breakdown.Space → ℝ := fun s => φ.normed volume (y - s) with hψ
  have hψt : SteadyCert.IsTestScalar ψ := by
    refine ⟨hcd.comp (contDiff_const.sub contDiff_id), ?_⟩
    exact hcf.comp_homeomorph (Homeomorph.subLeft y)
  have hψd : ∀ s, fderiv ℝ ψ s (Breakdown.unitVector j) = -fderiv ℝ (φ.normed volume) (y - s) (Breakdown.unitVector j) := by
    intro s
    have h1 : HasFDerivAt (φ.normed volume) (fderiv ℝ (φ.normed volume) (y - s)) (y - s) :=
      ((hcd.differentiable (by simp)) (y - s)).hasFDerivAt
    have h2 : HasFDerivAt ψ ((fderiv ℝ (φ.normed volume) (y - s)).comp (-ContinuousLinearMap.id ℝ Breakdown.Space)) s :=
      h1.comp s ((hasFDerivAt_id s).const_sub y)
    rw [h2.fderiv]
    simp
  have hwj := hw ψ hψt j
  simp only [hψd, neg_smul, integral_neg] at hwj
  exact neg_injective hwj

end

section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal InnerProductSpace

/-- The rotation `turnStep m` by the angle `2 * π / m` about the third axis preserves the norm:
`‖turnStep m y‖ = ‖y‖` for every `y` in `ℝ³`. The sum of the squares of the coordinates is
unchanged because `sin ^ 2 + cos ^ 2 = 1`. -/
theorem turnStep_norm (m : ℕ) (y : Space) : ‖turnStep m y‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_three, turnStep, Real.norm_eq_abs, sq_abs]
  linear_combination (y 0 ^ 2 + y 1 ^ 2) * Real.sin_sq_add_cos_sq (2 * Real.pi / m)

/-- For a linear isometry `R` of `ℝ³` and a scalar test function `φ`, the function
`y ↦ φ (R.symm y)` is a scalar test function: smooth with compact support. -/
theorem test_comp (R : Space ≃ₗᵢ[ℝ] Space) {φ : Space → ℝ} (hφ : IsTestScalar φ) :
    IsTestScalar (fun y => φ (R.symm y)) :=
  ⟨hφ.1.comp R.symm.toContinuousLinearEquiv.contDiff, hφ.2.comp_homeomorph R.symm.toHomeomorph⟩

/-- The gradient `gradientAt φ` of a scalar test function `φ` on `ℝ³` has compact support. The
gradient vanishes wherever the derivative of `φ` vanishes, and the derivative has compact
support. -/
theorem support_grad {φ : Space → ℝ} (hφ : IsTestScalar φ) : HasCompactSupport (gradientAt φ) := by
  refine (hφ.2.fderiv (𝕜 := ℝ)).mono ?_
  intro x hx
  rw [Function.mem_support] at hx ⊢
  intro h
  apply hx
  simp [gradientAt, h]

end

open MeasureTheory Filter Topology in
open scoped ENNReal ContDiff Convolution in
/-- For continuous linear maps `A`, `B` on `ℝ³`, `entrySq (A + B) ≤ 2 * entrySq A + 2 * entrySq B`.
In each column, `‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2` by the triangle inequality. -/
theorem entrySq_add_le (A B : Space →L[ℝ] Space) : entrySq (A + B) ≤ 2 * entrySq A + 2 * entrySq B := by
  unfold entrySq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [add_apply]
  have h := norm_add_le (A (unitVector i)) (B (unitVector i))
  have h0 := norm_nonneg (A (unitVector i) + B (unitVector i))
  nlinarith [norm_nonneg (A (unitVector i)), norm_nonneg (B (unitVector i)),
    sq_nonneg (‖A (unitVector i)‖ - ‖B (unitVector i)‖)]

open MeasureTheory Filter Topology ContinuousLinearMap in
open scoped ContDiff Convolution in
/-- If `q : ℝ³ → ℝ` is almost everywhere strongly measurable and `y ↦ q y ^ 2` is integrable on
every compact set, then `q` is locally integrable. On a compact set, which has finite measure,
a square integrable function is integrable. -/
theorem loc_int {q : Space → ℝ} (hm : AEStronglyMeasurable q volume)
    (hsq : IsLocalSquareIntegrable (fun y => q y ^ 2)) : LocallyIntegrable q volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have h2 : MemLp q 2 (volume.restrict K) := (memLp_two_iff_integrable_sq hm.restrict).2 (hsq K hK)
  exact h2.integrable (by norm_num)

open MeasureTheory Matrix in
open scoped ContDiff ENNReal in
/-- For a second order field `(v, G, H)` (`IsSecondOrderField m v G H`), the trace
`y ↦ secondTrace (H y)`, the sum of the diagonal entries `H y (unitVector j) (unitVector j)`, is
in `L²`. Each diagonal entry is in `L²`, because its squared norm is at most the integrable sum
of the squared norms of all nine entries. -/
theorem trace_two {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H) :
    MemLp (fun y => secondTrace (H y)) 2 volume := by
  have hj : ∀ j : Fin 3, MemLp (fun y => H y (unitVector j) (unitVector j)) 2 volume := by
    intro j
    have hm : AEStronglyMeasurable (fun y => H y (unitVector j) (unitVector j)) volume :=
      ((ContinuousLinearMap.apply ℝ Space (unitVector j)).continuous.comp
        (ContinuousLinearMap.apply ℝ (Space →L[ℝ] Space) (unitVector j)).continuous).comp_aestronglyMeasurable
          hs.measurable_second
    rw [memLp_two_iff_integrable_sq_norm hm]
    refine hs.second_two.mono' (hm.norm.pow 2) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc ‖H y (unitVector j) (unitVector j)‖ ^ 2
        ≤ ∑ j' : Fin 3, ‖H y (unitVector j) (unitVector j')‖ ^ 2 :=
          Finset.single_le_sum (f := fun j' => ‖H y (unitVector j) (unitVector j')‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i : Fin 3, ∑ j' : Fin 3, ‖H y (unitVector i) (unitVector j')‖ ^ 2 :=
          Finset.single_le_sum (f := fun i => ∑ j' : Fin 3, ‖H y (unitVector i) (unitVector j')‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have e : (fun y => secondTrace (H y)) = fun y => H y (unitVector 0) (unitVector 0) +
      H y (unitVector 1) (unitVector 1) + H y (unitVector 2) (unitVector 2) := by
    funext y
    simp [secondTrace, Fin.sum_univ_three]
  rw [e]
  exact ((hj 0).add (hj 1)).add (hj 2)

section

open MeasureTheory Matrix Filter Topology
open scoped ContDiff ENNReal

/-- For every vector field `F` on `ℝ³`, `l2Norm F = √(∫ y, ‖F y‖ ^ 2)` is nonnegative. -/
theorem l2Norm_nonneg (F : Space → Space) : 0 ≤ l2Norm F := Real.sqrt_nonneg _

/-- If `Q` is a gradient field (`IsGradientField Q`), then so is `y ↦ -Q y`. The potential `q` of
`Q` is replaced by `-q`. -/
theorem gradient_neg {Q : Space → Space} (hQ : IsGradientField Q) : IsGradientField (fun y => -Q y) := by
  obtain ⟨q, hq, hQ2, hm, hw⟩ := hQ
  refine ⟨fun y => -q y, by simpa using hq, by simpa using hQ2, hm.neg, ?_⟩
  intro φ hφ j
  simp only [mul_neg, inner_neg_left, integral_neg, hw φ hφ j]

end

open MeasureTheory Real in
open scoped ContDiff in
/-- The reflection `mirror`, which changes the sign of the third coordinate, is an involution:
`mirror (mirror y) = y` for every `y` in `ℝ³`. -/
theorem mirror_mirror (y : Space) : mirror (mirror y) = y := by
  ext i; fin_cases i <;> simp [mirror]

section

open MeasureTheory Real
open scoped ContDiff ENNReal

/-- For every continuous linear map `L` on `ℝ³`, the operator norm satisfies `‖L‖ ≤ √(entrySq L)`,
where `entrySq L = ∑ i, ‖L (unitVector i)‖ ^ 2`. A vector is expanded in the standard basis and
the Cauchy-Schwarz inequality is applied to the three terms. -/
theorem opNorm_le_sqrt_entrySq (L : Space →L[ℝ] Space) : ‖L‖ ≤ Real.sqrt (entrySq L) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  have hx : x = ∑ i, x i • Breakdown.unitVector i := by
    simpa [Breakdown.unitVector] using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x).symm
  calc ‖L x‖ = ‖∑ i, x i • L (Breakdown.unitVector i)‖ := by
        conv_lhs => rw [hx]
        simp only [map_sum, map_smul]
    _ ≤ ∑ i, ‖x i • L (Breakdown.unitVector i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖x i‖ * ‖L (Breakdown.unitVector i)‖ := by simp only [norm_smul]
    _ ≤ Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ i, ‖L (Breakdown.unitVector i)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = Real.sqrt (entrySq L) * ‖x‖ := by rw [EuclideanSpace.norm_eq x, mul_comm]; rfl

/-- For every continuous bilinear map `B` of `ℝ³` with values in `ℝ³`,
`‖secondTrace B‖ ^ 2 ≤ 3 * ∑ i, ∑ j, ‖B (unitVector i) (unitVector j)‖ ^ 2`. The trace is the
sum of the three diagonal entries, and the square of a sum of three terms is at most three
times the sum of the squares. -/
theorem trace_sq_le (B : Space →L[ℝ] Space →L[ℝ] Space) :
    ‖secondTrace B‖ ^ 2 ≤ 3 * ∑ i : Fin 3, ∑ j : Fin 3, ‖B (unitVector i) (unitVector j)‖ ^ 2 := by
  have h := norm_sum_le (Finset.univ : Finset (Fin 3)) fun j => B (unitVector j) (unitVector j)
  simp only [secondTrace, Fin.sum_univ_three] at h ⊢
  have h0 := norm_nonneg (B (unitVector 0) (unitVector 0) + B (unitVector 1) (unitVector 1) +
    B (unitVector 2) (unitVector 2))
  have hsq := pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (‖B (unitVector 0) (unitVector 0)‖ - ‖B (unitVector 1) (unitVector 1)‖),
    sq_nonneg (‖B (unitVector 1) (unitVector 1)‖ - ‖B (unitVector 2) (unitVector 2)‖),
    sq_nonneg (‖B (unitVector 0) (unitVector 0)‖ - ‖B (unitVector 2) (unitVector 2)‖),
    sq_nonneg ‖B (unitVector 0) (unitVector 1)‖, sq_nonneg ‖B (unitVector 0) (unitVector 2)‖,
    sq_nonneg ‖B (unitVector 1) (unitVector 0)‖, sq_nonneg ‖B (unitVector 1) (unitVector 2)‖,
    sq_nonneg ‖B (unitVector 2) (unitVector 0)‖, sq_nonneg ‖B (unitVector 2) (unitVector 1)‖]

/-- For a second order field `(v, G, H)` (`IsSecondOrderField m v G H`) and each index `j`, the
column `y ↦ G y (unitVector j)` of the gradient is in `L²`. Its squared norm is at most
`entrySq (G y)`, which is integrable. -/
theorem grad_col_memLp {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)} {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (h : IsSecondOrderField m v G H) (j : Fin 3) :
    MemLp (fun y => G y (unitVector j)) 2 volume := by
  have hm : AEStronglyMeasurable (fun y => G y (unitVector j)) volume :=
    h.measurable_gradient.apply_continuousLinearMap _
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  refine h.gradient_two.mono' (hm.norm.pow 2) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact Finset.single_le_sum (f := fun i : Fin 3 => ‖G y (unitVector i)‖ ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ j)

/-- For a second order field `(v, G, H)` (`IsSecondOrderField m v G H`), the velocity `v` is
locally integrable on `ℝ³`, since it is in `L⁶`. -/
theorem vel_li {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)} {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (h : IsSecondOrderField m v G H) : LocallyIntegrable v volume :=
  h.velocity_six.locallyIntegrable (by norm_num)

end

open MeasureTheory Real Filter in
open scoped ContDiff ENNReal Topology in
/-- For every continuous linear map `G` on `ℝ³` and every vector `w`,
`‖G w‖ ^ 2 ≤ entrySq G * ‖w‖ ^ 2`. The vector is expanded in the standard basis and the
Cauchy-Schwarz inequality is applied to the three terms. -/
theorem op_entry (G : Space →L[ℝ] Space) (w : Space) : ‖G w‖ ^ 2 ≤ entrySq G * ‖w‖ ^ 2 := by
  have hw : w = ∑ i : Fin 3, w i • Breakdown.unitVector i := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w]
    simp [EuclideanSpace.basisFun_apply, Breakdown.unitVector]
  have h1 : ‖G w‖ ≤ ∑ i : Fin 3, ‖w i‖ * ‖G (Breakdown.unitVector i)‖ := by
    calc ‖G w‖ = ‖∑ i : Fin 3, w i • G (Breakdown.unitVector i)‖ := by
          conv_lhs => rw [hw]
          rw [map_sum]
          simp only [map_smul]
      _ ≤ ∑ i : Fin 3, ‖w i • G (Breakdown.unitVector i)‖ := norm_sum_le _ _
      _ = ∑ i : Fin 3, ‖w i‖ * ‖G (Breakdown.unitVector i)‖ := by simp only [norm_smul]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖w i‖) (fun i => ‖G (Breakdown.unitVector i)‖)
  have h3 : ‖G w‖ ^ 2 ≤ (∑ i : Fin 3, ‖w i‖ * ‖G (Breakdown.unitVector i)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [EuclideanSpace.norm_sq_eq w, entrySq, mul_comm]
  exact h3.trans h2

open MeasureTheory Real Filter Topology in
open scoped ContDiff ENNReal in
/-- For a vector field `f` on `ℝ³` in `L²`, `l2Norm f = √(∫ y, ‖f y‖ ^ 2)` equals the norm
`‖hf.toLp f‖` of the class of `f` in the space `L²`. The norm in `L²` is the square root of the
integral of the squared norm. -/
theorem l2Norm_eq {f : Space → Space} (hf : MemLp f 2 volume) : l2Norm f = ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [l2Norm, Real.sqrt_eq_rpow, one_div]

open MeasureTheory Set Filter Topology in
open scoped ContDiff Real in
/-- For a scalar test function `φ` on `ℝ³` and every vector `u`, the directional derivative
`y ↦ fderiv ℝ φ y u` is again a scalar test function: smooth with compact support. -/
theorem test_dir {φ : Space → ℝ} (hφ : IsTestScalar φ) (u : Space) :
    IsTestScalar (fun y => fderiv ℝ φ y u) :=
  ⟨(hφ.1.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).clm_apply contDiff_const,
    hφ.2.fderiv_apply (𝕜 := ℝ) u⟩

open MeasureTheory Set Matrix in
/-- The zero vector field on `ℝ³` is a gradient field (`IsGradientField 0`), with the zero function
as potential. -/
theorem gradientField_zero : IsGradientField (0 : Space → Space) := by
  refine ⟨fun _ => 0, fun K _ => ?_, fun K _ => ?_, aestronglyMeasurable_const, fun φ _ j => ?_⟩ <;> simp

open MeasureTheory Set Real in
open scoped ENNReal ContDiff FourierTransform SchwartzMap in
/-- For every continuous linear map `G` on `ℝ³`, `entrySq G ≤ 3 * ‖G‖ ^ 2`. Each of the three
columns `G (unitVector i)` has norm at most `‖G‖`, because `unitVector i` has norm one. -/
theorem entrySq_le (G : Space →L[ℝ] Space) : entrySq G ≤ 3 * ‖G‖ ^ 2 := by
  have h : ∀ i : Fin 3, ‖G (Breakdown.unitVector i)‖ ^ 2 ≤ ‖G‖ ^ 2 := fun i => by
    have h1 : ‖G (Breakdown.unitVector i)‖ ≤ ‖G‖ := by
      have := G.le_opNorm (Breakdown.unitVector i)
      simpa [Breakdown.unitVector, PiLp.norm_single] using this
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  simp only [entrySq, Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

open MeasureTheory in
/-- The reflection `mirror` commutes with finite sums:
`mirror (∑ j ∈ s, f j) = ∑ j ∈ s, mirror (f j)` for every finite set `s` and every family `f` of
vectors of `ℝ³`. -/
theorem mirror_fsum {ι : Type*} (s : Finset ι) (f : ι → Space) :
    mirror (∑ j ∈ s, f j) = ∑ j ∈ s, mirror (f j) := by
  ext i
  simp [rs_mirror_coord, Finset.mul_sum]

section

open MeasureTheory
open scoped ContDiff Convolution Pointwise

/-- For a second order field `(v, G, H)` (`IsSecondOrderField m v G H`), the gradient `G` is
locally integrable on `ℝ³`. Each column `y ↦ G y (unitVector j)` is in `L²`, hence locally
integrable. -/
theorem locG {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H) :
    LocallyIntegrable G volume :=
  loc_of_cols hs.measurable_gradient fun j =>
    (memLp_col hs.measurable_gradient hs.gradient_two j).locallyIntegrable (by norm_num)

/-- For a second order field `(v, G, H)` (`IsSecondOrderField m v G H`), the second derivative `H`
is locally integrable on `ℝ³`. Each field `y ↦ H y (unitVector j)` is locally integrable. -/
theorem second_loc {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H) :
    LocallyIntegrable H volume :=
  loc_of_cols hs.measurable_second (locHc hs)

end

section

open MeasureTheory
open scoped ContDiff ENNReal

/-- For data `d` with `IsFracCert α d`, all fields `G`, `H` and all multipliers `κ`,
`d.size G H κ ^ 2 = d.energy G H + d.multiplierScale ^ 2 * ∑ i, κ i ^ 2`. The size is the
square root of the right side, which is nonnegative. -/
theorem size_sq {k N : ℕ} (d : FracCertData k N) {α : ℝ} (hd : IsFracCert α d)
    (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (κ : Fin k → ℝ) :
    d.size G H κ ^ 2 = d.energy G H + d.multiplierScale ^ 2 * ∑ i, κ i ^ 2 := by
  unfold FracCertData.size sizeNorm
  rw [Real.sq_sqrt]
  · rfl
  · exact add_nonneg (energy_nonneg' d hd G H)
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _))

/-- For vector fields `f`, `g` on `ℝ³` in `L²`, `l2Norm (fun y => f y + g y) ≤ l2Norm f + l2Norm g`.
It is the triangle inequality in the space `L²`. -/
theorem l2_add_le {f g : Space → Space} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    l2Norm (fun y => f y + g y) ≤ l2Norm f + l2Norm g := by
  have e : (fun y => f y + g y) = f + g := rfl
  rw [e, l2Norm_eq (hf.add hg), l2Norm_eq hf, l2Norm_eq hg, MemLp.toLp_add]
  exact norm_add_le _ _

/-- If `IsGradientField Q`, then `Q` has an almost everywhere strongly measurable potential `q`:
`q ^ 2` is integrable on every compact set and, for every scalar test function `φ` and each
`j`, `∫ y, fderiv ℝ φ y (unitVector j) * q y = -∫ y, φ y * inner ℝ (Q y) (unitVector j)`.
If the potential of the definition is not measurable, all right sides vanish and `q = 0` works. -/
theorem potential_regular (Q : Breakdown.Space → Breakdown.Space) (hQ : IsGradientField Q) :
    ∃ q : Breakdown.Space → ℝ, AEStronglyMeasurable q volume ∧ IsLocalSquareIntegrable (fun y => q y ^ 2) ∧
      ∀ φ : Breakdown.Space → ℝ, SteadyCert.IsTestScalar φ → ∀ j : Fin 3,
        ∫ y, fderiv ℝ φ y (Breakdown.unitVector j) * q y = -∫ y, φ y * inner ℝ (Q y) (Breakdown.unitVector j) := by
  obtain ⟨q, hq2, hQ2, hQm, hid⟩ := hQ
  by_cases hqm : AEStronglyMeasurable q volume
  · exact ⟨q, hqm, hq2, hid⟩
  refine ⟨fun _ => 0, aestronglyMeasurable_const, fun K _ => by simp, fun ψ hψ j => ?_⟩
  simp only [mul_zero, integral_zero]
  have hbad : ∃ n : ℕ, ¬ AEStronglyMeasurable q (volume.restrict (Metric.ball (0 : Breakdown.Space) n)) := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply hqm
    have h := (aestronglyMeasurable_iUnion_iff (μ := (volume : Measure Breakdown.Space))
      (s := fun n : ℕ => Metric.ball (0 : Breakdown.Space) n) (f := q)).mpr hall
    rwa [Metric.iUnion_ball_nat, Measure.restrict_univ] at h
  obtain ⟨n, hn⟩ := hbad
  let b : ContDiffBump (0 : Breakdown.Space) := ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩
  let φ : Breakdown.Space → ℝ := fun y => innerSL ℝ (Breakdown.unitVector j) y * b y
  have hφ : SteadyCert.IsTestScalar φ :=
    ⟨(innerSL ℝ (Breakdown.unitVector j)).contDiff.mul b.contDiff, b.hasCompactSupport.mul_left⟩
  have hφd : ∀ y ∈ Metric.ball (0 : Breakdown.Space) ((n : ℝ) + 1), fderiv ℝ φ y (Breakdown.unitVector j) = 1 := by
    intro y hy
    have hev : φ =ᶠ[nhds y] fun z => innerSL ℝ (Breakdown.unitVector j) z := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      simp only [φ]
      rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), mul_one]
    rw [hev.fderiv_eq, ContinuousLinearMap.fderiv, innerSL_apply_apply, real_inner_self_eq_norm_sq, norm_unitVector]
    norm_num
  have hφbad : ¬ Integrable fun y => fderiv ℝ φ y (Breakdown.unitVector j) * q y := by
    intro hI
    apply hn
    have hon : IntegrableOn q (Metric.ball (0 : Breakdown.Space) n) := by
      refine (hI.integrableOn (s := Metric.ball (0 : Breakdown.Space) n)).congr_fun (fun y hy => ?_) measurableSet_ball
      have hy' : y ∈ Metric.ball (0 : Breakdown.Space) ((n : ℝ) + 1) := Metric.ball_subset_ball (by linarith) hy
      simp only
      rw [hφd y hy', one_mul]
    exact hon.aestronglyMeasurable
  have hφ0 : ∫ y, φ y * inner ℝ (Q y) (Breakdown.unitVector j) = 0 := by
    have h := hid φ hφ j
    rw [integral_undef hφbad] at h
    linarith
  have hint : ∀ χ : Breakdown.Space → ℝ, SteadyCert.IsTestScalar χ → Integrable fun y => χ y * inner ℝ (Q y) (Breakdown.unitVector j) :=
    fun χ hχ => cut_int hχ.1.continuous hχ.2 (hQm.inner aestronglyMeasurable_const) (comp_sq_int hQ2 hQm j)
  by_cases hψi : Integrable fun y => fderiv ℝ ψ y (Breakdown.unitVector j) * q y
  · have hsum : SteadyCert.IsTestScalar (fun y => ψ y + φ y) := ⟨hψ.1.add hφ.1, hψ.2.add hφ.2⟩
    have hsbad : ¬ Integrable fun y => fderiv ℝ (fun y => ψ y + φ y) y (Breakdown.unitVector j) * q y := by
      intro hI
      apply hφbad
      have e : (fun y => fderiv ℝ φ y (Breakdown.unitVector j) * q y) = fun y =>
          fderiv ℝ (fun y => ψ y + φ y) y (Breakdown.unitVector j) * q y - fderiv ℝ ψ y (Breakdown.unitVector j) * q y := by
        funext y
        have hfun : (fun y => ψ y + φ y) = ψ + φ := rfl
        rw [hfun, fderiv_add ((hψ.1.differentiable (by simp)) y) ((hφ.1.differentiable (by simp)) y)]
        simp only [add_apply]
        ring
      rw [e]
      exact hI.sub hψi
    have h := hid _ hsum j
    rw [integral_undef hsbad] at h
    have e2 : (fun y => (ψ y + φ y) * inner ℝ (Q y) (Breakdown.unitVector j)) = fun y =>
        ψ y * inner ℝ (Q y) (Breakdown.unitVector j) + φ y * inner ℝ (Q y) (Breakdown.unitVector j) := by
      funext y; ring
    rw [e2, integral_add (hint ψ hψ) (hint φ hφ), hφ0] at h
    linarith
  · have h := hid ψ hψ j
    rw [integral_undef hψi] at h
    linarith

end

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal in
/-- For a second order field `(v, G, H)` (`IsSecondOrderField m v G H`) and each index `k`, the
column `y ↦ G y (unitVector k)` of the gradient is locally integrable on `ℝ³`, since it is in
`L²`. -/
theorem col_li {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H) (k : Fin 3) :
    LocallyIntegrable (fun y => G y (unitVector k)) volume :=
  (grad_col_memLp hs k).locallyIntegrable (by norm_num)

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal NNReal Convolution in
/-- Let `v` in `L⁶` on `ℝ³` have the weak gradient `G`, with `y ↦ entrySq (G y)` integrable and each
column of `G` almost everywhere strongly measurable. Then there is a sequence of smooth fields
`w n` in `L⁶`, with `y ↦ entrySq (fderiv ℝ (w n) y)` integrable of integral at most
`∫ y, entrySq (G y)`, and `w n y → v y` for almost every `y`. They are mollifications of `v`. -/
theorem smoothApprox (v : Breakdown.Space → Breakdown.Space) (G : Breakdown.Space → (Breakdown.Space →L[ℝ] Breakdown.Space))
    (h6 : MemLp v 6 volume) (hG : Integrable (fun y => SteadyCert.entrySq (G y)))
    (hGm : ∀ j : Fin 3, AEStronglyMeasurable (fun y => G y (unitVector j)) volume)
    (hw : IsWeakGradientOf v G) :
    ∃ w : ℕ → Breakdown.Space → Breakdown.Space, (∀ n, ContDiff ℝ ∞ (w n)) ∧ (∀ n, MemLp (w n) 6 volume) ∧
      (∀ n, Integrable (fun y => SteadyCert.entrySq (fderiv ℝ (w n) y))) ∧
      (∀ n, ∫ y, SteadyCert.entrySq (fderiv ℝ (w n) y) ≤ ∫ y, SteadyCert.entrySq (G y)) ∧
      ∀ᵐ y ∂volume, Tendsto (fun n => w n y) atTop (𝓝 (v y)) := by
  have hloc : LocallyIntegrable v volume := h6.locallyIntegrable (by norm_num)
  have hGc : ∀ j : Fin 3, Integrable (fun z => ‖G z (unitVector j)‖ ^ 2) := fun j =>
    hG.mono' ((hGm j).norm.pow 2) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [SteadyCert.entrySq]
      exact Finset.single_le_sum (f := fun i => ‖G z (unitVector i)‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ j))
  have h6' : MemLp v ((6 : ℕ) : ℝ≥0∞) volume := by exact_mod_cast h6
  have hI6 : Integrable (fun z => ‖v z‖ ^ 6) := h6'.integrable_norm_pow (by norm_num)
  let φ : ℕ → ContDiffBump (0 : Breakdown.Space) := fun n =>
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ (by positivity) this]
      linarith⟩
  have hρi : ∀ n, Integrable ((φ n).normed volume) := fun n => (φ n).integrable_normed
  have hwc : ∀ n, ContDiff ℝ ∞ ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) :=
    fun n => ((φ n).hasCompactSupport_normed).contDiff_convolution_left _ (φ n).contDiff_normed hloc
  have hEpt : ∀ n y, SteadyCert.entrySq (fderiv ℝ ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) y) ≤
      ∑ j : Fin 3, ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun z => ‖G z (unitVector j)‖ ^ 2) y := by
    intro n y
    simp only [SteadyCert.entrySq, conv_fderiv_apply (φ n) v G h6 hw y]
    exact Finset.sum_le_sum fun j _ =>
      normPow_convolution_le (φ n) _ 2 (by norm_num) (hGc j) y
  have hSi : ∀ n, Integrable (fun y => ∑ j : Fin 3, ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      fun z => ‖G z (unitVector j)‖ ^ 2) y) := fun n =>
    integrable_finsetSum _ fun j _ => (hρi n).integrable_convolution _ (hGc j)
  have hEc : ∀ n, Continuous (fun y =>
      SteadyCert.entrySq (fderiv ℝ ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) y)) := by
    intro n
    simp only [SteadyCert.entrySq]
    exact continuous_finsetSum _ fun i _ =>
      ((((hwc n).continuous_fderiv (by simp)).clm_apply continuous_const).norm).pow 2
  have hEi : ∀ n, Integrable (fun y =>
      SteadyCert.entrySq (fderiv ℝ ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) y)) := fun n =>
    (hSi n).mono' (hEc n).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
      exact hEpt n y)
  refine ⟨fun n => (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v, hwc, fun n => ?_,
    hEi, fun n => ?_, ?_⟩
  · have hm : AEStronglyMeasurable ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) volume :=
      (hwc n).continuous.aestronglyMeasurable
    have hi : Integrable (fun y => ‖((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) y‖ ^ 6) :=
      ((hρi n).integrable_convolution _ hI6).mono' (hm.norm.pow 6) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact normPow_convolution_le (φ n) v 6 (by norm_num) hI6 y)
    refine (integrable_norm_rpow_iff hm (by norm_num) (by norm_num)).1 ?_
    simpa using hi
  · refine (integral_mono (hEi n) (hSi n) (hEpt n)).trans_eq ?_
    rw [integral_finsetSum _ fun j _ => (hρi n).integrable_convolution _ (hGc j)]
    simp only [SteadyCert.entrySq]
    rw [integral_finsetSum _ fun j _ => hGc j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (hρi n) (hGc j)]
    simp [ContDiffBump.integral_normed]
  · refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := φ) (K := 2) ?_ ?_ hloc
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · refine Eventually.of_forall fun n => le_of_eq ?_
      show 1 / ((n : ℝ) + 1) = 2 * (1 / (2 * ((n : ℝ) + 1)))
      field_simp

open MeasureTheory Filter Topology Set Real in
open scoped ContDiff Convolution in
/-- If a field `G` of linear maps on `ℝ³` is almost everywhere strongly measurable and
`y ↦ entrySq (G y)` is integrable, then `G` is in `L²`, for the operator norm of linear maps.
At each point `‖G y‖ ^ 2 ≤ 3 * entrySq (G y)`. -/
theorem memLp_grad {G : Space → (Space →L[ℝ] Space)} (hG1 : AEStronglyMeasurable G volume)
    (hG2 : Integrable (fun y => entrySq (G y))) : MemLp G 2 volume :=
  (memLp_two_iff_integrable_sq_norm hG1).2 ((hG2.const_mul 3).mono'
      ((hG1.norm.aemeasurable.pow_const 2).aestronglyMeasurable) (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact norm_sq_le (G y)))

open MeasureTheory Filter Topology Set Real in
open scoped ContDiff ENNReal NNReal Convolution in
/-- Let `(v, G, H)` be a second order field (`IsSecondOrderField m v G H`), `χ` and `ψ` scalar test
functions, `g y = G y (unitVector b)`, `h y = H y (unitVector j) (unitVector b)` and `∂ⱼ` the
derivative along `unitVector j`. Then `∫ ∂ⱼψ • (χ • g) = -∫ ψ • (∂ⱼχ • g + χ • h)`. The weak
second derivative identity of `G` and `H` is applied to the test function `ψ * χ`. -/
theorem col_weak {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H)
    {χ : Space → ℝ} (hχ : SteadyCert.IsTestScalar χ) (b : Fin 3) (ψ : Space → ℝ) (hψ : SteadyCert.IsTestScalar ψ) (j : Fin 3) :
    ∫ y, (fderiv ℝ ψ y (Breakdown.unitVector j)) • (χ y • G y (Breakdown.unitVector b)) =
      -∫ y, ψ y • ((fderiv ℝ χ y (Breakdown.unitVector j)) • G y (Breakdown.unitVector b) + χ y • H y (Breakdown.unitVector j) (Breakdown.unitVector b)) := by
  have hw : LocallyIntegrable (fun y => G y (Breakdown.unitVector b)) volume :=
    (memLp_col hs.measurable_gradient hs.gradient_two b).locallyIntegrable (by norm_num)
  have hh : LocallyIntegrable (fun y => H y (Breakdown.unitVector j) (Breakdown.unitVector b)) volume :=
    (memLp_col2 hs.measurable_second hs.second_two j b).locallyIntegrable (by norm_num)
  have hpc : SteadyCert.IsTestScalar (fun y => ψ y * χ y) := ⟨hψ.1.mul hχ.1, hψ.2.mul_right⟩
  have hd : ∀ y, fderiv ℝ (fun y => ψ y * χ y) y (Breakdown.unitVector j) =
      ψ y * fderiv ℝ χ y (Breakdown.unitVector j) + χ y * fderiv ℝ ψ y (Breakdown.unitVector j) := by
    intro y
    show fderiv ℝ (ψ * χ) y (Breakdown.unitVector j) = _
    rw [fderiv_mul ((hψ.1.differentiable (by simp)) y) ((hχ.1.differentiable (by simp)) y)]
    simp
  have hws := hs.weak_second _ hpc b j
  have hcχ : Continuous (fun y => fderiv ℝ χ y (Breakdown.unitVector j)) :=
    (hχ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable (fun y => fderiv ℝ (fun y => ψ y * χ y) y (Breakdown.unitVector j) • G y (Breakdown.unitVector b)) :=
    hw.integrable_smul_left_of_hasCompactSupport
      ((hpc.1.continuous_fderiv (by simp)).clm_apply continuous_const) (hpc.2.fderiv_apply (𝕜 := ℝ) _)
  have i2 : Integrable (fun y => (ψ y * fderiv ℝ χ y (Breakdown.unitVector j)) • G y (Breakdown.unitVector b)) :=
    hw.integrable_smul_left_of_hasCompactSupport (hψ.1.continuous.mul hcχ) (hψ.2.mul_right)
  have i3 : Integrable (fun y => (ψ y * χ y) • H y (Breakdown.unitVector j) (Breakdown.unitVector b)) :=
    hh.integrable_smul_left_of_hasCompactSupport hpc.1.continuous hpc.2
  have e1 : ∀ y, (fderiv ℝ ψ y (Breakdown.unitVector j)) • (χ y • G y (Breakdown.unitVector b)) =
      fderiv ℝ (fun y => ψ y * χ y) y (Breakdown.unitVector j) • G y (Breakdown.unitVector b) -
        (ψ y * fderiv ℝ χ y (Breakdown.unitVector j)) • G y (Breakdown.unitVector b) := by
    intro y
    rw [hd, smul_smul, ← sub_smul]
    congr 1
    ring
  have e2 : ∀ y, ψ y • ((fderiv ℝ χ y (Breakdown.unitVector j)) • G y (Breakdown.unitVector b) + χ y • H y (Breakdown.unitVector j) (Breakdown.unitVector b)) =
      (ψ y * fderiv ℝ χ y (Breakdown.unitVector j)) • G y (Breakdown.unitVector b) + (ψ y * χ y) • H y (Breakdown.unitVector j) (Breakdown.unitVector b) := by
    intro y
    rw [smul_add, smul_smul, smul_smul]
  simp_rw [e1, e2]
  rw [integral_sub i1 i2, integral_add i2 i3, hws]
  abel

open MeasureTheory Real in
open scoped ContDiff ENNReal in
/-- For every continuous linear map `L` on `ℝ³`, `‖L‖ ^ 2 ≤ entrySq L`: the square of the operator
norm is at most the sum of the squared norms of the three columns `L (unitVector i)`. It is
the square of the bound `‖L‖ ≤ √(entrySq L)`. -/
theorem norm_sq_le_entrySq (L : Space →L[ℝ] Space) : ‖L‖ ^ 2 ≤ entrySq L :=
  (pow_le_pow_left₀ (norm_nonneg _) (opNorm_le_sqrt_entrySq L) 2).trans
    (Real.sq_sqrt (by unfold entrySq; positivity)).le

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- For data `d` with `IsFracCert α d`, fields `G`, `H` and multipliers `κ`: if `d.size G H κ ≤ R`,
then `d.multiplierScale * |κ i| ≤ R` for each index `i`. The square of the left side is at most
`d.size G H κ ^ 2`, because the energy and the other terms `κ j ^ 2` are nonnegative. -/
theorem coord_bound {k N : ℕ} (d : FracCertData k N) {α : ℝ} (hd : IsFracCert α d)
    (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (κ : Fin k → ℝ)
    {R : ℝ} (hR : d.size G H κ ≤ R) (i : Fin k) : d.multiplierScale * |κ i| ≤ R := by
  have hμ := hd.multiplierScale_pos
  have h0 : 0 ≤ d.size G H κ := Real.sqrt_nonneg _
  have h1 : (d.multiplierScale * |κ i|) ^ 2 ≤ d.size G H κ ^ 2 := by
    rw [size_sq d hd, mul_pow, sq_abs]
    have : κ i ^ 2 ≤ ∑ j, κ j ^ 2 :=
      Finset.single_le_sum (f := fun j => κ j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [energy_nonneg' d hd G H, sq_nonneg d.multiplierScale]
  exact ((pow_le_pow_iff_left₀ (mul_nonneg hμ.le (abs_nonneg _)) h0 two_ne_zero).1 h1).trans hR

end Breakdown.SteadyCert

/-! ### Lemmas shared by several modules -/

namespace Breakdown.SteadyCert

section

open MeasureTheory

/-- The mirror map commutes with multiplication by a real number: `mirror (r • a) = r • mirror a`.
-/
theorem mirror_smul (r : ℝ) (a : Space) : mirror (r • a) = r • mirror a := by
  ext i
  fin_cases i <;> simp [mirror]

/-- The turn of order `m` commutes with multiplication by a real number:
`turnStep m (r • a) = r • turnStep m a`. -/
theorem turnStep_smul (m : ℕ) (r : ℝ) (a : Space) : turnStep m (r • a) = r • turnStep m a := by
  ext i
  fin_cases i <;> simp [turnStep] <;> ring

end

open MeasureTheory in
open scoped ContDiff in
/-- A test vector field (`IsTestVectorField φ`) is in `L²(ℝ³)`. -/
theorem testVectorField_memLp {φ : Space → Space} (hφ : IsTestVectorField φ) : MemLp φ 2 volume :=
  hφ.1.continuous.memLp_of_hasCompactSupport hφ.2

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- For a test scalar `φ` (`IsTestScalar φ`) and an index `j`, the partial derivative
`y ↦ fderiv ℝ φ y (unitVector j)` is continuous and has compact support. -/
theorem testScalar_deriv {φ : Space → ℝ} (hφ : IsTestScalar φ) (j : Fin 3) :
    Continuous (fun y => fderiv ℝ φ y (unitVector j)) ∧ HasCompactSupport (fun y => fderiv ℝ φ y (unitVector j)) := by
  refine ⟨(hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const, ?_⟩
  exact (hφ.2.fderiv (𝕜 := ℝ)).comp_left (g := fun T : Space →L[ℝ] ℝ => T (unitVector j)) (by simp)

end Breakdown.SteadyCert
