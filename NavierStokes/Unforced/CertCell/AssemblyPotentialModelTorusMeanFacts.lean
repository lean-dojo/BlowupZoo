/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialModelTorusMean
import PDE.Analysis.MeasureTheory.IntervalIntegral

/-!
# The facts on means over time and angle

The mean over a period of time and over the angle is additive, its real part is monotone, and the
phases are orthonormal for it. We prove these facts and the product formula for wave sums, and
`Breakdown.CertCell.Assembly.Internal.torusFacts` collects them: the proposition `TorusFacts` holds.
`NavierStokes.Unforced.CertCell.AssemblyPotentialLink` passes it to the model stage, and
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestTorus` uses the single lemmas.

## Motivation

The model stage, the sharp stage and the row expansion use the mean over a period of time
and over the angle as a tool: it is linear, monotone, and the phases are orthonormal for
it. This module proves these facts and collects them in the structure `TorusFacts`. It
serves the cell layer (question `unforced`), in the potential stage of the assembly and in
the row expansion.

## The idea

For an integrable function the iterated integral over time and angle is the integral over
the box, so the mean is linear and its real part is monotone. A bounded measurable function
on the box is integrable. The integral of `e^{i a x}` over an interval whose length is a
multiple of the period is zero for `a ≠ 0`, so the mean of the phase of a harmonic `β` is
one for `β = 0` and zero otherwise. The conjugate of a label phase is the phase of minus its
harmonic, and for `m ≥ 1` the harmonic of a label vanishes only for the zero label. For the
product formula, the form at two wave sums is expanded into a double sum over the labels,
in which the phases combine to `conj(labelPhase (ι - ι'))`; the mean of each term is a form
with a coefficient of the matrix function.

## Main results

* **all** `Breakdown.CertCell.Assembly.Internal.torusFacts`: the proposition `TorusFacts`
  holds.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.TorusMean.torusMean_product`: for a matrix
  function with integrable entries, the mean of the form at the wave sums of `X` over `S`
  and of `Y` over `T` is the double sum of the forms of `torusCoef m M (ι - ι')` at `X ι`,
  `Y ι'`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.TorusMean.torusMean_phase`,
  `Breakdown.CertCell.Assembly.Internal.TorusMean.torusMean_label`: the mean of `phase β` is
  one if `β = 0` and zero otherwise; for `m ≥ 1` the mean of `conj(labelPhase m α)` is one
  if `α = 0` and zero otherwise.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.TorusMean.torusMean_add`,
  `Breakdown.CertCell.Assembly.Internal.TorusMean.torusMean_sum`,
  `Breakdown.CertCell.Assembly.Internal.torusMean_const_mul` (in
  `NavierStokes.Unforced.CertCell.AssemblyPotentialModelTorusMean`): the mean is additive on
  integrable functions, for two functions and for finite sums, and homogeneous.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.TorusMean.torusMean_re_mono`: if
  `Re f ≤ Re g` at all `0 < τ ≤ 1`, `0 < φ ≤ 2π` and both are integrable, then
  `Re (torusMean f) ≤ Re (torusMean g)`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.TorusMean.bounded_integrable`: a
  measurable function that is bounded on `0 < τ ≤ 1`, `0 < φ ≤ 2π` is integrable on the torus.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.TorusMean.conj_labelPhase_sub`:
  `conj(labelPhase (ι - ι')) = conj(labelPhase ι) * labelPhase ι'`.

There are 12 further lemmas: the mean as an integral over the box, integrals of exponentials
over an interval, the conjugate of a label phase, the expansion of the form at two wave
sums, and closure of integrability under sums and under multiplication by a phase.

## Relations

The definitions and the seven propositions are in
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelTorusMean`.
`NavierStokes.Unforced.CertCell.AssemblyPotentialLink` passes
`Breakdown.CertCell.Assembly.Internal.torusFacts` to the model stage. The single lemmas are
used by `NavierStokes.Unforced.CertCell.AssemblyPotentialSharpSymbol` and by the row
expansion (`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestTorus`,
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestError`,
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestDeact`).

## What stays open

Nothing: these are lemmas of integration, proved as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

open Bridge.Internal.MeanStretch Coercive.Internal.ModeRotation

namespace TorusMean

theorem torusMean_eq_box (f : ℝ → ℝ → ℂ) (hf : IsTorusIntegrable f) :
    torusMean f = (1 / (2 * Real.pi) : ℂ) * ∫ z, f z.1 z.2 ∂boxMeasure := by
  unfold torusMean
  rw [iter_eq_prod f hf]

theorem torusMean_add (f g : ℝ → ℝ → ℂ) (hf : IsTorusIntegrable f) (hg : IsTorusIntegrable g) :
    torusMean (fun τ φ => f τ φ + g τ φ) = torusMean f + torusMean g := by
  rw [torusMean_eq_box _ (torusIntegrable_add hf hg), torusMean_eq_box f hf, torusMean_eq_box g hg,
    integral_add hf hg, mul_add]

theorem torusMean_sum {κ : Type*} (S : Finset κ) (f : κ → ℝ → ℝ → ℂ)
    (hf : ∀ s ∈ S, IsTorusIntegrable (f s)) :
    torusMean (fun τ φ => ∑ s ∈ S, f s τ φ) = ∑ s ∈ S, torusMean (f s) := by
  rw [torusMean_eq_box _ (isTorusIntegrable_sum S f hf), integral_finsetSum S hf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs => (torusMean_eq_box (f s) (hf s hs)).symm

theorem re_torusMean (f : ℝ → ℝ → ℂ) (hf : IsTorusIntegrable f) :
    (torusMean f).re = (1 / (2 * Real.pi)) * ∫ z, (f z.1 z.2).re ∂boxMeasure := by
  rw [torusMean_eq_box f hf]
  have hc : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.re_ofReal_mul]
  congr 1
  exact (integral_re hf).symm

/-- If `Re f ≤ Re g` at all `0 < τ ≤ 1`, `0 < φ ≤ 2π` and both are integrable, then
`Re (torusMean f) ≤ Re (torusMean g)`. -/
theorem torusMean_re_mono (f g : ℝ → ℝ → ℂ) (hf : IsTorusIntegrable f) (hg : IsTorusIntegrable g)
    (hfg : ∀ τ φ : ℝ, 0 < τ → τ ≤ 1 → 0 < φ → φ ≤ 2 * Real.pi → (f τ φ).re ≤ (g τ φ).re) :
    (torusMean f).re ≤ (torusMean g).re := by
  rw [re_torusMean f hf, re_torusMean g hg]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono_ae hf.re hg.re ?_
  filter_upwards [Coercive.Internal.ModeRotation.ae_box] with z hz
  exact hfg z.1 z.2 hz.1.1 hz.1.2 hz.2.1 hz.2.2

/-- A measurable function that is bounded on `0 < τ ≤ 1`, `0 < φ ≤ 2π` is integrable on the torus.
-/
theorem bounded_integrable (f : ℝ → ℝ → ℂ)
    (hm : AEStronglyMeasurable (fun z : ℝ × ℝ => f z.1 z.2) boxMeasure)
    (hb : ∃ C : ℝ, ∀ τ φ : ℝ, 0 < τ → τ ≤ 1 → 0 < φ → φ ≤ 2 * Real.pi → ‖f τ φ‖ ≤ C) :
    IsTorusIntegrable f := by
  obtain ⟨C, hC⟩ := hb
  refine (integrable_const C).mono' hm ?_
  filter_upwards [Coercive.Internal.ModeRotation.ae_box] with z hz
  exact hC z.1 z.2 hz.1.1 hz.1.2 hz.2.1 hz.2.2

theorem inner_phase (β : ℤ × ℤ) (τ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), phase β τ φ
      = Complex.exp (((2 * Real.pi * (β.1 : ℝ) * τ : ℝ) : ℂ) * Complex.I)
        * (if β.2 = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) := by
  have hfun : (fun φ => phase β τ φ) = fun φ =>
      Complex.exp (((2 * Real.pi * (β.1 : ℝ) * τ : ℝ) : ℂ) * Complex.I)
        * Complex.exp ((((β.2 : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by
    funext φ
    unfold phase waveArg
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfun, intervalIntegral.integral_const_mul]
  congr 1
  split_ifs with h
  · rw [h, Int.cast_zero]
    exact integral_exp_zero_mul_I _
  · refine integral_exp_mul_I_eq_zero _ _ β.2 (Int.cast_ne_zero.mpr h) ?_
    ring

theorem torusMean_phase (β : ℤ × ℤ) :
    torusMean (fun τ φ => phase β τ φ) = if β = 0 then 1 else 0 := by
  unfold torusMean
  simp only [inner_phase, intervalIntegral.integral_mul_const]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  by_cases h1 : β.1 = 0
  · by_cases h2 : β.2 = 0
    · have hβ : β = 0 := Prod.ext h1 h2
      rw [ite_eq_left h2, ite_eq_left hβ, h1, Int.cast_zero]
      have h0 := integral_exp_zero_mul_I 1
      simp only [mul_zero, zero_mul] at h0 ⊢
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
        sub_zero, one_smul, one_mul]
      push_cast
      field_simp
    · have hβ : β ≠ 0 := fun h => h2 (by rw [h]; rfl)
      rw [ite_eq_right h2, ite_eq_right hβ]
      simp
  · have hβ : β ≠ 0 := fun h => h1 (by rw [h]; rfl)
    rw [ite_eq_right hβ]
    have hz : ∫ τ in (0 : ℝ)..1, Complex.exp (((2 * Real.pi * (β.1 : ℝ) * τ : ℝ) : ℂ) * Complex.I) = 0 := by
      have := integral_exp_mul_I_eq_zero (2 * Real.pi * (β.1 : ℝ)) 1 β.1
        (mul_ne_zero hpi (Int.cast_ne_zero.mpr h1)) (by ring)
      exact this
    rw [hz]
    simp

theorem conj_labelPhase (m : ℕ) (α : ℤ × ℤ) (τ φ : ℝ) :
    (starRingEnd ℂ) (labelPhase m α τ φ) = phase (-(labelHarmonic m α)) τ φ := by
  unfold labelPhase phase waveArg labelHarmonic
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  push_cast
  ring

/-- `conj(labelPhase (ι - ι')) = conj(labelPhase ι) * labelPhase ι'`. -/
theorem conj_labelPhase_sub (m : ℕ) (ι ι' : ℤ × ℤ) (τ φ : ℝ) :
    (starRingEnd ℂ) (labelPhase m (ι - ι') τ φ)
      = (starRingEnd ℂ) (labelPhase m ι τ φ) * labelPhase m ι' τ φ := by
  unfold labelPhase labelTime labelAzimuth
  rw [← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

theorem labelHarmonic_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) (α : ℤ × ℤ) :
    labelHarmonic m α = 0 ↔ α = 0 := by
  constructor
  · intro h
    have h1 : labelTime α = 0 := congrArg Prod.fst h
    have h2 : labelAzimuth m α = 0 := congrArg Prod.snd h
    unfold labelTime at h1
    unfold labelAzimuth at h2
    have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have ha : α.1 = 0 := (mul_eq_zero.mp h2).resolve_right hm'
    exact Prod.ext ha (by simp only [Prod.snd_zero]; omega)
  · intro h
    subst h
    simp [labelHarmonic, labelTime, labelAzimuth]

theorem torusMean_label (m : ℕ) (hm : 1 ≤ m) (α : ℤ × ℤ) :
    torusMean (fun τ φ => (starRingEnd ℂ) (labelPhase m α τ φ)) = if α = 0 then 1 else 0 := by
  simp only [conj_labelPhase]
  rw [torusMean_phase]
  simp only [neg_eq_zero, labelHarmonic_eq_zero_iff hm]

theorem isTorusIntegrable_conj_label_mul (m : ℕ) (α : ℤ × ℤ) {g : ℝ → ℝ → ℂ} (hg : IsTorusIntegrable g) :
    IsTorusIntegrable (fun τ φ => (starRingEnd ℂ) (labelPhase m α τ φ) * g τ φ) := by
  unfold IsTorusIntegrable at hg ⊢
  have hcont : Continuous (fun z : ℝ × ℝ => (starRingEnd ℂ) (labelPhase m α z.1 z.2)) := by
    unfold labelPhase
    fun_prop
  refine hg.norm.mono' (hcont.aestronglyMeasurable.mul hg.1) (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_mul, Complex.norm_conj]
  unfold labelPhase
  rw [Complex.norm_exp_ofReal_mul_I, one_mul]

theorem pairSesq_waveSum (m : ℕ) (A : Matrix (Fin 12) (Fin 12) ℂ) (S T : Finset (ℤ × ℤ))
    (X Y : ℤ × ℤ → Fin 12 → ℂ) (τ φ : ℝ) :
    CellCert.CellEnergy.matrixSesq A (waveSum m S X τ φ) (waveSum m T Y τ φ)
      = ∑ ι ∈ S, ∑ ι' ∈ T, ∑ i, ∑ j, (starRingEnd ℂ) (X ι i) * Y ι' j
          * ((starRingEnd ℂ) (labelPhase m (ι - ι') τ φ) * A i j) := by
  have e1 : CellCert.CellEnergy.matrixSesq A (waveSum m S X τ φ) (waveSum m T Y τ φ)
      = ∑ i, ∑ j, ∑ ι ∈ S, ∑ ι' ∈ T, (starRingEnd ℂ) (X ι i) * Y ι' j
          * ((starRingEnd ℂ) (labelPhase m (ι - ι') τ φ) * A i j) := by
    unfold CellCert.CellEnergy.matrixSesq waveSum
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ι' _ => ?_
    rw [conj_labelPhase_sub, map_mul]
    ring
  rw [e1]
  calc (∑ i, ∑ j, ∑ ι ∈ S, ∑ ι' ∈ T, (starRingEnd ℂ) (X ι i) * Y ι' j
          * ((starRingEnd ℂ) (labelPhase m (ι - ι') τ φ) * A i j))
      = ∑ i, ∑ ι ∈ S, ∑ j, ∑ ι' ∈ T, (starRingEnd ℂ) (X ι i) * Y ι' j
          * ((starRingEnd ℂ) (labelPhase m (ι - ι') τ φ) * A i j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ ι ∈ S, ∑ i, ∑ j, ∑ ι' ∈ T, (starRingEnd ℂ) (X ι i) * Y ι' j
          * ((starRingEnd ℂ) (labelPhase m (ι - ι') τ φ) * A i j) := Finset.sum_comm
    _ = ∑ ι ∈ S, ∑ i, ∑ ι' ∈ T, ∑ j, (starRingEnd ℂ) (X ι i) * Y ι' j
          * ((starRingEnd ℂ) (labelPhase m (ι - ι') τ φ) * A i j) :=
        Finset.sum_congr rfl fun ι _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ ι ∈ S, ∑ ι' ∈ T, ∑ i, ∑ j, (starRingEnd ℂ) (X ι i) * Y ι' j
          * ((starRingEnd ℂ) (labelPhase m (ι - ι') τ φ) * A i j) :=
        Finset.sum_congr rfl fun ι _ => Finset.sum_comm

/-- For a matrix function `M` with integrable entries, the torus mean of the form of `M` at two wave
sums is a double sum of forms of the coefficients of `M`. In symbols, `torusMean (fun τ φ =>
matrixSesq (M τ φ) (waveSum m S X τ φ) (waveSum m T Y τ φ)) = ∑ ι ∈ S, ∑ ι' ∈ T, matrixSesq
(torusCoef m M (ι - ι')) (X ι) (Y ι')`. -/
theorem torusMean_product (m : ℕ) (M : ℝ → ℝ → Matrix (Fin 12) (Fin 12) ℂ) (S T : Finset (ℤ × ℤ))
    (X Y : ℤ × ℤ → Fin 12 → ℂ) (hM : ∀ i j, IsTorusIntegrable (fun τ φ => M τ φ i j)) :
    torusMean (fun τ φ => CellCert.CellEnergy.matrixSesq (M τ φ) (waveSum m S X τ φ) (waveSum m T Y τ φ))
      = ∑ ι ∈ S, ∑ ι' ∈ T, CellCert.CellEnergy.matrixSesq (torusCoef m M (ι - ι')) (X ι) (Y ι') := by
  simp only [pairSesq_waveSum]
  have hterm : ∀ ι ι' : ℤ × ℤ, ∀ i j : Fin 12, IsTorusIntegrable (fun τ φ =>
      (starRingEnd ℂ) (X ι i) * Y ι' j * ((starRingEnd ℂ) (labelPhase m (ι - ι') τ φ) * M τ φ i j)) :=
    fun ι ι' i j => (isTorusIntegrable_conj_label_mul m (ι - ι') (hM i j)).const_mul _
  have hj : ∀ ι ι' : ℤ × ℤ, ∀ i : Fin 12, IsTorusIntegrable (fun τ φ => ∑ j, (starRingEnd ℂ) (X ι i) * Y ι' j
      * ((starRingEnd ℂ) (labelPhase m (ι - ι') τ φ) * M τ φ i j)) :=
    fun ι ι' i => isTorusIntegrable_sum _ _ fun j _ => hterm ι ι' i j
  have hi : ∀ ι ι' : ℤ × ℤ, IsTorusIntegrable (fun τ φ => ∑ i, ∑ j, (starRingEnd ℂ) (X ι i) * Y ι' j
      * ((starRingEnd ℂ) (labelPhase m (ι - ι') τ φ) * M τ φ i j)) :=
    fun ι ι' => isTorusIntegrable_sum _ _ fun i _ => hj ι ι' i
  have hι' : ∀ ι : ℤ × ℤ, IsTorusIntegrable (fun τ φ => ∑ ι' ∈ T, ∑ i, ∑ j, (starRingEnd ℂ) (X ι i) * Y ι' j
      * ((starRingEnd ℂ) (labelPhase m (ι - ι') τ φ) * M τ φ i j)) :=
    fun ι => isTorusIntegrable_sum _ _ fun ι' _ => hi ι ι'
  rw [torusMean_sum S _ fun ι _ => hι' ι]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [torusMean_sum T _ fun ι' _ => hi ι ι']
  refine Finset.sum_congr rfl fun ι' _ => ?_
  rw [torusMean_sum Finset.univ _ fun i _ => hj ι ι' i]
  unfold CellCert.CellEnergy.matrixSesq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [torusMean_sum Finset.univ _ fun j _ => hterm ι ι' i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [torusMean_const_mul]
  unfold torusCoef
  ring

end TorusMean

/-- The proposition `TorusFacts` holds: the seven facts about the mean `torusMean` over time and
angle. They are additivity for two functions and for finite sums, monotonicity of the real part,
integrability of bounded measurable functions, the mean of a phase (one at the zero harmonic or
label, zero otherwise), and the product formula for two wave sums. -/
theorem torusFacts : TorusFacts where
  add := TorusMean.torusMean_add
  sum := fun S f hf => TorusMean.torusMean_sum S f hf
  re_mono := TorusMean.torusMean_re_mono
  bounded := TorusMean.bounded_integrable
  harmonic_mean := TorusMean.torusMean_phase
  label_mean := TorusMean.torusMean_label
  product := TorusMean.torusMean_product

end Internal

end Assembly

end CertCell

end Breakdown
