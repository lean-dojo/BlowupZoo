/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RightMoments
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import CAS.CEGA
public meta import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RightMoments
public meta import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Explicit signed Gram integrals on both endpoint collars

The origin collar is `[0,1/50]`, and the right collar is `[7999/800,10]`.
The rational intervals below include every profile, normalization, and reserve
transfer error. Their soundness is pointwise on the punctured collars, followed
by a Lebesgue integral comparison. No unspecified endpoint cutoff or
global reserve-positivity hypothesis is used.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory CAS.Continuum RationalInterval
open DeGregorio.Profiles
open _root_.DeGregorio.LinearStability VelocityMoments

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration

open ReserveCells

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "R₀" => interactionReserve 10 c₀ c₀ u₀ (deriv u₀) (deriv f₀)
  originCutoff rightCutoff φ (deriv φ)
local notation "n₀" => numerators 10 (deriv f₀) originCutoff rightCutoff φ
local notation "C" => RationalInterval.const

/-- The signed entry of the six-vector canonical Gram density. -/
def gramDensity (i j : Fin 3 × Bool) (x : ℝ) : ℝ :=
  n₀ i x * n₀ j x / (R₀ x * φ x)

/-- Squaring a diagonal moment retains its nonnegativity. -/
def gramProductBox (M : Fin 3 × Bool → RationalInterval) (i j : Fin 3 × Bool) :
    RationalInterval :=
  if i = j then (M i).powNat 2 else (M i).mul (M j)

/-- Signed pointwise entry bounds on the full origin collar. -/
def originDensityBox (i j : Fin 3 × Bool) : RationalInterval :=
  divPositiveOrZero (gramProductBox originMomentBox i j)
    (Origin.reserve.mul Origin.scaledWeight)

/-- Signed pointwise entry bounds on the final panel. -/
def rightDensityBox (i j : Fin 3 × Bool) : RationalInterval :=
  divPositiveOrZero (gramProductBox rightMomentBox i j)
    ((Right.reserve 63).mul (Right.scaledWeight 63))

/-- Explicit signed integral bounds over `[0,1/50]`. -/
def originIntegralBox (i j : Fin 3 × Bool) : RationalInterval :=
  (C (1 / 50)).mul (originDensityBox i j)

/-- Explicit signed integral bounds over `[7999/800,10]`. -/
def rightIntegralBox (i j : Fin 3 × Bool) : RationalInterval :=
  (C (1 / 800)).mul (rightDensityBox i j)

private theorem gramProductBox_sound
    {M : Fin 3 × Bool → RationalInterval} {n : Fin 3 × Bool → ℝ}
    (hn : ∀ i, (M i).MemReal (n i)) (i j : Fin 3 × Bool) :
    (gramProductBox M i j).MemReal (n i * n j) := by
  by_cases h : i = j
  · subst j
    simpa only [gramProductBox, ↓reduceIte, pow_two] using powNat_sound (hn i) 2
  · simpa only [gramProductBox, h, ↓reduceIte] using mul_sound (hn i) (hn j)

private theorem origin_reserve_mem {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    Origin.reserve.MemReal (R₀ x) := by
  have h := sub_sound
    (sub_sound (neg_sound (Origin.damping_sound hx)) (Origin.interaction_sound hx))
    (memReal_const (3 / 10))
  change Origin.reserve.MemReal _ at h
  simpa only [interactionReserve, Rat.cast_div, Rat.cast_ofNat] using h

/-- The origin density enclosure applies on a fixed, nonzero-width collar. -/
private theorem originDensityBox_sound {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50))
    (i j : Fin 3 × Bool) : (originDensityBox i j).MemReal (gramDensity i j x) := by
  have h := divPositiveOrZero_sound
    (by cega [fast] : 0 < (Origin.reserve.mul Origin.scaledWeight).lo)
    (gramProductBox_sound (originMomentBox_sound hx) i j)
    (mul_sound (origin_reserve_mem hx) (Origin.scaledWeight_sound hx))
  change (originDensityBox i j).MemReal _ at h
  convert h using 1
  unfold gramDensity
  generalize n₀ i x = a, n₀ j x = b, R₀ x = r, φ x = w
  cas using hx.1.ne'

/-- The last-panel enclosure retains each entry's sign and moment size. -/
private theorem rightDensityBox_sound {x : ℝ} (hx : x ∈ Ico (7999 / 800 : ℝ) 10)
    (i j : Fin 3 × Bool) : (rightDensityBox i j).MemReal (gramDensity i j x) := by
  have hc := (rightCoordinateBox_sound hx).2
  have h := divPositiveOrZero_sound
    (by cega [fast] : 0 < ((Right.reserve 63).mul (Right.scaledWeight 63)).lo)
    (gramProductBox_sound (rightMomentBox_sound hx) i j)
    (mul_sound (Right.reserve_mem 63 hc hx.2) (Right.scaledWeight_mem 63 hc hx.2))
  change (rightDensityBox i j).MemReal _ at h
  convert h using 1
  unfold gramDensity
  generalize n₀ i x = a, n₀ j x = b, R₀ x = r, φ x = w
  cas using (sub_pos.mpr hx.2).ne'

/-- Totalized endpoint values do not obstruct measurability of the density. -/
private theorem measurable_gramDensity (i j : Fin 3 × Bool) : Measurable (gramDensity i j) := by
  have hf : Measurable f₀ :=
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.measurable
  have hu : Measurable u₀ := (contDiff_one_interpolatedVelocity exactSlopes).continuous.measurable
  have hp := measurable_deriv f₀
  have hv := measurable_deriv u₀
  have ho := (contDiff_originCutoff (n := 0)).continuous.measurable
  have hr := (contDiff_rightCutoff (n := 0)).continuous.measurable
  have hw : Measurable φ := measurable_energyWeight ho hr hf hp
  have hw' := measurable_deriv φ
  have hn (k : Fin 3 × Bool) : Measurable (n₀ k) := by
    rcases k with ⟨k, b⟩
    cases b <;> fin_cases k
    · change Measurable g0
      unfold g0
      fun_prop
    · change Measurable (gc 10)
      unfold gc
      fun_prop
    · change Measurable (gL 10)
      unfold gL
      fun_prop
    · change Measurable (g1 (deriv f₀) originCutoff φ)
      unfold g1 g0
      fun_prop
    · change Measurable (g2 10 (deriv f₀) originCutoff rightCutoff φ)
      unfold g2 gL gc
      fun_prop
    · change Measurable (g3 10 (deriv f₀) rightCutoff φ)
      unfold g3 gL gc
      fun_prop
  have hR : Measurable R₀ := by
    unfold interactionReserve dampingCoefficient transportWeightDerivative
      transportProfile interiorInteractionCoefficient
    fun_prop
  exact ((hn i).mul (hn j)).div (hR.mul hw)

private theorem integrableOn_of_interval {f : ℝ → ℝ} {a b : ℝ} {I : RationalInterval}
    (hm : Measurable f) (hI : ∀ x ∈ Ioo a b, I.MemReal (f x)) :
    IntegrableOn f (Ioo a b) := by
  apply (integrable_const (|(I.lo : ℝ)| + |(I.hi : ℝ)|)).mono'
    hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  have h := hI x hx
  constructor
  · linarith [neg_abs_le (I.lo : ℝ), abs_nonneg (I.hi : ℝ), h.1]
  · linarith [le_abs_self (I.hi : ℝ), abs_nonneg (I.lo : ℝ), h.2]

private theorem integral_mem_interval {f : ℝ → ℝ} {a b : ℝ}
    {I : RationalInterval} (hab : a ≤ b) (hm : Measurable f)
    (hI : ∀ x ∈ Ioo a b, I.MemReal (f x)) :
    (b - a) * (I.lo : ℝ) ≤ ∫ x in Ioo a b, f x ∧
      ∫ x in Ioo a b, f x ≤ (b - a) * (I.hi : ℝ) := by
  have hi := integrableOn_of_interval hm hI
  constructor
  · have h := integral_mono_ae (integrable_const (I.lo : ℝ)) hi
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact (hI x hx).1)
    simpa only [setIntegral_const, Real.volume_real_Ioo_of_le hab, smul_eq_mul] using h
  · have h := integral_mono_ae hi (integrable_const (I.hi : ℝ))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact (hI x hx).2)
    simpa only [setIntegral_const, Real.volume_real_Ioo_of_le hab, smul_eq_mul] using h

/-- Signed integral enclosure on the explicit origin collar, including its endpoints. -/
theorem originIntegralBox_sound (i j : Fin 3 × Bool) :
    (originIntegralBox i j).MemReal (∫ x in Icc (0 : ℝ) (1 / 50), gramDensity i j x) := by
  have h := integral_mem_interval (by norm_num : (0 : ℝ) ≤ 1 / 50)
    (measurable_gramDensity i j) (fun _ hx ↦ originDensityBox_sound ⟨hx.1, hx.2.le⟩ i j)
  rw [integral_Icc_eq_integral_Ioo]
  have hm : (originDensityBox i j).MemReal
      ((∫ x in Ioo (0 : ℝ) (1 / 50), gramDensity i j x) / (1 / 50)) := by
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 50)).mpr
      nlinarith [h.1]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 50)).mpr
      nlinarith [h.2]
  have hb := mul_sound (memReal_const (1 / 50)) hm
  change (originIntegralBox i j).MemReal _ at hb
  convert hb using 1
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  ring

/-- Signed integral enclosure on the full last paper panel, with no unspecified cutoff. -/
theorem rightIntegralBox_sound (i j : Fin 3 × Bool) :
    (rightIntegralBox i j).MemReal (∫ x in Icc (7999 / 800 : ℝ) 10, gramDensity i j x) := by
  have h := integral_mem_interval (by norm_num : (7999 / 800 : ℝ) ≤ 10)
    (measurable_gramDensity i j) (fun _ hx ↦ rightDensityBox_sound ⟨hx.1.le, hx.2⟩ i j)
  rw [integral_Icc_eq_integral_Ioo]
  have hm : (rightDensityBox i j).MemReal
      ((∫ x in Ioo (7999 / 800 : ℝ) 10, gramDensity i j x) / (1 / 800)) := by
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 800)).mpr
      nlinarith [h.1]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 800)).mpr
      nlinarith [h.2]
  have hb := mul_sound (memReal_const (1 / 800)) hm
  change (rightIntegralBox i j).MemReal _ at hb
  convert hb using 1
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  ring

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration
