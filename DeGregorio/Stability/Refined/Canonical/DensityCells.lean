/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.DensityAlgebra
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Inputs

/-!
# Continuum cell enclosures for the refined derivative density

The profile jets and velocity cells are already certified for the canonical
spline. The S₁ calculation uses only their first jets, so its enclosure holds
at spline knots as well as in the open panels. Positive denominator checks
make the finite evaluation fail closed.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles Certificates.Residual Set CAS.Continuum RationalInterval
open Nonlocal.Canonical.ReserveCells
open Profiles.NonlinearWeightBounds _root_.DeGregorio.LinearStability

local notation "C" => RationalInterval.const

/-- The normalized S₁ density evaluated with canonical first-jet enclosures. -/
def derivativeDensityRange (s : Inputs) : RationalInterval :=
  let transport := (s.c.mul s.x).add s.u
  let reaction := (C (1 / 2)).mul (s.c.add s.v)
  let profileTerm := (C (1 / 2)).mul (divPositiveOrZero (transport.mul s.p) s.f.neg)
  let originTerm := (C (1 / 2)).mul (divPositiveOrZero transport s.x)
  let supportTerm := divPositiveOrZero (transport.mul s.x) s.gap
  let hardyTerm := divPositiveOrZero ((C (1000 / 9)).mul s.f.neg) (s.x.mul s.gap)
  (((reaction.add profileTerm).sub originTerm).sub supportTerm).add (C (1 / 60)) |>.add
    hardyTerm

/-- Denominator checks and the target bound for one closed canonical cell. -/
def DerivativeDensityCellCheck (i : Fin 8000) : Prop :=
  let s := inputs i
  0 < s.x.lo ∧ 0 < s.f.neg.lo ∧ 0 < s.gap.lo ∧
    0 < (s.x.mul s.gap).lo ∧ (derivativeDensityRange s).hi ≤ -1 / 4

instance (i : Fin 8000) : Decidable (DerivativeDensityCellCheck i) := by
  unfold DerivativeDensityCellCheck
  infer_instance

noncomputable section

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "D₂" => derivativeDampingCoefficient c₀ u₀ (deriv u₀) ψ (deriv ψ)

/-- A successful finite check bounds the density throughout its closed cell. -/
theorem derivativeDensity_le_of_cell_check (i : Fin 8000)
    (hi : i.val < 7999) (hcheck : DerivativeDensityCellCheck i)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10)
    (hcell : (referencePanelCell i).MemReal x) :
    Refined.derivativeDensity D₂ ψ x ≤ -(1 / 4 : ℝ) * ψ x := by
  obtain ⟨hxpos, hfpos, hgpos, hxgpos, hbound⟩ := hcheck
  obtain ⟨hf, hp, -⟩ := inputs_jets_sound i hx hcell
  have hu := Nonlocal.Canonical.Convolution.velocityCell_sound i hi hcell
  have hv := Nonlocal.Canonical.Convolution.firstCell_sound i hi hcell
  have hT := add_sound (mul_sound normalization_sound hcell) hu
  have hgap := sub_sound (memReal_const 100) (powNat_sound hcell 2)
  have h := add_sound (add_sound
    (sub_sound (sub_sound (add_sound
      (mul_sound (memReal_const (1 / 2)) (add_sound normalization_sound hv))
      (mul_sound (memReal_const (1 / 2))
        (divPositiveOrZero_sound hfpos (mul_sound hT hp) (neg_sound hf))))
      (mul_sound (memReal_const (1 / 2)) (divPositiveOrZero_sound hxpos hT hcell)))
      (divPositiveOrZero_sound hgpos (mul_sound hT hcell) hgap))
    (memReal_const (1 / 60)))
    (divPositiveOrZero_sound hxgpos (mul_sound (memReal_const (1000 / 9)) (neg_sound hf))
      (mul_sound hcell hgap))
  have hmem : (derivativeDensityRange (inputs i)).MemReal
      (Refined.derivativeDensity D₂ ψ x / ψ x) := by
    change (derivativeDensityRange (inputs i)).MemReal _ at h
    refine (congrArg (derivativeDensityRange (inputs i)).MemReal ?_).mpr h
    -- The scalar identity does not depend on the cell's computed interval data.
    clear! i
    rw [derivativeDensity_div_weight_eq_origin hx]
    have hx0 : x ≠ 0 := hx.1.ne'
    have hf0 : f₀ x ≠ 0 := (interpolatedProfile_exactSlopes_neg hx).ne
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    cas
  apply derivativeDensity_le_of_div_weight_le hx
  have hb : ((derivativeDensityRange (inputs i)).hi : ℝ) ≤ ((-1 / 4 : ℚ) : ℝ) :=
    Rat.cast_le.mpr hbound
  norm_num only [Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat] at hb
  exact hmem.2.trans hb

end

end DeGregorio.Stability.Refined.Canonical
