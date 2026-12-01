/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Arithmetic
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.VelocityCells
public import DeGregorio.Profiles.NonlinearWeightBounds.Spatial
public import DeGregorio.Certificates.Residual.Normalization
public import CAS.CEGA
public meta import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Arithmetic
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.VelocityCells
public meta import DeGregorio.Profiles.NonlinearWeightBounds.Spatial
public meta import DeGregorio.Certificates.Residual.Normalization

/-!
# Canonical inputs to the reserve computation

The profile jets use the existing Bernstein enclosures with exact-slope error.
Velocity enclosures come from the checked logarithmic convolutions and their
continuum propagation. The normalization uses the separately certified value
at ten. Thus all seven inputs concern the canonical spline, not just its
frozen approximation.
-/

@[expose] public section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells

open Profiles.NonlinearWeightBounds

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "C" => RationalInterval.const

/-- A small rational interval including the exact normalization transfer. -/
def normalization : RationalInterval :=
  ⟨⟨-699137110468374 / 10 ^ 15, -699137110468371 / 10 ^ 15⟩, by cega [fast]⟩

/-- Both the endpoint convolution error and the exact-slope error are included. -/
theorem normalization_sound : normalization.MemReal c₀ := by
  have hc := candidateNormalization_mem
  have he := abs_le.mp Approximation.abs_normalization_error_le
  change -(3 * GlobalReplay.slopeError) ≤ c₀ - candidateNormalization ∧
    c₀ - candidateNormalization ≤ 3 * GlobalReplay.slopeError at he
  norm_num [GlobalReplay.slopeError,
    GlobalReplay.residualBudget, GlobalReplay.denominator] at he
  norm_num only [normalization, MemReal, Rat.cast_neg, Rat.cast_div,
    Rat.cast_pow, Rat.cast_ofNat]
  constructor <;> linarith [hc.1, hc.2, he.1, he.2]

/-- The seven concrete intervals for a paper cell. -/
def inputs (i : Fin 8000) : Inputs where
  x := referencePanelCell i
  f := (C (1 / (2400 * GlobalReplay.denominator))).mul (transitionValueRange i.val)
  p := (C (1 / (3 * GlobalReplay.denominator))).mul (transitionFirstRange i.val)
  q := (C (800 / (3 * GlobalReplay.denominator))).mul (transitionSecondRange i.val)
  u := Convolution.velocityCell i
  v := Convolution.firstCell i
  c := normalization

/-- The rescaled Bernstein ranges of a closed cell inside the support enclose the canonical
profile and its first two derivatives there. -/
theorem inputs_jets_sound (i : Fin 8000) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10)
    (hcell : (referencePanelCell i).MemReal x) :
    (inputs i).f.MemReal (f₀ x) ∧ (inputs i).p.MemReal (deriv f₀ x) ∧
      (inputs i).q.MemReal (deriv (deriv f₀) x) := by
  have hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
    simpa only [referencePanelCell, MemReal, panelLeftQ_cast, panelRightQ_cast, mem_Icc]
      using hcell
  have hj := transitionRanges_mem_actual i hx hpanel
  refine ⟨?_, ?_, ?_⟩
  · have h := mul_sound (memReal_const (1 / (2400 * GlobalReplay.denominator))) hj.2.1
    convert h using 1 <;> norm_num [inputs, GlobalReplay.denominator, ← mul_assoc]
  · have h := mul_sound (memReal_const (1 / (3 * GlobalReplay.denominator))) hj.2.2.1
    convert h using 1 <;> norm_num [inputs, GlobalReplay.denominator, ← mul_assoc]
  · have h := mul_sound (memReal_const (800 / (3 * GlobalReplay.denominator))) hj.2.2.2
    convert h using 1 <;> norm_num [inputs, GlobalReplay.denominator, ← mul_assoc]

/-- The two regions where the smooth cutoff is constant, with endpoints excluded. -/
def InRegion (i : Fin 8000) (origin : Bool) : Prop :=
  if origin then 0 < i.val ∧ i.val < 3200 else 4800 ≤ i.val ∧ i.val < 7999

instance (i : Fin 8000) (origin : Bool) : Decidable (InRegion i origin) := by
  unfold InRegion
  infer_instance

/-- An admissible closed cell stays inside the open support and its cutoff plateau. -/
theorem region_mem {i : Fin 8000} {origin : Bool} (hi : InRegion i origin) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) :
    x ∈ Ioo (0 : ℝ) 10 ∧ (if origin then x ≤ 4 else 6 ≤ x) := by
  have hcell : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
    simpa only [referencePanelCell, MemReal, panelLeftQ_cast, panelRightQ_cast, mem_Icc] using hx
  change (i.val : ℝ) / 800 ≤ x ∧ x ≤ ((i.val + 1 : ℕ) : ℝ) / 800 at hcell
  push_cast at hcell
  cases origin <;> simp only [InRegion, Bool.false_eq_true, ↓reduceIte] at hi ⊢
  · have hlo : (4800 : ℝ) ≤ i.val := by exact_mod_cast hi.1
    have hhi : (i.val : ℝ) ≤ 7998 := by exact_mod_cast (show i.val ≤ 7998 by omega)
    constructor
    · constructor <;> linarith [hcell.1, hcell.2]
    · linarith [hcell.1]
  · have hlo : (0 : ℝ) < i.val := by exact_mod_cast hi.1
    have hhi : (i.val : ℝ) ≤ 3199 := by exact_mod_cast (show i.val ≤ 3199 by omega)
    constructor
    · constructor <;> linarith [hcell.1, hcell.2]
    · linarith [hcell.2]

/-- Every input interval encloses its value throughout the closed cell. -/
theorem inputs_sound {i : Fin 8000} {origin : Bool} (hi : InRegion i origin) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) :
    (inputs i).x.MemReal x ∧ (inputs i).f.MemReal (f₀ x) ∧
      (inputs i).p.MemReal (deriv f₀ x) ∧
      (inputs i).q.MemReal (deriv (deriv f₀) x) ∧
      (inputs i).u.MemReal (u₀ x) ∧ (inputs i).v.MemReal (deriv u₀ x) ∧
      (inputs i).c.MemReal c₀ := by
  have himax : i.val < 7999 := by
    cases origin <;> simp only [InRegion, Bool.false_eq_true, ↓reduceIte] at hi <;> omega
  obtain ⟨hf, hp, hq⟩ := inputs_jets_sound i (region_mem hi hx).1 hx
  exact ⟨hx, hf, hp, hq, Convolution.velocityCell_sound i himax hx,
    Convolution.firstCell_sound i himax hx, normalization_sound⟩

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells
