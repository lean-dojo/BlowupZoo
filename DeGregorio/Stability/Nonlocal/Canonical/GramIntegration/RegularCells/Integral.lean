/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.PanelIntegration
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Table
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.IntegralBounds
public import CAS.CEGA
public meta import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.IntegralBounds
public meta import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Table
public meta import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.PanelIntegration

/-!
# Integrating all regular signed cells

Ninety-nine blocks of eighty ordinary panels cover `[1/50,7936/800]`.
The sixty-three normalized right panels then reach `7999/800`. Keeping this
block structure lets the final finite certificate reuse each checked sum.
-/

@[expose] public section

open Set MeasureTheory CAS.Continuum RationalInterval

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

/-- The signed regular integral, grouped into the blocks used for finite replay. -/
def integralBox (j k : Fin 3 × Bool) : RationalInterval :=
  (sum Finset.univ fun b : Fin 99 ↦ blockIntegral 80 (blockRows b) j k).add
    (blockIntegral 63 rightRows j k)

noncomputable section

/-- The checked ordinary blocks cover the interval ending at the normalized collar. -/
private theorem ordinaryIntegral_mem (j k : Fin 3 × Bool) :
    (sum Finset.univ fun b : Fin 99 ↦ blockIntegral 80 (blockRows b) j k).MemReal
      (∫ x in (1 / 50 : ℝ)..(7936 / 800 : ℝ), gramDensity j k x) := by
  let a : ℕ → ℝ := fun i ↦ (16 + 80 * i) / 800
  have hf (i : ℕ) (hi : i < 99) :
      IntervalIntegrable (gramDensity j k) volume (a i) (a (i + 1)) := by
    have hi' : (i : ℝ) ≤ 98 := by exact_mod_cast (show i ≤ 98 by omega)
    have hi0 : 0 ≤ (i : ℝ) := by positivity
    apply intervalIntegrable_gramDensity j k
    all_goals dsimp only [a]; push_cast; linarith
  have hb (b : Fin 99) :
      (blockIntegral 80 (blockRows b) j k).MemReal
        (∫ x in a b..a (b + 1), gramDensity j k x) := by
    have h := blockIntegral_mem_of_ordinaryCheck b (block_checked b) j k
    have he : a (b + 1) = (96 + 80 * (b.val : ℝ)) / 800 := by
      dsimp only [a]
      push_cast
      ring
    rw [he]
    exact h
  have hs := sum_sound (fun b (_ : b ∈ (Finset.univ : Finset (Fin 99))) ↦ hb b)
  have hadj := intervalIntegral.sum_integral_adjacent_intervals hf
  rw [← Fin.sum_univ_eq_sum_range] at hadj
  rw [hadj] at hs
  norm_num only [a, Nat.cast_zero, Nat.cast_ofNat, mul_zero, add_zero] at hs
  convert hs using 1
  norm_num

/-- Every entry encloses the regular integral, with all numerical checks discharged. -/
private theorem integralBox_mem (j k : Fin 3 × Bool) :
    (integralBox j k).MemReal
      (∫ x in (1 / 50 : ℝ)..(7999 / 800 : ℝ), gramDensity j k x) := by
  have hs := add_sound (ordinaryIntegral_mem j k)
    (blockIntegral_mem_of_rightCheck rightRow_checked j k)
  have hl := intervalIntegrable_gramDensity j k (a := 1 / 50) (b := 7936 / 800)
    (by norm_num) (by norm_num) (by norm_num)
  have hr := intervalIntegrable_gramDensity j k (a := 7936 / 800) (b := 7999 / 800)
    (by norm_num) (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_add_adjacent_intervals hl hr] at hs
  exact hs

end

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
end

/-!
# The fixed regular integral matrix encloses the Gram integrals

Each block sum is first replaced by its exactly checked integer endpoints.
The remaining finite computation only adds one hundred compact matrices.
The analytic integral theorem then transfers to the fixed matrix used by the
fourth-trace certificate.
-/

@[expose] public section

open CAS.Continuum RationalInterval

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

/-- Add the compact ordinary matrices and the normalized right matrix. -/
def assembledIntegralBox (j k : Fin 3 × Bool) : RationalInterval :=
  (sum Finset.univ fun b : Fin 99 ↦ blockIntegralBox (integralBlockData b) j k).add
    (blockIntegralBox rightIntegralData j k)

/-- The interval of one stored pair of integral endpoints. -/
private def entryBox (ends : ℤ × ℤ) : RationalInterval :=
  let a : ℚ := ends.1 / 838860800
  let b : ℚ := ends.2 / 838860800
  ⟨⟨min a b, max a b⟩, min_le_max⟩

/-- The address of the moment pair `(j, k)` in a compact matrix. -/
private def entryIndex (j k : Fin 3 × Bool) : ℕ :=
  6 * (2 * j.1.val + j.2.toNat) + 2 * k.1.val + k.2.toNat

private theorem entryIndex_lt (j k : Fin 3 × Bool) : entryIndex j k < 36 := by
  have := j.1.isLt
  have := k.1.isLt
  have := Bool.toNat_le j.2
  have := Bool.toNat_le k.2
  unfold entryIndex
  omega

/-- The assembled matrix read directly from the decoded slot-block entries. -/
private def assembledEntryBox (j k : Fin 3 × Bool) : RationalInterval :=
  (sum Finset.univ fun b : Fin 99 ↦ entryBox (integralCandidateEntry b (entryIndex j k))).add
    (entryBox (integralCandidateEntry 99 (entryIndex j k)))

private theorem blockIntegralBox_candidate {b : ℕ} (hb : b < 100) (j k : Fin 3 × Bool) :
    blockIntegralBox (integralMatrices[b]?.getD #[]) j k =
      entryBox (integralCandidateEntry b (entryIndex j k)) := by
  rw [integralMatrices_getD hb]
  change entryBox ((integralCandidateMatrix b)[entryIndex j k]?.getD (0, 0)) = _
  rw [integralCandidateMatrix_getD b (entryIndex_lt j k)]

private theorem assembledIntegralBox_eq (j k : Fin 3 × Bool) :
    assembledIntegralBox j k = assembledEntryBox j k := by
  unfold assembledIntegralBox assembledEntryBox integralBlockData rightIntegralData
  rw [blockIntegralBox_candidate (by norm_num)]
  congr 2
  funext b
  exact blockIntegralBox_candidate (by omega) j k

private theorem assembledEntryBox_endpoints : ∀ j k : Fin 3 × Bool,
    ((assembledEntryBox j k).lo, (assembledEntryBox j k).hi) =
      ((regularIntegralBox j k).lo, (regularIntegralBox j k).hi) := by
  cega [fast]

/-- The one hundred compact block matrices add to the fixed regular table. -/
private theorem assembledIntegralBox_endpoints : ∀ j k : Fin 3 × Bool,
    ((assembledIntegralBox j k).lo, (assembledIntegralBox j k).hi) =
      ((regularIntegralBox j k).lo, (regularIntegralBox j k).hi) := by
  intro j k
  rw [assembledIntegralBox_eq]
  exact assembledEntryBox_endpoints j k

/-- The blockwise enclosure is exactly the fixed rational matrix. -/
private theorem integralBox_eq_regularIntegralBox (j k : Fin 3 × Bool) :
    integralBox j k = regularIntegralBox j k := by
  have he : integralBox j k = assembledIntegralBox j k := by
    unfold integralBox assembledIntegralBox
    simp_rw [ordinaryBlockIntegral_eq, rightBlockIntegral_eq]
  rw [he]
  exact RationalInterval.ext (congrArg Prod.fst (assembledIntegralBox_endpoints j k))
    (congrArg Prod.snd (assembledIntegralBox_endpoints j k))

/-- The fixed matrix bounds the signed integral over every regular panel. -/
theorem regularIntegralBox_mem (j k : Fin 3 × Bool) :
    (regularIntegralBox j k).MemReal
      (∫ x in (1 / 50 : ℝ)..(7999 / 800 : ℝ), gramDensity j k x) := by
  rw [← integralBox_eq_regularIntegralBox]
  exact integralBox_mem j k

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
end
