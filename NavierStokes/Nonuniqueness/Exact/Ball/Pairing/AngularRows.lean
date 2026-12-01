/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.Programs
public import NavierStokes.Nonuniqueness.Exact.Compensation.AngularMoments
public import NavierStokes.Nonuniqueness.Ball.QMatrix.AngularSound
public import NavierStokes.Nonuniqueness.Ball.QMatrix.WeightError

/-!
# The angular integrals of two ball modes against any trigonometric family, in the kernel

## Motivation

The entry `Q₂₃` of the November matrix of Hou, Wang and Yang (arXiv:2509.25116v3, p. 61) is
expanded in `cos((2n+1)θ)`, a family that the March matrix does not use. The matrix (6.6)
(p. 63) needs the `150` integrals `∫₀^π aᵢ a'ⱼ cos((2n+1)θ) sin θ dθ` for every pair of a
poloidal and a toroidal degree below `100`. Level 8 computes such rows in the kernel for the
five families of the March matrix. Does its program compute the rows of any family, and what
does a row certify?

## The idea

The product `aᵢ a'ⱼ` of two angular factors is a sum of cosines or sines whose weights are the
convolution of two integer rows. The moment of one of them against the `n`-th function of a
family and `sin θ` is a cosine moment at the frequencies `c ± (2n + o)`, where the family enters
only through its offset `o` and through whether it is a sine family. So the moments of all
`150` functions are slots of two products of three packed rows, the two coefficient rows and a
window of one stored table of moments. Here the offset and the kind are arguments. The rows of
coefficients and the table of moments are level 8's and are read as they are stored; the
definitions of the two integers of a term are those of `Compensation/AngularMoments.lean`, for
any term. What is new is the statement that the kernel program computes these integers for
every family, with level 8's proofs.

## Main results

All for the four families, both kinds of modes, all degrees below `100` and all frame components
(scope: all).

* `TrigFamily.term_eq`: the `n`-th function of a family is the term with frequency
  `2n + offset`.
* `scaledRatFast_eq`, `scaledPiSparse_eq`: the two integers of a run from packed products.
* `pairValue_runsSum_runRat`, `pairValue_runsSum_runPi`: the runs of a frame pair from the stored
  tables give the two integers of the collected sum.
* `termFixed`: the value of a term on the grid `2 ^ (-54)`.
* `familyRow_spec`: a row that is not `0` holds `termFixed + 2 ^ 63` in its slots, each value is
  below `2 ^ 63` in absolute value and within `7` of `2 ^ 54` times the angular integral of any
  expansion that has this family in the entry.

## Relations

The programs `TrigFamily.offset`, `TrigFamily.isSin`, `angRun`, `runRat`, `runPi`, `angRuns`,
`tValue`, `tCheck`, `familyRow` are defined in `Pairing/Programs.lean`; this module proves what
they compute. `AngRun`, `runsSum`, `pickDown`, `pickUp`, `runPlusFast`, `runMinusFast`,
`plusRowRevT`, the tables `cosRowT`, `sinRowT`, `cosRevRowT`, `sinRevRowT`, `cosSumT`, `sinSumT`
and `momentTableRevLit` are level 8's (`NavierStokes/Nonuniqueness/Ball/AngularMomentRows.lean`,
`AngularPiRows.lean`, `QMatrix/AngularRows.lean`, `QMatrix/AngularTables.lean`). Level 8's
`runRat`, `runPi`, `tValue` are these definitions at the kind and the offset of a March entry
(`runRat_modeIsSin`, `runPi_modeIsSin`, `tValue_modeIsSin`, by `rfl`). The enclosure of the
integral is `Expansion.abs_angularIntegral_sub_fixed_le`. `Pairing/Weights.lean` uses
`familyRow_spec`.

## What stays open

The rows are evaluated one angular function at a time. Level 8 has a faster form that evaluates
the `150` values with packed windows (`angularRowFast`), for the March families only; the same
generalization would apply to it and is not done.
-/

@[expose] public section

open Finset PDE.Analysis PDE.Analysis.SpecialFunctions PDE.Fluid.Stokes.Ball CAS.Numerics
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact

namespace TrigFamily

/-- The `n`-th function of a family is the term with coefficient `1`, frequency `2n + offset`
and the kind of the family. -/
theorem term_eq (f : TrigFamily) (n : ℕ) : f.term n = ⟨1, 2 * n + f.offset, f.isSin⟩ := by
  cases f <;> simp [term, offset, isSin]

end TrigFamily

namespace Ball.Pairing

/-! ### The two integers of a run from packed products -/

/-- The rational part of a run with frequencies `2k + c` against the `n`-th function of a
family, from two packed products of the factor rows with moment rows. -/
def scaledRatFast (f : TrigFamily) (J J' : ℕ) (u v : ℕ → ℕ) (c : ℤ) (s : Bool) (n : ℕ) : ℤ :=
  match s, f.isSin with
  | false, false => runMinusFast 72 500 J J' 150 u v (c - f.offset) n +
      runPlusFast 72 500 J J' 150 u v (c + f.offset) n
  | true, true => runMinusFast 72 500 J J' 150 u v (c - f.offset) n -
      runPlusFast 72 500 J J' 150 u v (c + f.offset) n
  | _, _ => 0

/-- **The rational part from packed products.** For a run with frequencies of step two whose
weight fits the slots, the two packed products give the rounded rational moment of the run
against the `n`-th function of any family, `n < 150`. -/
theorem scaledRatFast_eq (f : TrigFamily) {J J' : ℕ} {u v : ℕ → ℕ} {fr : ℕ → ℤ}
    (hf : ∀ k, fr k = 2 * k + fr 0) (s : Bool)
    (hW : weightFast J J' u v * 2 ^ (72 + 2) < 2 ^ 500) {n : ℕ} (hn : n < 150) :
    scaledRatFast f J J' u v (fr 0) s n =
      scaledRatFixed 72 (J + J') (packedConvolution J J' u v) fr s (f.term n) := by
  have hW' : scaledWeight (J + J') (packedConvolution J J' u v) * 2 ^ (72 + 2) < 2 ^ 500 := by
    rw [scaledWeight_conv]
    exact hW
  have hp (d : ℤ) : runPlusFast 72 500 J J' 150 u v d n = ∑ k ∈ range (J + J'),
      (packedConvolution J J' u v k : ℤ) * cosMomentFixed 72 (2 * ((k + n : ℕ) : ℤ) + d) := by
    rw [← runPlus_eq d hW' hn]
    unfold runPlusFast runPlus
    rw [runProduct_conv, scaledWeight_conv]
  have hm (d : ℤ) : runMinusFast 72 500 J J' 150 u v d n = ∑ k ∈ range (J + J'),
      (packedConvolution J J' u v k : ℤ) * cosMomentFixed 72 (2 * ((k : ℤ) - n) + d) := by
    rw [← runMinus_eq d hW' hn]
    unfold runMinusFast runMinus
    rw [runProduct_conv, scaledWeight_conv]
  have e₁ (k : ℕ) : fr k - (2 * n + f.offset) = 2 * ((k : ℤ) - n) + (fr 0 - f.offset) := by
    rw [hf k]; ring
  have e₂ (k : ℕ) : fr k + (2 * n + f.offset) = 2 * ((k + n : ℕ) : ℤ) + (fr 0 + f.offset) := by
    rw [hf k]; push_cast; ring
  rw [TrigFamily.term_eq, scaledRatFixed]
  unfold scaledRatFast
  dsimp only
  generalize f.isSin = s'
  cases s <;> cases s' <;>
    simp only [pairRatFixed, e₁, e₂, hp, hm, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
      mul_zero, sum_const_zero]

/-- Four times the `π` part of a run with frequencies `2k + c` against the `n`-th function of a
family, from at most four weights. -/
def scaledPiSparse (f : TrigFamily) (N : ℕ) (wt : ℕ → ℕ) (c : ℤ) (s : Bool) (n : ℕ) : ℤ :=
  match s, f.isSin with
  | false, true => sinPiSum N wt (c + (2 * n + f.offset)) - sinPiSum N wt (c - (2 * n + f.offset))
  | true, false => sinPiSum N wt (c + (2 * n + f.offset)) + sinPiSum N wt (c - (2 * n + f.offset))
  | _, _ => 0

/-- **The `π` part from at most four weights**, for a run with frequencies of step two and the
`n`-th function of any family. -/
theorem scaledPiSparse_eq (f : TrigFamily) {N : ℕ} {wt : ℕ → ℕ} {fr : ℕ → ℤ}
    (hf : ∀ k, fr k = 2 * k + fr 0) (s : Bool) (n : ℕ) :
    scaledPiSparse f N wt (fr 0) s n = scaledPiInt N wt fr s (f.term n) := by
  rw [TrigFamily.term_eq, scaledPiInt]
  generalize fr 0 = c at hf ⊢
  unfold scaledPiSparse
  dsimp only
  generalize f.isSin = s'
  cases s <;> cases s' <;>
    simp only [pairPiInt, hf, add_assoc, add_sub_assoc, mul_add, mul_sub, sum_add_distrib,
      sum_sub_distrib, mul_zero, sum_const_zero, sum_mul_sinPiInt_eq]

/-! ### Runs evaluated in the kernel -/

/-- Reading a reversed row of difference frequencies from the stored table gives the row of the
table as it is defined. -/
theorem minusRowRevT_eq (d : ℤ) (L M : ℕ) : minusRowRevT d L M = minusRowRev72 d L M := by
  unfold minusRowRevT minusRowRev72 momentTable72
  rw [momentTableRevLit_eq]

/-- The sign of a run. -/
theorem angRun_sign (sign : Bool) (o : ℤ) (N w wf : ℕ) (c : ℤ) (s : Bool) :
    (angRun sign o N w wf c s).sign = sign :=
  rfl

/-- The bias of a run: `2 ^ 73` times the product of the sums of its two factor rows. -/
theorem angRun_bw (sign : Bool) (o : ℤ) (N w wf : ℕ) (c : ℤ) (s : Bool) :
    (angRun sign o N w wf c s).bw = Nat.mul (2 ^ (72 + 1)) wf :=
  rfl

/-- Level 8's rational part of a run is the one here at the kind of its entry. -/
theorem runRat_modeIsSin (slot : Fin 6) (r : AngRun) (n : ℕ) :
    NavierStokes.Nonuniqueness.Ball.runRat slot r n = runRat (modeIsSin slot) r n :=
  rfl

/-- Level 8's `π` part of a run is the one here at the kind and the offset of its entry. -/
theorem runPi_modeIsSin (slot : Fin 6) (r : AngRun) (n : ℕ) :
    NavierStokes.Nonuniqueness.Ball.runPi slot r n =
      runPi (modeIsSin slot) (modeOffset slot) r n :=
  rfl

/-- **The rational pair of a run.** The pair computed from the two products of a run is the
integer `scaledRatFast` of the run. -/
theorem pairValue_runRat (f : TrigFamily) (sign : Bool) (J J' : ℕ) (u v : ℕ → ℕ) (c : ℤ)
    (s : Bool) (n : ℕ) :
    pairValue (runRat f.isSin (angRun sign f.offset (J + J')
      (Nat.mul (packSlots 500 J u) (packSlots 500 J' v)) (weightFast J J' u v) c s) n) =
      scaledRatFast f J J' u v c s n := by
  have hw : (72 : ℕ) + 2 < 500 := by norm_num
  have hpp : Nat.mul (Nat.mul (packSlots 500 J u) (packSlots 500 J' v))
      (plusRowRevT (c + f.offset) (J + J' + 150)) =
      runProductFast 500 J J' 150 u v (plusMomentRow 72 (c + f.offset)) := by
    rw [runProductFast_plus hw, plusRowRevT_eq, plusRowRev72_eq]
    rfl
  have hpm : Nat.mul (Nat.mul (packSlots 500 J u) (packSlots 500 J' v))
      (minusRowRevT (c - f.offset) 150 (J + J' + 150)) =
      runProductFast 500 J J' 150 u v (minusMomentRow 72 (c - f.offset) 150) := by
    rw [runProductFast_minus hw, minusRowRevT_eq, minusRowRev72_eq]
    rfl
  unfold runRat angRun scaledRatFast runMinusFast runPlusFast
  dsimp only
  rw [hpp, hpm]
  generalize f.isSin = s'
  cases s <;> cases s' <;> simp only [pairValue, Nat.add_eq, Nat.mul_eq] <;> push_cast <;> ring

/-- **The `π` pair of a run.** The pair computed from the weights of a run is the integer
`scaledPiSparse` of the run. -/
theorem pairValue_runPi (f : TrigFamily) (sign : Bool) (J J' : ℕ) (u v : ℕ → ℕ) (c : ℤ)
    (s : Bool) (n : ℕ) :
    pairValue (runPi f.isSin f.offset (angRun sign f.offset (J + J')
      (Nat.mul (packSlots 500 J u) (packSlots 500 J' v)) (weightFast J J' u v) c s) n) =
      scaledPiSparse f (J + J') (weightSlot 500 J J' u v) c s n := by
  have hwt : (fun k ↦ slot 500 k (Nat.mul (packSlots 500 J u) (packSlots 500 J' v))) =
      weightSlot 500 J J' u v := rfl
  unfold runPi angRun scaledPiSparse sinPiSum
  dsimp only
  rw [hwt]
  generalize f.isSin = s'
  cases s <;> cases s' <;> simp only [pairValue, Nat.add_eq] <;> push_cast <;>
    simp only [pickDown_eq, pickUp_eq] <;> ring_nf

/-! ### The runs of a frame pair from the stored tables -/

/-- A run from the stored rows of two coefficient sequences is the run of the sequences. -/
theorem angRun_rows (sign : Bool) (o : ℤ) (J J' : ℕ) (u v : ℕ → ℕ) (c : ℤ) (s : Bool) :
    angRun sign o (J + J') (Nat.mul (packSlots 500 J u) (packSlots 500 J' v))
        (Nat.mul (natSum J u) (natSum J' v)) c s =
      angRun sign o (J + J') (Nat.mul (packSlots 500 J u) (packSlots 500 J' v))
        (weightFast J J' u v) c s :=
  rfl

/-- A run from the stored reversed row of the second sequence is the run of the first sequence
and the reversed second one. -/
theorem angRun_rows_rev (sign : Bool) (o : ℤ) (J J' : ℕ) (u v : ℕ → ℕ) (c : ℤ) (s : Bool) :
    angRun sign o (J + J') (Nat.mul (packSlots 500 J u)
        (packSlots 500 J' fun j ↦ v (J' - 1 - j))) (Nat.mul (natSum J u) (natSum J' v)) c s =
      angRun sign o (J + J') (Nat.mul (packSlots 500 J u)
        (packSlots 500 J' (reverseCoeffs J' v))) (weightFast J J' u (reverseCoeffs J' v)) c s := by
  have h : natSum J' (reverseCoeffs J' v) = natSum J' v := natSum_reverseCoeffs J' v
  unfold weightFast
  rw [h]
  rfl

/-- The stored rows of the degrees `l, l' < 100`, as the packed rows and the sums of the integer
coefficients of the two zonal harmonics and of their derivatives. -/
theorem table_rows {l : ℕ} (hl : l < 100) :
    cosRowT l = packSlots 500 (l / 2 + 1) (angularCoeff l) ∧
      cosRevRowT l = packSlots 500 (l / 2 + 1) (fun i ↦ angularCoeff l (l / 2 + 1 - 1 - i)) ∧
      sinRowT l = packSlots 500 (l / 2 + 1) (angularSinCoeff l) ∧
      sinRevRowT l = packSlots 500 (l / 2 + 1) (fun i ↦ angularSinCoeff l (l / 2 + 1 - 1 - i)) ∧
      cosSumT l = natSum (l / 2 + 1) (angularCoeff l) ∧
      sinSumT l = natSum (l / 2 + 1) (angularSinCoeff l) :=
  ⟨angularCosTable_spec ⟨l, hl⟩, angularCosRevTable_spec ⟨l, hl⟩, angularSinTable_spec ⟨l, hl⟩,
    angularSinRevTable_spec ⟨l, hl⟩, angularCosSum_spec ⟨l, hl⟩, angularSinSum_spec ⟨l, hl⟩⟩

/-- **The rational pair of a frame pair.** For degrees below `100`, the signed sum of the
rational pairs of the runs is the collected sum of the integers `scaledRatFast`. -/
theorem pairValue_runsSum_runRat (f : TrigFamily) {k : ModeKind} {l : ℕ} {k' : ModeKind} {l' : ℕ}
    (i j : Fin 3) (hl : l < 100) (hl' : l' < 100) (n : ℕ) :
    pairValue (runsSum (runRat f.isSin) (angRuns f.offset k l k' l' i j) n) =
      collectedAngularSum Neg.neg
        (fun J J' u v fr s ↦ scaledRatFast f J J' u v (fr 0) s n) k l k' l' i j := by
  obtain ⟨c₁, -, c₃, c₄, c₅, c₆⟩ := table_rows hl
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆⟩ := table_rows hl'
  rcases angularFactorKind_cases k i with h₁ | h₁ | h₁ <;>
    rcases angularFactorKind_cases k' j with h₂ | h₂ | h₂ <;>
    simp only [angRuns, collectedAngularSum, h₁, h₂, runsSum, signedPair, c₁, c₃, c₄, c₅, c₆,
      d₁, d₂, d₃, d₄, d₅, d₆, angRun_rows, angRun_rows_rev, angRun_sign, pairValue_add,
      pairValue_swap, pairValue_zero, pairValue_runRat, ↓reduceIte, Bool.false_eq_true]

/-- **The `π` pair of a frame pair.** For degrees below `100`, the signed sum of the `π` pairs of
the runs is the collected sum of the integers `scaledPiSparse`. -/
theorem pairValue_runsSum_runPi (f : TrigFamily) {k : ModeKind} {l : ℕ} {k' : ModeKind} {l' : ℕ}
    (i j : Fin 3) (hl : l < 100) (hl' : l' < 100) (n : ℕ) :
    pairValue (runsSum (runPi f.isSin f.offset) (angRuns f.offset k l k' l' i j) n) =
      collectedAngularSum Neg.neg
        (fun J J' u v fr s ↦ scaledPiSparse f (J + J') (weightSlot 500 J J' u v) (fr 0) s n)
        k l k' l' i j := by
  obtain ⟨c₁, -, c₃, c₄, c₅, c₆⟩ := table_rows hl
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆⟩ := table_rows hl'
  rcases angularFactorKind_cases k i with h₁ | h₁ | h₁ <;>
    rcases angularFactorKind_cases k' j with h₂ | h₂ | h₂ <;>
    simp only [angRuns, collectedAngularSum, h₁, h₂, runsSum, signedPair, c₁, c₃, c₄, c₅, c₆,
      d₁, d₂, d₃, d₄, d₅, d₆, angRun_rows, angRun_rows_rev, angRun_sign, pairValue_add,
      pairValue_swap, pairValue_zero, pairValue_runPi, ↓reduceIte, Bool.false_eq_true]

/-! ### The integers of a frame pair -/

/-- **The rational integer of a frame pair from the runs.** When the weights of the two runs fit
the slots, the collected sum of the integers `scaledRatFast` is the rational integer of the
`n`-th function of the family, `n < 150`. -/
theorem collected_scaledRatFast_eq (f : TrigFamily) (k : ModeKind) (l : ℕ) (k' : ModeKind)
    (l' : ℕ) (i j : Fin 3) (hW : angularMomentWeight k l k' l' i j * 2 ^ (72 + 2) < 2 ^ 500)
    {n : ℕ} (hn : n < 150) :
    collectedAngularSum Neg.neg
        (fun J J' u v fr s ↦ scaledRatFast f J J' u v (fr 0) s n) k l k' l' i j =
      termMomentRat 72 (f.term n) k l k' l' i j := by
  have hw₁ {x y : ℕ} (h : (x + y) * 2 ^ (72 + 2) < 2 ^ 500) : x * 2 ^ (72 + 2) < 2 ^ 500 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) h
  have hw₂ {x y : ℕ} (h : (x + y) * 2 ^ (72 + 2) < 2 ^ 500) : y * 2 ^ (72 + 2) < 2 ^ 500 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) h
  rcases angularFactorKind_cases k i with h₁ | h₁ | h₁ <;>
    rcases angularFactorKind_cases k' j with h₂ | h₂ | h₂ <;>
    simp only [angularMomentWeight, collectedAngularSum, h₁, h₂, id, scaledWeight_conv] at hW <;>
    simp only [termMomentRat, collectedAngularSum, h₁, h₂] <;>
    first
    | rw [scaledRatFast_eq f (plusFreq_spec _ _) _ (hw₁ hW) hn,
        scaledRatFast_eq f (minusFreq_spec _ _ _) _ (hw₂ hW) hn]
    | rw [scaledRatFast_eq f (minusFreq_spec _ _ _) _ (hw₁ hW) hn,
        scaledRatFast_eq f (plusFreq_spec _ _) _ (hw₂ hW) hn]

/-- **The `π` integer of a frame pair from the runs.** When the weights fit the slots, the
collected sum of the integers `scaledPiSparse` is the `π` integer of the `n`-th function of the
family. -/
theorem collected_scaledPiSparse_eq (f : TrigFamily) (k : ModeKind) (l : ℕ) (k' : ModeKind)
    (l' : ℕ) (i j : Fin 3) (hW : angularMomentWeight k l k' l' i j < 2 ^ 500) (n : ℕ) :
    collectedAngularSum Neg.neg
        (fun J J' u v fr s ↦ scaledPiSparse f (J + J') (weightSlot 500 J J' u v) (fr 0) s n)
        k l k' l' i j = termMomentPi (f.term n) k l k' l' i j := by
  have hrun {J J' : ℕ} {u v : ℕ → ℕ} (h : scaledWeight (J + J') (packedConvolution J J' u v) <
      2 ^ 500) : ∀ q < J + J', packedConvolution J J' u v q < 2 ^ 500 := fun q hq ↦
    lt_of_le_of_lt (single_le_sum (f := fun q ↦ packedConvolution J J' u v q)
      (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hq)) h
  have hw₁ {x y : ℕ} (h : x + y < 2 ^ 500) : x < 2 ^ 500 :=
    lt_of_le_of_lt (Nat.le_add_right _ _) h
  have hw₂ {x y : ℕ} (h : x + y < 2 ^ 500) : y < 2 ^ 500 := lt_of_le_of_lt (Nat.le_add_left _ _) h
  have key {J J' : ℕ} {u v : ℕ → ℕ} {fr : ℕ → ℤ} (hf : ∀ k, fr k = 2 * k + fr 0) (s : Bool)
      (h : scaledWeight (J + J') (packedConvolution J J' u v) < 2 ^ 500) :
      scaledPiSparse f (J + J') (weightSlot 500 J J' u v) (fr 0) s n =
        scaledPiInt (J + J') (packedConvolution J J' u v) fr s (f.term n) := by
    rw [← scaledPiSparse_eq f hf]
    unfold scaledPiSparse sinPiSum
    simp only [pickWeight_weightSlot (hrun h)]
  rcases angularFactorKind_cases k i with h₁ | h₁ | h₁ <;>
    rcases angularFactorKind_cases k' j with h₂ | h₂ | h₂ <;>
    simp only [angularMomentWeight, collectedAngularSum, h₁, h₂, id] at hW <;>
    simp only [termMomentPi, collectedAngularSum, h₁, h₂] <;>
    first
    | rw [key (plusFreq_spec _ _) _ (hw₁ hW), key (minusFreq_spec _ _ _) _ (hw₂ hW)]
    | rw [key (minusFreq_spec _ _ _) _ (hw₁ hW), key (plusFreq_spec _ _) _ (hw₂ hW)]

end Ball.Pairing

/-! ### The value of a term on the grid `2 ^ (-54)` -/

/-- The angular integral of the frame pair `(i, j)` of two modes against a term `t`, on the grid
`2 ^ (-54)`: the rational integer plus the `π` integer times the fixed-point `π`, rounded by
`20 + 2 (l + l')` bits. -/
def termFixed (t : TrigTerm) (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) : ℤ :=
  roundShift (20 + 2 * (l + l'))
    (termMomentRat 72 t k l k' l' i j + piFixed 71 * termMomentPi t k l k' l' i j)

/-- The `π` integer of any term is at most twice the weight sum in absolute value. -/
theorem abs_termMomentPi_le (t : TrigTerm) (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ)
    (i j : Fin 3) : |termMomentPi t k l k' l' i j| ≤ 2 * angularMomentWeight k l k' l' i j := by
  have hP := fun N wt f s ↦ abs_scaledPiInt_le N wt f s t
  rcases angularFactorKind_cases k i with h₁ | h₁ | h₁ <;>
    rcases angularFactorKind_cases k' j with h₂ | h₂ | h₂ <;>
    simp only [termMomentPi, angularMomentWeight, collectedAngularSum, h₁, h₂, id]
  · exact (abs_two_runs_le (hP _ _ _ _) (hP _ _ _ _)).1
  · exact (abs_two_runs_le (hP _ _ _ _) (hP _ _ _ _)).2.1
  · simp
  · exact (abs_two_runs_le (hP _ _ _ _) (hP _ _ _ _)).2.1
  · exact (abs_two_runs_le (hP _ _ _ _) (hP _ _ _ _)).2.2
  all_goals simp

set_option exponentiation.threshold 600 in
/-- **The value of an angular function on the grid.** For degrees `l, l' ≤ 99` and the `n`-th
angular function of the entry `(i, j)` of an expansion, `termFixed` is within
`1/2 + 793 W / 2 ^ (20 + 2 (l + l'))` of `2 ^ 54` times the angular integral, `W` the weight
sum. This is level 8's `abs_angularModeFixed_sub_le` for any family. -/
theorem Expansion.abs_termFixed_sub_le {M L : ℕ} (Q : Expansion M L) (k : ModeKind) {l : ℕ}
    (hl : l ≤ 99) (k' : ModeKind) {l' : ℕ} (hl' : l' ≤ 99) (i j : Fin 3) (n : ℕ) :
    |(termFixed ((Q.angular (compensationSlot i j)).term n) k l k' l' i j : ℝ) -
        2 ^ 54 * Q.angularIntegral k l k' l' i j n| ≤
      1 / 2 + 793 * (angularMomentWeight k l k' l' i j : ℝ) / 2 ^ (20 + 2 * (l + l')) := by
  set t := (Q.angular (compensationSlot i j)).term n
  have hround := abs_roundShift_sub_le (20 + 2 * (l + l')) (by omega)
    (termMomentRat 72 t k l k' l' i j + piFixed 71 * termMomentPi t k l k' l' i j)
  have hint := Q.abs_angularIntegral_sub_fixed_le 72 k hl k' hl' i j n
  have hpif := abs_piFixed_sub_le 71
  have hPi := abs_termMomentPi_le t k l k' l' i j
  unfold termFixed
  set W := (angularMomentWeight k l k' l' i j : ℝ)
  set R := (termMomentRat 72 t k l k' l' i j : ℝ)
  set P := (termMomentPi t k l k' l' i j : ℝ)
  set A := Q.angularIntegral k l k' l' i j n
  have hPiR : |P| ≤ 2 * W := by
    have h' : ((|termMomentPi t k l k' l' i j| : ℤ) : ℝ) ≤
        ((2 * (angularMomentWeight k l k' l' i j : ℤ) : ℤ) : ℝ) := by exact_mod_cast hPi
    push_cast at h'
    exact h'
  have hg : (2 : ℝ) ^ (20 + 2 * (l + l')) * 2 ^ 54 = 2 ^ (72 + 1) * (2 * 4 ^ (l + l')) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ', ← pow_add, ← pow_add]
    congr 1
    omega
  have hgpos : (0 : ℝ) < 2 ^ (20 + 2 * (l + l')) := by positivity
  have hc1 : |(R + (piFixed 71 : ℝ) * P) - 2 ^ (72 + 1) * (2 * 4 ^ (l + l')) * A| ≤ 793 * W := by
    have e : (R + (piFixed 71 : ℝ) * P) - 2 ^ (72 + 1) * (2 * 4 ^ (l + l')) * A =
        -(2 ^ (72 + 1) * (2 * 4 ^ (l + l')) * A - (R + Real.pi * 2 ^ (72 + 1) * P / 4)) +
          ((piFixed 71 : ℝ) - 2 ^ 71 * Real.pi) * P := by ring
    rw [e]
    calc |-(2 ^ (72 + 1) * (2 * 4 ^ (l + l')) * A - (R + Real.pi * 2 ^ (72 + 1) * P / 4)) +
          ((piFixed 71 : ℝ) - 2 ^ 71 * Real.pi) * P|
        ≤ W + (5 * 71 + 41) * (2 * W) := by
          refine (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact hint) ?_)
          rw [abs_mul]
          exact mul_le_mul hpif hPiR (abs_nonneg _) (by norm_num)
      _ = 793 * W := by ring
  push_cast at hround ⊢
  have key : |(R + (piFixed 71 : ℝ) * P) / 2 ^ (20 + 2 * (l + l')) - 2 ^ 54 * A| ≤
      793 * W / 2 ^ (20 + 2 * (l + l')) := by
    rw [show (R + (piFixed 71 : ℝ) * P) / 2 ^ (20 + 2 * (l + l')) - 2 ^ 54 * A =
        ((R + (piFixed 71 : ℝ) * P) - 2 ^ (72 + 1) * (2 * 4 ^ (l + l')) * A) /
          2 ^ (20 + 2 * (l + l')) by rw [← hg]; field_simp, abs_div, abs_of_pos hgpos]
    exact div_le_div_of_nonneg_right hc1 hgpos.le
  calc _ ≤ |(roundShift (20 + 2 * (l + l')) (termMomentRat 72 t k l k' l' i j +
        piFixed 71 * termMomentPi t k l k' l' i j) : ℝ) -
          (R + (piFixed 71 : ℝ) * P) / 2 ^ (20 + 2 * (l + l'))| +
        |(R + (piFixed 71 : ℝ) * P) / 2 ^ (20 + 2 * (l + l')) - 2 ^ 54 * A| := abs_sub_le _ _ _
    _ ≤ 1 / 2 + 793 * W / 2 ^ (20 + 2 * (l + l')) := add_le_add hround key

namespace Ball.Pairing

/-! ### The row of a family -/

/-- Level 8's value of an angular function is the one here at the kind and the offset of its
entry. -/
theorem tValue_modeIsSin (slot : Fin 6) (g : ℕ) (rs : List AngRun) (n : ℕ) :
    NavierStokes.Nonuniqueness.Ball.tValue slot g rs n =
      tValue (modeIsSin slot) (modeOffset slot) g rs n :=
  rfl

private theorem piFixed_pos : 0 < piFixed 71 := by cega

/-- **Rounding with natural numbers.** If `Q + 2 ^ g < P + 2 ^ (g - 1) + 2 ^ (63 + g)` and the
quotient `(P + 2 ^ (g - 1) + 2 ^ (63 + g) - Q) / 2 ^ g` is below `2 ^ 64 - 1`, then the rounded
difference `roundShift g (P - Q)` is below `2 ^ 63` in absolute value and the quotient is that
number plus `2 ^ 63`. -/
theorem natRound_spec {P Q g : ℕ} (hg : 1 ≤ g)
    (h₁ : Q + 2 ^ g < P + 2 ^ (g - 1) + 2 ^ (63 + g))
    (h₂ : (P + 2 ^ (g - 1) + 2 ^ (63 + g) - Q) / 2 ^ g < 2 ^ 64 - 1) :
    (roundShift g ((P : ℤ) - Q)).natAbs < 2 ^ 63 ∧
      (P + 2 ^ (g - 1) + 2 ^ (63 + g) - Q) / 2 ^ g =
        (roundShift g ((P : ℤ) - Q) + 2 ^ 63).toNat := by
  have hpow : (2 : ℕ) ^ g = 2 * 2 ^ (g - 1) := by rw [← pow_succ']; congr 1; omega
  rw [pow_add] at h₁ h₂ ⊢
  generalize hG : (2 : ℕ) ^ g = G at h₁ h₂ hpow ⊢
  generalize hG1 : (2 : ℕ) ^ (g - 1) = G1 at h₁ h₂ hpow ⊢
  have hGpos : 0 < G := by rw [← hG]; positivity
  unfold roundShift
  rw [hG1, hG]
  set X : ℤ := (P : ℤ) - Q + (G1 : ℤ) with hX
  have hsub : ((P + G1 + 2 ^ 63 * G - Q : ℕ) : ℤ) = X + 2 ^ 63 * G := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hdivN : (((P + G1 + 2 ^ 63 * G - Q) / G : ℕ) : ℤ) = X / G + 2 ^ 63 := by
    have hG0 : (G : ℤ) ≠ 0 := by exact_mod_cast hGpos.ne'
    rw [Int.natCast_ediv, hsub, mul_comm, Int.add_mul_ediv_left _ _ hG0]
  have hGz : (0 : ℤ) < G := by exact_mod_cast hGpos
  have hlo : -2 ^ 63 < X / G := by
    have h1 : (G : ℤ) - 2 ^ 63 * G < X := by
      have : ((Q + G : ℕ) : ℤ) < ((P + G1 + 2 ^ 63 * G : ℕ) : ℤ) := by exact_mod_cast h₁
      push_cast at this
      linarith
    have h3 := Int.lt_ediv_add_one_mul_self X hGz
    by_contra hc
    push Not at hc
    have : (X / G + 1) * G ≤ (1 - 2 ^ 63) * G := by
      apply mul_le_mul_of_nonneg_right (by linarith) hGz.le
    nlinarith
  have hhi : X / G < 2 ^ 63 := by
    have h4 : (((P + G1 + 2 ^ 63 * G - Q) / G : ℕ) : ℤ) < ((2 ^ 64 - 1 : ℕ) : ℤ) := by
      exact_mod_cast h₂
    have : (((P + G1 + 2 ^ 63 * G - Q) / G : ℕ) : ℤ) < 2 ^ 64 - 1 := by simpa using h4
    rw [hdivN] at this
    linarith
  refine ⟨by omega, ?_⟩
  rw [← hdivN, Int.toNat_natCast]

set_option exponentiation.threshold 600 in
/-- The weights of the runs of a frame pair of degrees below `100` whose biases pass the check
of `familyRow` add up to less than `2 ^ 423`. -/
theorem angularMomentWeight_lt {o : ℤ} {k : ModeKind} {l : ℕ} {k' : ModeKind} {l' : ℕ}
    {i j : Fin 3} (hl : l < 100) (hl' : l' < 100)
    (h : (angRuns o k l k' l' i j).all (fun r ↦ Nat.blt r.bw (2 ^ 495)) = true) :
    angularMomentWeight k l k' l' i j < 2 ^ 423 := by
  obtain ⟨c₁, -, c₃, c₄, c₅, c₆⟩ := table_rows hl
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆⟩ := table_rows hl'
  have hb {x : ℕ} (hx : Nat.mul (2 ^ (72 + 1)) x < 2 ^ 495) : x < 2 ^ 422 := by
    rw [Nat.mul_eq, show (2 : ℕ) ^ 495 = 2 ^ (72 + 1) * 2 ^ 422 by norm_num] at hx
    exact Nat.lt_of_mul_lt_mul_left hx
  have hsum {x y : ℕ} (hx : x < 2 ^ 422) (hy : y < 2 ^ 422) : x + y < 2 ^ 423 := by
    have : (2 : ℕ) ^ 423 = 2 ^ 422 + 2 ^ 422 := by norm_num
    omega
  rcases angularFactorKind_cases k i with h₁ | h₁ | h₁ <;>
    rcases angularFactorKind_cases k' j with h₂ | h₂ | h₂ <;>
    simp only [angRuns, h₁, h₂, c₁, c₃, c₄, c₅, c₆, d₁, d₂, d₃, d₄, d₅, d₆, angRun_rows,
      angRun_rows_rev, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      Nat.blt_eq, angRun_bw] at h <;>
    simp only [angularMomentWeight, collectedAngularSum, h₁, h₂, id, scaledWeight_conv] <;>
    first
    | exact hsum (hb h.1) (hb h.2)
    | exact Nat.two_pow_pos _

set_option exponentiation.threshold 600 in
/-- **What a row certifies.** For degrees below `100` and an expansion with the family `f` in the
entry `(i, j)`, a row `familyRow f` that is not `0` is the packed row of the values
`termFixed + 2 ^ 63` of the `150` angular functions, reversed; each value is below `2 ^ 63` in
absolute value and within `7` of `2 ^ 54` times the angular integral. This is level 8's
`angularPairCheck_spec` for any family. -/
theorem familyRow_spec {M L : ℕ} (Q : Expansion M L) {k : ModeKind} {l : ℕ} {k' : ModeKind}
    {l' : ℕ} {i j : Fin 3} (hl : l < 100) (hl' : l' < 100)
    (h : familyRow (Q.angular (compensationSlot i j)) k l k' l' i j ≠ 0) :
    familyRow (Q.angular (compensationSlot i j)) k l k' l' i j =
        packSlots 136 150 (fun q ↦
          (termFixed ((Q.angular (compensationSlot i j)).term (149 - q)) k l k' l' i j +
            2 ^ 63).toNat) ∧
      ∀ n < 150,
        |(termFixed ((Q.angular (compensationSlot i j)).term n) k l k' l' i j : ℝ)| < 2 ^ 63 ∧
        |(termFixed ((Q.angular (compensationSlot i j)).term n) k l k' l' i j : ℝ) -
          2 ^ 54 * Q.angularIntegral k l k' l' i j n| ≤ 7 := by
  set f := Q.angular (compensationSlot i j) with hfdef
  unfold familyRow at h ⊢
  simp only at h ⊢
  split_ifs at h ⊢ with hc
  swap
  · exact absurd rfl h
  rw [Bool.and_eq_true] at hc
  obtain ⟨hall, hchk⟩ := hc
  have hW := angularMomentWeight_lt hl hl' hall
  have hW74 : angularMomentWeight k l k' l' i j * 2 ^ (72 + 2) < 2 ^ 500 := by
    calc angularMomentWeight k l k' l' i j * 2 ^ (72 + 2) < 2 ^ 423 * 2 ^ (72 + 2) :=
          Nat.mul_lt_mul_of_pos_right hW (by positivity)
      _ ≤ 2 ^ 500 := by norm_num
  have hW500 : angularMomentWeight k l k' l' i j < 2 ^ 500 :=
    hW.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  have hpi : ((piFixed 71).toNat : ℤ) = piFixed 71 := Int.toNat_of_nonneg piFixed_pos.le
  -- the difference of the two parts is the unrounded value
  have hval (n : ℕ) (hn : n < 150) :
      (runsPos f.isSin f.offset (angRuns f.offset k l k' l' i j) n : ℤ) -
        runsNeg f.isSin f.offset (angRuns f.offset k l k' l' i j) n =
      termMomentRat 72 (f.term n) k l k' l' i j +
        piFixed 71 * termMomentPi (f.term n) k l k' l' i j := by
    rw [← collected_scaledRatFast_eq f k l k' l' i j hW74 hn,
      ← collected_scaledPiSparse_eq f k l k' l' i j hW500 n,
      ← pairValue_runsSum_runRat f i j hl hl' n, ← pairValue_runsSum_runPi f i j hl hl' n]
    simp only [runsPos, runsNeg, pairValue, Nat.add_eq, Nat.mul_eq]
    push_cast
    rw [hpi]
    ring
  have hg : 1 ≤ 20 + 2 * (l + l') := by omega
  have key (n : ℕ) (hn : n < 150) :
      (termFixed (f.term n) k l k' l' i j).natAbs < 2 ^ 63 ∧
        tValue f.isSin f.offset (20 + 2 * (l + l')) (angRuns f.offset k l k' l' i j) n =
          (termFixed (f.term n) k l k' l' i j + 2 ^ 63).toNat := by
    have hn' := natAll_spec hchk hn
    simp only [tCheck, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hn'
    obtain ⟨h₁, h₂⟩ := hn'
    have hr := natRound_spec hg h₁ h₂
    unfold termFixed
    rw [← hval n hn]
    exact ⟨hr.1, hr.2⟩
  refine ⟨packSlots_congr fun q _ ↦ (key (149 - q) (by omega)).2, fun n hn ↦ ⟨?_, ?_⟩⟩
  · have h63 : ((termFixed (f.term n) k l k' l' i j).natAbs : ℝ) < 2 ^ 63 := by
      exact_mod_cast (key n hn).1
    rwa [Nat.cast_natAbs, Int.cast_abs] at h63
  · have ha := Q.abs_termFixed_sub_le k (by omega : l ≤ 99) k' (by omega : l' ≤ 99) i j n
    refine ha.trans ?_
    rw [← angularWeightFast_eq]
    have hWle : (angularWeightFast k l k' l' i j : ℝ) ≤ 2 * (64 * 4 ^ l) * (64 * 4 ^ l') := by
      exact_mod_cast angularWeightFast_le hl hl'
    have hpos : (0 : ℝ) < 2 ^ (20 + 2 * (l + l')) := by positivity
    have e : (2 : ℝ) ^ (20 + 2 * (l + l')) = 2 ^ 20 * (4 ^ l * 4 ^ l') := by
      rw [pow_add, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_add]
    have : 793 * (angularWeightFast k l k' l' i j : ℝ) / 2 ^ (20 + 2 * (l + l')) ≤ 13 / 2 := by
      rw [div_le_iff₀ hpos, e]
      have h4 : (0 : ℝ) < 4 ^ l * 4 ^ l' := by positivity
      have hW' : (angularWeightFast k l k' l' i j : ℝ) ≤ 8192 * (4 ^ l * 4 ^ l') :=
        hWle.trans (le_of_eq (by ring))
      calc 793 * (angularWeightFast k l k' l' i j : ℝ) ≤ 793 * (8192 * (4 ^ l * 4 ^ l')) :=
            mul_le_mul_of_nonneg_left hW' (by norm_num)
        _ ≤ 13 / 2 * (2 ^ 20 * (4 ^ l * 4 ^ l')) := by
            have e1 : (793 : ℝ) * (8192 * (4 ^ l * 4 ^ l')) = 6496256 * (4 ^ l * 4 ^ l') := by
              ring
            have e2 : (13 / 2 : ℝ) * (2 ^ 20 * (4 ^ l * 4 ^ l')) = 6815744 * (4 ^ l * 4 ^ l') := by
              ring
            rw [e1, e2]
            linarith
    linarith

end Ball.Pairing

end NavierStokes.Nonuniqueness.Exact
