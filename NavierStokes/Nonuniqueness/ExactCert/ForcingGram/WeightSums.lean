/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights00
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights01
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights02
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights03
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights04
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights05
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights06
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights07
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights08
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights09
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights10
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights11
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights12
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights13
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights14
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights15
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights16
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights17
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights18
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights19
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights20
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights21
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights22
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights23
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights24
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights25
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights26
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights27
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights28
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights29
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights30
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights31
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights32
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights33
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights34
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights35
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights36
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Weights37
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.TrigTable1212
public import NavierStokes.Nonuniqueness.Exact.Transport.OrbitWeights

/-!
# The weights of the 1,211 rows of the Gram matrix of the fields `F_j^U`

## Motivation

The bound of the Gram form of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) from its rows (`Exact/Transport/ForcingEven.lean`) takes, for each
row `j < 1211` of the period rule with `4848` nodes, numbers `a j ≥ w⁺_j + 2 max(w⁻_j, 0)` and
`b j ≥ 8 max(w⁻_j, 0)`. Which numbers, and are they above the weights?

## The idea

The 38 modules `Weights00.lean` to `Weights37.lean` store two numerators over
`2⁸⁰` for each row and let the kernel test them. Here they are read as two functions of the row, the
tests are restated for all rows, and `orbitWeights_le_of_check` turns them into the two bounds,
with the checked table of the mesh `1212`.

## Main results

All for one example, the rule with `4848` nodes on the period.

* `forcingWeightA j`, `forcingWeightB j`: the stored numerators of the row `j`.
* `forcingWeights_check`: every row `j < 1211` passes `orbitWeightCheck`.
* `forcingWeights_le`: for `j < 1211`, `w⁺_j + 2 max(w⁻_j, 0) ≤ forcingWeightA j / 2⁸⁰` and
  `8 max(w⁻_j, 0) ≤ forcingWeightB j / 2⁸⁰`, the hypotheses `ha`, `hb` of
  `integral_norm_sq_sum_smul_forcingEven_le_of_rows` for `H = 1211`.

## Relations

`orbitWeights_le_of_check` (`Exact/Transport/OrbitWeights.lean`); `trigTableWords1212_eq`
(`TrigTable1212.lean`); `orbitPlusWeight`, `orbitMinusWeight` (staged,
`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/PeriodOrbitForm.lean`).

## What stays open

The bounds of the forms of the rows and of the traces, the other hypotheses of the bound of the
Gram form, are not proved here. They follow from the checks of the rows (`RowFinal.lean`,
`Final.lean`), and (4.83) is `even_forcing_le` (`EvenForcingBound.lean`).
Written by `Computation/Exact/generate-forcing-weights.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics PDE.Analysis NavierStokes.Nonuniqueness.Exact.Transport

/-- The stored numerator over `2⁸⁰` of the weight `a` of the row `j`: entry `j % 32` of the
list of the module `j / 32`. -/
def forcingWeightA (j : ℕ) : ℕ := List.getD (List.getD [
  forcingWeightAs00, forcingWeightAs01, forcingWeightAs02, forcingWeightAs03, forcingWeightAs04,
  forcingWeightAs05, forcingWeightAs06, forcingWeightAs07, forcingWeightAs08, forcingWeightAs09,
  forcingWeightAs10, forcingWeightAs11, forcingWeightAs12, forcingWeightAs13, forcingWeightAs14,
  forcingWeightAs15, forcingWeightAs16, forcingWeightAs17, forcingWeightAs18, forcingWeightAs19,
  forcingWeightAs20, forcingWeightAs21, forcingWeightAs22, forcingWeightAs23, forcingWeightAs24,
  forcingWeightAs25, forcingWeightAs26, forcingWeightAs27, forcingWeightAs28, forcingWeightAs29,
  forcingWeightAs30, forcingWeightAs31, forcingWeightAs32, forcingWeightAs33, forcingWeightAs34,
  forcingWeightAs35, forcingWeightAs36, forcingWeightAs37] (j / 32) []) (j % 32) 0

/-- The stored numerator over `2⁸⁰` of the weight `b` of the row `j`. -/
def forcingWeightB (j : ℕ) : ℕ := List.getD (List.getD [
  forcingWeightBs00, forcingWeightBs01, forcingWeightBs02, forcingWeightBs03, forcingWeightBs04,
  forcingWeightBs05, forcingWeightBs06, forcingWeightBs07, forcingWeightBs08, forcingWeightBs09,
  forcingWeightBs10, forcingWeightBs11, forcingWeightBs12, forcingWeightBs13, forcingWeightBs14,
  forcingWeightBs15, forcingWeightBs16, forcingWeightBs17, forcingWeightBs18, forcingWeightBs19,
  forcingWeightBs20, forcingWeightBs21, forcingWeightBs22, forcingWeightBs23, forcingWeightBs24,
  forcingWeightBs25, forcingWeightBs26, forcingWeightBs27, forcingWeightBs28, forcingWeightBs29,
  forcingWeightBs30, forcingWeightBs31, forcingWeightBs32, forcingWeightBs33, forcingWeightBs34,
  forcingWeightBs35, forcingWeightBs36, forcingWeightBs37] (j / 32) []) (j % 32) 0

/-- An entry of a list of lists at the index `S t + r`, `r < S`, read by quotient and
remainder, is the entry `r` of the list `t`. -/
theorem getD_getD_div_mod {α : Type} (L : List (List α)) (d : α) {S t r : ℕ} (hS : 0 < S)
    (hr : r < S) :
    (L.getD ((S * t + r) / S) []).getD ((S * t + r) % S) d = (L.getD t []).getD r d := by
  rw [Nat.mul_add_div hS, Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hr]

/-- **Every row passes the kernel test with its stored numerators.** -/
theorem forcingWeights_check : ∀ j < 1211,
    orbitWeightCheck 1212 trigTableLiteral1212 20 (2 ^ 80) j (forcingWeightA j)
      (forcingWeightB j) = true := by
  intro j hj
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 32 ∧ j = 32 * t + r :=
    ⟨j / 32, j % 32, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod j 32).symm⟩
  have ht : t < 38 := by omega
  rw [forcingWeightA, forcingWeightB, getD_getD_div_mod _ _ (by norm_num) hr,
    getD_getD_div_mod _ _ (by norm_num) hr]
  interval_cases t
  · exact forcingWeights_check00 r hr
  · exact forcingWeights_check01 r hr
  · exact forcingWeights_check02 r hr
  · exact forcingWeights_check03 r hr
  · exact forcingWeights_check04 r hr
  · exact forcingWeights_check05 r hr
  · exact forcingWeights_check06 r hr
  · exact forcingWeights_check07 r hr
  · exact forcingWeights_check08 r hr
  · exact forcingWeights_check09 r hr
  · exact forcingWeights_check10 r hr
  · exact forcingWeights_check11 r hr
  · exact forcingWeights_check12 r hr
  · exact forcingWeights_check13 r hr
  · exact forcingWeights_check14 r hr
  · exact forcingWeights_check15 r hr
  · exact forcingWeights_check16 r hr
  · exact forcingWeights_check17 r hr
  · exact forcingWeights_check18 r hr
  · exact forcingWeights_check19 r hr
  · exact forcingWeights_check20 r hr
  · exact forcingWeights_check21 r hr
  · exact forcingWeights_check22 r hr
  · exact forcingWeights_check23 r hr
  · exact forcingWeights_check24 r hr
  · exact forcingWeights_check25 r hr
  · exact forcingWeights_check26 r hr
  · exact forcingWeights_check27 r hr
  · exact forcingWeights_check28 r hr
  · exact forcingWeights_check29 r hr
  · exact forcingWeights_check30 r hr
  · exact forcingWeights_check31 r hr
  · exact forcingWeights_check32 r hr
  · exact forcingWeights_check33 r hr
  · exact forcingWeights_check34 r hr
  · exact forcingWeights_check35 r hr
  · exact forcingWeights_check36 r hr
  · exact forcingWeights_check37 r (by omega)

/-- **The stored numbers are above the weights of the orbits.** For every row `j < 1211` of the
rule with `4848` nodes on the period: `w⁺_j + 2 max(w⁻_j, 0) ≤ forcingWeightA j / 2⁸⁰` and
`8 max(w⁻_j, 0) ≤ forcingWeightB j / 2⁸⁰`. -/
theorem forcingWeights_le {j : ℕ} (hj : j < 1211) :
    orbitPlusWeight 1211 j + 2 * max (orbitMinusWeight 1211 j) 0 ≤
        (forcingWeightA j : ℝ) / ((2 ^ 80 : ℕ) : ℝ) ∧
      8 * max (orbitMinusWeight 1211 j) 0 ≤ (forcingWeightB j : ℝ) / ((2 ^ 80 : ℕ) : ℝ) :=
  orbitWeights_le_of_check (H := 1211) (lit := trigTableLiteral1212) (g := 20) rfl
    trigTableWords1212_eq hj (by norm_num) (forcingWeights_check j hj)

end NavierStokes.Nonuniqueness.Exact.November
