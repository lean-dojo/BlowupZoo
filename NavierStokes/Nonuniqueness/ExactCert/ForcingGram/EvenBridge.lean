/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.RowFinal
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.Assembly

/-!
# The 18 even fields against their cosine parts on the mesh `1212`

## Motivation

The two bounds of a row of the Gram matrix of the fields `F_j` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, p. 43) need the transported values of the 18 even inverse
fields at the rows of the mesh `1212` within a small error of the values of their cosine parts
(`ExactCert/ForcingGram/RowFinal.lean`, hypothesis `hx`). Level 8 proves this for every valid
program whose first stages pass their guard. Does it hold for the program of the rows of
(4.83), and with which error?

## The idea

The program `forcingKernel` has the data rows and the coefficient rows of
`Exact.Interaction.kernel`; only the mesh, its table and the second shift differ. So the field
data and the coefficient sums of the 18 fields are those of level 8, and level 8's bridge
applies at every row whose check passes, because the check tests the guard of the six first
stages. The error is level 8's `partError` with the grid `2⁻⁵⁶` of the parts and the stage
guard of this program; it is at most the budget `forcingEvenError = 8 · 10⁻⁹`
(`forcingFactorError_le`).

## Main results

The first for all programs; the others for the November data (one example).

* `LaurentKernel.abs_tableTransportedValues_sub_partVec_le` (all valid programs): level 8's
  bridge with the stage guards as one test and the parts written as cosine series.
* `forcingKernel_fieldData`: the data rows of the program are those of the 18 fields.
* `forcingFactorError`, `forcingPartError_le`, `forcingFactorError_le`: the closed error of the
  ten transported values, at most `forcingEvenError`.
* `abs_forcingEvenValue_sub_partVec_le`: at a row `j` whose check passes, the transported
  values of the 18 even fields at the nodes of the sine rule `612` are within
  `forcingEvenError` of the values of their parts: the hypothesis `hx` of
  `forcingRowForm_le_of_budget` and `forcingRowTrace₀_le_of_budget`.

## Relations

`LaurentKernel.abs_transportedValues_sub_partVec_le`, `partError`
(`Profile/FiniteRank/Laurent/Assembly.lean`, `Bridge.lean`); `transportedValues_eq_table`
(`Exact/Transport/TableValues.lean`); `Interaction.kernel_fieldData`, `Interaction.fieldRows`,
`Interaction.coeffSum`, `Interaction.coeffBound` (`ExactCert/Interaction/`);
`fieldCoeffSum_le_of_check` (`Profile/FiniteRank/InteractionTables.lean`);
`EvenInteraction.evenAngularRowsSound`, `EvenInteraction.angularT`
(`Profile/FiniteRank/EvenInteraction/Fields.lean`);
`forcingKernel_valid` (`ExactCert/ForcingGram/RowCheckInstance.lean`); `forcingKernel_lamRows`,
`forcingEvenError` (`ExactCert/ForcingGram/RowFinal.lean`); `forcingRowCheck_entries`
(`Exact/Transport/RowCheckSpec.lean`); `wordsSound_trigTableLiteral1212` (`TrigTable1212.lean`);
`orbitNode_eq` (`RowBound.lean`). The pattern is that of
`Interaction.partError_le_factorError` (`ExactCert/Interaction/Final.lean`).

## What stays open

Nothing here. The bridges of the two parts of the raw eigenfunction are in `EigenParts.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics CAS.Analysis Finset
open NavierStokes.SpectralProfile

/-- **Level 8's bridge of an even field, with the stage guards as one test.** For a valid
program whose six first stages at the node `a` pass their guard `gS`, the transported values of
the field `j` at `β = a π / (2N)` and every `θ` are within `partError` of the values of the
cosine parts on the grid `2^p`, written as cosine series. -/
theorem LaurentKernel.abs_tableTransportedValues_sub_partVec_le {K : LaurentKernel}
    {Dmax Lmax : ℕ} (hK : K.Valid Dmax Lmax) (hTL : K.T = 2 * K.L) (hN0 : 0 < K.N)
    (hlit : WordsSound K.N K.lit) {F : DecayingCoefficients K.M K.L} {j D : ℕ}
    (hF : K.FieldData F j D) (hj : j < K.F) {qΛ p : ℕ} (hlam : K.LamRows qΛ)
    (hp : p + K.r₂ + K.r₁ = 62 + D + qΛ) {a gS : ℕ} (hgS : gS < K.w₁)
    (hstage : K.stageGuards gS a = true) {Tang : ℕ → ℝ}
    (hTa : ∀ κ < 7, ∀ (l : Fin K.L) (θ : ℝ), |angularPart K.L κ (trigModes θ) l| ≤ Tang κ)
    (k : Fin 10) (θ : ℝ) :
    |tableTransportedValues F.velocityTrig ((a : ℝ) * Real.pi / (2 * K.N)) θ k -
      partVec (Real.sin θ)
        (fun v ↦ laurentCos K.T (fun i ↦ (K.cosPartVal a v j i : ℝ) / 2 ^ p) θ) k| ≤
      LaurentKernel.partError K F Tang D qΛ p Lmax (slotBias gS) k := by
  have hst : ∀ A < 3, ∀ βk : Bool,
      signedGuardCheck K.w₁ gS (K.F * K.L) (K.stageOne a A βk) = true := by
    simp only [LaurentKernel.stageGuards, Bool.and_eq_true] at hstage
    obtain ⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩ := hstage
    intro A hA βk
    interval_cases A <;> cases βk <;> assumption
  have h := LaurentKernel.abs_transportedValues_sub_partVec_le hK hTL hN0 hlit hF hj hlam hp
    hgS hst hTa k θ
  have hq : K.q = 2 * K.T + 1 := rfl
  have hc : (fun v ↦ K.partSeries p a j v θ) =
      fun v ↦ laurentCos K.T (fun i ↦ (K.cosPartVal a v j i : ℝ) / 2 ^ p) θ := by
    funext v
    unfold LaurentKernel.partSeries
    refine laurentCos_congr (fun i hi ↦ ?_) θ
    unfold LaurentKernel.cosPartReal
    rw [ite_eq_left (by omega)]
  rw [hc] at h
  exact h

end NavierStokes.Nonuniqueness.FiniteRank.Laurent

namespace NavierStokes.Nonuniqueness.Exact.November

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics CAS.Analysis Finset
open NavierStokes.Nonuniqueness.FiniteRank NavierStokes.Nonuniqueness.FiniteRank.Laurent
open NavierStokes.SpectralProfile

/-- The program of the rows of (4.83) has the cosine window `300`. -/
theorem forcingKernel_T : forcingKernel.T = 300 := rfl

/-- The program of the rows of (4.83) has `150` angular slots for each field. -/
theorem forcingKernel_L : forcingKernel.L = 150 := rfl

/-- The program of the rows of (4.83) shifts its first stage by `113` bits. -/
theorem forcingKernel_r₁ : forcingKernel.r₁ = 113 := rfl

/-- The data rows of the program of the rows of (4.83) are the numerators of the 18 even fields
over `2¹⁰³`: they are the data rows of `Exact.Interaction.kernel`. -/
theorem forcingKernel_fieldData (j : Fin 18) :
    forcingKernel.FieldData (rawInverseEven j) j 103 :=
  ⟨(Interaction.kernel_fieldData j).rad, (Interaction.kernel_fieldData j).pol,
    (Interaction.kernel_fieldData j).sw⟩

/-- The closed error of the ten transported values of an even field in the program of the rows
of (4.83): the coefficient sums against the errors of the stored words, and the two roundings
of the program, with the parts on the grid `2⁻⁵⁶`. -/
def forcingFactorError (v : ℕ) : ℝ :=
  (Interaction.coeffBound : ℝ) / 2 ^ 103 *
      (1 / 2 ^ 62 * (EvenInteraction.angularT (factorAngular v) : ℝ)) +
    (2 * (forcingKernel.T : ℝ) + 1) *
      ((forcingKernel.L : ℝ) * ((slotBias forcingStageGuard : ℕ) : ℝ) / 2 ^ (63 + 103 + 56) +
        (forcingKernel.L : ℝ) * ((2 ^ 64 : ℕ) : ℝ) * 2 ^ forcingKernel.r₁ /
          2 ^ (62 + 103 + 56) + 1 / 2 ^ 56)

/-- `forcingFactorError` bounds the error of each of the ten transported values of every even
field. -/
theorem forcingPartError_le (j : Fin 18) (v : Fin 10) :
    LaurentKernel.partError forcingKernel (rawInverseEven j)
      (fun κ ↦ (EvenInteraction.angularT κ : ℝ)) 103 56 56 (2 ^ 64)
      ((slotBias forcingStageGuard : ℕ) : ℝ) v ≤ forcingFactorError v := by
  unfold LaurentKernel.partError forcingFactorError
  gcongr
  exact fieldCoeffSum_le_of_check (Interaction.fieldRows j) (Interaction.coeffSum j) _ _

/-- The closed error of the transported values of an even field is at most the budget
`forcingEvenError = 8 · 10⁻⁹` (it is about `5.84 · 10⁻⁹` at most). -/
theorem forcingFactorError_le {v : ℕ} (hv : v < 10) :
    forcingFactorError v ≤ (forcingEvenError : ℝ) := by
  interval_cases v <;>
    norm_num [forcingFactorError, forcingEvenError, Interaction.coeffBound,
      EvenInteraction.angularT, factorAngular, slotBias, forcingStageGuard,
      Interaction.stageGuard, forcingKernel_T, forcingKernel_L, forcingKernel_r₁]

/-- **The 18 even fields against their cosine parts at a row whose check passes.** At the row
`j` of the period rule and every node of the sine rule `612`, each of the ten transported
values of each even field is within `forcingEvenError` of the value of its cosine parts on the
grid `2⁻⁵⁶`. The check tests the guard of the six first stages of the program. -/
theorem abs_forcingEvenValue_sub_partVec_le {j S : ℕ} (h : forcingRowCheckAt (j + 1) S = true)
    (i : Fin 18) (m : Fin (612 + 1)) (v : Fin 10) :
    |tableTransportedValues (rawInverseEven i).velocityTrig (orbitNode 1211 j)
        (m * Real.pi / (2 * (612 : ℕ))) v -
      partVec (Real.sin (m * Real.pi / (2 * (612 : ℕ))))
        (fun w ↦ laurentCos 300
          (fun q ↦ (forcingKernel.cosPartVal (j + 1) w i q : ℝ) / 2 ^ 56)
          (m * Real.pi / (2 * (612 : ℕ)))) v| ≤ forcingEvenError := by
  have h' : forcingRowCheck forcingKernel (eigenKernel forcingLamLit forcingMomentLit)
      forcingLayout forcingGuard eigenGuard forcingStageGuard eigenStageGuard
      (forcingFirst (j + 1))
      (zMoment (eigenKernel forcingLamLit forcingMomentLit).Wp
        (eigenKernel forcingLamLit forcingMomentLit).qp
        (eigenKernel forcingLamLit forcingMomentLit).c0
        (eigenKernel forcingLamLit forcingMomentLit).moment)
      (sinW 1212 trigTableLiteral1212 (j + 1)) (cosW 1212 trigTableLiteral1212 (j + 1))
      (j + 1) S = true := h
  obtain ⟨hst, -, -, -, -, -, -⟩ := forcingRowCheck_entries h'
  have hb := LaurentKernel.abs_tableTransportedValues_sub_partVec_le (p := 56)
    (Tang := fun κ ↦ (EvenInteraction.angularT κ : ℝ)) forcingKernel_valid (by decide)
    (by decide) wordsSound_trigTableLiteral1212 (forcingKernel_fieldData i) i.isLt
    forcingKernel_lamRows (by decide) (by decide) hst
    EvenInteraction.evenAngularRowsSound.part_le v (m * Real.pi / (2 * (612 : ℕ)))
  rw [orbitNode_eq]
  exact (hb.trans (forcingPartError_le i v)).trans (forcingFactorError_le v.isLt)

end NavierStokes.Nonuniqueness.Exact.November
