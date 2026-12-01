/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.CertCell.AssemblyModelLabels
public import NavierStokes.Unforced.CertCell.CrossWaveBound
public import NavierStokes.Unforced.CertCell.StretchTripleBound
public import NavierStokes.Unforced.CertCell.AssemblyCrossWaveTraceFreeProof
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Assembly
import PDE.Analysis.Scalar.Powers
import PDE.Analysis.Scalar.Powers.Basic
import PDE.Analysis.Scalar.Sums

/-!
# The cross terms with unresolved partner modes: the pointwise bound by group charges

The model of the given field couples a resolved mode `ι` of a cell to modes `ι + β` outside the
resolved modes and the band. We prove `Breakdown.CertCell.Assembly.Internal.groupCrossBound`: under
`PotentialConditions`, if the groups cover these pairs, then at a point of a cell twice the norm of
the sum of the cross terms is at most `∑ i, (β_i ∑ groupCharge_i(X_ι) + β_i⁻¹ ∑
groupCharge_i(Y_ι'))`. `Breakdown.CertCell.Assembly.groupStageHolds` in
`NavierStokes.Unforced.CertCell.AssemblyPotentialGroupsStage` integrates it over the cell.

## Motivation

The model of the given field couples a resolved mode `ι` of a cell to modes `ι + β` that the
cell neither resolves nor keeps in its band. These cross terms cannot enter the cell form.
The potential stage bounds them by charges on the two modes, organized in groups. This module
proves the bound at a point of the cell. It serves the cell layer (question `unforced`), in
the group stage of the potential stage.

## The idea

A group has a set of resolved modes, a set of partner modes and a set of harmonics of the
model with one common time shift. The harmonics are the azimuthal modes `n` of a cross wave:
finitely many modes of the strain and of the vorticity gradient whose sums with the phases
`e^{i n m θ}` are bounded in operator norm, uniformly in the angle `θ`, by `σ` and `γ`. For
such a wave the sum `∑ stretch_n(x_{n₁}, x'_{n₁+n})` is a convolution in the azimuthal
index, and with a balance `β > 0` it satisfies
`2 |sum| ≤ β ∑ charge(x) + β⁻¹ ∑ charge(x')`, where
`charge(a, g) = σ |curl g|² + (κ/2) γ (ℓ |g|² + |a|²/ℓ)`. The constant is `κ = √(9/2)` in
general and `κ = √(7/2)` when the vorticity gradient of the wave has trace zero. The bound is
applied on each slice of labels with a fixed second index and summed over the slices. The
conditions of the stage put every cross pair in exactly one group, so the double sum over
`ι` and `β` can be reordered by groups.

## Main results

* **all** `Breakdown.CertCell.Assembly.Internal.groupCrossBound`: under `PotentialConditions`,
  at a point of a cell, let `B` be a finite set of harmonics that contains the harmonics of
  all groups, such that every pair of a resolved `ι` and a `β ∈ B` with `-β` a model label
  and `ι + β` neither resolved nor in the band lies in a group, and let the harmonics of
  different groups be disjoint. Then twice the norm of the sum over these pairs of the model
  form of `β` at `X_ι` and the conjugate of `Y_{ι+β}` is at most
  `∑ i, (β_i ∑ groupCharge_i(X_ι) + β_i⁻¹ ∑ groupCharge_i(Y_ι'))`, with `ι` in the resolved
  modes of group `i` and `ι'` in its partners that are neither resolved nor in the band.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.groupWaveBound`: the same bound for one
  valid cross wave entry, a time shift `s`, finite sets of labels `M` and `P'` and
  `κ ∈ {√(7/2), √(9/2)}`, with the trace condition when `κ = √(7/2)`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.sliceWaveBound`,
  `Breakdown.CertCell.Assembly.Internal.sliceWaveBoundClass`: the bound for one slice, that
  is for families indexed by the azimuthal index alone, with `κ = √(9/2)` and with either
  constant.
* **all** `Breakdown.CertCell.Assembly.Internal.sesq_couplingModel`: under
  `PotentialConditions`, on the rectangle of a cell the real part of
  `⟨U, couplingModel α p U'⟩` is the real part of the model form of the harmonic `-α` at `U`
  and the conjugate of `U'`.
* **all** `Breakdown.CertCell.Assembly.Internal.groupModelTriple_eq`,
  `Breakdown.CertCell.Assembly.Internal.groupWave_traceFree`,
  `Breakdown.CertCell.Assembly.Internal.modelTriple_off_model`: the model form at a harmonic
  of a group is the stretch form of the cross wave of the group; the trace condition holds
  for a group with `κ = √(7/2)`; the model form vanishes at a harmonic `β` with `-β` not a
  model label.

There are 13 further lemmas, among them `splitCharge_nonneg`, `classCharge_group`,
`sum_slices`, `modelTriple_swap` and `labelHarmonic_neg`. The remaining public declarations
of the module are not used by any headline theorem and are not listed.

## Relations

The module uses the cross wave bounds of `NavierStokes.Unforced.CertCell.CrossWaveBound`,
`NavierStokes.Unforced.CertCell.StretchTripleBound` and
`NavierStokes.Unforced.CertCell.AssemblyCrossWaveTraceFreeProof`, and
`Breakdown.CertCell.Assembly.modelPlaneValues_eq_zero_of_not_mem` of
`NavierStokes.Unforced.CertCell.AssemblyModelLabels`.
`NavierStokes.Unforced.CertCell.AssemblyPotentialGroupsStage` integrates
`Breakdown.CertCell.Assembly.Internal.groupCrossBound` over the cell to prove
`Breakdown.CertCell.Assembly.groupStageHolds`.

The module uses the shared lemmas `PDE.Analysis.sum_ite_eq_sum_fin_of_cover` of
`PDE.Analysis.Scalar.Sums`.

## What stays open

That the groups cover the cross pairs, that each group is a valid cross wave with the stated
bounds, and the trace condition are hypotheses, fields of `PotentialConditions`. A cell
system supplies them.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Matrix
open scoped ComplexOrder

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus

variable {k : ℕ} {C : Type} {nE nM : ℕ}

theorem crossCharge_eq_classCharge (σc γc ℓ : ℝ) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) :
    Bridge.crossCharge σc γc ℓ a g = Bridge.classCharge (Real.sqrt (9 / 2)) σc γc ℓ a g := by
  unfold Bridge.crossCharge Bridge.classCharge
  rw [half_sqrt_nine_halves]

theorem classCharge_nonneg {κ σc γc ℓ : ℝ} (hκ : 0 ≤ κ) (hσ : 0 ≤ σc) (hγ : 0 ≤ γc) (hℓ : 0 < ℓ)
    (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) : 0 ≤ Bridge.classCharge κ σc γc ℓ a g := by
  have e : Bridge.classCharge κ σc γc ℓ a g = splitCharge σc (κ / 2 * γc * ℓ) (κ / 2 * γc / ℓ) a g := by
    unfold Bridge.classCharge splitCharge
    ring
  rw [e]
  exact splitCharge_nonneg hσ (by positivity) (by positivity) a g

theorem classCharge_group {V : Type} (P : PotentialData V) (i : Fin P.groupCount) (a : Fin 3 → ℂ)
    (g : Fin 3 × Fin 3 → ℂ) :
    Bridge.classCharge (P.groupKappa i) (P.groupStrain i) (P.groupGrad i) P.length a g = groupCharge P i a g := by
  unfold Bridge.classCharge groupCharge splitCharge
  ring

/-- The cross terms of one slice of a cross wave are bounded by the charges of the two families. For
a valid cross wave entry `W` (`Breakdown.CertCell.Bridge.IsCrossWaveEntry`), a point `p` of its
region and families `x`, `x'` indexed by the azimuthal index, twice the norm of the sum over
`n₁ ∈ A` and the wave modes `n` with `n₁ + n ∈ A'` of `Breakdown.CertCell.Bridge.stretchTriple` at
`x n₁` and the conjugate of `x' (n₁ + n)` is at most `W.balance ∑ crossCharge (x n₁) + W.balance⁻¹ ∑
crossCharge (x' n₂)`. The proof is `Breakdown.CertCell.Bridge.crossWaveBound` applied to
`Breakdown.CertCell.Bridge.stretchTripleBound` and the bounds of `W`, after the sum is reordered. -/
theorem sliceWaveBound (W : Bridge.CrossWaveEntry) (hW : Bridge.IsCrossWaveEntry W) (p : ℝ × ℝ)
    (hp : p ∈ W.region) (A A' : Finset ℤ) (x x' : ℤ → (Fin 3 → ℂ) × (Fin 3 × Fin 3 → ℂ)) :
    2 * ‖∑ n₁ ∈ A, ∑ n ∈ W.waveModes, if n₁ + n ∈ A' then
        Bridge.stretchTriple (W.strainMode n p) (W.vorticityGradMode n p) (x n₁).1 (x n₁).2
          (star (x' (n₁ + n)).1) (star (x' (n₁ + n)).2) else 0‖
      ≤ W.balance * ∑ n₁ ∈ A, Bridge.crossCharge W.strainBound W.vorticityGradBound W.length (x n₁).1 (x n₁).2
        + W.balance⁻¹ * ∑ n₂ ∈ A', Bridge.crossCharge W.strainBound W.vorticityGradBound W.length
          (x' n₂).1 (x' n₂).2 := by
  have h := Bridge.crossWaveBound Bridge.stretchTripleBound W.azimuthOrder A A' W.waveModes x x'
    (fun n => W.strainMode n p) (fun n => W.vorticityGradMode n p) W.strainBound W.vorticityGradBound
    W.length W.balance hW.order_pos hW.strainBound_nonneg hW.vorticityGradBound_nonneg hW.length_pos
    hW.balance_pos (hW.strain_majorant p hp) (hW.vorticityGrad_majorant p hp)
  have e : (∑ n ∈ W.waveModes, ∑ n₁ ∈ A, ∑ n₂ ∈ A', if n + n₁ = n₂ then
        Bridge.stretchTriple (W.strainMode n p) (W.vorticityGradMode n p) (x n₁).1 (x n₁).2
          (star (x' n₂).1) (star (x' n₂).2) else 0)
      = ∑ n₁ ∈ A, ∑ n ∈ W.waveModes, if n₁ + n ∈ A' then
        Bridge.stretchTriple (W.strainMode n p) (W.vorticityGradMode n p) (x n₁).1 (x n₁).2
          (star (x' (n₁ + n)).1) (star (x' (n₁ + n)).2) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n₁ _ => Finset.sum_congr rfl (fun n _ => ?_))
    rw [Finset.sum_ite_eq, add_comm n n₁]
  rw [← e]
  exact h

/-- The slice bound of a cross wave holds with either constant `κ = √(7/2)` or `κ = √(9/2)`. The
statement is that of `Breakdown.CertCell.Assembly.Internal.sliceWaveBound` with
`Breakdown.CertCell.Bridge.classCharge` at `κ` in place of `Breakdown.CertCell.Bridge.crossCharge`,
and for `κ = √(7/2)` it assumes that the vorticity gradient of the wave has trace zero at every
angle. For `κ = √(7/2)` the proof is `Breakdown.CertCell.Bridge.crossWaveTraceFreeBound`, and for
`κ = √(9/2)` it is `Breakdown.CertCell.Assembly.Internal.sliceWaveBound`, because `crossCharge` is
`classCharge` with `κ = √(9/2)`. -/
theorem sliceWaveBoundClass (W : Bridge.CrossWaveEntry) (hW : Bridge.IsCrossWaveEntry W) (p : ℝ × ℝ)
    (hp : p ∈ W.region) (κ : ℝ) (hκ : κ = Real.sqrt (7 / 2) ∨ κ = Real.sqrt (9 / 2))
    (htr : κ = Real.sqrt (7 / 2) → ∀ θ, ∑ j : Fin 3, ∑ n ∈ W.waveModes,
      Bridge.azimuthPhase W.azimuthOrder n θ * curlGradOfSecondDeriv (W.vorticityGradMode n p) (j, j) = 0)
    (A A' : Finset ℤ) (x x' : ℤ → (Fin 3 → ℂ) × (Fin 3 × Fin 3 → ℂ)) :
    2 * ‖∑ n₁ ∈ A, ∑ n ∈ W.waveModes, if n₁ + n ∈ A' then
        Bridge.stretchTriple (W.strainMode n p) (W.vorticityGradMode n p) (x n₁).1 (x n₁).2
          (star (x' (n₁ + n)).1) (star (x' (n₁ + n)).2) else 0‖
      ≤ W.balance * ∑ n₁ ∈ A, Bridge.classCharge κ W.strainBound W.vorticityGradBound W.length (x n₁).1 (x n₁).2
        + W.balance⁻¹ * ∑ n₂ ∈ A', Bridge.classCharge κ W.strainBound W.vorticityGradBound W.length
          (x' n₂).1 (x' n₂).2 := by
  rcases hκ with rfl | rfl
  · have h := Bridge.crossWaveTraceFreeBound W.azimuthOrder A A' W.waveModes x x'
      (fun n => W.strainMode n p) (fun n => W.vorticityGradMode n p) W.strainBound W.vorticityGradBound
      W.length W.balance hW.order_pos hW.strainBound_nonneg hW.vorticityGradBound_nonneg hW.length_pos
      hW.balance_pos (hW.strain_majorant p hp) (hW.vorticityGrad_majorant p hp) (htr rfl)
    have e : (∑ n ∈ W.waveModes, ∑ n₁ ∈ A, ∑ n₂ ∈ A', if n + n₁ = n₂ then
          Bridge.stretchTriple (W.strainMode n p) (W.vorticityGradMode n p) (x n₁).1 (x n₁).2
            (star (x' n₂).1) (star (x' n₂).2) else 0)
        = ∑ n₁ ∈ A, ∑ n ∈ W.waveModes, if n₁ + n ∈ A' then
          Bridge.stretchTriple (W.strainMode n p) (W.vorticityGradMode n p) (x n₁).1 (x n₁).2
            (star (x' (n₁ + n)).1) (star (x' (n₁ + n)).2) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun n₁ _ => Finset.sum_congr rfl (fun n _ => ?_))
      rw [Finset.sum_ite_eq, add_comm n n₁]
    rw [← e]
    exact h
  · simp only [← crossCharge_eq_classCharge]
    exact sliceWaveBound W hW p hp A A' x x'

/-- The cross terms of a cross wave with a time shift are bounded by the charges of both families.
For a valid cross wave entry `W` at a point of its region and `κ` as in
`Breakdown.CertCell.Assembly.Internal.sliceWaveBoundClass`, twice the norm of the stretch sum over
`ι ∈ M` and partners `(ι.1 + n, ι.2 + s) ∈ P'`, `n` a wave mode, is at most the balance of `W` times
the charges `classCharge κ` of `X` on `M` plus its inverse times those of `Y` on `P'`. The proof
applies `Breakdown.CertCell.Assembly.Internal.sliceWaveBoundClass` on each slice of labels with a
fixed second index and sums over the slices. -/
theorem groupWaveBound (W : Bridge.CrossWaveEntry) (hW : Bridge.IsCrossWaveEntry W) (p : ℝ × ℝ)
    (hp : p ∈ W.region) (κ : ℝ) (hκ : κ = Real.sqrt (7 / 2) ∨ κ = Real.sqrt (9 / 2))
    (htr : κ = Real.sqrt (7 / 2) → ∀ θ, ∑ j : Fin 3, ∑ n ∈ W.waveModes,
      Bridge.azimuthPhase W.azimuthOrder n θ * curlGradOfSecondDeriv (W.vorticityGradMode n p) (j, j) = 0) (s : ℤ) (M P' : Finset (ℤ × ℤ)) (X Y : ℤ × ℤ → (Fin 3 → ℂ) × (Fin 3 × Fin 3 → ℂ)) :
    2 * ‖∑ ι ∈ M, ∑ n ∈ W.waveModes, if (ι.1 + n, ι.2 + s) ∈ P' then
        Bridge.stretchTriple (W.strainMode n p) (W.vorticityGradMode n p) (X ι).1 (X ι).2
          (star (Y (ι.1 + n, ι.2 + s)).1) (star (Y (ι.1 + n, ι.2 + s)).2) else 0‖
      ≤ W.balance * ∑ ι ∈ M, Bridge.classCharge κ W.strainBound W.vorticityGradBound W.length (X ι).1 (X ι).2
        + W.balance⁻¹ * ∑ ι ∈ P', Bridge.classCharge κ W.strainBound W.vorticityGradBound W.length
          (Y ι).1 (Y ι).2 := by
  set cc := Bridge.classCharge κ W.strainBound W.vorticityGradBound W.length with hcc
  have hcc0 : ∀ a g, 0 ≤ cc a g := fun a g =>
    classCharge_nonneg (nonneg_of_eq_sqrt_or_eq_sqrt hκ) hW.strainBound_nonneg hW.vorticityGradBound_nonneg hW.length_pos a g
  set L := M.image Prod.snd with hL
  have hA' : ∀ l m, m ∈ (P'.filter (fun ι => ι.2 = l + s)).image Prod.fst ↔ (m, l + s) ∈ P' := by
    intro l m
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨ha, ha2⟩, rfl⟩
      rw [← ha2]
      exact ha
    · intro h
      exact ⟨(m, l + s), ⟨h, rfl⟩, rfl⟩
  have hslice : ∀ l, 2 * ‖∑ n₁ ∈ (M.filter (fun ι => ι.2 = l)).image Prod.fst, ∑ n ∈ W.waveModes,
        if ((n₁, l).1 + n, (n₁, l).2 + s) ∈ P' then
        Bridge.stretchTriple (W.strainMode n p) (W.vorticityGradMode n p) (X (n₁, l)).1 (X (n₁, l)).2
          (star (Y ((n₁, l).1 + n, (n₁, l).2 + s)).1) (star (Y ((n₁, l).1 + n, (n₁, l).2 + s)).2) else 0‖
      ≤ W.balance * ∑ n₁ ∈ (M.filter (fun ι => ι.2 = l)).image Prod.fst, cc (X (n₁, l)).1 (X (n₁, l)).2
        + W.balance⁻¹ * ∑ n₂ ∈ (P'.filter (fun ι => ι.2 = l + s)).image Prod.fst,
          cc (Y (n₂, l + s)).1 (Y (n₂, l + s)).2 := by
    intro l
    have h := sliceWaveBoundClass W hW p hp κ hκ htr ((M.filter (fun ι => ι.2 = l)).image Prod.fst)
      ((P'.filter (fun ι => ι.2 = l + s)).image Prod.fst) (fun n₁ => X (n₁, l)) (fun n₂ => Y (n₂, l + s))
    simp only [hA'] at h
    exact h
  rw [← sum_image_snd_sum_image_fst M, ← sum_image_snd_sum_image_fst M]
  calc 2 * ‖∑ l ∈ L, ∑ n₁ ∈ (M.filter (fun ι => ι.2 = l)).image Prod.fst, ∑ n ∈ W.waveModes,
        if ((n₁, l).1 + n, (n₁, l).2 + s) ∈ P' then
        Bridge.stretchTriple (W.strainMode n p) (W.vorticityGradMode n p) (X (n₁, l)).1 (X (n₁, l)).2
          (star (Y ((n₁, l).1 + n, (n₁, l).2 + s)).1) (star (Y ((n₁, l).1 + n, (n₁, l).2 + s)).2) else 0‖
      ≤ ∑ l ∈ L, 2 * ‖∑ n₁ ∈ (M.filter (fun ι => ι.2 = l)).image Prod.fst, ∑ n ∈ W.waveModes,
        if ((n₁, l).1 + n, (n₁, l).2 + s) ∈ P' then
        Bridge.stretchTriple (W.strainMode n p) (W.vorticityGradMode n p) (X (n₁, l)).1 (X (n₁, l)).2
          (star (Y ((n₁, l).1 + n, (n₁, l).2 + s)).1) (star (Y ((n₁, l).1 + n, (n₁, l).2 + s)).2) else 0‖ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ ≤ ∑ l ∈ L, (W.balance * ∑ n₁ ∈ (M.filter (fun ι => ι.2 = l)).image Prod.fst, cc (X (n₁, l)).1 (X (n₁, l)).2
        + W.balance⁻¹ * ∑ n₂ ∈ (P'.filter (fun ι => ι.2 = l + s)).image Prod.fst,
          cc (Y (n₂, l + s)).1 (Y (n₂, l + s)).2) := Finset.sum_le_sum (fun l _ => hslice l)
    _ ≤ W.balance * ∑ l ∈ L, ∑ n₁ ∈ (M.filter (fun ι => ι.2 = l)).image Prod.fst, cc (X (n₁, l)).1 (X (n₁, l)).2
        + W.balance⁻¹ * ∑ ι ∈ P', cc (Y ι).1 (Y ι).2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hW.balance_pos.le))
        exact sum_sum_image_fst_le_sum P' L s (fun ι => cc (Y ι).1 (Y ι).2) (fun ι _ => hcc0 _ _)

theorem groupWave_traceFree (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (A : AssemblyEntry D R)
    (P : CouplingEntries D R) {states : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop} (hP : PotentialConditions D R A P states) (K : Fin D.mesh.count)
    (i : Fin (P.potential K).groupCount) (hκ : (P.potential K).groupKappa i = Real.sqrt (7 / 2)) (p : ℝ × ℝ) :
    ∀ θ, ∑ j : Fin 3, ∑ n ∈ ((P.potential K).groupWave i).waveModes,
      Bridge.azimuthPhase ((P.potential K).groupWave i).azimuthOrder n θ
        * curlGradOfSecondDeriv (((P.potential K).groupWave i).vorticityGradMode n p) (j, j) = 0 := by
  obtain ⟨-, ho, -, -, -, -, -, -, -, -, htr⟩ := hP.group_wave K i
  rw [ho]
  exact htr hκ p

theorem groupModelTriple_eq (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (A : AssemblyEntry D R)
    (P : CouplingEntries D R) {states : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop} (hP : PotentialConditions D R A P states) (K : Fin D.mesh.count)
    (i : Fin (P.potential K).groupCount) (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect) (n : ℤ)
    (x : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (x' : Fin 3 → ℂ) (g' : Fin 3 × Fin 3 → ℂ) :
    modelTriple (fun a b => D.model.strain.planeValue D.mesh.box K (n, (P.potential K).groupShift i) a b p)
        (fun a b => D.model.vorticityGrad.planeValue D.mesh.box K (n, (P.potential K).groupShift i) a b p)
        x g x' g'
      = Bridge.stretchTriple (((P.potential K).groupWave i).strainMode n p)
          (((P.potential K).groupWave i).vorticityGradMode n p) x g x' g' := by
  obtain ⟨-, -, -, -, -, -, -, -, hs, hv, -⟩ := hP.group_wave K i
  have e1 : (fun a b => D.model.strain.planeValue D.mesh.box K (n, (P.potential K).groupShift i) a b p)
      = fun a b => (((P.potential K).groupWave i).strainMode n p (a, b)
          + ((P.potential K).groupWave i).strainMode n p (b, a)) / 2 := by
    funext a b
    rw [hs n p a b, hs n p b a, hP.model_strain_symmetric K _ b a p hp]
    ring
  have e2 : (fun a b => D.model.vorticityGrad.planeValue D.mesh.box K (n, (P.potential K).groupShift i) a b p)
      = fun a b => curlGradOfSecondDeriv (((P.potential K).groupWave i).vorticityGradMode n p) (a, b) := by
    funext a b
    rw [hv n p a b]
  rw [e1, e2]
  rfl

theorem modelTriple_off_model (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (A : AssemblyEntry D R)
    (P : CouplingEntries D R) {states : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop} (hP : PotentialConditions D R A P states) (K : Fin D.mesh.count) (β : ℤ × ℤ)
    (hm : -β ∉ modelLabels D K) (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect)
    (x : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (y : Fin 3 → ℂ) (h : Fin 3 × Fin 3 → ℂ) :
    modelTriple (fun a b => D.model.strain.planeValue D.mesh.box K β a b p)
      (fun a b => D.model.vorticityGrad.planeValue D.mesh.box K β a b p) x g y h = 0 := by
  obtain ⟨-, -, hS, hG⟩ := (hP.cell_conditions.model_split K).model_conj_closed
  have hz := modelPlaneValues_eq_zero_of_not_mem D K (-β) (hP.velocity_off_labels K (-β))
    (hP.vorticity_off_labels K (-β)) (hP.strain_off_labels K (-β)) (hP.vorticity_grad_off_labels K (-β)) hm p hp
  have e1 : (fun a b => D.model.strain.planeValue D.mesh.box K β a b p) = fun _ _ => 0 := by
    funext a b
    rw [← neg_neg β, planeValue_neg _ _ hS, hz.2.2.1 a b, map_zero]
  have e2 : (fun a b => D.model.vorticityGrad.planeValue D.mesh.box K β a b p) = fun _ _ => 0 := by
    funext a b
    rw [← neg_neg β, planeValue_neg _ _ hG, hz.2.2.2 a b, map_zero]
  rw [e1, e2]
  simp [modelTriple, modelBilin, curlOfGrad]

/-- At a point of a cell, the cross terms with unresolved partners are bounded by the group charges.
Under `PotentialConditions`, if the groups cover the cross pairs `(ι, β)` (`ι` resolved, `β ∈ B`,
`-β` a model label, `ι + β` neither resolved nor in the band) and have disjoint harmonics inside
`B`, then twice the norm of the sum of `modelTriple` over these pairs is at most `∑ i, (β_i ∑
groupCharge_i(X_ι) + β_i⁻¹ ∑ groupCharge_i(Y_ι'))`, with `β_i = groupBalance i`. The proof reorders
the sum by groups, where the terms outside the model labels vanish
(`Breakdown.CertCell.Assembly.Internal.modelTriple_off_model`), and applies
`Breakdown.CertCell.Assembly.Internal.groupWaveBound` to each group. -/
theorem groupCrossBound (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (A : AssemblyEntry D R)
    (P : CouplingEntries D R) {states : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop} (hP : PotentialConditions D R A P states) (K : Fin D.mesh.count) (B : Finset (ℤ × ℤ))
    (hcover : ∀ ι ∈ D.mesh.resolved K, ∀ β ∈ B, -β ∈ modelLabels D K → ι + β ∉ D.mesh.resolved K →
      ι + β ∉ D.mesh.band K → ∃ i, ι ∈ (P.potential K).groupModes i ∧ ι + β ∈ (P.potential K).groupPartners i ∧
        β ∈ (P.potential K).groupHarmonics i)
    (hsub : ∀ i, (P.potential K).groupHarmonics i ⊆ B)
    (hdisj : ∀ i j β, β ∈ (P.potential K).groupHarmonics i → β ∈ (P.potential K).groupHarmonics j → i = j)
    (X Y : ℤ × ℤ → (Fin 3 → ℂ) × (Fin 3 × Fin 3 → ℂ)) (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect) :
    2 * ‖∑ ι ∈ D.mesh.resolved K, ∑ β ∈ B, if ι + β ∉ D.mesh.resolved K ∧ ι + β ∉ D.mesh.band K then
        modelTriple (fun a b => D.model.strain.planeValue D.mesh.box K β a b p)
          (fun a b => D.model.vorticityGrad.planeValue D.mesh.box K β a b p) (X ι).1 (X ι).2
          (star (Y (ι + β)).1) (star (Y (ι + β)).2) else 0‖
      ≤ ∑ i, ((P.potential K).groupBalance i * (∑ ι ∈ D.mesh.resolved K,
            if ι ∈ (P.potential K).groupModes i then groupCharge (P.potential K) i (X ι).1 (X ι).2 else 0)
          + ((P.potential K).groupBalance i)⁻¹ * (∑ ι' ∈ (P.potential K).groupPartners i,
            if ι' ∉ D.mesh.resolved K ∧ ι' ∉ D.mesh.band K then groupCharge (P.potential K) i (Y ι').1 (Y ι').2 else 0)) := by
  have hr := sum_ite_eq_sum_fin_of_cover (D.mesh.resolved K) (D.mesh.band K) B (P.potential K).groupModes
    (P.potential K).groupPartners (P.potential K).groupHarmonics
    (fun ι β => modelTriple (fun a b => D.model.strain.planeValue D.mesh.box K β a b p)
          (fun a b => D.model.vorticityGrad.planeValue D.mesh.box K β a b p) (X ι).1 (X ι).2
          (star (Y (ι + β)).1) (star (Y (ι + β)).2))
    (fun ι hι β hβ h1 h2 hf => hcover ι hι β hβ (by
      by_contra hm
      exact hf (modelTriple_off_model D R A P hP K β hm p hp _ _ _ _)) h1 h2) hsub hdisj
  rw [hr]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  obtain ⟨hWi, _, hreg, hsb, hvb, hbal, hlen, hharm, -, -, -⟩ := hP.group_wave K i
  have hp' : p ∈ ((P.potential K).groupWave i).region := by
    rw [hreg]
    exact hp
  have h := groupWaveBound ((P.potential K).groupWave i) hWi p hp' _ (hP.group_kappa K i)
    (fun hκ => groupWave_traceFree D R A P hP K i hκ p)
    ((P.potential K).groupShift i)
    ((D.mesh.resolved K).filter (fun ι => ι ∈ (P.potential K).groupModes i))
    ((P.potential K).groupPartners i |>.filter (fun ι' => ι' ∉ D.mesh.resolved K ∧ ι' ∉ D.mesh.band K)) X Y
  simp only [hsb, hvb, hbal, hlen, classCharge_group] at h
  have hadd : ∀ ι : ℤ × ℤ, ∀ n : ℤ, ι + (n, (P.potential K).groupShift i) = (ι.1 + n, ι.2 + (P.potential K).groupShift i) :=
    fun ι n => rfl
  have hinj : Set.InjOn (fun n : ℤ => (n, (P.potential K).groupShift i)) ((P.potential K).groupWave i).waveModes := by
    intro a _ b _ hab
    exact (Prod.mk.inj hab).1
  rw [Finset.sum_congr rfl (fun ι _ => by rw [hharm, Finset.sum_image hinj])]
  simp only [groupModelTriple_eq D R A P hP K i p hp]
  simp only [hadd]
  simp only [Finset.sum_filter] at h ⊢
  exact h

/-- If `PotentialConditions` holds, on the rectangle of a cell the real part of
`sesq12 ((P.potential K).couplingModel α p) U U'` is that of a model form. The form is `modelTriple`
of the plane values at `-α` of the model strain and vorticity gradient, at the velocity and gradient
parts of `U` and the conjugates of those of `U'`. -/
theorem sesq_couplingModel (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (A : AssemblyEntry D R)
    (P : CouplingEntries D R) {states : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop} (hP : PotentialConditions D R A P states) (K : Fin D.mesh.count) (α : ℤ × ℤ)
    (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect) (U U' : Fin 12 → ℂ) :
    (sesq12 ((P.potential K).couplingModel α p) U U').re
      = (modelTriple (fun a b => D.model.strain.planeValue D.mesh.box K (-α) a b p)
          (fun a b => D.model.vorticityGrad.planeValue D.mesh.box K (-α) a b p) (velOf U) (gradOf U)
          (star (velOf U')) (star (gradOf U'))).re := by
  obtain ⟨-, -, hS, hG⟩ := (hP.cell_conditions.model_split K).model_conj_closed
  rw [hP.coupling_model K α p hp U U', modelTriple_swap,
    ← Complex.conj_re (modelTriple _ _ (star (velOf U)) _ _ _), conj_modelTriple_star, star_star, star_star]
  simp only [← planeValue_neg _ _ hS, ← planeValue_neg _ _ hG]

end Internal

end Assembly

end CertCell

end Breakdown
