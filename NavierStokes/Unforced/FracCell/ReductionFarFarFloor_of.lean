/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.ReductionFarDefs
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis

/-!
# The weights of the far coefficients of a cell stay above their floors

## Motivation

The far majorant of a cell uses two numbers, `strainFloor` and `velocityFloor`, as lower bounds
for the weights of all far coefficients: one inequality for each angular mode and each pair of
polynomial degrees `(j, l)` with `max(j, l)` above the degree `degNear`. This module derives
these infinitely many inequalities from ten inequalities at the lowest far degrees. It serves
the analogue with fractional dissipation, in the far part of the bound of one cell
(question `unforced`).

## The idea

The weights are given by formulas (`IsWeightForm`). For example
`symWeight n j l = e (λ(j, l) + a_n max(k_n - 2, 0)²) - strainAbsorb n - tailShift n`, with
`e > 0`, `a_n ≥ 0`, the angular wave number `k_n = |n| m`, and `λ(j, l) = tailLam K j l`, which
is `innerRadius K` times the sum `radialEigen K j + heightEigen K l`. These two numbers are
`j (j + 1)` or `j (j + 2)`, and `l (l + 1)`, times constants of the box, so they increase with
the degree. If `max(j, l) > d` then `j ≥ d + 1` or `l ≥ d + 1`, hence `λ(j, l) ≥ λ(d + 1, 0)`
or `λ(j, l) ≥ λ(0, d + 1)`. So it is enough to test the two pairs `(d + 1, 0)` and
`(0, d + 1)`. For a resolved mode the angular term is nonnegative and is dropped. For a band
mode `|n| ≥ J + 1`; the angular term increases with `k_n` and the absorbed strain `strainAt`
decreases with it, so the tests at `k = (J + 1) m` suffice. The velocity weight is
`tailShift n` times `radialEigen K j` or `heightEigen K l`, minus a constant, and is treated
in the same way.

## Main results

The module has one public theorem; its 11 other declarations are private lemmas.

* **all** `Breakdown.CellCert.Reduction.farFloor_of`: `FarFloorStatement` holds. That is: for
  cell data `c`, a box `K`, scalars `S`, weight data `W` and far data `F` with `IsCellBox K`,
  `IsWeightForm c K S W`, `IsWeightTests α c K S W`, `S.degHigh + 1 ≤ S.degNear` and
  `IsFarFloorTests c K S W F`, and for all `n`, `j`, `l` with `S.degNear < max j l`: if `n` is
  a resolved or a band mode, then `F.strainFloor ≤ S.symWeight n j l` and
  `F.strainFloor ≤ S.antiWeight n j l`; if `n` is a resolved mode, then
  `F.velocityFloor ≤ S.velWeight n j l`. The number `α` is arbitrary.

## Relations

Proves `Breakdown.CellCert.Reduction.FarFloorStatement` of
`NavierStokes.Unforced.FracCell.ReductionFarDefs`. `NavierStokes.Unforced.FracCell.FinalChain`
uses the theorem for the field `far_floor` of `Breakdown.CellCert.CellAnalysis.IsFarMajorant`,
in `Breakdown.CellCert.FinalCellSystem.cellDataFar_of_form`.

## What stays open

The formulas for the weights (`IsWeightForm`), the sign and size conditions of `IsWeightTests`
and the ten inequalities of `IsFarFloorTests` are hypotheses. They are conditions on the
numbers of a cell; `NavierStokes.Unforced.FracCell.FinalChain` takes them from the condition
of the fractional cell system.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert Assembly CellAnalysis

namespace FarFloorInternal

private theorem radialEigen_zero (K : CellBox) : radialEigen K 0 = 0 := by
  unfold radialEigen; simp

private theorem heightEigen_zero (K : CellBox) : heightEigen K 0 = 0 := by
  unfold heightEigen; simp

private theorem tailLam_ge {K : CellBox} (hK : IsCellBox K) {d j l : ℕ} (h : d < max j l) :
    CellScalars.tailLam K (d + 1) 0 ≤ CellScalars.tailLam K j l ∨
      CellScalars.tailLam K 0 (d + 1) ≤ CellScalars.tailLam K j l := by
  unfold CellScalars.tailLam
  rcases lt_max_iff.1 h with hj | hl
  · left
    apply mul_le_mul_of_nonneg_left _ (CellAnalysis.innerRadius_nonneg hK)
    have h1 := CellAnalysis.radial_mono (K := K) (show d + 1 ≤ j by omega)
    have h2 := CellAnalysis.height_mono (K := K) (Nat.zero_le l)
    rw [heightEigen_zero] at h2 ⊢
    linarith
  · right
    apply mul_le_mul_of_nonneg_left _ (CellAnalysis.innerRadius_nonneg hK)
    have h1 := CellAnalysis.radial_mono (K := K) (Nat.zero_le j)
    have h2 := CellAnalysis.height_mono (K := K) (show d + 1 ≤ l by omega)
    rw [radialEigen_zero] at h1 ⊢
    linarith

private theorem floor_gen {K : CellBox} (hK : IsCellBox K) {d j l : ℕ} (h : d < max j l) {a A A' b x : ℝ}
    (ha : 0 ≤ a) (hA : A ≤ A')
    (h1 : x ≤ a * (CellScalars.tailLam K (d + 1) 0 + A) - b)
    (h2 : x ≤ a * (CellScalars.tailLam K 0 (d + 1) + A) - b) :
    x ≤ a * (CellScalars.tailLam K j l + A') - b := by
  rcases tailLam_ge hK h with ht | ht
  · nlinarith [mul_le_mul_of_nonneg_left (add_le_add ht hA) ha]
  · nlinarith [mul_le_mul_of_nonneg_left (add_le_add ht hA) ha]

private theorem strainAt_anti (W : WeightData) (K : CellBox) (S : CellScalars) {k k' : ℝ} (hk : 1 < k) (hkk : k ≤ k')
    (h1 : 0 ≤ W.meanConst * W.rHi * K.r₂) (h2 : 0 ≤ W.strainQuad * K.r₂ ^ 2) :
    W.strainAt K S k' true ≤ W.strainAt K S k true := by
  unfold WeightData.strainAt
  simp only [ite_true, mul_zero, add_zero]
  have e1 : 2 * W.meanConst * W.rHi * K.r₂ = 2 * (W.meanConst * W.rHi * K.r₂) := by ring
  rw [e1]
  have hk1 : 0 < k - 1 := by linarith
  have hk2 : k - 1 ≤ k' - 1 := by linarith
  have q1 : 2 * (W.meanConst * W.rHi * K.r₂) / (k' - 1) ≤ 2 * (W.meanConst * W.rHi * K.r₂) / (k - 1) :=
    div_le_div_of_nonneg_left (by linarith) hk1 hk2
  have q2 : W.strainQuad * K.r₂ ^ 2 / (k' - 1) ^ 2 ≤ W.strainQuad * K.r₂ ^ 2 / (k - 1) ^ 2 :=
    div_le_div_of_nonneg_left h2 (by positivity) (by gcongr)
  linarith

end FarFloorInternal

open FarFloorInternal

theorem farFloor_of : FarFloorStatement := by
  intro α k N c K S W F hK hF hT hdeg hFT n j l hjl
  have hr₂ : 0 < K.r₂ := lt_of_le_of_lt hK.r_order.1 hK.r_order.2
  have hrHi : 0 ≤ W.rHi := by
    have hp : (K.r₂, K.z₁) ∈ K.rect :=
      ⟨⟨hK.r_order.2.le, le_refl _⟩, ⟨le_refl _, hK.z_order.2.le⟩⟩
    have := hT.range_spec _ hp hr₂.ne'
    linarith [hT.range_pos]
  have hquad : 0 ≤ W.strainQuad := by
    have h0 : 0 ≤ W.rHi * W.waveConst / S.splitLength :=
      div_nonneg (mul_nonneg hrHi hT.consts_nonneg.2.1) hT.splitLength_pos.le
    linarith [hT.strain_quad_ge]
  have hmean : 0 ≤ W.meanConst * W.rHi * K.r₂ :=
    mul_nonneg (mul_nonneg hT.consts_nonneg.1 hrHi) hr₂.le
  have hquad2 : 0 ≤ W.strainQuad * K.r₂ ^ 2 := mul_nonneg hquad (sq_nonneg _)
  have he : 0 ≤ W.energy := hT.energy_pos.le
  have hev : 0 ≤ W.energy + 2 * W.vorticity := by linarith [hT.vorticity_nonneg]
  have hord : (3 : ℝ) ≤ c.order := by exact_mod_cast hT.order_ge
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · rw [hF.sym_form, hF.anti_form, hF.energy_form, hF.vorticity_form, hF.strain_form, hF.curl_form,
      hF.shift_form]
    rcases Finset.mem_union.1 hn with hr | hb
    · simp only [ite_eq_left hr]
      have hA1 : (0 : ℝ) ≤ CellBox.angularWeight K n * (max (modeNumber c.order n - 2) 0) ^ 2 :=
        mul_nonneg (CellAnalysis.angularWeight_nonneg hK n) (sq_nonneg _)
      have hA2 : (0 : ℝ) ≤ CellBox.angularWeight K n * (max (modeNumber c.order n - 1) 0) ^ 2 :=
        mul_nonneg (CellAnalysis.angularWeight_nonneg hK n) (sq_nonneg _)
      constructor
      · have := floor_gen hK hjl (x := F.strainFloor) (a := W.energy) (A := 0) (b := W.resolvedStrain + W.shift) he hA1
          (by rw [add_zero]; linarith [hFT.strain_resolved_radial])
          (by rw [add_zero]; linarith [hFT.strain_resolved_height])
        linarith
      · have := floor_gen hK hjl (x := F.strainFloor) (a := W.energy + 2 * W.vorticity) (A := 0)
          (b := 2 * W.resolvedCurl + W.resolvedStrain + W.shift) hev hA2
          (by rw [add_zero]; linarith [hFT.anti_resolved_radial])
          (by rw [add_zero]; linarith [hFT.anti_resolved_height])
        linarith
    · have hb' := hb
      rw [hF.band_eq] at hb'
      have hnr : n ∉ S.resolved := by
        rw [hF.resolved_eq]; exact (Finset.mem_sdiff.1 hb').2
      have hin := (Finset.mem_sdiff.1 hb').1
      have hout := (Finset.mem_sdiff.1 hb').2
      rw [Finset.mem_Icc] at hin hout
      have habs_hi : n.natAbs ≤ W.J + W.JB := by omega
      have habs_lo : W.J + 1 ≤ n.natAbs := by omega
      have hn0 : n ≠ 0 := by omega
      have hkEff : W.kEff c.order n = modeNumber c.order n := by
        unfold WeightData.kEff
        rw [ite_eq_left (le_trans habs_hi (le_max_left _ _))]
      have hmode : (((W.J + 1 : ℕ) : ℝ) * c.order) ≤ modeNumber c.order n := by
        rw [CellAnalysis.modeNumber_eq]
        have : ((W.J + 1 : ℕ) : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast habs_lo
        exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
      have hk0 : (3 : ℝ) ≤ ((W.J + 1 : ℕ) : ℝ) * c.order := by
        have : (1 : ℝ) ≤ ((W.J + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos W.J
        nlinarith
      have hstr := strainAt_anti W K S (by linarith : (1 : ℝ) < ((W.J + 1 : ℕ) : ℝ) * c.order) hmode
        hmean hquad2
      have hang := ang_eq (K := K) hn0
      have hangc : 0 ≤ angularConst K := hang ▸ CellAnalysis.angularWeight_nonneg hK n
      simp only [ite_eq_right hnr, ite_eq_left hb, decide_eq_true hb, hkEff, hang, sub_zero]
      constructor
      · have hA : angularConst K * (max (((W.J + 1 : ℕ) : ℝ) * c.order - 2) 0) ^ 2 ≤
            angularConst K * (max (modeNumber c.order n - 2) 0) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hangc
          apply pow_le_pow_left₀ (le_max_right _ _)
          exact max_le_max (by linarith) (le_refl _)
        have := floor_gen hK hjl (x := F.strainFloor) (a := W.energy) (b := W.strainAt K S (((W.J + 1 : ℕ) : ℝ) * c.order) true)
          he hA hFT.strain_band_radial hFT.strain_band_height
        linarith
      · have hA : angularConst K * (max (((W.J + 1 : ℕ) : ℝ) * c.order - 1) 0) ^ 2 ≤
            angularConst K * (max (modeNumber c.order n - 1) 0) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hangc
          apply pow_le_pow_left₀ (le_max_right _ _)
          exact max_le_max (by linarith) (le_refl _)
        have := floor_gen hK hjl (x := F.strainFloor) (a := W.energy + 2 * W.vorticity)
          (b := 2 * W.curlBand + W.strainAt K S (((W.J + 1 : ℕ) : ℝ) * c.order) true)
          hev hA
          (by have := hFT.anti_band_radial; unfold WeightData.antiAt at this; simp only [ite_true] at this; linarith)
          (by have := hFT.anti_band_height; unfold WeightData.antiAt at this; simp only [ite_true] at this; linarith)
        linarith
  · rw [hF.vel_form, hF.shift_form, hF.velocity_form]
    simp only [ite_eq_left hn]
    have hs := hT.shift_nonneg
    split_ifs with hj
    · have := mul_le_mul_of_nonneg_left (CellAnalysis.radial_mono (K := K) hj) hs
      linarith [hFT.velocity_radial]
    · have hl : S.degNear + 1 ≤ l := by
        rcases lt_max_iff.1 hjl with h | h <;> omega
      have := mul_le_mul_of_nonneg_left (CellAnalysis.height_mono (K := K) hl) hs
      linarith [hFT.velocity_height]

end Reduction

end CellCert

end Breakdown
