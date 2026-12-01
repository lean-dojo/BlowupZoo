/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegGlueAux
public import NavierStokes.Unforced.Uniqueness.RegLocal
public import NavierStokes.Unforced.Uniqueness.RegPersist
public import NavierStokes.Unforced.Uniqueness.RegUniqueAux3
public import NavierStokes.Unforced.Uniqueness.RegConcat
public import NavierStokes.Unforced.Uniqueness.RegApriori
public import NavierStokes.Unforced.Uniqueness.RegPhys
public import NavierStokes.Unforced.Uniqueness.RegBounds
public import NavierStokes.Unforced.Uniqueness.RegInitial
public import NavierStokes.Unforced.Uniqueness.RegIdentify
public import NavierStokes.Unforced.Uniqueness.MildUnique
public import PDE.Analysis.Complex.Definitions

/-!
# A mild solution from a test field is a smooth solution with bounded energy and gradient

For the Fourier realization, a mild solution that starts from the embedding of a test field is a
smooth solution with bounded energy and gradient. `Breakdown.SmoothFlow.mildRegular_of_freq` proves
`MildRegular Rlz velocity` for a realization with the heat semigroup, the bilinear term and the
embedding of the Fourier realization, if six propositions of the folder `FreqTr` hold. They are
`HeatSemigroup`, `FieldOpRealized`, `H1Consistency`, `BilinH1Formula`, `BilinExists` and
`BilinBound`, and `Breakdown.mildRegular_realization` of `NavierStokes.Unforced.Uniqueness.Space`
supplies them.

## Motivation

The transfer theorem produces a mild solution in a Hilbert space. Is it a solution of the
Navier–Stokes equations in the classical sense? This module proves it for the Fourier realization,
which is the regularity statement that the chain from a profile to the breakdown on `ℝ³` uses
(question `unforced`).

## The idea

Let `u` be a mild solution on `[0, T]` in the space `X` that starts from the embedding of a
test field `φ`. A symbol flow is a curve of symbols that is continuous in `H³`, satisfies the
Duhamel formula, is solenoidal and starts from the Fourier transform of `φ`. The embedded
physical field of a symbol flow is a mild solution in `X`, so by uniqueness of mild solutions it
equals `u`. Hence its `Ḣ¹` norm is `‖u(t)‖ / 2π`, which is bounded on `[0, T]`. With this bound
the continuation argument gives a symbol flow on all of `[0, T]`, and every Sobolev norm
persists. Its physical field and pressure solve the equations, start from `φ`, and have bounded
energy and gradient.

## Main results

* **all** `Breakdown.SmoothFlow.mildRegular_of_freq`: let a realization on the space `X` have the
  heat semigroup, the bilinear term and the embedding of the Fourier realization, and assume the
  propositions `HeatSemigroup`, `FieldOpRealized`, `H1Consistency`, `BilinH1Formula`,
  `BilinExists` and `BilinBound` of the folder `FreqTr`. Then for every test field `φ`, every
  `T > 0` and every mild solution `u` on `[0, T]` from the embedding of `φ` there are a velocity
  `U` and a pressure `P`, smooth on `[0, T] × ℝ³`, that solve the equations with viscosity one
  on `[0, T]`, with `U(0) = φ`, bounded energy, bounded `U` and `∇U`, and `U(t)` equal almost
  everywhere to the velocity of `u(t)`.

## Relations

Uses `Breakdown.SmoothFlow.exists_symbolFlow_of_homBound`,
`Breakdown.SmoothFlow.isHsCurve_of_flow`, `Breakdown.SmoothFlow.isMildX_embedX_physField`,
`Breakdown.SmoothFlow.isSolutionOn_physField`, `Breakdown.SmoothFlow.energyBoundedOn_physField`,
`Breakdown.SmoothFlow.gradientBoundedOn_physField`,
`Breakdown.SmoothFlow.norm_embedX_physField_sq`, and the uniqueness of mild solutions of
`NavierStokes.Unforced.Uniqueness.MildUnique`. Used by `Breakdown.mildRegular_realization` in
`NavierStokes.Unforced.Uniqueness.Space`, which supplies the six propositions.

## What stays open

The six propositions on the Fourier realization are hypotheses here; the folder `FreqTr` proves
them. The theorem is for viscosity one and for data that are test fields.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

set_option maxHeartbeats 2000000 in
private theorem norm_kernel_le (Rlz : Realization X) (hK : ∀ τ, Rlz.F.K τ = bilinX τ)
    (hBB : BilinBound) : ∀ τ, 0 < τ → ‖Rlz.F.K τ‖ ≤ hBB.choose * τ ^ (-(3 / 4 : ℝ)) := by
  intro τ hτ
  rw [hK]
  exact ContinuousLinearMap.opNorm_le_bound₂ _
    (mul_nonneg hBB.choose_spec.1 (Real.rpow_nonneg hτ.le _)) (hBB.choose_spec.2 τ hτ)

/-- The embedded physical field of a symbol flow from `symbolOf φ` is the mild solution `u` on
`[0, s]`. Here the realization and the six propositions are those of `mildRegular_of_freq`, `u` is a
mild solution on `[0, T]` with `u 0 = Rlz.embed φ` for a test field `φ`, `s` is in `[0, T]` and `F`
is a symbol flow of order three up to `s`. The proof shows with
`Breakdown.SmoothFlow.isMildX_embedX_physField` that `t ↦ embedX (physField (F t))` is a mild
solution on `[0, s]` with the same initial value, and applies the uniqueness of mild solutions
`Breakdown.MildFramework.eq_of_isMildOnIcc`. -/
private theorem embedX_physField_eq_of_flow (Rlz : Realization X) (hG : ∀ t, Rlz.F.G t = heatX t)
    (hK : ∀ τ, Rlz.F.K τ = bilinX τ) (hE : ∀ f, Rlz.embed f = embedX f) (hH : HeatSemigroup)
    (hR : FieldOpRealized) (hH1 : H1Consistency) (hB : BilinH1Formula) (hBE : BilinExists)
    (hBB : BilinBound) {φ : Space → Space} (hφ : IsTestField φ) {u : ℝ → X} {T : ℝ}
    (hu : Rlz.F.IsMildOnIcc u 0 T) (hu0 : u 0 = Rlz.embed φ) {s : ℝ} (hs : s ∈ Icc 0 T)
    {F : ℝ → Space → Coef} (hF : IsSymbolFlow 3 F (symbolOf φ) s) :
    ∀ t ∈ Icc 0 s, embedX (physField (F t)) = u t := by
  have hall := isHsCurve_of_flow hF (Breakdown.SmoothFlow.hsNormSq_symbolOf_lt_top hφ)
  have hv0 : embedX (physField (F 0)) = u 0 := by
    rw [hF.2.2.2, physField_symbolOf hφ, hu0, hE]
  rcases eq_or_lt_of_le hs.1 with h | h
  · intro t ht
    have ht0 : t = 0 := le_antisymm (h ▸ ht.2) ht.1
    rw [ht0]
    exact hv0
  · have hmild := isMildX_embedX_physField hH hR hH1 hB hBE h hall hF.2.1 hF.2.2.1
    have hmild' : Rlz.F.IsMildOnIcc (fun t => embedX (physField (F t))) 0 s := by
      refine ⟨hmild.1, fun t ht => ?_⟩
      simp only [hG, hK]
      exact hmild.2 t ht
    have hus : Rlz.F.IsMildOnIcc u 0 s :=
      ⟨hu.1.mono (Icc_subset_Icc le_rfl hs.2), fun t ht => hu.2 t ⟨ht.1, ht.2.trans hs.2⟩⟩
    exact Rlz.F.eq_of_isMildOnIcc (norm_kernel_le Rlz hK hBB) hmild' hus hv0

/-- A mild solution from a test field is a smooth solution with bounded energy and gradient. In
full: `MildRegular Rlz velocity` holds for a realization `Rlz` on `X` with the heat semigroup, the
bilinear term and the embedding of the Fourier realization, if `HeatSemigroup`, `FieldOpRealized`,
`H1Consistency`, `BilinH1Formula`, `BilinExists` and `BilinBound` hold. The proof identifies every
symbol flow `F` from `symbolOf φ` with the mild solution `u` by `embedX_physField_eq_of_flow`, so
`‖F(t)‖²_{Ḣ¹} = ‖u(t)‖² / (4π²)` is bounded on `[0, T]`; then
`Breakdown.SmoothFlow.exists_symbolFlow_of_homBound` gives a symbol flow up to `T`, whose physical
field and pressure are the solution. -/
theorem mildRegular_of_freq (Rlz : Realization X) (hG : ∀ t, Rlz.F.G t = heatX t)
    (hK : ∀ τ, Rlz.F.K τ = bilinX τ) (hE : ∀ f, Rlz.embed f = embedX f) (hH : HeatSemigroup)
    (hR : FieldOpRealized) (hH1 : H1Consistency) (hB : BilinH1Formula) (hBE : BilinExists)
    (hBB : BilinBound) : MildRegular Rlz velocity := by
  intro φ hφ u T hT hu hu0
  have h0 := Breakdown.SmoothFlow.hsNormSq_symbolOf_lt_top hφ
  have hid : ∀ s ∈ Icc 0 T, ∀ F, IsSymbolFlow 3 F (symbolOf φ) s → ∀ t ∈ Icc 0 s,
      embedX (physField (F t)) = u t := fun s hs F hF =>
    embedX_physField_eq_of_flow Rlz hG hK hE hH hR hH1 hB hBE hBB hφ hu hu0 hs hF
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.1
  have hH' : ∀ s ∈ Icc 0 T, ∀ F, IsSymbolFlow 3 F (symbolOf φ) s → ∀ t ∈ Icc 0 s,
      homNormSq 1 (F t) ≤ ENNReal.ofReal (C ^ 2 / (4 * π ^ 2)) := by
    intro s hs F hF t ht
    have hall := isHsCurve_of_flow hF h0
    have heq := hid s hs F hF t ht
    have hn := norm_embedX_physField_sq hR ((hall 0).1 t ht).1 (hF.2.2.1 t ht)
      (fun m => ((hall m).1 t ht).2)
    rw [heq] at hn
    have hfin : homNormSq 1 (F t) < ⊤ :=
      (homNormSq_one_le_hsNormSq (F t)).trans_lt ((hall 1).1 t ht).2
    have hpi : 0 < 4 * π ^ 2 := by positivity
    have hr : (homNormSq 1 (F t)).toReal = ‖u t‖ ^ 2 / (4 * π ^ 2) := by
      rw [hn]
      field_simp
    rw [← ENNReal.ofReal_toReal hfin.ne, hr]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hpi.le)
    exact pow_le_pow_left₀ (norm_nonneg _) (hC t ⟨ht.1, ht.2.trans hs.2⟩) 2
  obtain ⟨F, hF⟩ := exists_symbolFlow_of_homBound (aestronglyMeasurable_symbolOf hφ)
    (isSolenoidalSymbol_symbolOf hφ) (h0 3) hT hH'
  have hall := isHsCurve_of_flow hF h0
  refine ⟨fun t => physField (F t), fun t => physScalar (pressureSymbol (F t)),
    isSolutionOn_physField hT hall hF.2.1 hF.2.2.1, ?_, energyBoundedOn_physField (hall 3) hF.2.2.1,
    gradientBoundedOn_physField (hall 4), ?_⟩
  · show physField (F 0) = φ
    rw [hF.2.2.2]
    exact physField_symbolOf hφ
  · intro t ht
    rw [← hid T ⟨hT.le, le_rfl⟩ F hF t ht]
    exact (hH1 _ (isH1Field_physField ((hall 0).1 t ht).1 (hF.2.2.1 t ht)
      (fun m => ((hall m).1 t ht).2))).2.1

end Breakdown.SmoothFlow
