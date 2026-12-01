/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Main
import BoussinesqBlowup.Hypotheses
public import AffineCore.Assembly.Statement.Data
public import AffineCore.Assembly.Statement.LayerFacts
import AffineCore.Assembly.Statement.Base
import AffineCore.Assembly.Statement.Fields
import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Statement.LayerFields
import AffineCore.Gauge.Statement.StdHyp
import AffineCore.Interface.Statement.StdHypFull
import AffineCore.Design.Statement.Readout
import AffineCore.Design.Statement.TwoScale
import AffineCore.Design.Statement.StageAnalysis
import AffineCore.Design.Statement.Schedule
import AffineCore.Design.Statement.Planar
import AffineCore.Assembly.Statement.Uniqueness
import AffineCore.Design.Statement.Datum
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Assembly.Construction.TotalsAux
import AffineCore.Skeleton.Construction.BaseCalculus
import AffineCore.Assembly.Construction.AssembledFields
import AffineCore.Skeleton.Framework.StageAux.LandingSigns
import AffineCore.Assembly.Proofs.BaseLinearAtOrigin
import AffineCore.Assembly.Proofs.BaseProfileSwap
import AffineCore.Cascade.Proofs.Planar.SubstVelocity
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Proposition 7.3: the data and the readings of the assembled solution

Every assembled solution built on a readout in full standing has the initial data `θ_in`, `u = 0`,
the symmetry class, support in the ball of radius `R_H`, the balance of the initial pressure with
buoyancy and force, and, at the origin, temperature gradient `Gbelow`, velocity gradient `Dbelow`
and vorticity `2ψ' + ∑ ρ_j Ω_j` (`AssembledDataClassStatement.proof`). The readings come from
Proposition 7.1 (e) for the base and from the exactness of the cascade lemma (ii) on the core for
each layer, and the solution property from Proposition 3.3 and Theorem 7.2 (o).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

namespace Assembly

namespace AssembledDataClassStatement

open Mat2 Planar AssembledFields StageAnalysis

/-- Under the facts of Lemma S: `t_in(1) ≥ 1`, the planting times increase, and all lie below `T*`.
-/
private theorem tIn_facts {W : StageWindows} {P : DesignParams}
    {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) :
    1 ≤ S.tIn 1 ∧ (∀ i j : ℕ, 1 ≤ i → i ≤ j → S.tIn i ≤ S.tIn j) ∧
      (∀ j : ℕ, 1 ≤ j → S.tIn j < S.Tstar) := by
  have hstep : ∀ m : ℕ, 1 ≤ m → S.tIn m < S.tIn (m + 1) := by
    intro m hm
    obtain ⟨h1, h2, h3, h4, -⟩ := hS.times_chain hm
    linarith
  have hlt : ∀ j : ℕ, 1 ≤ j → S.tIn j < S.Tstar := by
    intro j hj
    obtain ⟨h1, h2, h3, _, h5, -⟩ := hS.times_chain hj
    linarith
  refine ⟨le_of_eq hS.tIn_one.symm, ?_, hlt⟩
  intro i j hi hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n hin ih => exact ih.trans (le_of_lt (hstep n (hi.trans hin)))

/-- The stirring angle `ψ` vanishes on `[0, 1]`. -/
private theorem psi_rest {W : StageWindows} {P : DesignParams}
    {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) : ∀ t ∈ Icc (0 : ℝ) 1, S.psi t = 0 :=
  fun t ht ↦ hS.a.2.2.2 t ⟨ht.1, ht.2.trans hS.a.2.2.1⟩

/-- The stirring angle has derivative `ψ'` within `[0, T*)` at every time. -/
private theorem psi_deriv {W : StageWindows} {P : DesignParams}
    {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) :
    ∀ t ∈ Ico 0 S.Tstar, HasDerivWithinAt S.psi (S.psidot t) (Ico 0 S.Tstar) t :=
  hS.a.2.1

/-- The origin lies in the flat core when `ℓ > 0`. -/
private theorem zero_mem_flatCore (Minv : Mat2) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (0 : R2) ∈ TwoScale.flatCore Minv ℓ := by
  change ‖Minv 0‖ < ℓ / 2
  rw [map_zero, norm_zero]; linarith

/-- The cell is open. -/
private theorem cell_isOpen (Nm : ℝ) (ζ : R2) (s₀ : ℝ) :
    IsOpen (TwoScale.cell Nm ζ s₀) :=
  isOpen_lt (continuous_abs.comp (continuous_const.mul (continuous_const.inner continuous_id)))
    continuous_const

/-- The origin lies in the cell when `s₀ > 0`. -/
private theorem zero_mem_cell (Nm : ℝ) (ζ : R2) {s₀ : ℝ} (hs : 0 < s₀) :
    (0 : R2) ∈ TwoScale.cell Nm ζ s₀ := by
  change |Nm * inner ℝ ζ (0 : R2)| < s₀
  rw [inner_zero_right, mul_zero, abs_zero]; exact hs

/-- For an admissible design and `N₁ ≥ 1`, every tube radius `ℓ_m` with `m ≥ 1` is positive. -/
private theorem ell_pos {P : DesignParams} (hP : P.Admissible) {N1 : ℝ}
    (hN1 : 1 ≤ N1) :
    ∀ m : ℕ, 1 ≤ m → 0 < ell P N1 m
  | 0 => fun h ↦ absurd h (by omega)
  | 1 => fun _ ↦ by
    change 0 < P.s0 / (P.Cell * P.N0)
    exact div_pos hP.s0_pos (mul_pos (by linarith [hP.four_le_Cell]) (BaseCalculus.N0_pos hP))
  | (m + 2) => fun _ ↦ by
    change 0 < N P N1 (m + 1) ^ (-suppExp)
    exact Real.rpow_pos_of_pos (Skeleton.StageAux.LandingSigns.signs_N_pos hP hN1 (m + 1)) _

/-- In polar form, the gradient `ρ_j Θ_j N_j ζ_j` of the exact layer temperature equals
`-ρ_j A_j ê_j`. -/
private theorem readingVec (S : SkeletonReadout) (P : DesignParams)
    (N1 : ℝ) (k : ℕ → ℕ)
    {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (hζ : S.zeta j t = ‖S.zeta j t‖ • unitAt (S.phi j t)) :
    (S.ramp P N1 k j t * S.Theta j t * N P N1 j) • S.zeta j t =
      (-(S.ramp P N1 k j t * S.Aamp P N1 j t)) • S.ehat j t := by
  have hj0 : j ≠ 0 := by omega
  conv_lhs => rw [hζ, smul_smul]
  unfold SkeletonReadout.Aamp SkeletonReadout.Pamp SkeletonReadout.ehat
  rw [ite_eq_right hj0, ite_eq_right hj0]
  congr 1
  ring

/-- A function equal near `0` to the exact layer temperature `ρ_j Θ_j N_j ⟪ζ_j, y⟫` has gradient
`-ρ_j A_j ê_j` at the origin, writing `ζ_j` in polar form. -/
private theorem bridgeG (S : SkeletonReadout) (P : DesignParams)
    (N1 : ℝ) (k : ℕ → ℕ)
    {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (hζ : S.zeta j t = ‖S.zeta j t‖ • unitAt (S.phi j t))
    {f : R2 → ℝ} {U : Set R2} (hU : IsOpen U) (h0 : (0 : R2) ∈ U)
    (hf : ∀ y ∈ U, f y = S.ramp P N1 k j t * S.Theta j t * N P N1 j * inner ℝ (S.zeta j t) y) :
    HasFDerivAt f (innerSL ℝ ((-(S.ramp P N1 k j t * S.Aamp P N1 j t)) • S.ehat j t)) 0 := by
  rw [← readingVec S P N1 k hj hζ]
  exact hasFDerivAt_zero_of_eq_inner f _ _ U hU h0 hf

/-- A stream function whose velocity near `0` is the shear `(ρ_j Ω_j ⟪ê_j, y⟫) ê_j^⊥` has velocity
gradient `ρ_j Ω_j ê_j^⊥ ⊗ ê_j` at the origin. -/
private theorem bridgeD (S : SkeletonReadout) (P : DesignParams)
    (N1 : ℝ) (k : ℕ → ℕ)
    (j : ℕ) (t : ℝ) {ψ : R2 → ℝ} {U : Set R2} (hU : IsOpen U) (h0 : (0 : R2) ∈ U)
    (hψ : ∀ y ∈ U, perpGrad ψ y =
      (S.ramp P N1 k j t * S.Omega j t * inner ℝ (S.ehat j t) y) • perp (S.ehat j t)) :
    HasFDerivAt (perpGrad ψ)
      ((S.ramp P N1 k j t * S.Omega j t) • outer (perp (S.ehat j t)) (S.ehat j t)) 0 :=
  hasFDerivAt_perpGrad_zero_of_shear ψ _ _ U hU h0 hψ

/-- From part (ii) of the cascade lemma, during its window layer `m` has temperature gradient
`-ρ_m A_m ê_m` and velocity gradient `ρ_m Ω_m ê_m^⊥ ⊗ ê_m` at the origin. -/
private theorem readings_of_ii {P : DesignParams} (hP : P.Admissible)
    {N1 : ℝ} (hN1 : 1 ≤ N1)
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hm : 1 ≤ m) {L : Cascade.LayerCoeffs}
    {Y : ℕ → Cascade.LevelPair} (hii : Cascade.CascadeLemmaIi P N1 k S m L Y) {t : ℝ}
    (ht : t ∈ S.Iwin m) (hζ : S.zeta m t = ‖S.zeta m t‖ • unitAt (S.phi m t))
    (hζ0 : 0 < ‖S.zeta m t‖) :
    HasFDerivAt (Cascade.layerTheta P N1 k S m Y t)
        (innerSL ℝ ((-(S.ramp P N1 k m t * S.Aamp P N1 m t)) • S.ehat m t)) 0 ∧
      HasFDerivAt (perpGrad (Cascade.layerPsi P N1 k S m L Y t))
        ((S.ramp P N1 k m t * S.Omega m t) • outer (perp (S.ehat m t)) (S.ehat m t)) 0 := by
  set U : Set R2 := TwoScale.flatCore (S.Minv m t) (ell P N1 m) ∩
      TwoScale.cell (N P N1 m) (S.zeta m t) P.s0
  have hU : IsOpen U :=
    (TwoScale.isOpen_flatCore _ _).inter (cell_isOpen _ _ _)
  have h0 : (0 : R2) ∈ U :=
    ⟨zero_mem_flatCore _ (ell_pos hP hN1 m hm),
      zero_mem_cell _ _ hP.s0_pos⟩
  have heh : ‖S.zeta m t‖⁻¹ • S.zeta m t = S.ehat m t := by
    have hm0 : m ≠ 0 := by omega
    unfold SkeletonReadout.ehat
    rw [ite_eq_right hm0]
    calc ‖S.zeta m t‖⁻¹ • S.zeta m t = ‖S.zeta m t‖⁻¹ • (‖S.zeta m t‖ • unitAt (S.phi m t)) := by
          grind
      _ = unitAt (S.phi m t) := by rw [smul_smul, inv_mul_cancel₀ hζ0.ne', one_smul]
  refine ⟨bridgeG S P N1 k hm hζ hU h0 (fun y hy ↦ ?_),
    bridgeD S P N1 k m t hU h0 (fun y hy ↦ ?_)⟩
  · rw [(hii t ht y hy.1 hy.2).1]; ring
  · have h2 := (hii t ht y hy.1 hy.2).2.1
    rw [heh] at h2
    exact h2

/-- The facts of one layer used by the assembly: smoothness, vanishing before planting, and the
readings at the origin after planting. -/
private theorem layer_facts {W : StageWindows} {P : DesignParams}
    {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hP : P.Admissible) (hN1 : 1 ≤ N1) (hε : ε < 1)
    (hS : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) {L : Cascade.LayerCoeffs}
    {Y : ℕ → Cascade.LevelPair} (hreg : Cascade.cascadeLemma_i_reg P N1 k S m L Y)
    (hii : Cascade.CascadeLemmaIi P N1 k S m L Y) {θm ψm : ℝ → R2 → ℝ}
    (hθ : θm = Cascade.layerTheta P N1 k S m Y) (hψ : ψm = Cascade.layerPsi P N1 k S m L Y) :
    (ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ θm z.1 z.2) (Ico 0 S.Tstar ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ψm z.1 z.2) (Ico 0 S.Tstar ×ˢ univ) ∧
      (∀ t, t ≤ S.tIn m → ∀ x : R2, θm t x = 0 ∧ ψm t x = 0)) ∧
    (∀ t ∈ Ico 0 S.Tstar, S.tIn m < t →
      HasFDerivAt (θm t) (innerSL ℝ ((-(S.ramp P N1 k m t * S.Aamp P N1 m t)) • S.ehat m t)) 0 ∧
      HasFDerivAt (perpGrad (ψm t))
        ((S.ramp P N1 k m t * S.Omega m t) • outer (perp (S.ehat m t)) (S.ehat m t)) 0) := by
  subst hθ hψ
  obtain ⟨hθs, hψs, hvan, -⟩ := hreg
  refine ⟨⟨hθs, hψs, hvan⟩, fun t ht hmt ↦ ?_⟩
  have htw : t ∈ S.Iwin m := ⟨hmt.le, ht.2⟩
  have hζ := (hS.zeta_polar hm htw).1
  have hζ0 : 0 < ‖S.zeta m t‖ := by
    have := (hS.zeta_window_eps hm htw).1
    linarith
  exact readings_of_ii hP hN1 hm hii htw hζ hζ0

open Construction.Assembly.TotalsAux
open AffineCore.Fields (layerTotal)

/-- Proposition 7.3 for the assembled fields of a readout, given Proposition 3.3 (b)-(d), the base
and the layer facts. -/
private theorem glue (h33b : SubstForcesStatement) (h33c : SubstPressureStatement)
    (h33d : SubstSolvesStatement) {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (hP : P.Admissible) (hN1 : 1 ≤ N1) (hε : ε < 1)
    (hS : ReadoutFacts W P ε N1 k S)
    (h71a : BaseProfileSwap P B S) (h71d : BaseVorticityVelocityForces P S)
    (h71e : BaseLinearAtOrigin P S)
    {θL ψL : ℕ → ℝ → R2 → ℝ}
    (hCF : ∀ m : ℕ, 1 ≤ m → ∃ (L : Cascade.LayerCoeffs) (Y : ℕ → Cascade.LevelPair),
      θL m = Cascade.layerTheta P N1 k S m Y ∧ ψL m = Cascade.layerPsi P N1 k S m L Y ∧
      Cascade.cascadeLemma_i_reg P N1 k S m L Y ∧ Cascade.CascadeLemmaIi P N1 k S m L Y)
    (hD : SubstData (Ico 0 S.Tstar) P.phi0 (Fields.thetaTot P S θL) (Fields.PsiTot P S ψL) P.RH)
    (hLip : LipschitzClassBelow S (Fields.thetaTot P S θL) (Fields.forceTheta P S θL ψL)
      (Fields.uTot P S ψL) (Fields.forceU P S θL ψL)) :
    AssembledDataClass P N1 k S (Fields.thetaTot P S θL) (Fields.pressure P S θL ψL)
      (Fields.forceTheta P S θL ψL) (Fields.uTot P S ψL) (Fields.forceU P S θL ψL) := by
  have h33a := SubstVelocityStatement.proof
  obtain ⟨h1, hmono, hlt⟩ := tIn_facts hS
  have hψd := psi_deriv hS
  have hψ0 := psi_rest hS
  have hT : 0 < S.Tstar := lt_of_lt_of_le (lt_of_lt_of_le one_pos h1) (hlt 1 le_rfl).le
  have h1T : 1 < S.Tstar := lt_of_le_of_lt h1 (hlt 1 le_rfl)
  have h0 : (0 : ℝ) ∈ Ico 0 S.Tstar := ⟨le_rfl, hT⟩
  have hge1 : ∀ j, 1 ≤ j → 1 ≤ S.tIn j := fun j hj ↦ h1.trans (hmono 1 j le_rfl hj)
  have hpos : ∀ j, 1 ≤ j → 0 ≤ S.tIn j := fun j hj ↦ zero_le_one.trans (hge1 j hj)
  have hC : ∀ m, 1 ≤ m →
      (ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ θL m z.1 z.2) (Ico 0 S.Tstar ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ψL m z.1 z.2) (Ico 0 S.Tstar ×ˢ univ) ∧
        (∀ t, t ≤ S.tIn m → ∀ x : R2, θL m t x = 0 ∧ ψL m t x = 0)) ∧
      (∀ t ∈ Ico 0 S.Tstar, S.tIn m < t →
        HasFDerivAt (θL m t) (innerSL ℝ ((-(S.ramp P N1 k m t * S.Aamp P N1 m t)) • S.ehat m t)) 0 ∧
        HasFDerivAt (perpGrad (ψL m t))
          ((S.ramp P N1 k m t * S.Omega m t) • outer (perp (S.ehat m t)) (S.ehat m t)) 0) := by
    intro m hm
    obtain ⟨L, Y, hθ, hψ, hreg, hii⟩ := hCF m hm
    exact layer_facts hP hN1 hε hS hm hreg hii hθ hψ
  have hvanθ : ∀ j, 1 ≤ j → ∀ s, s ≤ S.tIn j → ∀ x : R2, θL j s x = 0 :=
    fun j hj s hs x ↦ ((hC j hj).1.2.2 s hs x).1
  have hvanψ : ∀ j, 1 ≤ j → ∀ s, s ≤ S.tIn j → ∀ x : R2, ψL j s x = 0 :=
    fun j hj s hs x ↦ ((hC j hj).1.2.2 s hs x).2
  obtain ⟨_, -, -, hbΘ0, -, -, -, hbΨsm, -, -, hbΨ1, -⟩ := h71a
  have hΨrest : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x : R2, layerTotal (Fields.basePsi P S) ψL τ x = 0 :=
    asmTotal_eq_zero_of_rest hvanψ hge1
      (fun τ hτ x ↦ hbΨ1 τ ⟨hτ.1, lt_of_le_of_lt hτ.2 h1T⟩ hτ.2 x)
  have hΘ0 : layerTotal (Fields.baseTheta P S) θL 0 = thetaIn P.A0 P.chi0 :=
    asmTotal_zero_eq hvanθ hpos hbΘ0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hΘ0
  · exact substU_zero_eq_uIn one_pos hΨrest
  · exact originReading_zero S P hvanθ hpos (hψ0 0 ⟨le_rfl, zero_le_one⟩) (h71e.1 0 h0).1
  · exact hasFDerivAt_substU_zero one_pos hΨrest
  · exact perTime_symmetry_of_substData h33a h33b h33c hD
  · intro t ht ht1
    have hbd : Differentiable ℝ (Fields.basePsi P S t) :=
      (contDiff_time_slice hbΨsm ht).differentiable (by simp)
    exact originReadings_first S P N1 k hvanθ hvanψ (fun j hj ↦ hmono 1 j le_rfl hj) ht1
      (h71e.1 t ht).1 hbd (h71e.1 t ht).2
  · intro m hm t ht htT
    have ht0 : t ∈ Ico 0 S.Tstar := ⟨(hpos m hm).trans ht.1, htT⟩
    have hbd : Differentiable ℝ (Fields.basePsi P S t) :=
      (contDiff_time_slice hbΨsm ht0).differentiable (by simp)
    have hLd : ∀ j ∈ Finset.Icc 1 m, Differentiable ℝ (ψL j t) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact (contDiff_time_slice (hC j hj.1).1.2.1 ht0).differentiable
          (by simp)
    have hL : ∀ j ∈ Finset.Icc 1 m, HasFDerivAt (θL j t)
        (innerSL ℝ ((-(S.ramp P N1 k j t * S.Aamp P N1 j t)) • S.ehat j t)) 0 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rcases le_or_gt t (S.tIn j) with hjt | hjt
      · have heq : t = S.tIn j := le_antisymm hjt ((hmono j m hj.1 hj.2).trans ht.1)
        exact readingG_of_zero (hvanθ j hj.1 t hjt) (ramp_tIn_eq_zero hP N1 k hj.1 heq)
      · exact ((hC j hj.1).2 t ht0 hjt).1
    have hLu : ∀ j ∈ Finset.Icc 1 m, HasFDerivAt (perpGrad (ψL j t))
        ((S.ramp P N1 k j t * S.Omega j t) • outer (perp (S.ehat j t)) (S.ehat j t)) 0 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rcases le_or_gt t (S.tIn j) with hjt | hjt
      · have heq : t = S.tIn j := le_antisymm hjt ((hmono j m hj.1 hj.2).trans ht.1)
        exact readingD_of_zero (hvanψ j hj.1 t hjt) (ramp_tIn_eq_zero hP N1 k hj.1 heq)
      · exact ((hC j hj.1).2 t ht0 hjt).2
    exact originReadings_succ S P N1 k hvanθ hvanψ (fun j hj ↦ hmono (m + 1) j (by omega) hj) ht.2
      (h71e.1 t ht0).1 hL hbd hLd (h71e.1 t ht0).2 hLu
  · exact vanish_outside_of_substData h33a h33b hD
  · exact momentum_balance_zero h33a h33b h33c h33d hT hD one_pos hΨrest hΘ0
  · refine ⟨datum_differentiable hT hD.2.2.1 hΘ0, fun x ↦ ⟨?_, ?_⟩⟩
    · exact (curl2_substFu_zero h33b hT hD x).trans
        (Romega_asmTotal_zero hvanθ hvanψ one_pos hge1 x)
    · exact baseE_zero_eq_neg_pd hT hψd hψ0 (h71d.1 0 h0) hbΘ0 x
  · intro τ hτ hτT
    exact inXClass_of_inLipschitzClass (asm_classical_of_substData h33a h33c h33d hD)
        (hLip τ hτT hτ) hτT

end AssembledDataClassStatement

open Assembly.AssembledDataClassStatement Planar StageAnalysis in
/-- Proposition 7.3 for every assembled solution on a readout in full standing, given Proposition
3.3 (b)-(d), Proposition 7.1 (d), Theorem 7.2 (o), the Lipschitz class clause and the cascade
facts. -/
theorem AssembledDataClassStatement.proof (h33b : SubstForcesStatement)
    (h33c : SubstPressureStatement) (h33d : SubstSolvesStatement)
    (h71d : BaseVorticityVelocityForcesStatement) (h72o : AssembledSolutionStatement)
    (hLip : LipschitzClassBelowStatement) (hcf : CascadeFactsClosed) :
    AssembledDataClassStatement := by
  intro W A C P B ε N1 k S hH θ p fθ u fu hA
  obtain ⟨θL, ψL, hLO, rfl, rfl, rfl, rfl, rfl⟩ := hA
  have hSt := hH.budg.skel
  have hS : ReadoutFacts W P ε N1 k S := hSt.facts
  have hε : ε < 1 :=
    lt_of_le_of_lt ((hSt.eps_le.trans (min_le_left _ _)).trans (min_le_left _ _)) (by norm_num)
  have hA' : Fields.IsAssembled W P ε N1 k S (Fields.thetaTot P S θL) (Fields.pressure P S θL ψL)
      (Fields.forceTheta P S θL ψL) (Fields.uTot P S ψL) (Fields.forceU P S θL ψL) :=
    ⟨θL, ψL, hLO, rfl, rfl, rfl, rfl, rfl⟩
  refine glue h33b h33c h33d hSt.admissible hH.nesting.1 hε hS
    (BaseProfileSwapStatement.proof W A C P B ε N1 k S hH.budg) (h71d W A C P B ε N1 k S hH.budg)
    (BaseLinearAtOriginStatement.proof W A C P B ε N1 k S hH.budg)
    (fun m hm ↦ ?_) (h72o W A C P B ε N1 k S hH θL ψL hLO).2.2.2.2.2.2.2.2.2.1
    (hLip W A C P B ε N1 k S hH _ _ _ _ _ hA')
  obtain ⟨L, Minv, ah, bh, Sc, Y, hSc, hPins, hY, hLS, hθ, hψ⟩ := hLO.2.2 m hm
  obtain ⟨hi, hii, -⟩ := hcf W A C P B ε N1 k S hH θL ψL hLO m hm L Minv ah bh Sc Y hSc hPins hY hLS
  exact ⟨L, Y, hθ, hψ, hi.1, hii⟩

end Assembly

end AffineCore
