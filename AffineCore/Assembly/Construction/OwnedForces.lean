/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Proofs.Planar.Lem31C

import BoussinesqBlowup.Main
import BoussinesqBlowup.Hypotheses
import AffineCore.Design.Statement.Planar
import AffineCore.Design.Statement.Schedule
import AffineCore.Cascade.Framework.Planar.SlabCalculus
public import AffineCore.Assembly.Construction.TotalsAux
import AffineCore.Assembly.Construction.AssembledFields
import AffineCore.Cascade.Proofs.Planar.SubstPressure
import AffineCore.Cascade.Proofs.Planar.SubstNormBounds
import AffineCore.Cascade.Proofs.Planar.SubstVelocity
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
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
# Helpers for the solution and part (a) of Theorem 7.2

Helpers of the manuscript's Theorem 7.2. The totals of a smooth odd base temperature, an even base
stream function and layers supported in the ball of radius `1/4` that vanish before their planting
times form substitution data and a classical Boussinesq solution on `[0, T)`
(`totals_classicalBoussinesq`). Locally in time only finitely many layers are nonzero,
because the planting times tend to `T` (`thm_7_2_o_locFinite`).

For part (a) we work under the structure `BaseLayerFacts` of base and layer facts. Each layer owns
the part of the force that it adds to the sum of the layers below it (`ownedTheta`, `ownedOmega`),
the residual of the total telescopes into the base residual plus the owned parts
(`residual_telescope`), and each owned part is smooth, vanishes before its planting time, is even
with mean zero in the vorticity, and has finite space-time norms.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal

namespace AffineCore.Construction.Assembly.OwnedForces

open BoussinesqBlowup Planar AffineCore.Planar.Slab AffineCore.Construction.Assembly.TotalsAux
open AffineCore.Fields (layerTotal)

/-- `[0, T)` is a time slab for `T > 0`. -/
theorem isTimeSlab_Ico {T : ℝ} (hT : 0 < T) : IsTimeSlab (Ico 0 T) := Or.inr ⟨T, hT, rfl⟩

/-- A vector field whose two components are differentiable is differentiable. -/
private theorem thm_7_2_o_differentiable_of_components {u : R2 → R2}
    (h : ∀ i : Fin 2, Differentiable ℝ (fun x ↦ (u x) i)) : Differentiable ℝ u :=
  differentiable_euclidean.mpr h

/-- A field smooth on `[0, T) × R2` is differentiable in time within `[0, ∞)` at each point. -/
private theorem thm_7_2_o_slice_differentiableWithinAt {T : ℝ} (hT : 0 < T) {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Ico 0 T ×ˢ univ)) {t : ℝ}
    (ht : t ∈ Ico 0 T) (x : R2) : DifferentiableWithinAt ℝ (fun τ ↦ g τ x) (Ici 0) t := by
  have hslice : ContDiffOn ℝ ∞ (fun τ ↦ g τ x) (Ico 0 T) :=
    hg.comp (contDiffOn_id.prodMk contDiffOn_const) (fun τ hτ ↦ ⟨hτ, mem_univ x⟩)
  exact ((hslice.differentiableOn (by simp)) t ht).mono_of_mem_nhdsWithin
    (Planar.SubstPressureStatement.slab_mem_nhdsWithin_Ici (isTimeSlab_Ico hT) ht)

/-- Per-time properties of the substituted fields from Proposition 3.3 (a) to (d): smoothness, the
vorticity is the curl of the velocity and satisfies the vorticity equation with forcing
`∂_0 Θ + curl f_u`, the velocity is the Biot–Savart velocity of its vorticity, the vorticity is
integrable with mean zero, the pressure vanishes at the origin and is constant outside the support,
and the pressure is even. -/
theorem perTime_equations_of_substData (h33b : SubstForcesStatement)
    (h33c : SubstPressureStatement) (h33d : SubstSolvesStatement) {T : ℝ} (hT : 0 < T)
    {φ₀ : R2 → ℝ} {Θ Ψ : ℝ → R2 → ℝ} {R : ℝ}
    (hD : SubstData (Ico 0 T) φ₀ Θ Ψ R) :
    (∀ t ∈ Ico 0 T,
      ContDiff ℝ ∞ (Θ t) ∧ ContDiff ℝ ∞ (Ψ t) ∧
      Differentiable ℝ (substU Ψ t) ∧ Differentiable ℝ (substOmega Ψ t) ∧
      Differentiable ℝ (substFu φ₀ Θ Ψ t) ∧
      (∀ x : R2, DifferentiableWithinAt ℝ (fun τ ↦ substOmega Ψ τ x) (Ici 0) t) ∧
      (∀ x : R2, substOmega Ψ t x = curl2 (substU Ψ t) x) ∧
      (∀ x : R2, pdt (substOmega Ψ) t x + advect (substU Ψ t) (substOmega Ψ t) x =
        pd 0 (Θ t) x + curl2 (substFu φ₀ Θ Ψ t) x) ∧
      Differentiable ℝ (newtonPotential (curl2 (substU Ψ t))) ∧
      (∀ x : R2, substU Ψ t x = biotSavart (curl2 (substU Ψ t)) x) ∧
      Integrable (substOmega Ψ t) ∧ ∫ x, substOmega Ψ t x = 0 ∧
      substP φ₀ Θ Ψ t 0 = 0 ∧
      (∀ x y : R2, R < ‖x‖ → R < ‖y‖ → substP φ₀ Θ Ψ t x = substP φ₀ Θ Ψ t y)) ∧
    EvenOn (Ico 0 T) (substP φ₀ Θ Ψ) := by
  have hS : IsTimeSlab (Ico 0 T) := isTimeSlab_Ico hT
  have hΘ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Θ z.1 z.2) (Ico 0 T ×ˢ univ) := hD.2.2.1
  have hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ψ z.1 z.2) (Ico 0 T ×ˢ univ) := hD.2.2.2.1
  have hvan : ∀ t ∈ Ico 0 T, ∀ x : R2, R ≤ ‖x‖ → Θ t x = 0 ∧ Ψ t x = 0 := hD.2.2.2.2.2.2.2
  obtain ⟨-, -, -, -, -, -, hmean, hpot⟩ := SubstVelocityStatement.proof _ _ _ _ _ hD
  obtain ⟨-, -, -, -, -, -, -, -, hfuC, -⟩ := h33b _ _ _ _ _ hD
  obtain ⟨-, -, -, -, -, hpeven, hp0, -, hpconst⟩ := h33c _ _ _ _ _ hD
  have hω : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ substOmega Ψ z.1 z.2) (Ico 0 T ×ˢ univ) :=
    laplacian_slice_contDiffOn hS hΨ
  refine ⟨fun t ht ↦ ?_, hpeven⟩
  have hΘt : ContDiff ℝ ∞ (Θ t) := slice_contDiff hΘ ht
  have hΨt : ContDiff ℝ ∞ (Ψ t) := slice_contDiff hΨ ht
  have hcurl : curl2 (substU Ψ t) = substOmega Ψ t := Assembly.AssembledFields.curl2_substU hΨ ht
  have hωt : ContDiff ℝ ∞ (substOmega Ψ t) := slice_contDiff hω ht
  obtain ⟨hnewton, hbs⟩ := hpot t ht
  have hN : newtonPotential (substOmega Ψ t) = Ψ t := funext hnewton
  have hωvan : ∀ y : R2, R < ‖y‖ → substOmega Ψ t y = 0 :=
    fun y hy ↦ laplacian_vanish_gt hΨt ENat.LEInfty.out (fun y' hy' ↦ (hvan t ht y' hy'.le).2) y hy
  have c3 : Differentiable ℝ (substU Ψ t) := (contDiff_perpGrad hΨt).differentiable (by simp)
  have c4 : Differentiable ℝ (substOmega Ψ t) := hωt.differentiable (by simp)
  have c5 : Differentiable ℝ (substFu φ₀ Θ Ψ t) :=
    thm_7_2_o_differentiable_of_components fun i ↦
      (slice_contDiff (g := fun τ y ↦ (substFu φ₀ Θ Ψ τ y) i) (hfuC i) ht).differentiable (by simp)
  have c6 : ∀ x : R2, DifferentiableWithinAt ℝ (fun τ ↦ substOmega Ψ τ x) (Ici 0) t :=
    fun x ↦ thm_7_2_o_slice_differentiableWithinAt hT hω ht x
  have c7 : ∀ x : R2, substOmega Ψ t x = curl2 (substU Ψ t) x := fun x ↦ by rw [hcurl]
  have c8 : ∀ x : R2, pdt (substOmega Ψ) t x + advect (substU Ψ t) (substOmega Ψ t) x =
      pd 0 (Θ t) x + curl2 (substFu φ₀ Θ Ψ t) x := fun x ↦ (h33d _ _ _ _ _ hD t ht x).2.2.2
  have c9 : Differentiable ℝ (newtonPotential (curl2 (substU Ψ t))) := by
    rw [hcurl, hN]; exact hΨt.differentiable (by simp)
  have c10 : ∀ x : R2, substU Ψ t x = biotSavart (curl2 (substU Ψ t)) x := by grind
  have c11 : Integrable (substOmega Ψ t) :=
    hωt.continuous.integrable_of_hasCompactSupport
      (Planar.BogovskiiOperatorStatement.c31_hasCompactSupport_of_vanish hωvan)
  exact ⟨hΘt, hΨt, c3, c4, c5, c6, c7, c8, c9, c10, c11, hmean t ht, hp0 t ht, hpconst t ht⟩

/-- Layers that vanish before planting times `t_in m → T` are locally finite on `[0, T)`. -/
private theorem thm_7_2_o_locFinite_of_entry {T : ℝ} {tIn : ℕ → ℝ} (hlim : Tendsto tIn atTop (𝓝 T))
    {g : ℕ → ℝ → R2 → ℝ} (hg : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T, t ≤ tIn m → ∀ x : R2, g m t x = 0) :
    AsmLocFinite T g := by
  intro τ hτ
  obtain ⟨M, hM⟩ := (hlim.eventually (eventually_gt_nhds hτ)).exists_forall_of_atTop
  refine ⟨max M 1, fun m hm t ht x ↦ ?_⟩
  exact hg m ((le_max_right _ _).trans hm) t ⟨ht.1, ht.2.trans hτ⟩
    (ht.2.le.trans (hM m ((le_max_left _ _).trans hm)).le) x

/-- Before each `τ < T` only finitely many layers of temperature and stream function are nonzero. -/
private theorem thm_7_2_o_locFinite {T : ℝ} {tIn : ℕ → ℝ} (hlim : Tendsto tIn atTop (𝓝 T))
    {θL ψL : ℕ → ℝ → R2 → ℝ}
    (hθ : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T, t ≤ tIn m → ∀ x : R2, θL m t x = 0)
    (hψ : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T, t ≤ tIn m → ∀ x : R2, ψL m t x = 0) :
    ∀ τ : ℝ, τ < T → ∃ M : ℕ, ∀ m : ℕ, M < m → ∀ t ∈ Icc 0 τ, ∀ x : R2,
      θL m t x = 0 ∧ ψL m t x = 0 := by
  intro τ hτ
  obtain ⟨M, hM⟩ := (hlim.eventually (eventually_gt_nhds hτ)).exists_forall_of_atTop
  refine ⟨M, fun m hm t ht x ↦ ?_⟩
  have htm : t ≤ tIn m := ht.2.trans (hM m hm.le).le
  have htT : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_lt hτ⟩
  exact ⟨hθ m (by omega) t htT htm x, hψ m (by omega) t htT htm x⟩

/-- Outside the ball of radius `1/4` the total is the base, since every layer is supported
inside. -/
private theorem thm_7_2_o_total_eq_base {T : ℝ} {gB : ℝ → R2 → ℝ} {gL : ℕ → ℝ → R2 → ℝ}
    (hL : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T, tsupport (gL m t) ⊆ Metric.closedBall (0 : R2) (1 / 4))
    {t : ℝ} (ht : t ∈ Ico 0 T) {y : R2} (hy : y ∉ Metric.closedBall (0 : R2) (1 / 4)) :
    layerTotal gB gL t y = gB t y := by
  unfold layerTotal Fields.layerSum
  have h0 : ∀ j : ℕ, (if 1 ≤ j then gL j t y else 0) = 0 := fun j ↦ by
    split_ifs with hj
    · exact image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hL j hj t ht h))
    · rfl
  simp [h0]

/-- The support of the total lies in the support of the base together with the ball of radius
`1/4`. -/
private theorem thm_7_2_o_tsupport_total {T : ℝ} {gB : ℝ → R2 → ℝ}
    {gL : ℕ → ℝ → R2 → ℝ} {K : Set R2}
    (hL : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T, tsupport (gL m t) ⊆ Metric.closedBall (0 : R2) (1 / 4))
    {t : ℝ} (ht : t ∈ Ico 0 T) (hB : tsupport (gB t) ⊆ K) :
    tsupport (layerTotal gB gL t) ⊆ K ∪ Metric.closedBall (0 : R2) (1 / 4) := by
  intro x hx
  by_cases hxb : x ∈ Metric.closedBall (0 : R2) (1 / 4)
  · exact Or.inr hxb
  · refine Or.inl (hB ?_)
    have hU : IsOpen (Metric.closedBall (0 : R2) (1 / 4))ᶜ :=
      Metric.isClosed_closedBall.isOpen_compl
    rw [tsupport, mem_closure_iff_nhds] at hx ⊢
    intro V hV
    obtain ⟨y, hyV, hy⟩ := hx (V ∩ (Metric.closedBall (0 : R2) (1 / 4))ᶜ)
        (inter_mem hV (hU.mem_nhds hxb))
    refine ⟨y, hyV.1, ?_⟩
    rw [Function.mem_support] at hy ⊢
    rwa [thm_7_2_o_total_eq_base hL ht hyV.2] at hy

/-- For an admissible design the balls of radius `R_0` and `1/4` lie in the ball of radius `R_H`. -/
private theorem thm_7_2_o_balls {P : DesignParams} (hP : P.Admissible) :
    Metric.ball (0 : R2) P.R0 ∪ Metric.closedBall (0 : R2) (1 / 4) ⊆ Metric.ball (0 : R2) P.RH := by
  have h1 := asm_R0_add_one_le_RH hP
  have h2 := hP.two_lt_R0
  refine union_subset (Metric.ball_subset_ball (by linarith)) ?_
  exact (Metric.closedBall_subset_ball (by linarith : (1 : ℝ) / 4 < P.RH))

/-- For an admissible design `φ_0` is a unit bump. -/
theorem isUnitBump_phi0 {P : DesignParams} (hP : P.Admissible) : IsUnitBump P.phi0 :=
  ⟨hP.phi0_smooth, hP.phi0_radial, hP.phi0_support, hP.phi0_integral⟩

/-- The totals form a solution: under the smoothness, parity, support and vanishing hypotheses on
base and layers, the totals are locally finite, smooth, odd and even, supported in the ball of
radius `R_H`, form substitution data, and the substituted fields are a classical Boussinesq solution
on `[0, T)` with the residual forces. -/
theorem totals_classicalBoussinesq (h33c : SubstPressureStatement) (h33d : SubstSolvesStatement)
    {P : DesignParams} (hP : P.Admissible) {T : ℝ} (hT : 0 < T) {tIn : ℕ → ℝ}
    (hlim : Tendsto tIn atTop (𝓝 T))
    {θB ΨB : ℝ → R2 → ℝ} {θL ψL : ℕ → ℝ → R2 → ℝ}
    (hθB : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ θB z.1 z.2) (Ico 0 T ×ˢ univ))
    (hθBo : OddOn (Ico 0 T) θB)
    (hθBs : ∀ t ∈ Ico 0 T, tsupport (θB t) ⊆ Metric.ball (0 : R2) P.R0)
    (hΨB : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ΨB z.1 z.2) (Ico 0 T ×ˢ univ))
    (hΨBe : EvenOn (Ico 0 T) ΨB)
    (hΨBs : ∀ t ∈ Ico 0 T, tsupport (ΨB t) ⊆ Metric.ball (0 : R2) P.RH)
    (hθL : ∀ m, 1 ≤ m → ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ θL m z.1 z.2) (Ico 0 T ×ˢ univ))
    (hθLo : ∀ m, 1 ≤ m → OddOn (Ico 0 T) (θL m))
    (hθLs : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T, tsupport (θL m t) ⊆ Metric.closedBall (0 : R2) (1 / 4))
    (hθLv : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T, t ≤ tIn m → ∀ x : R2, θL m t x = 0)
    (hψL : ∀ m, 1 ≤ m → ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ψL m z.1 z.2) (Ico 0 T ×ˢ univ))
    (hψLe : ∀ m, 1 ≤ m → EvenOn (Ico 0 T) (ψL m))
    (hψLs : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T, tsupport (ψL m t) ⊆ Metric.closedBall (0 : R2) (1 / 4))
    (hψLv : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T, t ≤ tIn m → ∀ x : R2, ψL m t x = 0) :
    (∀ τ : ℝ, τ < T → ∃ M : ℕ, ∀ m : ℕ, M < m → ∀ t ∈ Icc 0 τ, ∀ x : R2,
      θL m t x = 0 ∧ ψL m t x = 0) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ layerTotal θB θL z.1 z.2) (Ico 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ layerTotal ΨB ψL z.1 z.2) (Ico 0 T ×ˢ univ) ∧
    OddOn (Ico 0 T) (layerTotal θB θL) ∧
    (∀ t ∈ Ico 0 T, tsupport (layerTotal θB θL t) ⊆
      Metric.ball (0 : R2) P.R0 ∪ Metric.closedBall (0 : R2) (1 / 4)) ∧
    Metric.ball (0 : R2) P.R0 ∪ Metric.closedBall (0 : R2) (1 / 4) ⊆ Metric.ball (0 : R2) P.RH ∧
    EvenOn (Ico 0 T) (layerTotal ΨB ψL) ∧
    (∀ t ∈ Ico 0 T, tsupport (layerTotal ΨB ψL t) ⊆ Metric.ball (0 : R2) P.RH) ∧
    SubstData (Ico 0 T) P.phi0 (layerTotal θB θL) (layerTotal ΨB ψL) P.RH ∧
    ClassicalBoussinesq 1 T (layerTotal θB θL) (substP P.phi0 (layerTotal θB θL) (layerTotal ΨB ψL))
      (substU (layerTotal ΨB ψL)) (substFu P.phi0 (layerTotal θB θL) (layerTotal ΨB ψL))
      (Rtheta (layerTotal θB θL) (layerTotal ΨB ψL)) := by
  have hR := asm_R0_add_one_le_RH hP
  have hR0 := hP.two_lt_R0
  have hfinθ := thm_7_2_o_locFinite_of_entry hlim hθLv
  have hfinψ := thm_7_2_o_locFinite_of_entry hlim hψLv
  have hq : (1 : ℝ) / 4 < P.RH := by linarith
  have hD : SubstData (Ico 0 T) P.phi0 (layerTotal θB θL) (layerTotal ΨB ψL) P.RH :=
    asmTotal_substData hT (isUnitBump_phi0 hP) (by linarith) hfinθ hfinψ hθB hΨB
      hθL hψL hθBo hθLo
      hΨBe hψLe (fun t ht x hx ↦ asm_vanish_of_tsupport_ball (hθBs t ht) (by linarith) x hx)
      (fun t ht x hx ↦ asm_vanish_of_tsupport_ball (hΨBs t ht) le_rfl x hx)
      (fun m hm t ht x hx ↦ asm_vanish_of_tsupport_closedBall (hθLs m hm t ht) hq x hx)
      (fun m hm t ht x hx ↦ asm_vanish_of_tsupport_closedBall (hψLs m hm t ht) hq x hx)
  refine ⟨thm_7_2_o_locFinite hlim hθLv hψLv, asmTotal_contDiffOn hfinθ hθB hθL,
    asmTotal_contDiffOn hfinψ hΨB hψL, asmTotal_oddOn hfinθ hθBo hθLo,
    fun t ht ↦ thm_7_2_o_tsupport_total hθLs ht (hθBs t ht), thm_7_2_o_balls hP,
    asmTotal_evenOn hfinψ hΨBe hψLe, fun t ht ↦
      ?_, hD, asm_classical_of_substData SubstVelocityStatement.proof h33c h33d hD⟩
  exact (thm_7_2_o_tsupport_total hψLs ht (hΨBs t ht)).trans
    (union_subset Subset.rfl (Metric.closedBall_subset_ball (by linarith)))

/-- Facts about the base and the layers used for part (a) of Theorem 7.2. -/
structure BaseLayerFacts (T : ℝ) (tIn : ℕ → ℝ) (R0 RH : ℝ) (θB ΨB : ℝ → R2 → ℝ)
    (θL ψL : ℕ → ℝ → R2 → ℝ) : Prop where
  /-- The blowup time is positive. -/
  fact_T_pos : 0 < T
  /-- The datum radius is at most the stream radius. -/
  fact_R0_le : R0 ≤ RH
  /-- The stream radius exceeds `1/4`. -/
  fact_quarter_lt : (1 : ℝ) / 4 < RH
  /-- The stream radius is at least `1/2`. -/
  fact_half_le : (1 : ℝ) / 2 ≤ RH
  /-- Every planting time is positive. -/
  fact_tIn_pos : ∀ m, 1 ≤ m → 0 < tIn m
  /-- Every planting time is before `T`. -/
  fact_tIn_lt : ∀ m, 1 ≤ m → tIn m < T
  /-- The planting times converge to `T`. -/
  fact_tIn_lim : Tendsto tIn atTop (𝓝 T)
  /-- The base temperature is smooth on `[0, T) × R2`. -/
  fact_thetaB_smooth : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ θB z.1 z.2) (Ico 0 T ×ˢ univ)
  /-- The base temperature is odd. -/
  fact_thetaB_odd : OddOn (Ico 0 T) θB
  /-- The base temperature is supported in the ball of radius `R_0`. -/
  fact_thetaB_supp : ∀ t ∈ Ico 0 T, tsupport (θB t) ⊆ Metric.ball (0 : R2) R0
  /-- The base temperature has finite space-time `C^j` norms. -/
  fact_thetaB_norm : ∀ j : ℕ, cnormST (Ico 0 T) j θB < ⊤
  /-- The base stream function is smooth. -/
  fact_PsiB_smooth : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ΨB z.1 z.2) (Ico 0 T ×ˢ univ)
  /-- The base stream function is even. -/
  fact_PsiB_even : EvenOn (Ico 0 T) ΨB
  /-- The base stream function is supported in the ball of radius `R_H`. -/
  fact_PsiB_supp : ∀ t ∈ Ico 0 T, tsupport (ΨB t) ⊆ Metric.ball (0 : R2) RH
  /-- The base stream function has finite space-time `C^j` norms. -/
  fact_PsiB_norm : ∀ j : ℕ, cnormST (Ico 0 T) j ΨB < ⊤
  /-- Each layer temperature is smooth. -/
  fact_thetaL_smooth : ∀ m, 1 ≤ m → ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ θL m z.1 z.2) (Ico 0 T ×ˢ univ)
  /-- Each layer temperature is odd. -/
  fact_thetaL_odd : ∀ m, 1 ≤ m → OddOn (Ico 0 T) (θL m)
  /-- Each layer temperature is supported in the closed ball of radius `1/4`. -/
  fact_thetaL_supp : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T, tsupport (θL m t) ⊆
    Metric.closedBall (0 : R2) (1 / 4)
  /-- Each layer temperature vanishes up to its planting time. -/
  fact_thetaL_vanish : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T, t ≤ tIn m → ∀ x : R2, θL m t x = 0
  /-- Each layer temperature has finite space-time `C^j` norms. -/
  fact_thetaL_norm : ∀ m, 1 ≤ m → ∀ j : ℕ, cnormST (Ico 0 T) j (θL m) < ⊤
  /-- Each layer stream function is smooth. -/
  fact_psiL_smooth : ∀ m, 1 ≤ m → ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ψL m z.1 z.2) (Ico 0 T ×ˢ univ)
  /-- Each layer stream function is even. -/
  fact_psiL_even : ∀ m, 1 ≤ m → EvenOn (Ico 0 T) (ψL m)
  /-- Each layer stream function is supported in the closed ball of radius `1/4`. -/
  fact_psiL_supp : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T, tsupport (ψL m t) ⊆
    Metric.closedBall (0 : R2) (1 / 4)
  /-- Each layer stream function vanishes up to its planting time. -/
  fact_psiL_vanish : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T, t ≤ tIn m → ∀ x : R2, ψL m t x = 0
  /-- Each layer stream function has finite space-time `C^j` norms. -/
  fact_psiL_norm : ∀ m, 1 ≤ m → ∀ j : ℕ, cnormST (Ico 0 T) j (ψL m) < ⊤

namespace BaseLayerFacts

/-- Under the facts, `[0, T)` is a time slab. -/
private theorem thm_7_2_a_slab {T : ℝ} {tIn : ℕ → ℝ} {R0 RH : ℝ} {θB ΨB : ℝ → R2 → ℝ}
    {θL ψL : ℕ → ℝ → R2 → ℝ} (F : BaseLayerFacts T tIn R0 RH θB ΨB θL ψL) : IsTimeSlab (Ico 0 T) :=
  Or.inr ⟨T, F.fact_T_pos, rfl⟩

/-- Under the facts, the layer temperatures are locally finite. -/
private theorem thm_7_2_a_finTheta {T : ℝ} {tIn : ℕ → ℝ} {R0 RH : ℝ} {θB ΨB : ℝ → R2 → ℝ}
    {θL ψL : ℕ → ℝ → R2 → ℝ} (F : BaseLayerFacts T tIn R0 RH θB ΨB θL ψL) : AsmLocFinite T θL :=
  thm_7_2_o_locFinite_of_entry F.fact_tIn_lim F.fact_thetaL_vanish

/-- Under the facts, the layer stream functions are locally finite. -/
private theorem thm_7_2_a_finPsi {T : ℝ} {tIn : ℕ → ℝ} {R0 RH : ℝ} {θB ΨB : ℝ → R2 → ℝ}
    {θL ψL : ℕ → ℝ → R2 → ℝ} (F : BaseLayerFacts T tIn R0 RH θB ΨB θL ψL) : AsmLocFinite T ψL :=
  thm_7_2_o_locFinite_of_entry F.fact_tIn_lim F.fact_psiL_vanish

/-- The temperature of the base and layers below `m` is smooth. -/
private theorem thm_7_2_a_belowTheta_smooth {T : ℝ} {tIn : ℕ → ℝ} {R0 RH : ℝ} {θB ΨB : ℝ → R2 → ℝ}
    {θL ψL : ℕ → ℝ → R2 → ℝ} (F : BaseLayerFacts T tIn R0 RH θB ΨB θL ψL) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Fields.layerBelow θB θL m z.1 z.2) (Ico 0 T ×ˢ univ) :=
  asmBelow_contDiffOn F.fact_thetaB_smooth F.fact_thetaL_smooth m

/-- The stream function of the base and layers below `m` is smooth. -/
private theorem thm_7_2_a_belowPsi_smooth {T : ℝ} {tIn : ℕ → ℝ} {R0 RH : ℝ} {θB ΨB : ℝ → R2 → ℝ}
    {θL ψL : ℕ → ℝ → R2 → ℝ} (F : BaseLayerFacts T tIn R0 RH θB ΨB θL ψL) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Fields.layerBelow ΨB ψL m z.1 z.2) (Ico 0 T ×ˢ univ) :=
  asmBelow_contDiffOn F.fact_PsiB_smooth F.fact_psiL_smooth m

/-- The temperature below `m` vanishes outside the ball of radius `R_H`. -/
private theorem thm_7_2_a_belowTheta_vanish {T : ℝ} {tIn : ℕ → ℝ} {R0 RH : ℝ} {θB ΨB : ℝ → R2 → ℝ}
    {θL ψL : ℕ → ℝ → R2 → ℝ} (F : BaseLayerFacts T tIn R0 RH θB ΨB θL ψL) (m : ℕ) :
    ∀ t ∈ Ico 0 T, ∀ x : R2, RH ≤ ‖x‖ → Fields.layerBelow θB θL m t x = 0 := by
  intro t ht x hx
  unfold Fields.layerBelow
  rw [asm_vanish_of_tsupport_ball (F.fact_thetaB_supp t ht) F.fact_R0_le x hx, zero_add]
  exact Finset.sum_eq_zero fun j hj ↦
    asm_vanish_of_tsupport_closedBall (F.fact_thetaL_supp j (Finset.mem_Ico.mp hj).1 t ht)
      F.fact_quarter_lt x hx

/-- The stream function below `m` vanishes outside the ball of radius `R_H`. -/
private theorem thm_7_2_a_belowPsi_vanish {T : ℝ} {tIn : ℕ → ℝ} {R0 RH : ℝ} {θB ΨB : ℝ → R2 → ℝ}
    {θL ψL : ℕ → ℝ → R2 → ℝ} (F : BaseLayerFacts T tIn R0 RH θB ΨB θL ψL) (m : ℕ) :
    ∀ t ∈ Ico 0 T, ∀ x : R2, RH ≤ ‖x‖ → Fields.layerBelow ΨB ψL m t x = 0 := by
  intro t ht x hx
  unfold Fields.layerBelow
  rw [asm_vanish_of_tsupport_ball (F.fact_PsiB_supp t ht) le_rfl x hx, zero_add]
  exact Finset.sum_eq_zero fun j hj ↦
    asm_vanish_of_tsupport_closedBall (F.fact_psiL_supp j (Finset.mem_Ico.mp hj).1 t ht)
      F.fact_quarter_lt x hx

/-- The fields below `m` form substitution data with radius `R_H`. -/
private theorem thm_7_2_a_below_substData {T : ℝ} {tIn : ℕ → ℝ} {R0 RH : ℝ} {θB ΨB : ℝ → R2 → ℝ}
    {θL ψL : ℕ → ℝ → R2 → ℝ} (F : BaseLayerFacts T tIn R0 RH θB ΨB θL ψL) {φ₀ : R2 → ℝ}
    (hφ : IsUnitBump φ₀) (m : ℕ) :
    SubstData (Ico 0 T) φ₀ (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) RH :=
  ⟨F.thm_7_2_a_slab, hφ, F.thm_7_2_a_belowTheta_smooth m, F.thm_7_2_a_belowPsi_smooth m,
    asmBelow_oddOn F.fact_thetaB_odd F.fact_thetaL_odd m,
    asmBelow_evenOn F.fact_PsiB_even F.fact_psiL_even m, F.fact_half_le,
    fun t ht x hx ↦ ⟨F.thm_7_2_a_belowTheta_vanish m t ht x hx,
      F.thm_7_2_a_belowPsi_vanish m t ht x hx⟩⟩

end BaseLayerFacts

/-- A partial layer sum has finite space-time norms on a slab when the base and every layer are
smooth with finite norms. -/
private theorem asmBelow_cnormST_lt_top {S : Set ℝ} (hS : IsTimeSlab S) {gB : ℝ → R2 → ℝ}
    {gL : ℕ → ℝ → R2 → ℝ} (hBs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gB z.1 z.2) (S ×ˢ univ))
    (hLs : ∀ m, 1 ≤ m → ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gL m z.1 z.2) (S ×ˢ univ))
    (hB : ∀ j : ℕ, cnormST S j gB < ⊤) (hL : ∀ m, 1 ≤ m → ∀ j : ℕ, cnormST S j (gL m) < ⊤)
    (m j : ℕ) : cnormST S j (Fields.layerBelow gB gL m) < ⊤ := by
  induction m with
  | zero =>
    rw [show Fields.layerBelow gB gL 0 = gB from funext fun t ↦ funext fun x ↦ by
      simp [Fields.layerBelow]]
    exact hB j
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      rw [asmBelow_one]
      exact hB j
    · rw [asmBelow_succ _ _ hn]
      exact lt_of_le_of_lt (Planar.SubstNormBoundsStatement.e33_cnormST_add_le hS j
          (asmBelow_contDiffOn hBs hLs n)
        (hLs n hn)) (ENNReal.add_lt_top.mpr ⟨ih, hL n hn j⟩)

/-- A function continuous within `[0, T)` at `t₀ ∈ (0, T)` and zero on `(0, t₀)` vanishes at
`t₀`. -/
private theorem thm_7_2_a_eq_zero_of_vanish_before {g : ℝ → ℝ} {T t₀ : ℝ}
    (h0 : 0 < t₀) (hT : t₀ < T)
    (hc : ContinuousWithinAt g (Ico 0 T) t₀) (hv : ∀ τ ∈ Ioo 0 t₀, g τ = 0) : g t₀ = 0 := by
  have hsub : Ioo 0 t₀ ⊆ Ico 0 T := fun τ hτ ↦ ⟨hτ.1.le, hτ.2.trans hT⟩
  have hc' : Tendsto g (𝓝[Ioo 0 t₀] t₀) (𝓝 (g t₀)) := hc.tendsto.mono_left (nhdsWithin_mono _ hsub)
  have hz : Tendsto g (𝓝[Ioo 0 t₀] t₀) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hv τ hτ).symm
  have : (𝓝[Ioo 0 t₀] t₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo h0.ne]
    exact ⟨h0.le, le_rfl⟩
  exact tendsto_nhds_unique hc' hz

/-- A jointly continuous field that vanishes on `[0, t₀)` vanishes at `t₀`. -/
private theorem thm_7_2_a_section_eq_zero_at_entry {f : ℝ → R2 → ℝ} {T t₀ : ℝ} (h0 : 0 < t₀)
    (hT : t₀ < T) (hc : ContinuousOn (fun z : ℝ × R2 ↦ f z.1 z.2) (Ico 0 T ×ˢ univ))
    (hv : ∀ τ ∈ Ico 0 t₀, ∀ y : R2, f τ y = 0) (x : R2) : f t₀ x = 0 := by
  have hcx : ContinuousWithinAt (fun τ ↦ f τ x) (Ico 0 T) t₀ := by
    have h1 : ContinuousWithinAt (fun z : ℝ × R2 ↦ f z.1 z.2) (Ico 0 T ×ˢ univ) (t₀, x) :=
      hc (t₀, x) ⟨⟨h0.le, hT⟩, mem_univ _⟩
    have h2 : ContinuousWithinAt (fun τ : ℝ ↦ (τ, x)) (Ico 0 T) t₀ :=
      (Continuous.prodMk_left x).continuousWithinAt
    have hmaps : MapsTo (fun τ : ℝ ↦ (τ, x)) (Ico 0 T) (Ico 0 T ×ˢ (univ : Set R2)) :=
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩
    exact ContinuousWithinAt.comp (f := fun τ : ℝ ↦ (τ, x)) h1 h2 hmaps
  exact thm_7_2_a_eq_zero_of_vanish_before h0 hT hcx (fun τ hτ ↦ hv τ ⟨hτ.1.le, hτ.2⟩ x)

/-- The temperature force owned by layer `m` is the difference of the residuals with and without
it. -/
private theorem thm_7_2_a_ownedTheta_eq (θB ΨB : ℝ → R2 → ℝ) (θL ψL : ℕ → ℝ → R2 → ℝ) {m : ℕ}
    (hm : 1 ≤ m) (t : ℝ) (x : R2) :
    ownedTheta (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) t x =
      Rtheta (Fields.layerBelow θB θL (m + 1)) (Fields.layerBelow ΨB ψL (m + 1)) t x -
        Rtheta (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) t x := by
  rw [asmBelow_succ _ _ hm, asmBelow_succ _ _ hm]
  rfl

/-- The vorticity force owned by layer `m` is the difference of the residuals with and without
it. -/
private theorem thm_7_2_a_ownedOmega_eq (θB ΨB : ℝ → R2 → ℝ) (θL ψL : ℕ → ℝ → R2 → ℝ) {m : ℕ}
    (hm : 1 ≤ m) (t : ℝ) (x : R2) :
    ownedOmega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) t x =
      Romega (Fields.layerBelow θB θL (m + 1)) (Fields.layerBelow ΨB ψL (m + 1)) t x -
        Romega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) t x := by
  rw [asmBelow_succ _ _ hm, asmBelow_succ _ _ hm]
  rfl

namespace BaseLayerFacts

/-- Residuals of the fields below `m`: smooth, vanishing outside the ball of radius `R_H`, even and
mean-zero vorticity residual, and a smooth velocity force vanishing outside the ball. -/
private theorem thm_7_2_a_below_residuals {T : ℝ} {tIn : ℕ → ℝ} {R0 RH : ℝ} {θB ΨB : ℝ → R2 → ℝ}
    {θL ψL : ℕ → ℝ → R2 → ℝ} (F : BaseLayerFacts T tIn R0 RH θB ΨB θL ψL)
    (h33b : SubstForcesStatement)
    {φ₀ : R2 → ℝ} (hφ : IsUnitBump φ₀) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      Rtheta (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) z.1 z.2)
        (Ico 0 T ×ˢ univ) ∧
    (∀ t ∈ Ico 0 T, ∀ x : R2, RH ≤ ‖x‖ →
      Rtheta (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) t x = 0) ∧
    EvenOn (Ico 0 T) (Romega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m)) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      Romega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) z.1 z.2)
        (Ico 0 T ×ˢ univ) ∧
    (∀ t ∈ Ico 0 T, ∀ x : R2, RH ≤ ‖x‖ →
      Romega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) t x = 0) ∧
    (∀ t ∈ Ico 0 T, ∫ x, Romega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) t x = 0) ∧
    (∀ i : Fin 2, ContDiffOn ℝ ∞
      (fun z : ℝ × R2 ↦
        (substFu φ₀ (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) z.1 z.2) i)
      (Ico 0 T ×ˢ univ)) ∧
    (∀ t ∈ Ico 0 T, ∀ x : R2, RH < ‖x‖ →
      substFu φ₀ (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) t x = 0) := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7, -, h9, h10, -⟩ :=
    h33b _ _ _ _ _ (F.thm_7_2_a_below_substData hφ m)
  exact ⟨h2, h3, h4, h5, h6, h7, h9, h10⟩

/-- The owned forces of layer `m` are continuous on `[0, T) × R2`. -/
private theorem thm_7_2_a_owned_continuousOn {T : ℝ} {tIn : ℕ → ℝ} {R0 RH : ℝ} {θB ΨB : ℝ → R2 → ℝ}
    {θL ψL : ℕ → ℝ → R2 → ℝ} (F : BaseLayerFacts T tIn R0 RH θB ΨB θL ψL)
    (h33b : SubstForcesStatement)
    {φ₀ : R2 → ℝ} (hφ : IsUnitBump φ₀) {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (fun z : ℝ × R2 ↦
        ownedTheta (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) z.1 z.2)
          (Ico 0 T ×ˢ univ) ∧
    ContinuousOn (fun z : ℝ × R2 ↦
        ownedOmega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) z.1 z.2)
          (Ico 0 T ×ˢ univ) := by
  obtain ⟨hR1, -, -, hE1, -⟩ := F.thm_7_2_a_below_residuals h33b hφ (m + 1)
  obtain ⟨hR0, -, -, hE0, -⟩ := F.thm_7_2_a_below_residuals h33b hφ m
  constructor
  · simp only [thm_7_2_a_ownedTheta_eq _ _ _ _ hm]
    exact hR1.continuousOn.sub hR0.continuousOn
  · simp only [thm_7_2_a_ownedOmega_eq _ _ _ _ hm]
    exact hE1.continuousOn.sub hE0.continuousOn

/-- The owned forces of layer `m` and the velocity force of its owned vorticity vanish up to its
planting time. -/
theorem owned_eq_zero_of_le_tIn {T : ℝ} {tIn : ℕ → ℝ} {R0 RH : ℝ} {θB ΨB : ℝ → R2 → ℝ}
    {θL ψL : ℕ → ℝ → R2 → ℝ} (F : BaseLayerFacts T tIn R0 RH θB ΨB θL ψL)
    (h33b : SubstForcesStatement)
    {φ₀ : R2 → ℝ} (hφ : IsUnitBump φ₀) {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ Ico 0 T)
    (htm : t ≤ tIn m) (x : R2) :
    ownedTheta (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) t x = 0 ∧
    ownedOmega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) t x = 0 ∧
    Rc φ₀ (ownedOmega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) t)
      x = 0 := by
  obtain ⟨hcθ, hcω⟩ := F.thm_7_2_a_owned_continuousOn h33b hφ hm
  have hθ0 : ∀ s ∈ Ico 0 (tIn m), ∀ y : R2, θL m s y = 0 := fun s hs y ↦
    F.fact_thetaL_vanish m hm s ⟨hs.1, hs.2.trans (F.fact_tIn_lt m hm)⟩ hs.2.le y
  have hψ0 : ∀ s ∈ Ico 0 (tIn m), ∀ y : R2, ψL m s y = 0 := fun s hs y ↦
    F.fact_psiL_vanish m hm s ⟨hs.1, hs.2.trans (F.fact_tIn_lt m hm)⟩ hs.2.le y
  have htt : t ∈ Icc 0 (tIn m) := ⟨ht.1, htm⟩
  have hω : ∀ y : R2, ownedOmega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m)
      (ψL m) t y = 0 := by
    intro y
    rcases lt_or_eq_of_le htm with hlt | heq
    · exact asm_ownedOmega_eq_zero_slab ⟨ht.1, hlt⟩ hθ0 hψ0 y
    · subst heq
      exact thm_7_2_a_section_eq_zero_at_entry (F.fact_tIn_pos m hm) (F.fact_tIn_lt m hm) hcω
        (fun τ hτ y' ↦ asm_ownedOmega_eq_zero_slab hτ hθ0 hψ0 y') y
  refine ⟨?_, hω x, ?_⟩
  · rcases lt_or_eq_of_le htm with hlt | heq
    · exact asm_ownedTheta_eq_zero_slab ⟨ht.1, hlt⟩ hθ0 hψ0 x
    · subst heq
      exact thm_7_2_a_section_eq_zero_at_entry (F.fact_tIn_pos m hm) (F.fact_tIn_lt m hm) hcθ
        (fun τ hτ y ↦ asm_ownedTheta_eq_zero_slab hτ hθ0 hψ0 y) x
  · rw [show ownedOmega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) t =
        fun _ ↦ (0 : ℝ)
      from funext hω, Planar.Rc_zero]

/-- The owned vorticity force of layer `m` is even, integrable and has mean zero. -/
theorem ownedOmega_even_mean_zero {T : ℝ} {tIn : ℕ → ℝ} {R0 RH : ℝ} {θB ΨB : ℝ → R2 → ℝ}
    {θL ψL : ℕ → ℝ → R2 → ℝ} (F : BaseLayerFacts T tIn R0 RH θB ΨB θL ψL)
    (h33b : SubstForcesStatement)
    {φ₀ : R2 → ℝ} (hφ : IsUnitBump φ₀) {m : ℕ} (hm : 1 ≤ m) :
    EvenOn (Ico 0 T) (ownedOmega (Fields.layerBelow θB θL m)
      (Fields.layerBelow ΨB ψL m) (θL m) (ψL m)) ∧
    ∀ t ∈ Ico 0 T, Integrable
      (ownedOmega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) t) ∧
      ∫ x, ownedOmega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m)
        (ψL m) t x = 0 := by
  obtain ⟨-, -, hev1, hE1, hv1, hi1, -⟩ := F.thm_7_2_a_below_residuals h33b hφ (m + 1)
  obtain ⟨-, -, hev0, hE0, hv0, hi0, -⟩ := F.thm_7_2_a_below_residuals h33b hφ m
  have hint : ∀ n : ℕ, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      Romega (Fields.layerBelow θB θL n) (Fields.layerBelow ΨB ψL n) z.1 z.2)
      (Ico 0 T ×ˢ univ) →
      (∀ t ∈ Ico 0 T, ∀ x : R2, RH ≤ ‖x‖ →
        Romega (Fields.layerBelow θB θL n) (Fields.layerBelow ΨB ψL n) t x = 0) →
      ∀ t ∈ Ico 0 T, Integrable
        (Romega (Fields.layerBelow θB θL n) (Fields.layerBelow ΨB ψL n) t) := by
    intro n hE hv t ht
    exact (asm_continuous_section hE ht).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish (hv t ht))
  have hfun : ∀ t : ℝ, ownedOmega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m)
      (θL m) (ψL m) t =
      fun x ↦ Romega (Fields.layerBelow θB θL (m + 1)) (Fields.layerBelow ΨB ψL (m + 1)) t x -
        Romega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) t x :=
    fun t ↦ funext fun x ↦ thm_7_2_a_ownedOmega_eq _ _ _ _ hm t x
  refine ⟨fun t ht x ↦ ?_, fun t ht ↦ ⟨?_, ?_⟩⟩
  · rw [thm_7_2_a_ownedOmega_eq _ _ _ _ hm, thm_7_2_a_ownedOmega_eq _ _ _ _ hm, hev1 t ht x,
      hev0 t ht x]
  · rw [hfun t]
    exact (hint _ hE1 hv1 t ht).sub (hint _ hE0 hv0 t ht)
  · rw [hfun t]
    rw [integral_sub (hint _ hE1 hv1 t ht) (hint _ hE0 hv0 t ht), hi1 t ht, hi0 t ht, sub_zero]

/-- Telescoping of the residuals: the temperature and vorticity residuals of the totals, and the
velocity force, are the base ones plus the layer sum of the owned parts. -/
theorem residual_telescope {T : ℝ} {tIn : ℕ → ℝ} {R0 RH : ℝ} {θB ΨB : ℝ → R2 → ℝ}
    {θL ψL : ℕ → ℝ → R2 → ℝ} (F : BaseLayerFacts T tIn R0 RH θB ΨB θL ψL)
    (h33b : SubstForcesStatement) {φ₀ : R2 → ℝ} (hφ : IsUnitBump φ₀) {t : ℝ}
    (ht : t ∈ Ico 0 T) (x : R2) :
    Rtheta (layerTotal θB θL) (layerTotal ΨB ψL) t x =
      Rtheta θB ΨB t x +
        Fields.layerSum (fun m ↦ ownedTheta (Fields.layerBelow θB θL m)
          (Fields.layerBelow ΨB ψL m) (θL m) (ψL m)) t x ∧
    Romega (layerTotal θB θL) (layerTotal ΨB ψL) t x =
      Romega θB ΨB t x +
        Fields.layerSum (fun m ↦ ownedOmega (Fields.layerBelow θB θL m)
          (Fields.layerBelow ΨB ψL m) (θL m) (ψL m)) t x ∧
    ∀ i : Fin 2, (substFu φ₀ (layerTotal θB θL) (layerTotal ΨB ψL) t x) i =
      (substFu φ₀ θB ΨB t x) i +
        Fields.layerSum (fun m s y ↦
          (Rc φ₀ (ownedOmega (Fields.layerBelow θB θL m)
            (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) s) y) i) t x := by
  refine ⟨asmTotal_Rtheta F.thm_7_2_a_finTheta F.thm_7_2_a_finPsi ht x,
      asmTotal_Romega F.thm_7_2_a_finTheta F.thm_7_2_a_finPsi ht x, fun i ↦ ?_⟩
  obtain ⟨-, -, -, hE1, hv1, -⟩ := F.thm_7_2_a_below_residuals h33b hφ 1
  rw [asmBelow_one, asmBelow_one] at hE1 hv1
  refine asmTotal_substFu hφ F.thm_7_2_a_finTheta F.thm_7_2_a_finPsi
    (fun s hs ↦ asm_continuous_section hE1 hs) (fun s hs y hy ↦ hv1 s hs y hy.le)
    (fun m hm s hs ↦ ?_) (fun m hm s hs y hy ↦ ?_) ht x i
  · obtain ⟨-, -, -, hEm1, -⟩ := F.thm_7_2_a_below_residuals h33b hφ (m + 1)
    obtain ⟨-, -, -, hEm0, -⟩ := F.thm_7_2_a_below_residuals h33b hφ m
    have hfun : ownedOmega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) s =
        fun y ↦ Romega (Fields.layerBelow θB θL (m + 1)) (Fields.layerBelow ΨB ψL (m + 1)) s y -
          Romega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) s y :=
      funext fun y ↦ thm_7_2_a_ownedOmega_eq _ _ _ _ hm s y
    rw [hfun]
    exact (asm_continuous_section hEm1 hs).sub (asm_continuous_section hEm0 hs)
  · obtain ⟨-, -, -, -, hvm1, -⟩ := F.thm_7_2_a_below_residuals h33b hφ (m + 1)
    obtain ⟨-, -, -, -, hvm0, -⟩ := F.thm_7_2_a_below_residuals h33b hφ m
    rw [thm_7_2_a_ownedOmega_eq _ _ _ _ hm, hvm1 s hs y hy.le, hvm0 s hs y hy.le, sub_zero]

/-- Locally in time only finitely many layers own a nonzero force. -/
theorem owned_locFinite {T : ℝ} {tIn : ℕ → ℝ} {R0 RH : ℝ} {θB ΨB : ℝ → R2 → ℝ}
    {θL ψL : ℕ → ℝ → R2 → ℝ} (F : BaseLayerFacts T tIn R0 RH θB ΨB θL ψL) (φ₀ : R2 → ℝ) :
    ∀ τ : ℝ, τ < T → ∃ M : ℕ, ∀ m : ℕ, M < m → ∀ t ∈ Icc 0 τ, ∀ x : R2,
      ownedTheta (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) t x = 0 ∧
      ownedOmega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) t x = 0 ∧
      Rc φ₀ (ownedOmega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) t)
        x = 0 := by
  intro τ hτ
  obtain ⟨τ', hττ', hτ'T⟩ := exists_between hτ
  obtain ⟨M₁, hM₁⟩ := asmLocFinite_ownedTheta (Θb := θB)
      (Ψb := ΨB) F.thm_7_2_a_finTheta F.thm_7_2_a_finPsi τ' hτ'T
  obtain ⟨M₂, hM₂⟩ := asmLocFinite_ownedOmega (Θb := θB)
      (Ψb := ΨB) F.thm_7_2_a_finTheta F.thm_7_2_a_finPsi τ' hτ'T
  refine ⟨max M₁ M₂, fun m hm t ht x ↦ ?_⟩
  have ht' : t ∈ Ico 0 τ' := ⟨ht.1, ht.2.trans_lt hττ'⟩
  have h1 := hM₁ m ((le_max_left _ _).trans hm.le) t ht' x
  have h2 : ∀ y : R2, ownedOmega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m)
      (ψL m) t y = 0 :=
    fun y ↦ hM₂ m ((le_max_right _ _).trans hm.le) t ht' y
  refine ⟨h1, h2 x, ?_⟩
  rw [show ownedOmega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) t =
      fun _ ↦ (0 : ℝ)
    from funext h2, Planar.Rc_zero]

end BaseLayerFacts

/-- The velocity force map `Rc φ_0` is odd in its argument. -/
private theorem thm_7_2_a_Rc_neg (φ₀ : R2 → ℝ) (E : R2 → ℝ) (x : R2) :
    Rc φ₀ (fun y ↦ -E y) x = -Rc φ₀ E x := by
  unfold Rc bogB
  simp only [neg_smul, integral_neg]
  unfold Mat2.perp
  simp only [PiLp.neg_apply, neg_neg, neg_smul]
  abel

namespace BaseLayerFacts

/-- The residuals and velocity force of the base have finite space-time norms. -/
theorem base_cnormST_lt_top {T : ℝ} {tIn : ℕ → ℝ} {R0 RH : ℝ} {θB ΨB : ℝ → R2 → ℝ}
    {θL ψL : ℕ → ℝ → R2 → ℝ} (F : BaseLayerFacts T tIn R0 RH θB ΨB θL ψL)
    (h33e : SubstNormBoundsStatement)
    {φ₀ : R2 → ℝ} (hφ : IsUnitBump φ₀) (j : ℕ) :
    cnormST (Ico 0 T) j (Rtheta θB ΨB) < ⊤ ∧ cnormST (Ico 0 T) j (Romega θB ΨB) < ⊤ ∧
    ∀ i : Fin 2, cnormST (Ico 0 T) j (fun t x ↦ (substFu φ₀ θB ΨB t x) i) < ⊤ := by
  have hD := F.thm_7_2_a_below_substData hφ 1
  rw [asmBelow_one, asmBelow_one] at hD
  obtain ⟨-, -, hRθ, hRω, hfu, -⟩ :=
    (h33e _ _ _ _ _ hD 0).2.2.2.2.2.2.2 (fun j ↦ ⟨F.fact_thetaB_norm j, F.fact_PsiB_norm j⟩) j
  exact ⟨hRθ, hRω, hfu⟩

/-- The residuals and velocity force of the fields below `m` have finite space-time norms. -/
private theorem thm_7_2_a_below_norms {T : ℝ} {tIn : ℕ → ℝ} {R0 RH : ℝ} {θB ΨB : ℝ → R2 → ℝ}
    {θL ψL : ℕ → ℝ → R2 → ℝ} (F : BaseLayerFacts T tIn R0 RH θB ΨB θL ψL)
    (h33e : SubstNormBoundsStatement)
    {φ₀ : R2 → ℝ} (hφ : IsUnitBump φ₀) (m j : ℕ) :
    cnormST (Ico 0 T) j (Rtheta (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m)) < ⊤ ∧
    cnormST (Ico 0 T) j (Romega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m)) < ⊤ ∧
    ∀ i : Fin 2, cnormST (Ico 0 T) j
      (fun t x ↦ (substFu φ₀ (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) t x) i) <
        ⊤ := by
  obtain ⟨-, -, hRθ, hRω, hfu, -⟩ :=
    (h33e _ _ _ _ _ (F.thm_7_2_a_below_substData hφ m) 0).2.2.2.2.2.2.2
      (fun j ↦ ⟨asmBelow_cnormST_lt_top F.thm_7_2_a_slab F.fact_thetaB_smooth F.fact_thetaL_smooth
        F.fact_thetaB_norm F.fact_thetaL_norm m j, asmBelow_cnormST_lt_top F.thm_7_2_a_slab
        F.fact_PsiB_smooth F.fact_psiL_smooth F.fact_PsiB_norm F.fact_psiL_norm m j⟩) j
  exact ⟨hRθ, hRω, hfu⟩

/-- The velocity force of the owned vorticity is the difference of the velocity forces with and
without layer `m`. -/
private theorem thm_7_2_a_Rc_ownedOmega_eq {T : ℝ} {tIn : ℕ → ℝ} {R0 RH : ℝ} {θB ΨB : ℝ → R2 → ℝ}
    {θL ψL : ℕ → ℝ → R2 → ℝ} (F : BaseLayerFacts T tIn R0 RH θB ΨB θL ψL)
    (h33b : SubstForcesStatement) {φ₀ : R2 → ℝ} (hφ : IsUnitBump φ₀) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Ico 0 T) (x : R2) :
    Rc φ₀ (ownedOmega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) t) x =
      substFu φ₀ (Fields.layerBelow θB θL (m + 1)) (Fields.layerBelow ΨB ψL (m + 1)) t x -
        substFu φ₀ (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) t x := by
  obtain ⟨-, -, -, hE1, hv1, -⟩ := F.thm_7_2_a_below_residuals h33b hφ (m + 1)
  obtain ⟨-, -, -, hE0, hv0, -⟩ := F.thm_7_2_a_below_residuals h33b hφ m
  have hfun : ownedOmega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) t =
      fun y ↦ Romega (Fields.layerBelow θB θL (m + 1)) (Fields.layerBelow ΨB ψL (m + 1)) t y +
        -Romega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) t y :=
    funext fun y ↦ by rw [thm_7_2_a_ownedOmega_eq _ _ _ _ hm t y, sub_eq_add_neg]
  unfold substFu
  have hadd :=
    asm_Rc_add hφ (E₁ := Romega (Fields.layerBelow θB θL (m + 1))
        (Fields.layerBelow ΨB ψL (m + 1)) t)
    (E₂ := fun y ↦ -Romega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) t y)
    (asm_continuous_section hE1 ht) (asm_continuous_section hE0 ht).neg
    (fun y hy ↦ hv1 t ht y hy.le) (fun y hy ↦ by rw [hv0 t ht y hy.le, neg_zero]) x
  rw [hfun, hadd, thm_7_2_a_Rc_neg, ← sub_eq_add_neg]

/-- The owned forces of layer `m` have finite space-time norms. -/
theorem owned_cnormST_lt_top {T : ℝ} {tIn : ℕ → ℝ} {R0 RH : ℝ} {θB ΨB : ℝ → R2 → ℝ}
    {θL ψL : ℕ → ℝ → R2 → ℝ} (F : BaseLayerFacts T tIn R0 RH θB ΨB θL ψL)
    (h33b : SubstForcesStatement) (h33e : SubstNormBoundsStatement) {φ₀ : R2 → ℝ}
    (hφ : IsUnitBump φ₀) {m : ℕ}
    (hm : 1 ≤ m) (j : ℕ) :
    cnormST (Ico 0 T) j (ownedTheta (Fields.layerBelow θB θL m)
      (Fields.layerBelow ΨB ψL m) (θL m) (ψL m)) < ⊤ ∧
    cnormST (Ico 0 T) j (ownedOmega (Fields.layerBelow θB θL m)
      (Fields.layerBelow ΨB ψL m) (θL m) (ψL m)) < ⊤ ∧
    ∀ i : Fin 2, cnormST (Ico 0 T) j
      (fun t x ↦
        (Rc φ₀ (ownedOmega (Fields.layerBelow θB θL m)
          (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) t) x) i)
        < ⊤ := by
  obtain ⟨hR1, -, -, hE1, -, -, hF1, -⟩ := F.thm_7_2_a_below_residuals h33b hφ (m + 1)
  obtain ⟨hR0, -, -, hE0, -, -, hF0, -⟩ := F.thm_7_2_a_below_residuals h33b hφ m
  obtain ⟨n1θ, n1ω, n1u⟩ := F.thm_7_2_a_below_norms h33e hφ (m + 1) j
  obtain ⟨n0θ, n0ω, n0u⟩ := F.thm_7_2_a_below_norms h33e hφ m j
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · rw [show ownedTheta (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) =
        fun t x ↦ Rtheta (Fields.layerBelow θB θL (m + 1)) (Fields.layerBelow ΨB ψL (m + 1)) t x -
          Rtheta (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) t x
      from funext fun t ↦ funext fun x ↦ thm_7_2_a_ownedTheta_eq _ _ _ _ hm t x]
    exact lt_of_le_of_lt (Planar.SubstNormBoundsStatement.e33_cnormST_sub_le
        F.thm_7_2_a_slab j hR1 hR0)
        (ENNReal.add_lt_top.mpr ⟨n1θ, n0θ⟩)
  · rw [show ownedOmega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) =
        fun t x ↦ Romega (Fields.layerBelow θB θL (m + 1)) (Fields.layerBelow ΨB ψL (m + 1)) t x -
          Romega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) t x
      from funext fun t ↦ funext fun x ↦ thm_7_2_a_ownedOmega_eq _ _ _ _ hm t x]
    exact lt_of_le_of_lt (Planar.SubstNormBoundsStatement.e33_cnormST_sub_le
        F.thm_7_2_a_slab j hE1 hE0)
        (ENNReal.add_lt_top.mpr ⟨n1ω, n0ω⟩)
  · rw [Planar.SubstNormBoundsStatement.e33_cnormST_congr F.thm_7_2_a_slab (g₂ := fun t x ↦
        (substFu φ₀ (Fields.layerBelow θB θL (m + 1)) (Fields.layerBelow ΨB ψL (m + 1)) t x) i -
          (substFu φ₀ (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) t x) i)
      (fun τ hτ y ↦ by rw [F.thm_7_2_a_Rc_ownedOmega_eq h33b hφ hm hτ y, PiLp.sub_apply]) j]
    exact lt_of_le_of_lt (Planar.SubstNormBoundsStatement.e33_cnormST_sub_le
        F.thm_7_2_a_slab j (hF1 i) (hF0 i))
        (ENNReal.add_lt_top.mpr ⟨n1u i, n0u i⟩)

/-- The residuals and velocity force of the base are smooth. -/
theorem base_contDiffOn {T : ℝ} {tIn : ℕ → ℝ} {R0 RH : ℝ} {θB ΨB : ℝ → R2 → ℝ}
    {θL ψL : ℕ → ℝ → R2 → ℝ} (F : BaseLayerFacts T tIn R0 RH θB ΨB θL ψL)
    (h33b : SubstForcesStatement)
    {φ₀ : R2 → ℝ} (hφ : IsUnitBump φ₀) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Rtheta θB ΨB z.1 z.2) (Ico 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Romega θB ΨB z.1 z.2) (Ico 0 T ×ˢ univ) ∧
    ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (substFu φ₀ θB ΨB z.1 z.2) i)
      (Ico 0 T ×ˢ univ) := by
  obtain ⟨hR, -, -, hE, -, -, hF, -⟩ := F.thm_7_2_a_below_residuals h33b hφ 1
  rw [asmBelow_one, asmBelow_one] at hR hE hF
  exact ⟨hR, hE, hF⟩

/-- The owned forces of layer `m` and the velocity force of its owned vorticity are smooth. -/
theorem owned_contDiffOn {T : ℝ} {tIn : ℕ → ℝ} {R0 RH : ℝ} {θB ΨB : ℝ → R2 → ℝ}
    {θL ψL : ℕ → ℝ → R2 → ℝ} (F : BaseLayerFacts T tIn R0 RH θB ΨB θL ψL)
    (h33b : SubstForcesStatement) {φ₀ : R2 → ℝ} (hφ : IsUnitBump φ₀) {m : ℕ} (hm : 1 ≤ m) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        ownedTheta (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) z.1 z.2)
          (Ico 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        ownedOmega (Fields.layerBelow θB θL m) (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) z.1 z.2)
          (Ico 0 T ×ˢ univ) ∧
    ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        (Rc φ₀ (ownedOmega (Fields.layerBelow θB θL m)
          (Fields.layerBelow ΨB ψL m) (θL m) (ψL m) z.1) z.2) i)
      (Ico 0 T ×ˢ univ) := by
  obtain ⟨hR1, -, -, hE1, -, -, hF1, -⟩ := F.thm_7_2_a_below_residuals h33b hφ (m + 1)
  obtain ⟨hR0, -, -, hE0, -, -, hF0, -⟩ := F.thm_7_2_a_below_residuals h33b hφ m
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · simp only [thm_7_2_a_ownedTheta_eq _ _ _ _ hm]
    exact hR1.sub hR0
  · simp only [thm_7_2_a_ownedOmega_eq _ _ _ _ hm]
    exact hE1.sub hE0
  · refine ((hF1 i).sub (hF0 i)).congr (fun z hz ↦ ?_)
    rw [F.thm_7_2_a_Rc_ownedOmega_eq h33b hφ hm (mem_prod.mp hz).1 z.2, PiLp.sub_apply]

end BaseLayerFacts

end AffineCore.Construction.Assembly.OwnedForces
