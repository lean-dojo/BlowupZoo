/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Framework.ODE.Propagator

import BoussinesqBlowup.Main
import BoussinesqBlowup.Hypotheses
import AffineCore.Design.Statement.Planar
import AffineCore.Design.Statement.Readout
public import AffineCore.Assembly.Statement.Uniqueness
import AffineCore.Design.Statement.Datum
import AffineCore.Design.Statement.Schedule
public import AffineCore.Assembly.Construction.TotalsAux
import AffineCore.Cascade.Proofs.Planar.SubstPressure
import AffineCore.Interface.Proofs.DeliveredFrameRelations
import CAS.CEGA
import AffineCore.Cascade.Construction.Lem58aChildAux
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Helpers for Proposition 7.3

Helpers of the manuscript's Proposition 7.3 (`AssembledDataClassStatement.proof`) about the
assembled fields, the totals `layerTotal` of the base and the layers turned into a velocity, a
pressure and forces by substitution (`substU`, `substP`, `substFu`). Per time the substituted fields
are differentiable, in the class `InClassP`, with even vorticity and pressure and vanishing velocity
and pressure at the origin (`perTime_symmetry_of_substData`). They vanish outside the support radius
(`vanish_outside_of_substData`), and at `t = 0` the fluid is at rest and the momentum equation
reduces to the balance of pressure, buoyancy and force (`momentum_balance_zero`).

At the origin the skeleton can be read off the totals: at every time before the next planting, the
total temperature has gradient `Gbelow` there and the total velocity has derivative `Dbelow`, which
is trace free with vorticity `2 ψ' + Σ ramp_j Ω_j` (`originReadings_succ`, `originReadings_first`).
The rotational part `prop_7_3_rotPart` of a matrix is its curl.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace
open scoped ContDiff

namespace AffineCore.Assembly

open BoussinesqBlowup Planar Mat2

namespace AssembledFields

/-- The rotational part `M_{10} - M_{01}` of a 2×2 matrix, the curl of the linear field
`x ↦ M x`. -/
private def prop_7_3_rotPart (M : Mat2) : ℝ := entry M 1 0 - entry M 0 1

/-- The rotational part is additive. -/
private theorem prop_7_3_rotPart_add (M M' : Mat2) :
    prop_7_3_rotPart (M + M') = prop_7_3_rotPart M + prop_7_3_rotPart M' := by
  unfold prop_7_3_rotPart; rw [add_entry, add_entry]; ring

/-- The rotational part commutes with scalars. -/
private theorem prop_7_3_rotPart_smul (c : ℝ) (M : Mat2) :
    prop_7_3_rotPart (c • M) = c * prop_7_3_rotPart M := by
  unfold prop_7_3_rotPart; rw [entry_smul, entry_smul]; ring

/-- The rotational part of a finite sum is the sum of the rotational parts. -/
private theorem prop_7_3_rotPart_sum {ι : Type*} (s : Finset ι) (F : ι → Mat2) :
    prop_7_3_rotPart (∑ j ∈ s, F j) = ∑ j ∈ s, prop_7_3_rotPart (F j) := by
  unfold prop_7_3_rotPart
  rw [entry_sum, entry_sum, ← Finset.sum_sub_distrib]

/-- The rotation generator has rotational part `2`. -/
private theorem prop_7_3_rotPart_rotGen : prop_7_3_rotPart rotGen = 2 := by
  obtain ⟨_, h01, h10, _⟩ := entry_ofEntries (0 : ℝ) (-1) 1 0
  unfold prop_7_3_rotPart rotGen
  rw [h01, h10]; ring

/-- The shear `perp v ⊗ v` has rotational part `‖v‖²`. -/
private theorem prop_7_3_rotPart_outer_perp (v : R2) :
    prop_7_3_rotPart (outer (perp v) v) = ‖v‖ ^ 2 := by
  unfold prop_7_3_rotPart
  obtain ⟨p0, p1⟩ := perp_coord v
  rw [Mat2.entry_outer, Mat2.entry_outer, p0, p1, normSq_coord]; ring

/-- `unitAt φ` has unit length. -/
private theorem prop_7_3_norm_unitAt (φ : ℝ) : ‖unitAt φ‖ ^ 2 = 1 := by
  obtain ⟨h0, h1⟩ := unitAt_coord φ
  rw [normSq_coord, h0, h1, Real.sin_sq_add_cos_sq]

/-- The readout directions `ê_j` have unit length. -/
private theorem prop_7_3_norm_ehat (S : SkeletonReadout) (j : ℕ) (t : ℝ) :
    ‖S.ehat j t‖ ^ 2 = 1 := by
  unfold SkeletonReadout.ehat
  split_ifs <;> exact prop_7_3_norm_unitAt _

/-- The rotational part of the strain below layer `m + 1` is `2 ψ' + Σ_{j ≤ m} ramp_j Ω_j`. -/
private theorem prop_7_3_rotPart_Dbelow (S : SkeletonReadout) (P : DesignParams)
    (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (t : ℝ) :
    prop_7_3_rotPart (S.Dbelow P N1 k (m + 1) t) =
      2 * S.psidot t + ∑ j ∈ Finset.Icc 1 m, S.ramp P N1 k j t * S.Omega j t := by
  unfold SkeletonReadout.Dbelow
  rw [prop_7_3_rotPart_add, prop_7_3_rotPart_smul, prop_7_3_rotPart_rotGen, prop_7_3_rotPart_sum]
  have hI : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := rfl
  rw [hI, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [prop_7_3_rotPart_smul, prop_7_3_rotPart_outer_perp, prop_7_3_norm_ehat, mul_one]

/-- The curl of a field at a point is the rotational part of its derivative there. -/
private theorem prop_7_3_curl2_of_hasFDerivAt {v : R2 → R2} {D : Mat2} {x : R2}
    (h : HasFDerivAt v D x) :
    curl2 v x = prop_7_3_rotPart D := by
  have hc : ∀ i : Fin 2, HasFDerivAt (fun y ↦ (v y) i) ((EuclideanSpace.proj i).comp D) x := by
    intro i
    have := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).comp x h
    exact this
  unfold curl2 pd prop_7_3_rotPart entry
  rw [(hc 1).fderiv, (hc 0).fderiv]
  rfl

/-- A velocity whose components are smooth on `I × R2` is differentiable in space at every
`t ∈ I`. -/
private theorem prop_7_3_section_differentiable_vec {I : Set ℝ} {v : ℝ → R2 → R2}
    (hv : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (v z.1 z.2) i) (I ×ˢ univ)) {t : ℝ}
    (ht : t ∈ I) : Differentiable ℝ (v t) := by
  rw [differentiable_euclidean]
  intro i
  exact (contDiff_time_slice
      (g := fun τ y ↦ (v τ y) i) (hv i) ht).differentiable
    (by simp)

/-- The curl of the substituted velocity `substU Ψ` is the substituted vorticity `substOmega Ψ`. -/
theorem curl2_substU {I : Set ℝ} {Ψ : ℝ → R2 → ℝ}
    (hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ψ z.1 z.2) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) :
    curl2 (substU Ψ t) = substOmega Ψ t := by
  funext x
  exact Planar.SubstPressureStatement.curl2_perpGrad
      (contDiff_time_slice hΨ ht) x

/-- A field that vanishes outside the ball of radius `R` has zero curl outside it. -/
private theorem prop_7_3_curl2_eq_zero_of_vanish {v : R2 → R2} {R : ℝ}
    (hv : ∀ y : R2, R ≤ ‖y‖ → v y = 0)
    {x : R2} (hx : R < ‖x‖) : curl2 v x = 0 := by
  have hopen : IsOpen {y : R2 | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hev : ∀ j : Fin 2, (fun y ↦ (v y) j) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    intro j
    filter_upwards [hopen.mem_nhds hx] with y hy
    change (v y) j = 0
    rw [hv y (le_of_lt hy)]; rfl
  unfold curl2 pd
  rw [(hev 1).fderiv_eq, (hev 0).fderiv_eq]
  simp

/-- Per-time properties of the substituted fields, given Proposition 3.3 (a), (b), (c) and
substitution data: differentiability of `Θ`, `u`, `f_u`, `p`, membership of `(Θ, u)` and of the
forces in `InClassP`, evenness of both vorticities and of the pressure, and `u(0) = 0`,
`p(0) = 0`. -/
theorem perTime_symmetry_of_substData (h33a : SubstVelocityStatement) (h33b : SubstForcesStatement)
    (h33c : SubstPressureStatement) {T : ℝ}
    {φ₀ : R2 → ℝ} {Θ Ψ : ℝ → R2 → ℝ} {R : ℝ} (hD : SubstData (Ico 0 T) φ₀ Θ Ψ R) :
    ∀ t ∈ Ico 0 T,
      Differentiable ℝ (Θ t) ∧ Differentiable ℝ (substU Ψ t) ∧
      Differentiable ℝ (substFu φ₀ Θ Ψ t) ∧ Differentiable ℝ (substP φ₀ Θ Ψ t) ∧
      InClassP (Θ t) (substU Ψ t) ∧ InClassP (Rtheta Θ Ψ t) (substFu φ₀ Θ Ψ t) ∧
      (∀ x : R2, curl2 (substU Ψ t) (-x) = curl2 (substU Ψ t) x) ∧
      (∀ x : R2, curl2 (substFu φ₀ Θ Ψ t) (-x) = curl2 (substFu φ₀ Θ Ψ t) x) ∧
      (∀ x : R2, substP φ₀ Θ Ψ t (-x) = substP φ₀ Θ Ψ t x) ∧
      substU Ψ t 0 = 0 ∧ substP φ₀ Θ Ψ t 0 = 0 := by
  obtain ⟨husm, huodd, -, -, hgauge, hωeven, -⟩ := h33a _ _ _ _ _ hD
  obtain ⟨hθodd, -, -, hEeven, -, -, -, hfuodd, hfusm, -, hcurlfu, -⟩ := h33b _ _ _ _ _ hD
  obtain ⟨-, -, -, -, hpsm, hpeven, hp0, -⟩ := h33c _ _ _ _ _ hD
  obtain ⟨-, -, hΘsm, hΨsm, hodd, -⟩ := hD
  intro t ht
  refine ⟨(contDiff_time_slice hΘsm ht).differentiable (by simp),
    prop_7_3_section_differentiable_vec husm ht, prop_7_3_section_differentiable_vec hfusm ht,
    (contDiff_time_slice hpsm ht).differentiable (by simp),
      ⟨hodd t ht, huodd t ht⟩,
    ⟨hθodd t ht, hfuodd t ht⟩, ?_, ?_, hpeven t ht, (hgauge t ht).1, hp0 t ht⟩
  · intro x
    rw [curl2_substU hΨsm ht]
    exact hωeven t ht x
  · intro x
    rw [hcurlfu t ht, hcurlfu t ht]
    exact hEeven t ht x

/-- Outside the support radius the temperature, the vorticity, the temperature force and the
velocity force vanish. -/
theorem vanish_outside_of_substData (h33a : SubstVelocityStatement) (h33b : SubstForcesStatement)
    {T : ℝ} {φ₀ : R2 → ℝ}
    {Θ Ψ : ℝ → R2 → ℝ} {R : ℝ} (hD : SubstData (Ico 0 T) φ₀ Θ Ψ R) :
    ∀ t ∈ Ico 0 T, ∀ x : R2, R < ‖x‖ →
      Θ t x = 0 ∧ curl2 (substU Ψ t) x = 0 ∧ Rtheta Θ Ψ t x = 0 ∧ substFu φ₀ Θ Ψ t x = 0 := by
  obtain ⟨-, -, -, huvan, -⟩ := h33a _ _ _ _ _ hD
  obtain ⟨-, -, hθvan, -, -, -, -, -, -, hfuvan, -⟩ := h33b _ _ _ _ _ hD
  obtain ⟨-, -, -, -, -, -, -, hvan⟩ := hD
  intro t ht x hx
  exact ⟨(hvan t ht x hx.le).1, prop_7_3_curl2_eq_zero_of_vanish (huvan t ht) hx,
    hθvan t ht x hx.le, hfuvan t ht x hx⟩

/-- A classical solution in the Lipschitz class on `[0, τ]` with `τ < T` is in the class
`InXClass τ`. -/
theorem inXClass_of_inLipschitzClass {T τ : ℝ} {θ p fθ : ℝ → R2 → ℝ} {u fu : ℝ → R2 → R2}
    (hCB : ClassicalBoussinesq 1 T θ p u fu fθ) (hL : InLipschitzClass 1 τ θ u fθ fu)
    (hτT : τ < T) : InXClass τ θ u where
  lip := hL.lip
  divFree := by
    refine (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun z hz ↦ ?_
    exact hCB.divFree z.1 ⟨hz.1.1, hz.1.2.trans_lt hτT⟩ z.2
  energy := by
    obtain ⟨M, hM⟩ := hL.energy
    refine ⟨M + M, (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_⟩
    obtain ⟨hu, hθ, hu', hθ'⟩ := hM t ht
    exact ⟨hθ, hu, by linarith⟩
  gradBounded := by
    obtain ⟨M, hM⟩ := hL.gradBounded
    refine ⟨M, (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun z hz ↦ ?_⟩
    exact hM z.1 hz.1 z.2

/-- While the stream function vanishes on `[0, δ]`, so does the substituted velocity. -/
private theorem prop_7_3_substU_eq_zero {Ψ : ℝ → R2 → ℝ} {δ : ℝ}
    (hΨ0 : ∀ τ ∈ Icc 0 δ, ∀ x : R2, Ψ τ x = 0) {τ : ℝ} (hτ : τ ∈ Icc 0 δ) (x : R2) :
    substU Ψ τ x = 0 := by
  have h : Ψ τ = fun _ ↦ 0 := funext (hΨ0 τ hτ)
  unfold substU
  rw [h]
  exact BoussinesqBlowup.perpGrad_zero x

/-- With the stream function zero on `[0, δ]`, the velocity at `t = 0` is the datum `uIn = 0`. -/
theorem substU_zero_eq_uIn {Ψ : ℝ → R2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hΨ0 : ∀ τ ∈ Icc 0 δ, ∀ x : R2, Ψ τ x = 0) : substU Ψ 0 = uIn := by
  funext x
  rw [prop_7_3_substU_eq_zero hΨ0 ⟨le_rfl, hδ.le⟩ x]
  rfl

/-- With the stream function zero on `[0, δ]`, the velocity at `t = 0` has zero derivative at the
origin. -/
theorem hasFDerivAt_substU_zero {Ψ : ℝ → R2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hΨ0 : ∀ τ ∈ Icc 0 δ, ∀ x : R2, Ψ τ x = 0) : HasFDerivAt (substU Ψ 0) (0 : Mat2) 0 := by
  rw [substU_zero_eq_uIn hδ hΨ0]
  exact hasFDerivAt_const (𝕜 := ℝ) (0 : R2) (0 : R2)

/-- With the stream function zero on `[0, δ]`, the velocity has zero time derivative at `t = 0`. -/
private theorem prop_7_3_pdt_substU_zero {Ψ : ℝ → R2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hΨ0 : ∀ τ ∈ Icc 0 δ, ∀ x : R2, Ψ τ x = 0) (i : Fin 2) (x : R2) :
    pdt (fun τ y ↦ (substU Ψ τ y) i) 0 x = 0 := by
  unfold pdt
  have hev : (fun τ ↦ (substU Ψ τ x) i) =ᶠ[𝓝[Ici 0] 0] fun _ ↦ (0 : ℝ) := by
    have hmem : Icc 0 δ ∈ 𝓝[Ici (0 : ℝ)] 0 := Icc_mem_nhdsGE hδ
    filter_upwards [hmem] with τ hτ
    rw [prop_7_3_substU_eq_zero hΨ0 hτ x]
    rfl
  rw [hev.derivWithin_eq (by rw [prop_7_3_substU_eq_zero hΨ0 ⟨le_rfl, hδ.le⟩ x]; rfl)]
  simp

/-- With the stream function zero on `[0, δ]`, there is no advection at `t = 0`. -/
private theorem prop_7_3_advect_substU_zero {Ψ : ℝ → R2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hΨ0 : ∀ τ ∈ Icc 0 δ, ∀ x : R2, Ψ τ x = 0) (g : R2 → ℝ) (x : R2) :
    advect (substU Ψ 0) g x = 0 := by
  unfold advect
  rw [prop_7_3_substU_eq_zero hΨ0 ⟨le_rfl, hδ.le⟩ x]
  simp

/-- Momentum balance at `t = 0`: with the fluid at rest on `[0, δ]` and `Θ 0 = θ_in`, the pressure
and the velocity force are differentiable and `∂_i p = θ_in δ_{i1} + (f_u)_i`. -/
theorem momentum_balance_zero (h33a : SubstVelocityStatement) (h33b : SubstForcesStatement)
    (h33c : SubstPressureStatement)
    (h33d : SubstSolvesStatement) {T : ℝ} (hT : 0 < T) {φ₀ : R2 → ℝ} {Θ Ψ : ℝ → R2 → ℝ} {R : ℝ}
    (hD : SubstData (Ico 0 T) φ₀ Θ Ψ R) {δ : ℝ} (hδ : 0 < δ)
    (hΨ0 : ∀ τ ∈ Icc 0 δ, ∀ x : R2, Ψ τ x = 0) {θin : R2 → ℝ} (hΘ0 : Θ 0 = θin) :
    Differentiable ℝ (substP φ₀ Θ Ψ 0) ∧ Differentiable ℝ (substFu φ₀ Θ Ψ 0) ∧
      ∀ x : R2, ∀ i : Fin 2,
        pd i (substP φ₀ Θ Ψ 0) x = θin x * (if i = 1 then 1 else 0) + (substFu φ₀ Θ Ψ 0 x) i := by
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  obtain ⟨-, -, hfu, hp, -⟩ := perTime_symmetry_of_substData h33a h33b h33c hD 0 h0
  refine ⟨hp, hfu, fun x i ↦ ?_⟩
  have heq := ((h33d _ _ _ _ _ hD) 0 h0 x).2.1 i
  rw [prop_7_3_pdt_substU_zero hδ hΨ0, prop_7_3_advect_substU_zero hδ hΨ0, hΘ0] at heq
  simpa using heq

/-- If the temperature is smooth on `[0, T) × R2` and equals `θ_in` at `t = 0`, then `θ_in` is
differentiable. -/
theorem datum_differentiable {T : ℝ} (hT : 0 < T) {Θ : ℝ → R2 → ℝ}
    (hΘ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Θ z.1 z.2) (Ico 0 T ×ˢ univ)) {θin : R2 → ℝ}
    (hΘ0 : Θ 0 = θin) : Differentiable ℝ θin := by
  rw [← hΘ0]
  exact (contDiff_time_slice hΘ ⟨le_rfl, hT⟩).differentiable (by simp)

/-- At `t = 0` the curl of the substituted velocity force is the vorticity residual `Romega`. -/
theorem curl2_substFu_zero (h33b : SubstForcesStatement) {T : ℝ} (hT : 0 < T) {φ₀ : R2 → ℝ}
    {Θ Ψ : ℝ → R2 → ℝ} {R : ℝ} (hD : SubstData (Ico 0 T) φ₀ Θ Ψ R) (x : R2) :
    curl2 (substFu φ₀ Θ Ψ 0) x = Romega Θ Ψ 0 x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcurl, -⟩ := h33b _ _ _ _ _ hD
  exact hcurl 0 ⟨le_rfl, hT⟩ x

/-- A function that vanishes at the times of `[0, T)` below `1` has derivative zero within
`[0, T)` at every such time. -/
private theorem hasDerivWithinAt_Ico_eq_zero {T t d : ℝ} {f : ℝ → ℝ} (ht : t ∈ Ico 0 T)
    (ht1 : t < 1) (hd : HasDerivWithinAt f d (Ico 0 T) t)
    (hf : ∀ s ∈ Ico 0 T, s < 1 → f s = 0) : d = 0 := by
  have hev : f =ᶠ[𝓝[Ico 0 T] t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [inter_mem_nhdsWithin (Ico 0 T) (Iio_mem_nhds ht1)] with s hs
    exact hf s hs.1 hs.2
  exact (uniqueDiffOn_Ico 0 T t ht).eq_deriv _
    (hd.congr_of_eventuallyEq hev.symm (hf t ht ht1).symm) (hasDerivWithinAt_const _ _ _)

/-- If `ψ` vanishes on `[0, 1]`, its derivative vanishes on `[0, 1)`. -/
theorem psidot_eq_zero_of_lt_one {T : ℝ} {ψ ψd : ℝ → ℝ}
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt ψ (ψd t) (Ico 0 T) t)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ψ t = 0) {t : ℝ} (ht : t ∈ Ico 0 T) (ht1 : t < 1) : ψd t = 0 :=
  hasDerivWithinAt_Ico_eq_zero ht ht1 (hd t ht) fun s hs hs1 ↦ h0 s ⟨hs.1, hs1.le⟩

/-- If `ψ` vanishes on `[0, 1]`, its second derivative at `t = 0` is zero. -/
private theorem prop_7_3_psiddot_zero_eq_zero {T : ℝ} (hT : 0 < T) {ψ ψd : ℝ → ℝ}
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt ψ (ψd t) (Ico 0 T) t)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ψ t = 0) {a : ℝ} (ha : HasDerivWithinAt ψd a (Ico 0 T) 0) :
    a = 0 :=
  hasDerivWithinAt_Ico_eq_zero ⟨le_rfl, hT⟩ one_pos ha fun _ hs hs1 ↦
    psidot_eq_zero_of_lt_one hd h0 hs hs1

/-- With `ψ = 0` the base direction is `e_1`. -/
private theorem prop_7_3_ehat_zero_of_psi {S : SkeletonReadout} {t : ℝ} (h : S.psi t = 0) :
    S.ehat 0 t = e 1 := by
  unfold SkeletonReadout.ehat
  rw [ite_eq_left rfl, h, neg_zero]
  unfold unitAt
  rw [Real.sin_zero, Real.cos_zero, zero_smul, one_smul, zero_add]

/-- The rotated gradient is `(-∂_1 f, ∂_0 f)`, by definition. -/
private theorem prop_7_3_perpGrad_eq (f : R2 → ℝ) (x : R2) :
    perpGrad f x = -(fderiv ℝ f x (e 1)) • e 0 + (fderiv ℝ f x (e 0)) • e 1 := rfl

/-- The rotated gradient of a finite sum of differentiable functions is the sum. -/
private theorem prop_7_3_perpGrad_sum {ι : Type*} (s : Finset ι) (F : ι → R2 → ℝ) (x : R2)
    (h : ∀ j ∈ s, DifferentiableAt ℝ (F j) x) :
    perpGrad (fun y ↦ ∑ j ∈ s, F j y) x = ∑ j ∈ s, perpGrad (F j) x := by
  simp only [prop_7_3_perpGrad_eq]
  rw [fderiv_fun_sum h]
  simp only [FunLike.coe_sum, Finset.sum_apply, Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib, Finset.sum_smul]

/-- The gradient below layer `m + 1` is `-A_0 ê_0 - Σ_{j ≤ m} ramp_j A_j ê_j`. -/
private theorem prop_7_3_Gbelow_succ (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (t : ℝ) :
    S.Gbelow P N1 k (m + 1) t
      = (-P.A0) • S.ehat 0 t + ∑ j ∈ Finset.Icc 1 m, (-(S.ramp P N1 k j t * S.Aamp P N1 j t)) •
        S.ehat j t := by
  have h0 : S.ramp P N1 k 0 t * S.Aamp P N1 0 t = P.A0 := by cas
  unfold SkeletonReadout.Gbelow
  rw [Finset.sum_range_succ', h0, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel, neg_add, add_comm, ← Finset.sum_neg_distrib, neg_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_comm 1 j, neg_smul]

/-- The strain below layer `m + 1` is `ψ' R + Σ_{j ≤ m} ramp_j Ω_j (perp ê_j ⊗ ê_j)`, by
definition. -/
private theorem prop_7_3_Dbelow_succ (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (t : ℝ) :
    S.Dbelow P N1 k (m + 1) t
      = S.psidot t • Mat2.rotGen +
          ∑ j ∈ Finset.Icc 1 m, (S.ramp P N1 k j t * S.Omega j t)
            • Mat2.outer (Mat2.perp (S.ehat j t)) (S.ehat j t) := by rfl

/-- If the temperature is the base plus layers `1..m` and each has the derivative of its reading at
the origin, the sum has derivative `⟨G_below(m + 1), ·⟩` there. -/
private theorem prop_7_3_originG (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ)
    (t : ℝ) (θt θbt : R2 → ℝ) (θLt : ℕ → R2 → ℝ)
    (hsum : θt = fun x ↦ θbt x + ∑ j ∈ Finset.Icc 1 m, θLt j x)
    (hb : HasFDerivAt θbt (innerSL ℝ ((-P.A0) • S.ehat 0 t)) 0)
    (hL : ∀ j ∈ Finset.Icc 1 m,
      HasFDerivAt (θLt j) (innerSL ℝ ((-(S.ramp P N1 k j t * S.Aamp P N1 j t)) • S.ehat j t)) 0) :
    HasFDerivAt θt (innerSL ℝ (S.Gbelow P N1 k (m + 1) t)) 0 := by
  rw [hsum, prop_7_3_Gbelow_succ, map_add, map_sum]
  exact hb.add (HasFDerivAt.fun_sum hL)

/-- If the stream function is the base plus layers `1..m` and each rotated gradient has the
derivative of its strain reading at the origin, the total has derivative `D_below(m + 1)` there. -/
private theorem prop_7_3_originD (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ)
    (t : ℝ) (Ψt Ψbt : R2 → ℝ) (ψLt : ℕ → R2 → ℝ)
    (hsum : Ψt = fun x ↦ Ψbt x + ∑ j ∈ Finset.Icc 1 m, ψLt j x)
    (hbd : Differentiable ℝ Ψbt) (hLd : ∀ j ∈ Finset.Icc 1 m, Differentiable ℝ (ψLt j))
    (hb : HasFDerivAt (perpGrad Ψbt) (S.psidot t • Mat2.rotGen) 0)
    (hL : ∀ j ∈ Finset.Icc 1 m, HasFDerivAt (perpGrad (ψLt j))
      ((S.ramp P N1 k j t * S.Omega j t) • Mat2.outer (Mat2.perp (S.ehat j t)) (S.ehat j t)) 0) :
    HasFDerivAt (perpGrad Ψt) (S.Dbelow P N1 k (m + 1) t) 0 := by
  have hsplit : perpGrad Ψt = fun x ↦ perpGrad Ψbt x + ∑ j ∈ Finset.Icc 1 m,
      perpGrad (ψLt j) x := by
    funext x
    rw [hsum, Construction.Cascade.OwnedOmegaLinear.perpGrad_add_58 (hbd x)
        (DifferentiableAt.fun_sum fun j hj ↦ hLd j hj x),
      prop_7_3_perpGrad_sum _ _ x fun j hj ↦ hLd j hj x]
  rw [hsplit, prop_7_3_Dbelow_succ]
  exact hb.add (HasFDerivAt.fun_sum hL)

/-- A function equal to `c ⟨v, ·⟩` near the origin has derivative `⟨c v, ·⟩` there. -/
theorem hasFDerivAt_zero_of_eq_inner (f : R2 → ℝ) (c : ℝ) (v : R2) (U : Set R2) (hU : IsOpen U)
    (h0 : (0 : R2) ∈ U) (hf : ∀ y ∈ U, f y = c * inner ℝ v y) :
    HasFDerivAt f (innerSL ℝ (c • v)) 0 := by
  have h1 : HasFDerivAt (fun y : R2 ↦ c * inner ℝ v y) (innerSL ℝ (c • v)) 0 := by
    have h := ((innerSL ℝ v : R2 →L[ℝ] ℝ).hasFDerivAt (x := (0 : R2))).const_mul c
    have he : c • (innerSL ℝ v : R2 →L[ℝ] ℝ) = innerSL ℝ (c • v) := by norm_num
    rw [← he]
    exact h
  exact h1.congr_of_eventuallyEq (by
    filter_upwards [hU.mem_nhds h0] with y hy
    exact hf y hy)

/-- A stream function whose rotated gradient is the shear `(a ⟨ê, y⟩) perp ê` near the origin has
derivative `a (perp ê ⊗ ê)` there. -/
theorem hasFDerivAt_perpGrad_zero_of_shear (ψ : R2 → ℝ) (a : ℝ) (eh : R2) (U : Set R2)
    (hU : IsOpen U) (h0 : (0 : R2) ∈ U)
    (hψ : ∀ y ∈ U, perpGrad ψ y = (a * inner ℝ eh y) • Mat2.perp eh) :
    HasFDerivAt (perpGrad ψ) (a • Mat2.outer (Mat2.perp eh) eh) 0 := by
  have h1 : HasFDerivAt (fun y : R2 ↦ (a * inner ℝ eh y) • Mat2.perp eh)
      (a • Mat2.outer (Mat2.perp eh) eh) 0 := by
    have h := (((innerSL ℝ eh : R2 →L[ℝ] ℝ).hasFDerivAt (x := (0 : R2))).const_mul a).smul_const
      (Mat2.perp eh)
    have he : (a • (innerSL ℝ eh : R2 →L[ℝ] ℝ)).smulRight (Mat2.perp eh) =
        a • Mat2.outer (Mat2.perp eh) eh := by
      ext y
      simp [Mat2.outer_apply, smul_smul]
    rw [← he]
    exact h
  exact h1.congr_of_eventuallyEq (by
    filter_upwards [hU.mem_nhds h0] with y hy
    exact hψ y hy)

open Construction.Assembly.TotalsAux
open AffineCore.Fields (layerTotal)

/-- Before the planting time of layer `m + 1`, the total is the base plus layers `1..m`, as later
layers still vanish. -/
private theorem prop_7_3_total_eq_finite {Gb : ℝ → R2 → ℝ} {g : ℕ → ℝ → R2 → ℝ} {tIn : ℕ → ℝ}
    (hvan : ∀ j, 1 ≤ j → ∀ s, s ≤ tIn j → ∀ x : R2, g j s x = 0) {m : ℕ} {t : ℝ}
    (hmono : ∀ j, m + 1 ≤ j → tIn (m + 1) ≤ tIn j) (ht : t ≤ tIn (m + 1)) :
    layerTotal Gb g t = fun x ↦ Gb t x + ∑ j ∈ Finset.Icc 1 m, g j t x := by
  funext x
  unfold layerTotal
  rw [asmSum_eq_sum (M := m + 1)
    (fun j hj ↦ hvan j (le_trans (Nat.succ_le_succ (Nat.zero_le m)) hj) t
      (ht.trans (hmono j hj)) x)]
  rfl

/-- At a time `s` before every planting time the total is the base alone, as every layer still
vanishes. -/
private theorem layerTotal_eq_base {Gb : ℝ → R2 → ℝ} {g : ℕ → ℝ → R2 → ℝ} {tIn : ℕ → ℝ}
    (hvan : ∀ j, 1 ≤ j → ∀ s, s ≤ tIn j → ∀ x : R2, g j s x = 0) {s : ℝ}
    (hs : ∀ j, 1 ≤ j → s ≤ tIn j) : layerTotal Gb g s = Gb s := by
  funext y
  unfold layerTotal
  rw [asmSum_eq_sum (M := 1) (fun j hj ↦ hvan j hj s (hs j hj) y)]
  simp

/-- Before every planting time the total is the base alone, on `[0, τ)`. -/
private theorem prop_7_3_total_eq_base_slab {Gb : ℝ → R2 → ℝ} {g : ℕ → ℝ → R2 → ℝ} {tIn : ℕ → ℝ}
    (hvan : ∀ j, 1 ≤ j → ∀ s, s ≤ tIn j → ∀ x : R2, g j s x = 0) {τ : ℝ}
    (hτ : ∀ j, 1 ≤ j → τ ≤ tIn j) : ∀ s ∈ Ico 0 τ, ∀ y : R2, layerTotal Gb g s y = Gb s y :=
  fun _ hs y ↦ congrFun (layerTotal_eq_base hvan fun j hj ↦ hs.2.le.trans (hτ j hj)) y

/-- At `t = 0` the total is the datum when the base equals it. -/
theorem asmTotal_zero_eq {Gb : ℝ → R2 → ℝ} {g : ℕ → ℝ → R2 → ℝ} {tIn : ℕ → ℝ}
    (hvan : ∀ j, 1 ≤ j → ∀ s, s ≤ tIn j → ∀ x : R2, g j s x = 0)
    (hpos : ∀ j, 1 ≤ j → 0 ≤ tIn j) {θin : R2 → ℝ} (hGb : ∀ x : R2, Gb 0 x = θin x) :
    layerTotal Gb g 0 = θin := by
  rw [layerTotal_eq_base hvan hpos]
  exact funext hGb

/-- If the base vanishes on `[0, δ]` before every planting, so does the total. -/
theorem asmTotal_eq_zero_of_rest {Gb : ℝ → R2 → ℝ} {g : ℕ → ℝ → R2 → ℝ} {tIn : ℕ → ℝ}
    (hvan : ∀ j, 1 ≤ j → ∀ s, s ≤ tIn j → ∀ x : R2, g j s x = 0) {δ : ℝ}
    (hδ : ∀ j, 1 ≤ j → δ ≤ tIn j) (hGb : ∀ τ ∈ Icc 0 δ, ∀ x : R2, Gb τ x = 0) :
    ∀ τ ∈ Icc 0 δ, ∀ x : R2, layerTotal Gb g τ x = 0 := by
  intro τ hτ x
  rw [layerTotal_eq_base hvan fun j hj ↦ hτ.2.trans (hδ j hj)]
  exact hGb τ hτ x

/-- At `t = 0`, before any planting, the vorticity residual of the totals is that of the base. -/
theorem Romega_asmTotal_zero {Θb Ψb : ℝ → R2 → ℝ} {θ ψ : ℕ → ℝ → R2 → ℝ} {tIn : ℕ → ℝ}
    (hvanθ : ∀ j, 1 ≤ j → ∀ s, s ≤ tIn j → ∀ x : R2, θ j s x = 0)
    (hvanψ : ∀ j, 1 ≤ j → ∀ s, s ≤ tIn j → ∀ x : R2, ψ j s x = 0) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ∀ j, 1 ≤ j → τ ≤ tIn j) (x : R2) :
    Romega (layerTotal Θb θ) (layerTotal Ψb ψ) 0 x = Romega Θb Ψb 0 x :=
  asm_Romega_congr_slab ⟨le_rfl, hτ0⟩ (prop_7_3_total_eq_base_slab hvanθ hτ)
    (prop_7_3_total_eq_base_slab hvanψ hτ) x

/-- At `t = 0` the base vorticity force is `-∂_0 θ_in`, since `ψ''(0) = 0`. -/
theorem baseE_zero_eq_neg_pd {T : ℝ} (hT : 0 < T) {ψ ψd : ℝ → ℝ}
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt ψ (ψd t) (Ico 0 T) t)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ψ t = 0) {Eb Θb : ℝ → R2 → ℝ} {L θin : R2 → ℝ}
    (hE : ∃ a : ℝ, HasDerivWithinAt ψd a (Ico 0 T) 0 ∧
      ∀ x : R2, DifferentiableAt ℝ (Θb 0) x ∧ Eb 0 x = a * L x - pd 0 (Θb 0) x)
    (hΘ0 : ∀ x : R2, Θb 0 x = θin x) (x : R2) : Eb 0 x = -pd 0 θin x := by
  obtain ⟨a, ha, hax⟩ := hE
  have hΘ : Θb 0 = θin := funext hΘ0
  rw [(hax x).2, prop_7_3_psiddot_zero_eq_zero hT hd h0 ha, ← hΘ]
  ring

/-- A layer temperature that vanishes identically matches its gradient reading
`-(ramp_j A_j) ê_j` at the origin when the ramp is zero. -/
theorem readingG_of_zero {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {j : ℕ} {t : ℝ} {f : R2 → ℝ} (hf : ∀ y : R2, f y = 0) (hw : S.ramp P N1 k j t = 0) :
    HasFDerivAt f (innerSL ℝ ((-(S.ramp P N1 k j t * S.Aamp P N1 j t)) • S.ehat j t)) 0 := by
  have h : f = fun _ ↦ 0 := funext hf
  rw [h, hw, zero_mul, neg_zero, zero_smul, map_zero]
  exact hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : R2)

/-- A layer stream function that vanishes identically matches its strain reading
`ramp_j Ω_j (perp ê_j ⊗ ê_j)` at the origin when the ramp is zero. -/
theorem readingD_of_zero {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {j : ℕ} {t : ℝ} {f : R2 → ℝ} (hf : ∀ y : R2, f y = 0) (hw : S.ramp P N1 k j t = 0) :
    HasFDerivAt (perpGrad f)
      ((S.ramp P N1 k j t * S.Omega j t) • outer (perp (S.ehat j t)) (S.ehat j t)) 0 := by
  have h : f = fun _ ↦ 0 := funext hf
  have hp : perpGrad (fun _ : R2 ↦ (0 : ℝ)) = fun _ ↦ 0 := funext BoussinesqBlowup.perpGrad_zero
  have hz : (S.ramp P N1 k j t * S.Omega j t) • outer (perp (S.ehat j t)) (S.ehat j t) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [smul_apply, hw, zero_mul, zero_apply, outer_apply,
      smul_smul, zero_mul]
    exact zero_smul ℝ (perp (S.ehat j t))
  rw [h, hp, hz]
  exact hasFDerivAt_const (𝕜 := ℝ) (0 : R2) (0 : R2)

/-- The ramp of layer `j` vanishes at its planting time. -/
theorem ramp_tIn_eq_zero {S : SkeletonReadout} {P : DesignParams} (hP : P.Admissible) (N1 : ℝ)
    (k : ℕ → ℕ) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : t = S.tIn j) : S.ramp P N1 k j t = 0 := by
  unfold SkeletonReadout.ramp
  rw [ite_eq_right (by omega), ht, sub_self, mul_zero]
  exact hP.eta_zero 0 le_rfl

/-- Readings at the origin during stage `m + 1`: before its planting time, the total temperature has
gradient `G_below(m + 1)`, the total velocity has derivative `D_below(m + 1)`, which is trace free,
and the vorticity at the origin is `2 ψ' + Σ ramp_j Ω_j`. -/
theorem originReadings_succ (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {Θb Ψb : ℝ → R2 → ℝ} {θL ψL : ℕ → ℝ → R2 → ℝ} {m : ℕ} {t : ℝ}
    (hvanθ : ∀ j, 1 ≤ j → ∀ s, s ≤ S.tIn j → ∀ x : R2, θL j s x = 0)
    (hvanψ : ∀ j, 1 ≤ j → ∀ s, s ≤ S.tIn j → ∀ x : R2, ψL j s x = 0)
    (hmono : ∀ j, m + 1 ≤ j → S.tIn (m + 1) ≤ S.tIn j) (ht : t ≤ S.tIn (m + 1))
    (hb : HasFDerivAt (Θb t) (innerSL ℝ ((-P.A0) • S.ehat 0 t)) 0)
    (hL : ∀ j ∈ Finset.Icc 1 m, HasFDerivAt (θL j t)
      (innerSL ℝ ((-(S.ramp P N1 k j t * S.Aamp P N1 j t)) • S.ehat j t)) 0)
    (hbd : Differentiable ℝ (Ψb t)) (hLd : ∀ j ∈ Finset.Icc 1 m, Differentiable ℝ (ψL j t))
    (hbu : HasFDerivAt (perpGrad (Ψb t)) (S.psidot t • rotGen) 0)
    (hLu : ∀ j ∈ Finset.Icc 1 m, HasFDerivAt (perpGrad (ψL j t))
      ((S.ramp P N1 k j t * S.Omega j t) • outer (perp (S.ehat j t)) (S.ehat j t)) 0) :
    HasFDerivAt (layerTotal Θb θL t) (innerSL ℝ (S.Gbelow P N1 k (m + 1) t)) 0 ∧
    HasFDerivAt (substU (layerTotal Ψb ψL) t) (S.Dbelow P N1 k (m + 1) t) 0 ∧
    tr (S.Dbelow P N1 k (m + 1) t) = 0 ∧
    curl2 (substU (layerTotal Ψb ψL) t) 0 =
      2 * S.psidot t + ∑ j ∈ Finset.Icc 1 m, S.ramp P N1 k j t * S.Omega j t := by
  have hG := prop_7_3_originG S P N1 k m t (layerTotal Θb θL t) (Θb t) (fun j ↦ θL j t)
    (prop_7_3_total_eq_finite hvanθ hmono ht) hb hL
  have hD : HasFDerivAt (substU (layerTotal Ψb ψL) t) (S.Dbelow P N1 k (m + 1) t) 0 :=
    prop_7_3_originD S P N1 k m t (layerTotal Ψb ψL t) (Ψb t) (fun j ↦ ψL j t)
      (prop_7_3_total_eq_finite hvanψ hmono ht) hbd hLd hbu hLu
  refine ⟨hG, hD, Interface.DeliveredFrameRelationsStatement.s2_tr_Dbelow P N1 k S (m + 1) t, ?_⟩
  rw [prop_7_3_curl2_of_hasFDerivAt hD, prop_7_3_rotPart_Dbelow]

/-- Readings at the origin before the first planting: gradient `G_below 1`, velocity derivative
`D_below 1`, trace free, and vorticity `2 ψ'` at the origin. -/
theorem originReadings_first (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {Θb Ψb : ℝ → R2 → ℝ} {θL ψL : ℕ → ℝ → R2 → ℝ} {t : ℝ}
    (hvanθ : ∀ j, 1 ≤ j → ∀ s, s ≤ S.tIn j → ∀ x : R2, θL j s x = 0)
    (hvanψ : ∀ j, 1 ≤ j → ∀ s, s ≤ S.tIn j → ∀ x : R2, ψL j s x = 0)
    (hmono : ∀ j, 1 ≤ j → S.tIn 1 ≤ S.tIn j) (ht : t ≤ S.tIn 1)
    (hb : HasFDerivAt (Θb t) (innerSL ℝ ((-P.A0) • S.ehat 0 t)) 0)
    (hbd : Differentiable ℝ (Ψb t)) (hbu : HasFDerivAt (perpGrad (Ψb t)) (S.psidot t • rotGen) 0) :
    HasFDerivAt (layerTotal Θb θL t) (innerSL ℝ (S.Gbelow P N1 k 1 t)) 0 ∧
    HasFDerivAt (substU (layerTotal Ψb ψL) t) (S.Dbelow P N1 k 1 t) 0 ∧
    tr (S.Dbelow P N1 k 1 t) = 0 ∧ curl2 (substU (layerTotal Ψb ψL) t) 0 = 2 * S.psidot t := by
  obtain ⟨h1, h2, h3, h4⟩ := originReadings_succ S P N1 k (m := 0) hvanθ hvanψ hmono ht hb
    (by simp) hbd (by simp) hbu (by simp)
  refine ⟨h1, h2, h3, ?_⟩
  rw [h4]
  simp

/-- At `t = 0` the total temperature has gradient `-A_0 e_1` at the origin. -/
theorem originReading_zero (S : SkeletonReadout) (P : DesignParams)
    {Θb : ℝ → R2 → ℝ} {θL : ℕ → ℝ → R2 → ℝ}
    (hvanθ : ∀ j, 1 ≤ j → ∀ s, s ≤ S.tIn j → ∀ x : R2, θL j s x = 0)
    (hpos : ∀ j, 1 ≤ j → 0 ≤ S.tIn j) (hψ0 : S.psi 0 = 0)
    (hb : HasFDerivAt (Θb 0) (innerSL ℝ ((-P.A0) • S.ehat 0 0)) 0) :
    HasFDerivAt (layerTotal Θb θL 0) (innerSL ℝ ((-P.A0) • (e 1 : R2))) 0 := by
  rw [layerTotal_eq_base hvanθ hpos, ← prop_7_3_ehat_zero_of_psi hψ0]
  exact hb

end AssembledFields

end AffineCore.Assembly
