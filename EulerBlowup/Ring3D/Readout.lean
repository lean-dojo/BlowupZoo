/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import EulerBlowup.Ring3D.Force

import BoussinesqBlowup.Main
import EulerBlowup.Ring
import BoussinesqBlowup.Hypotheses
import EulerBlowup.Geometry.Merid
import EulerBlowup.SolutionConstruction.DesignOutput
import EulerBlowup.Ring3D.Cyl
import EulerBlowup.Ring3D.Potential
public import EulerBlowup.Ring3D.Assembly
import EulerBlowup.Ring3D.Lit3.PotentialTheory3
import BoussinesqBlowup.Layer.Iteration.ErrorRows.EnvelopeScale
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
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

/-!
# Readouts and supports in space

We carry the readouts of the ring design to the flow `uR3` in space. `readout_grad3` gives at
every time a point of the solid torus where `|∇ angMom| ≥ A / 2`, and `readout_vort3` gives
`|curl u| ≥ A / (2 r₀)` at the lift of one of the two readout points: there the radial and vertical
components of the curl are `-∂_z Γ / r` and `∂_r Γ / r`, so `|curl u| ≥ |∇Γ| / r`. With this,
`readout_bkm3` places the design's minorants of `A / (2 r₀)` below `|curl u|`, so for every `M`
some nonnegative integrable function that lies below `|curl u|` at some point at each time has
integral at least `M` on an interval `[0, T']` with `T' < T`. Thus `∫ ‖curl u‖_∞ dt`, the quantity
of the Beale–Kato–Majda criterion, diverges; we prove the divergence directly from the design and
do not use their theorem. `designed_support3` and `designed_force_support3` confine the angular
momentum, the curl and the force to tori around the core.

## References

* J. T. Beale, T. Kato and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D Euler
  equations*, Comm. Math. Phys. 94 (1984), no. 1, 61–66,
  [doi:10.1007/BF01212349](https://doi.org/10.1007/BF01212349). The criterion that the maximum
  norm of the vorticity controls the breakdown of smooth solutions; the proofs here do not use it.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring3D

/-- Off the axis the angular momentum of the designed flow is the lifted swirl `Γ ∘ merid`. -/
private lemma s_rd_1_aux_angMom {r₀ : ℝ} (D : RingDesignOutput r₀ (Kaxi r₀ 0)) (τ : ℝ)
    (hτ : τ ∈ Ico 0 D.T) (y : R3) (hy : y ∈ offAxis) :
    angMom (uR3 D τ) y = liftFun r₀ 0 (D.Gam τ) y := by
  have h1 := (kaxi_trace Lit3.potential_theory_R3 r₀ 0 D.r₀_pos (D.om τ)
    (s_asm_5_aux_adm D τ hτ)).1 y hy
  have h2 := (angMom_lift r₀ 0 (Kaxi r₀ 0 (D.om τ)) (D.Gam τ) y hy).1
  simp only [angMom, liftFun, uR3, uDes] at h2 ⊢
  rw [h1]
  exact h2

/-- A point of the core disc lies in the half-plane. -/
private theorem readout_grad3_aux_halfPlane {r₀ : ℝ} {K : (R2 → ℝ) → (R2 → R2)}
    (D : RingDesignOutput r₀ K)
    {m : R2} (hm : ‖m‖ ≤ D.R₀) : m ∈ halfPlane r₀ := by
  have hsq := BoussinesqBlowup.normSq_coord m
  have hR := D.R₀_lt
  have hR0 := D.R₀_pos
  have h1 : (m 1) ^ 2 ≤ D.R₀ ^ 2 := by nlinarith [norm_nonneg m, sq_nonneg (m 0)]
  have h2 : |m 1| ≤ D.R₀ := abs_le_of_sq_le_sq' h1 hR0.le |>.2 |> fun h ↦
      abs_le.2 ⟨(abs_le_of_sq_le_sq' h1 hR0.le).1, h⟩
  change -r₀ < m 1
  have := (abs_le.1 h2).1
  linarith

/-- A point of the core disc, placed in the plane `φ = 0`, lies in the solid torus of radius
`R₀`. -/
private theorem readout_grad3_aux_disc {r₀ : ℝ} {K : (R2 → ℝ) → (R2 → R2)}
    (D : RingDesignOutput r₀ K)
    {m : R2} (hm : ‖m‖ ≤ D.R₀) :
      (cylR (embed0 r₀ 0 m) - r₀) ^ 2 + (embed0 r₀ 0 m 2) ^ 2 ≤ D.R₀ ^ 2 := by
  obtain ⟨hcyl, -, -, -, -⟩ := (embed0_facts r₀ 0).2.2.1 m (readout_grad3_aux_halfPlane D hm)
  have h2 : embed0 r₀ 0 m 2 = m 0 := by simp [embed0, e3]
  rw [hcyl, h2, rr, add_sub_cancel_left, add_comm, ← BoussinesqBlowup.normSq_coord]
  exact pow_le_pow_left₀ (norm_nonneg m) hm 2

/-- Swirl readout in space: at every time `τ < T` some point of the solid torus of radius `R₀` has
`|∇ angMom (u τ)| ≥ A / 2`, with `A` the height of the stage containing `τ`. -/
theorem readout_grad3 {r₀ : ℝ} (D : RingDesignOutput r₀ (Kaxi r₀ 0)) :
    ∀ τ ∈ Ico 0 D.T, ∃ x : R3, (cylR x - r₀) ^ 2 + (x 2) ^ 2 ≤ D.R₀ ^ 2 ∧
      D.S.A (D.S.stage τ) / 2 ≤ ‖fderiv ℝ (angMom (uR3 D τ)) x‖ := by
  intro τ hτ
  obtain ⟨x', hx'R, hA⟩ := D.readout_grad τ hτ
  have hx' : x' ∈ halfPlane r₀ := readout_grad3_aux_halfPlane D hx'R
  obtain ⟨-, hoff, hmer, -, -⟩ := (embed0_facts r₀ 0).2.2.1 x' hx'
  refine ⟨embed0 r₀ 0 x', readout_grad3_aux_disc D hx'R, ?_⟩
  have hopen : IsOpen offAxis := cylR_contDiffOn.1
  have hev : angMom (uR3 D τ) =ᶠ[𝓝 (embed0 r₀ 0 x')] liftFun r₀ 0 (D.Gam τ) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hoff)
      (fun y hy ↦ s_rd_1_aux_angMom D τ hτ y hy)
  rw [hev.fderiv_eq]
  have hΓ : DifferentiableAt ℝ (D.Gam τ) (merid r₀ 0 (embed0 r₀ 0 x')) := by
    rw [hmer]
    exact ((BoussinesqBlowup.contDiff_time_slice (g := D.Gam) D.smooth_Gam hτ).differentiable
      (by simp)).differentiableAt
  rw [gradNorm_lift r₀ 0 (D.Gam τ) _ hoff hΓ, hmer]
  exact hA

/-- For an admissible source `f`, the law `Kaxi r₀ 0 f` is smooth on the whole plane. -/
private lemma s_rd_1_auxv_kaxi_contDiff {r₀ : ℝ} (hr₀ : 0 < r₀) (f : R2 → ℝ)
    (hf : AdmSrc r₀ f) : ContDiff ℝ ∞ (Kaxi r₀ 0 f) := by
  have hP : PotentialTheoryR3 := Lit3.potential_theory_R3
  obtain ⟨hA, hAc, -, -⟩ := kaxi_smooth hP r₀ 0 hr₀ f hf
  have hBS : ContDiff ℝ ∞ (biotSavart3 (liftAzim r₀ 0 f)) :=
    (biotSavart3_contDiff hP (liftAzim r₀ 0 f) hA hAc).2
  have hcomp : ContDiff ℝ ∞ (fun x ↦ biotSavart3 (liftAzim r₀ 0 f) (embed0 r₀ 0 x)) :=
    hBS.comp (embed0_facts r₀ 0).1
  have h2 : ContDiff ℝ ∞ (fun x ↦ biotSavart3 (liftAzim r₀ 0 f) (embed0 r₀ 0 x) 2) :=
    (contDiff_euclidean.mp hcomp) 2
  have h0 : ContDiff ℝ ∞ (fun x ↦ biotSavart3 (liftAzim r₀ 0 f) (embed0 r₀ 0 x) 0) :=
    (contDiff_euclidean.mp hcomp) 0
  unfold Kaxi
  exact (h2.smul contDiff_const).add (h0.smul contDiff_const)

/-- On the meridian half-plane, the radial and vertical components of the curl of the designed
velocity are `-pd 0 Γ / r` and `pd 1 Γ / r`. -/
private lemma curl3_uR3_embed0 {r₀ : ℝ} (D : RingDesignOutput r₀ (Kaxi r₀ 0))
    (τ : ℝ) (hτ : τ ∈ Ico 0 D.T) (x' : R2) (hx' : x' ∈ halfPlane r₀) :
    curl3 (uR3 D τ) (embed0 r₀ 0 x') 0 = -pd 0 (D.Gam τ) x' / rr r₀ x' ∧
      curl3 (uR3 D τ) (embed0 r₀ 0 x') 2 = pd 1 (D.Gam τ) x' / rr r₀ x' := by
  have hr₀ : 0 < r₀ := D.r₀_pos
  obtain ⟨hcyl, hoff, hmer, heR, hePhi⟩ := (embed0_facts r₀ 0).2.2.1 x' hx'
  have hadm := s_asm_5_aux_adm D τ hτ
  have hev : uR3 D τ =ᶠ[𝓝 (embed0 r₀ 0 x')]
      fun y ↦ liftPol r₀ 0 (Kaxi r₀ 0 (D.om τ)) y + liftSwirl r₀ 0 (D.Gam τ) y :=
    Filter.eventuallyEq_of_mem (cylR_contDiffOn.1.mem_nhds hoff) (fun y hy ↦ by
      simp only [uR3, uDes]
      rw [(kaxi_trace Lit3.potential_theory_R3 r₀ 0 hr₀ (D.om τ) hadm).1 y hy])
  rw [s_pot_7_aux_curl3_congr hev]
  have hΓ : DifferentiableAt ℝ (D.Gam τ) (merid r₀ 0 (embed0 r₀ 0 x')) := by
    rw [hmer]
    exact ((BoussinesqBlowup.contDiff_time_slice (g := D.Gam) D.smooth_Gam hτ).differentiable
      (by simp)).differentiableAt
  have hv : DifferentiableAt ℝ (Kaxi r₀ 0 (D.om τ)) (merid r₀ 0 (embed0 r₀ 0 x')) :=
    ((s_rd_1_auxv_kaxi_contDiff hr₀ (D.om τ) hadm).differentiable (by simp)).differentiableAt
  rw [curl3_lift r₀ 0 _ _ (embed0 r₀ 0 x') hoff hv hΓ, hmer, hcyl, heR, hePhi]
  exact ⟨by simp [eZ, e3]; ring, by simp [eZ, e3]⟩

/-- For `w` in `R^3`, `sqrt (w 0 ^ 2 + w 2 ^ 2) ≤ ‖w‖`. -/
private lemma s_asm_1_auxv_norm (w : R3) : Real.sqrt (w 0 ^ 2 + w 2 ^ 2) ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq w, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (w 1)])

/-- At the lift of a point of the half-plane, `|∇Γ| / r` is at most the size of the curl of the
designed flow. -/
private lemma s_asm_1_auxv_point {r₀ : ℝ} (D : RingDesignOutput r₀ (Kaxi r₀ 0))
    (τ : ℝ) (hτ : τ ∈ Ico 0 D.T) (x' : R2) (hx' : x' ∈ halfPlane r₀) :
    Real.sqrt (pd 0 (D.Gam τ) x' ^ 2 + pd 1 (D.Gam τ) x' ^ 2) / rr r₀ x' ≤
      ‖curl3 (uR3 D τ) (embed0 r₀ 0 x')‖ := by
  have hr : 0 < rr r₀ x' := by
    simp only [rr]; have := hx'; simp only [halfPlane, mem_ofPred_eq] at this; linarith
  obtain ⟨h0, h2⟩ := curl3_uR3_embed0 D τ hτ x' hx'
  have e : Real.sqrt (pd 0 (D.Gam τ) x' ^ 2 + pd 1 (D.Gam τ) x' ^ 2) / rr r₀ x' =
      Real.sqrt ((curl3 (uR3 D τ) (embed0 r₀ 0 x') 0) ^ 2 +
        (curl3 (uR3 D τ) (embed0 r₀ 0 x') 2) ^ 2) := by
    rw [h0, h2, div_pow, div_pow, neg_sq, ← add_div,
        Real.sqrt_div (by positivity), Real.sqrt_sq hr.le]
  rw [e]
  exact s_asm_1_auxv_norm _

/-- Vorticity readout in space: at every time `A / (2 r₀)` is at most the larger of `|curl u|` at
the lifts of the node `xc τ` and of `xc τ + xt τ`. In particular `|curl u| ≥ A / (2 r₀)` somewhere
in the solid torus of radius `R₀`. -/
theorem readout_vort3 {r₀ : ℝ} (D : RingDesignOutput r₀ (Kaxi r₀ 0)) :
    (∀ τ ∈ Ico 0 D.T, D.S.A (D.S.stage τ) / (2 * r₀) ≤
        max (‖curl3 (uR3 D τ) (embed0 r₀ 0 (D.xc τ))‖)
          (‖curl3 (uR3 D τ) (embed0 r₀ 0 (D.xc τ + D.xt τ))‖)) ∧
    (∀ τ ∈ Ico 0 D.T, ∃ x : R3, (cylR x - r₀) ^ 2 + (x 2) ^ 2 ≤ D.R₀ ^ 2 ∧
      D.S.A (D.S.stage τ) / (2 * r₀) ≤ ‖curl3 (uR3 D τ) x‖) := by
  have h1 : ∀ τ ∈ Ico 0 D.T, D.S.A (D.S.stage τ) / (2 * r₀) ≤
      max (‖curl3 (uR3 D τ) (embed0 r₀ 0 (D.xc τ))‖)
        (‖curl3 (uR3 D τ) (embed0 r₀ 0 (D.xc τ + D.xt τ))‖) := by
    intro τ hτ
    obtain ⟨hc, hct⟩ := D.xc_mem τ hτ
    exact (D.readout_vort τ hτ).trans
      (max_le_max (s_asm_1_auxv_point D τ hτ _ (readout_grad3_aux_halfPlane D hc))
        (s_asm_1_auxv_point D τ hτ _ (readout_grad3_aux_halfPlane D hct)))
  refine ⟨h1, fun τ hτ ↦ ?_⟩
  obtain ⟨hc, hct⟩ := D.xc_mem τ hτ
  rcases le_max_iff.1 (h1 τ hτ) with h | h
  · exact ⟨_, readout_grad3_aux_disc D hc, h⟩
  · exact ⟨_, readout_grad3_aux_disc D hct, h⟩

/-- A point at meridional distance more than `R₀` from the core centre lies outside the solid
torus. -/
private theorem designed_support3_aux_notMem {r₀ R₀ : ℝ} (x : R3)
    (hx : R₀ ^ 2 < (cylR x - r₀) ^ 2 + (x 2) ^ 2) : x ∉ solidTorus r₀ 0 R₀ := by
  intro hm
  simp only [solidTorus, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] at hm
  have h0 : merid r₀ 0 x 0 = x 2 - 0 := by simp [merid, e]
  have h1 : merid r₀ 0 x 1 = cylR x - r₀ := by simp [merid, e]
  have hsq := BoussinesqBlowup.normSq_coord (merid r₀ 0 x)
  rw [h0, h1, sub_zero] at hsq
  have h2 : ‖merid r₀ 0 x‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm 2
  linarith

/-- Outside the solid torus of radius `R₀` the angular momentum and the curl of the designed flow
vanish at every time. -/
theorem designed_support3 {r₀ : ℝ} (D : RingDesignOutput r₀ (Kaxi r₀ 0)) :
    ∀ t ∈ Ico 0 D.T, ∀ x : R3, D.R₀ ^ 2 < (cylR x - r₀) ^ 2 + (x 2) ^ 2 →
      angMom (uR3 D t) x = 0 ∧ curl3 (uR3 D t) x = 0 := by
  intro t ht x hx
  have hP : PotentialTheoryR3 := Lit3.potential_theory_R3
  have hR₀lt : D.R₀ < r₀ := by linarith [D.R₀_lt, D.R₀_pos]
  have hSG := lift_support r₀ 0 D.R₀ hR₀lt (D.Gam t) (D.supp_Gam t ht)
  have hSO := lift_support r₀ 0 D.R₀ hR₀lt (D.om t) (D.supp_om t ht)
  have hxT : x ∉ solidTorus r₀ 0 D.R₀ := designed_support3_aux_notMem x hx
  constructor
  · by_cases hoff : x ∈ offAxis
    · rw [s_rd_1_aux_angMom D t ht x hoff]
      exact image_eq_zero_of_notMem_tsupport fun hm ↦ hxT (hSG.2.1 hm)
    · have hc : cylR x = 0 := le_antisymm (not_lt.1 hoff) (Real.sqrt_nonneg _)
      have hsq : (x 0) ^ 2 + (x 1) ^ 2 = 0 := by
        have := Real.sqrt_eq_zero'.1 hc
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      simp [angMom, h0, h1]
  · have h0 : liftSwirl r₀ 0 (D.Gam t) =ᶠ[𝓝 x] fun _ ↦ (0 : R3) :=
      notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hxT (hSG.2.2.2.1 hm)
    have hev : uR3 D t =ᶠ[𝓝 x] biotSavart3 (liftAzim r₀ 0 (D.om t)) := by
      filter_upwards [h0] with y hy
      simp only [uR3, uDes]
      rw [hy, add_zero]
    rw [s_pot_7_aux_curl3_congr hev]
    obtain ⟨hA, hAc, hdivA, -⟩ :=
      kaxi_smooth hP r₀ 0 D.r₀_pos (D.om t) (s_asm_5_aux_adm D t ht)
    rw [(biotSavart3_div_curl hP _ hA hAc hdivA).2 x]
    exact image_eq_zero_of_notMem_tsupport fun hm ↦ hxT (hSO.2.2.1 hm)

/-- For a meridional force pair `PolPair D R F₁ F₂`, the force `fR3` vanishes outside the solid
torus of radius `2R`. -/
theorem designed_force_support3 {r₀ : ℝ} (D : RingDesignOutput r₀ (Kaxi r₀ 0))
    {R : ℝ} {F₁ F₂ : ℝ × R2 → ℝ} (hF : PolPair D R F₁ F₂) :
    ∀ t ∈ Ico 0 D.T, ∀ x : R3, (2 * R) ^ 2 < (cylR x - r₀) ^ 2 + (x 2) ^ 2 →
    fR3 D F₁ F₂ t x = 0 := by
  intro t ht x hx
  have hm : merid r₀ 0 x ∉ closedBall (0 : R2) (2 * R) := by
    intro hm
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    have h0 : merid r₀ 0 x 0 = x 2 - 0 := by simp [merid, e]
    have h1 : merid r₀ 0 x 1 = cylR x - r₀ := by simp [merid, e]
    have hsq := BoussinesqBlowup.normSq_coord (merid r₀ 0 x)
    rw [h0, h1, sub_zero] at hsq
    have h2 : ‖merid r₀ 0 x‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm 2
    linarith
  have hm' : merid r₀ 0 x ∉ closedBall (0 : R2) D.R₀ := fun h ↦
    hm (Metric.closedBall_subset_closedBall (by linarith [hF.R_gt, D.R₀_pos]) h)
  obtain ⟨hs1, hs2⟩ := hF.supp t ht
  have hF1 : F₁ (t, merid r₀ 0 x) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y ↦ F₁ (t, y)) fun h ↦ hm (hs1 h)
  have hF2 : F₂ (t, merid r₀ 0 x) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y ↦ F₂ (t, y)) fun h ↦ hm (hs2 h)
  have hG : resGam (Kaxi r₀ 0) D.Gam D.om t (merid r₀ 0 x) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hm' ((res_support D t ht).1 h)
  simp only [fR3, liftPol, liftSwirl]
  simp [hF1, hF2, hG]

/-- The vorticity has an unbounded time integral: for every `M` there are `T' < T` and a
nonnegative integrable `g` on `[0, T']`, below `|curl u τ|` at some point at each time, with
integral at least `M`. -/
theorem readout_bkm3 {r₀ : ℝ} (D : RingDesignOutput r₀ (Kaxi r₀ 0)) :
    ∀ M : ℝ, ∃ T' ∈ Ico 0 D.T, ∃ g : ℝ → ℝ,
      (∀ τ ∈ Icc 0 T', 0 ≤ g τ ∧ ∃ x, ‖curl3 (uR3 D τ) x‖ ≥ g τ) ∧
      IntervalIntegrable g volume 0 T' ∧ ∫ τ in (0 : ℝ)..T', g τ ≥ M := by
  intro M
  obtain ⟨T', hT', g, hg, hint, hM⟩ := D.bkm M
  have hv := (readout_vort3 D).2
  refine ⟨T', hT', g, fun τ hτ ↦ ⟨(hg τ hτ).1, ?_⟩, hint, hM⟩
  have hτT : τ ∈ Ico 0 D.T := ⟨hτ.1, lt_of_le_of_lt hτ.2 hT'.2⟩
  obtain ⟨x, -, hx⟩ := hv τ hτT
  exact ⟨x, le_trans (hg τ hτ).2 hx⟩

end Ring3D
end EulerBlowup
