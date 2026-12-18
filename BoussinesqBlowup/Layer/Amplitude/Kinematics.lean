/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic

import BoussinesqBlowup.Layer.Objects
public import BoussinesqBlowup.Layer.Phase
import BoussinesqBlowup.Layer.Propagator
import BoussinesqBlowup.Layer.Strain
import CAS.CEGA
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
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
import Mathlib.Tactic.Monotonicity.Lemmas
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
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Layer kinematics and the evolution of a piece

A piece of a layer is a presentation `Pres2`: coefficient functions `g l q t x` that multiply
`sin (N l X + slot phase)` in the temperature and the matching cosines in the vorticity.
`LayerKin`, the kinematics shared by the planar and the ring layer, carries coefficients with
`LayerKin.solOp` and superposes evolutions of a source with `LayerKin.duhamel`; `LmodeTh` and
`LmodeOm` are the linearised layer operator on one harmonic. Under `LayerKin.Hyp` an evolved piece
solves the linearised layer equation and a Duhamel piece solves it with its source as forcing
(`hasDerivWithinAt_realTh_solOp`, `hasDerivWithinAt_realTh_duhamel`), and `FirstOrderHyp.toK`
gives those hypotheses for a planar layer. The book describes these pieces in the sections
"Seed and main piece" and "Duhamel pieces" of the chapter "A layer on a background".
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Layer

/- Shortcut instance: from Mathlib v4.34 on, instance search for it goes through
`PolynormableSpace`, takes over a second, and pushes long proofs past the heartbeat limit. -/
/-- Continuity of scalar multiplication on the plane, given directly so that instance search finds
it at once. -/
instance : ContinuousSMul ℝ R2 := IsBoundedSMul.continuousSMul

/-- The linearised temperature operator of a layer on harmonic `l`, slot `q`, for coefficients `hθ`,
`hω`: transport of the phase factor by the degree `M` Taylor polynomial of the background velocity,
transport of the coefficient by its linear part, the coupling `pCoef` to the vorticity coefficient,
and the truncation remainder `RX` of the phase. -/
@[expose]
def LmodeTh {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (N : ℝ) (l : ℕ) (q : Fin 2)
    (hθ hω : R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  -(advect (B.PMU M t) (fun y ↦ Real.sin (Pres2.phase R.X N l q t y)) x) * hθ x
    - (advect (B.PMU 1 t) hθ x) * Real.sin (Pres2.phase R.X N l q t x)
    + pCoef l (R.xi N t) (B.G t) * hω x * Real.sin (Pres2.phase R.X N l q t x)
    + hθ x * (N * l) * R.RX t x * Real.cos (Pres2.phase R.X N l q t x)

/-- The linearised vorticity operator of a layer on harmonic `l`, slot `q`: the same transport terms
as `LmodeTh` with cosines, the buoyancy torque `κ l ξ₀ hθ` and the truncation remainder of the
phase. -/
@[expose]
def LmodeOm {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (N : ℝ) (l : ℕ) (q : Fin 2)
    (hθ hω : R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  -(advect (B.PMU M t) (fun y ↦ Real.cos (Pres2.phase R.X N l q t y)) x) * hω x
    - (advect (B.PMU 1 t) hω x) * Real.cos (Pres2.phase R.X N l q t x)
    + κ * ((l : ℝ) * (R.xi N t) 0) * hθ x * Real.cos (Pres2.phase R.X N l q t x)
    - hω x * (N * l) * R.RX t x * Real.sin (Pres2.phase R.X N l q t x)

/-- The temperature coefficient at time `t` of a harmonic `l` piece with data `gθ`, `gω` at time
`s`, evolved by `solOpPair` with vorticity scale `ν l`. -/
@[expose] def envTh {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (N : ℝ) (l : ℕ)
    (gθ gω : R2 → ℝ) (s t : ℝ) : R2 → ℝ :=
  (solOpPair R (B.nu κ N * l) gθ gω s t).1

/-- The vorticity coefficient at time `t` of a harmonic `l` piece with data `gθ`, `gω` at time `s`,
evolved by `solOpPair` with vorticity scale `ν l`. -/
@[expose] def envOm {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (N : ℝ) (l : ℕ)
    (gθ gω : R2 → ℝ) (s t : ℝ) : R2 → ℝ :=
  (solOpPair R (B.nu κ N * l) gθ gω s t).2

/-- The hypotheses of Lemma 4.3' for the kinematics `R` of a planar layer at frequency `N`: a well
formed background, `κ`, `Aflat` and `N` positive, `M ≥ 1`, and continuous coefficients `a` and
`b`. -/
structure FirstOrderHyp {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (N : ℝ) : Prop where
  /-- The background is well formed. -/
  wf : B.WellFormed
  /-- The buoyancy constant is positive. -/
  kappa_pos : 0 < κ
  /-- The flat value `A_flat` of the background is positive. -/
  Aflat_pos : 0 < B.Aflat
  /-- The frequency scale is positive. -/
  N_pos : 0 < N
  /-- The phase has degree at least 1. -/
  one_le_M : 1 ≤ M
  /-- The amplitude coefficients `a` and `b` are continuous on the stage. -/
  cont : ContinuousOn R.a (Icc B.tIn B.τ) ∧ ContinuousOn R.b (Icc B.tIn B.τ)

/-- The frozen velocity `uFr` of harmonic `l` with vorticity coefficient `gω`, paired with the
background temperature gradient `G`, is `-pCoef l ξ G · gω · sin(phase)`. This is the term `δu · G`
of the linearised temperature equation. -/
theorem inner_uFr_G {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (N : ℝ) (l : ℕ)
    (q : Fin 2) (gω : R2 → ℝ) (t : ℝ) (x : R2) :
    inner ℝ (uFr (R.xi N t) l (Pres2.phase R.X N l q t) gω x) (B.G t) =
      -(pCoef l (R.xi N t) (B.G t) * gω x * Real.sin (Pres2.phase R.X N l q t x)) := by
  simp only [uFr, pCoef, real_inner_smul_left]
  ring

/-- For `κ`, `Aflat`, `N` positive and `l ≥ 1`, the couplings of harmonic `l` match the amplitude
system: `pCoef l ξ G · ν l = σ a` and `ν l · σ b = κ l ξ₀`. -/
theorem harmonic_coupling_eq {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (hκ : 0 < κ)
    (hA : 0 < B.Aflat) (N : ℝ) (hN : 0 < N) (l : ℕ) (hl : 1 ≤ l) (t : ℝ) :
    pCoef l (R.xi N t) (B.G t) * (B.nu κ N * l) = B.sigma κ * R.a t ∧
      B.nu κ N * l * (B.sigma κ * R.b t) = κ * ((l : ℝ) * (R.xi N t) 0) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have h1 : Real.sqrt (κ * B.Aflat) = Real.sqrt (κ / B.Aflat) * B.Aflat := by
    rw [show κ * B.Aflat = κ / B.Aflat * B.Aflat ^ 2 by field_simp,
        Real.sqrt_mul (div_pos hκ hA).le,
      Real.sqrt_sq hA.le]
  have h2 : Real.sqrt (κ / B.Aflat) * Real.sqrt (κ * B.Aflat) = κ := by
    rw [← Real.sqrt_mul (div_pos hκ hA).le, show κ / B.Aflat * (κ * B.Aflat) = κ ^ 2 by field_simp,
      Real.sqrt_sq hκ.le]
  constructor
  · simp only [pCoef, RecipeKin.xi, RecipeKin.a, aCoef, RecipeKin.xiN, Background.nu,
        Background.sigma,
      smul_smul, Tower.frame2D_facts_aux_perp_smul, real_inner_smul_left, norm_smul, h1]
    by_cases hξ : xiN R.Xt t = 0
    · simp [hξ, perp]
    · have hn : ‖xiN R.Xt t‖ ≠ 0 := norm_ne_zero_iff.2 hξ
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hl0 hN)]
      field_simp
  · simp only [RecipeKin.xi, RecipeKin.b, bCoef, RecipeKin.xiN, Background.nu, Background.sigma,
      PiLp.smul_apply, smul_eq_mul]
    linear_combination (N * l * (xiN R.Xt t) 0) * h2

/-- For a well formed background, `B.D t` is continuous in time on the stage and is the derivative
of `B.U t` at the origin. -/
theorem continuousOn_D_hasFDerivAt_U (B : Background) (hB : B.WellFormed) :
    ContinuousOn (fun t ↦ B.D t) (Icc B.tIn B.τ) ∧ ∀ t ∈ Icc B.tIn B.τ,
      HasFDerivAt (B.U t) (B.D t) 0 := by
  have hS : UniqueDiffOn ℝ (Icc B.tIn B.τ ×ˢ (univ : Set R2)) :=
    (uniqueDiffOn_Icc hB.tIn_lt).prod uniqueDiffOn_univ
  have hd : DifferentiableOn ℝ (fun z : ℝ × R2 ↦ B.U z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) :=
    hB.smoothU.differentiableOn (by simp)
  have hslice : ∀ t ∈ Icc B.tIn B.τ, HasFDerivAt (B.U t)
      ((fderivWithin ℝ (fun z : ℝ × R2 ↦ B.U z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) (t, 0)).comp
        (ContinuousLinearMap.inr ℝ ℝ R2)) 0 := by
    intro t ht
    have h1 := (hd (t, 0) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
    have h2 := h1.comp (0 : R2) (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (0 : R2)).hasFDerivWithinAt
      (fun y (_ : y ∈ (univ : Set R2)) ↦ (⟨ht, mem_univ y⟩ : (t, y) ∈ Icc B.tIn B.τ ×ˢ univ))
    exact h2.hasFDerivAt_of_univ
  have hDeq : ∀ t ∈ Icc B.tIn B.τ, B.D t =
      (fderivWithin ℝ (fun z : ℝ × R2 ↦ B.U z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) (t, 0)).comp
        (ContinuousLinearMap.inr ℝ ℝ R2) := fun t ht ↦ (hslice t ht).fderiv
  refine ⟨?_, fun t ht ↦ by rw [hDeq t ht]; exact hslice t ht⟩
  have hc : ContinuousOn (fun t : ℝ ↦ (fderivWithin ℝ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ R2)) (Icc B.tIn B.τ) := by
    refine ContinuousOn.clm_comp ?_ continuousOn_const
    exact (hB.smoothU.continuousOn_fderivWithin hS (by exact_mod_cast le_top)).comp
      (continuousOn_id.prodMk continuousOn_const) (fun t ht ↦ ⟨ht, mem_univ _⟩)
  exact hc.congr fun t ht ↦ hDeq t ht

/-- The velocity of a well formed background vanishes at the origin, since it is odd. -/
theorem U_apply_zero (B : Background) (hB : B.WellFormed) : ∀ t ∈ Icc B.tIn B.τ, B.U t 0 = 0 := by
  intro t ht
  have h := hB.oddU t ht 0
  rw [neg_zero] at h
  ext i
  have hi := congrArg (fun v : R2 ↦ v i) h
  simp only [PiLp.neg_apply] at hi
  simp only [PiLp.zero_apply]
  linarith

/-- Leibniz rule for `τ ↦ ∫ a..τ, f s τ ds` within `[a, b]`: its derivative is
`f t t + ∫ a..t, ∂τ f s t ds`, when `f` and `∂τ f` are jointly continuous. -/
private theorem hasDerivWithinAt_integral_leibniz {a b : ℝ} (f f' : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc a b ×ˢ Icc a b))
    (hf' : ContinuousOn (fun p : ℝ × ℝ ↦ f' p.1 p.2) (Icc a b ×ˢ Icc a b))
    (hd : ∀ s ∈ Icc a b, ∀ τ ∈ Icc a b, HasDerivWithinAt (f s) (f' s τ) (Icc a b) τ) :
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ ↦ ∫ s in a..τ, f s τ) (f t t + ∫ s in a..t, f' s t)
      (Icc a b) t := by
  intro t ht
  have ha : a ∈ Icc a b := left_mem_Icc.2 (ht.1.trans ht.2)
  have hK : IsCompact (Icc a b ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  have hUf := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hf)
  have hUf' := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hf')
  have hcs : ∀ τ ∈ Icc a b, ContinuousOn (fun s ↦ f s τ) (Icc a b) := fun τ hτ ↦
    hf.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hτ⟩
  have hcs' : ∀ τ ∈ Icc a b, ContinuousOn (fun s ↦ f' s τ) (Icc a b) := fun τ hτ ↦
    hf'.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hτ⟩
  have hii : ∀ τ ∈ Icc a b, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      IntervalIntegrable (fun s ↦ f s τ) volume u v := fun τ hτ u hu v hv ↦
    ((hcs τ hτ).mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hii' : ∀ τ ∈ Icc a b, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      IntervalIntegrable (fun s ↦ f' s τ) volume u v := fun τ hτ u hu v hv ↦
    ((hcs' τ hτ).mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hL : 0 < b - a + 1 := by linarith [ht.1, ht.2]
  obtain ⟨δ₁, hδ₁, h₁⟩ := hUf (c / (b - a + 1)) (div_pos hc hL)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hUf' (c / (b - a + 1)) (div_pos hc hL)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτd hτ ↦ ?_⟩
  have hτ1 : dist τ t < δ₁ := lt_of_lt_of_le hτd (min_le_left _ _)
  have hτ2 : dist τ t < δ₂ := lt_of_lt_of_le hτd (min_le_right _ _)
  set ε := c / (b - a + 1) with hε
  have hsub : uIcc t τ ⊆ Icc a b := uIcc_subset_Icc ht hτ
  have hB1 : ∀ s ∈ Set.uIoc a t, ‖f s τ - f s t - (τ - t) * f' s t‖ ≤ ε * |τ - t| := by
    intro s hs0
    have hs' : s ∈ Icc a b := uIcc_subset_Icc ha ht (uIoc_subset_uIcc hs0)
    have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun σ ↦ f s σ - σ * f' s t) (f' := fun σ ↦ f' s σ - f' s t) (s := uIcc t τ)
      (x := t) (y := τ) (C := ε)
      (fun σ hσ ↦ (((hd s hs' σ (hsub hσ)).mono hsub).sub
        ((hasDerivWithinAt_id σ _).mul_const (f' s t))).congr_deriv (by rw [one_mul]))
      (fun σ hσ ↦ by
        have hσt : dist σ t < δ₂ := by
          refine lt_of_le_of_lt ?_ hτ2
          rw [Real.dist_eq, Real.dist_eq]
          exact abs_sub_left_of_mem_uIcc hσ
        have := h₂ (s, σ) ⟨hs', hsub hσ⟩ (s, t) ⟨hs', ht⟩ (by cas)
        rw [Real.dist_eq] at this
        exact this.le)
      (convex_uIcc t τ) left_mem_uIcc right_mem_uIcc
    have hrw : f s τ - f s t - (τ - t) * f' s t = (f s τ - τ * f' s t) -
        (f s t - t * f' s t) := by ring
    rw [hrw]
    simpa [Real.norm_eq_abs] using key
  have hB2 : ∀ s ∈ Set.uIoc t τ, ‖f s τ - f t t‖ ≤ ε := by
    intro s hs0
    have hs1 : s ∈ uIcc t τ := uIoc_subset_uIcc hs0
    have hst : dist s t < δ₁ := by
      refine lt_of_le_of_lt ?_ hτ1
      rw [Real.dist_eq, Real.dist_eq]
      exact abs_sub_left_of_mem_uIcc hs1
    have := h₁ (s, τ) ⟨hsub hs1, hτ⟩ (t, t) ⟨ht, ht⟩ (by
      rw [Prod.dist_eq]; exact max_lt hst hτ1)
    rw [Real.dist_eq] at this
    exact this.le
  have e1 : ∫ s in a..τ, f s τ = (∫ s in a..t, f s τ) + ∫ s in t..τ, f s τ :=
    (intervalIntegral.integral_add_adjacent_intervals (hii τ hτ a ha t ht)
      (hii τ hτ t ht τ hτ)).symm
  have e2 : ∫ s in a..t, (f s τ - f s t - (τ - t) * f' s t)
      = (∫ s in a..t, f s τ) - (∫ s in a..t, f s t) - (τ - t) * ∫ s in a..t, f' s t := by
    rw [intervalIntegral.integral_sub ((hii τ hτ a ha t ht).sub (hii t ht a ha t ht))
      ((hii' t ht a ha t ht).const_mul _), intervalIntegral.integral_sub (hii τ hτ a ha t ht)
      (hii t ht a ha t ht), intervalIntegral.integral_const_mul]
  have e3 : ∫ s in t..τ, (f s τ - f t t) = (∫ s in t..τ, f s τ) - (τ - t) * f t t := by cas
  have hsplit : (∫ s in a..τ, f s τ) - (∫ s in a..t, f s t) -
      (τ - t) * (f t t + ∫ s in a..t, f' s t)
      = (∫ s in a..t, (f s τ - f s t - (τ - t) * f' s t)) + ∫ s in t..τ, (f s τ - f t t) := by
    linarith
  have n1 := intervalIntegral.norm_integral_le_of_norm_le_const hB1
  have n2 := intervalIntegral.norm_integral_le_of_norm_le_const hB2
  have hta : |t - a| ≤ b - a := by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
  rw [smul_eq_mul, hsplit]
  calc ‖(∫ s in a..t, (f s τ - f s t - (τ - t) * f' s t)) + ∫ s in t..τ, (f s τ - f t t)‖
      ≤ ε * |τ - t| * |t - a| + ε * |τ - t| := (norm_add_le _ _).trans (add_le_add n1 n2)
    _ ≤ ε * |τ - t| * (b - a) + ε * |τ - t| := by gcongr
    _ = c * ‖τ - t‖ := by rw [Real.norm_eq_abs, hε]; field_simp

/-- Rewriting of `c.smulRight v` as `(id.smulRight v) ∘ c`, used to differentiate the Duhamel
integrals in space. -/
private theorem smulRight_eq_id_smulRight_comp (c : R2 →L[ℝ] ℝ) (v : R2) :
    c.smulRight v = ((ContinuousLinearMap.id ℝ ℝ).smulRight v).comp c := by rfl

/-- Sums over harmonics up to any `L'` larger than the length of a presentation give its realised
temperature and vorticity, since the extra coefficients vanish. -/
private theorem sum_coef_eq_realTh_realOm (X : ℝ → R2 → ℝ) (N : ℝ) (H : Pres2) (L' : ℕ)
    (t : ℝ) (x : R2) :
    (∑ l ∈ Finset.range (max H.th.L L' + 1), ∑ q : Fin 2,
        H.th.coef l q t x * Real.sin (Pres2.phase X N l q t x)) = Pres2.realTh X N H t x ∧
    (∑ l ∈ Finset.range (max L' H.om.L + 1), ∑ q : Fin 2,
        H.om.coef l q t x * Real.cos (Pres2.phase X N l q t x)) = Pres2.realOm X N H t x := by
  constructor
  · unfold Pres2.realTh
    symm
    calc ∑ l ∈ Finset.range (H.th.L + 1), ∑ q : Fin 2,
          H.th.g l q t x * Real.sin (Pres2.phase X N l q t x)
        = ∑ l ∈ Finset.range (H.th.L + 1), ∑ q : Fin 2,
            H.th.coef l q t x * Real.sin (Pres2.phase X N l q t x) :=
          Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun q _ ↦ by
            have : l ≤ H.th.L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
            simp [Analysis.Pres.coef, this]
      _ = _ := Finset.sum_subset (Finset.range_subset_range.2 (Nat.succ_le_succ (le_max_left _ _)))
          fun l _ hl ↦ by
            have : ¬ l ≤ H.th.L := fun h' ↦ hl (Finset.mem_range.2 (Nat.lt_succ_iff.2 h'))
            simp [Analysis.Pres.coef, this]
  · unfold Pres2.realOm
    symm
    calc ∑ l ∈ Finset.range (H.om.L + 1), ∑ q : Fin 2,
          H.om.g l q t x * Real.cos (Pres2.phase X N l q t x)
        = ∑ l ∈ Finset.range (H.om.L + 1), ∑ q : Fin 2,
            H.om.coef l q t x * Real.cos (Pres2.phase X N l q t x) :=
          Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun q _ ↦ by
            have : l ≤ H.om.L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
            simp [Analysis.Pres.coef, this]
      _ = _ := Finset.sum_subset (Finset.range_subset_range.2 (Nat.succ_le_succ (le_max_right _ _)))
          fun l _ hl ↦ by
            have : ¬ l ≤ H.om.L := fun h' ↦ hl (Finset.mem_range.2 (Nat.lt_succ_iff.2 h'))
            simp [Analysis.Pres.coef, this]

/-- Layer kinematics shared by the planar and the ring layer, the generator acting as
`ampGen (σ a) (σ b)` plus a damping `mu`. -/
structure LayerKin where
  /-- The background of the layer. -/
  B : Background
  /-- The buoyancy constant. -/
  κ : ℝ
  /-- The degree of the phase polynomial. -/
  M : ℕ
  /-- The phase polynomials `X(t)`. -/
  Xt : ℝ → Analysis.Poly M
  /-- The flow propagator of the linearised background `x' = D(t) x`. -/
  Phi : ℝ → ℝ → (R2 →L[ℝ] R2)
  /-- The amplitude propagator, the propagator of `A`. -/
  Rhat : ℝ → ℝ → (R2 →L[ℝ] R2)
  /-- The generator of the amplitude system. -/
  A : ℝ → (R2 →L[ℝ] R2)
  /-- The coefficient feeding the temperature amplitude. -/
  a : ℝ → ℝ
  /-- The coefficient feeding the vorticity amplitude. -/
  b : ℝ → ℝ
  /-- The damping of the vorticity amplitude, zero for the planar layer. -/
  mu : ℝ → ℝ
  /-- The phase solves the truncated transport equation of degree `M`. -/
  phase : IsTransportedPhase B M Xt
  /-- `Phi` is the propagator of `D(t)` on the stage. -/
  flow : IsLinPropagator (fun t ↦ B.D t) (Icc B.tIn B.τ) Phi
  /-- `Rhat` is the propagator of `A` on the stage. -/
  prop : IsLinPropagator A (Icc B.tIn B.τ) Rhat
  /-- `A t v = (σ a v₁, σ b v₀ + mu v₁)`. -/
  A_apply : ∀ t (v : R2), A t v 0 = B.sigma κ * a t * v 1 ∧
    A t v 1 = B.sigma κ * b t * v 0 + mu t * v 1

namespace LayerKin

variable (K : LayerKin)

/-- The phase of the layer, the polynomial `K.Xt t` evaluated at `x`. -/
@[expose] def X (t : ℝ) (x : R2) : ℝ := Analysis.Poly.eval (K.Xt t) x
/-- The point at time `s` whose image under the linear flow at time `t` is `x`, `Φ(s, t) x`. -/
@[expose] def backLabel (t s : ℝ) (x : R2) : R2 := K.Phi s t x
/-- The truncation remainder of the phase: the transport of `X t` by the degree `M` Taylor
polynomial of the background velocity minus its degree `M` Taylor polynomial. -/
@[expose] def RX (t : ℝ) (x : R2) : ℝ :=
  advect (K.B.PMU K.M t) (K.X t) x - Analysis.taylorTrunc K.M (advect (K.B.PMU K.M t) (K.X t)) x

/-- Evolution of one harmonic from time `s` to time `t`. The data `(gθ, gω)` are pulled back along
the linear flow, the vorticity is scaled down by `νl`, the pair is propagated by `R̂(t, s)`, and the
vorticity is scaled back up. -/
@[expose] def solOpPair (νl : ℝ) (gθ gω : R2 → ℝ) (s t : ℝ) : (R2 → ℝ) × (R2 → ℝ) :=
  (fun x ↦ K.Rhat t s ((gθ (K.backLabel t s x)) • e 0 + (gω (K.backLabel t s x) / νl) • e 1) 0,
   fun x ↦ νl * K.Rhat t s ((gθ (K.backLabel t s x)) • e 0 + (gω (K.backLabel t s x) / νl) • e 1) 1)

/-- The evolution of a presentation `P` from time `s`: every harmonic of the coefficients at time
`s` evolved by `solOpPair` with vorticity scale `ν l`. -/
@[expose] def solOp (N : ℝ) (s : ℝ) (P : Pres2) : Pres2 :=
  ⟨⟨max P.th.L P.om.L, fun l q t x ↦
      (K.solOpPair (K.B.nu K.κ N * l) (P.th.coef l q s) (P.om.coef l q s) s t).1 x⟩,
   ⟨max P.th.L P.om.L, fun l q t x ↦
      (K.solOpPair (K.B.nu K.κ N * l) (P.th.coef l q s) (P.om.coef l q s) s t).2 x⟩⟩

/-- The Duhamel piece of a source `H`: the coefficients `∫ tIn..t, solOp N s H` at time `t`, the
superposition of the source's values evolved from every earlier time. -/
@[expose] def duhamel (N : ℝ) (H : Pres2) : Pres2 :=
  ⟨⟨max H.th.L H.om.L, fun l q t x ↦ ∫ s in K.B.tIn..t, (K.solOp N s H).th.g l q t x⟩,
   ⟨max H.th.L H.om.L, fun l q t x ↦ ∫ s in K.B.tIn..t, (K.solOp N s H).om.g l q t x⟩⟩

/-- The temperature coefficient at time `t` of a harmonic `l` piece with data `gθ`, `gω` at time
`s`. -/
@[expose] def envTh (N : ℝ) (l : ℕ) (gθ gω : R2 → ℝ) (s t : ℝ) : R2 → ℝ :=
  (K.solOpPair (K.B.nu K.κ N * l) gθ gω s t).1

/-- The vorticity coefficient at time `t` of a harmonic `l` piece with data `gθ`, `gω` at time
`s`. -/
@[expose] def envOm (N : ℝ) (l : ℕ) (gθ gω : R2 → ℝ) (s t : ℝ) : R2 → ℝ :=
  (K.solOpPair (K.B.nu K.κ N * l) gθ gω s t).2

/-- The linearised temperature operator of a `LayerKin` on harmonic `l`, slot `q`: transport of the
phase factor and of the coefficient, the coupling `σ a/(ν l)` to the vorticity coefficient, and the
truncation remainder of the phase. -/
@[expose] def LmodeTh (N : ℝ) (l : ℕ) (q : Fin 2) (hθ hω : R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  -(advect (K.B.PMU K.M t) (fun y ↦ Real.sin (Pres2.phase K.X N l q t y)) x) * hθ x
    - (advect (K.B.PMU 1 t) hθ x) * Real.sin (Pres2.phase K.X N l q t x)
    + (K.B.sigma K.κ * K.a t / (K.B.nu K.κ N * l)) * hω x * Real.sin (Pres2.phase K.X N l q t x)
    + hθ x * (N * l) * K.RX t x * Real.cos (Pres2.phase K.X N l q t x)

/-- The linearised vorticity operator of a `LayerKin` on harmonic `l`, slot `q`: transport terms,
the coupling `σ b ν l` to the temperature coefficient, the damping `mu`, and the truncation
remainder of the phase. -/
@[expose] def LmodeOm (N : ℝ) (l : ℕ) (q : Fin 2) (hθ hω : R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  -(advect (K.B.PMU K.M t) (fun y ↦ Real.cos (Pres2.phase K.X N l q t y)) x) * hω x
    - (advect (K.B.PMU 1 t) hω x) * Real.cos (Pres2.phase K.X N l q t x)
    + (K.B.sigma K.κ * K.b t * (K.B.nu K.κ N * l)) * hθ x * Real.cos (Pres2.phase K.X N l q t x)
    + K.mu t * hω x * Real.cos (Pres2.phase K.X N l q t x)
    - hω x * (N * l) * K.RX t x * Real.sin (Pres2.phase K.X N l q t x)

/-- The amplitude of the seed direction carried from the start of the layer. -/
@[expose] def growth (t : ℝ) : ℝ := K.Rhat t K.B.tIn (e 0) 0

/-- The second component of the carried seed direction. -/
@[expose] def whatD (t : ℝ) : ℝ := K.Rhat t K.B.tIn (e 0) 1

/-- The layer bounds that the planar `GaugeHyp` with `S4Hyp` and the ring `RecipeHyp` both give. -/
structure RecipeBounds (p : LayerParams) (Kc : S4Const) (Nprev Cg : ℝ) : Prop where
  /-- The gauge hypothesis `GaugeHyp` on the constants of the background. -/
  gauge : GaugeHyp K.κ p K.B Kc Nprev Cg
  /-- The stage has positive length, `tIn < τ`. -/
  tIn_lt : K.B.tIn < K.B.τ
  /-- The velocity gradient `D` of the background at the origin is continuous on the stage. -/
  D_cont : ContinuousOn (fun t ↦ K.B.D t) (Icc K.B.tIn K.B.τ)
  /-- The flow propagator has norm at most `γ*`. -/
  deform : ∀ s ∈ Icc K.B.tIn K.B.τ, ∀ t ∈ Icc K.B.tIn K.B.τ, ‖K.Phi t s‖ ≤ p.gammaStar
  /-- After the start, `‖R̂(t, s)‖ growth(s) ≤ CR' growth(t)` for `s ≤ t`. -/
  propagator : ∀ s ∈ Icc K.B.tIn K.B.τ, ∀ t ∈ Icc K.B.tIn K.B.τ, s ≤ t →
    ‖K.Rhat t s‖ * K.growth s ≤ Kc.CR' * K.growth t

/-- The hypotheses of Lemma 4.3' on a `LayerKin` at frequency scale `N`. -/
structure Hyp (N : ℝ) : Prop where
  /-- The stage has positive length, `tIn < τ`. -/
  tIn_lt : K.B.tIn < K.B.τ
  /-- The velocity gradient `D` of the background at the origin is continuous on the stage. -/
  D_cont : ContinuousOn (fun t ↦ K.B.D t) (Icc K.B.tIn K.B.τ)
  /-- The background velocity has derivative `D t` at the origin. -/
  U_deriv : ∀ t ∈ Icc K.B.tIn K.B.τ, HasFDerivAt (K.B.U t) (K.B.D t) 0
  /-- The background velocity vanishes at the origin. -/
  U_zero : ∀ t ∈ Icc K.B.tIn K.B.τ, K.B.U t 0 = 0
  /-- The buoyancy constant is positive. -/
  kappa_pos : 0 < K.κ
  /-- The flat value `A_flat` of the background is positive. -/
  Aflat_pos : 0 < K.B.Aflat
  /-- The frequency scale is positive. -/
  N_pos : 0 < N
  /-- The coefficients `a`, `b` and the damping `mu` are continuous on the stage. -/
  cont : ContinuousOn K.a (Icc K.B.tIn K.B.τ) ∧ ContinuousOn K.b (Icc K.B.tIn K.B.τ) ∧
    ContinuousOn K.mu (Icc K.B.tIn K.B.τ)

end LayerKin

/-- If the velocity vanishes at the origin with derivative `D`, its first Taylor polynomial is `D`.
-/
theorem Background.PMU_one_apply (B : Background) {S : Set ℝ}
    (hDU : ∀ t ∈ S, HasFDerivAt (B.U t) (B.D t) 0) (hU0 : ∀ t ∈ S, B.U t 0 = 0) :
    ∀ t ∈ S, ∀ x : R2, B.PMU 1 t x = B.D t x := by
  intro t ht x
  have hj : ∀ i j : Fin 2, Analysis.jacobianAtZero (B.U t) i j = B.D t (e j) i := by
    intro i j
    have := ((EuclideanSpace.proj i).hasFDerivAt.comp (0 : R2) (hDU t ht)).fderiv
    simp only [Analysis.jacobianAtZero, PDE.partialDeriv]
    rw [show (fun y ↦ B.U t y i) = (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ B.U t) from rfl, this]
    rfl
  rw [Background.PMU, Analysis.E25_linear (B.U t) (hU0 t ht)]
  ext i
  rw [Tower.clm_apply_eq_coord (B.D t) x i]
  fin_cases i <;> simp [hj] <;> ring

/-- A function jointly smooth on `[a, b] × ℝ²` has a continuous space derivative on each time slice.
-/
private theorem hasFDerivAt_slice_of_contDiffOn {a b : ℝ} (hab : a < b) (hh : ℝ → R2 → ℝ)
    (hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ hh z.1 z.2) (Icc a b ×ˢ univ)) :
    (∀ s ∈ Icc a b, ∀ y : R2, HasFDerivAt (hh s)
      ((fderivWithin ℝ (fun z : ℝ × R2 ↦ hh z.1 z.2) (Icc a b ×ˢ univ) (s, y)).comp
        (ContinuousLinearMap.inr ℝ ℝ R2)) y) ∧
    ContinuousOn (fun p : ℝ × R2 ↦ (fderivWithin ℝ (fun z : ℝ × R2 ↦ hh z.1 z.2)
      (Icc a b ×ˢ univ) p).comp (ContinuousLinearMap.inr ℝ ℝ R2)) (Icc a b ×ˢ univ) := by
  have hS : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set R2)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hd := hsm.differentiableOn (by simp)
  refine ⟨fun s hs y ↦ ?_, ?_⟩
  · have h1 := (hd (s, y) ⟨hs, mem_univ _⟩).hasFDerivWithinAt
    have h2 := h1.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) s y).hasFDerivWithinAt
      (fun y' (_ : y' ∈ (univ : Set R2)) ↦ (⟨hs, mem_univ y'⟩ : (s, y') ∈ Icc a b ×ˢ univ))
    exact h2.hasFDerivAt_of_univ
  · exact (hsm.continuousOn_fderivWithin hS (by exact_mod_cast le_top)).clm_comp continuousOn_const

namespace LayerKin

/-- Under `LayerKin.Hyp` the first Taylor polynomial of the velocity is its derivative at the
origin. -/
private theorem Hyp.PMU_one {K : LayerKin} {N : ℝ} (h : K.Hyp N) :
    ∀ t ∈ Icc K.B.tIn K.B.τ, ∀ x : R2, K.B.PMU 1 t x = K.B.D t x :=
  K.B.PMU_one_apply h.U_deriv h.U_zero

/-- The generator of a `LayerKin` in the basis of elementary matrices. -/
private theorem A_eq (K : LayerKin) (t : ℝ) :
    K.A t = (K.B.sigma K.κ * K.a t) •
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (e 0) : R2 →L[ℝ] R2)
      + (K.B.sigma K.κ * K.b t) •
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (e 1) : R2 →L[ℝ] R2)
      + K.mu t • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (e 1) : R2 →L[ℝ] R2) := by
  ext v i
  fin_cases i <;> simp [K.A_apply, e]

/-- The generator is continuous where its coefficients are. -/
private theorem A_continuousOn (K : LayerKin) (N : ℝ) (h : K.Hyp N) :
    ContinuousOn K.A (Icc K.B.tIn K.B.τ) := by
  rw [show K.A = fun t ↦ _ from funext K.A_eq]
  have ha : ContinuousOn (fun t ↦ K.B.sigma K.κ * K.a t) (Icc K.B.tIn K.B.τ) :=
    continuousOn_const.mul h.cont.1
  have hb : ContinuousOn (fun t ↦ K.B.sigma K.κ * K.b t) (Icc K.B.tIn K.B.τ) :=
    continuousOn_const.mul h.cont.2.1
  exact ((ha.smul (continuousOn_const
      (c := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (e 0) : R2 →L[ℝ] R2)))).add
    (hb.smul (continuousOn_const
      (c := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (e 1) : R2 →L[ℝ] R2))))).add
    (h.cont.2.2.smul (continuousOn_const
      (c := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (e 1) : R2 →L[ℝ] R2))))

/-- At the starting time the two envelopes are the data. -/
private theorem env_init (K : LayerKin)
    (N : ℝ) (h : K.Hyp N) (l : ℕ) (hl : 1 ≤ l) (gθ gω : R2 → ℝ) :
    ∀ s ∈ Icc K.B.tIn K.B.τ, K.envTh N l gθ gω s s = gθ ∧ K.envOm N l gθ gω s s = gω := by
  intro s hs
  have hνl : K.B.nu K.κ N * l ≠ 0 := by
    have h1 : 0 < K.B.nu K.κ N := by
      unfold Background.nu
      exact mul_pos h.N_pos (Real.sqrt_pos.2 (div_pos h.kappa_pos h.Aflat_pos))
    have h2 : (0 : ℝ) < l := by exact_mod_cast hl
    exact (mul_pos h1 h2).ne'
  have hR : K.Rhat s s = ContinuousLinearMap.id ℝ R2 := K.prop.init s hs
  have hΦ : ∀ x, K.backLabel s s x = x := fun x ↦ by
    simp only [LayerKin.backLabel, K.flow.init s hs, ContinuousLinearMap.id_apply]
  constructor
  · funext x
    simp only [LayerKin.envTh, LayerKin.solOpPair, hR, hΦ, ContinuousLinearMap.id_apply,
        PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, e]
    simp
  · funext x
    simp only [LayerKin.envOm, LayerKin.solOpPair, hR, hΦ, ContinuousLinearMap.id_apply,
        PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, e]
    simp [mul_div_cancel₀ _ hνl]

/-- The phase is differentiable at each time. -/
theorem X_differentiable (K : LayerKin) (t : ℝ) : Differentiable ℝ (K.X t) := by
  have hE : K.X t = Analysis.taylorTrunc K.M (Analysis.Poly.eval (K.Xt t)) := by
    funext y
    change Analysis.Poly.eval (K.Xt t) y = _
    conv_lhs => rw [← Analysis.D3_1_jet_eval K.M (K.Xt t)]
    rw [Analysis.D3_1_eval_jet]
  rw [hE, Analysis.taylorTrunc_eq_sum_monom]
  exact (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      Analysis.const_mul_monom_contDiff _ _ _).differentiable
    (by simp)

/-- Each envelope times its trigonometric factor solves the linearised layer equation. -/
private theorem hasDerivWithinAt_env_mul_trig (K : LayerKin)
    (N : ℝ) (h : K.Hyp N) (l : ℕ) (hl : 1 ≤ l) (q : Fin 2) (gθ gω : R2 → ℝ)
    (hgθ : ContDiff ℝ ∞ gθ) (hgω : ContDiff ℝ ∞ gω) (s : ℝ) (hs : s ∈ Icc K.B.tIn K.B.τ) :
    ∀ t ∈ Icc K.B.tIn K.B.τ, ∀ x : R2,
      HasDerivWithinAt (fun τ ↦ K.envTh N l gθ gω s τ x * Real.sin (Pres2.phase K.X N l q τ x))
        (K.LmodeTh N l q (K.envTh N l gθ gω s t) (K.envOm N l gθ gω s t) t x)
          (Icc K.B.tIn K.B.τ) t ∧
      HasDerivWithinAt (fun τ ↦ K.envOm N l gθ gω s τ x * Real.cos (Pres2.phase K.X N l q τ x))
        (K.LmodeOm N l q (K.envTh N l gθ gω s t) (K.envOm N l gθ gω s t) t x)
          (Icc K.B.tIn K.B.τ) t := by
  intro t ht x
  have hDc := h.D_cont
  have hν : K.B.nu K.κ N ≠ 0 := by
    unfold Background.nu
    exact (mul_pos h.N_pos (Real.sqrt_pos.2 (div_pos h.kappa_pos h.Aflat_pos))).ne'
  have hl0 : (l : ℝ) ≠ 0 := by positivity
  set νl : ℝ := K.B.nu K.κ N * l with hνl_def
  set Y : R2 → R2 := fun y ↦ gθ y • e 0 + (gω y / νl) • e 1
  have hYd : Differentiable ℝ Y := by
    have h1 : Differentiable ℝ fun y ↦ gω y / νl := by
      simp_rw [div_eq_mul_inv]; exact (hgω.differentiable (by simp)).mul_const _
    exact ((hgθ.differentiable (by simp)).smul_const (e 0)).add (h1.smul_const (e 1))
  have hR' : HasDerivWithinAt (fun τ ↦ K.Rhat τ s)
      ((K.A t).comp (K.Rhat t s))
      (Icc K.B.tIn K.B.τ) t := K.prop.eqn s hs t ht
  have hψ : HasDerivWithinAt (fun τ ↦ K.Phi s τ x) (-(K.Phi s t (K.B.D t x)))
      (Icc K.B.tIn K.B.τ) t := by
    have h1 := linPropagator_deriv_snd (fun t ↦ K.B.D t) K.B.tIn K.B.τ hDc K.Phi K.flow s hs t ht
    have h2 := (ContinuousLinearMap.apply ℝ R2 x).hasFDerivAt.comp_hasDerivWithinAt t h1
    simpa [Function.comp_def] using h2
  have hv : HasDerivWithinAt (fun τ ↦ Y (K.Phi s τ x))
      ((fderiv ℝ Y (K.Phi s t x)) (-(K.Phi s t (K.B.D t x)))) (Icc K.B.tIn K.B.τ) t :=
    (hYd _).hasFDerivAt.comp_hasDerivWithinAt t hψ
  have hw := hR'.clm_apply hv
  have hfun0 : (fun τ ↦ K.envTh N l gθ gω s τ x) =
      (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ fun τ ↦ K.Rhat τ s (Y (K.Phi s τ x))) := rfl
  have hfun1 : (fun τ ↦ K.envOm N l gθ gω s τ x) =
      (fun τ ↦ νl * ((⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘
        fun τ ↦ K.Rhat τ s (Y (K.Phi s τ x))) τ)) := rfl
  have hw0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t hw
  have hw1 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t hw).const_mul νl
  rw [← hfun0] at hw0
  rw [← hfun1] at hw1
  have hX : HasDerivWithinAt (fun τ ↦ K.X τ x)
      (-(Analysis.taylorTrunc K.M (advect (K.B.PMU K.M t) (K.X t)) x))
      (Icc K.B.tIn K.B.τ) t := Analysis.D3_2_eval_solves K.M K.M K.B.U (Icc K.B.tIn K.B.τ) K.Xt
        K.phase.solves t ht x
  have hsin : HasDerivWithinAt (fun τ ↦ Real.sin (Pres2.phase K.X N l q τ x))
      (Real.cos (Pres2.phase K.X N l q t x) *
        (N * l * -(Analysis.taylorTrunc K.M (advect (K.B.PMU K.M t) (K.X t)) x))) (Icc
          K.B.tIn K.B.τ) t :=
    ((hX.const_mul (N * l)).add_const (Analysis.slotPhase q)).sin
  have hcos : HasDerivWithinAt (fun τ ↦ Real.cos (Pres2.phase K.X N l q τ x))
      (-Real.sin (Pres2.phase K.X N l q t x) *
        (N * l * -(Analysis.taylorTrunc K.M (advect (K.B.PMU K.M t) (K.X t)) x))) (Icc
          K.B.tIn K.B.τ) t :=
    ((hX.const_mul (N * l)).add_const (Analysis.slotPhase q)).cos
  have hRX : K.RX t x = advect (K.B.PMU K.M t) (K.X t) x -
      Analysis.taylorTrunc K.M (advect (K.B.PMU K.M t) (K.X t)) x :=
    rfl
  have hXd := K.X_differentiable t
  have hI1s : advect (K.B.PMU K.M t) (fun y ↦ Real.sin (Pres2.phase K.X N l q t y)) x
      = Real.cos (Pres2.phase K.X N l q t x) * (N * l) * advect (K.B.PMU K.M t) (K.X t) x := by
    have hd : HasFDerivAt (fun y ↦ Real.sin (Pres2.phase K.X N l q t y))
        (Real.cos (Pres2.phase K.X N l q t x) • ((N * l) • fderiv ℝ (K.X t) x)) x :=
      (((hXd x).hasFDerivAt.const_mul (N * l)).add_const (Analysis.slotPhase q)).sin
    rw [advect_eq_fderiv, advect_eq_fderiv, hd.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hI1c : advect (K.B.PMU K.M t) (fun y ↦ Real.cos (Pres2.phase K.X N l q t y)) x
      = -Real.sin (Pres2.phase K.X N l q t x) * (N * l) * advect (K.B.PMU K.M t) (K.X t) x := by
    have hd : HasFDerivAt (fun y ↦ Real.cos (Pres2.phase K.X N l q t y))
        (-Real.sin (Pres2.phase K.X N l q t x) • ((N * l) • fderiv ℝ (K.X t) x)) x :=
      (((hXd x).hasFDerivAt.const_mul (N * l)).add_const (Analysis.slotPhase q)).cos
    rw [advect_eq_fderiv, advect_eq_fderiv, hd.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hPMU := h.PMU_one t ht x
  have henv_fd : HasFDerivAt (fun y ↦ K.Rhat t s (Y (K.Phi s t y)))
      ((K.Rhat t s).comp ((fderiv ℝ Y (K.Phi s t x)).comp (K.Phi s t))) x :=
    (K.Rhat t s).hasFDerivAt.comp x ((hYd _).hasFDerivAt.comp x (K.Phi s t).hasFDerivAt)
  have hI2θ : advect (K.B.PMU 1 t) (K.envTh N l gθ gω s t) x
      = (K.Rhat t s ((fderiv ℝ Y (K.Phi s t x)) (K.Phi s t (K.B.D t x)))) 0 := by
    rw [advect_eq_fderiv, hPMU]
    have := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp x henv_fd).fderiv
    rw [show K.envTh N l gθ gω s t = (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘
      fun y ↦ K.Rhat t s (Y (K.Phi s t y))) from rfl, this]
    rfl
  have hI2ω : advect (K.B.PMU 1 t) (K.envOm N l gθ gω s t) x
      = νl * (K.Rhat t s ((fderiv ℝ Y (K.Phi s t x)) (K.Phi s t (K.B.D t x)))) 1 := by
    rw [advect_eq_fderiv, hPMU]
    have :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp x henv_fd).const_mul νl).fderiv
    rw [show K.envOm N l gθ gω s t = (fun y ↦ νl * ((⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘
      fun y ↦ K.Rhat t s (Y (K.Phi s t y))) y)) from rfl, this]
    rfl
  have hEθ : K.envTh N l gθ gω s t x = (K.Rhat t s (Y (K.Phi s t x))) 0 := rfl
  have hEω : K.envOm N l gθ gω s t x = νl * (K.Rhat t s (Y (K.Phi s t x))) 1 := rfl
  have hA0 := (K.A_apply t
    (K.Rhat t s (Y (K.Phi s t x)))).1
  have hA1 := (K.A_apply t
    (K.Rhat t s (Y (K.Phi s t x)))).2
  constructor
  · refine (hw0.mul hsin).congr_deriv ?_
    unfold LayerKin.LmodeTh
    rw [hI1s, hI2θ, hRX, hEθ, hEω]
    simp only [PiLp.proj_apply, PiLp.add_apply, map_neg, PiLp.neg_apply,
      ContinuousLinearMap.comp_apply, hA0]
    simp only [hνl_def]
    field_simp
    ring
  · refine (hw1.mul hcos).congr_deriv ?_
    unfold LayerKin.LmodeOm
    rw [hI1c, hI2ω, hRX, hEθ, hEω]
    simp only [PiLp.proj_apply, PiLp.add_apply, map_neg, PiLp.neg_apply,
      ContinuousLinearMap.comp_apply, hA1]
    ring

/-- The time derivatives of the two envelopes. -/
private theorem hasDerivWithinAt_env (K : LayerKin) (N : ℝ)
    (h : K.Hyp N) (l : ℕ) (gθ gω : R2 → ℝ) (hgθ : Differentiable ℝ gθ) (hgω : Differentiable ℝ gω)
    (s : ℝ) (hs : s ∈ Icc K.B.tIn K.B.τ) : ∀ τ ∈ Icc K.B.tIn K.B.τ, ∀ x : R2,
    HasDerivWithinAt (fun σ ↦ K.envTh N l gθ gω s σ x)
      (K.B.sigma K.κ * K.a τ * (K.Rhat τ s (gθ (K.Phi s τ x) • e 0
          + (gω (K.Phi s τ x) / (K.B.nu K.κ N * l)) • e 1)) 1
        - (K.Rhat τ s ((fderiv ℝ gθ (K.Phi s τ x) (K.Phi s τ (K.B.D τ x))) • e 0
          + (fderiv ℝ gω (K.Phi s τ x) (K.Phi s τ (K.B.D τ x)) / (K.B.nu K.κ N * l)) • e 1)) 0)
      (Icc K.B.tIn K.B.τ) τ ∧
    HasDerivWithinAt (fun σ ↦ K.envOm N l gθ gω s σ x)
      ((K.B.nu K.κ N * l) * (K.B.sigma K.κ * K.b τ * (K.Rhat τ s (gθ (K.Phi s τ x) • e 0
          + (gω (K.Phi s τ x) / (K.B.nu K.κ N * l)) • e 1)) 0
          + K.mu τ * (K.Rhat τ s (gθ (K.Phi s τ x) • e 0
          + (gω (K.Phi s τ x) / (K.B.nu K.κ N * l)) • e 1)) 1)
        - (K.B.nu K.κ N * l) *
          (K.Rhat τ s ((fderiv ℝ gθ (K.Phi s τ x) (K.Phi s τ (K.B.D τ x))) • e 0
          + (fderiv ℝ gω (K.Phi s τ x) (K.Phi s τ (K.B.D τ x)) / (K.B.nu K.κ N * l)) • e 1)) 1)
      (Icc K.B.tIn K.B.τ) τ := by
  intro τ hτ x
  have hDc := h.D_cont
  set νl : ℝ := K.B.nu K.κ N * l
  set Y : R2 → R2 := fun y ↦ gθ y • e 0 + (gω y / νl) • e 1 with hY_def
  have hR' : HasDerivWithinAt (fun σ ↦ K.Rhat σ s)
      ((K.A τ).comp (K.Rhat τ s)) (Icc K.B.tIn K.B.τ) τ := K.prop.eqn s hs τ hτ
  have hψ : HasDerivWithinAt (fun σ ↦ K.Phi s σ x) (-(K.Phi s τ (K.B.D τ x)))
      (Icc K.B.tIn K.B.τ) τ := by
    have h1 := linPropagator_deriv_snd (fun t ↦ K.B.D t) K.B.tIn K.B.τ hDc K.Phi K.flow s hs τ hτ
    have h2 := (ContinuousLinearMap.apply ℝ R2 x).hasFDerivAt.comp_hasDerivWithinAt τ h1
    simpa [Function.comp_def] using h2
  have hY : HasFDerivAt Y ((fderiv ℝ gθ (K.Phi s τ x)).smulRight (e 0)
      + (νl⁻¹ • fderiv ℝ gω (K.Phi s τ x)).smulRight (e 1)) (K.Phi s τ x) := by
    have := ((hgθ (K.Phi s τ x)).hasFDerivAt.smul_const (e 0)).fun_add
      (((hgω (K.Phi s τ x)).hasFDerivAt.mul_const νl⁻¹).smul_const (e 1))
    simpa [hY_def, div_eq_mul_inv] using this
  have hv : HasDerivWithinAt (fun σ ↦ Y (K.Phi s σ x))
      (((fderiv ℝ gθ (K.Phi s τ x)).smulRight (e 0) +
        (νl⁻¹ • fderiv ℝ gω (K.Phi s τ x)).smulRight (e 1))
        (-(K.Phi s τ (K.B.D τ x)))) (Icc K.B.tIn K.B.τ) τ := by
    have := hY.comp_hasDerivWithinAt τ hψ
    exact this
  have hw := hR'.clm_apply hv
  have hfun0 : (fun σ ↦ K.envTh N l gθ gω s σ x) =
      (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ fun σ ↦ K.Rhat σ s (Y (K.Phi s σ x))) := rfl
  have hfun1 : (fun σ ↦ K.envOm N l gθ gω s σ x) =
      (fun σ ↦ νl * ((⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘
        fun σ ↦ K.Rhat σ s (Y (K.Phi s σ x))) σ)) := rfl
  have hw0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt τ hw
  have hw1 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt τ hw).const_mul νl
  rw [← hfun0] at hw0
  rw [← hfun1] at hw1
  constructor
  · refine hw0.congr_deriv ?_
    simp only [PiLp.proj_apply, PiLp.add_apply, map_neg, PiLp.neg_apply,
      ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, K.A_apply,
        add_apply, ContinuousLinearMap.smulRight_apply,
      hY_def, div_eq_inv_mul]
    ring
  · refine hw1.congr_deriv ?_
    simp only [PiLp.proj_apply, PiLp.add_apply, map_neg, PiLp.neg_apply,
      ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, K.A_apply,
        add_apply, ContinuousLinearMap.smulRight_apply,
      hY_def, div_eq_inv_mul]
    ring

/-- The space derivatives of the two envelopes. -/
private theorem hasFDerivAt_env (K : LayerKin) (N : ℝ)
    (l : ℕ) (gθ gω : R2 → ℝ) (hgθ : Differentiable ℝ gθ) (hgω : Differentiable ℝ gω)
    (s t : ℝ) (y : R2) :
    HasFDerivAt (K.envTh N l gθ gω s t)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp ((K.Rhat t s).comp
        ((((fderiv ℝ gθ (K.Phi s t y)).smulRight (e 0)
          + ((K.B.nu K.κ N * l)⁻¹ • fderiv ℝ gω (K.Phi s t y)).smulRight (e 1))).comp
            (K.Phi s t)))) y ∧
    HasFDerivAt (K.envOm N l gθ gω s t)
      ((K.B.nu K.κ N * l) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp ((K.Rhat t s).comp
        ((((fderiv ℝ gθ (K.Phi s t y)).smulRight (e 0)
          + ((K.B.nu K.κ N * l)⁻¹ • fderiv ℝ gω (K.Phi s t y)).smulRight (e 1))).comp (K.Phi
            s t)))) y := by
  set νl : ℝ := K.B.nu K.κ N * l
  set Y : R2 → R2 := fun y ↦ gθ y • e 0 + (gω y / νl) • e 1 with hY_def
  have hY : HasFDerivAt Y ((fderiv ℝ gθ (K.Phi s t y)).smulRight (e 0)
      + (νl⁻¹ • fderiv ℝ gω (K.Phi s t y)).smulRight (e 1)) (K.Phi s t y) := by
    have := ((hgθ (K.Phi s t y)).hasFDerivAt.smul_const (e 0)).fun_add
      (((hgω (K.Phi s t y)).hasFDerivAt.mul_const νl⁻¹).smul_const (e 1))
    simpa [hY_def, div_eq_mul_inv] using this
  have henv := (K.Rhat t s).hasFDerivAt.comp y (hY.comp y (K.Phi s t).hasFDerivAt)
  have hfun0 : K.envTh N l gθ gω s t =
      (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ fun y ↦ K.Rhat t s (Y (K.Phi s t y))) := rfl
  have hfun1 : K.envOm N l gθ gω s t =
      (fun y ↦ νl * ((⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘
        fun y ↦ K.Rhat t s (Y (K.Phi s t y))) y)) := rfl
  constructor
  · rw [hfun0]; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp y henv
  · rw [hfun1];
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp y henv).const_mul νl

/-- The advection terms of the Duhamel integrals of the two envelopes: if `Dθ` and `Dω` are
continuous space derivatives of the sources, the advection along `D` of each integral is the
integral of the matching component of the propagated source gradient. -/
private theorem advect_integral_env (K : LayerKin) (N : ℝ) (h : K.Hyp N) (l : ℕ)
    (hθ hω : ℝ → R2 → ℝ)
    (hhθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ hθ z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ))
    (hhω : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ hω z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ))
    (Dθ Dω : ℝ → R2 → (R2 →L[ℝ] ℝ))
    (hDθ : ∀ s ∈ Icc K.B.tIn K.B.τ, ∀ y : R2, HasFDerivAt (hθ s) (Dθ s y) y)
    (hDθc : ContinuousOn (fun p : ℝ × R2 ↦ Dθ p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ univ))
    (hDω : ∀ s ∈ Icc K.B.tIn K.B.τ, ∀ y : R2, HasFDerivAt (hω s) (Dω s y) y)
    (hDωc : ContinuousOn (fun p : ℝ × R2 ↦ Dω p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ univ))
    (νl : ℝ) (hνl : νl = K.B.nu K.κ N * l) (t : ℝ) (ht : t ∈ Icc K.B.tIn K.B.τ) (x : R2) :
    advect (fun y ↦ K.B.D t y) (fun y ↦ ∫ s in K.B.tIn..t, K.envTh N l (hθ s) (hω s) s t y) x
        = ∫ s in K.B.tIn..t, (K.Rhat t s ((Dθ s (K.Phi s t x) (K.Phi s t (K.B.D t x))) • e 0
          + (Dω s (K.Phi s t x) (K.Phi s t (K.B.D t x)) / νl) • e 1)) 0 ∧
    advect (fun y ↦ K.B.D t y) (fun y ↦ ∫ s in K.B.tIn..t, K.envOm N l (hθ s) (hω s) s t y) x
        = νl * ∫ s in K.B.tIn..t, (K.Rhat t s ((Dθ s (K.Phi s t x) (K.Phi s t (K.B.D t x))) • e 0
          + (Dω s (K.Phi s t x) (K.Phi s t (K.B.D t x)) / νl) • e 1)) 1 := by
  subst hνl
  have htIn : K.B.tIn ∈ Icc K.B.tIn K.B.τ := left_mem_Icc.2 h.tIn_lt.le
  have huIoc : Set.uIoc K.B.tIn t ⊆ Icc K.B.tIn K.B.τ :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc htIn ht)
  have hDc := h.D_cont
  set νl : ℝ := K.B.nu K.κ N * l
  have hRj := linPropagator_jointly_continuous _ K.B.tIn K.B.τ (K.A_continuousOn N h) K.Rhat K.prop
  have hPj := linPropagator_jointly_continuous (fun t ↦ K.B.D t) K.B.tIn K.B.τ hDc K.Phi K.flow
  have hθd : ∀ s ∈ Icc K.B.tIn K.B.τ, Differentiable ℝ (hθ s) :=
    fun s hs y ↦ (hDθ s hs y).differentiableAt
  have hωd : ∀ s ∈ Icc K.B.tIn K.B.τ, Differentiable ℝ (hω s) :=
    fun s hs y ↦ (hDω s hs y).differentiableAt
  have c0 : Continuous fun v : R2 ↦ v 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have c1 : Continuous fun v : R2 ↦ v 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have cR : ContinuousOn (fun p : ℝ × ℝ ↦ K.Rhat p.2 p.1)
      (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) :=
    hRj.comp continuous_swap.continuousOn (fun p hp ↦ ⟨hp.2, hp.1⟩)
  have cφ : ∀ y : R2, ContinuousOn (fun p : ℝ × ℝ ↦ K.Phi p.1 p.2 y)
      (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) :=
    fun y ↦ hPj.clm_apply continuousOn_const
  have cV : ∀ y : R2, ContinuousOn (fun p : ℝ × ℝ ↦ hθ p.1 (K.Phi p.1 p.2 y) • e 0
      + (hω p.1 (K.Phi p.1 p.2 y) / νl) • e 1) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) := fun y ↦
    ((hhθ.continuousOn.comp (continuousOn_fst.prodMk (cφ y)) (fun p hp ↦ ⟨hp.1, mem_univ _⟩)).smul
      continuousOn_const).add
    (((hhω.continuousOn.comp (continuousOn_fst.prodMk (cφ y))
      (fun p hp ↦ ⟨hp.1, mem_univ _⟩)).div_const
      νl).smul continuousOn_const)
  set K0 : ℝ →L[ℝ] R2 := (ContinuousLinearMap.id ℝ ℝ).smulRight (e 0) with hK0
  set K1 : ℝ →L[ℝ] R2 := (ContinuousLinearMap.id ℝ ℝ).smulRight (e 1) with hK1
  set Mx : R2 → ℝ → (R2 →L[ℝ] R2) := fun y s ↦
    (K.Rhat t s).comp ((K0.comp (Dθ s (K.Phi s t y)) + K1.comp (νl⁻¹ • Dω s (K.Phi s t y))).comp
      (K.Phi s t)) with hMx
  have cMx : ContinuousOn (fun p : ℝ × R2 ↦ Mx p.2 p.1) (Icc K.B.tIn K.B.τ ×ˢ univ) := by
    have cR2 : ContinuousOn (fun p : ℝ × R2 ↦ K.Rhat t p.1) (Icc K.B.tIn K.B.τ ×ˢ univ) :=
      hRj.comp (continuousOn_const.prodMk continuousOn_fst) (fun p hp ↦ ⟨ht, hp.1⟩)
    have cQ2 : ContinuousOn (fun p : ℝ × R2 ↦ K.Phi p.1 t) (Icc K.B.tIn K.B.τ ×ˢ univ) :=
      hPj.comp (continuousOn_fst.prodMk continuousOn_const) (fun p hp ↦ ⟨hp.1, ht⟩)
    have cDθ2 : ContinuousOn (fun p : ℝ × R2 ↦ Dθ p.1 (K.Phi p.1 t p.2))
        (Icc K.B.tIn K.B.τ ×ˢ univ) :=
      hDθc.comp (continuousOn_fst.prodMk (cQ2.clm_apply continuousOn_snd))
        (fun p hp ↦ ⟨hp.1, mem_univ _⟩)
    have cDω2 : ContinuousOn (fun p : ℝ × R2 ↦ Dω p.1 (K.Phi p.1 t p.2))
        (Icc K.B.tIn K.B.τ ×ˢ univ) :=
      hDωc.comp (continuousOn_fst.prodMk (cQ2.clm_apply continuousOn_snd))
        (fun p hp ↦ ⟨hp.1, mem_univ _⟩)
    exact cR2.clm_comp (((continuousOn_const.clm_comp cDθ2).add
      (continuousOn_const.clm_comp (cDω2.const_smul νl⁻¹))).clm_comp cQ2)
  have cMxs : ContinuousOn (fun s ↦ Mx x s) (Icc K.B.tIn K.B.τ) :=
    cMx.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs ↦ ⟨hs, mem_univ _⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall x 1)).exists_bound_of_continuousOn
    (cMx.mono (prod_mono le_rfl (subset_univ _)))
  have hgrad_pt : ∀ s ∈ Icc K.B.tIn K.B.τ, ∀ y : R2,
      HasFDerivAt (fun y ↦ K.envTh N l (hθ s) (hω s) s t y)
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (Mx y s)) y ∧
      HasFDerivAt (fun y ↦ K.envOm N l (hθ s) (hω s) s t y)
        (νl • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (Mx y s)) y := by
    intro s hs y
    have := K.hasFDerivAt_env N l (hθ s) (hω s) (hθd s hs) (hωd s hs) s t y
    rw [(hDθ s hs _).fderiv, (hDω s hs _).fderiv, smulRight_eq_id_smulRight_comp,
      smulRight_eq_id_smulRight_comp] at this
    exact this
  have csθ : ∀ y : R2, ContinuousOn (fun s ↦ K.envTh N l (hθ s) (hω s) s t y)
      (Icc K.B.tIn K.B.τ) := by
    intro y
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ K.envTh N l (hθ p.1) (hω p.1) p.1 p.2 y)
        (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) := c0.comp_continuousOn (cR.clm_apply (cV y))
    exact h2.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs ↦ ⟨hs, ht⟩)
  have csω : ∀ y : R2, ContinuousOn (fun s ↦ K.envOm N l (hθ s) (hω s) s t y)
      (Icc K.B.tIn K.B.τ) := by
    intro y
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ K.envOm N l (hθ p.1) (hω p.1) p.1 p.2 y)
        (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) :=
          (c1.comp_continuousOn (cR.clm_apply (cV y))).const_smul νl
    exact h2.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs ↦ ⟨hs, ht⟩)
  have hgradθ : HasFDerivAt (fun y ↦ ∫ s in K.B.tIn..t, K.envTh N l (hθ s) (hω s) s t y)
      (∫ s in K.B.tIn..t, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (Mx x s)) x := by
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
      (F' := fun y s ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (Mx y s))
      (bound := fun _ ↦ ‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ)‖ * C)
      (Metric.closedBall_mem_nhds x one_pos) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun y ↦
        ((csθ y).mono huIoc).aestronglyMeasurable measurableSet_uIoc
    · exact ((csθ x).mono (uIcc_subset_Icc htIn ht)).intervalIntegrable
    · exact ((continuousOn_const.clm_comp cMxs).mono huIoc).aestronglyMeasurable measurableSet_uIoc
    · exact Filter.Eventually.of_forall fun s hs y hy ↦
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (hC (s, y) ⟨huIoc hs, hy⟩) (norm_nonneg _))
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun s hs y _ ↦ (hgrad_pt s (huIoc hs) y).1
  have hgradω : HasFDerivAt (fun y ↦ ∫ s in K.B.tIn..t, K.envOm N l (hθ s) (hω s) s t y)
      (∫ s in K.B.tIn..t, νl • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (Mx x s)) x := by
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
      (F' := fun y s ↦ νl • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (Mx y s))
      (bound := fun _ ↦ ‖νl‖ * (‖(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ)‖ * C))
      (Metric.closedBall_mem_nhds x one_pos) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun y ↦
        ((csω y).mono huIoc).aestronglyMeasurable measurableSet_uIoc
    · exact ((csω x).mono (uIcc_subset_Icc htIn ht)).intervalIntegrable
    · exact (((continuousOn_const.clm_comp cMxs).const_smul νl).mono huIoc).aestronglyMeasurable
        measurableSet_uIoc
    · refine Filter.Eventually.of_forall fun s hs y hy ↦ ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hC (s, y) ⟨huIoc hs, hy⟩) (norm_nonneg _))) (norm_nonneg _)
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun s hs y _ ↦ (hgrad_pt s (huIoc hs) y).2
  have hMxii : IntervalIntegrable (fun s ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (Mx x s))
      volume K.B.tIn t :=
        ((continuousOn_const.clm_comp cMxs).mono (uIcc_subset_Icc htIn ht)).intervalIntegrable
  have hMxii' : IntervalIntegrable (fun s ↦
      νl • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (Mx x s))
      volume K.B.tIn t :=
    (((continuousOn_const.clm_comp cMxs).const_smul νl).mono
      (uIcc_subset_Icc htIn ht)).intervalIntegrable
  have hadvθ : advect (K.B.PMU 1 t) (fun y ↦ ∫ s in K.B.tIn..t, K.envTh N l (hθ s) (hω s) s t y) x
      = ∫ s in K.B.tIn..t, (K.Rhat t s ((Dθ s (K.Phi s t x) (K.Phi s t (K.B.D t x))) • e 0
          + (Dω s (K.Phi s t x) (K.Phi s t (K.B.D t x)) / νl) • e 1)) 0 := by
    rw [advect_eq_fderiv, h.PMU_one t ht x, hgradθ.fderiv,
      ContinuousLinearMap.intervalIntegral_apply hMxii]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [hMx, hK0, hK1, ContinuousLinearMap.comp_apply, PiLp.proj_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, div_eq_inv_mul]
  have hadvω : advect (K.B.PMU 1 t) (fun y ↦ ∫ s in K.B.tIn..t, K.envOm N l (hθ s) (hω s) s t y) x
      = νl * ∫ s in K.B.tIn..t, (K.Rhat t s ((Dθ s (K.Phi s t x) (K.Phi s t (K.B.D t x))) • e 0
          + (Dω s (K.Phi s t x) (K.Phi s t (K.B.D t x)) / νl) • e 1)) 1 := by
    rw [advect_eq_fderiv, h.PMU_one t ht x, hgradω.fderiv,
      ContinuousLinearMap.intervalIntegral_apply hMxii', ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [hMx, hK0, hK1, ContinuousLinearMap.comp_apply, PiLp.proj_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, div_eq_inv_mul]
  refine ⟨?_, ?_⟩
  · rw [← hadvθ]
    simp only [advect, h.PMU_one t ht x]
  · rw [← hadvω]
    simp only [advect, h.PMU_one t ht x]

/-- The Duhamel integrals of the two envelopes solve the transport system of the layer. -/
theorem hasDerivWithinAt_integral_env (K : LayerKin) (N : ℝ) (h : K.Hyp N) (l : ℕ) (hl : 1 ≤ l)
    (hθ hω : ℝ → R2 → ℝ)
    (hhθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ hθ z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ))
    (hhω : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ hω z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ)) :
    ∀ t ∈ Icc K.B.tIn K.B.τ, ∀ x : R2,
      HasDerivWithinAt (fun τ ↦ ∫ s in K.B.tIn..τ, K.envTh N l (hθ s) (hω s) s τ x)
        (hθ t x + (K.B.sigma K.κ * K.a t / (K.B.nu K.κ N * l)) * (∫ s in K.B.tIn..t,
          K.envOm N l (hθ s) (hω s) s t x)
          - advect (fun y ↦ K.B.D t y) (fun y ↦
            ∫ s in K.B.tIn..t, K.envTh N l (hθ s) (hω s) s t y) x)
        (Icc K.B.tIn K.B.τ) t ∧
      HasDerivWithinAt (fun τ ↦ ∫ s in K.B.tIn..τ, K.envOm N l (hθ s) (hω s) s τ x)
        (hω t x + (K.B.nu K.κ N * l * (K.B.sigma K.κ * K.b t)) * (∫ s in K.B.tIn..t,
          K.envTh N l (hθ s) (hω s) s t x)
          + K.mu t * (∫ s in K.B.tIn..t, K.envOm N l (hθ s) (hω s) s t x)
          - advect (fun y ↦ K.B.D t y) (fun y ↦
            ∫ s in K.B.tIn..t, K.envOm N l (hθ s) (hω s) s t y) x)
        (Icc K.B.tIn K.B.τ) t := by
  intro t ht x
  have htIn : K.B.tIn ∈ Icc K.B.tIn K.B.τ := left_mem_Icc.2 h.tIn_lt.le
  have hDc := h.D_cont
  set νl : ℝ := K.B.nu K.κ N * l
  have hRj := linPropagator_jointly_continuous _ K.B.tIn K.B.τ (K.A_continuousOn N h) K.Rhat K.prop
  have hPj := linPropagator_jointly_continuous (fun t ↦ K.B.D t) K.B.tIn K.B.τ hDc K.Phi K.flow
  obtain ⟨Dθ, hDθ, hDθc⟩ : ∃ D : ℝ → R2 → (R2 →L[ℝ] ℝ),
      (∀ s ∈ Icc K.B.tIn K.B.τ, ∀ y : R2, HasFDerivAt (hθ s) (D s y) y) ∧
      ContinuousOn (fun p : ℝ × R2 ↦ D p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ univ) :=
    ⟨_, hasFDerivAt_slice_of_contDiffOn h.tIn_lt hθ hhθ⟩
  obtain ⟨Dω, hDω, hDωc⟩ : ∃ D : ℝ → R2 → (R2 →L[ℝ] ℝ),
      (∀ s ∈ Icc K.B.tIn K.B.τ, ∀ y : R2, HasFDerivAt (hω s) (D s y) y) ∧
      ContinuousOn (fun p : ℝ × R2 ↦ D p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ univ) :=
    ⟨_, hasFDerivAt_slice_of_contDiffOn h.tIn_lt hω hhω⟩
  have hθd : ∀ s ∈ Icc K.B.tIn K.B.τ, Differentiable ℝ (hθ s) :=
    fun s hs y ↦ (hDθ s hs y).differentiableAt
  have hωd : ∀ s ∈ Icc K.B.tIn K.B.τ, Differentiable ℝ (hω s) :=
    fun s hs y ↦ (hDω s hs y).differentiableAt
  have c0 : Continuous fun v : R2 ↦ v 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have c1 : Continuous fun v : R2 ↦ v 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have cR : ContinuousOn (fun p : ℝ × ℝ ↦ K.Rhat p.2 p.1)
      (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) :=
    hRj.comp continuous_swap.continuousOn (fun p hp ↦ ⟨hp.2, hp.1⟩)
  have cφ : ∀ y : R2, ContinuousOn (fun p : ℝ × ℝ ↦ K.Phi p.1 p.2 y)
      (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) :=
    fun y ↦ hPj.clm_apply continuousOn_const
  have cV : ∀ y : R2, ContinuousOn (fun p : ℝ × ℝ ↦ hθ p.1 (K.Phi p.1 p.2 y) • e 0
      + (hω p.1 (K.Phi p.1 p.2 y) / νl) • e 1) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) := fun y ↦
    ((hhθ.continuousOn.comp (continuousOn_fst.prodMk (cφ y)) (fun p hp ↦ ⟨hp.1, mem_univ _⟩)).smul
      continuousOn_const).add
    (((hhω.continuousOn.comp (continuousOn_fst.prodMk (cφ y))
      (fun p hp ↦ ⟨hp.1, mem_univ _⟩)).div_const
      νl).smul continuousOn_const)
  have cDv : ContinuousOn (fun p : ℝ × ℝ ↦ K.Phi p.1 p.2 (K.B.D p.2 x))
      (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) :=
    hPj.clm_apply ((hDc.comp continuousOn_snd (fun _ ↦ And.right)).clm_apply continuousOn_const)
  have cW : ContinuousOn (fun p : ℝ × ℝ ↦
      (Dθ p.1 (K.Phi p.1 p.2 x) (K.Phi p.1 p.2 (K.B.D p.2 x))) • e 0
      + (Dω p.1 (K.Phi p.1 p.2 x) (K.Phi p.1 p.2 (K.B.D p.2 x)) / νl) • e 1)
      (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) :=
    (((hDθc.comp (continuousOn_fst.prodMk (cφ x))
      (fun p hp ↦ ⟨hp.1, mem_univ _⟩)).clm_apply cDv).smul
      continuousOn_const).add
    ((((hDωc.comp (continuousOn_fst.prodMk (cφ x)) (fun p hp ↦ ⟨hp.1, mem_univ _⟩)).clm_apply
      cDv).div_const νl).smul continuousOn_const)
  have ca : ContinuousOn (fun p : ℝ × ℝ ↦ K.a p.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) :=
    h.cont.1.comp continuousOn_snd (fun p hp ↦ hp.2)
  have cb : ContinuousOn (fun p : ℝ × ℝ ↦ K.b p.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) :=
    h.cont.2.1.comp continuousOn_snd (fun p hp ↦ hp.2)
  have cmu : ContinuousOn (fun p : ℝ × ℝ ↦ K.mu p.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) :=
    h.cont.2.2.comp continuousOn_snd (fun p hp ↦ hp.2)
  have hνl0 : νl ≠ 0 := by
    have h1 : 0 < K.B.nu K.κ N := by
      unfold Background.nu
      exact mul_pos h.N_pos (Real.sqrt_pos.2 (div_pos h.kappa_pos h.Aflat_pos))
    have h2 : (0 : ℝ) < l := by exact_mod_cast hl
    exact (mul_pos h1 h2).ne'
  obtain ⟨hadvθ', hadvω'⟩ := K.advect_integral_env N h l hθ hω hhθ hhω Dθ Dω hDθ hDθc hDω hDωc
    νl rfl t ht x
  have csV0 : ContinuousOn (fun s ↦ (K.Rhat t s (hθ s (K.Phi s t x) • e 0
      + (hω s (K.Phi s t x) / νl) • e 1)) 0) (Icc K.B.tIn K.B.τ) :=
    (c0.comp_continuousOn (cR.clm_apply (cV x))).comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs ↦ ⟨hs, ht⟩)
  have csV1 : ContinuousOn (fun s ↦ (K.Rhat t s (hθ s (K.Phi s t x) • e 0
      + (hω s (K.Phi s t x) / νl) • e 1)) 1) (Icc K.B.tIn K.B.τ) :=
    (c1.comp_continuousOn (cR.clm_apply (cV x))).comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs ↦ ⟨hs, ht⟩)
  have csW0 : ContinuousOn (fun s ↦ (K.Rhat t s ((Dθ s (K.Phi s t x) (K.Phi s t (K.B.D t x))) • e 0
      + (Dω s (K.Phi s t x) (K.Phi s t (K.B.D t x)) / νl) • e 1)) 0) (Icc K.B.tIn K.B.τ) :=
    (c0.comp_continuousOn (cR.clm_apply cW)).comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs ↦ ⟨hs, ht⟩)
  have csW1 : ContinuousOn (fun s ↦ (K.Rhat t s ((Dθ s (K.Phi s t x) (K.Phi s t (K.B.D t x))) • e 0
      + (Dω s (K.Phi s t x) (K.Phi s t (K.B.D t x)) / νl) • e 1)) 1) (Icc K.B.tIn K.B.τ) :=
    (c1.comp_continuousOn (cR.clm_apply cW)).comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs ↦ ⟨hs, ht⟩)
  have hsub : uIcc K.B.tIn t ⊆ Icc K.B.tIn K.B.τ := uIcc_subset_Icc htIn ht
  have hHθ : (∫ s in K.B.tIn..t, K.envTh N l (hθ s) (hω s) s t x)
      = ∫ s in K.B.tIn..t, (K.Rhat t s (hθ s (K.Phi s t x) • e 0 + (hω s (K.Phi s t x) / νl) • e 1))
        0 := rfl
  have hHω : (∫ s in K.B.tIn..t, K.envOm N l (hθ s) (hω s) s t x)
      = νl * ∫ s in K.B.tIn..t,
        (K.Rhat t s (hθ s (K.Phi s t x) • e 0 + (hω s (K.Phi s t x) / νl) • e 1)) 1 := by
    rw [← intervalIntegral.integral_const_mul]; rfl
  constructor
  · set f : ℝ → ℝ → ℝ := fun s τ ↦ K.envTh N l (hθ s) (hω s) s τ x
    set f' : ℝ → ℝ → ℝ := fun s τ ↦
      K.B.sigma K.κ * K.a τ * (K.Rhat τ s (hθ s (K.Phi s τ x) • e 0 +
        (hω s (K.Phi s τ x) / νl) • e 1)) 1
        - (K.Rhat τ s ((Dθ s (K.Phi s τ x) (K.Phi s τ (K.B.D τ x))) • e 0
            + (Dω s (K.Phi s τ x) (K.Phi s τ (K.B.D τ x)) / νl) • e 1)) 0 with hf'_def
    have hd : ∀ s ∈ Icc K.B.tIn K.B.τ, ∀ τ ∈ Icc K.B.tIn K.B.τ,
        HasDerivWithinAt (f s) (f' s τ) (Icc K.B.tIn K.B.τ) τ := by
      intro s hs τ hτ
      have := (K.hasDerivWithinAt_env N h l (hθ s) (hω s) (hθd s hs) (hωd s hs) s hs τ hτ x).1
      rw [(hDθ s hs _).fderiv, (hDω s hs _).fderiv] at this
      exact this
    have hfc : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) :=
      c0.comp_continuousOn (cR.clm_apply (cV x))
    have hf'c : ContinuousOn (fun p : ℝ × ℝ ↦ f' p.1 p.2)
        (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) :=
      (((continuousOn_const.mul ca).mul (c1.comp_continuousOn (cR.clm_apply (cV x))))).sub
        (c0.comp_continuousOn (cR.clm_apply cW))
    have hL := hasDerivWithinAt_integral_leibniz f f' hfc hf'c hd t ht
    have hinit : f t t = hθ t x := congrFun (K.env_init N h l hl (hθ t) (hω t) t ht).1 x
    have e_int : ∫ s in K.B.tIn..t, f' s t
        = K.B.sigma K.κ * K.a t * (∫ s in K.B.tIn..t, (K.Rhat t s (hθ s (K.Phi s t x) • e 0
            + (hω s (K.Phi s t x) / νl) • e 1)) 1)
          - ∫ s in K.B.tIn..t, (K.Rhat t s ((Dθ s (K.Phi s t x) (K.Phi s t (K.B.D t x))) • e 0
            + (Dω s (K.Phi s t x) (K.Phi s t (K.B.D t x)) / νl) • e 1)) 0 := by
      simp only [hf'_def]
      rw [intervalIntegral.integral_sub ((csV1.mono hsub).intervalIntegrable.const_mul _)
        (csW0.mono hsub).intervalIntegrable, intervalIntegral.integral_const_mul]
    refine hL.congr_deriv ?_
    rw [hinit, e_int, hadvθ', hHω]
    field_simp
    ring
  · set f : ℝ → ℝ → ℝ := fun s τ ↦ K.envOm N l (hθ s) (hω s) s τ x
    set f' : ℝ → ℝ → ℝ := fun s τ ↦
      νl * (K.B.sigma K.κ * K.b τ * (K.Rhat τ s (hθ s (K.Phi s τ x) • e 0
          + (hω s (K.Phi s τ x) / νl) • e 1)) 0
          + K.mu τ * (K.Rhat τ s (hθ s (K.Phi s τ x) • e 0
          + (hω s (K.Phi s τ x) / νl) • e 1)) 1)
        - νl * (K.Rhat τ s ((Dθ s (K.Phi s τ x) (K.Phi s τ (K.B.D τ x))) • e 0
            + (Dω s (K.Phi s τ x) (K.Phi s τ (K.B.D τ x)) / νl) • e 1)) 1 with hf'_def
    have hd : ∀ s ∈ Icc K.B.tIn K.B.τ, ∀ τ ∈ Icc K.B.tIn K.B.τ,
        HasDerivWithinAt (f s) (f' s τ) (Icc K.B.tIn K.B.τ) τ := by
      intro s hs τ hτ
      have := (K.hasDerivWithinAt_env N h l (hθ s) (hω s) (hθd s hs) (hωd s hs) s hs τ hτ x).2
      rw [(hDθ s hs _).fderiv, (hDω s hs _).fderiv] at this
      exact this
    have hfc : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) :=
      (c1.comp_continuousOn (cR.clm_apply (cV x))).const_smul νl
    have hf'c : ContinuousOn (fun p : ℝ × ℝ ↦ f' p.1 p.2)
        (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) :=
      (continuousOn_const.mul
        (((continuousOn_const.mul cb).mul (c0.comp_continuousOn (cR.clm_apply (cV x)))).add
        (cmu.mul (c1.comp_continuousOn (cR.clm_apply (cV x)))))).sub
        (continuousOn_const.mul (c1.comp_continuousOn (cR.clm_apply cW)))
    have hL := hasDerivWithinAt_integral_leibniz f f' hfc hf'c hd t ht
    have hinit : f t t = hω t x := congrFun (K.env_init N h l hl (hθ t) (hω t) t ht).2 x
    have e_int : ∫ s in K.B.tIn..t, f' s t
        = νl * (K.B.sigma K.κ * K.b t * (∫ s in K.B.tIn..t, (K.Rhat t s (hθ s (K.Phi s t x) • e 0
            + (hω s (K.Phi s t x) / νl) • e 1)) 0)
            + K.mu t * ∫ s in K.B.tIn..t, (K.Rhat t s (hθ s (K.Phi s t x) • e 0
            + (hω s (K.Phi s t x) / νl) • e 1)) 1)
          - νl * ∫ s in K.B.tIn..t, (K.Rhat t s ((Dθ s (K.Phi s t x) (K.Phi s t (K.B.D t x))) • e 0
            + (Dω s (K.Phi s t x) (K.Phi s t (K.B.D t x)) / νl) • e 1)) 1 := by
      simp only [hf'_def]
      have i0 := (csV0.mono hsub).intervalIntegrable (μ := volume)
      have i1 := (csV1.mono hsub).intervalIntegrable (μ := volume)
      have iW := (csW1.mono hsub).intervalIntegrable (μ := volume)
      rw [intervalIntegral.integral_sub (((i0.const_mul _).add (i1.const_mul _)).const_mul _)
          (iW.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (i0.const_mul _) (i1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    refine hL.congr_deriv ?_
    rw [hinit, e_int, hadvω', hHθ, hHω]
    ring

/-- Each Duhamel integral times its trigonometric factor solves the forced layer equation. -/
private theorem hasDerivWithinAt_integral_env_mul_trig (K : LayerKin)
    (N : ℝ) (h : K.Hyp N) (l : ℕ) (hl : 1 ≤ l) (q : Fin 2) (hθ hω : ℝ → R2 → ℝ)
    (hhθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ hθ z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ))
    (hhω : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ hω z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ)) :
    ∀ t ∈ Icc K.B.tIn K.B.τ, ∀ x : R2,
      HasDerivWithinAt
        (fun τ ↦ (∫ s in K.B.tIn..τ, K.envTh N l (hθ s) (hω s) s τ x) *
          Real.sin (Pres2.phase K.X N l q τ x))
        (hθ t x * Real.sin (Pres2.phase K.X N l q t x) +
          K.LmodeTh N l q (fun y ↦ ∫ s in K.B.tIn..t, K.envTh N l (hθ s) (hω s) s t y)
            (fun y ↦ ∫ s in K.B.tIn..t, K.envOm N l (hθ s) (hω s) s t y) t x)
        (Icc K.B.tIn K.B.τ) t ∧
      HasDerivWithinAt
        (fun τ ↦ (∫ s in K.B.tIn..τ, K.envOm N l (hθ s) (hω s) s τ x) *
          Real.cos (Pres2.phase K.X N l q τ x))
        (hω t x * Real.cos (Pres2.phase K.X N l q t x) +
          K.LmodeOm N l q (fun y ↦ ∫ s in K.B.tIn..t, K.envTh N l (hθ s) (hω s) s t y)
            (fun y ↦ ∫ s in K.B.tIn..t, K.envOm N l (hθ s) (hω s) s t y) t x)
        (Icc K.B.tIn K.B.τ) t := by
  intro t ht x
  obtain ⟨hdθ, hdω⟩ := K.hasDerivWithinAt_integral_env N h l hl hθ hω hhθ hhω t ht x
  have hX : HasDerivWithinAt (fun τ ↦ K.X τ x)
      (-(Analysis.taylorTrunc K.M (advect (K.B.PMU K.M t) (K.X t)) x))
      (Icc K.B.tIn K.B.τ) t := Analysis.D3_2_eval_solves K.M K.M K.B.U (Icc K.B.tIn K.B.τ) K.Xt
        K.phase.solves t ht x
  have hsin : HasDerivWithinAt (fun τ ↦ Real.sin (Pres2.phase K.X N l q τ x))
      (Real.cos (Pres2.phase K.X N l q t x) *
        (N * l * -(Analysis.taylorTrunc K.M (advect (K.B.PMU K.M t) (K.X t)) x))) (Icc
          K.B.tIn K.B.τ) t :=
    ((hX.const_mul (N * l)).add_const (Analysis.slotPhase q)).sin
  have hcos : HasDerivWithinAt (fun τ ↦ Real.cos (Pres2.phase K.X N l q τ x))
      (-Real.sin (Pres2.phase K.X N l q t x) *
        (N * l * -(Analysis.taylorTrunc K.M (advect (K.B.PMU K.M t) (K.X t)) x))) (Icc
          K.B.tIn K.B.τ) t :=
    ((hX.const_mul (N * l)).add_const (Analysis.slotPhase q)).cos
  have hRX : K.RX t x = advect (K.B.PMU K.M t) (K.X t) x -
      Analysis.taylorTrunc K.M (advect (K.B.PMU K.M t) (K.X t)) x :=
    rfl
  have hXd := K.X_differentiable t
  have hI1s : advect (K.B.PMU K.M t) (fun y ↦ Real.sin (Pres2.phase K.X N l q t y)) x
      = Real.cos (Pres2.phase K.X N l q t x) * (N * l) * advect (K.B.PMU K.M t) (K.X t) x := by
    have hd : HasFDerivAt (fun y ↦ Real.sin (Pres2.phase K.X N l q t y))
        (Real.cos (Pres2.phase K.X N l q t x) • ((N * l) • fderiv ℝ (K.X t) x)) x :=
      (((hXd x).hasFDerivAt.const_mul (N * l)).add_const (Analysis.slotPhase q)).sin
    rw [advect_eq_fderiv, advect_eq_fderiv, hd.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hI1c : advect (K.B.PMU K.M t) (fun y ↦ Real.cos (Pres2.phase K.X N l q t y)) x
      = -Real.sin (Pres2.phase K.X N l q t x) * (N * l) * advect (K.B.PMU K.M t) (K.X t) x := by
    have hd : HasFDerivAt (fun y ↦ Real.cos (Pres2.phase K.X N l q t y))
        (-Real.sin (Pres2.phase K.X N l q t x) • ((N * l) • fderiv ℝ (K.X t) x)) x :=
      (((hXd x).hasFDerivAt.const_mul (N * l)).add_const (Analysis.slotPhase q)).cos
    rw [advect_eq_fderiv, advect_eq_fderiv, hd.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hDU : ∀ F : R2 → ℝ, advect (fun y ↦ K.B.D t y) F x = advect (K.B.PMU 1 t) F x := fun F ↦ by
    simp only [advect, h.PMU_one t ht x]
  refine ⟨(hdθ.mul hsin).congr_deriv ?_, (hdω.mul hcos).congr_deriv ?_⟩
  · unfold LayerKin.LmodeTh
    beta_reduce
    rw [hDU, hI1s, hRX]
    ring
  · unfold LayerKin.LmodeOm
    beta_reduce
    rw [hDU, hI1c, hRX]
    ring

/-- The envelopes of zero data vanish. -/
private theorem env_zero (K : LayerKin) (N : ℝ)
    (l : ℕ) (s τ : ℝ) :
    K.envTh N l (0 : R2 → ℝ) 0 s τ = 0 ∧ K.envOm N l (0 : R2 → ℝ) 0 s τ = 0 := by
  constructor <;> funext y <;> simp [LayerKin.envTh, LayerKin.envOm, LayerKin.solOpPair]

/-- The layer operator vanishes on zero envelopes. -/
private theorem lmode_zero (K : LayerKin) (N : ℝ)
    (l : ℕ) (q : Fin 2) (t : ℝ) (x : R2) :
    K.LmodeTh N l q (0 : R2 → ℝ) 0 t x = 0 ∧ K.LmodeOm N l q (0 : R2 → ℝ) 0 t x = 0 := by
  constructor <;> simp [LayerKin.LmodeTh, LayerKin.LmodeOm, advect, pd]

/-- The solution operator applied to a presentation solves the linearised layer equation. -/
theorem hasDerivWithinAt_realTh_solOp (K : LayerKin)
    (N : ℝ) (h : K.Hyp N) (P : Pres2) (s : ℝ) (hs : s ∈ Icc K.B.tIn K.B.τ)
    (hsm : ∀ l q, ContDiff ℝ ∞ (P.th.coef l q s) ∧ ContDiff ℝ ∞ (P.om.coef l q s))
    (h0 : ∀ q, P.th.coef 0 q s = 0 ∧ P.om.coef 0 q s = 0) :
    ∀ t ∈ Icc K.B.tIn K.B.τ, ∀ x : R2,
      HasDerivWithinAt (fun τ ↦ Pres2.realTh K.X N (K.solOp N s P) τ x)
        (∑ l ∈ Finset.range (max P.th.L P.om.L + 1), ∑ q : Fin 2,
          K.LmodeTh N l q ((K.solOp N s P).th.g l q t) ((K.solOp N s P).om.g l q t) t x)
        (Icc K.B.tIn K.B.τ) t ∧
      HasDerivWithinAt (fun τ ↦ Pres2.realOm K.X N (K.solOp N s P) τ x)
        (∑ l ∈ Finset.range (max P.th.L P.om.L + 1), ∑ q : Fin 2,
          K.LmodeOm N l q ((K.solOp N s P).th.g l q t) ((K.solOp N s P).om.g l q t) t x)
        (Icc K.B.tIn K.B.τ) t := by
  intro t ht x
  have hband : ∀ l q, (1 ≤ l →
      (HasDerivWithinAt (fun τ ↦ K.envTh N l (P.th.coef l q s) (P.om.coef l q s) s τ x *
          Real.sin (Pres2.phase K.X N l q τ x))
        (K.LmodeTh N l q ((K.solOp N s P).th.g l q t) ((K.solOp N s P).om.g l q t) t x)
          (Icc K.B.tIn K.B.τ) t ∧
      HasDerivWithinAt (fun τ ↦ K.envOm N l (P.th.coef l q s) (P.om.coef l q s) s τ x *
          Real.cos (Pres2.phase K.X N l q τ x))
        (K.LmodeOm N l q ((K.solOp N s P).th.g l q t) ((K.solOp N s P).om.g l q t) t x)
          (Icc K.B.tIn K.B.τ) t)) :=
    fun l q hl ↦ K.hasDerivWithinAt_env_mul_trig N h l hl q _ _ (hsm l q).1 (hsm l q).2 s hs t ht x
  have hzero : ∀ q,
      (HasDerivWithinAt (fun τ ↦ K.envTh N 0 (P.th.coef 0 q s) (P.om.coef 0 q s) s τ x *
          Real.sin (Pres2.phase K.X N 0 q τ x))
        (K.LmodeTh N 0 q ((K.solOp N s P).th.g 0 q t) ((K.solOp N s P).om.g 0 q t) t x)
          (Icc K.B.tIn K.B.τ) t ∧
      HasDerivWithinAt (fun τ ↦ K.envOm N 0 (P.th.coef 0 q s) (P.om.coef 0 q s) s τ x *
          Real.cos (Pres2.phase K.X N 0 q τ x))
        (K.LmodeOm N 0 q ((K.solOp N s P).th.g 0 q t) ((K.solOp N s P).om.g 0 q t) t x)
          (Icc K.B.tIn K.B.τ) t) := by
    intro q
    have e1 : (K.solOp N s P).th.g 0 q t =
        K.envTh N 0 (P.th.coef 0 q s) (P.om.coef 0 q s) s t := rfl
    have e2 : (K.solOp N s P).om.g 0 q t =
        K.envOm N 0 (P.th.coef 0 q s) (P.om.coef 0 q s) s t := rfl
    rw [e1, e2]
    simp only [(h0 q).1, (h0 q).2, (K.env_zero N 0 s _).1,
      (K.env_zero N 0 s _).2, (K.lmode_zero N 0 q t x).1,
      (K.lmode_zero N 0 q t x).2, Pi.zero_apply, zero_mul]
    exact ⟨hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _⟩
  have hall : ∀ l q,
      (HasDerivWithinAt (fun τ ↦ K.envTh N l (P.th.coef l q s) (P.om.coef l q s) s τ x *
          Real.sin (Pres2.phase K.X N l q τ x))
        (K.LmodeTh N l q ((K.solOp N s P).th.g l q t) ((K.solOp N s P).om.g l q t) t x)
          (Icc K.B.tIn K.B.τ) t ∧
      HasDerivWithinAt (fun τ ↦ K.envOm N l (P.th.coef l q s) (P.om.coef l q s) s τ x *
          Real.cos (Pres2.phase K.X N l q τ x))
        (K.LmodeOm N l q ((K.solOp N s P).th.g l q t) ((K.solOp N s P).om.g l q t) t x)
          (Icc K.B.tIn K.B.τ) t) := by
    intro l q
    rcases Nat.eq_zero_or_pos l with h0l | hpos
    · subst h0l; exact hzero q
    · exact hband l q hpos
  constructor
  · change HasDerivWithinAt (fun τ ↦ ∑ l ∈ Finset.range (max P.th.L P.om.L + 1), ∑ q : Fin 2,
        K.envTh N l (P.th.coef l q s) (P.om.coef l q s) s τ x *
          Real.sin (Pres2.phase K.X N l q τ x)) _ _ _
    exact HasDerivWithinAt.fun_sum fun l _ ↦ HasDerivWithinAt.fun_sum fun q _ ↦ (hall l q).1
  · change HasDerivWithinAt (fun τ ↦ ∑ l ∈ Finset.range (max P.th.L P.om.L + 1), ∑ q : Fin 2,
        K.envOm N l (P.th.coef l q s) (P.om.coef l q s) s τ x *
          Real.cos (Pres2.phase K.X N l q τ x)) _ _ _
    exact HasDerivWithinAt.fun_sum fun l _ ↦ HasDerivWithinAt.fun_sum fun q _ ↦ (hall l q).2

/-- The Duhamel term of a presentation solves the forced layer equation. -/
theorem hasDerivWithinAt_realTh_duhamel (K : LayerKin)
    (N : ℝ) (h : K.Hyp N) (H : Pres2)
    (hsm : ∀ l q, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.th.coef l q z.1 z.2)
      (Icc K.B.tIn K.B.τ ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.om.coef l q z.1 z.2) (Icc K.B.tIn K.B.τ ×ˢ univ))
    (h0 : ∀ q, ∀ s ∈ Icc K.B.tIn K.B.τ, H.th.coef 0 q s = 0 ∧ H.om.coef 0 q s = 0) :
    ∀ t ∈ Icc K.B.tIn K.B.τ, ∀ x : R2,
      HasDerivWithinAt (fun τ ↦ Pres2.realTh K.X N (K.duhamel N H) τ x)
        (Pres2.realTh K.X N H t x +
          ∑ l ∈ Finset.range (max H.th.L H.om.L + 1), ∑ q : Fin 2,
            K.LmodeTh N l q ((K.duhamel N H).th.g l q t) ((K.duhamel N H).om.g l q t) t x)
        (Icc K.B.tIn K.B.τ) t ∧
      HasDerivWithinAt (fun τ ↦ Pres2.realOm K.X N (K.duhamel N H) τ x)
        (Pres2.realOm K.X N H t x +
          ∑ l ∈ Finset.range (max H.th.L H.om.L + 1), ∑ q : Fin 2,
            K.LmodeOm N l q ((K.duhamel N H).th.g l q t) ((K.duhamel N H).om.g l q t) t x)
        (Icc K.B.tIn K.B.τ) t := by
  intro t ht x
  have htIn : K.B.tIn ∈ Icc K.B.tIn K.B.τ := left_mem_Icc.2 h.tIn_lt.le
  have hband : ∀ l q, 1 ≤ l →
      (HasDerivWithinAt (fun τ ↦
        (∫ s in K.B.tIn..τ, K.envTh N l (H.th.coef l q s) (H.om.coef l q s) s τ x) *
          Real.sin (Pres2.phase K.X N l q τ x))
        (H.th.coef l q t x * Real.sin (Pres2.phase K.X N l q t x) +
          K.LmodeTh N l q ((K.duhamel N H).th.g l q t) ((K.duhamel N H).om.g l q t) t x) (Icc
            K.B.tIn K.B.τ) t ∧
      HasDerivWithinAt (fun τ ↦
        (∫ s in K.B.tIn..τ, K.envOm N l (H.th.coef l q s) (H.om.coef l q s) s τ x) *
          Real.cos (Pres2.phase K.X N l q τ x))
        (H.om.coef l q t x * Real.cos (Pres2.phase K.X N l q t x) +
          K.LmodeOm N l q ((K.duhamel N H).th.g l q t) ((K.duhamel N H).om.g l q t) t x) (Icc
            K.B.tIn K.B.τ) t) :=
    fun l q hl ↦ K.hasDerivWithinAt_integral_env_mul_trig N h l hl q (H.th.coef l q) (H.om.coef l q)
      (hsm l q).1 (hsm l q).2 t ht x
  have hz : ∀ q, ∀ τ ∈ Icc K.B.tIn K.B.τ, ∀ y : R2,
      (∫ s in K.B.tIn..τ, K.envTh N 0 (H.th.coef 0 q s) (H.om.coef 0 q s) s τ y) = 0 ∧
      (∫ s in K.B.tIn..τ, K.envOm N 0 (H.th.coef 0 q s) (H.om.coef 0 q s) s τ y) = 0 := by
    intro q τ hτ y
    constructor
    · rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_, intervalIntegral.integral_zero]
      intro s hs
      have hsJ := uIcc_subset_Icc htIn hτ hs
      simp [(h0 q s hsJ).1, (h0 q s hsJ).2, (K.env_zero N 0 s τ).1]
    · rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_, intervalIntegral.integral_zero]
      intro s hs
      have hsJ := uIcc_subset_Icc htIn hτ hs
      simp [(h0 q s hsJ).1, (h0 q s hsJ).2, (K.env_zero N 0 s τ).2]
  have hzero : ∀ q,
      (HasDerivWithinAt (fun τ ↦
        (∫ s in K.B.tIn..τ, K.envTh N 0 (H.th.coef 0 q s) (H.om.coef 0 q s) s τ x) *
          Real.sin (Pres2.phase K.X N 0 q τ x))
        (H.th.coef 0 q t x * Real.sin (Pres2.phase K.X N 0 q t x) +
          K.LmodeTh N 0 q ((K.duhamel N H).th.g 0 q t) ((K.duhamel N H).om.g 0 q t) t x) (Icc
            K.B.tIn K.B.τ) t ∧
      HasDerivWithinAt (fun τ ↦
        (∫ s in K.B.tIn..τ, K.envOm N 0 (H.th.coef 0 q s) (H.om.coef 0 q s) s τ x) *
          Real.cos (Pres2.phase K.X N 0 q τ x))
        (H.om.coef 0 q t x * Real.cos (Pres2.phase K.X N 0 q t x) +
          K.LmodeOm N 0 q ((K.duhamel N H).th.g 0 q t) ((K.duhamel N H).om.g 0 q t) t x) (Icc
            K.B.tIn K.B.τ) t) := by
    intro q
    have e1 : (K.duhamel N H).th.g 0 q t = 0 := funext fun y ↦ (hz q t ht y).1
    have e2 : (K.duhamel N H).om.g 0 q t = 0 := funext fun y ↦ (hz q t ht y).2
    rw [e1, e2, (h0 q t ht).1, (h0 q t ht).2, (K.lmode_zero N 0 q t x).1,
      (K.lmode_zero N 0 q t x).2]
    simp only [Pi.zero_apply, zero_mul, add_zero]
    exact ⟨(hasDerivWithinAt_const t _ (0 : ℝ)).congr_of_mem (fun τ hτ ↦ by
      rw [(hz q τ hτ x).1, zero_mul]) ht,
      (hasDerivWithinAt_const t _ (0 : ℝ)).congr_of_mem (fun τ hτ ↦ by
        rw [(hz q τ hτ x).2, zero_mul]) ht⟩
  have hall : ∀ l q,
      (HasDerivWithinAt (fun τ ↦
        (∫ s in K.B.tIn..τ, K.envTh N l (H.th.coef l q s) (H.om.coef l q s) s τ x) *
          Real.sin (Pres2.phase K.X N l q τ x))
        (H.th.coef l q t x * Real.sin (Pres2.phase K.X N l q t x) +
          K.LmodeTh N l q ((K.duhamel N H).th.g l q t) ((K.duhamel N H).om.g l q t) t x) (Icc
            K.B.tIn K.B.τ) t ∧
      HasDerivWithinAt (fun τ ↦
        (∫ s in K.B.tIn..τ, K.envOm N l (H.th.coef l q s) (H.om.coef l q s) s τ x) *
          Real.cos (Pres2.phase K.X N l q τ x))
        (H.om.coef l q t x * Real.cos (Pres2.phase K.X N l q t x) +
          K.LmodeOm N l q ((K.duhamel N H).th.g l q t) ((K.duhamel N H).om.g l q t) t x) (Icc
            K.B.tIn K.B.τ) t) := by
    intro l q
    rcases Nat.eq_zero_or_pos l with h0l | hpos
    · subst h0l; exact hzero q
    · exact hband l q hpos
  have hcθ := (sum_coef_eq_realTh_realOm K.X N H H.om.L t x).1
  have hcω := (sum_coef_eq_realTh_realOm K.X N H H.th.L t x).2
  constructor
  · change HasDerivWithinAt (fun τ ↦ ∑ l ∈ Finset.range (max H.th.L H.om.L + 1), ∑ q : Fin 2,
        (∫ s in K.B.tIn..τ, K.envTh N l (H.th.coef l q s) (H.om.coef l q s) s τ x) *
          Real.sin (Pres2.phase K.X N l q τ x)) _ _ _
    refine (HasDerivWithinAt.fun_sum fun l _ ↦
        HasDerivWithinAt.fun_sum fun q _ ↦ (hall l q).1).congr_deriv ?_
    simp only [Finset.sum_add_distrib, hcθ]
  · change HasDerivWithinAt (fun τ ↦ ∑ l ∈ Finset.range (max H.th.L H.om.L + 1), ∑ q : Fin 2,
        (∫ s in K.B.tIn..τ, K.envOm N l (H.th.coef l q s) (H.om.coef l q s) s τ x) *
          Real.cos (Pres2.phase K.X N l q τ x)) _ _ _
    refine (HasDerivWithinAt.fun_sum fun l _ ↦
        HasDerivWithinAt.fun_sum fun q _ ↦ (hall l q).2).congr_deriv ?_
    simp only [Finset.sum_add_distrib, hcω]

end LayerKin

/-- A planar recipe as a `LayerKin` without damping. -/
abbrev RecipeKin.layerKin {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) : LayerKin :=
  ⟨B, κ, M, R.Xt, R.Phi, R.Rhat, fun t ↦
    B.sigma κ • ampGen (aCoef B R.Xt t) (bCoef R.Xt t), R.a, R.b,
    fun _ ↦ 0, R.phase, R.flow, R.prop, fun t v ↦ by
      simp only [FunLike.coe_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
          ampGen_opNorm_apply_aux,
        RecipeKin.a, RecipeKin.b, zero_mul, add_zero]
      exact ⟨by ring, by ring⟩⟩

/-- The planar layer hypotheses as `LayerKin.RecipeBounds`. -/
theorem S4Hyp.recipeBounds {κ : ℝ} {M : ℕ} {B : Background} {R : RecipeKin κ M B}
    {p : LayerParams} {K : S4Const}
    {Nprev Cg : ℝ} (hG : GaugeHyp κ p B K Nprev Cg) (hS : S4Hyp R p K) :
      R.layerKin.RecipeBounds p K Nprev Cg :=
  ⟨hG, hS.wf.tIn_lt, (continuousOn_D_hasFDerivAt_U B hS.wf).1, hS.deform, hS.propagator⟩

/-- The seed profile carried to time `t` by the label flow lives in the ball of radius `γ* ℓ`. -/
theorem LayerKin.seed_tsupport_subset_ball (K : LayerKin) (Pr : Profiles) (p : LayerParams)
    (hτ : K.B.tIn < K.B.τ) (hDc : ContinuousOn (fun t ↦ K.B.D t) (Icc K.B.tIn K.B.τ))
    (hdef : ∀ s ∈ Icc K.B.tIn K.B.τ, ∀ t ∈ Icc K.B.tIn K.B.τ, ‖K.Phi t s‖ ≤ p.gammaStar)
    {t : ℝ} (ht : t ∈ Icc K.B.tIn K.B.τ) :
    {x | K.backLabel t K.B.tIn x ∈ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y))} ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
  intro x hx
  have htIn : K.B.tIn ∈ Icc K.B.tIn K.B.τ := left_mem_Icc.2 hτ.le
  have hell : 0 < p.ell := by
    unfold LayerParams.ell LayerParams.N
    exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hγ : 0 < p.gammaStar := by
    have h1 := hdef K.B.tIn htIn K.B.tIn htIn
    rw [K.flow.init K.B.tIn htIn, ContinuousLinearMap.norm_id] at h1
    linarith
  have hy : K.Phi K.B.tIn t x ∈ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)) := hx
  have hy' : p.ell⁻¹ • K.Phi K.B.tIn t x ∈ tsupport Pr.f := by
    have hsub : tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)) ⊆
        (fun y : R2 ↦ p.ell⁻¹ • y) ⁻¹' tsupport Pr.f :=
      closure_minimal (fun y hy ↦ subset_closure (by simpa using hy))
        ((isClosed_tsupport _).preimage (continuous_const_smul _))
    exact hsub hy
  have hlt : ‖K.Phi K.B.tIn t x‖ < p.ell := by
    have h1 := Pr.hf.smooth.support_subset hy'
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hell] at h1
    rwa [inv_mul_lt_iff₀ hell, mul_one] at h1
  have hinv : K.Phi t K.B.tIn (K.Phi K.B.tIn t x) = x := by
    have h := linPropagator_inv (fun t ↦ K.B.D t) K.B.tIn K.B.τ hDc K.Phi K.flow K.B.tIn htIn t ht
    simpa using DFunLike.congr_fun h x
  rw [Metric.mem_ball, dist_zero_right, ← hinv]
  calc ‖K.Phi t K.B.tIn (K.Phi K.B.tIn t x)‖ ≤ ‖K.Phi t K.B.tIn‖ * ‖K.Phi K.B.tIn t x‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ p.gammaStar * ‖K.Phi K.B.tIn t x‖ :=
      mul_le_mul_of_nonneg_right (hdef K.B.tIn htIn t ht) (norm_nonneg _)
    _ < p.gammaStar * p.ell := mul_lt_mul_of_pos_left hlt hγ

/-- A point off the carried seed support stays off it at all nearby times. -/
theorem LayerKin.eventually_notMem_seed (K : LayerKin) (Pr : Profiles) (p : LayerParams)
    (hτ : K.B.tIn < K.B.τ)
    (hDc : ContinuousOn (fun t ↦ K.B.D t) (Icc K.B.tIn K.B.τ)) {t : ℝ}
    (ht : t ∈ Icc K.B.tIn K.B.τ) {x : R2}
    (hx : x ∉ {x | K.backLabel t K.B.tIn x ∈ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y))}) :
    ∀ᶠ s in nhdsWithin t (Icc K.B.tIn K.B.τ),
      x ∉ {x | K.backLabel s K.B.tIn x ∈ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y))} := by
  have hcont : ContinuousWithinAt (fun s ↦ K.Phi K.B.tIn s x) (Icc K.B.tIn K.B.τ) t :=
    (ContinuousLinearMap.apply ℝ R2 x).continuous.continuousAt.comp_continuousWithinAt
      (linPropagator_deriv_snd (fun t ↦ K.B.D t) K.B.tIn K.B.τ hDc K.Phi K.flow K.B.tIn
        (left_mem_Icc.2 hτ.le) t ht).continuousWithinAt
  exact hcont.preimage_mem_nhdsWithin ((isClosed_tsupport _).isOpen_compl.mem_nhds hx)

/-- The planar hypotheses `FirstOrderHyp` give the hypotheses `LayerKin.Hyp` of the shared
kinematics `R.layerKin`. -/
theorem FirstOrderHyp.toK {κ : ℝ} {M : ℕ} {B : Background} {R : RecipeKin κ M B} {N : ℝ}
    (h : FirstOrderHyp R N) :
    R.layerKin.Hyp N :=
  ⟨h.wf.tIn_lt, (continuousOn_D_hasFDerivAt_U B h.wf).1, (continuousOn_D_hasFDerivAt_U B h.wf).2,
    U_apply_zero B h.wf,
    h.kappa_pos, h.Aflat_pos, h.N_pos, h.cont.1, h.cont.2, continuousOn_const⟩

end Layer
end BoussinesqBlowup
