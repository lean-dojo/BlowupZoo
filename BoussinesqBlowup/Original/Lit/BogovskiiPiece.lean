/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.FDeriv.PartialDeriv.Support

public import BoussinesqBlowup.Original.Lit.PolarLaplace
public import BoussinesqBlowup.Lit.CalderonZygmund.Bogovskii.VariableKernel
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.PiTensorProduct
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Bogovskii's formula on one star-shaped piece

Bogovskii's operator for a smooth bump `φ`:
`bogPiece φ g x = ∫ g (x - z) w(x, z) z dz` with the weight `w(x, z) = ∫_0^∞ φ (x + t z) (1 + t) dt`
(`bogWeight`, `bogKernel`). It is the planar case of the general operator
`BoussinesqBlowup.Lit.CalderonZygmund.bogOp` (`bogPiece_eq_bogOp`), from which it inherits
smoothness, the derivative rule `∂ᵢ bogPiece φ g = bogPiece φ (∂ᵢ g) + bogPiece (∂ᵢ φ) g`
(`fderiv_bogPiece`), the divergence `div (bogPiece φ g) = (∫ φ) g - (∫ g) φ` (`div_bogPiece`), which
is `g` when `φ` has mass one and `g` has mean zero, and the `L^2` bounds. It maps `g` supported in a
domain `D`, star-shaped with respect to every point of the support of `φ`, to a field supported in
`D` (`bogPiece_tsupport`). In polar coordinates about `x` the operator is an integral over rays
(`bogPiece_eq_polar`, `bogPolarIntegrand`) against the moments `rayMoment` of `φ` along rays.

`bogPiece_sobolev` proves the gain `|bogPiece φ g|_{H^(m+1)} ≤ C |g|_{H^m}` by induction on `m`,
letting `φ` vary. The base case on first derivatives in `L^2` is `bogPiece_L2_core`, the
Calderón-Zygmund bound for `BoussinesqBlowup.Lit.CalderonZygmund.bogOp`.

## References

* M. E. Bogovskii, *Solution of the first boundary value problem for the equation of continuity of
  an incompressible medium*, Dokl. Akad. Nauk SSSR 248 (1979), no. 5, 1037–1040 (Russian),
  [Math-Net.Ru](https://www.mathnet.ru/eng/dan43056); English translation in Sov. Math. Dokl. 20
  (1979), 1094–1098. The origin of the operator.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup.Lit

open PDE

/-- The weight `∫_0^∞ φ (x + t z) (1 + t) dt` of Bogovskii's kernel. -/
@[expose] def bogWeight (φ : R2 → ℝ) (x z : R2) : ℝ := ∫ t in Ioi (0 : ℝ), φ (x + t • z) * (1 + t)

/-- Bogovskii's kernel `bogWeight φ x z • z`. -/
@[expose] def bogKernel (φ : R2 → ℝ) (x z : R2) : R2 := bogWeight φ x z • z

/-- Bogovskii's operator `x ↦ ∫ g (x - z) bogKernel φ x z dz`. -/
@[expose] def bogPiece (φ : R2 → ℝ) (g : R2 → ℝ) (x : R2) : R2 := ∫ z, g (x - z) • bogKernel φ x z

/-- `bogPiece` is the planar case `n = 2` of the general Bogovskii operator
`BoussinesqBlowup.Lit.CalderonZygmund.bogOp`. -/
private theorem bogPiece_eq_bogOp (φ g : R2 → ℝ) :
    bogPiece φ g = BoussinesqBlowup.Lit.CalderonZygmund.bogOp (n := 2) φ g := by
  funext x
  simp only [bogPiece, bogKernel, bogWeight, BoussinesqBlowup.Lit.CalderonZygmund.bogOp,
      BoussinesqBlowup.Lit.CalderonZygmund.bogKer, BoussinesqBlowup.Lit.CalderonZygmund.bogPhi,
    Nat.add_one_sub_one, pow_one]

/-- The integrand of Bogovskii's operator in polar coordinates about `x`, at angle `θ` and radius
`s`. -/
@[expose] def bogPolarIntegrand (φ g : R2 → ℝ) (x : R2) (θ s : ℝ) : R2 :=
  (g (x - s • dir θ) * (s * BoussinesqBlowup.Lit.CalderonZygmund.rayMoment φ 0 x (dir θ) +
    BoussinesqBlowup.Lit.CalderonZygmund.rayMoment φ 1 x (dir θ))) • dir θ

/-- The union of the segments from points of `K` to points of `B`. -/
def starHull (K B : Set R2) : Set R2 := {x | ∃ y ∈ K, ∃ w ∈ B, x ∈ segment ℝ y w}

/-- `D` is star-shaped with respect to every point of `B`. -/
@[expose] def StarShapedWrt (D B : Set R2) : Prop := ∀ w ∈ B, StarConvex ℝ w D

/-- The identification of the plane `R2` with `ℝ × ℝ` preserves Lebesgue measure and turns
`polarCoord.symm` into `(r, θ) ↦ r dir θ`. -/
private theorem integral_eq_polar_aux_T :
    MeasurePreserving ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) volume volume ∧
    ∀ q : ℝ × ℝ,
      ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
      (polarCoord.symm q) = q.1 • dir q.2 := by
  refine ⟨(volume_preserving_finTwoArrow ℝ).symm.trans
      (PiLp.volume_preserving_toLp (Fin 2)), fun q ↦ ?_⟩
  have hd : dir q.2 0 = Real.cos q.2 ∧ dir q.2 1 = Real.sin q.2 := by
    simp [dir, e]
  ext i
  fin_cases i
  · change (polarCoord.symm q).1 = (q.1 • dir q.2) 0
    rw [PiLp.smul_apply, smul_eq_mul, hd.1, polarCoord_symm_apply]
  · change (polarCoord.symm q).2 = (q.1 • dir q.2) 1
    rw [PiLp.smul_apply, smul_eq_mul, hd.2, polarCoord_symm_apply]

/-- The integrand of the polar change of variables is integrable on the target of `polarCoord`. -/
private theorem integral_eq_polar_aux_target {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (hf : Integrable f volume) :
    IntegrableOn (fun q : ℝ × ℝ ↦ q.1 • f (polarCoord.symm q)) polarCoord.target volume := by
  have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    polarCoord.open_target.measurableSet
    (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) polarCoord.symm.injOn f).mp
    hf.integrableOn
  refine h1.congr_fun (fun q hq ↦ ?_) polarCoord.open_target.measurableSet
  have hq1 : (0 : ℝ) < q.1 := hq.1
  simp only [det_fderivPolarCoordSymm, abs_of_pos hq1]

/-- `(s, θ) ↦ s G (s dir θ)` is integrable on `(0, ∞) × (-π, π)` for integrable `G`. -/
private theorem integral_eq_polar_aux_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : R2 → E) (hG : Integrable G volume) :
    Integrable (fun q : ℝ × ℝ ↦ q.1 • G (q.1 • dir q.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π))) := by
  obtain ⟨hT, hTpol⟩ := integral_eq_polar_aux_T
  have h1 : Integrable (fun p : ℝ × ℝ ↦
      G
      (((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) p))
      volume :=
    (hT.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hG
  have h2 := integral_eq_polar_aux_target _ h1
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← polarCoord_target]
  refine h2.congr_fun (fun q _ ↦ ?_) polarCoord.open_target.measurableSet
  simp only [hTpol]

/-- Integration in polar coordinates on the plane:
`∫ G z dz = ∫_{-π}^{π} ∫_0^∞ s G (s dir θ) ds dθ` for integrable `G`. -/
private theorem integral_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : R2 → E) (hG : Integrable G) :
    ∫ z, G z = ∫ θ in Ioo (-π) π, ∫ s in Ioi (0 : ℝ), s • G (s • dir θ) := by
  obtain ⟨hT, hTpol⟩ := integral_eq_polar_aux_T
  have h1 : ∫ z, G z = ∫ p : ℝ × ℝ,
      G
      (((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) p) :=
    (hT.integral_comp (MeasurableEquiv.measurableEmbedding _) G).symm
  have h2 :
      ∫ p : ℝ × ℝ,
      G (((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) p)
      = ∫ q in polarCoord.target,
        q.1 •
        G (((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
          (polarCoord.symm q)) :=
    (integral_comp_polarCoord_symm (fun p ↦
      G
      (((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) p))).symm
  rw [h1, h2]
  simp only [hTpol]
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm _ (integral_eq_polar_aux_pullback G hG)]

/-- A bound on the kernel by `(Mφ A + Mφ A^2)(1 + |z|⁻¹)` when `φ` is bounded by `Mφ`, vanishes
outside the disc of radius `R`, and `R + |x| ≤ A`. -/
private theorem bogKernel_norm_le_aux (φ : R2 → ℝ) (Mφ R A : ℝ) (hMφ : 0 ≤ Mφ) (hA : 0 ≤ A)
    (hb : ∀ y, |φ y| ≤ Mφ) (hR : ∀ y, R < ‖y‖ → φ y = 0) (x : R2) (hx : R + ‖x‖ ≤ A) (z : R2) :
    ‖bogKernel φ x z‖ ≤ (Mφ * A + Mφ * A ^ 2) * (1 + ‖z‖⁻¹) := by
  by_cases hz : z = 0
  · subst hz
    simp only [bogKernel, smul_zero, norm_zero, inv_zero, add_zero, mul_one]
    positivity
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hc : 0 ≤ A / ‖z‖ := div_nonneg hA hzpos.le
  have hvan : ∀ t : ℝ, A / ‖z‖ < t → φ (x + t • z) * (1 + t) = 0 := by
    intro t ht
    have htpos : 0 < t := lt_of_le_of_lt hc ht
    have h1 : A < t * ‖z‖ := (div_lt_iff₀ hzpos).mp ht
    have h2 : ‖t • z‖ ≤ ‖x + t • z‖ + ‖x‖ := by
      calc ‖t • z‖ = ‖(x + t • z) - x‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖x + t • z‖ + ‖x‖ := norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos] at h2
    have h3 : R < ‖x + t • z‖ := by linarith
    rw [hR _ h3, zero_mul]
  have heq : (∫ t in Ioi (0 : ℝ), φ (x + t • z) * (1 + t)) = ∫ t in Ioc (0 : ℝ) (A / ‖z‖),
      φ (x + t • z) * (1 + t) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      (fun t ht ↦ hvan t (by grind))
  have hK : ‖bogWeight φ x z‖ ≤ Mφ * (1 + A / ‖z‖) * (A / ‖z‖) := by
    unfold bogWeight
    rw [heq]
    have h := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ))
        (s := Ioc (0 : ℝ) (A / ‖z‖))
      (f := fun t : ℝ ↦ φ (x + t • z) * (1 + t)) (C := Mφ * (1 + A / ‖z‖)) measure_Ioc_lt_top
      (fun t ht ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (by linarith [ht.1] : (0 : ℝ) < 1 + t)]
        have := hb (x + t • z)
        have ht2 := ht.2
        have ht1 : (0 : ℝ) ≤ 1 + t := by linarith [ht.1]
        gcongr)
    rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hc] at h
    exact h
  rw [bogKernel, norm_smul]
  calc ‖bogWeight φ x z‖ * ‖z‖ ≤ Mφ * (1 + A / ‖z‖) * (A / ‖z‖) * ‖z‖ := by gcongr
    _ = Mφ * A + Mφ * A ^ 2 * ‖z‖⁻¹ := by grind
    _ ≤ (Mφ * A + Mφ * A ^ 2) * (1 + ‖z‖⁻¹) := by
        have h1 : 0 ≤ ‖z‖⁻¹ := inv_nonneg.mpr hzpos.le
        nlinarith [mul_nonneg (mul_nonneg hMφ hA) h1, mul_nonneg hMφ (sq_nonneg A)]

/-- A continuous compactly supported `φ` is bounded and vanishes outside some disc. -/
private theorem bogKernel_norm_le_aux2 (φ : R2 → ℝ) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    ∃ Mφ R : ℝ, 0 ≤ Mφ ∧ (∀ y, |φ y| ≤ Mφ) ∧ (∀ y, R < ‖y‖ → φ y = 0) := by
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hφ
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : R2)
  refine ⟨C, R, (norm_nonneg _).trans (hC 0), fun y ↦ by
    rw [← Real.norm_eq_abs]; exact hC y, fun y hy ↦ ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have := mem_closedBall_zero_iff.mp (hR hmem)
  linarith

/-- At each point `x`, Bogovskii's kernel is at most `C (1 + |z|⁻¹)`. -/
private theorem bogKernel_norm_le (φ : R2 → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (x : R2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : R2, ‖bogKernel φ x z‖ ≤ C * (1 + ‖z‖⁻¹) := by
  obtain ⟨Mφ, R, hMφ, hb, hR⟩ := bogKernel_norm_le_aux2 φ hφ hφc
  refine ⟨Mφ * (|R| + ‖x‖) + Mφ * (|R| + ‖x‖) ^ 2, by positivity, fun z ↦ ?_⟩
  exact bogKernel_norm_le_aux φ Mφ R (|R| + ‖x‖) hMφ (by positivity) hb hR x
    (by linarith [le_abs_self R]) z

/-- Bogovskii's kernel is measurable in `z`. -/
private theorem bogKernel_measurable (φ : R2 → ℝ) (hφ : Continuous φ) (x : R2) :
    AEStronglyMeasurable (fun z ↦ bogKernel φ x z) volume := by
  have hF : StronglyMeasurable (Function.uncurry fun (z : R2) (t : ℝ) ↦
      φ (x + t • z) * (1 + t)) := by
    refine Continuous.stronglyMeasurable ?_
    exact (hφ.comp (continuous_const.add (continuous_snd.smul continuous_fst))).mul
      (continuous_const.add continuous_snd)
  have hK : StronglyMeasurable (fun z : R2 ↦ ∫ t in Ioi (0 : ℝ), φ (x + t • z) * (1 + t)) :=
    hF.integral_prod_right (ν := volume.restrict (Ioi (0 : ℝ)))
  exact (hK.smul stronglyMeasurable_id).aestronglyMeasurable

/-- The integrand of Bogovskii's operator is integrable for continuous compactly supported `φ`
and `g`. -/
private theorem bogPiece_integrable (φ g : R2 → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hg : Continuous g) (hgc : HasCompactSupport g) (x : R2) :
    Integrable (fun z ↦ g (x - z) • bogKernel φ x z) := by
  obtain ⟨C, _, hC⟩ := bogKernel_norm_le φ hφ hφc x
  obtain ⟨Mg, hMg⟩ := hgc.exists_bound_of_continuous hg
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0)
  obtain ⟨Rg, hRg⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : R2)
  set R' : ℝ := ‖x‖ + |Rg| + 1
  have hgz : ∀ z : R2, z ∉ closedBall (0 : R2) R' → g (x - z) = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 : ‖x - z‖ ≤ Rg := mem_closedBall_zero_iff.mp (hRg hmem)
    have h2 : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
      calc ‖z‖ = ‖x - (x - z)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le _ _
    exact hz (mem_closedBall_zero_iff.mpr (by linarith [le_abs_self Rg]))
  have hloc : LocallyIntegrable (fun z : R2 ↦ (Mg * C) * (1 + ‖z‖⁻¹)) volume := by
    have h1 : LocallyIntegrable (fun z : R2 ↦ 1 + ‖z‖⁻¹) volume :=
      (locallyIntegrable_const 1).add biotSavart_kernel_aux3
    have h2 := h1.smul (Mg * C)
    simpa [Pi.smul_def, smul_eq_mul] using h2
  have hdom : Integrable (fun z : R2 ↦ (closedBall (0 : R2) R').indicator
      (fun z ↦ (Mg * C) * (1 + ‖z‖⁻¹)) z) volume := by
    rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
    exact hloc.integrableOn_isCompact (isCompact_closedBall 0 R')
  refine hdom.mono'
    ((hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
      (bogKernel_measurable φ hφ x))
    (ae_of_all _ (fun z ↦ ?_))
  by_cases hz : z ∈ closedBall (0 : R2) R'
  · rw [indicator_of_mem hz, norm_smul]
    calc ‖g (x - z)‖ * ‖bogKernel φ x z‖ ≤ Mg * (C * (1 + ‖z‖⁻¹)) :=
          mul_le_mul (hMg _) (hC z) (norm_nonneg _) hMg0
      _ = (Mg * C) * (1 + ‖z‖⁻¹) := by ring
  · rw [indicator_of_notMem hz]
    change ‖g (x - z) • bogKernel φ x z‖ ≤ 0
    rw [hgz z hz, zero_smul, norm_zero]

/-- The ray moments of a continuous compactly supported `φ` are finite. -/
theorem bogWeight_smul_aux_int (φ : R2 → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (x v : R2) (hv : v ≠ 0) (k : ℕ) :
    IntegrableOn (fun τ : ℝ ↦ φ (x + τ • v) * τ ^ k) (Ioi (0 : ℝ)) volume := by
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : R2)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set T : ℝ := (|R| + ‖x‖) / ‖v‖ + 1
  have hTpos : 0 < T := by positivity
  have hzero : ∀ τ : ℝ, T ≤ τ → φ (x + τ • v) = 0 := by
    intro τ hτ
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 : ‖x + τ • v‖ ≤ R := mem_closedBall_zero_iff.mp (hR hmem)
    have hτpos : 0 < τ := lt_of_lt_of_le hTpos hτ
    have h2 : ‖τ • v‖ ≤ ‖x + τ • v‖ + ‖x‖ := by
      calc ‖τ • v‖ = ‖(x + τ • v) - x‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖x + τ • v‖ + ‖x‖ := norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτpos] at h2
    have h3 : T * ‖v‖ ≤ τ * ‖v‖ := mul_le_mul_of_nonneg_right hτ hvpos.le
    have h4 : T * ‖v‖ = |R| + ‖x‖ + ‖v‖ := by grind
    linarith [le_abs_self R]
  have hcont : Continuous (fun τ : ℝ ↦ φ (x + τ • v) * τ ^ k) :=
    (hφ.comp (continuous_const.add (continuous_id.smul continuous_const))).mul (continuous_pow k)
  have h1 : IntegrableOn (fun τ : ℝ ↦ φ (x + τ • v) * τ ^ k) (Icc 0 T) volume :=
    hcont.continuousOn.integrableOn_Icc
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi (fun τ hτ ↦ ?_)
  have hTτ : T ≤ τ := by grind
  simp only [hzero τ hTτ, zero_mul]

/-- The weight along a scaled direction: `s^2 bogWeight φ x (s v) = s rayMoment 0 + rayMoment 1`
for `s > 0`. -/
private theorem bogWeight_smul (φ : R2 → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (x v : R2) (hv : v ≠ 0) (s : ℝ) (hs : 0 < s) :
    s ^ 2 * bogWeight φ x (s • v) = s * BoussinesqBlowup.Lit.CalderonZygmund.rayMoment φ 0 x v +
      BoussinesqBlowup.Lit.CalderonZygmund.rayMoment φ 1 x v := by
  have hs' : s ≠ 0 := hs.ne'
  have hI0 := bogWeight_smul_aux_int φ hφ hφc x v hv 0
  have hI1 := bogWeight_smul_aux_int φ hφ hφc x v hv 1
  have hsub : bogWeight φ x (s • v) = s⁻¹ * ∫ τ in Ioi (0 : ℝ), φ (x + τ • v) * (1 + τ / s) := by
    unfold bogWeight
    have h := integral_comp_mul_left_Ioi (fun τ : ℝ ↦ φ (x + τ • v) * (1 + τ / s)) 0 hs
    simp only [mul_zero, smul_eq_mul] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ ?_)
    show φ (x + t • (s • v)) * (1 + t) = φ (x + (s * t) • v) * (1 + s * t / s)
    rw [smul_smul, mul_comm t s, mul_div_cancel_left₀ t hs']
  have hpow : s ^ 2 * s⁻¹ = s := by rw [pow_two, mul_assoc, mul_inv_cancel₀ hs', mul_one]
  rw [hsub, ← mul_assoc, hpow]
  unfold BoussinesqBlowup.Lit.CalderonZygmund.rayMoment
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hI0.const_mul s) hI1]
  refine setIntegral_congr_fun measurableSet_Ioi (fun τ _ ↦ ?_)
  simp only [pow_zero, pow_one, mul_one]
  field_simp

/-- Bogovskii's operator in polar coordinates about `x`. -/
theorem bogPiece_eq_polar (φ g : R2 → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hg : Continuous g) (hgc : HasCompactSupport g) (x : R2) :
    bogPiece φ g x = ∫ θ in Ioo (-π) π, ∫ s in Ioi (0 : ℝ), bogPolarIntegrand φ g x θ s := by
  unfold bogPiece
  rw [integral_eq_polar _ (bogPiece_integrable φ g hφ hφc hg hgc x)]
  refine setIntegral_congr_fun measurableSet_Ioo (fun θ _ ↦ ?_)
  refine setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ ?_)
  have hs' : (0 : ℝ) < s := hs
  have hdir : dir θ ≠ 0 := by
    intro h0
    have h1 := norm_dir θ
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have key := bogWeight_smul φ hφ hφc x (dir θ) hdir s hs'
  simp only [bogPolarIntegrand, bogKernel, smul_smul]
  rw [← key]
  congr 1
  ring

/-- `dir θ` is a unit vector, and `dir` is smooth. -/
theorem dir_norm (θ : ℝ) : ‖dir θ‖ = 1 ∧ ContDiff ℝ ∞ dir :=
  ⟨norm_dir θ, (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)⟩

/-- The ray moments are jointly smooth in `(x, v)` on `v ≠ 0`. -/
theorem rayMoment_contDiffOn (k : ℕ) (φ : R2 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    ContDiffOn ℝ ∞ (fun p : R2 × R2 ↦ BoussinesqBlowup.Lit.CalderonZygmund.rayMoment φ k p.1 p.2)
      {p | p.2 ≠ 0} :=
  (BoussinesqBlowup.Lit.CalderonZygmund.contDiffOn_rayMoment (n := 2) hφ hφc k).mono fun _ hp ↦
    ⟨mem_univ _, hp⟩

/-- `x` lies on the segment from `x - z` to `x + t z` for `t > 0`. -/
private theorem bogPiece_support_subset_aux1 (x z : R2) (t : ℝ) (ht : 0 < t) :
    x ∈ segment ℝ (x - z) (x + t • z) := by
  refine ⟨t / (1 + t), 1 / (1 + t), by positivity, by positivity, ?_, ?_⟩
  · field_simp; ring
  · have h1 : (1 + t) ≠ 0 := by positivity
    have : (t / (1 + t)) • (x - z) + (1 / (1 + t)) • (x + t • z)
        = (t / (1 + t) + 1 / (1 + t)) • x + ((1 / (1 + t)) * t - t / (1 + t)) • z := by
      simp only [smul_sub, smul_add, smul_smul, add_smul, sub_smul]
      abel
    rw [this]
    have h2 : t / (1 + t) + 1 / (1 + t) = 1 := by field_simp; ring
    have h3 : (1 / (1 + t)) * t - t / (1 + t) = 0 := by field_simp; ring
    rw [h2, h3, one_smul, zero_smul, add_zero]

/-- Bogovskii's operator vanishes outside the star hull of the support of `g` with respect to the
support of `φ`. -/
private theorem bogPiece_support_subset_aux2 (φ g : R2 → ℝ) (x : R2)
    (hx : x ∉ starHull (tsupport g) (tsupport φ)) : bogPiece φ g x = 0 := by
  unfold bogPiece
  have h : ∀ z, g (x - z) • bogKernel φ x z = 0 := by
    intro z
    by_cases hg : g (x - z) = 0
    · simp [hg]
    · have hK : bogWeight φ x z = 0 := by
        unfold bogWeight
        apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
        intro t ht
        have hφ : φ (x + t • z) = 0 := by
          by_contra hne
          apply hx
          exact ⟨x - z, subset_tsupport _ (Function.mem_support.mpr hg), x + t • z,
            subset_tsupport _ (Function.mem_support.mpr hne),
            bogPiece_support_subset_aux1 x z t ht⟩
        simp [hφ]
      simp [bogKernel, hK]
  simp [h]

/-- The support of `bogPiece φ g` lies in the star hull of the supports. -/
private theorem bogPiece_support_subset (φ g : R2 → ℝ) :
    Function.support (bogPiece φ g) ⊆ starHull (tsupport g) (tsupport φ) := by
  intro x hx
  by_contra h
  exact hx (bogPiece_support_subset_aux2 φ g x h)

/-- The star hull as the image of `K × B × [0, 1]` under `(y, w, t) ↦ y + t (w - y)`. -/
private theorem starHull_isCompact_aux (K B : Set R2) :
    starHull K B = (fun q : (R2 × R2) × ℝ ↦ q.1.1 + q.2 • (q.1.2 - q.1.1)) ''
      ((K ×ˢ B) ×ˢ Icc (0 : ℝ) 1) := by
  apply Set.Subset.antisymm
  · rintro x ⟨y, hy, w, hw, hx⟩
    rw [segment_eq_image'] at hx
    obtain ⟨θ, hθ, rfl⟩ := hx
    exact ⟨((y, w), θ), ⟨⟨hy, hw⟩, hθ⟩, rfl⟩
  · rintro x ⟨⟨⟨y, w⟩, θ⟩, ⟨⟨hy, hw⟩, hθ⟩, rfl⟩
    refine ⟨y, hy, w, hw, ?_⟩
    rw [segment_eq_image']
    exact ⟨θ, hθ, rfl⟩

/-- The star hull of two compact sets is compact. -/
private theorem starHull_isCompact (K B : Set R2) (hK : IsCompact K) (hB : IsCompact B) :
    IsCompact (starHull K B) := by
  rw [starHull_isCompact_aux]
  apply IsCompact.image ((hK.prod hB).prod isCompact_Icc)
  fun_prop

/-- A domain star-shaped with respect to `B` contains the star hull of any subset with `B`. -/
private theorem starHull_subset (D K B : Set R2) (hD : StarShapedWrt D B) (hK : K ⊆ D) :
    starHull K B ⊆ D := by
  rintro x ⟨y, hy, w, hw, hx⟩
  have h := (hD w hw).segment_subset (hK hy)
  rw [segment_symm] at hx
  exact h hx

/-- Bogovskii's operator keeps supports: for `g` supported in `D`, star-shaped with respect to the
support of `φ`, the field `bogPiece φ g` has compact support inside `D`. -/
theorem bogPiece_tsupport (φ g : R2 → ℝ) (hφc : HasCompactSupport φ) (hgc : HasCompactSupport g)
    (D : Set R2) (hD : StarShapedWrt D (tsupport φ)) (hgD : tsupport g ⊆ D) :
    HasCompactSupport (bogPiece φ g) ∧ tsupport (bogPiece φ g) ⊆ D := by
  have hH : IsCompact (starHull (tsupport g) (tsupport φ)) := starHull_isCompact _ _ hgc hφc
  have hsub : tsupport (bogPiece φ g) ⊆ starHull (tsupport g) (tsupport φ) :=
    closure_minimal (bogPiece_support_subset φ g) hH.isClosed
  exact ⟨IsCompact.of_isClosed_subset hH (isClosed_tsupport _) hsub,
    hsub.trans (starHull_subset D _ _ hD hgD)⟩

/-- The polar integrand is jointly smooth in `(x, θ, s)`. -/
theorem bogPolarIntegrand_contDiff (φ g : R2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun q : (R2 × ℝ) × ℝ ↦ bogPolarIntegrand φ g q.1.1 q.1.2 q.2) := by
  have hdir : ContDiff ℝ ∞ dir := (dir_norm 0).2
  have hθ : ContDiff ℝ ∞ (fun q : (R2 × ℝ) × ℝ ↦ dir q.1.2) :=
    hdir.comp (contDiff_snd.comp contDiff_fst)
  have hx : ContDiff ℝ ∞ (fun q : (R2 × ℝ) × ℝ ↦ q.1.1) := contDiff_fst.comp contDiff_fst
  have hs : ContDiff ℝ ∞ (fun q : (R2 × ℝ) × ℝ ↦ q.2) := contDiff_snd
  have hg' : ContDiff ℝ ∞ (fun q : (R2 × ℝ) × ℝ ↦ g (q.1.1 - q.2 • dir q.1.2)) :=
    hg.comp (hx.sub (hs.smul hθ))
  have hray : ∀ k : ℕ, ContDiff ℝ ∞ (fun q : (R2 × ℝ) × ℝ ↦
      BoussinesqBlowup.Lit.CalderonZygmund.rayMoment φ k q.1.1 (dir q.1.2)) := by
    intro k
    have h := rayMoment_contDiffOn k φ hφ hφc
    refine h.comp_contDiff (hx.prodMk hθ) (fun q ↦ ?_)
    simp only [mem_ofPred_eq]
    intro h0
    have h1 := (dir_norm q.1.2).1
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  unfold bogPolarIntegrand
  exact (hg'.mul ((hs.mul (hray 0)).add (hray 1))).smul hθ

/-- The polar integrand vanishes for `|s| > R + M` when `g` vanishes outside the disc of radius `R`
and `|x| < M`. -/
theorem bogPolarIntegrand_support (φ g : R2 → ℝ) (R M : ℝ) (hgR : ∀ y, R < ‖y‖ → g y = 0)
    (x : R2) (hx : ‖x‖ < M) (θ s : ℝ) (hs : R + M < |s|) :
    bogPolarIntegrand φ g x θ s = 0 := by
  have hdir := (dir_norm θ).1
  have hn : R < ‖x - s • dir θ‖ := by
    have h1 : ‖s • dir θ‖ = |s| := by rw [norm_smul, hdir, mul_one, Real.norm_eq_abs]
    have h2 : ‖s • dir θ‖ ≤ ‖x‖ + ‖x - s • dir θ‖ := by
      have := norm_sub_le x (x - s • dir θ)
      rwa [sub_sub_cancel] at this
    linarith
  unfold bogPolarIntegrand
  rw [hgR _ hn, zero_mul, zero_smul]

/-- Bogovskii's operator maps smooth compactly supported data to smooth fields. -/
theorem bogPiece_contDiff (φ g : R2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ContDiff ℝ ∞ (bogPiece φ g) := by
  rw [bogPiece_eq_bogOp]
  exact BoussinesqBlowup.Lit.CalderonZygmund.contDiff_bogOp hφ hφc hg hgc

/-- Bogovskii's operator is linear in `g`. -/
theorem bogPiece_linear (φ : R2 → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (g h : R2 → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) (hh : Continuous h)
    (hhc : HasCompactSupport h) (a b : ℝ) :
    bogPiece φ (a • g + b • h) = a • bogPiece φ g + b • bogPiece φ h := by
  funext x
  have Ig : Integrable (fun z ↦ a • (g (x - z) • bogKernel φ x z)) :=
    (bogPiece_integrable φ g hφ hφc hg hgc x).smul a
  have Ih : Integrable (fun z ↦ b • (h (x - z) • bogKernel φ x z)) :=
    (bogPiece_integrable φ h hφ hφc hh hhc x).smul b
  simp only [Pi.add_apply, Pi.smul_apply, bogPiece, smul_eq_mul]
  have hpt : (fun z ↦ (a * g (x - z) + b * h (x - z)) • bogKernel φ x z) =
      fun z ↦ a • (g (x - z) • bogKernel φ x z) + b • (h (x - z) • bogKernel φ x z) := by
    funext z
    rw [add_smul, mul_smul, mul_smul]
  rw [hpt, integral_add Ig Ih, integral_smul, integral_smul]

/-- Derivatives commute with Bogovskii's operator up to a change of weight:
`D (bogPiece φ g) x (eᵢ) = bogPiece φ (∂ᵢ g) x + bogPiece (∂ᵢ φ) g x`. -/
private theorem fderiv_bogPiece (φ g : R2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (i : Fin 2) (x : R2) :
    fderiv ℝ (bogPiece φ g) x (e i) = bogPiece φ (pd i g) x + bogPiece (pd i φ) g x := by
  rw [bogPiece_eq_bogOp, bogPiece_eq_bogOp, bogPiece_eq_bogOp,
    BoussinesqBlowup.Lit.CalderonZygmund.fderiv_bogOp_apply hφ hφc (hg.of_le (by simp)) hgc]
  exact add_comm _ _

/-- The divergence of Bogovskii's field: `div (bogPiece φ g) x = (∫ φ) g x - (∫ g) φ x`. -/
theorem div_bogPiece (φ g : R2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (x : R2) :
    div2 (bogPiece φ g) x = (∫ y, φ y) * g x - (∫ y, g y) * φ x := by
  have hd : DifferentiableAt ℝ (bogPiece φ g) x :=
    ((bogPiece_contDiff φ g hφ hφc hg hgc).differentiable (by simp)).differentiableAt
  have hc : ∀ j : Fin 2, pd j (fun y ↦ bogPiece φ g y j) x = fderiv ℝ (bogPiece φ g) x (e j) j := by
    intro j
    change fderiv ℝ ((EuclideanSpace.proj j : R2 →L[ℝ] ℝ) ∘ bogPiece φ g) x (e j) = _
    rw [fderiv_comp x (EuclideanSpace.proj j : R2 →L[ℝ] ℝ).differentiableAt hd,
      ContinuousLinearMap.fderiv]
    rfl
  rw [div2, hc, hc, ← BoussinesqBlowup.Lit.CalderonZygmund.divE_bogOp hφ hφc hg hgc x,
      BoussinesqBlowup.Lit.CalderonZygmund.divE, Fin.sum_univ_two,
    bogPiece_eq_bogOp]
  rfl

/-- The `L^2` bound on first derivatives: `|D bogPiece φ g|_{L^2} ≤ C |g|_{L^2}` for smooth `g`
supported in a fixed closed disc, from the Calderón-Zygmund bound for
`BoussinesqBlowup.Lit.CalderonZygmund.bogOp`. -/
private theorem bogPiece_L2_core (φ : R2 → ℝ) (y₀ : R2) (ρ : ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ ball y₀ ρ) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ g : R2 → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ closedBall 0 R →
      eLpNorm (fun x ↦ fderiv ℝ (bogPiece φ g) x) 2 volume ≤ C * eLpNorm g 2 volume := by
  have hφc : HasCompactSupport φ := IsCompact.of_isClosed_subset (isCompact_closedBall y₀ ρ)
    (isClosed_tsupport φ) (hφs.trans ball_subset_closedBall)
  obtain ⟨C, hC0, hC⟩ := BoussinesqBlowup.Lit.CalderonZygmund.eLpNorm_fderiv_bogOp_le (n := 2) hφ
      hφc R 2 one_lt_two
  refine ⟨⟨C, hC0⟩, fun g hg hgR ↦ ?_⟩
  have hgc : HasCompactSupport g :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 R) (isClosed_tsupport g) hgR
  have h := hC g ⟨hg, hgc⟩ hgR
  rw [← bogPiece_eq_bogOp φ g, ENNReal.ofReal_ofNat, ENNReal.ofReal_eq_coe_nnreal hC0] at h
  exact h

/-- The `L^2` bound `|bogPiece φ g|_{L^2} ≤ C |g|_{L^2}` for smooth `g` supported in a fixed closed
disc. -/
private theorem bogPiece_L2_zero (φ : R2 → ℝ) (y₀ : R2) (ρ : ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ ball y₀ ρ) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ g : R2 → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ closedBall 0 R →
      eLpNorm (bogPiece φ g) 2 volume ≤ C * eLpNorm g 2 volume := by
  have hφc : HasCompactSupport φ := IsCompact.of_isClosed_subset (isCompact_closedBall y₀ ρ)
    (isClosed_tsupport φ) (hφs.trans ball_subset_closedBall)
  obtain ⟨C, hC0, hC⟩ := BoussinesqBlowup.Lit.CalderonZygmund.eLpNorm_bogOp_le (n := 2) hφ
      hφc R 2 one_le_two
  refine ⟨⟨C, hC0⟩, fun g hg hgR ↦ ?_⟩
  have hgc : HasCompactSupport g :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 R) (isClosed_tsupport g) hgR
  have h := hC g ⟨hg, hgc⟩ hgR
  rw [← bogPiece_eq_bogOp φ g, ENNReal.ofReal_eq_coe_nnreal hC0] at h
  exact h

/-- The Sobolev seminorms of order zero and one are the `L^2` norms of `f` and `D f`. -/
theorem sobolevSeminorm_zero_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : R2 → F) :
    sobolevSeminorm 0 f = eLpNorm f 2 volume ∧
    sobolevSeminorm 1 f = eLpNorm (fun x ↦ fderiv ℝ f x) 2 volume := by
  unfold sobolevSeminorm
  exact ⟨BoussinesqBlowup.Lit.CalderonZygmund.bogOp_sobolev_bound_aux0 (n := 2) f 2,
    BoussinesqBlowup.Lit.CalderonZygmund.bogOp_sobolev_bound_aux1 (n := 2) f 2⟩

/-- Sobolev seminorms and norms are monotone in the order. -/
theorem sobolevNorm_mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : R2 → F)
    (j k : ℕ) (hjk : j ≤ k) :
    sobolevSeminorm j f ≤ sobolevNorm k f ∧ sobolevNorm j f ≤ sobolevNorm k f := by
  unfold sobolevNorm
  refine ⟨?_, ?_⟩
  · exact Finset.single_le_sum (f := fun i ↦ sobolevSeminorm i f) (fun _ _ ↦ bot_le)
      (Finset.mem_range.mpr (by omega))
  · exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

/-- The `H^k` norm is subadditive and homogeneous on smooth functions. -/
theorem sobolevNorm_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ)
    (f g : R2 → F) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (c : ℝ) :
    sobolevNorm k (f + g) ≤ sobolevNorm k f + sobolevNorm k g ∧
    sobolevNorm k (c • f) = ‖c‖ₑ * sobolevNorm k f := by
  unfold sobolevNorm sobolevSeminorm
  refine ⟨?_, ?_⟩
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hfj : ContDiff ℝ j f := hf.of_le (by exact_mod_cast le_top)
    have hgj : ContDiff ℝ j g := hg.of_le (by exact_mod_cast le_top)
    rw [iteratedFDeriv_add hfj hgj]
    exact eLpNorm_add_le (by norm_num)
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfj : ContDiff ℝ j f := hf.of_le (by exact_mod_cast le_top)
    have heq : iteratedFDeriv ℝ j (c • f) = c • iteratedFDeriv ℝ j f := by
      funext x
      exact iteratedFDeriv_const_smul_apply hfj.contDiffAt
    rw [heq, eLpNorm_const_smul]

/-- The `H^k` norm of a finite sum of smooth functions is at most the sum of the norms. -/
theorem sobolevNorm_sum_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ)
    (I : Finset ℕ) (f : ℕ → R2 → F) (hf : ∀ i ∈ I, ContDiff ℝ ∞ (f i)) :
    sobolevNorm k (fun x ↦ ∑ i ∈ I, f i x) ≤ ∑ i ∈ I, sobolevNorm k (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp [sobolevNorm, sobolevSeminorm]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hs : ContDiff ℝ ∞ (fun x ↦ ∑ i ∈ s, f i x) :=
      ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha' : ContDiff ℝ ∞ (f a) := hf a (Finset.mem_insert_self a s)
    have h1 := (sobolevNorm_add_smul k (f a) (fun x ↦ ∑ i ∈ s, f i x) ha' hs 0).1
    have heq : (fun x ↦ f a x + ∑ i ∈ s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := rfl
    rw [heq]
    exact h1.trans (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- The map `c ↦ proj i ⊗ c` has operator norm at most one. -/
private theorem sobolevSeminorm_succ_le_aux1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 2) : ‖ContinuousLinearMap.smulRightL ℝ R2 F (EuclideanSpace.proj i)‖ ≤ 1 := by
  have hp : ‖(EuclideanSpace.proj i : StrongDual ℝ R2)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    exact le_of_eq_of_le (Real.norm_eq_abs _) (abs_apply_le_norm v i)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  calc ‖ContinuousLinearMap.smulRightL ℝ R2 F (EuclideanSpace.proj i) w‖
      = ‖(EuclideanSpace.proj i : StrongDual ℝ R2).smulRight w‖ := rfl
    _ = ‖(EuclideanSpace.proj i : StrongDual ℝ R2)‖ * ‖w‖ :=
        ContinuousLinearMap.norm_smulRight_apply _ _
    _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg w)

/-- A derivative rebuilt from its values on the basis vectors. -/
private theorem sobolevSeminorm_succ_le_aux2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : R2 → F) (x : R2) :
    fderiv ℝ f x = ∑ i : Fin 2,
      ContinuousLinearMap.smulRightL ℝ R2 F (EuclideanSpace.proj i) (fderiv ℝ f x (e i)) := by
  ext v
  rw [sum_apply]
  simp only [ContinuousLinearMap.smulRightL_apply_apply]
  conv_lhs => rw [iteratedFDeriv_iterPartial_aux4 v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, ContinuousLinearMap.smulRight_apply]
  rfl

/-- The seminorm of order `m + 1` is at most the sum over `i` of the seminorms of order `m` of
`x ↦ D f x (eᵢ)`. -/
private theorem sobolevSeminorm_succ_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
   
    (m : ℕ) (f : R2 → F) (hf : ContDiff ℝ ∞ f) :
    sobolevSeminorm (m + 1) f ≤ ∑ i : Fin 2, sobolevSeminorm m (fun x ↦ fderiv ℝ f x (e i)) := by
  unfold sobolevSeminorm
  set L : Fin 2 → F →L[ℝ] (R2 →L[ℝ] F) :=
    fun i ↦ ContinuousLinearMap.smulRightL ℝ R2 F (EuclideanSpace.proj i)
  set g : Fin 2 → R2 → F := fun i x ↦ fderiv ℝ f x (e i)
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  have hgi : ∀ i, ContDiff ℝ ∞ (g i) := fun i ↦ hfd.clm_apply contDiff_const
  have hLg : ∀ i, ContDiff ℝ ∞ (fun x ↦ L i (g i x)) := fun i ↦ (L i).contDiff.comp (hgi i)
  have hfd_eq : fderiv ℝ f = fun x ↦ ∑ i : Fin 2, L i (g i x) := by
    funext x
    exact sobolevSeminorm_succ_le_aux2 f x
  have hpt : ∀ x, ‖iteratedFDeriv ℝ (m + 1) f x‖ ≤ ∑ i : Fin 2, ‖iteratedFDeriv ℝ m (g i) x‖ := by
    intro x
    rw [← norm_iteratedFDeriv_fderiv, hfd_eq,
      iteratedFDeriv_sum (f := fun i x ↦ L i (g i x))
        (fun i _ ↦ (hLg i).of_le (by exact_mod_cast le_top)),
      Finset.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    calc ‖iteratedFDeriv ℝ m (fun x ↦ L i (g i x)) x‖ ≤ ‖L i‖ * ‖iteratedFDeriv ℝ m (g i) x‖ :=
          (L i).norm_iteratedFDeriv_comp_left (hgi i).contDiffAt (by exact_mod_cast le_top)
      _ ≤ 1 * ‖iteratedFDeriv ℝ m (g i) x‖ :=
          mul_le_mul_of_nonneg_right (sobolevSeminorm_succ_le_aux1 i) (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ m (g i) x‖ := one_mul _
  have hmeas : ∀ i, AEStronglyMeasurable (iteratedFDeriv ℝ m (g i)) volume :=
    fun i ↦
      ((hgi i).continuous_iteratedFDeriv (m := m) (by exact_mod_cast le_top)).aestronglyMeasurable
  have hfm : AEStronglyMeasurable (iteratedFDeriv ℝ (m + 1) f) volume :=
    (hf.continuous_iteratedFDeriv (m := m + 1) (by exact_mod_cast le_top)).aestronglyMeasurable
  calc eLpNorm (iteratedFDeriv ℝ (m + 1) f) 2 volume
      ≤ eLpNorm (fun x ↦ ∑ i : Fin 2, ‖iteratedFDeriv ℝ m (g i) x‖) 2 volume :=
        eLpNorm_mono_real hfm hpt
    _ = eLpNorm (∑ i : Fin 2, fun x ↦ ‖iteratedFDeriv ℝ m (g i) x‖) 2 volume := by rfl
    _ ≤ ∑ i : Fin 2, eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ m (g i) x‖) 2 volume :=
        eLpNorm_sum_le one_le_two
    _ = ∑ i : Fin 2, eLpNorm (iteratedFDeriv ℝ m (g i)) 2 volume :=
        Finset.sum_congr rfl fun i _ ↦ eLpNorm_norm _ (hmeas i)

/-- The seminorm of order `m` of `x ↦ D f x (eᵢ)` is at most the seminorm of order `m + 1` of `f`.
-/
private theorem sobolevSeminorm_pd_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (f : R2 → F) (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    sobolevSeminorm m (fun x ↦ fderiv ℝ f x (e i)) ≤ sobolevSeminorm (m + 1) f := by
  unfold sobolevSeminorm
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  refine eLpNorm_mono (((hfd.clm_apply contDiff_const).continuous_iteratedFDeriv (m := m)
    (by exact_mod_cast le_top)).aestronglyMeasurable) fun x ↦ ?_
  have h1 : ‖iteratedFDeriv ℝ m (fun y : R2 ↦ (fderiv ℝ f y) (e i)) x‖
      ≤ ‖e i‖ * ‖iteratedFDeriv ℝ m (fderiv ℝ f) x‖ :=
    norm_iteratedFDeriv_clm_apply_const hfd.contDiffAt (by exact_mod_cast le_top)
  have he : ‖e i‖ = 1 := by simp [e]
  rw [he, one_mul, norm_iteratedFDeriv_fderiv] at h1
  exact h1

/-- A partial derivative of a smooth bump supported in `S` is smooth, supported in `S`, and
compactly supported when the bump is. -/
private theorem pd_bump (φ : R2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (S : Set R2) (hφs : tsupport φ ⊆ S)
    (i : Fin 2) :
    ContDiff ℝ ∞ (pd i φ) ∧ tsupport (pd i φ) ⊆ S ∧
    (HasCompactSupport φ → HasCompactSupport (pd i φ)) := by
  exact ⟨(contDiff_top_partialDeriv (i := i) hφ),
      (PDE.tsupport_partialDeriv_subset (f := φ) i).trans hφs,
    fun hc ↦ (HasCompactSupport.partialDeriv hc i)⟩

/-- `|∂ᵢ g|_{H^m} ≤ |g|_{H^(m+1)}` for smooth `g`. -/
private theorem bogPiece_sobolev_aux2 (m : ℕ) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (i : Fin 2) :
    sobolevNorm m (pd i g) ≤ sobolevNorm (m + 1) g := by
  have hpd : pd i g = fun x ↦ fderiv ℝ g x (e i) := rfl
  unfold sobolevNorm
  rw [Finset.sum_range_succ' _ (m + 1)]
  calc ∑ j ∈ Finset.range (m + 1), sobolevSeminorm j (pd i g)
      ≤ ∑ j ∈ Finset.range (m + 1), sobolevSeminorm (j + 1) g := by
        apply Finset.sum_le_sum
        intro j _
        rw [hpd]
        exact sobolevSeminorm_pd_le j g hg i
    _ ≤ _ := le_self_add

/-- The base case of `bogPiece_sobolev`: `|bogPiece φ g|_{H^1} ≤ C |g|_{L^2}`. -/
private theorem bogPiece_sobolev_aux3 (y₀ : R2) (ρ : ℝ) (R : ℝ) (φ : R2 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ ball y₀ ρ) :
    ∃ C : ℝ≥0, ∀ g : R2 → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ closedBall 0 R →
      sobolevNorm (0 + 1) (bogPiece φ g) ≤ C * sobolevNorm 0 g := by
  obtain ⟨C1, hC1⟩ := bogPiece_L2_core φ y₀ ρ hφ hφs R
  obtain ⟨C0, hC0⟩ := bogPiece_L2_zero φ y₀ ρ hφ hφs R
  refine ⟨C0 + C1, fun g hg hgR ↦ ?_⟩
  unfold sobolevNorm
  rw [zero_add, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one,
    (sobolevSeminorm_zero_one (bogPiece φ g)).1, (sobolevSeminorm_zero_one (bogPiece φ g)).2,
    (sobolevSeminorm_zero_one g).1, ENNReal.coe_add, add_mul]
  exact add_le_add (hC0 g hg hgR) (hC1 g hg hgR)

/-- The induction step of `bogPiece_sobolev`: the gain for order `m` and every bump gives the gain
for order `m + 1`, through `fderiv_bogPiece`. -/
private theorem bogPiece_sobolev_aux4 (y₀ : R2) (ρ : ℝ) (R : ℝ) (m : ℕ)
    (IH : ∀ ψ : R2 → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball y₀ ρ → ∃ C : ℝ≥0, ∀ g : R2 → ℝ,
      ContDiff ℝ ∞ g → tsupport g ⊆ closedBall 0 R →
        sobolevNorm (m + 1) (bogPiece ψ g) ≤ C * sobolevNorm m g)
    (φ : R2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ ball y₀ ρ) :
    ∃ C : ℝ≥0, ∀ g : R2 → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ closedBall 0 R →
      sobolevNorm (m + 1 + 1) (bogPiece φ g) ≤ C * sobolevNorm (m + 1) g := by
  obtain ⟨Cφ, hCφ⟩ := IH φ hφ hφs
  have hpdφ : ∀ i, ContDiff ℝ ∞ (pd i φ) ∧ tsupport (pd i φ) ⊆ ball y₀ ρ := fun i ↦
    ⟨(pd_bump φ hφ _ hφs i).1, (pd_bump φ hφ _ hφs i).2.1⟩
  obtain ⟨D0, hD0⟩ := IH (pd 0 φ) (hpdφ 0).1 (hpdφ 0).2
  obtain ⟨D1, hD1⟩ := IH (pd 1 φ) (hpdφ 1).1 (hpdφ 1).2
  refine ⟨Cφ + (Cφ + D0) + (Cφ + D1), fun g hg hgR ↦ ?_⟩
  have hgc : HasCompactSupport g :=
    (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport g) hgR
  have hφc : HasCompactSupport φ := IsCompact.of_isClosed_subset (isCompact_closedBall y₀ ρ)
    (isClosed_tsupport φ) (hφs.trans ball_subset_closedBall)
  have hpdφc : ∀ i, HasCompactSupport (pd i φ) := fun i ↦ (pd_bump φ hφ _ hφs i).2.2 hφc
  have hB : ContDiff ℝ ∞ (bogPiece φ g) := bogPiece_contDiff φ g hφ hφc hg hgc
  have hpdg : ∀ i, ContDiff ℝ ∞ (pd i g) ∧ tsupport (pd i g) ⊆ closedBall 0 R ∧
      HasCompactSupport (pd i g) := fun i ↦
    ⟨(pd_bump g hg _ hgR i).1, (pd_bump g hg _ hgR i).2.1, (pd_bump g hg _ hgR i).2.2 hgc⟩
  have hmono : sobolevNorm m g ≤ sobolevNorm (m + 1) g :=
    (sobolevNorm_mono g m (m + 1) (by omega)).2
  have hsplit : sobolevNorm (m + 1 + 1) (bogPiece φ g)
      = sobolevNorm (m + 1) (bogPiece φ g) + sobolevSeminorm (m + 1 + 1) (bogPiece φ g) := by
    unfold sobolevNorm
    rw [Finset.sum_range_succ]
  have hder : ∀ i, (fun x ↦ fderiv ℝ (bogPiece φ g) x (e i))
      = bogPiece φ (pd i g) + bogPiece (pd i φ) g := by
    intro i
    funext x
    rw [fderiv_bogPiece φ g hφ hφc hg hgc i x]
    rfl
  have htop : sobolevSeminorm (m + 1 + 1) (bogPiece φ g) ≤ ∑ i : Fin 2,
      (sobolevNorm (m + 1) (bogPiece φ (pd i g)) + sobolevNorm (m + 1) (bogPiece (pd i φ) g)) := by
    calc sobolevSeminorm (m + 1 + 1) (bogPiece φ g)
        ≤ ∑ i : Fin 2, sobolevSeminorm (m + 1) (fun x ↦ fderiv ℝ (bogPiece φ g) x (e i)) :=
          sobolevSeminorm_succ_le (m + 1) _ hB
      _ ≤ ∑ i : Fin 2, sobolevNorm (m + 1) (fun x ↦ fderiv ℝ (bogPiece φ g) x (e i)) :=
          Finset.sum_le_sum fun i _ ↦ (sobolevNorm_mono _ (m + 1) (m + 1) le_rfl).1
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
          rw [hder i]
          exact (sobolevNorm_add_smul (m + 1) _ _
            (bogPiece_contDiff φ (pd i g) hφ hφc (hpdg i).1 (hpdg i).2.2)
            (bogPiece_contDiff (pd i φ) g (hpdφ i).1 (hpdφc i) hg hgc) 0).1
  have hb1 : ∀ i, sobolevNorm (m + 1) (bogPiece φ (pd i g)) ≤ Cφ * sobolevNorm (m + 1) g := fun i ↦
    (hCφ (pd i g) (hpdg i).1 (hpdg i).2.1).trans
      (mul_le_mul_right (bogPiece_sobolev_aux2 m g hg i) _)
  have hb20 : sobolevNorm (m + 1) (bogPiece (pd 0 φ) g) ≤ D0 * sobolevNorm (m + 1) g :=
    (hD0 g hg hgR).trans (mul_le_mul_right hmono _)
  have hb21 : sobolevNorm (m + 1) (bogPiece (pd 1 φ) g) ≤ D1 * sobolevNorm (m + 1) g :=
    (hD1 g hg hgR).trans (mul_le_mul_right hmono _)
  have hb0 : sobolevNorm (m + 1) (bogPiece φ g) ≤ Cφ * sobolevNorm (m + 1) g :=
    (hCφ g hg hgR).trans (mul_le_mul_right hmono _)
  rw [hsplit]
  calc sobolevNorm (m + 1) (bogPiece φ g) + sobolevSeminorm (m + 1 + 1) (bogPiece φ g)
      ≤ Cφ * sobolevNorm (m + 1) g + ((Cφ * sobolevNorm (m + 1) g + D0 * sobolevNorm (m + 1) g)
          + (Cφ * sobolevNorm (m + 1) g + D1 * sobolevNorm (m + 1) g)) := by
        refine add_le_add hb0 (htop.trans ?_)
        rw [Fin.sum_univ_two]
        exact add_le_add (add_le_add (hb1 0) hb20) (add_le_add (hb1 1) hb21)
    _ = ((Cφ + (Cφ + D0) + (Cφ + D1) : ℝ≥0) : ℝ≥0∞) * sobolevNorm (m + 1) g := by cas

/-- The Sobolev gain of Bogovskii's operator: for a smooth bump `φ` supported in a disc,
`|bogPiece φ g|_{H^(m+1)} ≤ C |g|_{H^m}` for smooth `g` supported in a fixed closed disc. -/
theorem bogPiece_sobolev (φ : R2 → ℝ) (y₀ : R2) (ρ : ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ ball y₀ ρ) (R : ℝ) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ g : R2 → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ closedBall 0 R →
      sobolevNorm (m + 1) (bogPiece φ g) ≤ C * sobolevNorm m g := by
  induction m generalizing φ with
  | zero => exact bogPiece_sobolev_aux3 y₀ ρ R φ hφ hφs
  | succ m ih => exact bogPiece_sobolev_aux4 y₀ ρ R m (fun ψ hψ hψs ↦ ih ψ hψ hψs) φ hφ hφs

end BoussinesqBlowup.Lit
