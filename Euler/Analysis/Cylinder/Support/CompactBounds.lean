/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Translation.Compact
public import Euler.Analysis.Parameters.Sobolev.Algebra.Coefficient

/-!
# Mixed L² derivative bounds for compact smooth cylinder data

A compactly supported smooth field bounded by `C` has L² norm at most `C μ(K)^{1/2}`, where `K`
contains its support. Derivatives keep the support, so the same factor bounds every mixed
translation derivative. The conversion to fixed-Hq word sums happens once, on the initial datum,
before any same-radius inverse estimate.

## Main definitions

* `supportMass`: the L² norm `μ(K)^{1/2}` of the indicator of a compact set `K`

## Main results

* `CompactField.derivative_support`: derivatives of a compact field stay inside its support
* `CompactField.translation_gevrey`: Gevrey pointwise bounds give Gevrey bounds on the translation
  orbit
* `CompactField.translation_block_bound`: Gevrey pointwise bounds give same-radius mixed-word
  estimates

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderCompact

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.MetricTransport Euler.LiftedWeakDerivative
  Euler.LpDerivative Euler.ParameterWordGevrey Euler.Gevrey
open scoped ContDiff

universe u

variable (P : ℝ) [Fact (0 < P)]

/-- The L² norm `μ(K)^{1/2}` of the indicator of a compact set `K`. -/
@[expose] def supportMass (K : Set (LiftDomain P)) (hK : IsCompact K) : ℝ :=
  ‖(indicatorConstLp 2 hK.isClosed.measurableSet hK.measure_ne_top (1 : ℝ) :
    Lp ℝ 2 (liftMeasure P))‖

namespace CompactField

variable {P} {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [Fact (0 < P)] in
/-- Derivatives of a compact field stay inside its support. -/
private theorem derivative_support (A : CompactField P V) :
    tsupport A.derivative.field ⊆ tsupport A.field := by
  apply closure_minimal _ (isClosed_tsupport A.field)
  intro x hx
  by_contra hn
  exact hx (fieldFDeriv_zero_outside P A.field x hn)

/-- A field bounded by `C` and supported in `K` has L² norm at most `C μ(K)^{1/2}`. -/
private theorem toLp_norm_le (A : CompactField P V) (K : Set (LiftDomain P)) (hK : IsCompact K)
    (hs : tsupport A.field ⊆ K) (C : ℝ) (hb : ∀ x, ‖A.field x‖ ≤ C) :
    ‖A.toLp‖ ≤ C*supportMass P K hK := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [A.toLp_ae,
    (indicatorConstLp_coeFn (p := 2) (μ := liftMeasure P)
      (hs := hK.isClosed.measurableSet) (hμs := hK.measure_ne_top) (c := (1 : ℝ)))] with x ha hk
  rw [ha,hk]
  by_cases hx : x ∈ K
  · simpa only [Set.indicator_of_mem hx,norm_one,mul_one] using hb x
  · have hz : A.field x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h))
    simp only [Set.indicator_of_notMem hx,hz,norm_zero,mul_zero,le_refl]

/-- Iterated translation derivatives are bounded by the pointwise derivative bound times
`μ(K)^{1/2}`. -/
private theorem norm_iteratedFDeriv_translation_le (A : CompactField P V)
    (K : Set (LiftDomain P)) (hK : IsCompact K) (hs : tsupport A.field ⊆ K)
    (n : ℕ) (C : ℝ) (hb : ∀ x, ‖iteratedFDeriv ℝ n (localFieldLift P A.field x) 0‖ ≤ C)
    (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (fun b : LiftTangent ↦ translate P b A.toLp) a‖ ≤
      C * supportMass P K hK := by
  induction n generalizing V with
  | zero =>
    rw [norm_iteratedFDeriv_zero, LinearIsometry.norm_map]
    apply A.toLp_norm_le K hK hs C
    intro x
    simpa only [norm_iteratedFDeriv_zero, localFieldLift, Prod.fst_zero, Prod.snd_zero,
      AddCircle.coe_zero, add_zero] using hb x
  | succ n ih =>
    rw [← norm_iteratedFDeriv_fderiv, A.translation_fderiv]
    have hl := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := LiftTangent)
      (F := CylinderL2 P (LiftTangent →L[ℝ] V)) (G := LiftTangent →L[ℝ] CylinderL2 P V)
      (derivativeBundling (p := 2) (liftMeasure P))
      (A.derivative.translation_contDiff.contDiffAt (x := a)) (n := n) (by simp)
    have hi := ih A.derivative (A.derivative_support.trans hs) (fun x ↦ by
      change ‖iteratedFDeriv ℝ n (localFieldLift P (fieldFDeriv P A.field) x) 0‖ ≤ C
      rw [localFieldLift_fieldFDeriv, norm_iteratedFDeriv_fderiv]
      exact hb x)
    exact hl.trans ((mul_le_mul_of_nonneg_right
      (derivativeBundling_norm_le_one (P := LiftTangent) (V := V) (p := 2) (liftMeasure P))
        (norm_nonneg _)).trans
        (by simpa only [one_mul] using hi))

/-- Gevrey pointwise bounds give Gevrey bounds on the translation orbit. -/
private theorem translation_gevrey (A : CompactField P V)
    (K : Set (LiftDomain P)) (hK : IsCompact K) (hs : tsupport A.field ⊆ K)
    (R C : ℝ) (hb : ∀ n x, ‖iteratedFDeriv ℝ n (localFieldLift P A.field x) 0‖ ≤ C * majorant R 0 n)
    (n : ℕ) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (fun b : LiftTangent ↦ translate P b A.toLp) a‖ ≤
      (C*supportMass P K hK)*majorant R 0 n :=
  (A.norm_iteratedFDeriv_translation_le K hK hs n (C*majorant R 0 n) (hb n) a).trans_eq (by ring)

/-- Gevrey pointwise bounds give same-radius mixed-word estimates. -/
theorem translation_block_bound {ι : Type*} [Fintype ι]
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (A : CompactField P V) (K : Set (LiftDomain P)) (hK : IsCompact K) (hs : tsupport A.field ⊆ K)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n (localFieldLift P A.field x) 0‖ ≤ C * majorant R 0 n)
    (n : ℕ) (a : LiftTangent) :
    block directions q (fun b : LiftTangent ↦ translate P b A.toLp) n a ≤
      sobolevCoefficientAmplitude ι q R (C*supportMass P K hK)*
        majorant (sobolevCoefficientRadius ι R) 0 n := by
  have hm : 0 ≤ supportMass P K hK := norm_nonneg _
  have hi := coefficientBlock_of_tensor_bound directions hd q
    (fun b : LiftTangent ↦ translate P b A.toLp) A.translation_contDiff
    R (C*supportMass P K hK) hR (mul_nonneg hC hm) (A.translation_gevrey K hK hs R C hb) n a
  have hpow : (1 : ℝ) ≤ (2 : ℝ)^q := one_le_pow₀ (by norm_num)
  have hl : block directions q (fun b : LiftTangent ↦ translate P b A.toLp) n a ≤
      coefficientBlock directions q (fun b : LiftTangent ↦ translate P b A.toLp) n a := by
    exact (one_mul _).symm.trans_le
        (mul_le_mul_of_nonneg_right hpow (block_nonneg directions q _ n a))
  exact hl.trans hi

end CompactField
end Euler.CylinderCompact
