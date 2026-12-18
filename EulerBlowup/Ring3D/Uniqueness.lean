/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Uniqueness.LipschitzSolutions
import EulerBlowup.Ring3D.Potential
import Mathlib.Analysis.Calculus.Rademacher
import PDE.FDeriv.PartialDeriv.Support

public import EulerBlowup.Ring3D.Uniqueness.Leray

/-!
# Uniqueness in space without the pressure

We prove `uniqueness_lipschitz3`: two flows in the Lipschitz class `InLipschitzClass3` with the same
continuous force and the same initial data agree. The proof is the energy argument of the planar
`BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz` without the temperature, with curls of
test fields in place of rotated gradients, and it never uses a pressure.

## Main results

* `uniqueness_lipschitz3`: uniqueness in the Lipschitz class.
* `s_unq_4_auxEnergy`: the energy inequality with constant `6 M`.

## How it works

Testing the weak equations of two solutions against divergence-free fields removes the pressure,
the difference satisfies an energy inequality with constant `6 M` (`s_unq_4_auxEnergy`), and the
Grönwall step of the planar proof,
`BoussinesqBlowup.SolutionConstruction.eq_zero_of_energy_increment`, makes the energy of the
difference vanish. The Leray projection `lerayQ3`, its kernel and the integration by parts lemmas
are in `EulerBlowup.Ring3D.Uniqueness.Leray`. Book chapter 12, "The same argument in three
dimensions", describes the proof.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring3D

open PDE

/-- For a velocity locally Lipschitz in `(t, x)` and a continuous compactly supported `w`, the
pairing `t ↦ ∫ u(t) · w` is Lipschitz on `[0, T']`. -/
private theorem s_unq_4_auxALip (T' : ℝ) (u : ℝ → R3 → R3)
    (hlip : LocallyLipschitzOn (Icc 0 T' ×ˢ univ) (fun z : ℝ × R3 ↦ u z.1 z.2))
    (w : R3 → R3) (hw : Continuous w) (hcw : HasCompactSupport w) :
    ∃ K : NNReal, LipschitzOnWith K (fun t ↦ ∫ x, ∑ i : Fin 3, (u t x) i * (w x) i) (Icc 0 T') := by
  obtain ⟨L, hL⟩ :=
    SolutionConstruction.exists_time_lipschitz_of_isCompact _ T' hlip (tsupport w) hcw
  refine ⟨⟨(L : ℝ) * ∫ x, ‖w x‖, by positivity⟩,
      LipschitzOnWith.of_dist_le_mul fun t ht t' ht' ↦ ?_⟩
  have hcu : ∀ s ∈ Icc 0 T', Continuous (u s) := fun s hs ↦
    (SolutionConstruction.locallyLipschitz_slice _ T' hlip s hs).continuous
  have hint : ∀ s ∈ Icc 0 T', Integrable (fun x ↦ ∑ i : Fin 3, (u s x) i * (w x) i) volume := by
    intro s hs
    have hc : Continuous (fun x ↦ ∑ i : Fin 3, (u s x) i * (w x) i) := by fun_prop
    refine hc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro hcw fun x hx ↦ ?_
    simp [image_eq_zero_of_notMem_tsupport hx]
  rw [dist_eq_norm, ← integral_sub (hint t ht) (hint t' ht')]
  have hpt : ∀ x, ‖(∑ i : Fin 3, (u t x) i * (w x) i) - ∑ i : Fin 3, (u t' x) i * (w x) i‖ ≤
      (L : ℝ) * dist t t' * ‖w x‖ := by
    intro x
    have heq : (∑ i : Fin 3, (u t x) i * (w x) i) - ∑ i : Fin 3, (u t' x) i * (w x) i =
        inner ℝ (u t x - u t' x) (w x) := by
      rw [← s_unq_4_auxSumInner, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.sub_apply]
      ring
    rw [heq]
    by_cases hx : x ∈ tsupport w
    · have hd := hL x hx t ht t' ht'
      have hd' : ‖u t x - u t' x‖ ≤ L * dist t t' := by
        rw [← dist_eq_norm]
        exact hd
      calc ‖inner ℝ (u t x - u t' x) (w x)‖ ≤ ‖u t x - u t' x‖ * ‖w x‖ := norm_inner_le_norm _ _
        _ ≤ (L : ℝ) * dist t t' * ‖w x‖ := by gcongr
    · rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_right, norm_zero]
      positivity
  calc ‖∫ x, ((∑ i : Fin 3, (u t x) i * (w x) i) - ∑ i : Fin 3, (u t' x) i * (w x) i)‖
      ≤ ∫ x, (L : ℝ) * dist t t' * ‖w x‖ :=
        norm_integral_le_of_norm_le ((hw.norm.integrable_of_hasCompactSupport hcw.norm).const_mul _)
          (Eventually.of_forall hpt)
    _ = ((L : ℝ) * ∫ x, ‖w x‖) * dist t t' := by rw [integral_const_mul]; ring
    _ = (↑(⟨(L : ℝ) * ∫ x, ‖w x‖, by positivity⟩ : NNReal) : ℝ) * dist t t' := by rfl

/-- Pointwise bound on the difference of the convective terms of two `M`-Lipschitz fields. -/
private theorem s_unq_4_auxFuPt {M : NNReal} (u₁ u₂ : R3 → R3)
    (hu₁ : LipschitzWith M u₁) (hu₂ : LipschitzWith M u₂) (x : R3) (i : Fin 3) :
    |(-((∑ j : Fin 3, (u₂ x) j * pd3 j (fun y ↦ (u₂ y) i) x) -
        (∑ j : Fin 3, (u₁ x) j * pd3 j (fun y ↦ (u₁ y) i) x)))| ≤
        3 * M * ‖u₂ x‖ + 3 * M * ‖u₁ x‖ := by
  have h2 := s_unq_4_auxQuadBound u₂ hu₂ x i
  have h1 := s_unq_4_auxQuadBound u₁ hu₁ x i
  rw [abs_neg]
  exact (abs_sub _ _).trans (add_le_add h2 h1)

/-- The difference of the convective terms of two `M`-Lipschitz fields of bounded energy is square
integrable with a bound depending only on `M` and the energy bound. -/
private theorem s_unq_4_auxFuL2 (Eb : ℝ) {M : NNReal} (u₁ u₂ : R3 → R3)
    (hu₁ : LipschitzWith M u₁) (hu₂ : LipschitzWith M u₂)
    (hu₁2 : MemLp u₁ 2 volume) (hu₂2 : MemLp u₂ 2 volume)
    (bu₁ : (eLpNorm u₁ 2 volume).toReal ≤ Eb) (bu₂ : (eLpNorm u₂ 2 volume).toReal ≤ Eb)
    (hm : AEStronglyMeasurable (fun x ↦
      (∑ i : Fin 3,
        (-((∑ j : Fin 3, (u₂ x) j * pd3 j (fun y ↦ (u₂ y) i) x) -
          (∑ j : Fin 3, (u₁ x) j * pd3 j (fun y ↦ (u₁ y) i) x))) • e3 i)) volume) :
    MemLp (fun x ↦
      (∑ i : Fin 3,
        (-((∑ j : Fin 3, (u₂ x) j * pd3 j (fun y ↦ (u₂ y) i) x) -
          (∑ j : Fin 3, (u₁ x) j * pd3 j (fun y ↦ (u₁ y) i) x))) • e3 i)) 2 volume ∧
    (eLpNorm (fun x ↦
      (∑ i : Fin 3,
        (-((∑ j : Fin 3, (u₂ x) j * pd3 j (fun y ↦ (u₂ y) i) x) -
          (∑ j : Fin 3, (u₁ x) j * pd3 j (fun y ↦ (u₁ y) i) x))) • e3 i)) 2 volume).toReal ≤
      (18 * M) * Eb := by
  obtain ⟨g1, b1⟩ := SolutionConstruction.memLp_two_const_mul_le _ Eb (3 * M)
      (by positivity)
    (SolutionConstruction.memLp_two_norm_le u₂ Eb hu₂2 bu₂).1
      (SolutionConstruction.memLp_two_norm_le u₂ Eb hu₂2 bu₂).2
  obtain ⟨g2, b2⟩ := SolutionConstruction.memLp_two_const_mul_le _ Eb (3 * M)
      (by positivity)
    (SolutionConstruction.memLp_two_norm_le u₁ Eb hu₁2 bu₁).1
      (SolutionConstruction.memLp_two_norm_le u₁ Eb hu₁2 bu₁).2
  obtain ⟨g12, b12⟩ := SolutionConstruction.memLp_two_add_le _ _ _ _ g1 g2 b1 b2
  obtain ⟨gH, bH⟩ := SolutionConstruction.memLp_two_const_mul_le _ _ 3 (by norm_num) g12 b12
  have hbd := SolutionConstruction.memLp_two_of_norm_le (fun x ↦
      (∑ i : Fin 3,
        (-((∑ j : Fin 3, (u₂ x) j * pd3 j (fun y ↦ (u₂ y) i) x) -
          (∑ j : Fin 3, (u₁ x) j * pd3 j (fun y ↦ (u₁ y) i) x))) • e3 i)) _ _ gH bH hm ?_
  · refine ⟨hbd.1, hbd.2.trans (le_of_eq (by ring))⟩
  · intro x
    refine (s_unq_4_auxNormVec _).trans ?_
    have h0 := s_unq_4_auxFuPt u₁ u₂ hu₁ hu₂ x 0
    have h1 := s_unq_4_auxFuPt u₁ u₂ hu₁ hu₂ x 1
    have h2 := s_unq_4_auxFuPt u₁ u₂ hu₁ hu₂ x 2
    linarith

/-- The difference of the convective terms of two jointly continuous velocities is jointly
measurable. -/
private theorem s_unq_4_auxFuMeas (U₁ U₂ : ℝ → R3 → R3)
    (hU₁ : Continuous (fun z : ℝ × R3 ↦ U₁ z.1 z.2))
    (hU₂ : Continuous (fun z : ℝ × R3 ↦ U₂ z.1 z.2)) :
    Measurable (Function.uncurry fun τ x ↦
      (∑ i : Fin 3,
        (-((∑ j : Fin 3, (U₂ τ x) j * pd3 j (fun y ↦ (U₂ τ y) i) x) -
          (∑ j : Fin 3, (U₁ τ x) j * pd3 j (fun y ↦ (U₁ τ y) i) x))) • e3 i)) := by
  have hp1 : ∀ i j : Fin 3, Measurable (fun z : ℝ × R3 ↦ pd3 j (fun y ↦ (U₁ z.1 y) i) z.2) :=
    fun i j ↦ s_unq_4_auxMeasPdV U₁ hU₁ i j
  have hp2 : ∀ i j : Fin 3, Measurable (fun z : ℝ × R3 ↦ pd3 j (fun y ↦ (U₂ z.1 y) i) z.2) :=
    fun i j ↦ s_unq_4_auxMeasPdV U₂ hU₂ i j
  have hc1 : ∀ j : Fin 3, Measurable (fun z : ℝ × R3 ↦ (U₁ z.1 z.2) j) := fun j ↦
    ((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous.comp hU₁).measurable
  have hc2 : ∀ j : Fin 3, Measurable (fun z : ℝ × R3 ↦ (U₂ z.1 z.2) j) := fun j ↦
    ((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous.comp hU₂).measurable
  change Measurable (fun z : ℝ × R3 ↦
      (∑ i : Fin 3,
        (-((∑ j : Fin 3, (U₂ z.1 z.2) j * pd3 j (fun y ↦ (U₂ z.1 y) i) z.2) -
          (∑ j : Fin 3, (U₁ z.1 z.2) j * pd3 j (fun y ↦ (U₁ z.1 y) i) z.2))) • e3 i))
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  refine Measurable.smul_const ?_ (e3 i)
  refine Measurable.neg (Measurable.sub ?_ ?_)
  · exact Finset.measurable_sum _ fun j _ ↦ (hc2 j).mul (hp2 i j)
  · exact Finset.measurable_sum _ fun j _ ↦ (hc1 j).mul (hp1 i j)

/-- The `k`-th component of the convective difference written with basis vectors. -/
private theorem s_unq_4_auxFuComp (u₁ u₂ : R3 → R3) (x : R3) (k : Fin 3) :
    ((∑ i : Fin 3,
      (-((∑ j : Fin 3, (u₂ x) j * pd3 j (fun y ↦ (u₂ y) i) x) -
        (∑ j : Fin 3, (u₁ x) j * pd3 j (fun y ↦ (u₁ y) i) x))) • e3 i)) k =
      (-((∑ j : Fin 3, (u₂ x) j * pd3 j (fun y ↦ (u₂ y) k) x) -
        (∑ j : Fin 3, (u₁ x) j * pd3 j (fun y ↦ (u₁ y) k) x))) :=
  sum_smul_e3_apply (fun i ↦
    (-((∑ j : Fin 3, (u₂ x) j * pd3 j (fun y ↦ (u₂ y) i) x) -
      (∑ j : Fin 3, (u₁ x) j * pd3 j (fun y ↦ (u₁ y) i) x)))) k

/-- Testing the weak equation with `η(t) w(x)`, for a divergence-free test field `w`, gives the
distributional time derivative of `t ↦ ∫ u(t) · w`. -/
private theorem s_unq_4_auxSliceWeak (T' : ℝ) (hT' : 0 < T')
    (u : ℝ → R3 → R3) (fu : ℝ → R3 → R3) (h : InLipschitzClass3 T' u fu)
    (hfu : ContinuousOn (fun z : ℝ × R3 ↦ fu z.1 z.2) (Icc 0 T' ×ˢ univ))
    (w : R3 → R3) (hw : ContDiff ℝ ∞ w) (hcw : HasCompactSupport w) (hdw : ∀ x, div3 w x = 0)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ Ioo 0 T') :
    ∫ t, deriv η t * (∫ x, ∑ i : Fin 3, (u t x) i * (w x) i) =
      ∫ t, η t * (-∫ x, ∑ i : Fin 3,
        ((∑ j : Fin 3, (u t x) i * (u t x) j * pd3 j (fun y ↦ (w y) i) x)
          + (fu t x) i * (w x) i)) := by
  classical
  have hwC : ContDiff ℝ ∞ w := hw
  have hwi : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y ↦ (w y) i) := fun i ↦
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff.comp hwC
  have hwid : ∀ i : Fin 3, Differentiable ℝ (fun y ↦ (w y) i) := fun i ↦
    (hwi i).differentiable (by simp)
  have hpdw : ∀ i j : Fin 3, Continuous (pd3 j (fun y ↦ (w y) i)) := fun i j ↦
    (contDiff_top_partialDeriv (i := j) (hwi i)).continuous
  have hwzero : ∀ y, y ∉ tsupport w → w y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hwtsupp : ∀ i : Fin 3, tsupport (fun y ↦ (w y) i) ⊆ tsupport w := fun i ↦
    tsupport_comp_subset (g := fun v : R3 ↦ v i) rfl w
  set φ : ℝ × R3 → R3 := fun z ↦ η z.1 • w z.2 with hφ_def
  have hφcomp : ∀ z : ℝ × R3, ∀ i : Fin 3, (φ z) i = η z.1 * (w z.2) i := by
    intro z i; simp [hφ_def]
  have hφC : ContDiff ℝ ∞ φ := (hη.comp contDiff_fst).smul (hwC.comp contDiff_snd)
  have hKc : IsCompact (tsupport η ×ˢ tsupport w) := hcη.prod hcw
  have hφzero : ∀ z, z ∉ tsupport η ×ˢ tsupport w → φ z = 0 := by
    intro z hz
    rw [Set.mem_prod, not_and_or] at hz
    rcases hz with h1 | h2
    · simp [hφ_def, image_eq_zero_of_notMem_tsupport h1]
    · simp [hφ_def, hwzero z.2 h2]
  have hφK : HasCompactSupport φ := HasCompactSupport.intro hKc hφzero
  have hφT : tsupport φ ⊆ Ioo 0 T' ×ˢ univ := by
    have h1 : tsupport φ ⊆ tsupport η ×ˢ tsupport w :=
      closure_minimal (fun z hz ↦ by by_contra h'; exact hz (hφzero z h')) hKc.isClosed
    intro z hz
    exact ⟨hsη (h1 hz).1, mem_univ _⟩
  have hpd_cmul : ∀ (c : ℝ) (i j : Fin 3) (x : R3),
      pd3 j (fun y ↦ c * (w y) i) x = c * pd3 j (fun y ↦ (w y) i) x := by
    intro c i j x
    unfold pd3
    rw [fderiv_const_mul ((hwid i) x)]
    simp
  have hφdiv : ∀ z : ℝ × R3, div3 (fun y ↦ φ (z.1, y)) z.2 = 0 := by
    intro z
    have e : ∀ i : Fin 3, (fun y ↦ (φ (z.1, y)) i) = fun y ↦ η z.1 * (w y) i :=
      fun i ↦ funext fun y ↦ hφcomp _ i
    have h0 := hdw z.2
    simp only [div3] at h0 ⊢
    simp only [e, hpd_cmul, ← Finset.mul_sum, h0, mul_zero]
  have hderiv : ∀ (x : R3) (i : Fin 3) (t : ℝ),
      deriv (fun τ ↦ (φ (τ, x)) i) t = deriv η t * (w x) i := by
    intro x i t
    have : (fun τ ↦ (φ (τ, x)) i) = fun τ ↦ η τ * (w x) i := funext fun τ ↦ hφcomp _ i
    rw [this, deriv_mul_const_field]
  have hpdφ : ∀ (t : ℝ) (x : R3) (i j : Fin 3),
      pd3 j (fun y ↦ (φ (t, y)) i) x = η t * pd3 j (fun y ↦ (w y) i) x := by
    intro t x i j
    have : (fun y ↦ (φ (t, y)) i) = fun y ↦ η t * (w y) i := funext fun y ↦ hφcomp _ i
    rw [this, hpd_cmul]
  have hweak := h.solvesWeak φ hφC hφK hφT hφdiv
  set A : ℝ → R3 → ℝ := fun t x ↦ ∑ i : Fin 3, (u t x) i * (w x) i with hA_def
  set B : ℝ → R3 → ℝ := fun t x ↦ ∑ i : Fin 3,
    ((∑ j : Fin 3, (u t x) i * (u t x) j * pd3 j (fun y ↦ (w y) i) x)
      + (fu t x) i * (w x) i) with hB_def
  have hsplit : ∀ z : ℝ × R3,
      (∑ i : Fin 3, ((u z.1 z.2) i * deriv (fun τ ↦ (φ (τ, z.2)) i) z.1
        + ∑ j : Fin 3, (u z.1 z.2) i * (u z.1 z.2) j * pd3 j (fun y ↦ (φ (z.1, y)) i) z.2
        + (fu z.1 z.2) i * (φ z) i))
      = deriv η z.1 * A z.1 z.2 + η z.1 * B z.1 z.2 := by
    intro z
    simp only [hderiv, hpdφ]
    simp only [hA_def, hB_def, hφcomp, Fin.sum_univ_three]
    ring
  set c : ℝ → ℝ := fun t ↦ max 0 (min t T')
  obtain ⟨hcu, -, -⟩ := s_unq_4_auxReg T' u fu h
  have hUc : Continuous (fun z : ℝ × R3 ↦ u (c z.1) z.2) :=
    s_unq_4_auxClampCont T' hT'.le u hcu
  have hFc : Continuous (fun z : ℝ × R3 ↦ fu (c z.1) z.2) :=
    s_unq_4_auxClampCont T' hT'.le fu hfu
  have hUci : ∀ i : Fin 3, Continuous (fun z : ℝ × R3 ↦ (u (c z.1) z.2) i) := fun i ↦
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous.comp hUc
  have hFci : ∀ i : Fin 3, Continuous (fun z : ℝ × R3 ↦ (fu (c z.1) z.2) i) := fun i ↦
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous.comp hFc
  have hwci : ∀ i : Fin 3, Continuous (fun z : ℝ × R3 ↦ (w z.2) i) := fun i ↦
    ((hwi i).continuous).comp continuous_snd
  have hpdwc : ∀ i j : Fin 3, Continuous (fun z : ℝ × R3 ↦ pd3 j (fun y ↦ (w y) i) z.2) :=
    fun i j ↦ (hpdw i j).comp continuous_snd
  have hηc : Continuous (fun z : ℝ × R3 ↦ η z.1) := hη.continuous.comp continuous_fst
  have hη'c : Continuous (fun z : ℝ × R3 ↦ deriv η z.1) :=
    (hη.continuous_deriv (by simp)).comp continuous_fst
  set F1 : ℝ × R3 → ℝ := fun z ↦ deriv η z.1 * A (c z.1) z.2 with hF1_def
  set F2 : ℝ × R3 → ℝ := fun z ↦ η z.1 * B (c z.1) z.2 with hF2_def
  have hF1c : Continuous F1 := by
    simp only [hF1_def, hA_def]
    exact hη'c.mul (continuous_finsetSum _ fun i _ ↦ (hUci i).mul (hwci i))
  have hF2c : Continuous F2 := by
    simp only [hF2_def, hB_def]
    exact hηc.mul (continuous_finsetSum _ fun i _ ↦
      (continuous_finsetSum _ fun j _ ↦ ((hUci i).mul (hUci j)).mul (hpdwc i j)).add
        ((hFci i).mul (hwci i)))
  have hcid : ∀ t, t ∈ Icc 0 T' → c t = t :=
    fun t ht ↦ (SolutionConstruction.uniqueness_lipschitz_auxClamp T' hT'.le t).2 ht
  have hoff : ∀ t, t ∉ Icc 0 T' → η t = 0 ∧ deriv η t = 0 := by
    intro t ht
    have ht' : t ∉ tsupport η := fun h' ↦ ht (Ioo_subset_Icc_self (hsη h'))
    exact ⟨image_eq_zero_of_notMem_tsupport ht',
      Function.notMem_support.1 fun h' ↦ ht' (support_deriv_subset h')⟩
  have hclamp1 : ∀ t x, deriv η t * A (c t) x = deriv η t * A t x := by grind
  have hclamp2 : ∀ t x, η t * B (c t) x = η t * B t x := by
    intro t x
    by_cases ht : t ∈ Icc 0 T'
    · rw [hcid t ht]
    · rw [(hoff t ht).1]; ring
  have hF1zero : ∀ z, z ∉ tsupport η ×ˢ tsupport w → F1 z = 0 := by
    intro z hz
    rw [Set.mem_prod, not_and_or] at hz
    rcases hz with h1 | h2
    · simp [hF1_def, Function.notMem_support.1 fun h' ↦ h1 (support_deriv_subset h')]
    · simp [hF1_def, hA_def, hwzero z.2 h2]
  have hF2zero : ∀ z, z ∉ tsupport η ×ˢ tsupport w → F2 z = 0 := by
    intro z hz
    rw [Set.mem_prod, not_and_or] at hz
    rcases hz with h1 | h2
    · simp [hF2_def, image_eq_zero_of_notMem_tsupport h1]
    · have hw2 : ∀ i j, pd3 j (fun y ↦ (w y) i) z.2 = 0 := fun i j ↦
        PDE.partialDeriv_eq_zero_of_notMem_tsupport j (fun h' ↦ h2 (hwtsupp i h'))
      simp [hF2_def, hB_def, hwzero z.2 h2, hw2]
  have hF1i : Integrable F1 :=
    hF1c.integrable_of_hasCompactSupport (HasCompactSupport.intro hKc hF1zero)
  have hF2i : Integrable F2 :=
    hF2c.integrable_of_hasCompactSupport (HasCompactSupport.intro hKc hF2zero)
  have hptw : ∀ z : ℝ × R3,
      (∑ i : Fin 3, ((u z.1 z.2) i * deriv (fun τ ↦ (φ (τ, z.2)) i) z.1
        + ∑ j : Fin 3, (u z.1 z.2) i * (u z.1 z.2) j * pd3 j (fun y ↦ (φ (z.1, y)) i) z.2
        + (fu z.1 z.2) i * (φ z) i))
      = F1 z + F2 z := by
    intro z
    change _ = deriv η z.1 * A (c z.1) z.2 + η z.1 * B (c z.1) z.2
    rw [hsplit z, hclamp1, hclamp2]
  have hint : ∫ z : ℝ × R3, (F1 z + F2 z) = 0 :=
    (integral_congr_ae (Eventually.of_forall fun z ↦ (hptw z).symm)).trans hweak
  rw [integral_add hF1i hF2i] at hint
  have h1 : ∫ z : ℝ × R3, F1 z = ∫ t, deriv η t * (∫ x, A t x) := by
    rw [Measure.volume_eq_prod, integral_prod _ hF1i]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [hF1_def, hclamp1]
    exact integral_const_mul _ _
  have h2 : ∫ z : ℝ × R3, F2 z = ∫ t, η t * (∫ x, B t x) := by
    rw [Measure.volume_eq_prod, integral_prod _ hF2i]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [hF2_def, hclamp2]
    exact integral_const_mul _ _
  rw [h1, h2] at hint
  have h3 : ∫ t, η t * (-∫ x, B t x) = -∫ t, η t * (∫ x, B t x) := by
    rw [← integral_neg]
    simp only [mul_neg]
  change ∫ t, deriv η t * (∫ x, A t x) = ∫ t, η t * (-∫ x, B t x)
  rw [h3]
  linarith

/-- Pointwise bound `|((V · ∇) V)_i - F_i| ≤ 3 M |V| + |F|`. -/
private theorem s_unq_4_auxOneSol_gbound {M : NNReal} (V : R3 → R3)
    (hV : LipschitzWith M V) (F : R3 → R3) (x : R3) (i : Fin 3) :
    |(∑ j : Fin 3, (V x) j * pd3 j (fun y ↦ (V y) i) x) - (F x) i| ≤ 3 * M * ‖V x‖ + ‖F x‖ := by
  have h1 := s_unq_4_auxQuadBound V hV x i
  have h3 := s_cyl_0_aux_coord_le (F x) i
  calc _ ≤ |(∑ j : Fin 3, (V x) j * pd3 j (fun y ↦ (V y) i) x)| + |(F x) i| := abs_sub _ _
    _ ≤ 3 * M * ‖V x‖ + ‖F x‖ := add_le_add h1 h3

/-- At one time, the convective term minus the force paired with a test field is integrable and
equals the weak form after integration by parts. -/
private theorem s_unq_4_auxOneSol_slice (M : NNReal) (V : R3 → R3)
    (F : R3 → R3) (hV : LipschitzWith M V) (hV2 : MemLp V 2 volume)
    (hdiv : ∀ᵐ x ∂(volume : Measure R3), div3 V x = 0) (hF : Continuous F)
    (w : R3 → R3) (hw : ContDiff ℝ ∞ w) (hcw : HasCompactSupport w) :
    Integrable (fun x ↦ ∑ i : Fin 3,
      ((∑ j : Fin 3, (V x) j * pd3 j (fun y ↦ (V y) i) x) - (F x) i) * (w x) i) volume ∧
    -(∫ x, ∑ i : Fin 3, ((∑ j : Fin 3, (V x) i * (V x) j * pd3 j (fun y ↦ (w y) i) x)
          + (F x) i * (w x) i))
      = ∫ x, ∑ i : Fin 3, ((∑ j : Fin 3, (V x) j * pd3 j (fun y ↦ (V y) i) x) - (F x) i) *
        (w x) i := by
  obtain ⟨hwc, _, -⟩ := s_unq_4_aux_wMem w hw hcw
  have hwi : ∀ i : Fin 3, Continuous (fun x ↦ (w x) i) := fun i ↦
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous.comp hwc
  have hcwi : ∀ i : Fin 3, HasCompactSupport (fun x ↦ (w x) i) := fun i ↦
    hcw.comp_left (g := fun v : R3 ↦ v i) (by simp)
  have hwci : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x ↦ (w x) i) := fun i ↦
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff.comp hw
  have hpw : ∀ i j : Fin 3, Continuous (pd3 j (fun y ↦ (w y) i)) := fun i j ↦
    (contDiff_top_partialDeriv (i := j) (hwci i)).continuous
  have hcpw : ∀ i j : Fin 3, HasCompactSupport (pd3 j (fun y ↦ (w y) i)) := fun i j ↦
    IsCompact.of_isClosed_subset (hcwi i) (isClosed_tsupport _) (PDE.tsupport_partialDeriv_subset j)
  have hVi : ∀ i : Fin 3, Continuous (fun x ↦ (V x) i) := fun i ↦
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous.comp hV.continuous
  have hFi : ∀ i : Fin 3, Continuous (fun x ↦ (F x) i) := fun i ↦
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous.comp hF
  have hpm : ∀ (g : R3 → ℝ) (j : Fin 3), Measurable (pd3 j g) := fun g j ↦
    measurable_fderiv_apply_const ℝ g (e3 j)
  have hpb := fun i j x ↦ s_unq_4_auxPdBoundV V hV x i j
  have iA : Integrable (fun x ↦
      ∑ i : Fin 3, (∑ j : Fin 3, (V x) j * pd3 j (fun y ↦ (V y) i) x) * (w x) i) volume := by
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have h := fun j ↦ SolutionConstruction.integrable_mul_mul_of_abs_le_of_hasCompactSupport
      (fun x ↦ (V x) j) (pd3 j (fun y ↦ (V y) i)) (fun x ↦ (w x) i) M (hVi j) (hwi i) (hcwi i)
      (hpm _ j) (fun x ↦ hpb i j x)
    refine (((h 0).add (h 1)).add (h 2)).congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Fin.sum_univ_three, Fin.isValue]
    ring
  have iC : Integrable (fun x ↦ ∑ i : Fin 3, (F x) i * (w x) i) volume := by
    refine integrable_finsetSum _ fun i _ ↦ ?_
    exact ((hFi i).mul (hwi i)).integrable_of_hasCompactSupport
        ((hcwi i).mul_left (f := fun x ↦ (F x) i))
  have iQ : Integrable (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      (V x) i * (V x) j * pd3 j (fun y ↦ (w y) i) x) volume := by
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    exact SolutionConstruction.integrable_mul_mul_of_hasCompactSupport _ _ _ (hVi i) (hVi j)
        (hpw i j) (hcpw i j)
  have hIBP := s_unq_4_auxIBP V M hV hV2 hdiv w hw hcw
  refine ⟨(iA.sub iC).congr (Eventually.of_forall fun x ↦ ?_), ?_⟩
  · rw [Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · have hB : (∫ x, ∑ i : Fin 3, ((∑ j : Fin 3, (V x) i * (V x) j * pd3 j (fun y ↦ (w y) i) x)
          + (F x) i * (w x) i))
        = (∫ x, ∑ i : Fin 3, ∑ j : Fin 3, (V x) i * (V x) j * pd3 j (fun y ↦ (w y) i) x)
          + ∫ x, ∑ i : Fin 3, (F x) i * (w x) i := by
      rw [← integral_add iQ iC]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [Finset.sum_add_distrib]
    have hP :
        (∫ x, ∑ i : Fin 3, ((∑ j : Fin 3, (V x) j * pd3 j (fun y ↦ (V y) i) x) - (F x) i) * (w x) i)
        = (∫ x, ∑ i : Fin 3, (∑ j : Fin 3, (V x) j * pd3 j (fun y ↦ (V y) i) x) * (w x) i)
          - ∫ x, ∑ i : Fin 3, (F x) i * (w x) i := by
      rw [← integral_sub iA iC]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hB, hP, hIBP]
    ring

/-- For one solution in the Lipschitz class and a divergence-free test field `w`, the pairing
`∫ u(s) · w` changes between `s₁` and `s₂` by minus the time integral of `∫ ((u · ∇) u - f) · w`. -/
private theorem s_unq_4_auxOneSol (T' : ℝ) (hT' : 0 < T')
    (u : ℝ → R3 → R3) (fu : ℝ → R3 → R3) (h : InLipschitzClass3 T' u fu)
    (hfu : ContinuousOn (fun z : ℝ × R3 ↦ fu z.1 z.2) (Icc 0 T' ×ˢ univ))
    (w : R3 → R3) (hw : ContDiff ℝ ∞ w) (hcw : HasCompactSupport w) (hdw : ∀ x, div3 w x = 0)
    (s₁ s₂ : ℝ) (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ T') :
    (∀ τ ∈ Icc 0 T', Integrable (fun x ↦
      ∑ i : Fin 3, ((∑ j : Fin 3, (u τ x) j * pd3 j (fun y ↦ (u τ y) i) x) - (fu τ x) i) *
      (w x) i) volume) ∧
    IntervalIntegrable (fun τ ↦
      ∫ x, ∑ i : Fin 3, ((∑ j : Fin 3, (u τ x) j * pd3 j (fun y ↦ (u τ y) i) x) - (fu τ x) i) *
      (w x) i) volume s₁ s₂ ∧
    (∫ x, ∑ i : Fin 3, (u s₂ x) i * (w x) i) - (∫ x, ∑ i : Fin 3, (u s₁ x) i * (w x) i) =
      -∫ τ in s₁..s₂, ∫ x, ∑ i : Fin 3,
        ((∑ j : Fin 3, (u τ x) j * pd3 j (fun y ↦ (u τ y) i) x) - (fu τ x) i) * (w x) i := by
  have hT0 : (0 : ℝ) ≤ T' := hT'.le
  obtain ⟨hucont, -, M, hM⟩ := s_unq_4_auxReg T' u fu h
  obtain ⟨hwc, -, -⟩ := s_unq_4_aux_wMem w hw hcw
  have hfut : ∀ t ∈ Icc 0 T', Continuous (fu t) := fun t ht ↦
    hfu.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ _⟩
  have hsl : ∀ t ∈ Icc 0 T', _ := fun t ht ↦
    s_unq_4_auxOneSol_slice M (u t) (fu t) (hM t ht).2.1 (hM t ht).2.2.1
      (h.divFree t ht) (hfut t ht) w hw hcw
  have hcl := fun τ ↦ SolutionConstruction.uniqueness_lipschitz_auxClamp T' hT0 τ
  have hUc : Continuous (fun z : ℝ × R3 ↦ u (max 0 (min z.1 T')) z.2) :=
    s_unq_4_auxClampCont T' hT0 u hucont
  have hFc : Continuous (fun z : ℝ × R3 ↦ fu (max 0 (min z.1 T')) z.2) :=
    s_unq_4_auxClampCont T' hT0 fu hfu
  set Hc : ℝ × R3 → ℝ := fun z ↦ ∑ i : Fin 3, ((∑ j : Fin 3, (u (max 0 (min z.1 T')) z.2) j
      * pd3 j (fun y ↦ (u (max 0 (min z.1 T')) y) i) z.2)
      - (fu (max 0 (min z.1 T')) z.2) i) * (w z.2) i with hHc
  have hHm : Measurable Hc := by
    have hp := fun i j ↦ s_unq_4_auxMeasPdV (fun τ ↦ u (max 0 (min τ T'))) hUc i j
    have hc1 : ∀ j : Fin 3, Measurable (fun z : ℝ × R3 ↦ (u (max 0 (min z.1 T')) z.2) j) :=
      fun j ↦ ((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous.comp hUc).measurable
    have hf1 : ∀ j : Fin 3, Measurable (fun z : ℝ × R3 ↦ (fu (max 0 (min z.1 T')) z.2) j) :=
      fun j ↦ ((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous.comp hFc).measurable
    have hw1 : ∀ i : Fin 3, Measurable (fun z : ℝ × R3 ↦ (w z.2) i) := fun i ↦
      (((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous.comp hwc).comp continuous_snd).measurable
    rw [hHc]
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    refine Measurable.mul (Measurable.sub ?_ (hf1 i)) (hw1 i)
    exact Finset.measurable_sum _ fun j _ ↦ (hc1 j).mul (hp i j)
  have hS : IsCompact (Icc 0 T' ×ˢ tsupport w) := isCompact_Icc.prod hcw
  obtain ⟨Bu, hBu⟩ := hS.exists_bound_of_continuousOn
    (hucont.mono (prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨Bf, hBf⟩ := hS.exists_bound_of_continuousOn
    (hfu.mono (prod_mono Subset.rfl (subset_univ _)))
  set L : ℝ := 3 * (3 * M * Bu + Bf) with hL
  have hHb : ∀ z : ℝ × R3, ‖Hc z‖ ≤ L * ‖w z.2‖ := by
    intro z
    rw [Real.norm_eq_abs, hHc]
    dsimp only
    by_cases hx : z.2 ∈ tsupport w
    · have ht := (hcl z.1).1
      have hz : ((max 0 (min z.1 T')), z.2) ∈ Icc 0 T' ×ˢ tsupport w := ⟨ht, hx⟩
      have bu := hBu _ hz
      have bf := hBf _ hz
      dsimp only at bu bf
      have hg : ∀ i : Fin 3, |(∑ j : Fin 3, (u (max 0 (min z.1 T')) z.2) j
          * pd3 j (fun y ↦ (u (max 0 (min z.1 T')) y) i) z.2)
          - (fu (max 0 (min z.1 T')) z.2) i| ≤ 3 * M * Bu + Bf := by
        intro i
        refine (s_unq_4_auxOneSol_gbound (u (max 0 (min z.1 T'))) (hM _ ht).2.1
          (fu (max 0 (min z.1 T'))) z.2 i).trans ?_
        gcongr
      have hw' : ∀ i : Fin 3, |(w z.2) i| ≤ ‖w z.2‖ := fun i ↦ s_cyl_0_aux_coord_le _ i
      rw [Fin.sum_univ_three]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, hL]
      have hL0 : 0 ≤ 3 * M * Bu + Bf := (abs_nonneg _).trans (hg 0)
      nlinarith [mul_le_mul (hg 0) (hw' 0) (abs_nonneg _) hL0,
        mul_le_mul (hg 1) (hw' 1) (abs_nonneg _) hL0, mul_le_mul (hg 2) (hw' 2) (abs_nonneg _) hL0]
    · have h0 : w z.2 = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [h0]
  have hwn : Integrable (fun x ↦ L * ‖w x‖) volume :=
    ((hwc.norm).integrable_of_hasCompactSupport hcw.norm).const_mul L
  have hPb : ∀ τ, ‖∫ x, Hc (τ, x)‖ ≤ ∫ x, L * ‖w x‖ := fun τ ↦
    norm_integral_le_of_norm_le hwn (Eventually.of_forall fun x ↦ hHb (τ, x))
  have hPm : AEStronglyMeasurable (fun τ ↦ ∫ x, Hc (τ, x)) (volume.restrict (Icc 0 T')) :=
    (hHm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure R3))).aestronglyMeasurable
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc 0 T')) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have hPc : IntegrableOn (fun τ ↦ ∫ x, Hc (τ, x)) (Icc 0 T') volume :=
    Integrable.mono' (integrable_const _) hPm (Eventually.of_forall hPb)
  have hb : IntegrableOn (fun τ ↦
      ∫ x, ∑ i : Fin 3, ((∑ j : Fin 3, (u τ x) j * pd3 j (fun y ↦ (u τ y) i) x) - (fu τ x) i) *
      (w x) i) (Icc 0 T') volume := by
    refine hPc.congr_fun (fun τ hτ ↦ ?_) measurableSet_Icc
    rw [hHc]
    dsimp only
    rw [(hcl τ).2 hτ]
  obtain ⟨K, hK⟩ := s_unq_4_auxALip T' u h.lip w hwc hcw
  have hweak : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T' →
      ∫ t, deriv η t * (∫ x, ∑ i : Fin 3, (u t x) i * (w x) i)
        = ∫ t, η t * (∫ x, ∑ i : Fin 3,
          ((∑ j : Fin 3, (u t x) j * pd3 j (fun y ↦ (u t y) i) x) - (fu t x) i) * (w x) i) := by
    intro η hη hcη hsη
    rw [s_unq_4_auxSliceWeak T' hT' u fu h hfu w hw hcw hdw η hη hcη hsη]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    beta_reduce
    by_cases ht : t ∈ Ioo 0 T'
    · rw [(hsl t (Ioo_subset_Icc_self ht)).2]
    · rw [(SolutionConstruction.eq_zero_and_deriv_eq_zero_of_tsupport_subset η T' hsη t ht).1,
        zero_mul, zero_mul]
  have hmain := SolutionConstruction.uniq_weak_deriv_1d _ _ T' hT' K hK hb hweak s₁
      ⟨hs₁, hs.trans hs₂⟩ s₂
    ⟨hs₁.trans hs, hs₂⟩
  refine ⟨fun τ hτ ↦ (hsl τ hτ).1, ?_, hmain⟩
  refine (hb.mono_set fun τ hτ ↦ ?_).intervalIntegrable
  rw [uIcc_of_le hs] at hτ
  exact ⟨hs₁.trans hτ.1, hτ.2.trans hs₂⟩

/-- For two solutions with the same force, the increment of `u' - u` minus the time integral of the
convective difference is orthogonal to every divergence-free test field. -/
private theorem s_unq_4_auxUorth (T' : ℝ) (hT' : 0 < T')
    (u u' : ℝ → R3 → R3) (fu : ℝ → R3 → R3)
    (hfu : ContinuousOn (fun z : ℝ × R3 ↦ fu z.1 z.2) (Icc 0 T' ×ˢ univ))
    (h : InLipschitzClass3 T' u fu) (h' : InLipschitzClass3 T' u' fu)
    (Fu : ℝ → R3 → R3) (hFu : ∀ τ x, Fu τ x =
      (∑ i : Fin 3,
        (-((∑ j : Fin 3, (u' (max 0 (min τ T')) x) j * pd3 j (fun y ↦
          (u' (max 0 (min τ T')) y) i) x) -
      (∑ j : Fin 3, (u (max 0 (min τ T')) x) j * pd3 j (fun y ↦
        (u (max 0 (min τ T')) y) i) x))) • e3 i))
    (G : ℝ) (hFm : Measurable (Function.uncurry Fu))
    (hF2 : ∀ τ ∈ Icc 0 T', MemLp (Fu τ) 2 volume ∧ (eLpNorm (Fu τ) 2 volume).toReal ≤ G)
    (s₁ s₂ : ℝ) (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ T')
    (w : R3 → R3) (hw : ContDiff ℝ ∞ w) (hcw : HasCompactSupport w) (hdw : ∀ x, div3 w x = 0) :
    ∫ x, inner ℝ (u' s₂ x - u s₂ x - (u' s₁ x - u s₁ x) - ∫ τ in s₁..s₂, Fu τ x) (w x) = 0 := by
  obtain ⟨hI, hII, hE⟩ := s_unq_4_auxOneSol T' hT' u fu h hfu w hw hcw hdw s₁ s₂ hs₁ hs hs₂
  obtain ⟨hI', hII', hE'⟩ := s_unq_4_auxOneSol T' hT' u' fu h' hfu w hw hcw hdw s₁ s₂ hs₁ hs hs₂
  obtain ⟨hwc, hwsupp, hw2⟩ := s_unq_4_aux_wMem w hw hcw
  obtain ⟨-, -, M, hM⟩ := s_unq_4_auxReg T' u fu h
  obtain ⟨-, -, M', hM'⟩ := s_unq_4_auxReg T' u' fu h'
  have hs₁T : s₁ ∈ Icc 0 T' := ⟨hs₁, hs.trans hs₂⟩
  have hs₂T : s₂ ∈ Icc 0 T' := ⟨hs₁.trans hs, hs₂⟩
  have hpt : ∀ τ ∈ Icc s₁ s₂, ∀ x,
      (∑ i : Fin 3,
        ((∑ j : Fin 3, (u τ x) j * pd3 j (fun y ↦ (u τ y) i) x) - (fu τ x) i) * (w x) i) -
      (∑ i : Fin 3,
        ((∑ j : Fin 3, (u' τ x) j * pd3 j (fun y ↦ (u' τ y) i) x) - (fu τ x) i) * (w x) i) =
      inner ℝ (Fu τ x) (w x) := by
    intro τ hτ x
    have hc : max 0 (min τ T') = τ :=
      (SolutionConstruction.uniqueness_lipschitz_auxClamp T' hT'.le τ).2
        ⟨hs₁.trans hτ.1, hτ.2.trans hs₂⟩
    rw [hFu, hc, ← s_unq_4_auxSumInner]
    simp only [s_unq_4_auxFuComp]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hdiff : ∫ τ in s₁..s₂,
      ((∫ x, ∑ i : Fin 3,
        ((∑ j : Fin 3, (u τ x) j * pd3 j (fun y ↦ (u τ y) i) x) - (fu τ x) i) * (w x) i) -
      (∫ x, ∑ i : Fin 3,
        ((∑ j : Fin 3, (u' τ x) j * pd3 j (fun y ↦ (u' τ y) i) x) - (fu τ x) i) * (w x) i)) =
      ∫ τ in s₁..s₂, ∫ x, inner ℝ (Fu τ x) (w x) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hs] at hτ
    have h1 := hI τ ⟨hs₁.trans hτ.1, hτ.2.trans hs₂⟩
    have h2 := hI' τ ⟨hs₁.trans hτ.1, hτ.2.trans hs₂⟩
    dsimp only
    rw [← integral_sub h1 h2]
    exact integral_congr_ae (Eventually.of_forall (hpt τ hτ))
  have hfub := SolutionConstruction.uniq_fubini_pairing Fu w s₁ s₂ G hs hFm
    (fun τ hτ ↦ hF2 τ ⟨hs₁.trans hτ.1, hτ.2.trans hs₂⟩) hw2
  have hA : ∀ s ∈ Icc 0 T', (∫ x, ∑ i : Fin 3, (u' s x) i * (w x) i) -
      (∫ x, ∑ i : Fin 3, (u s x) i * (w x) i) = ∫ x, inner ℝ (u' s x - u s x) (w x) := by
    intro s hs
    rw [← integral_sub (SolutionConstruction.integrable_sum_mul_of_hasCompactSupport _ _
        (hM' s hs).2.1.continuous hwc hwsupp)
      (SolutionConstruction.integrable_sum_mul_of_hasCompactSupport _ _
        (hM s hs).2.1.continuous hwc hwsupp)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← s_unq_4_auxSumInner, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.sub_apply]
    ring
  have hΦ2 :=
    (SolutionConstruction.uniq_minkowski_L2 Fu s₁ s₂ G hs ?hG hFm (fun τ hτ ↦
        hF2 τ ⟨hs₁.trans hτ.1, hτ.2.trans hs₂⟩)).1
  case hG => exact le_trans ENNReal.toReal_nonneg (hF2 s₁ hs₁T).2
  have hint1 : Integrable (fun x ↦
      inner ℝ (u' s₂ x - u s₂ x - (u' s₁ x - u s₁ x)) (w x)) volume := by
    have hm : MemLp (fun x ↦ u' s₂ x - u s₂ x - (u' s₁ x - u s₁ x)) 2 volume :=
      ((hM' s₂ hs₂T).2.2.1.sub (hM s₂ hs₂T).2.2.1).sub ((hM' s₁ hs₁T).2.2.1.sub (hM s₁ hs₁T).2.2.1)
    exact (SolutionConstruction.integrable_inner_and_abs_integral_inner_le _ _ hm hw2).1
  have hint2 : Integrable (fun x ↦ inner ℝ (∫ τ in s₁..s₂, Fu τ x) (w x)) volume :=
    (SolutionConstruction.integrable_inner_and_abs_integral_inner_le _ _ hΦ2 hw2).1
  have hsplit : ∫ x, inner ℝ (u' s₂ x - u s₂ x - (u' s₁ x - u s₁ x) - ∫ τ in s₁..s₂, Fu τ x) (w x) =
      (∫ x, inner ℝ (u' s₂ x - u s₂ x - (u' s₁ x - u s₁ x)) (w x)) -
      ∫ x, inner ℝ (∫ τ in s₁..s₂, Fu τ x) (w x) := by
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [inner_sub_left]
  have hint3 : ∀ s ∈ Icc 0 T', Integrable (fun x ↦ inner ℝ (u' s x - u s x) (w x)) volume :=
    fun s hs ↦
      (SolutionConstruction.integrable_inner_and_abs_integral_inner_le _ _
        ((hM' s hs).2.2.1.sub (hM s hs).2.2.1) hw2).1
  have hL : ∫ x, inner ℝ (u' s₂ x - u s₂ x - (u' s₁ x - u s₁ x)) (w x) =
      (∫ x, inner ℝ (u' s₂ x - u s₂ x) (w x)) - ∫ x, inner ℝ (u' s₁ x - u s₁ x) (w x) := by
    rw [← integral_sub (hint3 s₂ hs₂T) (hint3 s₁ hs₁T)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [inner_sub_left]
  rw [hsplit, hL, ← hA s₂ hs₂T, ← hA s₁ hs₁T, hfub, ← hdiff, intervalIntegral.integral_sub hII hII']
  linarith [hE, hE']

/-- The projected identity: the increment of `V = u' - u` between two times, paired with `V` at a
third time, equals the time integral of the convective difference paired with it. -/
private theorem s_unq_4_auxUIncr (T' : ℝ) (hT' : 0 < T')
    (u u' : ℝ → R3 → R3) (fu : ℝ → R3 → R3)
    (hfu : ContinuousOn (fun z : ℝ × R3 ↦ fu z.1 z.2) (Icc 0 T' ×ˢ univ))
    (h : InLipschitzClass3 T' u fu) (h' : InLipschitzClass3 T' u' fu)
    (Fu : ℝ → R3 → R3) (hFu : ∀ τ x, Fu τ x =
      (∑ i : Fin 3,
        (-((∑ j : Fin 3, (u' (max 0 (min τ T')) x) j * pd3 j (fun y ↦
          (u' (max 0 (min τ T')) y) i) x) -
      (∑ j : Fin 3, (u (max 0 (min τ T')) x) j * pd3 j (fun y ↦
        (u (max 0 (min τ T')) y) i) x))) • e3 i))
    (G : ℝ) (hFm : Measurable (Function.uncurry Fu))
    (hF2 : ∀ τ ∈ Icc 0 T', MemLp (Fu τ) 2 volume ∧ (eLpNorm (Fu τ) 2 volume).toReal ≤ G)
    (Vu : ℝ → R3 → R3) (hVu : ∀ s x, Vu s x = u' (max 0 (min s T')) x - u (max 0 (min s T')) x) :
    ∀ s₁ s₂ s₃ : ℝ, s₁ ∈ Icc 0 T' → s₂ ∈ Icc 0 T' → s₃ ∈ Icc 0 T' → s₁ ≤ s₂ →
      ∫ x, inner ℝ (Vu s₂ x - Vu s₁ x) (Vu s₃ x) = ∫ x,
        inner ℝ (∫ τ in s₁..s₂, Fu τ x) (Vu s₃ x) := by
  intro s₁ s₂ s₃ hs₁ hs₂ hs₃ hs
  obtain ⟨-, -, M, hM⟩ := s_unq_4_auxReg T' u fu h
  obtain ⟨-, -, M', hM'⟩ := s_unq_4_auxReg T' u' fu h'
  have hV : ∀ s ∈ Icc 0 T', (Vu s) = fun x ↦ u' s x - u s x := fun s hs ↦ by grind
  have hfacts : ∀ s ∈ Icc 0 T', LipschitzWith (M' + M) (fun x ↦ u' s x - u s x) ∧
      MemLp (fun x ↦ u' s x - u s x) 2 volume ∧
      (∀ᵐ x ∂(volume : Measure R3), div3 (fun x ↦ u' s x - u s x) x = 0) := fun s hs ↦
    ⟨(hM' s hs).2.1.sub (hM s hs).2.1,
     (hM' s hs).2.2.1.sub (hM s hs).2.2.1,
     s_unq_4_auxDivSub (u s) (u' s) M M' (hM s hs).2.1 (hM' s hs).2.1 (h.divFree s hs)
       (h'.divFree s hs)⟩
  have hΦ2 :=
    (SolutionConstruction.uniq_minkowski_L2 Fu s₁ s₂ G hs
      (le_trans ENNReal.toReal_nonneg (hF2 s₁ hs₁).2) hFm
    (fun τ hτ ↦ hF2 τ ⟨hs₁.1.trans hτ.1, hτ.2.trans hs₂.2⟩)).1
  rw [hV s₁ hs₁, hV s₂ hs₂, hV s₃ hs₃]
  refine s_unq_4_auxHodge _ _ _ _ (M' + M) (M' + M) (M' + M) (hfacts s₁ hs₁).1
    (hfacts s₂ hs₂).1 (hfacts s₃ hs₃).1 (hfacts s₁ hs₁).2.1 (hfacts s₂ hs₂).2.1 hΦ2
      (hfacts s₃ hs₃).2.1
    (hfacts s₁ hs₁).2.2 (hfacts s₂ hs₂).2.2 (hfacts s₃ hs₃).2.2 fun Ψ hΨ hcΨ ↦ ?_
  obtain ⟨hcC, hcK, hcd⟩ := s_unq_4_aux_curlTest Ψ hΨ hcΨ
  exact s_unq_4_auxUorth T' hT' u u' fu hfu h h' Fu hFu G hFm hF2 s₁ s₂ hs₁.1 hs
    hs₂.2 (curl3 Ψ) hcC hcK hcd

/-- The components of a Lipschitz, square integrable field are Lipschitz and square integrable. -/
private theorem s_unq_4_auxEnergy_comp (u : R3 → R3) (K : NNReal) (hu : LipschitzWith K u)
    (h2 : MemLp u 2 volume) (i : Fin 3) :
    LipschitzWith K (fun y ↦ (u y) i) ∧ MemLp (fun y ↦ (u y) i) 2 volume := by
  have hl : LipschitzWith K (fun y ↦ (u y) i) := LipschitzWith.of_dist_le_mul fun x y ↦
    (PiLp.dist_apply_le (u x) (u y) i).trans (hu.dist_le_mul x y)
  exact ⟨hl, h2.of_le hl.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]; exact s_cyl_0_aux_coord_le (u x) i)⟩

/-- The energy inequality: twice the pairing of the convective difference with `u₂ - u₁` is at most
`6 M ‖u₂ - u₁‖²`, for `M`-Lipschitz fields with `u₂` divergence-free. -/
theorem s_unq_4_auxEnergy (M : NNReal) (u₁ u₂ : R3 → R3)
    (hu₁ : LipschitzWith M u₁) (hu₂ : LipschitzWith M u₂)
    (hu₁2 : MemLp u₁ 2 volume) (hu₂2 : MemLp u₂ 2 volume)
    (hdiv₂ : ∀ᵐ x ∂(volume : Measure R3), div3 u₂ x = 0) :
    2 *
      (∫ x, ∑ i : Fin 3,
        (-((∑ j : Fin 3, (u₂ x) j * pd3 j (fun y ↦ (u₂ y) i) x) -
          (∑ j : Fin 3, (u₁ x) j * pd3 j (fun y ↦ (u₁ y) i) x))) * ((u₂ x) i - (u₁ x) i))
      ≤ (6 * (M : ℝ)) * ∫ x, ∑ i : Fin 3, ((u₂ x) i - (u₁ x) i) ^ 2 := by
  have hc1 := fun i ↦ s_unq_4_auxEnergy_comp u₁ M hu₁ hu₁2 i
  have hc2 := fun i ↦ s_unq_4_auxEnergy_comp u₂ M hu₂ hu₂2 i
  have hM0 : (0 : ℝ) ≤ M := M.val_nonneg
  have hpm : ∀ (g : R3 → ℝ) (j : Fin 3), Measurable (pd3 j g) := fun g j ↦
    measurable_fderiv_apply_const ℝ g (e3 j)
  have hdl : ∀ i : Fin 3, LipschitzWith (M + M) (fun y ↦ (u₂ y) i - (u₁ y) i) := fun i ↦
    (hc2 i).1.sub (hc1 i).1
  have hdm : ∀ i : Fin 3, MemLp (fun y ↦ (u₂ y) i - (u₁ y) i) 2 volume :=
    fun i ↦ (hc2 i).2.sub (hc1 i).2
  have hT : ∀ i : Fin 3, ∫ x,
      ((u₂ x) 0 * pd3 0 (fun y ↦ (u₂ y) i - (u₁ y) i) x +
        (u₂ x) 1 * pd3 1 (fun y ↦ (u₂ y) i - (u₁ y) i) x
      + (u₂ x) 2 * pd3 2 (fun y ↦ (u₂ y) i - (u₁ y) i) x) * ((u₂ x) i - (u₁ x) i) = 0 := fun i ↦
    s_unq_4_aux_transport u₂ (fun y ↦ (u₂ y) i - (u₁ y) i) M (M + M) hu₂ (hdl i) hu₂2 (hdm i) hdiv₂
  have hD : ∀ᵐ x ∂(volume : Measure R3), (∀ i, DifferentiableAt ℝ (fun y ↦ (u₁ y) i) x) ∧
      (∀ i, DifferentiableAt ℝ (fun y ↦ (u₂ y) i) x) := by
    have h1 := fun i ↦ (hc1 i).1.ae_differentiableAt_of_real (μ := (volume : Measure R3))
    have h2 := fun i ↦ (hc2 i).1.ae_differentiableAt_of_real (μ := (volume : Measure R3))
    filter_upwards [h1 0, h1 1, h1 2, h2 0, h2 1, h2 2] with x h10 h11 h12 h20 h21 h22
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · exact h10
      · exact h11
      · exact h12
    · fin_cases i
      · exact h20
      · exact h21
      · exact h22
  have hP : ∀ᵐ x ∂(volume : Measure R3),
      (∑ i : Fin 3,
        (-((∑ j : Fin 3, (u₂ x) j * pd3 j (fun y ↦ (u₂ y) i) x) -
          (∑ j : Fin 3, (u₁ x) j * pd3 j (fun y ↦ (u₁ y) i) x))) * ((u₂ x) i - (u₁ x) i))
      = -(∑ i : Fin 3, ((u₂ x) 0 * pd3 0 (fun y ↦ (u₂ y) i - (u₁ y) i) x +
        (u₂ x) 1 * pd3 1 (fun y ↦ (u₂ y) i - (u₁ y) i) x
          + (u₂ x) 2 * pd3 2 (fun y ↦ (u₂ y) i - (u₁ y) i) x) * ((u₂ x) i - (u₁ x) i))
        + -(∑ i : Fin 3, ∑ j : Fin 3, ((u₂ x) j - (u₁ x) j) * pd3 j (fun y ↦ (u₁ y) i) x *
          ((u₂ x) i - (u₁ x) i)) := by
    filter_upwards [hD] with x hx
    obtain ⟨h1, h2⟩ := hx
    have hs : ∀ i j, pd3 j (fun y ↦ (u₂ y) i - (u₁ y) i) x
        = pd3 j (fun y ↦ (u₂ y) i) x - pd3 j (fun y ↦ (u₁ y) i) x :=
      fun i j ↦ s_pot_8_auxA3 _ _ x (h2 i) (h1 i) j
    simp only [Fin.sum_univ_three, Fin.isValue, hs]
    ring
  have hI := SolutionConstruction.integrable_mul_mul_of_memLp_two (n := 3)
  have iT : ∀ i : Fin 3, Integrable (fun x ↦
      ((u₂ x) 0 * pd3 0 (fun y ↦ (u₂ y) i - (u₁ y) i) x +
        (u₂ x) 1 * pd3 1 (fun y ↦ (u₂ y) i - (u₁ y) i) x
      + (u₂ x) 2 * pd3 2 (fun y ↦ (u₂ y) i - (u₁ y) i) x) * ((u₂ x) i - (u₁ x) i)) volume := by
    intro i
    refine (((hI _ _ _ _ (hc2 0).2 (hdm i) (hpm _ 0) (fun x ↦
        s_unq_4_auxPdBoundS _ (hdl i) x 0)).add
      (hI _ _ _ _ (hc2 1).2 (hdm i) (hpm _ 1) (fun x ↦ s_unq_4_auxPdBoundS _ (hdl i) x 1))).add
      (hI _ _ _ _ (hc2 2).2 (hdm i) (hpm _ 2) (fun x ↦ s_unq_4_auxPdBoundS _ (hdl i) x 2))).congr ?_
    exact Eventually.of_forall fun x ↦ by simp only [Pi.add_apply]; ring
  have iTs : Integrable (fun x ↦
      ∑ i : Fin 3, ((u₂ x) 0 * pd3 0 (fun y ↦ (u₂ y) i - (u₁ y) i) x +
        (u₂ x) 1 * pd3 1 (fun y ↦ (u₂ y) i - (u₁ y) i) x
      + (u₂ x) 2 * pd3 2 (fun y ↦ (u₂ y) i - (u₁ y) i) x) * ((u₂ x) i - (u₁ x) i)) volume :=
    integrable_finsetSum _ fun i _ ↦ iT i
  have iGij : ∀ i j : Fin 3,
      Integrable (fun x ↦ ((u₂ x) j - (u₁ x) j) * pd3 j (fun y ↦ (u₁ y) i) x *
        ((u₂ x) i - (u₁ x) i)) volume :=
    fun i j ↦ hI _ _ _ _ (hdm j) (hdm i) (hpm _ j) (fun x ↦ s_unq_4_auxPdBoundS _ (hc1 i).1 x j)
  have iG : Integrable (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      ((u₂ x) j - (u₁ x) j) * pd3 j (fun y ↦ (u₁ y) i) x * ((u₂ x) i - (u₁ x) i)) volume :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ iGij i j
  have iS : Integrable (fun x ↦ ∑ i : Fin 3, ((u₂ x) i - (u₁ x) i) ^ 2) volume :=
    integrable_finsetSum _ fun i _ ↦ (hdm i).integrable_sq
  have hIP :
      (∫ x, ∑ i : Fin 3,
        (-((∑ j : Fin 3, (u₂ x) j * pd3 j (fun y ↦ (u₂ y) i) x) -
          (∑ j : Fin 3, (u₁ x) j * pd3 j (fun y ↦ (u₁ y) i) x))) * ((u₂ x) i - (u₁ x) i))
      = -∫ x, ∑ i : Fin 3, ∑ j : Fin 3, ((u₂ x) j - (u₁ x) j) * pd3 j (fun y ↦ (u₁ y) i) x *
        ((u₂ x) i - (u₁ x) i) := by
    have iTs' : Integrable (fun x ↦
        -(∑ i : Fin 3, ((u₂ x) 0 * pd3 0 (fun y ↦ (u₂ y) i - (u₁ y) i) x +
          (u₂ x) 1 * pd3 1 (fun y ↦ (u₂ y) i - (u₁ y) i) x
      + (u₂ x) 2 * pd3 2 (fun y ↦ (u₂ y) i - (u₁ y) i) x) * ((u₂ x) i -
        (u₁ x) i))) volume := iTs.neg
    have iG' : Integrable (fun x ↦
        -(∑ i : Fin 3, ∑ j : Fin 3, ((u₂ x) j - (u₁ x) j) * pd3 j (fun y ↦ (u₁ y) i) x *
          ((u₂ x) i - (u₁ x) i))) volume := iG.neg
    rw [integral_congr_ae hP, integral_add iTs' iG', integral_neg, integral_neg,
      integral_finsetSum _ fun i _ ↦ iT i]
    simp only [hT, Finset.sum_const_zero, neg_zero, zero_add]
  rw [hIP, ← integral_neg, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono (iG.neg.const_mul 2) (iS.const_mul _) ?_
  intro x
  have hb := fun i j ↦ s_unq_4_auxPdBoundS (fun y ↦ (u₁ y) i) (hc1 i).1 x j
  have e :=
    fun i j ↦
        abs_le.mp (SolutionConstruction.abs_two_mul_mul_mul_le ((u₂ x) j - (u₁ x) j)
          ((u₂ x) i - (u₁ x) i) _ _ (hb i j))
  dsimp only
  simp only [Fin.sum_univ_three, Fin.isValue]
  have e00 := e 0 0; have e01 := e 0 1; have e02 := e 0 2
  have e10 := e 1 0; have e11 := e 1 1; have e12 := e 1 2
  have e20 := e 2 0; have e21 := e 2 1; have e22 := e 2 2
  linarith [e00.1, e00.2, e01.1, e01.2, e02.1, e02.2, e10.1, e10.2, e11.1, e11.2, e12.1, e12.2,
    e20.1, e20.2, e21.1, e21.2, e22.1, e22.2,
    mul_nonneg hM0 (sq_nonneg ((u₂ x) 0 - (u₁ x) 0)),
      mul_nonneg hM0 (sq_nonneg ((u₂ x) 1 - (u₁ x) 1)),
    mul_nonneg hM0 (sq_nonneg ((u₂ x) 2 - (u₁ x) 2))]

/-- Uniqueness in the Lipschitz class: two flows `u`, `u'` in `InLipschitzClass3` on `[0, T']` with
the same continuous force and the same initial value agree on `[0, T']`. -/
theorem uniqueness_lipschitz3 (T' : ℝ) (hT' : 0 < T')
    (u u' f : ℝ → R3 → R3)
    (hf : ContinuousOn (fun z : ℝ × R3 ↦ f z.1 z.2) (Icc 0 T' ×ˢ univ))
    (h : InLipschitzClass3 T' u f) (h' : InLipschitzClass3 T' u' f) (h0 : u' 0 = u 0) :
    ∀ t ∈ Icc 0 T', u' t = u t := by
  obtain ⟨hcu, -, M, hM⟩ := s_unq_4_auxReg T' u f h
  obtain ⟨hcu', -, M', hM'⟩ := s_unq_4_auxReg T' u' f h'
  have hT0 : (0 : ℝ) ≤ T' := hT'.le
  have h0T : (0 : ℝ) ∈ Icc 0 T' := ⟨le_rfl, hT0⟩
  have hcI : ∀ τ : ℝ, max 0 (min τ T') ∈ Icc 0 T' :=
    fun τ ↦ (SolutionConstruction.uniqueness_lipschitz_auxClamp T' hT0 τ).1
  have hcid : ∀ τ ∈ Icc 0 T', max 0 (min τ T') = τ := fun τ hτ ↦
    (SolutionConstruction.uniqueness_lipschitz_auxClamp T' hT0 τ).2 hτ
  set Mx : NNReal := max M M'
  set Eb : ℝ := max (M : ℝ) (M' : ℝ)
  have hLu : ∀ τ, LipschitzWith Mx (u (max 0 (min τ T'))) := fun τ ↦
    (hM _ (hcI τ)).2.1.weaken (le_max_left _ _)
  have hLu' : ∀ τ, LipschitzWith Mx (u' (max 0 (min τ T'))) := fun τ ↦
    (hM' _ (hcI τ)).2.1.weaken (le_max_right _ _)
  have h2u : ∀ τ, MemLp (u (max 0 (min τ T'))) 2 volume ∧
      (eLpNorm (u (max 0 (min τ T'))) 2 volume).toReal ≤ Eb := fun τ ↦
    ⟨(hM _ (hcI τ)).2.2.1, (hM _ (hcI τ)).2.2.2.trans (le_max_left _ _)⟩
  have h2u' : ∀ τ, MemLp (u' (max 0 (min τ T'))) 2 volume ∧
      (eLpNorm (u' (max 0 (min τ T'))) 2 volume).toReal ≤ Eb := fun τ ↦
    ⟨(hM' _ (hcI τ)).2.2.1, (hM' _ (hcI τ)).2.2.2.trans (le_max_right _ _)⟩
  have hU := s_unq_4_auxClampCont T' hT0 u hcu
  have hU' := s_unq_4_auxClampCont T' hT0 u' hcu'
  obtain ⟨Fu, hFu⟩ : ∃ Fu : ℝ → R3 → R3, ∀ τ x, Fu τ x =
      (∑ i : Fin 3,
        (-((∑ j : Fin 3, (u' (max 0 (min τ T')) x) j * pd3 j (fun y ↦
          (u' (max 0 (min τ T')) y) i) x) -
      (∑ j : Fin 3, (u (max 0 (min τ T')) x) j * pd3 j (fun y ↦ (u (max 0 (min τ T')) y) i) x))) •
        e3 i) :=
    ⟨fun τ x ↦
        (∑ i : Fin 3,
          (-((∑ j : Fin 3, (u' (max 0 (min τ T')) x) j * pd3 j (fun y ↦
            (u' (max 0 (min τ T')) y) i) x) -
        (∑ j : Fin 3, (u (max 0 (min τ T')) x) j * pd3 j (fun y ↦ (u (max 0 (min τ T')) y) i) x))) •
          e3 i), fun _ _ ↦ rfl⟩
  obtain ⟨Vu, hVu⟩ : ∃ Vu : ℝ → R3 → R3, ∀ s x, Vu s x = u' (max 0 (min s T')) x -
      u (max 0 (min s T')) x :=
    ⟨fun s x ↦ u' (max 0 (min s T')) x - u (max 0 (min s T')) x, fun _ _ ↦ rfl⟩
  have hFu_eq : Fu = fun τ x ↦
      (∑ i : Fin 3,
        (-((∑ j : Fin 3, (u' (max 0 (min τ T')) x) j * pd3 j (fun y ↦
          (u' (max 0 (min τ T')) y) i) x) -
      (∑ j : Fin 3, (u (max 0 (min τ T')) x) j * pd3 j (fun y ↦ (u (max 0 (min τ T')) y) i) x))) •
        e3 i) := funext fun τ ↦ funext fun x ↦ hFu τ x
  have hVu_eq : Vu = fun s x ↦ u' (max 0 (min s T')) x - u (max 0 (min s T')) x :=
    funext fun s ↦ funext fun x ↦ hVu s x
  have hFm : Measurable (Function.uncurry Fu) := by
    rw [hFu_eq]
    exact s_unq_4_auxFuMeas (fun τ ↦ u (max 0 (min τ T'))) (fun τ ↦ u' (max 0 (min τ T'))) hU hU'
  have hVum : Measurable (Function.uncurry Vu) := by
    rw [hVu_eq]; exact (hU'.sub hU).measurable
  have hGu : ∀ τ ∈ Icc 0 T', MemLp (Fu τ) 2 volume ∧
      (eLpNorm (Fu τ) 2 volume).toReal ≤ (18 * Mx) * Eb := by
    intro τ _
    have hm : AEStronglyMeasurable (Fu τ) volume := (hFm.of_uncurry_left).aestronglyMeasurable
    have he : Fu τ = fun x ↦
        (∑ i : Fin 3,
          (-((∑ j : Fin 3, (u' (max 0 (min τ T')) x) j * pd3 j (fun y ↦
            (u' (max 0 (min τ T')) y) i) x) -
        (∑ j : Fin 3, (u (max 0 (min τ T')) x) j * pd3 j (fun y ↦ (u (max 0 (min τ T')) y) i) x))) •
          e3 i) := funext (hFu τ)
    rw [he] at hm ⊢
    exact s_unq_4_auxFuL2 Eb _ _ (hLu τ) (hLu' τ) (h2u τ).1 (h2u' τ).1 (h2u τ).2 (h2u' τ).2 hm
  have hBu : ∀ τ ∈ Icc 0 T', MemLp (Vu τ) 2 volume ∧
      (eLpNorm (Vu τ) 2 volume).toReal ≤ Eb + Eb := by
    intro τ _
    rw [show Vu τ = fun x ↦ u' (max 0 (min τ T')) x - u (max 0 (min τ T')) x from funext (hVu τ)]
    exact SolutionConstruction.memLp_two_sub_le _ _ _ _ (h2u' τ).1 (h2u τ).1
        (h2u' τ).2 (h2u τ).2
  have hincrU := s_unq_4_auxUIncr T' hT' u u' f hf h h' Fu hFu _ hFm hGu Vu hVu
  obtain ⟨hIu, hEu⟩ := SolutionConstruction.integral_norm_sq_sub_eq_of_inner_increment Vu
      Fu T' (Eb + Eb)
      ((18 * Mx) * Eb)
    (by positivity) hVum hFm hBu hGu hincrU
  have hineq : ∀ τ ∈ Icc 0 T', 2 * (∫ x, inner ℝ (Fu τ x) (Vu τ x)) ≤
      (6 * (Mx : ℝ)) * ∫ x, ‖Vu τ x‖ ^ 2 := by
    intro τ hτ
    have l1 := hLu τ; have l2 := hLu' τ
    rw [hcid τ hτ] at l1 l2
    have hE5 := s_unq_4_auxEnergy Mx (u τ) (u' τ) l1 l2 (hM τ hτ).2.2.1 (hM' τ hτ).2.2.1
        (h'.divFree τ hτ)
    have eFu : ∀ x, inner ℝ (Fu τ x) (Vu τ x) =
        ∑ i : Fin 3,
          (-((∑ j : Fin 3, (u' τ x) j * pd3 j (fun y ↦ (u' τ y) i) x) -
            (∑ j : Fin 3, (u τ x) j * pd3 j (fun y ↦ (u τ y) i) x))) *
          ((u' τ x) i - (u τ x) i) := by
      intro x
      rw [← s_unq_4_auxSumInner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hFu, hVu, hcid τ hτ, s_unq_4_auxFuComp, PiLp.sub_apply]
    have eVu : ∀ x, ‖Vu τ x‖ ^ 2 = ∑ i : Fin 3, ((u' τ x) i - (u τ x) i) ^ 2 := by
      intro x
      rw [hVu, hcid τ hτ, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    simp_rw [eFu, eVu]
    exact hE5
  have hyu : ∀ s ∈ Icc 0 T', 0 ≤ ∫ x, ‖Vu s x‖ ^ 2 :=
    fun _ _ ↦ integral_nonneg fun _ ↦ by positivity
  have hVu0 : (∫ x, ‖Vu 0 x‖ ^ 2) = 0 := by
    have : ∀ x, Vu 0 x = 0 := fun x ↦ by rw [hVu, hcid 0 h0T, h0, sub_self]
    simp [this]
  have hconc := SolutionConstruction.eq_zero_of_energy_increment T' (6 * (Mx : ℝ))
    (fun s ↦ ∫ x, ‖Vu s x‖ ^ 2) (fun τ ↦ ∫ x, inner ℝ (Fu τ x) (Vu τ x)) hyu hIu hEu hVu0 hineq
  intro t ht
  have hzu := hconc t ht
  have key_u : (fun x ↦ u' t x - u t x) = fun _ ↦ (0 : R3) := by
    have hm : MemLp (fun x ↦ u' t x - u t x) 2 volume := (hM' t ht).2.2.1.sub (hM t ht).2.2.1
    have hint : Integrable (fun x ↦ ‖u' t x - u t x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
    have hz : (∫ x, ‖u' t x - u t x‖ ^ 2) = 0 := by
      rw [← hzu]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      beta_reduce
      rw [hVu, hcid t ht]
    have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg ‖u' t x - u t x‖) hint).1 hz
    have hae' : (fun x ↦ u' t x - u t x) =ᵐ[volume] fun _ ↦ (0 : R3) := by
      filter_upwards [hae] with x hx
      simpa using hx
    exact (Continuous.ae_eq_iff_eq (μ := volume)
      ((hM' t ht).2.1.continuous.sub (hM t ht).2.1.continuous) continuous_const).1 hae'
  funext x
  have := congr_fun key_u x
  exact sub_eq_zero.1 this

end Ring3D
end EulerBlowup
