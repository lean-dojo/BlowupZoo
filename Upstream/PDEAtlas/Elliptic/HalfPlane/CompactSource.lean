module

public import Upstream.PDEAtlas.Elliptic.HalfPlane.CompactStream
public import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.QuadrantSymmetrization
import PDE.FDeriv.Laplacian.Congruence
import PDE.FDeriv.Laplacian.Regularity
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import PDE.FDeriv.PartialDeriv.WithinVanishing

/-!
# Two-power bounds for the interior source of a compact odd stream

## Motivation
Does a local power bound on just the positive quadrant suffice for the compact origin formula?

## The idea
Take a compact smooth representative of the stream. Its continuous source is odd in the open
half-plane by invariance of the Laplacian; continuity gives parity on the wall as well. Reflect
the local bound, use vanishing on the axis, and bound the nonsingular weights by compactness.

## Main results
* `GreenFunction.exists_compact_odd_source_of_local_power` (all): a compact continuous source
  with the two-power bound that agrees with the physical Laplacian throughout the interior.

## Relations
Uses `GreenFunction.exists_compact_extension_with_laplacian` and
`PDE.laplacianWithin_coordinateReflection_of_odd`.

## What stays open
The resulting bound can depend on the support of the stream.
-/

@[expose] public noncomputable section

open Set Filter Topology PDE.Common SobolevSpace

namespace GreenFunction

/-- The interior source of a compact tangentially odd stream has a continuous compact
representative, odd even on the wall. A positive order of vanishing in the inner quadrant
gives the two weights of the mixed-jet estimate for every positive exterior exponent. -/
theorem exists_compact_odd_source_of_local_power {u : ℝ^2 → ℝ}
    (hu : ContDiffOn ℝ 2 u (closure (HalfSpace.upper 2))) (hc : HasCompactSupport u)
    (hodd : ∀ y : ℝ^2, 0 < y 1 → u (coordinateReflection 0 y) = -u y)
    {a b R C : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R)
    (hnear : ∀ y ∈ quadrant, ‖y‖ < R → |-PDE.laplacian u y| ≤ C * ‖y‖ ^ a) :
    ∃ F : ℝ^2 → ℝ, Continuous F ∧ HasCompactSupport F ∧
      EqOn F (fun y ↦ -PDE.laplacian u y) (HalfSpace.upper 2) ∧
      (∀ y : ℝ^2, 0 ≤ y 1 → F (coordinateReflection 0 y) = -F y) ∧
      ∃ M : ℝ, ∀ y : ℝ^2, 0 < y 1 → |F y| * (‖y‖ ^ (-a) + ‖y‖ ^ b) ≤ M := by
  obtain ⟨ext, hreg, hsupp, _, heq⟩ := exists_compact_extension_with_laplacian hu hc
    (f := fun y ↦ -PDE.laplacian u y) (fun _ _ ↦ rfl)
  let F := fun y ↦ -PDE.laplacian ext y
  change EqOn F _ _ at heq
  have hF : Continuous F := (hreg.coordinate_laplacian (k := 0) (by norm_num)).continuous.neg
  have hFc : HasCompactSupport F := hsupp.coordinate_laplacian.neg
  have hU := HalfSpace.isOpen_upper 2
  have hu' := hu.mono (subset_closure (s := HalfSpace.upper 2))
  have href (y : ℝ^2) : (coordinateReflection 0 y) 1 = y 1 :=
    coordinateReflection_apply_of_ne 0 1 (by decide) y
  have hmaps (y : ℝ^2) (hy : y ∈ HalfSpace.upper 2) :
      coordinateReflection 0 y ∈ HalfSpace.upper 2 := by
    change 0 < (coordinateReflection 0 y) 1; rwa [href]
  have hlap (y : ℝ^2) (hy : y ∈ HalfSpace.upper 2) := PDE.laplacianWithin_eq_laplacian
    ((hu' y hy).contDiffAt (hU.mem_nhds hy)) hU.uniqueDiffOn hy
  have hp : EqOn (F ∘ coordinateReflection 0) (-F) (HalfSpace.upper 2) := by
    intro y hy
    have h := PDE.laplacianWithin_coordinateReflection_of_odd hmaps hodd hU.uniqueDiffOn hu' hy
    rw [hlap _ (hmaps y hy), hlap _ hy] at h
    change F (coordinateReflection 0 y) = -F y
    rw [heq (hmaps y hy), heq hy]; exact congrArg Neg.neg h
  have hclosed := hp.closure (hF.comp (coordinateReflectionLinearIsometryEquiv 0).continuous) hF.neg
  rw [HalfSpace.closure_upper_two] at hclosed
  refine ⟨F, hF, hFc, heq, fun y hy ↦ hclosed hy, ?_⟩
  obtain ⟨B, hB⟩ := hF.bounded_above_of_compact_support hFc
  have hcont : Continuous (fun y : ℝ^2 ↦ |F y| * ‖y‖ ^ b) :=
    hF.abs.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hb.le)
  obtain ⟨D, hD⟩ := hcont.bounded_above_of_compact_support (hFc.abs.mul_right)
  refine ⟨max (max C 0) (B * R ^ (-a)) + D, fun y hy ↦ ?_⟩
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr fun he ↦ by simp [he] at hy
  rw [mul_add]
  apply add_le_add _ ((le_abs_self _).trans (hD y))
  by_cases hin : ‖y‖ < R
  · apply le_trans _ (le_max_left ..)
    rw [Real.rpow_neg hr.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hr _)]
    have hpos (z : ℝ^2) (hz : z ∈ quadrant) (hzR : ‖z‖ < R) :
        |F z| ≤ C * ‖z‖ ^ a := by rw [heq hz.2]; exact hnear z hz hzR
    rcases lt_trichotomy 0 (y 0) with h | h | h
    · exact (hpos y ⟨h, hy⟩ hin).trans (by gcongr; exact le_max_left ..)
    · have hfix := (coordinateReflection_eq_self_iff 0 y).2 h.symm
      have hzero := hp (show y ∈ HalfSpace.upper 2 from hy)
      change F (coordinateReflection 0 y) = -F y at hzero
      rw [hfix] at hzero
      rw [show F y = 0 by linarith, abs_zero]; positivity
    · have hneg := hpos (coordinateReflection 0 y)
          ⟨by simpa [coordinateReflection_apply_same] using h, by rwa [href]⟩
          (by simpa only [norm_coordinateReflection] using hin)
      rw [show F (coordinateReflection 0 y) = -F y from hp hy, abs_neg,
        norm_coordinateReflection] at hneg
      exact hneg.trans (by gcongr; exact le_max_left ..)
  · apply le_trans _ (le_max_right ..)
    exact mul_le_mul (hB y) (Real.rpow_le_rpow_of_nonpos hR (le_of_not_gt hin) (by linarith))
      (Real.rpow_nonneg hr.le _) ((norm_nonneg _).trans (hB y))

open MeasureTheory in
/-- Two source integrands supported within a common radius of the quadrant have equal
integrals on the quadrant and the enclosing closed square if they agree inside that radius.
The axes are null; no boundary values or separate integrability are required. -/
theorem setIntegral_quadrant_eq_closedBox {F G : ℝ^2 → ℝ} {A L : ℝ}
    (hAL : A ≤ L) (hF : ∀ y ∈ quadrant, A < ‖y‖ → F y = 0)
    (hG : ∀ y ∈ quadrant, A < ‖y‖ → G y = 0)
    (he : ∀ y ∈ quadrant, ‖y‖ ≤ A → F y = G y) :
    ∫ y in quadrant, F y = ∫ y in (fun y : ℝ^2 ↦ y.ofLp) ⁻¹' Icc (fun _ ↦ 0) (fun _ ↦ L), G y := by
  classical
  let Q := (fun y : ℝ^2 ↦ y.ofLp) ⁻¹' Icc (fun _ ↦ 0) (fun _ ↦ L)
  have hQ : MeasurableSet Q := ((EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.mpr
    isCompact_Icc).measurableSet
  have haxis (i : Fin 2) : ∀ᵐ y : ℝ^2, y i ≠ 0 := ae_iff.mpr (by
    simpa only [not_not] using volume_coordinate_eq_zero i)
  change ∫ y in quadrant, F y = ∫ y in Q, G y
  rw [← integral_indicator measurableSet_quadrant, ← integral_indicator hQ]
  apply integral_congr_ae
  filter_upwards [haxis 0, haxis 1] with y h₀ h₁
  by_cases hy : y ∈ quadrant
  · rw [indicator_of_mem hy]
    by_cases hA : ‖y‖ ≤ A
    · have hpos (i : Fin 2) : 0 ≤ y i := by
        fin_cases i
        · exact hy.1.le
        · exact hy.2.le
      have hbox : y ∈ Q := ⟨hpos, fun i ↦ ((le_abs_self _).trans
        (EuclideanSpace.abs_apply_le_norm y i)).trans (hA.trans hAL)⟩
      rw [indicator_of_mem hbox, he y hy hA]
    · rw [hF y hy (lt_of_not_ge hA)]; by_cases hbox : y ∈ Q
      · rw [indicator_of_mem hbox, hG y hy (lt_of_not_ge hA)]
      · rw [indicator_of_notMem hbox]
  · have hbox : y ∉ Q := fun h ↦
      hy ⟨lt_of_le_of_ne (h.1 0) h₀.symm, lt_of_le_of_ne (h.1 1) h₁.symm⟩
    rw [indicator_of_notMem hy, indicator_of_notMem hbox]

end GreenFunction
