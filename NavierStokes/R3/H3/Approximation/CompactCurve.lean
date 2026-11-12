/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.H3.Curve

/-!
# H³ curves from compactly supported smooth fields

A field smooth on a closed time slab whose slices are supported in a fixed compact set is a
continuous curve in `L²`, up to the endpoints of the slab. Applying this to every coordinate
derivative through order three gives an `H3Curve` (`h3CurveOfCompactSlab`), with the
weak jets supplied by the constant approximating sequence.

## Main results

* `continuous_compact_slices_toLp`: compactly supported smooth slices form a continuous `L²`
  curve.
* `h3CurveOfCompactSlab`: such a field is an `H3Curve` on the slab.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace NavierStokesR3.H3Comparison

open ProblemStatement H3Embedding H3Compact
open NavierStokes.PeriodicUniqueness (slab)

/-- A compactly supported smooth spacetime field gives a continuous curve in
the ordinary L² space, including closed time endpoints. -/
private theorem continuous_compact_slices_toLp {a b : ℝ} (hab : a < b)
    {u : VelocityField} {K : Set ℝ^3} (hK : IsCompact K)
    (hu : ContDiffOn ℝ ∞ u (slab a b))
    (hsupp : ∀ t ∈ Icc a b, tsupport (fun x ↦ u (t, x)) ⊆ K)
    {hm : ∀ t : Icc a b, MemLp (fun x ↦ u (t, x)) 2 volume} :
    Continuous (fun t : Icc a b ↦ (hm t).toLp (fun x ↦ u (t, x))) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let w : VelocityField := fun z ↦ u z - u (t, z.2)
  have hw : ContDiffOn ℝ ∞ w (slab a b) :=
    hu.sub (((hu.contDiff_prodMk_right t.property).comp contDiff_snd).contDiffOn)
  have hs : ∀ r ∈ Icc a b, tsupport (fun x ↦ w (r, x)) ⊆ K := by
    intro r hr
    exact (tsupport_sub _ _).trans (union_subset (hsupp r hr) (hsupp t t.property))
  have hc : Continuous (fun r : Icc a b ↦ Real.sqrt (squareEnergy (fun x ↦ w (r, x)))) :=
    continuousOn_iff_continuous_domRestrict.mp
      (partialWord_square_continuousOn hab hK hw hs []).sqrt
  have he (r : Icc a b) :
      ‖(hm r).toLp (fun x ↦ u (r, x)) - (hm t).toLp (fun x ↦ u (t, x))‖ =
        Real.sqrt (squareEnergy (fun x ↦ w (r, x))) := by
    have hp := squareEnergy_eq_norm_toLp ((hm r).sub (hm t))
    rw [MemLp.toLp_sub] at hp
    rw [show (fun x ↦ w (r, x)) = (fun x ↦ u (r, x)) - (fun x ↦ u (t, x)) from rfl,
      hp, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hc0 : Real.sqrt (squareEnergy (fun x ↦ w (t, x))) = 0 := by
    simp [w, squareEnergy]
  simp_rw [he]
  exact hc0 ▸ hc.continuousAt.tendsto

/-- A field smooth on a slab with compactly supported slices is an `H³` curve on the slab. -/
def h3CurveOfCompactSlab {a b : ℝ} (hab : a < b)
    {u : VelocityField} {K : Set ℝ^3} (hK : IsCompact K)
    (hu : ContDiffOn ℝ ∞ u (slab a b))
    (hsupp : ∀ t ∈ Icc a b, tsupport (fun x ↦ u (t, x)) ⊆ K) :
    H3Curve u (Icc a b) where
  first := fun i ↦ partialField i u
  second := fun i j ↦ partialField i (partialField j u)
  third := fun i j k ↦ partialField i (partialField j (partialField k u))
  spatial_continuous := fun _t ht ↦ (hu.contDiff_prodMk_right ht).continuous
  approximation := fun t ht ↦ H3Approximation.ofContDiffCompact (hu.contDiff_prodMk_right ht)
    (CompactEnergy.slice_compact hK (hsupp t ht))
  velocity_continuous := continuous_compact_slices_toLp hab hK hu hsupp
  first_continuous := fun i ↦ continuous_compact_slices_toLp hab hK
    (partialWord_contDiffOn hab hu [i]) (partialWord_support hsupp [i])
  second_continuous := fun i j ↦ continuous_compact_slices_toLp hab hK
    (partialWord_contDiffOn hab hu [i, j]) (partialWord_support hsupp [i, j])
  third_continuous := fun i j k ↦ continuous_compact_slices_toLp hab hK
    (partialWord_contDiffOn hab hu [i, j, k]) (partialWord_support hsupp [i, j, k])

end NavierStokesR3.H3Comparison
