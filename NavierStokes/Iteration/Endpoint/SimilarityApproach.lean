/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Similarity.Profile
import NavierStokes.Iteration.Diagonal.Residual
import CAS.CEGA

/-!
# The similarity scale near the singular point

For `τ > 0` the scale `q` is the root of `q - z²q^a = τ` with `a = 2h` (Section 3.1, (4.1)). It is
at most `2τ + (2z²)^{1/(1-a)}`, which tends to `0` as `(τ, z) → 0`, so `q → 0` along any approach to
the singular point `(t, z) = (1, 0)` from `t < 1`. A jet bounded by `C q` then tends to zero there.

## Main definitions

* `upperScale`: the majorant `2τ + (2z²)^{1/(1-a)}` of `q`.

## Main results

* `physical_q_tendsto_zero`: `q → 0` at the singular point.
* `jet_tendsto_zero`: jets bounded by `C q` tend to zero.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 3.1: the comparison `q ≍ τ + |z|^{1/D}`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace NavierStokes.SimilarityApproach

open SimilarityCoordinates

/-- The majorant `2τ + (2z²)^{1/(1-a)}` of the similarity scale. -/
noncomputable def upperScale (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * p.1 + (2 * p.2 ^ 2) ^ (1 - a)⁻¹

/-- `q ≤ 2τ + (2z²)^{1/(1-a)}` for `τ > 0`: either `q ≤ 2τ`, or `q^{1-a} < 2z²`. -/
private theorem coordinateQ_le_upperScale {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {p : ℝ × ℝ} (hp : 0 < p.1) : coordinateQ a p ≤ upperScale a p := by
  obtain ⟨hq, he⟩ := coordinateQ_spec ha ha1 hp
  have hd : 0 < 1 - a := sub_pos.mpr ha1
  have htail : 0 ≤ (2 * p.2 ^ 2) ^ (1 - a)⁻¹ :=
    Real.rpow_nonneg (by positivity) _
  by_cases hsmall : coordinateQ a p ≤ 2 * p.1
  · exact hsmall.trans (le_add_of_nonneg_right htail)
  · have hqa : 0 < coordinateQ a p ^ a := Real.rpow_pos_of_pos hq _
    have hprod : coordinateQ a p ^ a * coordinateQ a p ^ (1 - a) =
        coordinateQ a p := by cas
    have hpower : coordinateQ a p ^ (1 - a) < 2 * p.2 ^ 2 := by
      apply (mul_lt_mul_iff_left₀ hqa).mp
      rw [mul_comm (coordinateQ a p ^ (1 - a)), hprod]
      dsimp [forwardScalar] at he
      nlinarith
    have hbound := Real.rpow_le_rpow
      (Real.rpow_nonneg hq.le (1 - a)) hpower.le (inv_pos.mpr hd).le
    rw [Real.rpow_rpow_inv hq.le hd.ne'] at hbound
    exact hbound.trans (le_add_of_nonneg_left (by positivity))

/-- The physical scale `q(t, z)` tends to `0` as `t → 1⁻` and `z → 0`. -/
theorem physical_q_tendsto_zero {α : Type*} {l : Filter α}
    {p : α → SimilarityProfile.PhysicalPoint} {h : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2)
    (ht : Tendsto (fun i ↦ (p i).1) l (𝓝 1))
    (hz : Tendsto (fun i ↦ (p i).2.2) l (𝓝 0))
    (hbefore : ∀ᶠ i in l, (p i).1 < 1) :
    Tendsto (fun i ↦ SimilarityProfile.q h (p i)) l (𝓝 0) := by
  have ha : 0 < 2 * h := by linarith
  have ha1 : 2 * h < 1 := by linarith
  have htau : Tendsto (fun i ↦ 1 - (p i).1) l (𝓝 0) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : α ↦ (1 : ℝ)) l (𝓝 1)).sub ht
  have hpos : ∀ᶠ i in l, 0 < 1 - (p i).1 := hbefore.mono fun _ hi ↦ sub_pos.mpr hi
  have hd : 0 < (1 - 2 * h)⁻¹ := inv_pos.mpr (sub_pos.mpr ha1)
  have hc : Continuous (upperScale (2 * h)) :=
    (continuous_const.mul continuous_fst).add ((Real.continuous_rpow_const hd.le).comp
      (continuous_const.mul (continuous_snd.pow 2)))
  have h0 : upperScale (2 * h) (0, 0) = 0 := by simp [upperScale, Real.zero_rpow hd.ne']
  have hmajor : Tendsto (fun i ↦ upperScale (2 * h) (1 - (p i).1, (p i).2.2)) l (𝓝 0) := by
    simpa only [h0, Function.comp_def] using (hc.tendsto (0, 0)).comp (htau.prodMk_nhds hz)
  apply squeeze_zero' _ _ hmajor
  · filter_upwards [hpos] with i hi
    exact (coordinateQ_spec ha ha1 hi).1.le
  · filter_upwards [hpos] with i hi
    exact coordinateQ_le_upperScale ha ha1 hi

/-- If `‖Dᵐf‖ ≤ C q` eventually and `q → 0`, then `Dᵐf → 0`. -/
theorem jet_tendsto_zero {D V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter D} {q : D → ℝ} {f : D → V} {m : ℕ}
    (hjet : DiagonalResidual.JetRate l q f m 1)
    (hq : Tendsto q l (𝓝 0)) :
    Tendsto (iteratedFDeriv ℝ m f) l (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := hjet
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) _
    (show Tendsto (fun x ↦ C * q x) l (𝓝 0) by simpa using hq.const_mul C)
  exact hbound.mono (fun x hx ↦ by simpa only [Real.rpow_one] using hx)

end NavierStokes.SimilarityApproach
