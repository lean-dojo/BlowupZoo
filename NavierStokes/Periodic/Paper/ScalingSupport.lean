/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Periodic.Paper.Support
import NavierStokes.R3.Scaling.Parabolic.Definitions
import PDE.Common.Euclidean

/-!
# Support bounds for the compressed fields used on the torus

The proof of Corollary 10.6 compresses the whole-space fields by
`ũ(x, t) = λ u(λx, λ²(t - t₀))` so that their spatial support fits inside the
fundamental cube `Q₀`. These lemmas carry the spatial support bound of the
original fields to the compressed fields, extended by zero before `t₀`.

## Main results

* `compressed_field_supported`: the compressed field keeps the scaled support bound.
* `exists_compression_scale`: one scale compresses velocity, pressure and force into the
  quarter cube.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Corollary 10.6, first paragraph: the compressed fields and `λ⁻¹ K_ν ⋐ Q₀`.
-/

noncomputable section

namespace NavierStokes.PeriodicPaper

open ProblemStatement PeriodicLocalization Set

/-- Zero extension and arbitrary scalar rescaling preserve the compressed
spatial support at every presingular time. -/
private theorem compressed_field_supported {V : Type*} [Zero V] [SMulZeroClass ℝ V]
    {l r : ℝ} {g : SpaceTime → V} {K : Set ℝ^3}
    (hs : ∀ t ∈ Ico (0 : ℝ) 1, tsupport (fun x : ℝ^3 ↦ g (t, x)) ⊆ K)
    (a : ℝ) (hl : 0 < l)
    (hK : ∀ x ∈ (fun y : ℝ^3 ↦ l⁻¹ • y) '' K, ∀ i, |x i| ≤ r) :
    ∀ t < (1 : ℝ), ∀ x : ℝ^3,
      NavierStokesR3.ParabolicScaling.pull a l
        (NavierStokesR3.ParabolicScaling.zeroBefore g) (t, x) ≠ 0 → ∀ i, |x i| ≤ r := by
  intro t ht x hne
  have hclock := NavierStokesR3.ParabolicScaling.clock_lt_one hl ht
  by_cases ht0 : 0 ≤ NavierStokesR3.ParabolicScaling.clock l t
  · have hg : g (NavierStokesR3.ParabolicScaling.clock l t, l • x) ≠ 0 := by
      intro hz
      apply hne
      simp only [NavierStokesR3.ParabolicScaling.pull,
        NavierStokesR3.ParabolicScaling.zeroBefore, ht0, ite_eq_left, hz, smul_zero]
    apply hK
    refine ⟨l • x, hs _ ⟨ht0, hclock⟩ (subset_tsupport _ hg), ?_⟩
    simp [smul_smul, hl.ne']
  · exfalso
    apply hne
    simp [NavierStokesR3.ParabolicScaling.pull,
      NavierStokesR3.ParabolicScaling.zeroBefore, ht0]

/-- The force has the coordinate support bound uniformly over all times. -/
private theorem compressed_force_supported {l r : ℝ} {f : VelocityField}
    (hl : 0 < l)
    (hf : ∀ x ∈ (fun y : ℝ^3 ↦ l⁻¹ • y) '' (Prod.snd '' tsupport f),
      ∀ i, |x i| ≤ r) :
    SupportedInCube r (NavierStokesR3.ParabolicScaling.force l f) := by
  intro z hz
  have hne : f (NavierStokesR3.ParabolicScaling.clock l z.1, l • z.2) ≠ 0 := by
    intro hfzero
    apply hz
    simp only [NavierStokesR3.ParabolicScaling.force,
      NavierStokesR3.ParabolicScaling.pull, hfzero, smul_zero]
  apply hf
  refine ⟨l • z.2, ⟨(_, l • z.2), subset_tsupport _ hne, rfl⟩, ?_⟩
  simp [smul_smul, hl.ne']

/-- Every compact spatial set is put inside the quarter cube by an inverse dilation
with factor greater than one. -/
private theorem exists_spatialScale_into_quarterCube {K : Set ℝ^3} (hK : IsCompact K) :
    ∃ b : ℝ, 1 < b ∧ ∀ x ∈ (fun y : ℝ^3 ↦ b⁻¹ • y) '' K,
      ∀ i : Fin 3, |x i| ≤ (1 / 4 : ℝ) := by
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_le
  have hb : 0 < 4 * R + 2 := by linarith
  refine ⟨4 * R + 2, by linarith, ?_⟩
  rintro x ⟨y, hy, rfl⟩ i
  have hyi : |y i| ≤ R := (PiLp.norm_apply_le y i).trans (hbound y hy)
  change |(4 * R + 2)⁻¹ * y i| ≤ _
  rw [abs_mul, abs_of_pos (inv_pos.mpr hb), inv_mul_le_iff₀ hb]
  linarith

/-- One spatial scaling factor simultaneously compresses the velocity,
pressure, and all spacetime slices of the force into the quarter cube. -/
theorem exists_compression_scale {ν : ℝ} {u f : VelocityField}
    {p : PressureField} {K : Set ℝ^3}
    (hc : NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K) :
    ∃ l : ℝ, 1 < l ∧
      (fun y : ℝ^3 ↦ l⁻¹ • y) '' K ⊆ fundamentalInterior ∧
      (∀ t < (1 : ℝ), ∀ x : ℝ^3,
        NavierStokesR3.ParabolicScaling.velocity l u (t, x) ≠ 0 →
          ∀ i, |x i| ≤ 1 / 4) ∧
      (∀ t < (1 : ℝ), ∀ x : ℝ^3,
        NavierStokesR3.ParabolicScaling.pressure l p (t, x) ≠ 0 →
          ∀ i, |x i| ≤ 1 / 4) ∧
      SupportedInCube (1 / 4) (NavierStokesR3.ParabolicScaling.force l f) := by
  have hcompact : IsCompact (K ∪ Prod.snd '' tsupport f) :=
    hc.support_compact.union (hc.force_support.1.image continuous_snd)
  obtain ⟨l, hl, hbound⟩ :=
    exists_spatialScale_into_quarterCube hcompact
  have hlpos : 0 < l := lt_trans zero_lt_one hl
  have hK : ∀ x ∈ (fun y : ℝ^3 ↦ l⁻¹ • y) '' K, ∀ i, |x i| ≤ (1 / 4 : ℝ) := by
    intro x hx
    exact hbound x ((image_mono subset_union_left) hx)
  have hF : ∀ x ∈ (fun y : ℝ^3 ↦ l⁻¹ • y) '' (Prod.snd '' tsupport f),
      ∀ i, |x i| ≤ (1 / 4 : ℝ) := by
    intro x hx
    exact hbound x ((image_mono subset_union_right) hx)
  refine ⟨l, hl, ?_, compressed_field_supported hc.velocity_support l hlpos hK,
    compressed_field_supported hc.pressure_support (l ^ 2) hlpos hK,
    compressed_force_supported hlpos hF⟩
  intro x hx i
  exact (hK x hx i).trans_lt (by norm_num)

end NavierStokes.PeriodicPaper
