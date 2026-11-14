/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Field.Unique

public import Euler.Packets.Cylinder.Budgets.Weighted.Linear
import Euler.Packets.Grades.Absorption

/-!
# Changing the time profile

Renormalizing a field from profile `g` to profile `b` multiplies it by `g / b`; when `g ≤ C b`
the word amplitude gains the factor `C`. A finite family whose shifts are absorbed at a fixed
radius has a combined normalized bound.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5: the target profiles and shifts of the forces at order `p`.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set ContinuousLinearMap Euler.PacketProfileRecursion
open scoped ContDiff

/-- The ratio `g / b` of time profiles. -/
def profileRatio {K : Type*} [TopologicalSpace K]
    (g b : C(K, ℝ)) (hb : ∀ t, 0 < b t) : C(K, ℝ) :=
  ⟨fun t ↦ g t/b t, g.continuous.div b.continuous (fun t ↦ (hb t).ne')⟩

/-- Pointwise value of the profile ratio. -/
@[simp] private theorem profileRatio_apply {K : Type*} [TopologicalSpace K]
    (g b : C(K, ℝ)) (hb : ∀ t, 0 < b t) (t : K) : profileRatio g b hb t = g t/b t := rfl

/-- The profile ratio is at most `C` when `g ≤ C b`. -/
private theorem profileRatio_abs_le {K : Type*} [TopologicalSpace K]
    (g b : C(K, ℝ)) (hg : ∀ t, 0 ≤ g t) (hb : ∀ t, 0 < b t)
    (C : ℝ) (hC : ∀ t, g t ≤ C * b t) (t : K) : |profileRatio g b hb t| ≤ C := by
  rw [profileRatio_apply, abs_of_nonneg (div_nonneg (hg t) (hb t).le)]
  exact (div_le_iff₀ (hb t)).mpr (hC t)

namespace Field

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} (G : Field P T raw)
  (hT : 0 ≤ T) (g b : C(Icc (0 : ℝ) T, ℝ))
  (hg : ∀ t, 0 < g t) (hb : ∀ t, 0 < b t)

/-- Normalizing by `b` is normalizing by `g` and weighting by `g / b`. -/
private theorem normalized_changeProfile_path : (G.normalized hT b hb).path =
    ((G.normalized hT g hg).weighted hT (profileRatio g b hb)).path := by
  apply path_eq_of_raw_eq
  intro t x θ
  change profileRatio g b hb (projIcc 0 T hT t) •
      ((g (projIcc 0 T hT t))⁻¹ • raw (t, (x, θ))) =
        (b (projIcc 0 T hT t))⁻¹ • raw (t, (x, θ))
  rw [projIcc_of_mem hT t.property]
  simp only [profileRatio_apply, smul_smul]
  congr 1
  field_simp [(hg t).ne', (hb t).ne']

variable {G g hg}

/-- Changing the profile from `g` to `b ≥ g / C` multiplies the amplitude by `C`. -/
theorem WordBound.changeProfile {q d : ℕ} {R A : ℝ}
    (hG : (G.normalized hT g hg).WordBound q R A d)
    (C : ℝ) (hgb : ∀ t, g t ≤ C * b t) :
    (G.normalized hT b hb).WordBound q R (C*A) d := by
  -- The interval `[0, T]` is nonempty, and at its left end `0 < g ≤ C b` with `0 < b`.
  have hC : 0 ≤ C := by
    have h0 := hgb ⟨0, le_rfl, hT⟩
    nlinarith [hg ⟨0, le_rfl, hT⟩, hb ⟨0, le_rfl, hT⟩]
  have hw := hG.weighted hT (profileRatio g b hb) C hC
    (profileRatio_abs_le g b (fun t ↦ (hg t).le) hb C hgb)
  exact hw.of_path_eq _ (G.normalized_changeProfile_path hT g b hg hb)

/-- Enlarging the profile keeps the word bound. -/
theorem WordBound.enlargeProfile {q d : ℕ} {R A : ℝ}
    (hG : (G.normalized hT g hg).WordBound q R A d) (hgb : ∀ t, g t ≤ b t) :
    (G.normalized hT b hb).WordBound q R A d := by
  have hh := hG.changeProfile hT b hb 1 (by simpa only [one_mul] using hgb)
  simpa only [one_mul] using hh

/-- A finite family with absorbed shifts has a combined normalized bound. -/
theorem wordBound_normalized_finset_absorb {ι : Type*} (s : Finset ι)
    (f : ι → VectorField) (W : ∀ i, Field P T (f i))
    (q : ℕ) (R C : ℝ) (d : ℕ) (shift : ι → ℕ)
    (hR : 1 ≤ R) (hC : 0 ≤ C) (hCR : C ≤ R) (hd : 0 < d)
    (hcount : s.card ≤ d ^ 2) (hshift : ∀ i ∈ s, shift i < d)
    (hW : ∀ i ∈ s, ((W i).normalized hT b hb).WordBound q R C (shift i)) :
    ((Field.finsetSum s f W).normalized hT b hb).WordBound q R 1 d := by
  have hh := wordBound_finset_absorb s _ (fun i ↦ (W i).normalized hT b hb)
    q R C d shift hR hC hCR hd hcount hshift hW
  exact hh.of_path_eq _ (normalized_finsetSum_path hT b hb s f W)

end Field
end Euler.PacketCylinderField
