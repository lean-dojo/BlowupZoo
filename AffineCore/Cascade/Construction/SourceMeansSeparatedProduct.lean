/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.Operators
import AffineCore.Cascade.Framework.Periodic

/-!
# `s` means of separated products, for part C of Lemma 5.6

The `s` mean of a function `P(s)` is the mean `periodMean P` of the profile over a period, and
the mean of a separated product `c(t) P(s) g(a)` is `c g` times that number. These compute the means
of the sources at the first levels, built from level zero.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.SourceMeans

open AffineCore.CascadeClasses

/-- The mean `(2π)⁻¹ ∫_0^(2π) P` of a profile over one period. -/
def periodMean (P : ℝ → ℝ) : ℝ := (2 * π)⁻¹ * ∫ σ in (0 : ℝ)..2 * π, P σ

/-- The `s` mean of `P(s)` is its mean over a period. -/
theorem smean_slift (P : ℝ → ℝ) (x : P3) :
    smean (fun y : P3 ↦ P y.2.1) x = periodMean P := by rfl

/-- The `s` mean of `K P(s)` with `K` independent of `s` is `K` times the mean of `P`. -/
private theorem smean_sIndep_mul_slift {K : P3 → ℝ} (hK : SIndep K) (P : ℝ → ℝ)
    (x : P3) : smean (fun y ↦ K y * P y.2.1) x = K x * periodMean P := by
  rw [smean_sIndep_mul hK, smean_slift]

/-- A function of `t` and `a` is independent of `s`. -/
private theorem sIndep_fun_t_a (K : ℝ → R2 → ℝ) : SIndep (fun y : P3 ↦ K y.1 y.2.2) :=
  fun _ _ ↦ rfl

/-- The `s` mean of `c(t) P(s) g(a)` is `c g` times the mean of `P`. -/
theorem smean_sepProd0 (c P : ℝ → ℝ) (g : R2 → ℝ) (x : P3) :
    smean (fun y : P3 ↦ c y.1 * P y.2.1 * g y.2.2) x
      = c x.1 * g x.2.2 * periodMean P := by
  have : (fun y : P3 ↦ c y.1 * P y.2.1 * g y.2.2) = fun y ↦ (c y.1 * g y.2.2) * P y.2.1 :=
    funext (fun y ↦ by ring)
  rw [this, smean_sIndep_mul_slift (sIndep_fun_t_a fun t a ↦ c t * g a)]

/-- `D1 cp Ψ` is `s` periodic when `Ψ` is. -/
theorem sPeriodic_D1 (cp : Fin 2 → ℝ → ℝ) {Ψ : P3 → ℝ} (hΨ : SPeriodic Ψ) :
    SPeriodic (D1 cp Ψ) := by
  intro y
  have ht : (y + sPer).1 = y.1 := by simp [sPer]
  have hk : ∀ k,
      dd (Ltr.a k).vec (dd Ltr.s.vec Ψ) (y + sPer) = dd (Ltr.a k).vec (dd Ltr.s.vec Ψ) y :=
    fun k ↦ ((hΨ.dd _).dd _) y
  simp only [D1, ht, hk]

end AffineCore.Construction.Cascade.SourceMeans
