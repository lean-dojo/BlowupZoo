/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Correction.Gained.MildPasting
public import Euler.Original.Analysis.Heat.UniformLocal

/-!
# Nonlinear sources on time windows

For nonlinear coefficients `C` on `[0,S]` and a path `u` on `[0,T]`, `windowSource C a T u`
evaluates the forcing `C(a + t, u(t))` on the translated window `[a, a+T]`. At zero offset this is
the initial-interval source of the local solver. When two solutions on adjacent intervals are
pasted, the source of the pasted path is the old source before the restart and the translated new
source after it. These identities let local mild solutions be continued by pasting.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.WindowSource

open MeasureTheory Set Euler.VolterraConvolution Euler.UniformHeatLocal Euler.QuadraticSource
  Euler.TimePathGluing
open scoped Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The nonlinear forcing `t ↦ C(a + t, u(t))` along a path on the window `[a, a+T]`. -/
@[expose] def windowSource {S : ℝ} (C : Coefficients (Icc (0 : ℝ) S) X Y)
    (a T : ℝ) (ha : 0 ≤ a) (haT : a + T ≤ S) (u : C(Icc (0 : ℝ) T, X)) : C(Icc (0 : ℝ) T, Y) :=
  ⟨fun t ↦ C.apply (timeWindow a T ha haT t) (u t),
    C.continuous.comp ((timeWindow a T ha haT).continuous.prodMk u.continuous)⟩

/-- Inside the window, the extended source path is the nonlinear forcing at the extended path. -/
private theorem windowSource_extend {S : ℝ} (C : Coefficients (Icc (0 : ℝ) S) X Y)
    (a T : ℝ) (ha : 0 ≤ a) (hT : 0 ≤ T) (haT : a + T ≤ S)
    (u : C(Icc (0 : ℝ) T, X)) (r : ℝ) (hr : r ∈ Icc 0 T) :
    extendPath T hT (windowSource C a T ha haT u) r =
      C.apply (timeWindow a T ha haT ⟨r,hr⟩) (extendPath T hT u r) :=
  congrArg (fun t ↦ C.apply (timeWindow a T ha haT t) (extendPath T hT u r)) (projIcc_of_mem hT hr)

/-- At zero offset the source path is the initial-interval source used by the local solver. -/
theorem windowSource_zero {S T : ℝ} (C : Coefficients (Icc (0 : ℝ) S) X Y)
    (hT : 0 ≤ T) (hTS : T ≤ S) (u : C(Icc (0 : ℝ) T, X)) (r : ℝ) :
    extendPath T hT (windowSource C 0 T le_rfl (by simpa using hTS) u) r =
      C.apply (timeInclusion hTS (projIcc 0 T hT r)) (extendPath T hT u r) := by
  apply congrArg (fun t ↦ C.apply t (extendPath T hT u r))
  apply Subtype.ext
  exact zero_add _

/-- Before the restart, the source of the pasted path is the old source. -/
theorem windowSource_glue_left {S : ℝ} (C : Coefficients (Icc (0 : ℝ) S) X Y)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (habS : a + b ≤ S)
    (u : C(Icc (0 : ℝ) a, X)) (v : C(Icc (0 : ℝ) b, X))
    (hmatch : u ⟨a, ha, le_rfl⟩ = v ⟨0, le_rfl, hb⟩) (r : ℝ) (hr : r ∈ Icc 0 a) :
    extendPath (a+b) (add_nonneg ha hb)
      (windowSource C 0 (a+b) le_rfl (by simpa using habS) (gluePath a b ha hb u v hmatch)) r =
      extendPath a ha (windowSource C 0 a le_rfl (by linarith) u) r := by
  have hru : r ∈ Icc 0 (a+b) := ⟨hr.1,by linarith [hr.2]⟩
  have h1 := windowSource_extend C 0 (a+b) le_rfl (add_nonneg ha hb) (by simpa using habS)
    (gluePath a b ha hb u v hmatch) r hru
  have h2 := windowSource_extend C 0 a le_rfl ha (by linarith) u r hr
  have ht : timeWindow 0 (a+b) le_rfl (by simpa using habS) ⟨r,hru⟩ =
      timeWindow 0 a le_rfl (by linarith) ⟨r,hr⟩ := by apply Subtype.ext; rfl
  exact h1.trans ((congrArg₂ C.apply ht (gluePath_left a b ha hb u v hmatch r hr)).trans h2.symm)

/-- After the restart, the source of the pasted path is the translated new source. -/
theorem windowSource_glue_right {S : ℝ} (C : Coefficients (Icc (0 : ℝ) S) X Y)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (habS : a + b ≤ S)
    (u : C(Icc (0 : ℝ) a, X)) (v : C(Icc (0 : ℝ) b, X))
    (hmatch : u ⟨a, ha, le_rfl⟩ = v ⟨0, le_rfl, hb⟩) (r : ℝ) (hr : r ∈ Icc 0 b) :
    extendPath (a+b) (add_nonneg ha hb)
      (windowSource C 0 (a+b) le_rfl (by simpa using habS) (gluePath a b ha hb u v hmatch)) (a+r) =
      extendPath b hb (windowSource C a b ha habS v) r := by
  have hru : a+r ∈ Icc 0 (a+b) := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have h1 := windowSource_extend C 0 (a+b) le_rfl (add_nonneg ha hb) (by simpa using habS)
    (gluePath a b ha hb u v hmatch) (a+r) hru
  have h2 := windowSource_extend C a b ha hb habS v r hr
  have ht : timeWindow 0 (a+b) le_rfl (by simpa using habS) ⟨a+r,hru⟩ =
      timeWindow a b ha habS ⟨r,hr⟩ := by apply Subtype.ext; exact zero_add _
  exact h1.trans ((congrArg₂ C.apply ht (gluePath_right a b ha hb u v hmatch r hr)).trans h2.symm)

end Euler.WindowSource
