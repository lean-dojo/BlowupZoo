/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Framework.Coefficients
import AffineCore.Cascade.Framework.ClassesOps
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The force rows of a layer in the class `YMem`

By Lemma 5.5 the residuals of a layer are the force rows `forceRowsTheta` and `forceRowsOmega`: the
ramp source, the `s` means of the sources up to `J` and the sources from `J + 1` to `2J + 4`. This
module puts each row in the class `YMem` with weight 1, from class bounds on level zero, its stream
function, the coefficients `c1`, `c2`, `kap` and the sources (`cb_forceRowsTheta_mem`,
`cb_forceRowsOmega_mem`). They feed the boundedness parts of part (i) of the cascade lemma.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.CascadeIBddAux

open AffineCore AffineCore.Cascade

/-- The temperature force row of a layer: the ramp source, the means of the sources up to `J` and
the sources from `J + 1` to `2J + 4` of the truncated family. -/
@[expose]
def forceRowsTheta (L : LayerCoeffs) (J : ℕ) (Y : ℕ → LevelPair) : CascadeClasses.P3 → ℝ :=
  fun z ↦ SthetaRamp L Y z
    + ∑ n ∈ Finset.Icc 1 J, CascadeClasses.smean (Stheta L (truncLv Y (J + 1)) n) z
    + ∑ g ∈ Finset.Ioc J (2 * J + 4), Stheta L (truncLv Y (J + 1)) g z

/-- The vorticity force row of a layer, built in the same way from the vorticity sources. -/
@[expose]
def forceRowsOmega (L : LayerCoeffs) (J : ℕ) (Y : ℕ → LevelPair) : CascadeClasses.P3 → ℝ :=
  fun z ↦ SomegaRamp L Y z
    + ∑ n ∈ Finset.Icc 1 J, CascadeClasses.smean (Somega L (truncLv Y (J + 1)) n) z
    + ∑ g ∈ Finset.Ioc J (2 * J + 4), Somega L (truncLv Y (J + 1)) g z

/-- `Somega = (N / σ) Stomega` for nonzero `N` and `σ`. -/
theorem cb_Somega_eq {L : LayerCoeffs} (hN : L.N ≠ 0) (hσ : L.sigma ≠ 0) (Y : ℕ → LevelPair)
    (n : ℕ) : Somega L Y n = fun z ↦ L.N / L.sigma * Stomega L Y n z := by
  funext z; simp only [Stomega]; field_simp

/-- The temperature ramp source lies in `YMem` with weight 1 at order `k`, with amplitude
`piL A + |N| 2^k C B`, from class bounds `A` on level zero, `B` on its stream function and `C` on
`c1`. -/
private theorem cb_rampTheta_mem (D : CascadeClasses.Frame) (L : LayerCoeffs) (Y : ℕ → LevelPair)
    {k : ℕ} {A B C : ℝ} (hC : 0 ≤ C)
    (hV : CascadeClasses.YMem D D.wt A (k + 1) (lvV Y 0))
    (hΨ : CascadeClasses.YMem D D.wt B (k + 1) (PsiLv L Y 0))
    (hc1 : CascadeClasses.TMem D (fun _ ↦ 1) C k L.c1) :
    CascadeClasses.YMem D (fun _ ↦ 1)
      (D.piL * A + |L.N| * (2 ^ k * C * B)) k (SthetaRamp L Y) := by
  have h1 := hV.dd_t
  have h2 := ((CascadeClasses.YMem.tlift_mul hc1 hC hΨ.dd_s).const_mul L.N)
  have hfun : SthetaRamp L Y = fun x ↦ CascadeClasses.dd CascadeClasses.Ltr.t.vec (lvV Y 0) x
      + L.N * (L.c1 x.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec (PsiLv L Y 0) x) := by
    funext x
    change CascadeClasses.dd CascadeClasses.Ltr.t.vec (lvV Y 0) x
        + L.N * L.c1 x.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec (PsiLv L Y 0) x = _
    rw [mul_assoc]
  rw [hfun]
  exact (h1.add h2).toSharp

/-- The vorticity ramp source lies in `YMem` with weight 1 at order `k`, from class bounds on level
zero, its stream function, `kap` and `c2`. -/
private theorem cb_rampOmega_mem (D : CascadeClasses.Frame) (L : LayerCoeffs) (Y : ℕ → LevelPair)
    {k : ℕ} {A B Cκ C : ℝ} (hCκ : 0 ≤ Cκ) (hC : 0 ≤ C)
    (hV : CascadeClasses.YMem D D.wt A (k + 1) (lvV Y 0))
    (hΨ : CascadeClasses.YMem D D.wt B (k + 3) (PsiLv L Y 0))
    (hkap : CascadeClasses.TMem D (fun _ ↦ 1) Cκ (k + 1) L.kap)
    (hc2 : CascadeClasses.TMem D (fun _ ↦ 1) C k L.c2) :
    CascadeClasses.YMem D (fun _ ↦ 1)
      (D.piL * (|L.N ^ 2| * (2 ^ (k + 1) * Cκ * B)) + |L.N| * (2 ^ k * C * A)) k
      (SomegaRamp L Y) := by
  have h1 := ((CascadeClasses.YMem.tlift_mul hkap hCκ hΨ.dd_s.dd_s).const_mul (L.N ^ 2)).dd_t
  have h2 := ((CascadeClasses.YMem.tlift_mul hc2 hC hV.dd_s).const_mul L.N)
  have hfun : SomegaRamp L Y = fun x ↦ CascadeClasses.dd CascadeClasses.Ltr.t.vec
      (fun y ↦ L.N ^ 2 * (L.kap y.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec
        (CascadeClasses.dd CascadeClasses.Ltr.s.vec (PsiLv L Y 0)) y)) x
      - L.N * (L.c2 x.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec (lvV Y 0) x) := by
    funext x
    change CascadeClasses.dd CascadeClasses.Ltr.t.vec (fun y ↦ L.N ^ 2 * L.kap y.1
        * CascadeClasses.dd CascadeClasses.Ltr.s.vec
          (CascadeClasses.dd CascadeClasses.Ltr.s.vec (PsiLv L Y 0)) y) x
        - L.N * L.c2 x.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec (lvV Y 0) x = _
    rw [mul_assoc]
    have : (fun y : CascadeClasses.P3 ↦ L.N ^ 2 * L.kap y.1
        * CascadeClasses.dd CascadeClasses.Ltr.s.vec
          (CascadeClasses.dd CascadeClasses.Ltr.s.vec (PsiLv L Y 0)) y)
        = fun y ↦ L.N ^ 2 * (L.kap y.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec
          (CascadeClasses.dd CascadeClasses.Ltr.s.vec (PsiLv L Y 0)) y) := by
      funext y; rw [mul_assoc]
    rw [this]
  rw [hfun]
  exact (h1.sub h2).toSharp

/-- The temperature force row lies in `YMem` with weight 1 at order `k`, with amplitude the ramp
bound plus the sum of the source amplitudes. -/
theorem cb_forceRowsTheta_mem (D : CascadeClasses.Frame) (L : LayerCoeffs) (J : ℕ)
    (Y : ℕ → LevelPair) {k : ℕ} {A B C : ℝ} {As : ℕ → ℝ} (hC : 0 ≤ C) (hAs : ∀ n, 0 ≤ As n)
    (hV : CascadeClasses.YMem D D.wt A (k + 1) (lvV Y 0))
    (hΨ : CascadeClasses.YMem D D.wt B (k + 1) (PsiLv L Y 0))
    (hc1 : CascadeClasses.TMem D (fun _ ↦ 1) C k L.c1)
    (hS : ∀ n, 1 ≤ n → n ≤ 2 * J + 4 →
      CascadeClasses.YMem D D.wt (As n) k (Stheta L (truncLv Y (J + 1)) n)) :
    ∃ Bg : ℝ, 0 ≤ Bg ∧ CascadeClasses.YMem D (fun _ ↦ 1) Bg k (forceRowsTheta L J Y) := by
  have hwt : ∀ t ∈ D.I, 0 ≤ D.wt t := fun t ht ↦ D.wt_nonneg ht
  have hR := cb_rampTheta_mem D L Y hC hV hΨ hc1
  have hM : CascadeClasses.YMem D (fun _ ↦ 1) (∑ n ∈ Finset.Icc 1 J, As n) k
      (fun z ↦ ∑ n ∈ Finset.Icc 1 J,
        CascadeClasses.smean (Stheta L (truncLv Y (J + 1)) n) z) := by
    refine CascadeClasses.YMem.sum (Finset.Icc 1 J) As _ (fun _ _ ↦ zero_le_one)
      (fun n _ ↦ hAs n) (fun n hn ↦ ?_)
    have hn := Finset.mem_Icc.1 hn
    exact ((hS n hn.1 (by omega)).smean hwt (hAs n)).toSharp
  have hRem : CascadeClasses.YMem D (fun _ ↦ 1) (∑ g ∈ Finset.Ioc J (2 * J + 4), As g) k
      (fun z ↦ ∑ g ∈ Finset.Ioc J (2 * J + 4), Stheta L (truncLv Y (J + 1)) g z) := by
    refine CascadeClasses.YMem.sum (Finset.Ioc J (2 * J + 4)) As _ (fun _ _ ↦ zero_le_one)
      (fun n _ ↦ hAs n) (fun g hg ↦ ?_)
    have hg' := Finset.mem_Ioc.1 hg
    exact (hS g (by omega) hg'.2).toSharp
  have hall := (hR.add hM).add hRem
  refine ⟨_, hall.amp_nonneg (fun _ _ ↦ ⟨zero_lt_one, le_rfl⟩), ?_⟩
  exact hall

/-- The vorticity force row lies in `YMem` with weight 1 at order `k`, with amplitude the ramp bound
plus the scaled sum of the source amplitudes. -/
theorem cb_forceRowsOmega_mem (D : CascadeClasses.Frame) (L : LayerCoeffs) (J : ℕ)
    (Y : ℕ → LevelPair) {k : ℕ} {A B Cκ C : ℝ} {As : ℕ → ℝ} (hN : L.N ≠ 0) (hσ : L.sigma ≠ 0)
    (hCκ : 0 ≤ Cκ) (hC : 0 ≤ C) (hAs : ∀ n, 0 ≤ As n)
    (hV : CascadeClasses.YMem D D.wt A (k + 1) (lvV Y 0))
    (hΨ : CascadeClasses.YMem D D.wt B (k + 3) (PsiLv L Y 0))
    (hkap : CascadeClasses.TMem D (fun _ ↦ 1) Cκ (k + 1) L.kap)
    (hc2 : CascadeClasses.TMem D (fun _ ↦ 1) C k L.c2)
    (hS : ∀ n, 1 ≤ n → n ≤ 2 * J + 4 →
      CascadeClasses.YMem D D.wt (As n) k (Stomega L (truncLv Y (J + 1)) n)) :
    ∃ Bg : ℝ, 0 ≤ Bg ∧ CascadeClasses.YMem D (fun _ ↦ 1) Bg k (forceRowsOmega L J Y) := by
  have hwt : ∀ t ∈ D.I, 0 ≤ D.wt t := fun t ht ↦ D.wt_nonneg ht
  have hR := cb_rampOmega_mem D L Y hCκ hC hV hΨ hkap hc2
  have hSo : ∀ n, 1 ≤ n → n ≤ 2 * J + 4 →
      CascadeClasses.YMem D D.wt (|L.N / L.sigma| * As n) k
        (Somega L (truncLv Y (J + 1)) n) := by
    intro n hn1 hn2
    rw [cb_Somega_eq hN hσ]
    exact (hS n hn1 hn2).const_mul (L.N / L.sigma)
  have hM : CascadeClasses.YMem D (fun _ ↦ 1)
      (∑ n ∈ Finset.Icc 1 J, |L.N / L.sigma| * As n) k
      (fun z ↦ ∑ n ∈ Finset.Icc 1 J,
        CascadeClasses.smean (Somega L (truncLv Y (J + 1)) n) z) := by
    refine CascadeClasses.YMem.sum (Finset.Icc 1 J) _ _ (fun _ _ ↦ zero_le_one)
      (fun n _ ↦ mul_nonneg (abs_nonneg _) (hAs n)) (fun n hn ↦ ?_)
    have hn := Finset.mem_Icc.1 hn
    exact ((hSo n hn.1 (by omega)).smean hwt (mul_nonneg (abs_nonneg _) (hAs n))).toSharp
  have hRem : CascadeClasses.YMem D (fun _ ↦ 1)
      (∑ g ∈ Finset.Ioc J (2 * J + 4), |L.N / L.sigma| * As g) k
      (fun z ↦ ∑ g ∈ Finset.Ioc J (2 * J + 4), Somega L (truncLv Y (J + 1)) g z) := by
    refine CascadeClasses.YMem.sum (Finset.Ioc J (2 * J + 4)) _ _ (fun _ _ ↦ zero_le_one)
      (fun n _ ↦ mul_nonneg (abs_nonneg _) (hAs n)) (fun g hg ↦ ?_)
    have hg' := Finset.mem_Ioc.1 hg
    exact (hSo g (by omega) hg'.2).toSharp
  have hall := (hR.add hM).add hRem
  refine ⟨_, hall.amp_nonneg (fun _ _ ↦ ⟨zero_lt_one, le_rfl⟩), ?_⟩
  exact hall

end AffineCore.Construction.Cascade.CascadeIBddAux
