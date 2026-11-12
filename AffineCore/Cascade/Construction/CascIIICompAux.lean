/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Lemma 5.8 (b) restated for part (iii)

We rewrite the lift bound of Lemma 5.8 (b) for the frame of layer `m`: for every order `kk ≤ k_m`
and `G` in the class `YMem` with weight 1 and amplitude `A`, the lift through the hatted inverse
flow map has space-time `C^kk` norm at most `(𝔛_kk N Π²)^kk A`, and at most `(𝔛_kk Π²)^kk A` when
`G` does not depend on `s`.
-/

public section

noncomputable section
open Real Set
open scoped ENNReal

namespace AffineCore.Construction.Cascade.CascIIICompAux

open AffineCore AffineCore.Cascade

/-- The lift bound of Lemma 5.8 (b) at stage `m`, for orders up to `k_m`. -/
theorem casc_iii_cmp_hcomp {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb : ℕ → ℝ} {Sc : CascadeClasses.Scales} {Mi : ℝ → Mat2}
    (hSc : IsLayerScales P N1 S m Sc)
    (hcomp : ∀ (n : ℕ) (Aamp : ℝ) (G : CascadeClasses.P3 → ℝ), n ≤ rStar k m → 0 ≤ Aamp →
      CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1) Aamp n G →
        Planar.cnormST (S.Iwin m) n (fun t x ↦ CascadeClasses.natural (N P N1 m)
            (fun τ ↦ TwoScale.covec (Mi τ) (S.p m)) Mi G (t, x))
          ≤ ENNReal.ofReal ((frakX (Cbar Cb) n * N P N1 m * gaugePi P N1 m ^ 2) ^ n * Aamp) ∧
        (CascadeClasses.SIndep G → Planar.cnormST (S.Iwin m) n (fun t x ↦ CascadeClasses.natural
            (N P N1 m) (fun τ ↦ TwoScale.covec (Mi τ) (S.p m)) Mi G (t, x))
          ≤ ENNReal.ofReal ((frakX (Cbar Cb) n * gaugePi P N1 m ^ 2) ^ n * Aamp))) :
    ∀ kk : ℕ, kk ≤ k m → ∀ (A : ℝ) (G : AffineCore.CascadeClasses.P3 → ℝ), 0 ≤ A →
      AffineCore.CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1) A kk G →
        Planar.cnormST Sc.toFrame.I kk (fun t x ↦ AffineCore.CascadeClasses.natural
            (N P N1 m) (fun τ ↦ TwoScale.covec (Mi τ) (S.p m)) Mi G (t, x))
          ≤ ENNReal.ofReal ((frakX (Cbar Cb) kk * Sc.N * Sc.piL ^ 2) ^ kk * A) ∧
        (AffineCore.CascadeClasses.SIndep G → Planar.cnormST Sc.toFrame.I kk
            (fun t x ↦ AffineCore.CascadeClasses.natural (N P N1 m)
              (fun τ ↦ TwoScale.covec (Mi τ) (S.p m)) Mi G (t, x))
          ≤ ENNReal.ofReal ((frakX (Cbar Cb) kk * Sc.piL ^ 2) ^ kk * A)) := by
  intro kk hkk A G hA hG
  obtain ⟨⟨-, htin, hTs, -, hpiL, -⟩, hN, -, -, -⟩ := hSc
  have hI : Sc.toFrame.I = S.Iwin m := by
    change Ico Sc.toFrame.tin Sc.toFrame.Tstar = Ico (S.tIn m) S.Tstar
    rw [htin, hTs]
  have hN' : Sc.N = N P N1 m := hN
  have hpiL' : Sc.piL = gaugePi P N1 m := hpiL
  have hkr : kk ≤ rStar k m := hkk.trans (by unfold rStar; omega)
  have hG' : CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1) A kk G := hG
  have h := hcomp kk A G hkr hA hG'
  rw [hI, hN', hpiL']
  exact ⟨h.1, fun hs ↦ h.2 hs⟩

end AffineCore.Construction.Cascade.CascIIICompAux
