/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Classes

public import AffineCore.Cascade.Framework.Bridge
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Smoothness of the exit operators

The operators `XData.op` (the material derivative `X0` and the spatial derivatives `Xi`) and their
iterates `iterX` along words of `XLtr` keep smoothness on the slab. These are the operators through
which a layer leaves the cascade variables back to `(t, x)`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses

namespace XData

/-- Each exit operator maps functions smooth on the slab to functions smooth on the slab. -/
private theorem op_smooth {D : Frame} {nmax : ℕ} (X : XData D nmax) {Φ : P3 → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ D.slab) (l : XLtr) : ContDiffOn ℝ ∞ (X.op l Φ) D.slab := by
  have hU := D.isOpen_slab
  cases l with
  | zero =>
    have hfun : X.op XLtr.zero Φ = fun x ↦ dd Ltr.t.vec Φ x
        - ((tlift (X.Emat 0 0) x *
          (x.2.2 0 * (X.N * X.p 0 * dd Ltr.s.vec Φ x + dd (Ltr.a 0).vec Φ x))
          + tlift (X.Emat 0 1) x * (x.2.2 1 *
            (X.N * X.p 0 * dd Ltr.s.vec Φ x + dd (Ltr.a 0).vec Φ x)))
          + (tlift (X.Emat 1 0) x *
            (x.2.2 0 * (X.N * X.p 1 * dd Ltr.s.vec Φ x + dd (Ltr.a 1).vec Φ x))
          + tlift (X.Emat 1 1) x * (x.2.2 1 *
            (X.N * X.p 1 * dd Ltr.s.vec Φ x + dd (Ltr.a 1).vec Φ x)))) := by
      funext x; simp [XData.op, X0, Fin.sum_univ_two, tlift]
    rw [hfun]
    have hE : ∀ k l, ContDiffOn ℝ ∞ (tlift (X.Emat k l)) D.slab :=
      fun k l ↦ contDiffOn_tlift (X.Emat_mem k l).smooth
    have hc : ∀ l : Fin 2, ContDiffOn ℝ ∞ (fun x : P3 ↦ x.2.2 l) D.slab := fun l ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
    have hs := contDiffOn_dd hU hΦ Ltr.s.vec
    have ha : ∀ k, ContDiffOn ℝ ∞ (dd (Ltr.a k).vec Φ) D.slab := fun k ↦ contDiffOn_dd hU hΦ _
    have ht := contDiffOn_dd hU hΦ Ltr.t.vec
    have hin : ∀ k, ContDiffOn ℝ ∞ (fun x ↦
        X.N * X.p k * dd Ltr.s.vec Φ x + dd (Ltr.a k).vec Φ x) D.slab :=
      fun k ↦ (contDiffOn_const.mul hs).add (ha k)
    exact ht.sub ((((hE 0 0).mul ((hc 0).mul (hin 0))).add ((hE 0 1).mul ((hc 1).mul (hin 0)))).add
      (((hE 1 0).mul ((hc 0).mul (hin 1))).add ((hE 1 1).mul ((hc 1).mul (hin 1)))))
  | sp i =>
    have hfun : X.op (XLtr.sp i) Φ = fun x ↦ X.N * tlift (X.zeta i) x * dd Ltr.s.vec Φ x
        + (tlift (X.Minv 0 i) x * dd (Ltr.a 0).vec Φ x + tlift (X.Minv 1 i) x *
          dd (Ltr.a 1).vec Φ x) := by
      funext x; simp [XData.op, Xi, Fin.sum_univ_two, tlift]
    rw [hfun]
    have hz := contDiffOn_tlift (D := D) (X.zeta_mem i).smooth
    have hM : ∀ k, ContDiffOn ℝ ∞ (tlift (X.Minv k i)) D.slab :=
      fun k ↦ contDiffOn_tlift (X.Minv_mem k i).smooth
    have hs := contDiffOn_dd hU hΦ Ltr.s.vec
    have ha : ∀ k, ContDiffOn ℝ ∞ (dd (Ltr.a k).vec Φ) D.slab := fun k ↦ contDiffOn_dd hU hΦ _
    exact ((contDiffOn_const.mul hz).mul hs).add (((hM 0).mul (ha 0)).add ((hM 1).mul (ha 1)))

/-- Iterates of the exit operators along a word keep smoothness on the slab. -/
theorem iterX_smooth {D : Frame} {nmax : ℕ} (X : XData D nmax) {Φ : P3 → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ D.slab) : ∀ γ : List XLtr, ContDiffOn ℝ ∞ (X.iterX γ Φ) D.slab
  | [] => hΦ
  | l :: γ => X.op_smooth (iterX_smooth X hΦ γ) l

end XData

end AffineCore.Framework.Cascade
