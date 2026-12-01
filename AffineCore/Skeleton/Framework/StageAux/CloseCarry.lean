/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.HypShape
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Extending the carried facts of `HypH` across one more stage

The induction hypothesis `HypH` at stage `m` holds facts about every landed layer on the times from
its landing up to `tIn m`. To pass to stage `m + 1` each fact must be extended to `tIn (m + 1)`, and
it is enough to prove it on the new stage window `[tIn m, tIn (m + 1)]` and glue. The `_succ` lemmas
do the gluing for each fact (bounds on relative tilts, monotonicity of `Ω` and `ρ`, positivity of
`Pamp`, past tilts and vorticities, the rigid first layer, the shear mass). The first lemmas are the
generic gluing of intervals and of monotone or antitone functions, and the time facts of `HypH`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace CloseCarry

open StageAnalysis

/-- A function monotone on `[a, b]` and on `[b, c]` is monotone on `[a, c]`. -/
theorem monotoneOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ} (h1 : MonotoneOn f (Icc a b))
    (h2 : MonotoneOn f (Icc b c)) : MonotoneOn f (Icc a c) := by
  intro x hx y hy hxy
  rcases le_or_gt y b with hyb | hyb
  · exact h1 ⟨hx.1, hxy.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
  · rcases le_or_gt b x with hbx | hbx
    · exact h2 ⟨hbx, hx.2⟩ ⟨hbx.trans hxy, hy.2⟩ hxy
    · have hb : b ∈ Icc a c := ⟨hx.1.trans hbx.le, hyb.le.trans hy.2⟩
      exact (h1 ⟨hx.1, hbx.le⟩ ⟨hb.1, le_rfl⟩ hbx.le).trans
          (h2 ⟨le_rfl, hb.2⟩ ⟨hyb.le, hy.2⟩ hyb.le)

/-- A function antitone on `[a, b]` and on `[b, c]` is antitone on `[a, c]`. -/
private theorem antitoneOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ} (h1 : AntitoneOn f (Icc a b))
    (h2 : AntitoneOn f (Icc b c)) : AntitoneOn f (Icc a c) := by
  intro x hx y hy hxy
  rcases le_or_gt y b with hyb | hyb
  · exact h1 ⟨hx.1, hxy.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
  · rcases le_or_gt b x with hbx | hbx
    · exact h2 ⟨hbx, hx.2⟩ ⟨hbx.trans hxy, hy.2⟩ hxy
    · have hb : b ∈ Icc a c := ⟨hx.1.trans hbx.le, hyb.le.trans hy.2⟩
      exact (h2 ⟨le_rfl, hb.2⟩ ⟨hyb.le, hy.2⟩ hyb.le).trans
          (h1 ⟨hx.1, hbx.le⟩ ⟨hb.1, le_rfl⟩ hbx.le)

/-- Every function is monotone on `[a, b]` when `b ≤ a`, since the interval has at most one
point. -/
private theorem monotoneOn_Icc_of_le {f : ℝ → ℝ} {a b : ℝ} (h : b ≤ a) : MonotoneOn f (Icc a b) :=
  (Set.subsingleton_Icc_of_ge h).monotoneOn f

/-- Every function is antitone on `[a, b]` when `b ≤ a`. -/
private theorem antitoneOn_Icc_of_le {f : ℝ → ℝ} {a b : ℝ} (h : b ≤ a) : AntitoneOn f (Icc a b) :=
  (Set.subsingleton_Icc_of_ge h).antitoneOn f

/-- Two logarithmic rate bounds `f t ≤ f T e^{R (T - t)}` and `f T ≤ f t' e^{R (t' - T)}` compose to
`f t ≤ f t' e^{R (t' - t)}`. -/
private theorem lograte_trans {f : ℝ → ℝ} {R t T t' : ℝ}
    (h1 : f t ≤ f T * Real.exp (R * (T - t))) (h2 : f T ≤ f t' * Real.exp (R * (t' - T))) :
    f t ≤ f t' * Real.exp (R * (t' - t)) := by
  calc f t ≤ f T * Real.exp (R * (T - t)) := h1
    _ ≤ f t' * Real.exp (R * (t' - T)) * Real.exp (R * (T - t)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = f t' * Real.exp (R * (t' - t)) := by cas

/-- Under `HypH` at stage `m`, every earlier stage ends when the next begins. -/
private theorem tB_eq_tIn_succ {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ}
    (H : HypH C P N1 k S m) (j : ℕ) (hj : 1 ≤ j) (hjm : j < m) : S.tB j = S.tIn (j + 1) :=
  (H.times j hj hjm).2.2.2

/-- Under `HypH` at stage `m`, the planting times of the earlier stages increase strictly. -/
theorem tIn_lt_succ {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} (H : HypH C P N1 k S m) (j : ℕ) (hj : 1 ≤ j) (hjm : j < m) :
      S.tIn j < S.tIn (j + 1) := by
  obtain ⟨ h1, h2, h3, h4 ⟩ := H.times j hj hjm
  rw [← h4]
  exact h1.trans (h2.trans h3)

/-- Under `HypH` at stage `m`, the planting times are monotone in the stage index up to `m`. -/
theorem tIn_le_tIn {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} (H : HypH C P N1 k S m) (i n : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) (hn : n ≤ m) :
    S.tIn i ≤ S.tIn n := by
  induction n with
  | zero => omega
  | succ n ih =>
      rcases Nat.lt_or_ge i (n + 1) with hlt | hge
      · exact (ih (by omega) (by omega)).trans (tIn_lt_succ H n (by omega) (by omega)).le
      · have : i = n + 1 := le_antisymm hin hge
        rw [this]

/-- Under `HypH` at stage `m`, every earlier stage ends by `tIn m`. -/
theorem tB_le_tIn {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} (H : HypH C P N1 k S m) (j : ℕ) (hj : 1 ≤ j) (hjm : j < m) : S.tB j ≤ S.tIn m := by
  rw [tB_eq_tIn_succ H j hj hjm]
  exact tIn_le_tIn H (j + 1) m (by omega) (by omega) le_rfl

/-- Under `HypH` at stage `m`, the previous stage ends at `tIn m`. -/
theorem tB_pred_eq {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} (H : HypH C P N1 k S m) : S.tB (m - 1) = S.tIn m := by
  have h2 := H.two_le
  rw [tB_eq_tIn_succ H (m - 1) (by omega) (by omega)]
  congr 1
  omega

/-- A per-layer fact that holds on `[tB j, tIn m]` and on the new window `[tIn m, tIn (m + 1)]`
for every `j ≤ m - 1` holds on `[tB j, tIn (m + 1)]`. -/
theorem forall_Icc_tB_succ {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m) {R : ℕ → ℝ → Prop}
    (hold : ∀ j, 1 ≤ j → j ≤ m - 2 → ∀ t ∈ Icc (S.tB j) (S.tIn m), R j t)
    (hnew : ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)), R j t) :
    ∀ j, 1 ≤ j → j ≤ m + 1 - 2 → ∀ t ∈ Icc (S.tB j) (S.tIn (m + 1)), R j t := by
  intro j hj1 hjm
  have h2 := H.two_le
  rcases Nat.lt_or_ge j (m - 1) with hjlt | hjge
  · exact fun t ht ↦ (Set.Icc_subset_Icc_union_Icc ht).elim (hold j hj1 (by omega) t)
        (hnew j hj1 (by omega) t)
  · have hj : j = m - 1 := by omega
    rw [hj, tB_pred_eq H]
    exact hnew (m - 1) (by omega) le_rfl

/-- Extends the bound `vartheta j ≤ (1 + varthetaUpTol) s_j` from the new window to
`[tIn j, tIn (m + 1)]`. -/
theorem vartheta_upper_succ {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m)
    (hnew : ∀ j, 2 ≤ j → j ≤ m → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)),
      S.vartheta j t ≤ (1 + C.varthetaUpTol) * S.sTilt P N1 k j) :
    ∀ j, 2 ≤ j → j ≤ m + 1 - 1 → ∀ t ∈ Icc (S.tIn j) (S.tIn (m + 1)),
      S.vartheta j t ≤ (1 + C.varthetaUpTol) * S.sTilt P N1 k j := by
  intro j hj2 hjm t ht
  rcases le_or_gt t (S.tIn m) with hle | hgt
  · rcases Nat.lt_or_ge j m with hjlt | hjge
    · exact H.vartheta_upper j hj2 (by omega) t ⟨ht.1, hle⟩
    · have hj : j = m := by omega
      subst hj
      exact hnew j hj2 le_rfl t ⟨ht.1, ht.2⟩
  · exact hnew j hj2 (by omega) t ⟨hgt.le, ht.2⟩

/-- Extends the antitonicity of each relative tilt from the new window to `[tB j, tIn (m + 1)]`. -/
theorem vartheta_antitone_succ {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m) (hB : S.tB m = S.tIn (m + 1))
    (hnew : ∀ j, 2 ≤ j → j ≤ m - 1 → AntitoneOn (S.vartheta j) (Icc (S.tIn m) (S.tIn (m + 1)))) :
    ∀ j, 2 ≤ j → j ≤ m + 1 - 1 → AntitoneOn (S.vartheta j) (Icc (S.tB j) (S.tIn (m + 1))) := by
  intro j hj2 hjm
  rcases Nat.lt_or_ge j m with hjlt | hjge
  · exact antitoneOn_Icc_union (H.vartheta_antitone j hj2 (by omega)) (hnew j hj2 (by omega))
  · have hj : j = m := by omega
    subst hj
    rw [hB]
    exact antitoneOn_Icc_of_le le_rfl

/-- Extends the logarithmic rate bound of each relative tilt from the new window to
`[tB j, tIn (m + 1)]`. -/
theorem vartheta_lograte_succ {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m) (hB : S.tB m = S.tIn (m + 1))
    (hnew : ∀ j, 2 ≤ j → j ≤ m - 1 → ∀ t t', S.tIn m ≤ t → t ≤ t' → t' ≤ S.tIn (m + 1) →
      S.vartheta j t ≤ S.vartheta j t' * Real.exp
        ((C.c1 * S.sigma (j - 1) * S.sTilt P N1 k j +
          (if 3 ≤ j then C.c2 * S.sTilt P N1 k (j - 1) * S.sigma (j - 2) else 0)) * (t' - t))) :
    ∀ j, 2 ≤ j → j ≤ m + 1 - 1 → ∀ t t', S.tB j ≤ t → t ≤ t' → t' ≤ S.tIn (m + 1) →
      S.vartheta j t ≤ S.vartheta j t' * Real.exp
        ((C.c1 * S.sigma (j - 1) * S.sTilt P N1 k j +
          (if 3 ≤ j then C.c2 * S.sTilt P N1 k (j - 1) * S.sigma (j - 2) else 0)) * (t' - t)) := by
  intro j hj2 hjm t t' hbt htt ht'
  rcases Nat.lt_or_ge j m with hjlt | hjge
  · rcases le_or_gt t' (S.tIn m) with h1 | h1
    · exact H.vartheta_lograte j hj2 (by omega) t t' hbt htt h1
    · rcases le_or_gt (S.tIn m) t with h2 | h2
      · exact hnew j hj2 (by omega) t t' h2 htt ht'
      · exact lograte_trans (H.vartheta_lograte j hj2 (by omega) t (S.tIn m) hbt h2.le le_rfl)
          (hnew j hj2 (by omega) (S.tIn m) t' le_rfl h1.le ht')
  · have hj : j = m := by omega
    subst hj
    rw [hB] at hbt
    have htt' : t = t' := le_antisymm htt (ht'.trans hbt)
    subst htt'
    rw [sub_self, mul_zero, Real.exp_zero, mul_one]

/-- Extends `vartheta 1 = s*` from the new window to `[tIn 1, tIn (m + 1)]`. -/
theorem vartheta_one_succ {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m)
    (hnew : ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)), S.vartheta 1 t = P.sStar) :
    ∀ t ∈ Icc (S.tIn 1) (S.tIn (m + 1)), S.vartheta 1 t = P.sStar :=
  fun t ht ↦ (Set.Icc_subset_Icc_union_Icc ht).elim (H.vartheta_one t) (hnew t)

/-- Extends the monotonicity of each old vorticity from the new window to
`[tB (j + 1), tIn (m + 1)]`. -/
theorem Omega_monotone_succ {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m) (hB : S.tB m = S.tIn (m + 1))
    (hnew : ∀ j, 1 ≤ j → j ≤ m - 2 → MonotoneOn (S.Omega j) (Icc (S.tIn m) (S.tIn (m + 1)))) :
    ∀ j, 1 ≤ j → j ≤ m + 1 - 2 → MonotoneOn (S.Omega j) (Icc (S.tB (j + 1)) (S.tIn (m + 1))) := by
  intro j hj1 hjm
  have h2 := H.two_le
  rcases Nat.lt_or_ge (j + 1) m with hjlt | hjge
  · exact monotoneOn_Icc_union (H.Omega_monotone j hj1 (by omega)) (hnew j hj1 (by omega))
  · have hj : j + 1 = m := by omega
    rw [hj, hB]
    exact monotoneOn_Icc_of_le le_rfl

/-- Extends the monotonicity of each `ρ_j` from the new window to `[tB j, tIn (m + 1)]`. -/
theorem rho_monotone_succ {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m)
    (hnew : ∀ j, 1 ≤ j → j ≤ m - 1 → MonotoneOn (S.rho j) (Icc (S.tIn m) (S.tIn (m + 1)))) :
    ∀ j, 1 ≤ j → j ≤ m + 1 - 2 → MonotoneOn (S.rho j) (Icc (S.tB j) (S.tIn (m + 1))) := by
  intro j hj1 hjm
  have h2 := H.two_le
  rcases Nat.lt_or_ge j (m - 1) with hjlt | hjge
  · exact monotoneOn_Icc_union (H.rho_monotone j hj1 (by omega)) (hnew j hj1 (by omega))
  · have hj : j = m - 1 := by omega
    rw [hj, tB_pred_eq H]
    exact hnew (m - 1) (by omega) le_rfl

/-- Extends the positivity of each `Pamp_j` from the new window to `[tB j, tIn (m + 1)]`. -/
theorem P_pos_after_succ {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m)
    (hnew : ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)), 0 < S.Pamp j t) :
    ∀ j, 1 ≤ j → j ≤ m + 1 - 2 → ∀ t ∈ Icc (S.tB j) (S.tIn (m + 1)), 0 < S.Pamp j t :=
  forall_Icc_tB_succ H H.P_pos_after hnew

/-- Extends `|phi j| ≤ phiPast s_{j+1}` from the new window and the landing of layer `m - 1` to
`[tB (j + 1), tIn (m + 1)]`. -/
theorem past_phi_succ {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m) (hB : S.tB m = S.tIn (m + 1))
    (hnew : ∀ j, 1 ≤ j → j ≤ m - 2 → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)),
      |S.phi j t| ≤ C.phiPast * S.sTilt P N1 k (j + 1))
    (hland : |S.phi (m - 1) (S.tIn (m + 1))| ≤ C.phiPast * S.sTilt P N1 k m) :
    ∀ j, 1 ≤ j → j ≤ m + 1 - 2 → ∀ t ∈ Icc (S.tB (j + 1)) (S.tIn (m + 1)),
      |S.phi j t| ≤ C.phiPast * S.sTilt P N1 k (j + 1) := by
  intro j hj1 hjm t ht
  have h2 := H.two_le
  rcases Nat.lt_or_ge (j + 1) m with hjlt | hjge
  · exact (Set.Icc_subset_Icc_union_Icc ht).elim (H.past_phi j hj1 (by omega) t)
      (hnew j hj1 (by omega) t)
  · have hj : j = m - 1 := by omega
    subst hj
    have hm : m - 1 + 1 = m := by omega
    rw [hm, hB] at ht
    have htt : t = S.tIn (m + 1) := le_antisymm ht.2 ht.1
    rw [hm, htt]
    exact hland

/-- Extends the bound `|Ω_j| ≤ OmegaPast σ_j` on the window `[tB j, tB (j + 1)]` of the stage after
`j` from the earlier layers to layer `m - 1`, from the bound on the new window. -/
theorem past_Omega_succ {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m) (hB : S.tB m = S.tIn (m + 1))
    (hnew : ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)), |S.Omega (m - 1) t| ≤
      C.OmegaPast * S.sigma (m - 1)) :
    ∀ j, 1 ≤ j → j ≤ m + 1 - 2 → ∀ t ∈ Icc (S.tB j) (S.tB (j + 1)),
      |S.Omega j t| ≤ C.OmegaPast * S.sigma j := by
  intro j hj1 hjm t ht
  have h2 := H.two_le
  rcases Nat.lt_or_ge j (m - 1) with hjlt | hjge
  · exact H.past_Omega j hj1 (by omega) t ht
  · have hj : j = m - 1 := by omega
    subst hj
    rw [tB_pred_eq H, show m - 1 + 1 = m by omega, hB] at ht
    exact hnew t ht

/-- Extends `|ζ_1| = 1` from the new window to `[tIn 1, tIn (m + 1)]`. -/
theorem rigid_base_succ {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m)
    (hnew : ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)), ‖S.zeta 1 t‖ = 1) :
    ∀ t ∈ Icc (S.tIn 1) (S.tIn (m + 1)), ‖S.zeta 1 t‖ = 1 :=
  fun t ht ↦ (Set.Icc_subset_Icc_union_Icc ht).elim (H.rigid_base t) (hnew t)

/-- Extends the shear mass bounds of the earlier stages (integrals of `|Ω_{j-1}|` over the blend and
over the steer of stage `j`, times `sin s_j`) to stage `m`. -/
theorem shear_mass_succ {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m)
    (hnew : IntervalIntegrable (fun u ↦ |S.Omega (m - 1) u|) MeasureTheory.volume
      (S.tIn m) (S.tB m) ∧
      (∫ u in (S.tOne m)..(S.tB m), |S.Omega (m - 1) u|) * Real.sin (S.sTilt P N1 k m) ≤
        1 / 2 + C.shearMassTol ∧
      (∫ u in (S.tIn m)..(S.tOne m), |S.Omega (m - 1) u|) * Real.sin (S.sTilt P N1 k m) ≤
        C.shearMassTol) :
    ∀ j, 2 ≤ j → j ≤ m + 1 - 1 →
      IntervalIntegrable (fun u ↦ |S.Omega (j - 1) u|) MeasureTheory.volume (S.tIn j) (S.tB j) ∧
        (∫ u in (S.tOne j)..(S.tB j), |S.Omega (j - 1) u|) * Real.sin (S.sTilt P N1 k j) ≤
          1 / 2 + C.shearMassTol ∧
        (∫ u in (S.tIn j)..(S.tOne j), |S.Omega (j - 1) u|) * Real.sin (S.sTilt P N1 k j) ≤
          C.shearMassTol := by
  intro j hj2 hjm
  rcases Nat.lt_or_ge j m with hjlt | hjge
  · exact H.shear_mass j hj2 (by omega)
  · have hj : j = m := by omega
    subst hj
    exact hnew

end CloseCarry
end StageAux
end Skeleton
end AffineCore
