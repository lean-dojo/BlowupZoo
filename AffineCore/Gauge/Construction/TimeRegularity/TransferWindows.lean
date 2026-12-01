/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAnalysis.Facets
public import AffineCore.Gauge.Statement.Ladders
public import AffineCore.Gauge.Proofs.TimeRegularity.CovectorLengthSizes
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# From stage windows to the whole tail

Proposition 4.20 transfers bounds proved on each stage window `Wwin l = [t_in l, t_b l]` to the tail
`Iwin m = [t_in m, T_*)`. The bookkeeping: every time of the tail lies in some later stage window
(`transfer_locate`), derivatives within a window agree with derivatives within the tail for smooth
functions (`transfer_deriv_window`), the readings are smooth on every tail, and `transfer_piControl`
turns window bounds of the form `C j M l j` that are uniform in `l` into `Π`-control on the tail.
-/

public section

noncomputable section
open Set Filter Topology
open scoped ContDiff

open AffineCore.StageAnalysis

namespace AffineCore.TimeRegularity

open SkeletonReadout

namespace TransferAux

/-- Every later stage window lies in the tail of an earlier stage: `Wwin l ⊆ Iwin q` for
`1 ≤ q ≤ l`. -/
theorem transfer_Wwin_subset_Iwin {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {q l : ℕ} (hq : 1 ≤ q) (hql : q ≤ l) :
    S.Wwin l ⊆ S.Iwin q := fun t ht ↦
  ⟨(TimeRegularity.SizesZ2Closed.tIn_mono hS hq hql).trans ht.1,
    lt_of_le_of_lt ht.2 (hS.tB_lt_Tstar (by omega))⟩

/-- Every time of the tail `Iwin m` lies in the window of some stage `l ≥ m`, because the planting
times tend to `T_*`. -/
theorem transfer_locate {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ S.Iwin m) : ∃ l : ℕ, m ≤ l ∧ t ∈ S.Wwin l := by
  classical
  have hev : ∀ᶠ l in atTop, t < S.tIn l := hS.tIn_tendsto.eventually (lt_mem_nhds ht.2)
  obtain ⟨L, hL⟩ := (hev.and (eventually_ge_atTop m)).exists
  let bad : ℕ → Prop := fun l ↦ m ≤ l ∧ t < S.tIn l
  have hex : ∃ l, bad l := ⟨L, hL.2, hL.1⟩
  have hl₁ : bad (Nat.find hex) := Nat.find_spec hex
  have hl₁m : m < Nat.find hex := by
    rcases Nat.lt_or_ge m (Nat.find hex) with h | h
    · exact h
    · have heq : Nat.find hex = m := le_antisymm h hl₁.1
      have := hl₁.2
      rw [heq] at this
      exact absurd ht.1 (not_le.2 this)
  refine ⟨Nat.find hex - 1, by omega, ?_, ?_⟩
  · by_contra hlt
    have hbad : bad (Nat.find hex - 1) := ⟨by omega, not_le.1 hlt⟩
    exact Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega) hbad
  · have h4 := hS.tB_eq_tIn_succ (show 1 ≤ Nat.find hex - 1 by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at h4
    rw [h4]
    exact hl₁.2.le

/-- For `f` smooth on the tail `Iwin m`, iterated derivatives within a later stage window agree with
those within the tail. -/
theorem transfer_deriv_window {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (hS : ReadoutFacts W P ε N1 k S) {m l : ℕ} (hm : 1 ≤ m) (hml : m ≤ l) {f : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f (S.Iwin m)) (j : ℕ) {t : ℝ} (ht : t ∈ S.Wwin l) :
    iteratedDerivWithin j f (S.Wwin l) t = iteratedDerivWithin j f (S.Iwin m) t := by
  have hsub : S.Wwin l ⊆ S.Iwin m := transfer_Wwin_subset_Iwin hS hm hml
  have hl : 1 ≤ l := hm.trans hml
  have hab : S.tIn l < S.tB l :=
    (hS.tIn_lt_tA hl).trans ((hS.tA_lt_tOne hl).trans (hS.tOne_lt_tB hl))
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hab) (uniqueDiffOn_Ico _ _)
      (hf.of_le (by exact_mod_cast le_top)) ht]

/-- Tails shrink as the stage grows: `Iwin m ⊆ Iwin i` for `1 ≤ i ≤ m`. -/
theorem transfer_Iwin_subset_Iwin {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {i m : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    S.Iwin m ⊆ S.Iwin i := fun _ ht ↦
      ⟨(TimeRegularity.SizesZ2Closed.tIn_mono hS hi him).trans ht.1, ht.2⟩

/-- Every tail lies in `[0, T_*)`. -/
private theorem transfer_Iwin_subset_Ico_zero {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
    S.Iwin m ⊆ Ico 0 S.Tstar := fun _ ht ↦
  ⟨(zero_le_one.trans (hS.tIn_one.symm.le.trans
    (TimeRegularity.SizesZ2Closed.tIn_mono hS le_rfl hm))).trans ht.1, ht.2⟩

/-- The stirring angle `ψ` is smooth on every tail. -/
theorem transfer_psi_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
    ContDiffOn ℝ ∞ S.psi (S.Iwin m) := hS.a.1.mono (transfer_Iwin_subset_Ico_zero hS hm)

/-- The covector `ζ_i` is smooth on the tail of every later stage. -/
theorem transfer_zeta_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {i m : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    ContDiffOn ℝ ∞ (S.zeta i) (S.Iwin m) :=
  (hS.junctions.1 i hi).2.2.1.mono (transfer_Iwin_subset_Iwin hS hi him)

/-- The tilt `φ_i` is smooth on the tail of every later stage. -/
private theorem transfer_phi_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {i m : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    ContDiffOn ℝ ∞ (S.phi i) (S.Iwin m) :=
  (hS.junctions.1 i hi).2.2.2.1.mono (transfer_Iwin_subset_Iwin hS hi him)

/-- The amplitude `Θ_i` is smooth on the tail of every later stage. -/
theorem transfer_Theta_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {i m : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    ContDiffOn ℝ ∞ (S.Theta i) (S.Iwin m) :=
  (hS.junctions.1 i hi).2.2.2.2.1.mono (transfer_Iwin_subset_Iwin hS hi him)

/-- The vorticity amplitude `Ω_i` is smooth on the tail of every later stage. -/
theorem transfer_Omega_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {i m : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    ContDiffOn ℝ ∞ (S.Omega i) (S.Iwin m) :=
  (hS.junctions.1 i hi).2.2.2.2.2.mono (transfer_Iwin_subset_Iwin hS hi him)

/-- The tilt reading `tilt i` (minus `ψ` for the base, `φ_i` for a layer) is smooth on the tail of
every stage `m ≥ i`. -/
theorem transfer_tilt_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {i m : ℕ} (him : i ≤ m) (hm : 1 ≤ m) :
    ContDiffOn ℝ ∞ (S.tilt i) (S.Iwin m) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have : S.tilt 0 = fun t ↦
        -S.psi t := by funext t; unfold SkeletonReadout.tilt; rw [ite_eq_left rfl]
    rw [this]; exact (transfer_psi_smooth hS hm).neg
  · have :
        S.tilt i = S.phi i := by funext t; unfold SkeletonReadout.tilt; rw [ite_eq_right (by omega)]
    rw [this]; exact transfer_phi_smooth hS hi him

/-- For `f` smooth on the tail and `[a, b]` inside it with `a < b`, iterated derivatives within
`[a, b]` agree with those within the tail. -/
theorem transfer_deriv_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : SkeletonReadout} {m : ℕ} {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ S.Iwin m)
    {f : ℝ → E} (hf : ContDiffOn ℝ ∞ f (S.Iwin m)) (j : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    iteratedDerivWithin j f (Icc a b) t = iteratedDerivWithin j f (S.Iwin m) t := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hab) (uniqueDiffOn_Ico _ _)
      (hf.of_le (by exact_mod_cast le_top)) ht]

/-- Transfer to `Π`-control: if `f` is smooth on the tail of stage `m` and bounded by `S` there, and
on every later stage window its `j`-th derivative is at most `C j M l j ≤ C' j Pr^j S`, then `f` is
`Π`-controlled on `[t_in m, T_*)` with constants `C'` and rate `Pr`. -/
theorem transfer_piControl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (hS : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) {f : ℝ → E} {n : ℕ} {C C' : ℕ → ℝ}
    {Sz Pr : ℝ} {M : ℕ → ℕ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (S.Iwin m)) (hsize : ∀ t ∈ S.Iwin m, ‖f t‖ ≤ Sz)
    (hwin : ∀ l : ℕ, m ≤ l → ∀ j : ℕ, 1 ≤ j → j ≤ n → ∀ t ∈ S.Wwin l,
      ‖iteratedDerivWithin j f (S.Wwin l) t‖ ≤ C j * M l j)
    (hM : ∀ l : ℕ, m ≤ l → ∀ j : ℕ, 1 ≤ j → j ≤ n → C j * M l j ≤ C' j * Pr ^ j * Sz)
    (hC'0 : 1 ≤ C' 0) :
    Ladders.IsPiControlled C' n (S.tIn m) S.Tstar f Sz Pr := by
  refine ⟨hf, fun j hj t ht ↦ ?_⟩
  obtain ⟨l, hml, htl⟩ := transfer_locate hS hm ht
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rw [iteratedDerivWithin_zero, pow_zero, mul_one]
    have h0 : 0 ≤ Sz := (norm_nonneg _).trans (hsize t ht)
    calc ‖f t‖ ≤ Sz := hsize t ht
      _ = 1 * Sz := (one_mul _).symm
      _ ≤ C' 0 * Sz := mul_le_mul_of_nonneg_right hC'0 h0
  · have hbr := transfer_deriv_window hS hm hml hf j htl
    rw [show iteratedDerivWithin j f (Ico (S.tIn m) S.Tstar) t =
        iteratedDerivWithin j f (S.Wwin l) t
      from hbr.symm]
    exact (hwin l hml j hj1 hj t htl).trans (hM l hml j hj1 hj)

end TransferAux

end AffineCore.TimeRegularity

end
