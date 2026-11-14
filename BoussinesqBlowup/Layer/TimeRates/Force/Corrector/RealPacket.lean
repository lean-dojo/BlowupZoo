/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Layer.TimeRates.Pieces.PieceRows.Coefficients

import CAS.CEGA
public import BoussinesqBlowup.Layer.TimeRates.T3.PhaseRows.Leibniz

/-!
# Envelope time rows of the real packets of the pieces

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `realPacket_pieces_aux_assemble`: Packages the rows of the real packets for one presentation.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

/-- Unpacks the envelope time rows of a presentation whose harmonic 0 vanishes: every coefficient is
jointly smooth and supported in the ball of radius `r`, the time derivatives of order `i ≤ jm` of
the coefficients in harmonics `l ≥ 1` have `C^m` norm at most `G l i t λ^m` for `m ≤ imax`, and
those in harmonic 0 vanish in every norm. -/
private theorem realPacket_pieces_aux_slotOut {a b : ℝ} (Q : Analysis.Pres)
    {r lam N : ℝ} {jm imax : ℕ}
    (G : ℕ → ℕ → ℝ → ℝ)
    (hz : ∀ (q : Fin 2) (t : ℝ), Q.g 0 q t = fun _ ↦ 0)
    (h : ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2,
      EnvTimeRows (Icc a b) (Q.g l q) r (G l) lam (N * l) jm imax) :
    (∀ (l : ℕ) (q : Fin 2), EnvSmooth (Icc a b) (Q.g l q)) ∧
    (∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc a b, tsupport (Q.g l q t) ⊆ Metric.ball 0 r) ∧
    (∀ i ≤ jm, ∀ m ≤ imax, ∀ t ∈ Icc a b, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun s ↦ Q.g l q s x) (Icc a b) t) ≤
        ENNReal.ofReal (G l i t * lam ^ m)) ∧
    (∀ (i m : ℕ) (t : ℝ) (q : Fin 2) (c : ℝ), 0 ≤ c →
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun s ↦ Q.g 0 q s x) (Icc a b) t) ≤
        ENNReal.ofReal c) := by
  have hz' : ∀ q : Fin 2, Q.g 0 q = fun _ _ ↦ 0 := fun q ↦ funext fun t ↦ hz q t
  have hemp : tsupport (fun _ : R2 ↦ (0 : ℝ)) = ∅ := by rw [tsupport_eq_empty_iff]; rfl
  refine ⟨fun l q ↦ ?_, fun l q t ht ↦ ?_, fun i hi m hm t ht l q hl ↦
      ((h l hl q).2 i hi t ht).bound m hm,
    fun i m t q c _ ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [hz' q]; exact contDiffOn_const
    · exact (h l hl q).1
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [hz q t, hemp]; exact Set.empty_subset _
    · have e := (h l hl q).2 0 (Nat.zero_le _) t ht
      simp only [iteratedDerivWithin_zero] at e
      exact e.supp
  · have hfun : (fun x ↦ iteratedDerivWithin i (fun s ↦ Q.g 0 q s x) (Icc a b) t) = fun _ ↦ 0 := by
      cas
    rw [hfun, Analysis.cnorm_zero]
    exact bot_le

/-- Packages the rows of the real packets for one presentation. From vanishing harmonic 0, at most
`2^jp` harmonics, and envelope time rows of size `A i t` for the temperature and `ν A i t l` for the
vorticity in each harmonic `l ≥ 1`, it derives joint smoothness, the support in the ball of radius
`r`, nonnegativity of the sizes, and the `C^m` bounds `A i t Λ^m` and `ν 2^jp A i t Λ^m` on the time
derivatives of all coefficients. -/
theorem realPacket_pieces_aux_assemble {a b : ℝ} (P : Pres2) {r Λ N ν : ℝ} {jm imax : ℕ} (jp : ℕ)
    (A : ℕ → ℝ → ℝ)
    (hν : 0 ≤ ν) (hA : ∀ i t, 0 ≤ A i t) (hΛ : 0 ≤ Λ)
    (hz : ∀ (q : Fin 2) (t : ℝ), P.th.g 0 q t = (fun _ ↦ 0) ∧ P.om.g 0 q t = (fun _ ↦ 0))
    (hL : P.th.L ≤ 2 ^ jp ∧ P.om.L ≤ 2 ^ jp)
    (h3 : ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
      EnvTimeRows (Icc a b) (P.th.g l q) r (fun i t ↦ A i t) Λ (N * l) jm imax ∧
      EnvTimeRows (Icc a b) (P.om.g l q) r (fun i t ↦ ν * A i t * l) Λ (N * l) jm imax) :
    (∀ (q : Fin 2) (t : ℝ), P.th.g 0 q t = (fun _ ↦ 0) ∧ P.om.g 0 q t = (fun _ ↦ 0)) ∧
    (P.th.L ≤ 2 ^ jp ∧ P.om.L ≤ 2 ^ jp) ∧
    (∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
      EnvTimeRows (Icc a b) (P.th.g l q) r (fun i t ↦ A i t) Λ (N * l) jm imax ∧
      EnvTimeRows (Icc a b) (P.om.g l q) r (fun i t ↦ ν * A i t * l) Λ (N * l) jm imax) ∧
    (∀ (l : ℕ) (q : Fin 2), EnvSmooth (Icc a b) (P.th.g l q) ∧ EnvSmooth (Icc a b) (P.om.g l q)) ∧
    (∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc a b,
      tsupport (P.th.g l q t) ⊆ Metric.ball 0 r ∧ tsupport (P.om.g l q t) ⊆ Metric.ball 0 r) ∧
    (∀ (i : ℕ) (t : ℝ), 0 ≤ A i t) ∧
    (∀ (i : ℕ) (t : ℝ), 0 ≤ ν * 2 ^ jp * A i t) ∧
    (∀ i ≤ jm, ∀ m ≤ imax, ∀ t ∈ Icc a b, ∀ (l : ℕ) (q : Fin 2),
      (l ≤ P.th.L → Analysis.cnorm m (fun x ↦
        iteratedDerivWithin i (fun s ↦ P.th.g l q s x) (Icc a b) t) ≤
        ENNReal.ofReal (A i t * Λ ^ m)) ∧
      (l ≤ P.om.L → Analysis.cnorm m (fun x ↦
        iteratedDerivWithin i (fun s ↦ P.om.g l q s x) (Icc a b) t) ≤
        ENNReal.ofReal (ν * 2 ^ jp * A i t * Λ ^ m))) := by
  obtain ⟨hsT, hsuT, hrT, hzT⟩ :=
    realPacket_pieces_aux_slotOut P.th (fun _ i t ↦ A i t) (fun q t ↦ (hz q t).1)
    (fun l hl q ↦ (h3 l hl q).1)
  obtain ⟨hsO, hsuO, hrO, hzO⟩ :=
    realPacket_pieces_aux_slotOut P.om (fun l i t ↦ ν * A i t * l) (fun q t ↦ (hz q t).2)
    (fun l hl q ↦ (h3 l hl q).2)
  refine ⟨hz, hL, h3, fun l q ↦ ⟨hsT l q, hsO l q⟩, fun l q t ht ↦
      ⟨hsuT l q t ht, hsuO l q t ht⟩, hA,
    fun i t ↦ by have := hA i t; positivity, fun i hi m hm t ht l q ↦ ⟨fun hl ↦ ?_, fun hl ↦ ?_⟩⟩
  · rcases Nat.eq_zero_or_pos l with rfl | hl1
    · exact hzT i m t q _ (by have := hA i t; positivity)
    · exact hrT i hi m hm t ht l q hl1
  · rcases Nat.eq_zero_or_pos l with rfl | hl1
    · exact hzO i m t q _ (by have := hA i t; positivity)
    · refine (hrO i hi m hm t ht l q hl1).trans (ENNReal.ofReal_le_ofReal ?_)
      have hl2 : (l : ℝ) ≤ 2 ^ jp := by exact_mod_cast hl.trans hL.2
      have hAi := hA i t
      calc ν * A i t * l * Λ ^ m ≤ ν * A i t * 2 ^ jp * Λ ^ m := by gcongr
        _ = ν * 2 ^ jp * A i t * Λ ^ m := by ring

end Layer
end BoussinesqBlowup
