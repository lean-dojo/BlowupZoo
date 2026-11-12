/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.CarriedDrift
import AffineCore.Skeleton.Framework.StageAux.RecoverBLeaves
import AffineCore.Skeleton.Framework.StageAux.RecoverBPampBoxes
public import AffineCore.Skeleton.Framework.StageAux.BlendRates

/-!
# Drift of the covector lengths during the blend

We bound the drift of `rho = log ‖ζ‖` of the older layers during the blend of a later stage. Its
rate is the rotation sum of the layers below, so with vorticities at most `ohi sigma` and relative
tilts at most `vhi tiltScale` it drifts by at most `rbc_d_rate · (t - a)` (`rbc_d_rho_drift_gen`).
In the assumed blend boxes this gives `rbc_d_rho_drift_blend` with the bound `rbcDDriftBound`.
-/

public section

noncomputable section

open Set BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverBCompactDriftAux

open Protocol Protocol.StageSetup BoxesGeneric BoxesGrowth OldStrainState CarriedDrift

/-- The drift rate bound of `rho` of layer `i`: the vorticity bounds of the layers below times their
tilt sums up to `i`. -/
@[expose] def rbcDRate (ohi vhi : ℝ) (pd : ProtocolData) (j : ℕ) (i : Fin (j + 1)) : ℝ :=
  ∑ k : Fin (j + 1), if k < i then ohi * sigAt pd k * c3TiltSum vhi pd j k i else 0

/-- With nonnegative bounds and scales, the drift rate bound is nonnegative. -/
theorem rbc_d_rate_nonneg {ohi vhi : ℝ} {pd : ProtocolData} {j : ℕ} (hohi : 0 ≤ ohi)
    (hvhi : 0 ≤ vhi) (hσ : ∀ l : ℕ, l + 1 < j → 0 ≤ sigAt pd l)
    (hs : ∀ l : ℕ, l < j → 0 ≤ tiltScaleAt pd l) (i : Fin (j + 1)) (hi : i.val < j) :
    0 ≤ rbcDRate ohi vhi pd j i := by
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs with hk
  · have hkj : k.val + 1 < j := by have := Fin.lt_def.1 hk; omega
    refine mul_nonneg (mul_nonneg hohi (hσ k hkj)) (Finset.sum_nonneg fun l _ ↦ ?_)
    split_ifs with hl
    · exact mul_nonneg hvhi (hs l (by have := Fin.le_def.1 hl.2; omega))
    · exact le_rfl
  · exact le_rfl

/-- Along a solution with upward covectors and the vorticity and tilt bounds, `rho` of layer `i`
drifts by at most `rbc_d_rate (t - a)`. -/
private theorem rbc_d_rho_drift_gen {pd : ProtocolData} {j : ℕ} {eta : ℝ → ℝ}
    {u : ℝ → StageState (j + 1) → ℝ} {U : Set (StageState (j + 1))} {a b : ℝ}
    {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn (StageField.fieldWith eta (setupAt pd j).P u) U a b x) {vhi ohi : ℝ}
    (hvth : ∀ s ∈ Icc a b, ∀ l : Fin (j + 1), 0 < l.val → l.val < j →
      0 ≤ relTilt (setupAt pd j).P (x s) l ∧
        relTilt (setupAt pd j).P (x s) l ≤ vhi * tiltScaleAt pd l)
    (hom : ∀ s ∈ Icc a b, ∀ k : Fin (j + 1), k.val + 1 < j →
      |(x s).Omega k| ≤ ohi * sigAt pd k)
    (hramp : ∀ t (k : Fin (j + 1)), 0 ≤ Readings.ramp eta (setupAt pd j).P t k ∧
      Readings.ramp eta (setupAt pd j).P t k ≤ 1)
    (i : Fin (j + 1)) (hi : i.val < j)
    (hchart : ∀ t ∈ Icc a b, ∀ k : Fin (j + 1), k ≤ i →
      0 < Readings.zeta (setupAt pd j).P (x t) k 1)
    {t : ℝ} (ht : t ∈ Icc a b) :
    |Readings.rho (setupAt pd j).P (x t) i - Readings.rho (setupAt pd j).P (x a) i| ≤
      rbcDRate ohi vhi pd j i * (t - a) := by
  set P := (setupAt pd j).P
  have hne : ∀ (v : R2), 0 < v 1 → v ≠ 0 := fun v hv h ↦ by
    rw [h] at hv; exact lt_irrefl (0 : ℝ) hv
  have hz : ∀ s ∈ Icc a b, Readings.zeta P (x s) i ≠ 0 :=
    fun s hs ↦ hne _ (hchart s hs i le_rfl)
  have hci : ∀ s ∈ Ioo a b, 0 < Readings.zeta P (x s) i 1 :=
    fun s hs ↦ hchart s (Ioo_subset_Icc_self hs) i le_rfl
  have hck : ∀ s ∈ Ioo a b, ∀ k : Fin (j + 1), k < i → 0 < Readings.zeta P (x s) k 1 :=
    fun s hs k hk ↦ hchart s (Ioo_subset_Icc_self hs) k hk.le
  have hw : ∀ s ∈ Ioo a b, ∀ k : Fin (j + 1), k < i →
      |Readings.ramp eta P s k| ≤ (fun _ : Fin (j + 1) ↦ (1 : ℝ)) k := by
    intro s _ k _
    obtain ⟨h0, h1⟩ := hramp s k
    exact abs_le.2 ⟨by linarith, h1⟩
  have hΩ : ∀ s ∈ Ioo a b, ∀ k : Fin (j + 1), k < i →
      |(x s).Omega k| ≤ (fun k : Fin (j + 1) ↦ ohi * sigAt pd k) k := by
    intro s hs k hk
    exact hom s (Ioo_subset_Icc_self hs) k (by have := Fin.lt_def.1 hk; omega)
  have hθ : ∀ s ∈ Ioo a b, ∀ k : Fin (j + 1), k < i →
      |thetaIdx P (x s) k i| ≤ (fun k ↦ c3TiltSum vhi pd j k i) k := by
    intro s hs k hk
    have hsI := Ioo_subset_Icc_self hs
    exact (abs_thetaIdx_le P (x s) k i hk.le (hi := fun l ↦ vhi * tiltScaleAt pd l)
      (fun l hkl hli ↦ hvth s hsI l (by have := Fin.lt_def.1 hkl; omega)
        (by have := Fin.le_def.1 hli; omega))).2
  have h := RecoverGParentCore.rho_drift_abs_le_along hx i hz hci hck hw hΩ hθ ht
  refine h.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs
  · ring
  · rfl

/-- The drift rate bound with the vorticity and tilt bands of the blend boxes. -/
@[expose]
def rbcDDriftBound (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) (i : Fin (j + 1)) : ℝ :=
  rbcDRate (BlendRates.omOldAbsB c) c.carried.vthOldHiA pd j i

/-- In the assumed blend boxes, the relative tilt of each layer below the newest lies in its band
times its tilt scale. -/
private theorem rbc_d_relTilt_window {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)} (h : (blendBoxes c pd j).InAssumed y) (l : Fin (j + 1))
    (hlj : l.val < j) :
    c.carried.vthOldLoA * tiltScaleAt pd l ≤ relTilt (setupAt pd j).P y l ∧
      relTilt (setupAt pd j).P y l ≤ c.carried.vthOldHiA * tiltScaleAt pd l := by
  have hb := bound_of_inAssumed_blend h (spec_varthetaAll_mem_blend c pd j ⟨l.val, hlj⟩)
  have hcast : (⟨l.val, hlj⟩ : Fin j).castSucc = l := Fin.ext rfl
  simp only [specVarthetaAll, hcast] at hb
  rwa [RecoverBPampBoxes.varthetaIdx_eq_relTilt] at hb

/-- In the assumed blend boxes, each older vorticity is at most `omOldAbsB · sigAt k`. -/
private theorem rbc_d_abs_Omega_old_le {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)} (h : (blendBoxes c pd j).InAssumed y) (k : Fin (j + 1))
    (hkj : k.val + 1 < j) (hσ : 0 ≤ sigAt pd k) :
    |y.Omega k| ≤ BlendRates.omOldAbsB c * sigAt pd k := by
  have hb := bound_of_inAssumed_blend h (spec_OmegaOld_mem_blend c pd j ⟨k.val, by omega⟩)
  have hk : (⟨(⟨k.val, (by omega : k.val < j - 1)⟩ : Fin (j - 1)).val, by omega⟩ :
      Fin (j + 1)) = k := Fin.ext rfl
  simp only [spec_OmegaOld, hk] at hb
  obtain ⟨hlo, hhi⟩ := hb
  rw [abs_le]
  constructor
  · have h1 : -BlendRates.omOldAbsB c ≤ c.carried.omOldLoA := by
      have := neg_abs_le c.carried.omOldLoA
      have := le_max_left |c.carried.omOldLoA| |c.carried.omOldHiA|
      unfold BlendRates.omOldAbsB; linarith
    calc -(BlendRates.omOldAbsB c * sigAt pd k) = -BlendRates.omOldAbsB c * sigAt pd k := by ring
      _ ≤ c.carried.omOldLoA * sigAt pd k := mul_le_mul_of_nonneg_right h1 hσ
      _ ≤ y.Omega k := hlo
  · have h2 : c.carried.omOldHiA ≤ BlendRates.omOldAbsB c :=
      (le_abs_self _).trans (le_max_right _ _)
    exact hhi.trans (mul_le_mul_of_nonneg_right h2 hσ)

/-- Along a run in the assumed blend boxes with upward covectors, `rho` of layer `i` drifts by at
most `rbc_d_driftBound (t - a)`. -/
theorem rbc_d_rho_drift_blend (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) {a b : ℝ}
    {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).preField pd.pr pd.th) ((setupAt pd j).U pd.th) a b x)
    (hass : ∀ t ∈ Icc a b, (blendBoxes c pd j).InAssumed (x t))
    (hramp : ∀ t (k : Fin (j + 1)), 0 ≤ Readings.ramp pd.pr.eta (setupAt pd j).P t k ∧
      Readings.ramp pd.pr.eta (setupAt pd j).P t k ≤ 1)
    (hvlo : 0 ≤ c.carried.vthOldLoA) (hσ : ∀ l : ℕ, l + 1 < j → 0 ≤ sigAt pd l)
    (hs : ∀ l : ℕ, l < j → 0 ≤ tiltScaleAt pd l)
    (i : Fin (j + 1)) (hi : i.val < j)
    (hchart : ∀ t ∈ Icc a b, ∀ k : Fin (j + 1), k ≤ i →
      0 < Readings.zeta (setupAt pd j).P (x t) k 1)
    {t : ℝ} (ht : t ∈ Icc a b) :
    |Readings.rho (setupAt pd j).P (x t) i - Readings.rho (setupAt pd j).P (x a) i| ≤
      rbcDDriftBound c pd j i * (t - a) := by
  rw [RecoverBLeaves.preField_eq_fieldWith] at hx
  refine rbc_d_rho_drift_gen hx (fun s hs' l _ hlj ↦ ?_) (fun s hs' k hk ↦ ?_) hramp i hi
    hchart ht
  · obtain ⟨hlo, hhi⟩ := rbc_d_relTilt_window (hass s hs') l hlj
    exact ⟨(mul_nonneg hvlo (hs l hlj)).trans hlo, hhi⟩
  · exact rbc_d_abs_Omega_old_le (hass s hs') k hk (hσ k hk)

end RecoverBCompactDriftAux
end StageAux
end Skeleton
end AffineCore
