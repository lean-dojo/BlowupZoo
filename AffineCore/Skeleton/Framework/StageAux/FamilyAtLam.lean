/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.LemmaS.Closure

/-!
# The family readout at the selected kick

Under `familyAtLam` (the family trajectory at the selected kick `lam m` is the stage trajectory on
the stage window), every field of the family readout at that kick agrees with the readout on
`[tIn m, tB m]`: `ψ`, `psidot`, the covectors and tilts, `Θ`, `Ω`, `Pamp`, `ρ`, `Aamp`, the relative
tilts and the pair angles. So the bootstrap statements `BootBB1`, `BootBB2` and `BootB` hold for
one exactly when they hold for the other.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace FamilyAtLam

open LemmaS

/-- At the selected kick, `ψ` of the family readout and of the readout agree on the stage window. -/
private theorem atLam_psi_eq {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m)) :
    (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).psi t =
      (Protocol.readout W P N1 k).psi t :=
  (h.2 t ht).1

/-- At the selected kick, `psidot` of the two readouts agrees on `[tIn m, tB m)`. -/
theorem atLam_psidot_eq {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) {t : ℝ}
    (ht : t ∈ Ico ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m)) :
    (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).psidot t =
      (Protocol.readout W P N1 k).psidot t :=
  h.1 t ht

/-- At the selected kick, the covectors of layers `1 ≤ j ≤ m` agree on the stage window. -/
theorem atLam_zeta_eq {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m))
    {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).zeta j t =
      (Protocol.readout W P N1 k).zeta j t :=
  ((h.2 t ht).2 j hj hjm).2.2.1

/-- At the selected kick, the tilts of layers `1 ≤ j ≤ m` agree on the stage window. -/
theorem atLam_phi_eq {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m))
    {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).phi j t =
      (Protocol.readout W P N1 k).phi j t :=
  ((h.2 t ht).2 j hj hjm).2.2.2.1

/-- At the selected kick, `Θ` of layers `1 ≤ j ≤ m` agrees on the stage window. -/
theorem atLam_Theta_eq {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m))
    {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).Theta j t =
      (Protocol.readout W P N1 k).Theta j t :=
  ((h.2 t ht).2 j hj hjm).2.2.2.2.1

/-- At the selected kick, `Ω` of layers `1 ≤ j ≤ m` agrees on the stage window. -/
theorem atLam_Omega_eq {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m))
    {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).Omega j t =
      (Protocol.readout W P N1 k).Omega j t :=
  ((h.2 t ht).2 j hj hjm).2.2.2.2.2

/-- At the selected kick, `Pamp` of layers `1 ≤ j ≤ m` agrees on the stage window. -/
theorem atLam_Pamp_eq {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m))
    {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).Pamp j t =
      (Protocol.readout W P N1 k).Pamp j t := by
  unfold SkeletonReadout.Pamp; rw [atLam_Theta_eq h ht hj hjm]

/-- At the selected kick, `ρ` of layers `1 ≤ j ≤ m` agrees on the stage window. -/
theorem atLam_rho_eq {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m))
    {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).rho j t =
      (Protocol.readout W P N1 k).rho j t := by
  unfold SkeletonReadout.rho; rw [atLam_zeta_eq h ht hj hjm]

/-- At the selected kick, `Aamp` of every layer `j ≤ m` agrees on the stage window. -/
theorem atLam_Aamp_eq {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m))
    {j : ℕ} (hjm : j ≤ m) :
    (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).Aamp P N1 j t =
      (Protocol.readout W P N1 k).Aamp P N1 j t := by
  unfold SkeletonReadout.Aamp
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right (Nat.pos_iff_ne_zero.1 hj), ite_eq_right (Nat.pos_iff_ne_zero.1 hj),
      atLam_zeta_eq h ht hj hjm]
    unfold SkeletonReadout.Pamp
    rw [atLam_Theta_eq h ht hj hjm]

/-- At the selected kick, the tilts of all layers `j ≤ m`, the base included, agree on the stage
window. -/
private theorem atLam_tilt_eq {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m))
    {j : ℕ} (hjm : j ≤ m) :
    (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).tilt j t =
      (Protocol.readout W P N1 k).tilt j t := by
  unfold SkeletonReadout.tilt
  rcases Nat.eq_zero_or_pos j with hj | hj
  · rw [ite_eq_left hj, ite_eq_left hj, atLam_psi_eq h ht]
  · rw [ite_eq_right (Nat.pos_iff_ne_zero.1 hj), ite_eq_right (Nat.pos_iff_ne_zero.1 hj),
      atLam_phi_eq h ht hj hjm]

/-- At the selected kick, the relative tilts of layers `j ≤ m` agree on the stage window. -/
theorem atLam_vartheta_eq {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m))
    {j : ℕ} (hjm : j ≤ m) :
    (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).vartheta j t =
      (Protocol.readout W P N1 k).vartheta j t := by
  unfold SkeletonReadout.vartheta
  rw [atLam_tilt_eq h ht hjm, atLam_tilt_eq h ht (le_trans (Nat.sub_le j 1) hjm)]

/-- At the selected kick, the angles between layers `i, j ≤ m` agree on the stage window. -/
theorem atLam_thetaPair_eq {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m))
    {i j : ℕ} (him : i ≤ m) (hjm : j ≤ m) :
    (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).thetaPair i j t =
      (Protocol.readout W P N1 k).thetaPair i j t := by
  unfold SkeletonReadout.thetaPair
  rw [atLam_tilt_eq h ht him, atLam_tilt_eq h ht hjm]

/-- At the selected kick, `BootBB1` at a time of the stage window holds for the family readout
exactly when it holds for the readout. -/
private theorem atLam_bootB_B1 {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) (hm : 2 ≤ m) (ε : ℝ) {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m)) :
    BootBB1 W P ε N1 k (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m))
        m t ↔
      BootBB1 W P ε N1 k (Protocol.readout W P N1 k) m t := by
  unfold BootBB1
  rw [atLam_phi_eq h ht (by omega) (Nat.sub_le m 1), atLam_phi_eq h ht (by omega) le_rfl,
    atLam_vartheta_eq h ht le_rfl, atLam_Omega_eq h ht (by omega) (Nat.sub_le m 1),
    atLam_zeta_eq h ht (by omega) (Nat.sub_le m 1), atLam_zeta_eq h ht (by omega) le_rfl]
  exact Iff.rfl

/-- At the selected kick, `BootBB2` at a time of the stage window holds for the family readout
exactly when it holds for the readout. -/
private theorem atLam_bootB_B2 {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) (hm : 2 ≤ m) (ε : ℝ) {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m)) :
    BootBB2 W P ε N1 k (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m))
        m t ↔
      BootBB2 W P ε N1 k (Protocol.readout W P N1 k) m t := by
  unfold BootBB2
  refine and_congr (forall_congr' fun j ↦ forall_congr' fun hj ↦ forall_congr' fun hjm ↦ ?_)
    (and_congr (forall_congr' fun j ↦ forall_congr' fun hj ↦ forall_congr' fun hjm ↦ ?_) ?_)
  · rw [atLam_Omega_eq h ht hj (by omega), atLam_Aamp_eq h ht (by omega)]
    exact Iff.rfl
  · rw [atLam_vartheta_eq h ht (by omega), atLam_zeta_eq h ht hj (by omega)]
    exact Iff.rfl
  · rw [atLam_Aamp_eq h ht (Nat.sub_le m 1)]
    exact Iff.rfl

/-- At the selected kick, `BootB` up to `t' ≤ tB m` holds for the family readout exactly when it
holds for the readout. -/
theorem atLam_bootB {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) (hm : 2 ≤ m) (ε : ℝ) {t' : ℝ}
    (ht' : t' ≤ (Protocol.readout W P N1 k).tB m) :
    BootB W P ε N1 k (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m))
        m t' ↔
      BootB W P ε N1 k (Protocol.readout W P N1 k) m t' := by
  unfold BootB bootB_1 bootB_2
  refine and_congr (forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_)
    (forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_)
  · exact atLam_bootB_B1 h hm ε ⟨ht.1, ht.2.trans ht'⟩
  · exact atLam_bootB_B2 h hm ε ⟨ht.1, ht.2.trans ht'⟩

end FamilyAtLam
end StageAux
end Skeleton
end AffineCore
