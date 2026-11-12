/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Protocol.Protocol
import AffineCore.Framework.ODE.Stage1Basics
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
import Mathlib.Tactic.Echelon.Zsqrtd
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Planting a layer and restricting to older layers

Bookkeeping for `plant`, which adds a newest layer to a planting or a state, and `restrict` and
`restrictTo`, which drop the layers above `n`. Planting leaves the older layers, their covectors,
ramps, amplitudes, feedback rates and the gradient below them unchanged, and the newest layer
carries exactly the data it was planted with. The readings of a restricted state are those of the
full state on the kept layers.

In `plantState`, the initial state of a stage, the new layer has the identity flow map, `Theta`
equal to the seed, `Omega` equal to `ustar` times the seed (the growing mode), and covector `p`, a
unit vector `unitAt s` in the protocol.
-/

public section

noncomputable section

open BoussinesqBlowup

namespace AffineCore

namespace Planting

/-- Planting a layer keeps the covector directions of the older layers. -/
private theorem p_plant_castSucc {m : ℕ} (P : Planting m) (p : R2) (N tin Gam : ℝ) (i : Fin m) :
    (P.plant p N tin Gam).p i.castSucc = P.p i := Fin.snoc_castSucc (α := fun _ ↦ R2) _ _ _

/-- Planting a layer keeps the frequencies of the older layers. -/
private theorem Nlay_plant_castSucc {m : ℕ} (P : Planting m) (p : R2) (N tin Gam : ℝ) (i : Fin m) :
    (P.plant p N tin Gam).Nlay i.castSucc = P.Nlay i := Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ _

/-- Planting a layer keeps the planting times of the older layers. -/
private theorem tin_plant_castSucc {m : ℕ} (P : Planting m) (p : R2) (N tin Gam : ℝ) (i : Fin m) :
    (P.plant p N tin Gam).tin i.castSucc = P.tin i := Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ _

/-- Planting a layer keeps the rates of the older layers. -/
private theorem Gam_plant_castSucc {m : ℕ} (P : Planting m) (p : R2) (N tin Gam : ℝ) (i : Fin m) :
    (P.plant p N tin Gam).Gam i.castSucc = P.Gam i := Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ _

/-- Planting a layer keeps the base amplitude `A0`. -/
private theorem A0_plant {m : ℕ} (P : Planting m) (p : R2) (N tin Gam : ℝ) :
    (P.plant p N tin Gam).A0 = P.A0 := rfl

/-- The newest layer of `P.plant p N tin Gam` has covector direction `p`. -/
theorem p_plant_last {m : ℕ} (P : Planting m) (p : R2) (N tin Gam : ℝ) :
    (P.plant p N tin Gam).p (Fin.last m) = p := Fin.snoc_last (α := fun _ ↦ R2) _ _

/-- The newest layer of `P.plant p N tin Gam` has frequency `N`. -/
theorem Nlay_plant_last {m : ℕ} (P : Planting m) (p : R2) (N tin Gam : ℝ) :
    (P.plant p N tin Gam).Nlay (Fin.last m) = N := Fin.snoc_last (α := fun _ ↦ ℝ) _ _

/-- The newest layer of `P.plant p N tin Gam` is planted at `tin`. -/
private theorem tin_plant_last {m : ℕ} (P : Planting m) (p : R2) (N tin Gam : ℝ) :
    (P.plant p N tin Gam).tin (Fin.last m) = tin := Fin.snoc_last (α := fun _ ↦ ℝ) _ _

/-- The newest layer of `P.plant p N tin Gam` has rate `Gam`. -/
private theorem Gam_plant_last {m : ℕ} (P : Planting m) (p : R2) (N tin Gam : ℝ) :
    (P.plant p N tin Gam).Gam (Fin.last m) = Gam := Fin.snoc_last (α := fun _ ↦ ℝ) _ _

/-- The planting of the first `n` layers of a planting of `m ≥ n` layers. -/
def restrictTo {m : ℕ} (n : ℕ) (h : n ≤ m) (P : Planting m) : Planting n where
  p := fun i ↦ P.p (Fin.castLE h i)
  Nlay := fun i ↦ P.Nlay (Fin.castLE h i)
  tin := fun i ↦ P.tin (Fin.castLE h i)
  Gam := fun i ↦ P.Gam (Fin.castLE h i)
  A0 := P.A0

/-- The restricted planting keeps the frequencies of the kept layers. -/
private theorem Nlay_restrictTo {m : ℕ} (n : ℕ) (h : n ≤ m) (P : Planting m) (i : Fin n) :
    (P.restrictTo n h).Nlay i = P.Nlay (Fin.castLE h i) := rfl

/-- The restricted planting keeps the base amplitude. -/
private theorem A0_restrictTo {m : ℕ} (n : ℕ) (h : n ≤ m) (P : Planting m) :
    (P.restrictTo n h).A0 = P.A0 := rfl

/-- Restricting a planted planting to its older layers gives back the original planting. -/
theorem restrictTo_plant {m : ℕ} (P : Planting m) (p : R2) (N tin Gam : ℝ) :
    (P.plant p N tin Gam).restrictTo m (Nat.le_succ m) = P := by
  have hc : ∀ i : Fin m, Fin.castLE (Nat.le_succ m) i = i.castSucc := fun _ ↦ rfl
  cases P
  simp only [restrictTo, plant, hc, Fin.snoc_castSucc]

/-- A planting of `m + 1` layers is its first `m` layers with the last layer planted again. -/
private theorem plant_restrictTo_last {m : ℕ} (Q : Planting (m + 1)) :
    (Q.restrictTo m (Nat.le_succ m)).plant (Q.p (Fin.last m)) (Q.Nlay (Fin.last m))
      (Q.tin (Fin.last m))
      (Q.Gam (Fin.last m)) = Q := by
  have hc : ∀ i : Fin m, Fin.castLE (Nat.le_succ m) i = i.castSucc := fun _ ↦ rfl
  cases Q
  simp only [restrictTo, plant, hc]
  congr 1 <;> exact Fin.snoc_init_self _

end Planting

namespace StageState

/-- Planting a layer keeps the flow maps of the older layers of the state. -/
theorem M_plant_castSucc {m : ℕ} (x : StageState m) (ℓ : Layer) (i : Fin m) :
    (x.plant ℓ).M i.castSucc = x.M i :=
  congrArg Layer.M (layer_plant_castSucc x ℓ i)

/-- Planting a layer keeps the temperature amplitudes of the older layers. -/
theorem Theta_plant_castSucc {m : ℕ} (x : StageState m) (ℓ : Layer) (i : Fin m) :
    (x.plant ℓ).Theta i.castSucc = x.Theta i :=
  congrArg Layer.Theta (layer_plant_castSucc x ℓ i)

/-- Planting a layer keeps the vorticity amplitudes of the older layers. -/
theorem Omega_plant_castSucc {m : ℕ} (x : StageState m) (ℓ : Layer) (i : Fin m) :
    (x.plant ℓ).Omega i.castSucc = x.Omega i :=
  congrArg Layer.Omega (layer_plant_castSucc x ℓ i)

/-- The newest layer of `x.plant ℓ` has the flow map of `ℓ`. -/
theorem M_plant_last {m : ℕ} (x : StageState m) (ℓ : Layer) : (x.plant ℓ).M (Fin.last m) = ℓ.M :=
  congrArg Layer.M (layer_plant_last x ℓ)

/-- The newest layer of `x.plant ℓ` has the temperature amplitude of `ℓ`. -/
theorem Theta_plant_last {m : ℕ} (x : StageState m) (ℓ : Layer) :
    (x.plant ℓ).Theta (Fin.last m) = ℓ.Theta :=
  congrArg Layer.Theta (layer_plant_last x ℓ)

/-- The newest layer of `x.plant ℓ` has the vorticity amplitude of `ℓ`. -/
private theorem Omega_plant_last {m : ℕ} (x : StageState m) (ℓ : Layer) :
    (x.plant ℓ).Omega (Fin.last m) = ℓ.Omega :=
  congrArg Layer.Omega (layer_plant_last x ℓ)

/-- The restricted state keeps the flow maps of the kept layers. -/
theorem M_restrict {m : ℕ} (n : ℕ) (h : n ≤ m) (x : StageState m) (i : Fin n) :
    (restrict n h x).M i = x.M (Fin.castLE h i) := by rfl

/-- The restricted state keeps the temperature amplitudes of the kept layers. -/
theorem Theta_restrict {m : ℕ} (n : ℕ) (h : n ≤ m) (x : StageState m) (i : Fin n) :
    (restrict n h x).Theta i = x.Theta (Fin.castLE h i) := by rfl

/-- The restricted state keeps the vorticity amplitudes of the kept layers. -/
theorem Omega_restrict {m : ℕ} (n : ℕ) (h : n ≤ m) (x : StageState m) (i : Fin n) :
    (restrict n h x).Omega i = x.Omega (Fin.castLE h i) := by rfl

end StageState

namespace Readings

/-- Planting a layer does not change the base direction. -/
private theorem baseDir_plant {m : ℕ} (x : StageState m) (ℓ : Layer) : baseDir (x.plant ℓ) =
    baseDir x := rfl

/-- Planting a layer keeps the covectors of the older layers. -/
theorem zeta_plant_castSucc {m : ℕ} (P : Planting m) (p : R2) (N tin Gam : ℝ)
    (x : StageState m) (ℓ : Layer)
    (i : Fin m) : zeta (P.plant p N tin Gam) (x.plant ℓ) i.castSucc = zeta P x i := by
  simp only [zeta, StageState.M_plant_castSucc, Planting.p_plant_castSucc]

/-- Planting a layer keeps the unit covectors of the older layers. -/
theorem ehat_plant_castSucc {m : ℕ} (P : Planting m) (p : R2) (N tin Gam : ℝ)
    (x : StageState m) (ℓ : Layer)
    (i : Fin m) : ehat (P.plant p N tin Gam) (x.plant ℓ) i.castSucc = ehat P x i := by
  simp only [ehat, zeta_plant_castSucc]

/-- Planting a layer keeps the ramps of the older layers. -/
private theorem ramp_plant_castSucc {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (p : R2) (N tin Gam : ℝ)
    (t : ℝ) (i : Fin m) :
    ramp eta (P.plant p N tin Gam) t i.castSucc = ramp eta P t i := by
  simp only [ramp, Planting.Gam_plant_castSucc, Planting.tin_plant_castSucc]

/-- The gradient below any layer `j ≤ m + 1` does not see the newly planted layer. -/
private theorem Gbelow_plant {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {p : R2} {N tin Gam t : ℝ}
    {x : StageState m}
    {ℓ : Layer} {j : ℕ} (hj : j ≤ m + 1) :
    Gbelow eta (P.plant p N tin Gam) t (x.plant ℓ) j = Gbelow eta P t x j := by
  unfold Gbelow
  have hlast : ¬ ((Fin.last m).val + 1 < j) := by rw [Fin.val_last]; omega
  rw [Fin.sum_univ_castSucc, ite_eq_right hlast, add_zero, baseDir_plant, Planting.A0_plant]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.val_castSucc, ramp_plant_castSucc, StageState.Theta_plant_castSucc,
      Planting.Nlay_plant_castSucc,
    zeta_plant_castSucc]

/-- Planting a layer keeps the feedback rates of the older layers. -/
private theorem feedbackIdx_plant_castSucc {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (p : R2)
    (N tin Gam : ℝ) (t : ℝ)
    (x : StageState m) (ℓ : Layer) (i : Fin m) :
    feedbackIdx eta (P.plant p N tin Gam) t (x.plant ℓ) i.castSucc = feedbackIdx eta P t x i := by
  unfold feedbackIdx
  have hlast : ¬ (Fin.last m < i.castSucc) := fun h ↦ lt_asymm h (Fin.castSucc_lt_last i)
  rw [Fin.sum_univ_castSucc, ite_eq_right hlast, add_zero, zeta_plant_castSucc]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k < i
  · rw [ite_eq_left (Fin.castSucc_lt_castSucc_iff.mpr hk), ite_eq_left hk, ramp_plant_castSucc,
      StageState.Omega_plant_castSucc, ehat_plant_castSucc]
  · rw [ite_eq_right (fun h ↦ hk (Fin.castSucc_lt_castSucc_iff.mp h)), ite_eq_right hk]

/-- The feedback indexed by `j ≤ m` does not see the newly planted layer. -/
private theorem feedback_plant {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {p : R2} {N tin Gam t : ℝ}
    {x : StageState m}
    {ℓ : Layer} {j : ℕ} (hj : j ≤ m) :
    feedback eta (P.plant p N tin Gam) t (x.plant ℓ) j = feedback eta P t x j := by
  unfold feedback
  by_cases h0 : 0 < j
  · rw [dite_eq_left ⟨h0, by omega⟩, dite_eq_left ⟨h0, hj⟩]
    have hc : (⟨j - 1, by omega⟩ : Fin (m + 1)) = (⟨j - 1, by omega⟩ : Fin m).castSucc := rfl
    rw [hc, feedbackIdx_plant_castSucc]
  · rw [dite_eq_right (fun h ↦ h0 h.1), dite_eq_right (fun h ↦ h0 h.1)]

/-- The covector of the newest layer is `cotrans` of its flow map applied to its direction. -/
private theorem zeta_plant_last {m : ℕ} (Q : Planting (m + 1)) (x : StageState m) (ℓ : Layer) :
    zeta Q (x.plant ℓ) (Fin.last m) = Mat2.cotrans ℓ.M (Q.p (Fin.last m)) := by
  simp only [zeta, StageState.M_plant_last]

/-- The ramp of the newest layer is `eta (Gam (t - tin))`. -/
theorem ramp_plant_last {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (p : R2) (N tin Gam : ℝ) (t : ℝ) :
    ramp eta (P.plant p N tin Gam) t (Fin.last m) = eta (Gam * (t - tin)) := by
  simp only [ramp, Planting.Gam_plant_last, Planting.tin_plant_last]

/-- The amplitude `Pamp` of the newest layer is `-Theta` of the planted layer. -/
theorem Pamp_plant_last {m : ℕ} (x : StageState m) (ℓ : Layer) :
    Pamp (x.plant ℓ) (Fin.last m) = -ℓ.Theta := by
  simp only [Pamp, StageState.Theta_plant_last]

/-- The gradient below layers up to `m + 1` does not depend on which layer is planted on top. -/
private theorem Gbelow_plant_eq {m : ℕ} {eta : ℝ → ℝ} {Q : Planting (m + 1)} {t : ℝ}
    {x : StageState m} (ℓ ℓ' : Layer)
    {j : ℕ} (hj : j ≤ m + 1) : Gbelow eta Q t (x.plant ℓ) j = Gbelow eta Q t (x.plant ℓ') j := by
  rw [← Planting.plant_restrictTo_last Q, Gbelow_plant hj, Gbelow_plant hj]

/-- The newest covector depends on the planted layer only through its flow map. -/
private theorem zeta_plant_last_eq {m : ℕ} (Q : Planting (m + 1)) (x : StageState m) {ℓ ℓ' : Layer}
    (h : ℓ.M = ℓ'.M) :
    zeta Q (x.plant ℓ) (Fin.last m) = zeta Q (x.plant ℓ') (Fin.last m) := by
  rw [zeta_plant_last, zeta_plant_last, h]

/-- The coefficient `acoef` of the newest layer depends on the planted layer only through its flow
map. -/
private theorem acoef_plant_last_eq {m : ℕ} (eta : ℝ → ℝ) (Q : Planting (m + 1)) (t : ℝ)
    (x : StageState m) {ℓ ℓ' : Layer}
    (h : ℓ.M = ℓ'.M) : acoef eta Q t (x.plant ℓ) (Fin.last m) =
      acoef eta Q t (x.plant ℓ') (Fin.last m) := by
  unfold acoef
  rw [zeta_plant_last_eq Q x h, Fin.val_last, Gbelow_plant_eq ℓ ℓ' le_rfl]

/-- The coefficient `bcoef` of the newest layer depends on the planted layer only through its flow
map. -/
private theorem bcoef_plant_last_eq {m : ℕ} (Q : Planting (m + 1)) (x : StageState m) {ℓ ℓ' : Layer}
    (h : ℓ.M = ℓ'.M) :
    bcoef Q (x.plant ℓ) (Fin.last m) = bcoef Q (x.plant ℓ') (Fin.last m) := by
  unfold bcoef
  rw [zeta_plant_last_eq Q x h]

/-- The growing-mode slope `ustar` of the newest layer depends on the planted layer only through its
flow map. -/
private theorem ustar_plant_last_eq {m : ℕ} (eta : ℝ → ℝ) (Q : Planting (m + 1)) (t : ℝ)
    (x : StageState m) {ℓ ℓ' : Layer}
    (h : ℓ.M = ℓ'.M) : ustar eta Q t (x.plant ℓ) (Fin.last m) =
      ustar eta Q t (x.plant ℓ') (Fin.last m) := by
  unfold ustar
  rw [acoef_plant_last_eq eta Q t x h, bcoef_plant_last_eq Q x h]

/-- A sum over `Fin m` whose terms vanish from index `n` on is the sum over the first `n`
indices. -/
private theorem sum_castLE_of_eq_zero {M : Type*} [AddCommMonoid M] {n m : ℕ} (h : n ≤ m)
    (f : Fin m → M) (hf : ∀ i : Fin m, n ≤ i.val → f i = 0) : ∑ i : Fin n, f (Fin.castLE h i) =
      ∑ i : Fin m, f i := by
  have hmap : ∑ i : Fin n, f (Fin.castLE h i) = ∑ i ∈ Finset.univ.map (Fin.castLEEmb h), f i := by
    norm_num
  rw [hmap]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  apply hf
  by_contra hlt
  apply hi
  rw [Finset.mem_map]
  exact ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- Restricting a state does not change the base direction. -/
private theorem baseDir_restrict {m : ℕ} (n : ℕ) (h : n ≤ m) (x : StageState m) :
    baseDir (StageState.restrict n h x) = baseDir x := rfl

/-- The covectors of a restricted state are those of the full state. -/
theorem zeta_restrict {m : ℕ} (n : ℕ) (h : n ≤ m) (P : Planting m) (x : StageState m) (i : Fin n) :
    zeta (P.restrictTo n h) (StageState.restrict n h x) i = zeta P x (Fin.castLE h i) := by rfl

/-- The coefficients `bcoef` of a restricted state are those of the full state. -/
theorem bcoef_restrict {m : ℕ} (n : ℕ) (h : n ≤ m) (P : Planting m) (x : StageState m) (i : Fin n) :
    bcoef (P.restrictTo n h) (StageState.restrict n h x) i = bcoef P x (Fin.castLE h i) := by rfl

/-- The gradient below layers up to `n + 1` is the same for the state restricted to `n` layers. -/
private theorem Gbelow_restrict {m : ℕ} {eta : ℝ → ℝ} {n : ℕ} {h : n ≤ m} {P : Planting m} {t : ℝ}
    {x : StageState m}
    {j : ℕ} (hj : j ≤ n + 1) :
    Gbelow eta (P.restrictTo n h) t (StageState.restrict n h x) j = Gbelow eta P t x j := by
  unfold Gbelow
  rw [baseDir_restrict, Planting.A0_restrictTo]
  congr 1
  have hz : ∀ i : Fin m, n ≤ i.val →
      (if i.val + 1 < j then (ramp eta P t i * x.Theta i * P.Nlay i) • zeta P x i else 0) = 0 :=
    fun i hi ↦ ite_eq_right (by omega)
  rw [← sum_castLE_of_eq_zero h _ hz]
  rfl

/-- The strain below layers up to `n + 1` is the same for the state restricted to `n` layers. -/
theorem Dbelow_restrict {m : ℕ} {eta : ℝ → ℝ} {n : ℕ} {h : n ≤ m} {P : Planting m} {t : ℝ}
    {x : StageState m}
    {psidot : ℝ} {j : ℕ} (hj : j ≤ n + 1) :
    Dbelow eta (P.restrictTo n h) t (StageState.restrict n h x) psidot j =
      Dbelow eta P t x psidot j := by
  unfold Dbelow
  congr 1
  have hz : ∀ i : Fin m, n ≤ i.val → (if i.val + 1 < j then
      (ramp eta P t i * x.Omega i) • Mat2.outer (Mat2.perp (ehat P x i)) (ehat P x i) else 0) = 0 :=
    fun i hi ↦ ite_eq_right (by omega)
  rw [← sum_castLE_of_eq_zero h _ hz]
  rfl

/-- The coefficients `acoef` of a restricted state are those of the full state. -/
theorem acoef_restrict {m : ℕ} (eta : ℝ → ℝ) (n : ℕ) (h : n ≤ m) (P : Planting m) (t : ℝ)
    (x : StageState m)
    (i : Fin n) : acoef eta (P.restrictTo n h) t (StageState.restrict n h x) i =
      acoef eta P t x (Fin.castLE h i) := by
  unfold acoef
  rw [zeta_restrict, Planting.Nlay_restrictTo, Fin.val_castLE,
      Gbelow_restrict (j := i.val + 1) (by omega)]

/-- The feedback rates of a restricted state are those of the full state. -/
private theorem feedbackIdx_restrict {m : ℕ} (eta : ℝ → ℝ) (n : ℕ) (h : n ≤ m) (P : Planting m)
    (t : ℝ) (x : StageState m)
    (i : Fin n) :
    feedbackIdx eta (P.restrictTo n h) t (StageState.restrict n h x) i =
      feedbackIdx eta P t x (Fin.castLE h i) := by
  unfold feedbackIdx
  rw [zeta_restrict]
  congr 2
  have hz : ∀ k : Fin m, n ≤ k.val → (if k < Fin.castLE h i then
      ramp eta P t k * x.Omega k * (ehat P x k) 0 * inner ℝ (Mat2.perp (ehat P x k))
          (zeta P x (Fin.castLE h i))
      else 0) = 0 := by
    intro k hk
    exact ite_eq_right (fun hlt ↦ by rw [Fin.lt_def, Fin.val_castLE] at hlt; omega)
  rw [← sum_castLE_of_eq_zero h _ hz]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k < i
  · rw [ite_eq_left hk, ite_eq_left (show Fin.castLE h k < Fin.castLE h i from hk)]
    rfl
  · rw [ite_eq_right hk, ite_eq_right (show ¬ (Fin.castLE h k < Fin.castLE h i) from hk)]

/-- The feedback indexed by `j ≤ n` is the same for the state restricted to `n` layers. -/
theorem feedback_restrict {m : ℕ} {eta : ℝ → ℝ} {n : ℕ} {h : n ≤ m} {P : Planting m} {t : ℝ}
    {x : StageState m}
    {j : ℕ} (hj : j ≤ n) : feedback eta (P.restrictTo n h) t (StageState.restrict n h x) j =
      feedback eta P t x j := by
  unfold feedback
  by_cases h0 : 0 < j
  · rw [dite_eq_left ⟨h0, hj⟩, dite_eq_left ⟨h0, by omega⟩, feedbackIdx_restrict]
    rfl
  · rw [dite_eq_right (fun h' ↦ h0 h'.1), dite_eq_right (fun h' ↦ h0 h'.1)]

end Readings

namespace Mat2

/-- The entries of the identity matrix. -/
theorem entry_id (i k : Fin 2) : entry (ContinuousLinearMap.id ℝ R2) i k = if i =
    k then 1 else 0 := by
  simp [entry, e_apply]

/-- The inverse transpose of the identity is the identity. -/
theorem cotrans_id : cotrans (ContinuousLinearMap.id ℝ R2) = ContinuousLinearMap.id ℝ R2 := by
  apply ContinuousLinearMap.ext
  intro v
  unfold cotrans
  rw [det_id, inv_one, one_smul, entry_id, entry_id, entry_id, entry_id]
  obtain ⟨h0, h1⟩ := ofEntries_apply (if (1 : Fin 2) = 1 then 1 else 0)
      (-(if (1 : Fin 2) = 0 then 1 else 0))
    (-(if (0 : Fin 2) = 1 then 1 else 0)) (if (0 : Fin 2) = 0 then 1 else 0) v
  apply ext_coord
  · rw [h0]; simp
  · rw [h1]; simp

/-- The inverse transpose of the identity fixes every vector. -/
theorem cotrans_id_apply (v : R2) : cotrans (ContinuousLinearMap.id ℝ R2) v = v := by
  rw [cotrans_id]; rfl

/-- `unitAt φ` is already a unit vector. -/
theorem unitVec_unitAt (φ : ℝ) : unitVec (unitAt φ) = unitAt φ := by
  rw [unitVec, Skeleton.StageAux.Stage1Basics.norm_unitAt, div_one, one_smul]

end Mat2

namespace Protocol

/-- The planted state unfolded: the new layer has the identity flow map, `Theta` the seed and
`Omega` the growing-mode slope `ustar` times the seed. -/
theorem plantState_eq (pr : SteerProfiles) {m : ℕ} (inp : StageInputs)
    (P : Planting (m + 1)) (tin : ℝ)
    (x : StageState m) :
    plantState pr inp P tin x = x.plant (Layer.mk (ContinuousLinearMap.id ℝ R2) inp.seed
      (Readings.ustar pr.eta P tin (x.plant (Layer.mk (ContinuousLinearMap.id ℝ R2) inp.seed 0))
        (Fin.last m) *
        inp.seed)) := by rfl

/-- Dropping the new layer from the planted state gives back the old state. -/
theorem restrict_plantState (pr : SteerProfiles) {m : ℕ} (inp : StageInputs)
    (P : Planting (m + 1)) (tin : ℝ)
    (x : StageState m) : StageState.restrict m (Nat.le_succ m) (plantState pr inp P tin x) = x :=
  StageState.restrict_plant _ _

/-- Planting keeps the angle `psi`. -/
theorem psi_plantState (pr : SteerProfiles) {m : ℕ} (inp : StageInputs)
    (P : Planting (m + 1)) (tin : ℝ)
    (x : StageState m) : (plantState pr inp P tin x).psi = x.psi := by rfl

/-- Planting keeps the flow maps of the older layers. -/
theorem M_plantState_castSucc (pr : SteerProfiles) {m : ℕ} (inp : StageInputs)
    (P : Planting (m + 1)) (tin : ℝ)
    (x : StageState m) (i : Fin m) : (plantState pr inp P tin x).M i.castSucc = x.M i :=
  StageState.M_plant_castSucc _ _ _

/-- Planting keeps the temperature amplitudes of the older layers. -/
theorem Theta_plantState_castSucc (pr : SteerProfiles) {m : ℕ} (inp : StageInputs)
    (P : Planting (m + 1)) (tin : ℝ)
    (x : StageState m) (i : Fin m) : (plantState pr inp P tin x).Theta i.castSucc = x.Theta i :=
  StageState.Theta_plant_castSucc _ _ _

/-- Planting keeps the vorticity amplitudes of the older layers. -/
theorem Omega_plantState_castSucc (pr : SteerProfiles) {m : ℕ} (inp : StageInputs)
    (P : Planting (m + 1)) (tin : ℝ)
    (x : StageState m) (i : Fin m) : (plantState pr inp P tin x).Omega i.castSucc = x.Omega i :=
  StageState.Omega_plant_castSucc _ _ _

/-- The new layer starts with the identity flow map. -/
theorem M_plantState_last (pr : SteerProfiles) {m : ℕ} (inp : StageInputs)
    (P : Planting (m + 1)) (tin : ℝ)
    (x : StageState m) : (plantState pr inp P tin x).M (Fin.last m) =
      ContinuousLinearMap.id ℝ R2 := by
  rw [plantState_eq, StageState.M_plant_last, Layer.M_mk]

/-- The flow map of the new layer starts with determinant `1`. -/
private theorem det_M_plantState_last (pr : SteerProfiles) {m : ℕ} (inp : StageInputs)
    (P : Planting (m + 1)) (tin : ℝ)
    (x : StageState m) : Mat2.det ((plantState pr inp P tin x).M (Fin.last m)) = 1 := by
  rw [M_plantState_last, Mat2.det_id]

/-- The new layer starts with `Theta` equal to the seed. -/
theorem Theta_plantState_last (pr : SteerProfiles) {m : ℕ} (inp : StageInputs)
    (P : Planting (m + 1)) (tin : ℝ)
    (x : StageState m) : (plantState pr inp P tin x).Theta (Fin.last m) = inp.seed := by
  rw [plantState_eq, StageState.Theta_plant_last, Layer.Theta_mk]

/-- The new layer starts with amplitude `Pamp = -seed`. -/
theorem Pamp_plantState_last (pr : SteerProfiles) {m : ℕ} (inp : StageInputs)
    (P : Planting (m + 1)) (tin : ℝ)
    (x : StageState m) : Readings.Pamp (plantState pr inp P tin x) (Fin.last m) = -inp.seed := by
  rw [Readings.Pamp, Theta_plantState_last]

/-- The slope `ustar` of the new layer is the same before and after its vorticity is set. -/
private theorem ustar_plantState_last (pr : SteerProfiles) {m : ℕ} (inp : StageInputs)
    (P : Planting (m + 1)) (tin : ℝ)
    (x : StageState m) :
    Readings.ustar pr.eta P tin (plantState pr inp P tin x) (Fin.last m) =
      Readings.ustar pr.eta P tin (x.plant (Layer.mk (ContinuousLinearMap.id ℝ R2) inp.seed 0))
        (Fin.last m) := by
  rw [plantState_eq]
  exact Readings.ustar_plant_last_eq _ _ _ _ (by rw [Layer.M_mk, Layer.M_mk])

/-- The new layer starts with `Omega = ustar · seed`. -/
theorem Omega_plantState_last (pr : SteerProfiles) {m : ℕ} (inp : StageInputs)
    (P : Planting (m + 1)) (tin : ℝ)
    (x : StageState m) :
    (plantState pr inp P tin x).Omega (Fin.last m) =
      Readings.ustar pr.eta P tin (plantState pr inp P tin x) (Fin.last m) * inp.seed := by
  rw [ustar_plantState_last, plantState_eq, StageState.Omega_plant_last, Layer.Omega_mk]

/-- For a nonzero seed, the new layer starts on its growing mode: `Omega / Theta = ustar`. -/
theorem slope_plantState_last (pr : SteerProfiles) {m : ℕ} (inp : StageInputs)
    (P : Planting (m + 1)) (tin : ℝ)
    (x : StageState m) (hseed : inp.seed ≠ 0) :
    Readings.slope (plantState pr inp P tin x) (Fin.last m) =
      Readings.ustar pr.eta P tin (plantState pr inp P tin x) (Fin.last m) := by
  rw [Readings.slope, Omega_plantState_last, Theta_plantState_last, mul_div_cancel_right₀ _ hseed]

/-- The covector of the new layer starts at its planting direction. -/
theorem zeta_plantState_last (pr : SteerProfiles) {m : ℕ} (inp : StageInputs)
    (P : Planting (m + 1)) (tin : ℝ)
    (x : StageState m) : Readings.zeta P (plantState pr inp P tin x) (Fin.last m) =
      P.p (Fin.last m) := by
  rw [Readings.zeta, M_plantState_last, Mat2.cotrans_id_apply]

/-- The gradient below layers up to `m + 1` of the planted state is that of the old state. -/
theorem Gbelow_plantState {pr : SteerProfiles} {m : ℕ} {inp : StageInputs} {P : Planting m} {p : R2}
    {N t0 Gam tin t : ℝ} {x : StageState m} {j : ℕ} (hj : j ≤ m + 1) :
    Readings.Gbelow pr.eta (P.plant p N t0 Gam) t (plantState pr inp (P.plant p N t0 Gam) tin x) j =
      Readings.Gbelow pr.eta P t x j := by
  rw [plantState_eq]
  exact Readings.Gbelow_plant hj

/-- The feedback indexed by `j ≤ m` of the planted state is that of the old state. -/
theorem feedback_plantState {pr : SteerProfiles} {m : ℕ} {inp : StageInputs}
    {P : Planting m} {p : R2}
    {N t0 Gam tin t : ℝ} {x : StageState m} {j : ℕ} (hj : j ≤ m) :
    Readings.feedback pr.eta (P.plant p N t0 Gam) t
      (plantState pr inp (P.plant p N t0 Gam) tin x) j =
      Readings.feedback pr.eta P t x j := by
  rw [plantState_eq]
  exact Readings.feedback_plant hj

/-- The covectors of the older layers in the planted state are those of the old state. -/
theorem zeta_plantState_castSucc (pr : SteerProfiles) {m : ℕ} (inp : StageInputs)
    (P : Planting m) (p : R2)
    (N t0 Gam tin : ℝ) (x : StageState m) (i : Fin m) :
    Readings.zeta (P.plant p N t0 Gam) (plantState pr inp (P.plant p N t0 Gam) tin x) i.castSucc =
      Readings.zeta P x i := by
  rw [plantState_eq]
  exact Readings.zeta_plant_castSucc ..

/-- A layer planted with direction `unitAt s` starts with covector `unitAt s`. -/
private theorem zeta_plantState_last_unitAt (pr : SteerProfiles) {m : ℕ} (inp : StageInputs)
    (P : Planting m) (s N t0 Gam tin : ℝ)
    (x : StageState m) :
    Readings.zeta (P.plant (Mat2.unitAt s) N t0 Gam)
      (plantState pr inp (P.plant (Mat2.unitAt s) N t0 Gam) tin x)
      (Fin.last m) = Mat2.unitAt s := by
  rw [zeta_plantState_last, Planting.p_plant_last]

/-- A layer planted with direction `unitAt s` starts with a covector of length `1`. -/
private theorem norm_zeta_plantState_last_unitAt (pr : SteerProfiles) {m : ℕ} (inp : StageInputs)
    (P : Planting m)
    (s N t0 Gam tin : ℝ) (x : StageState m) :
    ‖Readings.zeta (P.plant (Mat2.unitAt s) N t0 Gam)
      (plantState pr inp (P.plant (Mat2.unitAt s) N t0 Gam) tin x)
      (Fin.last m)‖ = 1 := by
  rw [zeta_plantState_last_unitAt, Skeleton.StageAux.Stage1Basics.norm_unitAt]

/-- The new layer of a stage set up from a history starts with the identity flow map of determinant
`1`, the unit covector `unitAt sAngle`, `Theta` equal to the seed and `Omega` equal to `ustar` times
the seed. -/
theorem setupFrom_x0_top (pr : SteerProfiles) (schedule : ℕ → ℝ → ℝ → StageInputs) {m : ℕ}
    (H : History m) :
    (setupFrom pr schedule H).x0.M (Fin.last m) = ContinuousLinearMap.id ℝ R2 ∧
      Mat2.det ((setupFrom pr schedule H).x0.M (Fin.last m)) = 1 ∧
      Readings.zeta (setupFrom pr schedule H).P (setupFrom pr schedule H).x0 (Fin.last m) =
        Mat2.unitAt (setupFrom pr schedule H).inp.sAngle ∧
      ‖Readings.zeta (setupFrom pr schedule H).P (setupFrom pr schedule H).x0 (Fin.last m)‖ = 1 ∧
      (setupFrom pr schedule H).x0.Theta (Fin.last m) = (setupFrom pr schedule H).inp.seed ∧
      (setupFrom pr schedule H).x0.Omega (Fin.last m) =
        Readings.ustar pr.eta (setupFrom pr schedule H).P H.tin
          (setupFrom pr schedule H).x0 (Fin.last m) *
          (setupFrom pr schedule H).inp.seed :=
  ⟨M_plantState_last _ _ _ _ _, det_M_plantState_last _ _ _ _ _,
    zeta_plantState_last_unitAt _ _ _ _ _ _ _ _ _,
    norm_zeta_plantState_last_unitAt _ _ _ _ _ _ _ _ _, Theta_plantState_last _ _ _ _ _,
      Omega_plantState_last _ _ _ _ _⟩

end Protocol

end AffineCore
