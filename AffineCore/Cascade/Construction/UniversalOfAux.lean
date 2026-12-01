/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.Constants
public import AffineCore.Design.Statement.Profiles
public import AffineCore.Cascade.Statement.ClassAlgebra

/-!
# The universal constants of the cascade from the design

The level data of the cascade carry a record `UniversalData` of constants that do not depend on the
stage: running maxima of the bounds on the metric coefficients, the amplitude coefficients and the
propagator, the profile norms of the design and a few scalars. `universalOf` and `universalOfAO`
build it from the profile bounds of an admissible design, the second one for all orders at once,
with the norms of the smooth step raised to dominate a given sequence `η`. The lemmas say that each
input bound is below the matching field.
-/

public section

noncomputable section
open Real Set

namespace AffineCore.Construction.Cascade.UniversalOfAux

open AffineCore.Framework.Cascade

/-- The profile norms of the cascade read off the profile bounds `B` of the design: the norms of the
smooth step, of the profile `F` and its derivative, and of the bump `f`. -/
@[expose] def profOf (P : DesignParams) (B : ProfileBounds) (hB : B.Holds P) : ProfileNorms where
  eta := B.etaN
  F := B.FN
  Fpr := fun n ↦ B.FN (n + 1)
  f := B.fN
  mu2 := 0
  eta_nonneg := fun n ↦ (hB.2.2.2.2.2.2.2.2.2.2.2.2 n).1
  F_nonneg := fun n ↦ (hB.2.2.2.2.2.2.2.2.2.2.2.2 n).2.2.1
  Fpr_nonneg := fun n ↦ (hB.2.2.2.2.2.2.2.2.2.2.2.2 (n + 1)).2.2.1
  f_nonneg := fun n ↦ (hB.2.2.2.2.2.2.2.2.2.2.2.2 n).2.2.2.1
  mu2_nonneg := le_rfl
  eta_mono := hB.2.2.2.2.2.2.1
  F_mono := hB.2.2.2.2.2.2.2.2.1
  Fpr_mono := fun _ _ hab ↦ hB.2.2.2.2.2.2.2.2.1 (Nat.succ_le_succ hab)
  f_mono := hB.2.2.2.2.2.2.2.2.2.1

/-- The universal data with profile norms `prof`, running maxima of `Cb`, `Cp` and `cj`, and the
given scalar constants. -/
@[expose] def universalOfProf (prof : ProfileNorms) (Cb Cp cj : ℕ → ℝ)
    (CR : ℝ) (hCR : 0 ≤ CR) (CRc : ℕ → ℝ) (kap0 : ℝ) (hkap0 : 0 < kap0) (Ybr : ℝ)
    (hYbr : 1 ≤ Ybr) : UniversalData where
  Cbar := AffineCore.Cascade.Cbar Cb
  Cbarp := AffineCore.Cascade.Cbar Cp
  cbar := AffineCore.Cascade.Cbar cj
  CR := CR
  CRc := fun k ↦ max (CRc k) 0
  kap0 := kap0
  Ybr := Ybr
  prof := prof
  one_le_Cbar := AffineCore.Cascade.one_le_Cbar Cb
  one_le_Cbarp := AffineCore.Cascade.one_le_Cbar Cp
  one_le_cbar := AffineCore.Cascade.one_le_Cbar cj
  Cbar_mono := AffineCore.Cascade.Cbar_mono Cb
  Cbarp_mono := AffineCore.Cascade.Cbar_mono Cp
  cbar_mono := AffineCore.Cascade.Cbar_mono cj
  CR_nonneg := hCR
  CRc_nonneg := fun _ ↦ le_max_right _ _
  kap0_pos := hkap0
  one_le_Ybr := hYbr

/-- The universal data of a design, with the profile norms of `profOf`. -/
@[expose] def universalOf (P : DesignParams) (B : ProfileBounds) (hB : B.Holds P) (Cb Cp cj : ℕ → ℝ)
    (CR : ℝ) (hCR : 0 ≤ CR) (CRc : ℕ → ℝ) (kap0 : ℝ) (hkap0 : 0 < kap0) (Ybr : ℝ)
    (hYbr : 1 ≤ Ybr) : UniversalData :=
  universalOfProf (profOf P B hB) Cb Cp cj CR hCR CRc kap0 hkap0 Ybr hYbr

/-- The smooth step bound `B.etaN b` is below the step norm of `universalOf`. -/
theorem universalOf_eta {P : DesignParams} {B : ProfileBounds} (hB : B.Holds P) (Cb Cp cj : ℕ → ℝ)
    {CR : ℝ} (hCR : 0 ≤ CR) (CRc : ℕ → ℝ) {kap0 : ℝ} (hkap0 : 0 < kap0) {Ybr : ℝ}
    (hYbr : 1 ≤ Ybr) (b : ℕ) :
    B.etaN b ≤ (universalOf P B hB Cb Cp cj CR hCR CRc kap0 hkap0 Ybr hYbr).prof.eta b := le_rfl

/-- The profile bound `B.FN b` is below the profile norm of `universalOf`. -/
theorem universalOf_F {P : DesignParams} {B : ProfileBounds} (hB : B.Holds P) (Cb Cp cj : ℕ → ℝ)
    {CR : ℝ} (hCR : 0 ≤ CR) (CRc : ℕ → ℝ) {kap0 : ℝ} (hkap0 : 0 < kap0) {Ybr : ℝ}
    (hYbr : 1 ≤ Ybr) (b : ℕ) :
    B.FN b ≤ (universalOf P B hB Cb Cp cj CR hCR CRc kap0 hkap0 Ybr hYbr).prof.F b := le_rfl

/-- The bump bound `B.fN b` is below the bump norm of `universalOf`. -/
theorem universalOf_f {P : DesignParams} {B : ProfileBounds} (hB : B.Holds P) (Cb Cp cj : ℕ → ℝ)
    {CR : ℝ} (hCR : 0 ≤ CR) (CRc : ℕ → ℝ) {kap0 : ℝ} (hkap0 : 0 < kap0) {Ybr : ℝ}
    (hYbr : 1 ≤ Ybr) (b : ℕ) :
    B.fN b ≤ (universalOf P B hB Cb Cp cj CR hCR CRc kap0 hkap0 Ybr hYbr).prof.f b := le_rfl

/-- `Cb j ≤ Cbar r` in `universalOf` for `j ≤ r`. -/
theorem universalOf_Cbar {P : DesignParams} {B : ProfileBounds} (hB : B.Holds P) (Cb Cp cj : ℕ → ℝ)
    {CR : ℝ} (hCR : 0 ≤ CR) (CRc : ℕ → ℝ) {kap0 : ℝ} (hkap0 : 0 < kap0) {Ybr : ℝ} (hYbr : 1 ≤ Ybr)
    {j r : ℕ} (hj : j ≤ r) :
    Cb j ≤ (universalOf P B hB Cb Cp cj CR hCR CRc kap0 hkap0 Ybr hYbr).Cbar r :=
      AffineCore.Cascade.le_Cbar Cb hj

/-- `Cp j ≤ Cbarp r` in `universalOf` for `j ≤ r`. -/
theorem universalOf_Cbarp {P : DesignParams} {B : ProfileBounds} (hB : B.Holds P) (Cb Cp cj : ℕ → ℝ)
    {CR : ℝ} (hCR : 0 ≤ CR) (CRc : ℕ → ℝ) {kap0 : ℝ} (hkap0 : 0 < kap0) {Ybr : ℝ} (hYbr : 1 ≤ Ybr)
    {j r : ℕ} (hj : j ≤ r) :
    Cp j ≤ (universalOf P B hB Cb Cp cj CR hCR CRc kap0 hkap0 Ybr hYbr).Cbarp r :=
      AffineCore.Cascade.le_Cbar Cp hj

/-- The profile norms of `profOf` with the norms of the smooth step replaced by the running maximum
of `max (B.etaN j) (η j)`, so that they also dominate the sequence `η`. -/
def profAO (P : DesignParams) (B : ProfileBounds) (hB : B.Holds P) (η : ℕ → ℝ) : ProfileNorms where
  eta := AffineCore.Cascade.Cbar (fun j ↦ max (B.etaN j) (η j))
  F := B.FN
  Fpr := fun n ↦ B.FN (n + 1)
  f := B.fN
  mu2 := 0
  eta_nonneg := fun n ↦ zero_le_one.trans (AffineCore.Cascade.one_le_Cbar _ n)
  F_nonneg := fun n ↦ (hB.2.2.2.2.2.2.2.2.2.2.2.2 n).2.2.1
  Fpr_nonneg := fun n ↦ (hB.2.2.2.2.2.2.2.2.2.2.2.2 (n + 1)).2.2.1
  f_nonneg := fun n ↦ (hB.2.2.2.2.2.2.2.2.2.2.2.2 n).2.2.2.1
  mu2_nonneg := le_rfl
  eta_mono := AffineCore.Cascade.Cbar_mono _
  F_mono := hB.2.2.2.2.2.2.2.2.1
  Fpr_mono := fun _ _ hab ↦ hB.2.2.2.2.2.2.2.2.1 (Nat.succ_le_succ hab)
  f_mono := hB.2.2.2.2.2.2.2.2.2.1

/-- The universal data for all orders, with the profile norms of `profAO`. -/
@[expose]
def universalOfAO (P : DesignParams) (B : ProfileBounds) (hB : B.Holds P) (η Cb Cp cj : ℕ → ℝ)
    (CR : ℝ) (hCR : 0 ≤ CR) (CRc : ℕ → ℝ) (kap0 : ℝ) (hkap0 : 0 < kap0) (Ybr : ℝ)
    (hYbr : 1 ≤ Ybr) : UniversalData :=
  universalOfProf (profAO P B hB η) Cb Cp cj CR hCR CRc kap0 hkap0 Ybr hYbr

/-- The sequence `η` is below the step norm of `universalOfAO`. -/
theorem universalOfAO_eta {P : DesignParams} {B : ProfileBounds} (hB : B.Holds P)
    (η Cb Cp cj : ℕ → ℝ)
    {CR : ℝ} (hCR : 0 ≤ CR) (CRc : ℕ → ℝ) {kap0 : ℝ} (hkap0 : 0 < kap0) {Ybr : ℝ} (hYbr : 1 ≤ Ybr)
    (b : ℕ) : η b ≤ (universalOfAO P B hB η Cb Cp cj CR hCR CRc kap0 hkap0 Ybr hYbr).prof.eta b :=
  (le_max_right _ _).trans (AffineCore.Cascade.le_Cbar (fun j ↦ max (B.etaN j) (η j)) le_rfl)

/-- The profile bound `B.FN b` is below the profile norm of `universalOfAO`. -/
theorem universalOfAO_F {P : DesignParams} {B : ProfileBounds} (hB : B.Holds P) (η Cb Cp cj : ℕ → ℝ)
    {CR : ℝ} (hCR : 0 ≤ CR) (CRc : ℕ → ℝ) {kap0 : ℝ} (hkap0 : 0 < kap0) {Ybr : ℝ} (hYbr : 1 ≤ Ybr)
    (b : ℕ) : B.FN b ≤ (universalOfAO P B hB η Cb Cp cj CR hCR CRc kap0 hkap0 Ybr hYbr).prof.F b :=
      le_rfl

/-- The bump bound `B.fN b` is below the bump norm of `universalOfAO`. -/
theorem universalOfAO_f {P : DesignParams} {B : ProfileBounds} (hB : B.Holds P) (η Cb Cp cj : ℕ → ℝ)
    {CR : ℝ} (hCR : 0 ≤ CR) (CRc : ℕ → ℝ) {kap0 : ℝ} (hkap0 : 0 < kap0) {Ybr : ℝ} (hYbr : 1 ≤ Ybr)
    (b : ℕ) : B.fN b ≤ (universalOfAO P B hB η Cb Cp cj CR hCR CRc kap0 hkap0 Ybr hYbr).prof.f b :=
      le_rfl

/-- `Cb j ≤ Cbar r` in `universalOfAO` for `j ≤ r`. -/
theorem universalOfAO_Cbar {P : DesignParams} {B : ProfileBounds} (hB : B.Holds P)
    (η Cb Cp cj : ℕ → ℝ)
    {CR : ℝ} (hCR : 0 ≤ CR) (CRc : ℕ → ℝ) {kap0 : ℝ} (hkap0 : 0 < kap0) {Ybr : ℝ} (hYbr : 1 ≤ Ybr)
    {j r : ℕ} (hj : j ≤ r) : Cb j ≤
      (universalOfAO P B hB η Cb Cp cj CR hCR CRc kap0 hkap0 Ybr hYbr).Cbar r :=
  AffineCore.Cascade.le_Cbar Cb hj

/-- `Cp j ≤ Cbarp r` in `universalOfAO` for `j ≤ r`. -/
theorem universalOfAO_Cbarp {P : DesignParams} {B : ProfileBounds} (hB : B.Holds P)
    (η Cb Cp cj : ℕ → ℝ)
    {CR : ℝ} (hCR : 0 ≤ CR) (CRc : ℕ → ℝ) {kap0 : ℝ} (hkap0 : 0 < kap0) {Ybr : ℝ} (hYbr : 1 ≤ Ybr)
    {j r : ℕ} (hj : j ≤ r) : Cp j ≤
      (universalOfAO P B hB η Cb Cp cj CR hCR CRc kap0 hkap0 Ybr hYbr).Cbarp r :=
  AffineCore.Cascade.le_Cbar Cp hj

/-- `cj j ≤ cbar r` in `universalOfAO` for `j ≤ r`. -/
theorem universalOfAO_cbar {P : DesignParams} {B : ProfileBounds} (hB : B.Holds P)
    (η Cb Cp cj : ℕ → ℝ)
    {CR : ℝ} (hCR : 0 ≤ CR) (CRc : ℕ → ℝ) {kap0 : ℝ} (hkap0 : 0 < kap0) {Ybr : ℝ} (hYbr : 1 ≤ Ybr)
    {j r : ℕ} (hj : j ≤ r) : cj j ≤
      (universalOfAO P B hB η Cb Cp cj CR hCR CRc kap0 hkap0 Ybr hYbr).cbar r :=
  AffineCore.Cascade.le_Cbar cj hj

end AffineCore.Construction.Cascade.UniversalOfAux
