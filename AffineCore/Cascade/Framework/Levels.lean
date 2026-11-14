/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Cascade.Framework.Operators
import AffineCore.Cascade.Framework.Coefficients
public import AffineCore.Cascade.Framework.Cutoff

/-!
# The levels of a layer

The cascade construction of one layer as a sequence of levels, each a pair of temperature and
vorticity functions of the cascade variables (book chapter 17, "What the cascade proves"). Level
zero is the given pair `(V0, W0)`. Level `n + 1` solves the linear amplitude system with the
propagator `R` by Duhamel's formula, forced by the oscillating parts of the sources `Stheta`,
`Stomega` of the earlier levels, and is cut off outside the stage interval (`nextPair`, `levels`).
`IsCascade` characterises such a sequence.

`LevelData` adds the constants and the hypotheses on the base pair, and `LevelOK F j` is the
invariant of level `j`: both parts are zero-mean level functions with amplitude
`ampV j r = C_j(r) Y* δ^j` at every order `r` the budget `rstar` allows, their slow derivatives
vanish on the flat core, and from level one on they vanish on the flat core themselves. Given the
three leaf conditions `LeafZ`, `LeafTheta`, `LeafOmega` on the source terms, the induction `inv_all`
proves the invariant at every level. The remainder bounds and `psi_mem` for the stream function
follow.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses

/-- A level: a temperature part and a vorticity part on `P3`. -/
abbrev Pair := (P3 → ℝ) × (P3 → ℝ)

/-- The geometry of a layer's levels: scales, the coefficient matrix and propagator of the amplitude
system, the base pair, and the source maps. -/
structure LevelGeom where
  /-- The scales of the layer. -/
  S : Scales
  /-- The coefficient matrix `A(t)` of the amplitude system. -/
  Acoef : ℝ → Mat2
  /-- The propagator `R(t, τ)` of `y' = A(t) y`. -/
  R : ℝ → ℝ → Mat2
  /-- Temperature part of level zero. -/
  V0 : P3 → ℝ
  /-- Vorticity part of level zero. -/
  W0 : P3 → ℝ

  /-- Temperature source of level `n` from the levels so far. -/
  Stheta : (ℕ → Pair) → ℕ → P3 → ℝ
  /-- Vorticity source of level `n` from the levels so far. -/
  Stomega : (ℕ → Pair) → ℕ → P3 → ℝ
  /-- The auxiliary term `𝒵` of level `q` from the levels so far. -/
  calZ : (ℕ → Pair) → ℕ → P3 → ℝ

/-- Level geometry with the constants and the hypotheses on the base pair. -/
structure LevelData extends LevelGeom where

  /-- The universal constants. -/
  U : UniversalData

  /-- The leaf constants. -/
  LC : LeafConsts
  /-- `R` is a propagator for `A` with constant `CR`. -/
  prop : Propagator S.toFrame Acoef R U.CR

  /-- The order budget `r*` of the layer. -/
  rstar : ℕ

  /-- `Y* ≤ Ybr N^(-7/8)`. -/
  hYstar : S.Ystar ≤ U.Ybr * S.N ^ (-(7 : ℝ) / 8)
  /-- Derivative bounds `‖A^(j)‖ ≤ 2 cbar_j Π^(j+1)` for `j ≤ r*`. -/
  hAcoef : ∀ j : ℕ, j ≤ rstar → ∀ t ∈ S.toFrame.I, ‖iteratedDeriv j Acoef t‖ ≤
    2 * U.cbar j * S.piL ^ (j + 1)
  /-- The base temperature part is a zero-mean level function with amplitude `Eseq r · Y*`. -/
  hV0 : ∀ r, r + 1 ≤ rstar → Y0Mem S.toFrame S.wt (U.Eseq r * S.Ystar) r V0
  /-- The base vorticity part is a zero-mean level function with amplitude `Eseq r · Y*`. -/
  hW0 : ∀ r, r + 1 ≤ rstar → Y0Mem S.toFrame S.wt (U.Eseq r * S.Ystar) r W0
  /-- Slow derivatives of the base temperature part vanish on the flat core. -/
  hV0core : ∀ k, FlatCore S.toFrame (dd (Ltr.a k).vec V0)
  /-- Slow derivatives of the base vorticity part vanish on the flat core. -/
  hW0core : ∀ k, FlatCore S.toFrame (dd (Ltr.a k).vec W0)

  /-- The base temperature part is phase periodic. -/
  hV0per : SPeriodic V0
  /-- The base vorticity part is phase periodic. -/
  hW0per : SPeriodic W0

  /-- The base temperature part is odd in the phase. -/
  hV0s : ∀ x : P3, V0 (x.1, -x.2.1, x.2.2) = -V0 x
  /-- The base vorticity part is odd in the phase. -/
  hW0s : ∀ x : P3, W0 (x.1, -x.2.1, x.2.2) = -W0 x
  /-- The base temperature part is even in the slow variable. -/
  hV0a : ∀ x : P3, V0 (x.1, x.2.1, -x.2.2) = V0 x
  /-- The base vorticity part is even in the slow variable. -/
  hW0a : ∀ x : P3, W0 (x.1, x.2.1, -x.2.2) = W0 x

/-- The levels below `n`, with zero from `n` on. -/
@[expose]
def trunc (F : ℕ → Pair) (n : ℕ) : ℕ → Pair := fun j ↦ if j < n then F j else (fun _ ↦ 0, fun _ ↦ 0)

/-- Below the cut, `trunc F n` agrees with `F`. -/
theorem trunc_of_lt {F : ℕ → Pair} {n j : ℕ} (h : j < n) : trunc F n j = F j := by simp [trunc, h]

namespace LevelGeom

/-- The frame of the layer. -/
abbrev D (C : LevelGeom) : Frame := C.S.toFrame

/-- The stream function of a level from its vorticity: `(N σ)⁻¹ κ⁻¹(t) sAnti W`. -/
@[expose] def Psi (C : LevelGeom) (kinv : ℝ → ℝ) (Wt : P3 → ℝ) : P3 → ℝ :=
  fun x ↦ (C.S.N * C.S.sigma)⁻¹ * (kinv x.1 * sAnti Wt x)

/-- The Duhamel forcing of level `n`: minus the oscillating parts of the sources, the vorticity
source integrated once in the phase. -/
@[expose] def forcing (C : LevelGeom) (F : ℕ → Pair) (n : ℕ) : P3 → R2 :=
  pairOf (fun x ↦ -(Pne (C.Stheta F n) x)) (fun x ↦ -(sAnti (Pne (C.Stomega F n)) x))

/-- Level `n` from the forcing: the two components of the Duhamel solution, cut off outside the
stage interval. -/
@[expose] def nextPair (C : LevelGeom) (F : ℕ → Pair) (n : ℕ) : Pair :=
  (cutT C.D (comp 0 (duh C.D C.R (C.forcing F n))), cutT C.D (comp 1 (duh C.D C.R (C.forcing F n))))

/-- A cascade: level zero is the base pair and each further level is `nextPair` of the levels
below. -/
structure IsCascade (C : LevelGeom) (F : ℕ → Pair) : Prop where
  /-- Level zero is the base pair. -/
  zero : F 0 = (C.V0, C.W0)
  /-- Each further level is computed from the levels below it. -/
  succ : ∀ n, F (n + 1) = C.nextPair (trunc F (n + 1)) (n + 1)

/-- The levels, defined by recursion. -/
@[expose] def levels (C : LevelGeom) : ℕ → Pair
  | 0 => (C.V0, C.W0)
  | n + 1 =>
      C.nextPair (fun j ↦ if _h : j < n + 1 then levels C j else (fun _ ↦ 0, fun _ ↦ 0)) (n + 1)

/-- The recursive levels form a cascade. -/
theorem levels_isCascade (C : LevelGeom) : C.IsCascade C.levels := by
  refine ⟨by rw [LevelGeom.levels], fun n ↦ ?_⟩
  rw [LevelGeom.levels]
  congr 1

end LevelGeom

namespace LevelData

/-- The frame of the layer. -/
abbrev D (C : LevelData) : Frame := C.S.toFrame

/-- The recursion inputs built from the universal and leaf constants. -/
abbrev K (C : LevelData) : CascadeCoeffs := CascadeCoeffs.ofLeaf C.U C.LC

/-- The temperature leaf constants. -/
abbrev cth (C : LevelData) : ℕ → ℝ := C.LC.cth
/-- The vorticity leaf constants. -/
abbrev com (C : LevelData) : ℕ → ℝ := C.LC.com
/-- The leaf constants `cZ`. -/
abbrev cZ (C : LevelData) : ℕ → ℝ := C.LC.cZ
/-- The coefficient constants `2 cbar j`. -/
abbrev cA (C : LevelData) : ℕ → ℝ := fun j ↦ 2 * C.U.cbar j
/-- The propagator constant. -/
abbrev CR (C : LevelData) : ℝ := C.U.CR
/-- `cth r ≥ 0`. -/
theorem cth_nonneg (C : LevelData) (r : ℕ) : 0 ≤ C.cth r := C.LC.cth_nonneg r
/-- `com r ≥ 0`. -/
theorem com_nonneg (C : LevelData) (r : ℕ) : 0 ≤ C.com r := C.LC.com_nonneg r
/-- `cA j ≥ 0`. -/
private theorem cA_nonneg (C : LevelData) (j : ℕ) : 0 ≤ C.cA j :=
  mul_nonneg (by norm_num) (C.U.cbar_nonneg j)

/-- Amplitude of level `j` at order `r`: `C_j(r) Y* δ^j`. -/
@[expose] def ampV (C : LevelData) (j r : ℕ) : ℝ := C.K.Ccal j r * C.S.Ystar * C.S.delta ^ j

/-- The bracket of the `𝒵` row: `C_{q-1}(r + 1) + C_{q-2}(r + 2)`. -/
@[expose] def ZBracket (C : LevelData) (q r : ℕ) : ℝ :=
  C.K.Ccal (q - 1) (r + 1) + (if q = 1 then 0 else C.K.Ccal (q - 2) (r + 2))

/-- Amplitude of `𝒵` at level `q`: `C'_q(r) Y* δ^q`. -/
@[expose] def ampZ (C : LevelData) (q r : ℕ) : ℝ := C.K.Ccalp q r * C.S.Ystar * C.S.delta ^ q

/-- The bracket of the source row: the two previous level constants and the quadratic sums. -/
def SBracket (C : LevelData) (m r : ℕ) : ℝ :=
  (C.K.Ccal m (r + 2) + (if m = 0 then 0 else C.K.Ccal (m - 1) (r + 3)))
    + (∑ i ∈ Finset.range (m + 1),
      C.K.Ccal i (r + 2) * (C.K.Ccal (m - i) (r + 2) + C.K.Ccalp (m - i) (r + 2)))
    + (∑ i ∈ Finset.range m, C.K.Ccal i (r + 3) *
      (C.K.Ccal (m - 1 - i) (r + 3) + C.K.Ccalp (m - 1 - i) (r + 3)))

/-- Amplitude of the sources at level `m + 1`: the source bracket times `Y* δ^(m+1) Π^(-2)`. -/
@[expose] def ampS (C : LevelData) (m r : ℕ) : ℝ :=
  C.SBracket m r * C.S.Ystar * C.S.delta ^ (m + 1) * (C.S.piL ^ 2)⁻¹

/-- The `𝒵` bracket is nonnegative. -/
theorem ZBracket_nonneg (C : LevelData) (q r : ℕ) : 0 ≤ C.ZBracket q r := by
  unfold ZBracket; split_ifs
  · simpa using C.K.Ccal_nonneg _ _
  · exact add_nonneg (C.K.Ccal_nonneg _ _) (C.K.Ccal_nonneg _ _)

/-- The source bracket is nonnegative. -/
theorem SBracket_nonneg (C : LevelData) (m r : ℕ) : 0 ≤ C.SBracket m r := by
  unfold SBracket
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · split_ifs
    · simpa using C.K.Ccal_nonneg _ _
    · exact add_nonneg (C.K.Ccal_nonneg _ _) (C.K.Ccal_nonneg _ _)
  · exact Finset.sum_nonneg (fun i _ ↦ mul_nonneg (C.K.Ccal_nonneg _ _)
      (add_nonneg (C.K.Ccal_nonneg _ _) (C.K.Ccalp_nonneg _ _)))
  · exact Finset.sum_nonneg (fun i _ ↦ mul_nonneg (C.K.Ccal_nonneg _ _)
      (add_nonneg (C.K.Ccal_nonneg _ _) (C.K.Ccalp_nonneg _ _)))

/-- `C_{q-2}(r + 2)` is part of the `𝒵` bracket for `q ≥ 2`. -/
theorem Ccal_le_ZBracket_two (C : LevelData) (q r : ℕ) (hq : 2 ≤ q) : C.K.Ccal (q - 2) (r + 2) ≤
    C.ZBracket q r := by
  unfold ZBracket; rw [ite_eq_right (by omega)]
  exact le_add_of_nonneg_left (C.K.Ccal_nonneg _ _)

/-- Each of the four nonnegative parts of `SBracket m r` is at most `SBracket m r`. -/
theorem parts_le_SBracket (C : LevelData) (m r : ℕ) :
    C.K.Ccal m (r + 2) ≤ C.SBracket m r ∧
      (if m = 0 then 0 else C.K.Ccal (m - 1) (r + 3)) ≤ C.SBracket m r ∧
      ∑ i ∈ Finset.range (m + 1), C.K.Ccal i (r + 2)
        * (C.K.Ccal (m - i) (r + 2) + C.K.Ccalp (m - i) (r + 2)) ≤ C.SBracket m r ∧
      ∑ i ∈ Finset.range m, C.K.Ccal i (r + 3)
        * (C.K.Ccal (m - 1 - i) (r + 3) + C.K.Ccalp (m - 1 - i) (r + 3)) ≤ C.SBracket m r := by
  unfold SBracket
  have h0 := C.K.Ccal_nonneg m (r + 2)
  have h1 : 0 ≤ (if m = 0 then 0 else C.K.Ccal (m - 1) (r + 3)) := by
    split_ifs; exacts [le_rfl, C.K.Ccal_nonneg _ _]
  have h2 : 0 ≤ ∑ i ∈ Finset.range (m + 1),
      C.K.Ccal i (r + 2) * (C.K.Ccal (m - i) (r + 2) + C.K.Ccalp (m - i) (r + 2)) :=
    Finset.sum_nonneg (fun i _ ↦ mul_nonneg (C.K.Ccal_nonneg _ _)
      (add_nonneg (C.K.Ccal_nonneg _ _) (C.K.Ccalp_nonneg _ _)))
  have h3 : 0 ≤ ∑ i ∈ Finset.range m,
      C.K.Ccal i (r + 3) * (C.K.Ccal (m - 1 - i) (r + 3) + C.K.Ccalp (m - 1 - i) (r + 3)) :=
    Finset.sum_nonneg (fun i _ ↦ mul_nonneg (C.K.Ccal_nonneg _ _)
      (add_nonneg (C.K.Ccal_nonneg _ _) (C.K.Ccalp_nonneg _ _)))
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- `C_m(r + 2)` is part of the source bracket. -/
theorem Ccal_le_SBracket_one (C : LevelData) (m r : ℕ) : C.K.Ccal m (r + 2) ≤ C.SBracket m r :=
  (C.parts_le_SBracket m r).1

/-- `C_{m-1}(r + 3)` is part of the source bracket for `m ≥ 1`. -/
theorem Ccal_le_SBracket_two (C : LevelData) (m r : ℕ) (hm : 1 ≤ m) : C.K.Ccal (m - 1) (r + 3) ≤
    C.SBracket m r := by
  have h := (C.parts_le_SBracket m r).2.1
  rwa [ite_eq_right (by omega)] at h

/-- Level amplitudes are nonnegative. -/
theorem ampV_nonneg (C : LevelData) (j r : ℕ) : 0 ≤ C.ampV j r :=
  mul_nonneg (mul_nonneg (C.K.Ccal_nonneg _ _) C.S.Ystar_pos.le) (pow_nonneg C.S.delta_pos.le _)

/-- Source amplitudes are nonnegative. -/
theorem ampS_nonneg (C : LevelData) (m r : ℕ) : 0 ≤ C.ampS m r :=
  mul_nonneg (mul_nonneg (mul_nonneg (C.SBracket_nonneg m r) C.S.Ystar_pos.le)
    (pow_nonneg C.S.delta_pos.le _)) (inv_nonneg.2 (pow_nonneg C.S.piL_pos.le _))

/-- `C'_q(r) = cZ(r)` times the `𝒵` bracket, for `q ≥ 1`. -/
private theorem Ccalp_eq (C : LevelData) (q r : ℕ) (hq : 1 ≤ q) :
    C.K.Ccalp q r = C.cZ r * C.ZBracket q r := by
  unfold ZBracket
  match q, hq with
  | 1, _ =>
    rw [CascadeCoeffs.Ccalp_one, ite_eq_left rfl, add_zero]
    rfl
  | m + 2, _ =>
    rw [CascadeCoeffs.Ccalp_succ_succ, ite_eq_right (by omega)]
    rfl

/-- `𝔰_{m+1}(r) = (cth r + com r)` times the source bracket. -/
private theorem sfrak_eq (C : LevelData) (m r : ℕ) : C.K.sfrak (m + 1) r =
    (C.cth r + C.com r) * C.SBracket m r := by
  rw [CascadeCoeffs.sfrak_succ]; rfl

/-- `C_{m+1}(r) = 4 (π/2 duhSeq) (cth r + com r)` times the source bracket. -/
private theorem Ccal_succ_eq (C : LevelData) (m r : ℕ) :
    C.K.Ccal (m + 1) r = 4 * (π / 2 * duhSeq C.CR C.cA r) *
      ((C.cth r + C.com r) * C.SBracket m r) := by
  rw [CascadeCoeffs.Ccal_succ, sfrak_eq]; rfl

/-- The invariant of level `j`. -/
structure LevelOK (C : LevelData) (F : ℕ → Pair) (j : ℕ) : Prop where
  /-- The temperature part is a zero-mean level function of amplitude `ampV j r` at each order `r`
  the budget allows. -/
  memV : ∀ r, r + 2 * j + 1 ≤ C.rstar → Y0Mem C.D C.S.wt (C.ampV j r) r (F j).1
  /-- The vorticity part is a zero-mean level function of amplitude `ampV j r`. -/
  memW : ∀ r, r + 2 * j + 1 ≤ C.rstar → Y0Mem C.D C.S.wt (C.ampV j r) r (F j).2
  /-- Slow derivatives of the temperature part vanish on the flat core. -/
  coreV : 2 * j + 1 ≤ C.rstar → ∀ k, FlatCore C.D (dd (Ltr.a k).vec (F j).1)
  /-- Slow derivatives of the vorticity part vanish on the flat core. -/
  coreW : 2 * j + 1 ≤ C.rstar → ∀ k, FlatCore C.D (dd (Ltr.a k).vec (F j).2)

  /-- From level one on the temperature part vanishes on the flat core. -/
  flatV : 1 ≤ j → 2 * j + 1 ≤ C.rstar → FlatCore C.D (F j).1
  /-- From level one on the vorticity part vanishes on the flat core. -/
  flatW : 1 ≤ j → 2 * j + 1 ≤ C.rstar → FlatCore C.D (F j).2

/-- The invariant holds at every level below `n`. -/
@[expose] def Inv (C : LevelData) (F : ℕ → Pair) (n : ℕ) : Prop := ∀ j < n, C.LevelOK F j

/-- The `𝒵` terms of levels `1 ≤ q < n` are level functions of amplitude `ampZ q r` and vanish on
the flat core. -/
@[expose] def InvZ (C : LevelData) (F : ℕ → Pair) (n : ℕ) : Prop :=
  ∀ q, 1 ≤ q → q < n → (∀ r, r + 2 * q ≤ C.rstar → YMem C.D C.S.wt (C.ampZ q r) r (C.calZ F q))
    ∧ (2 * q ≤ C.rstar → FlatCore C.D (C.calZ F q))

/-- Leaf condition for a `𝒵`-type term: whenever the invariant holds below `q`, the term at level
`q` is a level function with amplitude `c r` times the `𝒵` bracket `Y* δ^q` and vanishes on the flat
core. -/
@[expose] def TermLeafZ (C : LevelData) (X : (ℕ → Pair) → ℕ → P3 → ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ (F : ℕ → Pair) (q : ℕ), 1 ≤ q → C.Inv F q →
    (∀ r, r + 2 * q ≤ C.rstar →
      YMem C.D C.S.wt (c r * C.ZBracket q r * C.S.Ystar * C.S.delta ^ q) r (X F q))
      ∧ (2 * q ≤ C.rstar → FlatCore C.D (X F q))

/-- Leaf condition for a source term: whenever the invariant and the `𝒵` bounds hold below `n`, the
source at level `n` is a level function with amplitude `c r · ampS (n - 1) r` and vanishes on the
flat core. -/
@[expose] def TermLeafS (C : LevelData) (X : (ℕ → Pair) → ℕ → P3 → ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ (F : ℕ → Pair) (n : ℕ), 1 ≤ n → C.Inv F n → C.InvZ F n →
    (∀ r, r + 2 * n + 1 ≤ C.rstar → YMem C.D C.S.wt (c r * C.ampS (n - 1) r) r (X F n))
      ∧ (2 * n + 1 ≤ C.rstar → FlatCore C.D (X F n))

/-- The leaf condition of the `𝒵` term. -/
@[expose] def LeafZ (C : LevelData) : Prop := C.TermLeafZ C.calZ C.cZ

/-- The leaf condition of the temperature source. -/
@[expose] def LeafTheta (C : LevelData) : Prop := C.TermLeafS C.Stheta C.cth

/-- The leaf condition of the vorticity source. -/
@[expose] def LeafOmega (C : LevelData) : Prop := C.TermLeafS C.Stomega C.com

/-- Source leaf conditions add. -/
theorem TermLeafS.add (C : LevelData) {X₁ X₂ : (ℕ → Pair) → ℕ → P3 → ℝ} {c₁ c₂ : ℕ → ℝ}
    (h₁ : C.TermLeafS X₁ c₁) (h₂ : C.TermLeafS X₂ c₂) :
    C.TermLeafS (fun F n x ↦ X₁ F n x + X₂ F n x) (fun r ↦ c₁ r + c₂ r) := by
  intro F n hn hI hZ
  obtain ⟨a1, b1⟩ := h₁ F n hn hI hZ
  obtain ⟨a2, b2⟩ := h₂ F n hn hI hZ
  refine ⟨fun r hr ↦ ?_, fun hg ↦ (b1 hg).add (b2 hg)⟩
  have := (a1 r hr).add (a2 r hr)
  simpa [add_mul] using this

/-- `𝒵` leaf conditions add. -/
theorem TermLeafZ.add (C : LevelData) {X₁ X₂ : (ℕ → Pair) → ℕ → P3 → ℝ} {c₁ c₂ : ℕ → ℝ}
    (h₁ : C.TermLeafZ X₁ c₁) (h₂ : C.TermLeafZ X₂ c₂) :
    C.TermLeafZ (fun F q x ↦ X₁ F q x + X₂ F q x) (fun r ↦ c₁ r + c₂ r) := by
  intro F q hq hI
  obtain ⟨a1, b1⟩ := h₁ F q hq hI
  obtain ⟨a2, b2⟩ := h₂ F q hq hI
  refine ⟨fun r hr ↦ ?_, fun hg ↦ (b1 hg).add (b2 hg)⟩
  have := (a1 r hr).add (a2 r hr)
  simpa [add_mul] using this

/-- Source leaf conditions transfer along pointwise equal terms. -/
theorem TermLeafS.of_eq (C : LevelData) {X X' : (ℕ → Pair) → ℕ → P3 → ℝ} {c : ℕ → ℝ}
    (h : C.TermLeafS X c)
    (hX : ∀ F n x, X' F n x = X F n x) : C.TermLeafS X' c := by
  intro F n hn hI hZ
  have hfun : X' F n = X F n := funext (hX F n)
  rw [hfun]; exact h F n hn hI hZ

/-- `𝒵` leaf conditions transfer along pointwise equal terms. -/
theorem TermLeafZ.of_eq (C : LevelData) {X X' : (ℕ → Pair) → ℕ → P3 → ℝ} {c : ℕ → ℝ}
    (h : C.TermLeafZ X c)
    (hX : ∀ F q x, X' F q x = X F q x) : C.TermLeafZ X' c := by
  intro F q hq hI
  have hfun : X' F q = X F q := funext (hX F q)
  rw [hfun]; exact h F q hq hI

/-- The invariant below `n` gives it below every `m ≤ n`. -/
private theorem Inv_mono (C : LevelData) {F : ℕ → Pair} {m n : ℕ} (h : C.Inv F n)
    (hmn : m ≤ n) : C.Inv F m :=
  fun j hj ↦ h j (lt_of_lt_of_le hj hmn)

/-- With the `𝒵` leaf, the invariant below `n` gives the `𝒵` bounds below `n`. -/
theorem invZ_of_inv (C : LevelData) (hZ : C.LeafZ) {F : ℕ → Pair} {n : ℕ} (h : C.Inv F n) :
    C.InvZ F n := by
  intro q hq hqn
  have hleaf := hZ F q hq (C.Inv_mono h hqn.le)
  refine ⟨fun r hr ↦ ?_, hleaf.2⟩
  have := hleaf.1 r hr
  unfold ampZ
  rw [C.Ccalp_eq q r hq]
  simpa [mul_assoc] using this

/-- Level zero of a cascade satisfies the invariant. -/
private theorem levelOK_zero (C : LevelData) {F : ℕ → Pair} (hF : C.IsCascade F) :
    C.LevelOK F 0 := by
  have h0 : F 0 = (C.V0, C.W0) := hF.zero
  have hamp : ∀ r, C.ampV 0 r = C.U.Eseq r * C.S.Ystar := fun r ↦ by cas
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun h1 ↦ absurd h1 (by omega),
    fun h1 ↦ absurd h1 (by omega)⟩
  · rw [h0, hamp]; exact C.hV0 r (by omega)
  · rw [h0, hamp]; exact C.hW0 r (by omega)
  · intro k'; rw [h0]; exact C.hV0core k'
  · intro k'; rw [h0]; exact C.hW0core k'

/-- Induction step: with the three leaves, if the invariant holds below `m + 1` then it holds at
level `m + 1`. The source bounds and the Duhamel estimate give the level amplitude. -/
private theorem levelOK_succ (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) {F : ℕ → Pair}
    (hF : C.IsCascade F) {m : ℕ} (h : C.Inv F (m + 1)) : C.LevelOK F (m + 1) := by
  set G := trunc F (m + 1)
  have hInvG : C.Inv G (m + 1) := by
    intro j hj
    have := h j hj
    have hGj : G j = F j := trunc_of_lt hj
    exact ⟨fun r hr ↦ by rw [hGj]; exact this.memV r hr, fun r hr ↦ by
      rw [hGj]; exact this.memW r hr,
      fun hg k ↦ by rw [hGj]; exact this.coreV hg k, fun hg k ↦ by rw [hGj]; exact this.coreW hg k,
      fun h1 hg ↦ by rw [hGj]; exact this.flatV h1 hg, fun h1 hg ↦ by
        rw [hGj]; exact this.flatW h1 hg⟩
  have hInvZG : C.InvZ G (m + 1) := C.invZ_of_inv hZ hInvG
  have hT := hθ G (m + 1) (by omega) hInvG hInvZG
  have hO := hω G (m + 1) (by omega) hInvG hInvZG
  have hlevel : F (m + 1) = C.nextPair G (m + 1) := hF.succ m
  have hwt : ∀ t ∈ C.D.I, 0 ≤ C.S.wt t := fun t ht ↦ C.D.wt_nonneg ht
  have hcorePair : 2 * (m + 1) + 1 ≤ C.rstar →
      ∀ i, FlatCore C.D (comp i (duh C.D C.R (C.forcing G (m + 1)))) := by
    intro hg i
    have hcore1 : FlatCore C.D (fun x ↦ -(Pne (C.Stheta G (m + 1)) x)) :=
      fun x hs hx ↦ by simp [(hT.2 hg).Pne x hs hx]
    have hcore2 : FlatCore C.D (fun x ↦ -(sAnti (Pne (C.Stomega G (m + 1))) x)) :=
      fun x hs hx ↦ by simp [((hO.2 hg).Pne).sAnti x hs hx]
    exact duh_pair_flatCore hcore1 hcore2 i
  have hduvan : 2 * (m + 1) + 1 ≤ C.rstar → ∀ i, ∀ x : P3, x.1 ≤ C.D.tin →
      comp i (duh C.D C.R (C.forcing G (m + 1))) x = 0 := by
    intro hg i x hx
    have hT0 := (hT.1 0 (by omega))
    have hO0 := (hO.1 0 (by omega))
    have hF : Forcing C.D (C.forcing G (m + 1)) := by
      refine ⟨?_, fun y hy ↦ ?_⟩
      · have h1 := (hT0.Pne hwt (mul_nonneg (C.cth_nonneg 0) (C.ampS_nonneg _ _))).toYMem.neg.smooth
        have h2 :=
          ((hO0.Pne hwt (mul_nonneg
              (C.com_nonneg 0) (C.ampS_nonneg _ _))).toYMem.sAnti).toYMem.neg.smooth
        exact contDiffOn_pairOf h1 h2
      · have h1 := (hT0.Pne hwt
            (mul_nonneg (C.cth_nonneg 0) (C.ampS_nonneg _ _))).toYMem.vanish y hy
        have h2 :=
          ((hO0.Pne hwt (mul_nonneg
              (C.com_nonneg 0) (C.ampS_nonneg _ _))).toYMem.sAnti).toYMem.vanish y hy
        simp [LevelGeom.forcing, pairOf, h1, h2]
    simp [comp, duh_eq_zero_of_le hF hx]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, fun hg k ↦ ?_, fun hg k ↦ ?_, fun _ hg ↦ ?_, fun _ hg ↦ ?_⟩
  rotate_left 2
  · rw [hlevel]; exact ((hcorePair hg 0).dd _).dd_cutT (hduvan hg 0) k
  · rw [hlevel]; exact ((hcorePair hg 1).dd _).dd_cutT (hduvan hg 1) k
  · rw [hlevel]; exact (hcorePair hg 0).cutT
  · rw [hlevel]; exact (hcorePair hg 1).cutT
  all_goals
    have hmr : m + 1 - 1 = m := by omega
    have hTr := hT.1 r hr
    have hOr := hO.1 r hr
    rw [hmr] at hTr hOr
    have hA0 : 0 ≤ C.ampS m r := C.ampS_nonneg m r
    set Af : ℝ :=
      π / 2 * ((C.cth r + C.com r) * C.ampS m r + (C.cth r + C.com r) * C.ampS m r) with hAf
    have hθ' : YMem C.D C.S.wt ((C.cth r + C.com r) * C.ampS m r) r (C.Stheta G (m + 1)) :=
      hTr.mono hwt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (C.com_nonneg r)) hA0) le_rfl
    have hω' : YMem C.D C.S.wt ((C.cth r + C.com r) * C.ampS m r) r (C.Stomega G (m + 1)) :=
      hOr.mono hwt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (C.cth_nonneg r)) hA0) le_rfl
    have hB0 : 0 ≤ (C.cth r + C.com r) * C.ampS m r :=
      mul_nonneg (add_nonneg (C.cth_nonneg r) (C.com_nonneg r)) hA0
    have f1 : Y0Mem C.D C.S.wt Af r (fun x ↦ -(Pne (C.Stheta G (m + 1)) x)) := by
      have h1 := (hθ'.Pne hwt hB0)
      have h2 : Y0Mem C.D C.S.wt ((C.cth r + C.com r) * C.ampS m r +
          (C.cth r + C.com r) * C.ampS m r) r
          (fun x ↦ -(Pne (C.Stheta G (m + 1)) x)) := ⟨h1.toYMem.neg, fun x hx ↦ by
            rw [smean_neg, h1.mean_zero x hx, neg_zero]⟩
      refine h2.mono hwt ?_ le_rfl
      rw [hAf]
      have : 0 ≤ (C.cth r + C.com r) * C.ampS m r + (C.cth r + C.com r) * C.ampS m r := by
        positivity
      nlinarith [Real.pi_gt_three]
    have f2 : Y0Mem C.D C.S.wt Af r (fun x ↦ -(sAnti (Pne (C.Stomega G (m + 1))) x)) := by
      have h1 := (hω'.Pne hwt hB0).toYMem.sAnti
      exact ⟨h1.toYMem.neg, fun x hx ↦ by rw [smean_neg, h1.mean_zero x hx, neg_zero]⟩
    have hdu := YMem.duhamel C.prop C.cA C.cA_nonneg (fun j hj t ht ↦ C.hAcoef j (by omega) t ht)
      f1.toYMem f2.toYMem
    have hmz := Y0Mem.duhamel_mean_zero (n := r) C.prop f1 f2
    have hle : 2 * duhSeq C.CR C.cA r * C.S.piL * Af ≤ C.ampV (m + 1) r := by
      unfold ampV
      rw [C.Ccal_succ_eq, hAf]
      unfold ampS
      have hP := C.S.one_le_piL
      have hPpos := C.S.piL_pos
      have hd := duhSeq_nonneg C.prop.CR_nonneg C.cA r
      have hc := add_nonneg (C.cth_nonneg r) (C.com_nonneg r)
      have hB := C.SBracket_nonneg m r
      have hY := C.S.Ystar_pos.le
      have hδ := pow_nonneg C.S.delta_pos.le (m + 1)
      have key : C.S.piL * (C.S.piL ^ 2)⁻¹ ≤ 1 := by
        rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ hPpos.ne', one_mul]
        exact inv_le_one_of_one_le₀ hP
      have h0 : 0 ≤ 2 * duhSeq C.CR C.cA r * π *
          ((C.cth r + C.com r) * (C.SBracket m r * C.S.Ystar * C.S.delta ^ (m + 1))) := by
        positivity
      calc 2 * duhSeq C.CR C.cA r * C.S.piL * (π / 2 * ((C.cth r + C.com r)
            * (C.SBracket m r * C.S.Ystar * C.S.delta ^ (m + 1) * (C.S.piL ^ 2)⁻¹)
            + (C.cth r + C.com r) * (C.SBracket m r * C.S.Ystar * C.S.delta ^
              (m + 1) * (C.S.piL ^ 2)⁻¹)))
          = (2 * duhSeq C.CR C.cA r * π * ((C.cth r + C.com r)
              * (C.SBracket m r * C.S.Ystar * C.S.delta ^ (m + 1)))) * (C.S.piL * (C.S.piL ^
                2)⁻¹) := by ring
        _ ≤ (2 * duhSeq C.CR C.cA r * π * ((C.cth r + C.com r)
              * (C.SBracket m r * C.S.Ystar * C.S.delta ^ (m + 1)))) * 1 :=
            mul_le_mul_of_nonneg_left key h0
        _ = 4 * (π / 2 * duhSeq C.CR C.cA r) * ((C.cth r + C.com r) * C.SBracket m r) * C.S.Ystar
              * C.S.delta ^ (m + 1) := by ring
  · rw [hlevel]
    exact (⟨(hdu 0).mono hwt hle le_rfl, hmz 0⟩ : Y0Mem _ _ _ _ _).cutT
  · rw [hlevel]
    exact (⟨(hdu 1).mono hwt hle le_rfl, hmz 1⟩ : Y0Mem _ _ _ _ _).cutT

/-- With the three leaves, the invariant holds below every `n`. -/
theorem inv_all (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta) (hω : C.LeafOmega) {F : ℕ → Pair}
    (hF : C.IsCascade F) : ∀ n, C.Inv F n := by
  intro n
  induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
    · exact ih j hj'
    · cases j with
      | zero => exact C.levelOK_zero hF
      | succ m => exact C.levelOK_succ hZ hθ hω hF ih

/-- With the three leaves, every level of a cascade satisfies the invariant. -/
theorem levelOK_all (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) {F : ℕ → Pair}
    (hF : C.IsCascade F) (j : ℕ) : C.LevelOK F j :=
  C.inv_all hZ hθ hω hF (j + 1) j (Nat.lt_succ_self j)

/-- A zero level satisfies the invariant. -/
private theorem levelOK_of_zero (C : LevelData) {F : ℕ → Pair} {j : ℕ}
    (h : F j = (fun _ ↦ 0, fun _ ↦ 0)) :
    C.LevelOK F j := by
  refine ⟨fun r _ ↦ ?_, fun r _ ↦ ?_, fun _ k ↦ ?_, fun _ k ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
  · rw [h]; exact ⟨YMem.zero (C.ampV_nonneg j r) (fun t ht ↦ C.D.wt_nonneg ht),
        fun x _ ↦ smean_zero x⟩
  · rw [h]; exact ⟨YMem.zero (C.ampV_nonneg j r) (fun t ht ↦ C.D.wt_nonneg ht),
        fun x _ ↦ smean_zero x⟩
  · rw [h]; intro x _ _; simp [CascadeClasses.dd]
  · rw [h]; intro x _ _; simp [CascadeClasses.dd]
  · rw [h]; intro x _ _; rfl
  · rw [h]; intro x _ _; rfl

/-- The invariant passes to truncations of the levels. -/
theorem inv_trunc (C : LevelData) {F : ℕ → Pair} (h : ∀ n, C.Inv F n) (M n : ℕ) :
    C.Inv (trunc F M) n := by
  intro j _
  by_cases hjM : j < M
  · have hGj : trunc F M j = F j := trunc_of_lt hjM
    have := h (j + 1) j (Nat.lt_succ_self j)
    exact ⟨fun r hr ↦ by rw [hGj]; exact this.memV r hr, fun r hr ↦ by
      rw [hGj]; exact this.memW r hr,
      fun hg k ↦ by rw [hGj]; exact this.coreV hg k, fun hg k ↦ by rw [hGj]; exact this.coreW hg k,
      fun h1 hg ↦ by rw [hGj]; exact this.flatV h1 hg, fun h1 hg ↦ by
        rw [hGj]; exact this.flatW h1 hg⟩
  · exact C.levelOK_of_zero (by simp [trunc, hjM])

/-- Remainder bound for the temperature source of the truncated levels at level `g ≥ 1`: amplitude
`𝔰_g(r) Y* δ^g Π^(-2)`. -/
theorem remainder_theta_mem (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta) (hω : C.LeafOmega)
    {F : ℕ → Pair} (hF : C.IsCascade F) (M g r : ℕ) (hg : 1 ≤ g) (hr : r + 2 * g + 1 ≤ C.rstar) :
    YMem C.D C.S.wt (C.K.sfrak g r * C.S.Ystar * C.S.delta ^ g * (C.S.piL ^ 2)⁻¹) r
      (C.Stheta (trunc F M) g) := by
  have hI := C.inv_trunc (C.inv_all hZ hθ hω hF) M g
  have h1 := (hθ (trunc F M) g hg hI (C.invZ_of_inv hZ hI)).1 r hr
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  rw [C.sfrak_eq]
  refine h1.mono (fun t ht ↦ C.D.wt_nonneg ht) ?_ le_rfl
  unfold ampS
  rw [show m + 1 - 1 = m from rfl]
  have := C.SBracket_nonneg m r; have := C.com_nonneg r; have := C.cth_nonneg r
  have := C.S.Ystar_pos; have := C.S.delta_pos; have := C.S.piL_pos
  have h0 : 0 ≤ C.SBracket m r * C.S.Ystar * C.S.delta ^ (m + 1) * (C.S.piL ^ 2)⁻¹ := by positivity
  nlinarith

/-- Remainder bound for the vorticity source of the truncated levels at level `g ≥ 1`. -/
theorem remainder_omega_mem (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta) (hω : C.LeafOmega)
    {F : ℕ → Pair} (hF : C.IsCascade F) (M g r : ℕ) (hg : 1 ≤ g) (hr : r + 2 * g + 1 ≤ C.rstar) :
    YMem C.D C.S.wt (C.K.sfrak g r * C.S.Ystar * C.S.delta ^ g * (C.S.piL ^ 2)⁻¹) r
      (C.Stomega (trunc F M) g) := by
  have hI := C.inv_trunc (C.inv_all hZ hθ hω hF) M g
  have h1 := (hω (trunc F M) g hg hI (C.invZ_of_inv hZ hI)).1 r hr
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  rw [C.sfrak_eq]
  refine h1.mono (fun t ht ↦ C.D.wt_nonneg ht) ?_ le_rfl
  unfold ampS
  rw [show m + 1 - 1 = m from rfl]
  have := C.SBracket_nonneg m r; have := C.com_nonneg r; have := C.cth_nonneg r
  have := C.S.Ystar_pos; have := C.S.delta_pos; have := C.S.piL_pos
  have h0 : 0 ≤ C.SBracket m r * C.S.Ystar * C.S.delta ^ (m + 1) * (C.S.piL ^ 2)⁻¹ := by positivity
  nlinarith

/-- The stream function of a zero-mean level function is a zero-mean level function with amplitude
`π/2 · 2^r κ A / (N σ)`. -/
theorem psi_mem (C : LevelData) {kinv : ℝ → ℝ} {kap A : ℝ} {r : ℕ} {Wt : P3 → ℝ}
    (hk : TMem C.D (fun _ ↦ 1) kap r kinv) (hkap : 0 ≤ kap) (hW : Y0Mem C.D C.S.wt A r Wt) :
    Y0Mem C.D C.S.wt (π / 2 * 2 ^ r * kap * A / (C.S.N * C.S.sigma)) r (C.Psi kinv Wt) := by
  have h1 := hW.toYMem.sAnti
  have h2 := h1.tlift_mul hk hkap
  have h3 := h2.const_mul ((C.S.N * C.S.sigma)⁻¹)
  refine h3.mono (fun t ht ↦ C.D.wt_nonneg ht) (le_of_eq ?_) le_rfl
  have hN := C.S.N_pos; have hσ := C.S.sigma_pos
  rw [abs_of_pos (by positivity)]
  field_simp

/-- Slow derivatives of the stream function vanish on the flat core when those of the vorticity
do. -/
theorem psi_core (C : LevelData) {kinv : ℝ → ℝ} {kap A : ℝ} {r : ℕ} {Wt : P3 → ℝ}
    (hk : TMem C.D (fun _ ↦ 1) kap r kinv) (hW : Y0Mem C.D C.S.wt A r Wt)
    (hcore : ∀ k, FlatCore C.D (dd (Ltr.a k).vec Wt)) (k : Fin 2) :
    FlatCore C.D (dd (Ltr.a k).vec (C.Psi kinv Wt)) := by
  intro x hs hx
  unfold LevelGeom.Psi
  have hsA : ContDiffOn ℝ ∞ (sAnti Wt) C.D.slab :=
    contDiffOn_sAnti C.D.isOpen_slab C.D.sCyl_slab hW.smooth
  have hk' : ContDiffOn ℝ ∞ (tlift kinv) C.D.slab := contDiffOn_tlift hk.smooth
  have hprod : ContDiffOn ℝ ∞ (fun y ↦ kinv y.1 * sAnti Wt y) C.D.slab := hk'.mul hsA
  have hd1 : DifferentiableAt ℝ (fun y ↦ kinv y.1 * sAnti Wt y) x :=
    differentiableAt_of_contDiffOn C.D.isOpen_slab hprod hs
  have e1 : dd (Ltr.a k).vec (fun y ↦ (C.S.N * C.S.sigma)⁻¹ * (kinv y.1 * sAnti Wt y)) x
      = (C.S.N * C.S.sigma)⁻¹ * dd (Ltr.a k).vec (fun y ↦ kinv y.1 * sAnti Wt y) x := by
    have := dd_const_smul hd1 ((C.S.N * C.S.sigma)⁻¹) (Ltr.a k).vec
    simpa only [smul_eq_mul] using this
  rw [e1]
  have e2 :=
    dd_bilin (ContinuousLinearMap.mul ℝ ℝ) (differentiableAt_of_contDiffOn C.D.isOpen_slab hk' hs)
    (differentiableAt_of_contDiffOn C.D.isOpen_slab hsA hs) (Ltr.a k).vec
  simp only [ContinuousLinearMap.mul_apply'] at e2
  have hkdiff : DifferentiableAt ℝ kinv x.1 :=
    (hk.smooth.contDiffAt (C.D.isOpen_cdom.mem_nhds hs)).differentiableAt (by simp)
  rw [show (fun y : P3 ↦ kinv y.1 * sAnti Wt y) = fun y ↦ tlift kinv y * sAnti Wt y from rfl, e2,
    dd_tlift hkdiff, dd_sAnti C.D.isOpen_slab C.D.sCyl_slab hW.smooth _ hs, (hcore k).sAnti x hs hx]
  simp [Ltr.vec]

end LevelData

end AffineCore.Framework.Cascade
