/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.StdHyp
public import AffineCore.Cascade.Statement.Hypotheses
public import AffineCore.Cascade.Statement.Levels
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
import Mathlib.Topology.Sheaves.Init

/-!
# The level table and Proposition 5.7

Proposition 5.7 builds the levels of a layer and bounds them. Its constants come from a table
computed row by row: row `n` holds, at each order `r`, the bound `calC n r` for the level `n` parts,
`calCp n r` for the lower vorticity `calZ n` and `frakS n r` for the sources, and
`LevelTableCoeffs.rowNext` computes a row from the two before it and from products of earlier rows,
the way the sources of level `n` are built from lower levels.

Part (i), `StageLevelBounds`, puts the levels of the truncated family in the weighted classes
`YMem` and `Y0Mem` with amplitudes `calC n r Y* δ^n`, where `δ` is the level gain
`Π_m^5 N_m^(-7/8)`, with matching bounds for `calZ` and for the sources, which carry an extra
`Π_m⁻²`. Part (ii), `StageLevelStructure`, gives the structure: the parities of each level, the
vanishing phase means, flatness at the planting time, vanishing on the flat core from level one on,
and independence of `a` on the flat core at level zero. `StageLevelsExist` gives a family of levels
that solves the level equations. The closed forms hold beyond a threshold for `N1`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace
open scoped ContDiff ENNReal

namespace AffineCore

open BoussinesqBlowup CascadeClasses

namespace Cascade

/-- The four coefficient sequences of the level table, indexed by the order `r`. -/
structure LevelTableCoeffs where

  /-- The bounds of the planted level zero. -/
  E0 : ℕ → ℝ

  /-- The factors of the bounds for `calZ`. -/
  cprime : ℕ → ℝ

  /-- The factors of the bounds for the sources. -/
  csfrak : ℕ → ℝ

  /-- The factors that turn a source bound into a level bound. -/
  Dcoef : ℕ → ℝ

/-- One row of the level table: the level bounds `C`, the bounds `Cp` for `calZ` and the source
bounds `S`, as functions of the order. -/
structure TableRow where

  /-- The level bounds. -/
  C : ℕ → ℝ

  /-- The bounds for `calZ`. -/
  Cp : ℕ → ℝ

  /-- The source bounds. -/
  S : ℕ → ℝ

/-- The row of zeros. -/
@[expose] def TableRow.zeroRow : TableRow := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

namespace LevelTableCoeffs

/-- All four coefficient sequences are nonnegative. -/
@[expose] def CoeffsNonneg (LC : LevelTableCoeffs) : Prop :=
  (∀ r : ℕ, 0 ≤ LC.E0 r) ∧ (∀ r : ℕ, 0 ≤ LC.cprime r) ∧ (∀ r : ℕ, 0 ≤ LC.csfrak r) ∧
    ∀ r : ℕ, 0 ≤ LC.Dcoef r

/-- The `k`-th row from the end of a list of rows (`k = 1` is the last one), or the zero row. -/
@[expose] def rowBack (rows : List TableRow) (k : ℕ) : TableRow :=
  if k ≤ rows.length then rows.getD (rows.length - k) TableRow.zeroRow else TableRow.zeroRow

/-- Row zero: the level bounds `E0` and no bounds for `calZ` or the sources. -/
@[expose] def rowZero (LC : LevelTableCoeffs) : TableRow := ⟨LC.E0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The row that follows `rows`, which hold rows `0, …, n - 1`. Its bound for `calZ` at order `r` is
`cprime r * (C_{n-1}(r+1) + C_{n-2}(r+2))`. Its source bound is `csfrak r` times the level bounds
`C_{n-1}(r+2) + C_{n-2}(r+3)` plus the products `C_i (C_j + Cp_j)` with `i + j = n - 1` at order
`r + 2` and with `i + j = n - 2` at order `r + 3`. Its level bound is `4 Dcoef r` times its source
bound. -/
@[expose] def rowNext (LC : LevelTableCoeffs) (rows : List TableRow) : TableRow :=
  let n := rows.length
  let Cat : ℕ → ℕ → ℝ := fun i r ↦ (rows.getD i TableRow.zeroRow).C r
  let Cpat : ℕ → ℕ → ℝ := fun i r ↦ (rows.getD i TableRow.zeroRow).Cp r
  let Cp : ℕ → ℝ := fun r ↦
    LC.cprime r * ((rowBack rows 1).C (r + 1) + (rowBack rows 2).C (r + 2))
  let S : ℕ → ℝ := fun r ↦ LC.csfrak r *
    ((rowBack rows 1).C (r + 2) + (rowBack rows 2).C (r + 3)
      + (∑ i ∈ Finset.range n, Cat i (r + 2) * (Cat (n - 1 - i) (r + 2) + Cpat (n - 1 - i) (r + 2)))
      + (∑ i ∈ Finset.range (n - 1),
          Cat i (r + 3) * (Cat (n - 2 - i) (r + 3) + Cpat (n - 2 - i) (r + 3))))
  ⟨fun r ↦ 4 * LC.Dcoef r * S r, Cp, S⟩

/-- Rows `0, …, n` of the table. -/
@[expose] def tableRows (LC : LevelTableCoeffs) : ℕ → List TableRow
  | 0 => [LC.rowZero]
  | n + 1 => tableRows LC n ++ [LC.rowNext (tableRows LC n)]

/-- Row `n` of the table. -/
@[expose]
def tableRow (LC : LevelTableCoeffs) (n : ℕ) : TableRow := (LC.tableRows n).getD n TableRow.zeroRow

/-- The bound for the level `n` parts at order `r`. -/
@[expose] def calC (LC : LevelTableCoeffs) (n r : ℕ) : ℝ := (LC.tableRow n).C r

/-- The bound for `calZ n` at order `r`. -/
@[expose] def calCp (LC : LevelTableCoeffs) (n r : ℕ) : ℝ := (LC.tableRow n).Cp r

/-- The bound for the level `n` sources at order `r`. -/
@[expose] def frakS (LC : LevelTableCoeffs) (n r : ℕ) : ℝ := (LC.tableRow n).S r

end LevelTableCoeffs

/-- The factor `(π/2) 2^r kapRec (ζ_lo²)⁻¹ ζ_hi² C̄ r` that turns the bound of `W_n` into the bound
of the stream level `Ψ_n` at order `r`. -/
@[expose] def pfrak (W : StageWindows) (Cb : ℕ → ℝ) (r : ℕ) : ℝ :=
  Real.pi / 2 * 2 ^ r * kapRec (W.zetaLo ^ 2)⁻¹ (W.zetaHi ^ 2) (Cbar Cb) r

section Items
open CascadeClasses

/-- The bounds of Proposition 5.7(i) for a family of levels in a frame, with its weight. For `j ≤ J`
and `r + 2j + 1 ≤ r*`, `V_j` and `W_j` lie in `YMem` with amplitude `calC j r Y* δ^j` at order `r`,
and `Ψ_j` lies in `Y0Mem` with amplitude `pf r calC j r (Y* / (N σ)) δ^j`. For `1 ≤ q ≤ J + 2` and
`r + 2q ≤ r*`, `calZ q` has amplitude `calCp q r Y* δ^q`. For `1 ≤ n ≤ 2J + 4` and
`r + 2n + 1 ≤ r*`, `Stheta n` and `Stomega n` have amplitude `frakS n r Y* δ^n Π⁻²`. -/
@[expose] def LevelBounds (D : Frame) (L : LayerCoeffs) (δ Ystar : ℝ) (J rstar _km : ℕ)
    (LC : LevelTableCoeffs)
    (pf : ℕ → ℝ) (Y : ℕ → LevelPair) : Prop :=
  (∀ j r : ℕ, j ≤ J → r + 2 * j + 1 ≤ rstar →
      YMem D D.wt (LC.calC j r * Ystar * δ ^ j) r (lvV Y j) ∧
        YMem D D.wt (LC.calC j r * Ystar * δ ^ j) r (lvW Y j) ∧
          Y0Mem D D.wt (pf r * LC.calC j r * (Ystar / (L.N * L.sigma)) * δ ^ j) r
            (PsiLv L Y j)) ∧
    (∀ q r : ℕ, 1 ≤ q → q ≤ J + 2 → r + 2 * q ≤ rstar →
      YMem D D.wt (LC.calCp q r * Ystar * δ ^ q) r (calZ L Y q)) ∧
      (∀ n r : ℕ, 1 ≤ n → n ≤ J → r + 2 * n + 1 ≤ rstar →
        YMem D D.wt (LC.frakS n r * Ystar * δ ^ n * (D.piL ^ 2)⁻¹) r (Stheta L Y n) ∧
          YMem D D.wt (LC.frakS n r * Ystar * δ ^ n * (D.piL ^ 2)⁻¹) r (Stomega L Y n)) ∧
        ∀ g r : ℕ, J < g → g ≤ 2 * J + 4 → r + 2 * g + 1 ≤ rstar →
          YMem D D.wt (LC.frakS g r * Ystar * δ ^ g * (D.piL ^ 2)⁻¹) r (Stheta L Y g) ∧
            YMem D D.wt (LC.frakS g r * Ystar * δ ^ g * (D.piL ^ 2)⁻¹) r (Stomega L Y g)

/-- The structure of Proposition 5.7(ii) for a family of levels. Parities in `(s, a)`: `V_j` and
`W_j` have `(-(-1)^j, (-1)^j)` and `Ψ_j` has `((-1)^j, (-1)^j)` for `j ≤ J`, `Zq q` and `calZ q`
have `((-1)^q, (-1)^q)` for `q ≤ J + 2`, and `Stheta n`, `Stomega n` have the parities of `V_n` and
`Ψ_n` for `1 ≤ n ≤ 2J + 4`. The phase means of `Stheta n` for even `n`, of `Stomega n` for odd `n`
and of `V_j`, `W_j`, `Ψ_j` vanish. All of these vanish to infinite order at the planting time. The
levels from one on, `calZ` and the sources vanish on the flat core, and level zero does not depend
on `a` there. -/
@[expose] def LevelStructure (D : Frame) (L : LayerCoeffs) (J : ℕ) (Y : ℕ → LevelPair) : Prop :=
  (∀ j : ℕ, j ≤ J →
      BiParity (-epsSign j) (epsSign j) (lvV Y j) ∧ BiParity (-epsSign j) (epsSign j) (lvW Y j) ∧
        BiParity (epsSign j) (epsSign j) (PsiLv L Y j)) ∧
    (∀ q : ℕ, q ≤ J + 2 → BiParity (epsSign q) (epsSign q) (Zq L Y q)) ∧
    (∀ q : ℕ, 1 ≤ q → q ≤ J + 2 → BiParity (epsSign q) (epsSign q) (calZ L Y q)) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ 2 * J + 4 →
        BiParity (-epsSign n) (epsSign n) (Stheta L Y n) ∧
          BiParity (epsSign n) (epsSign n) (Stomega L Y n)) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ 2 * J + 4 →
        (Even n → ∀ x ∈ D.slab, smean (Stheta L Y n) x = 0) ∧
          (Odd n → ∀ x ∈ D.slab, smean (Stomega L Y n) x = 0)) ∧
        (∀ j : ℕ, j ≤ J → ∀ x ∈ D.slab,
          smean (lvV Y j) x = 0 ∧ smean (lvW Y j) x = 0 ∧ smean (PsiLv L Y j) x = 0) ∧
          (∀ j : ℕ, j ≤ J →
            FlatAtTin D (lvV Y j) ∧ FlatAtTin D (lvW Y j) ∧ FlatAtTin D (PsiLv L Y j)) ∧
          (∀ q : ℕ, q ≤ J + 2 → FlatAtTin D (Zq L Y q) ∧ (1 ≤ q → FlatAtTin D (calZ L Y q))) ∧
          (∀ n : ℕ, 1 ≤ n → n ≤ 2 * J + 4 → FlatAtTin D (Stheta L Y n) ∧
            FlatAtTin D (Stomega L Y n)) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ J →
              FlatCore D (lvV Y j) ∧ FlatCore D (lvW Y j) ∧ FlatCore D (PsiLv L Y j)) ∧
              (InnerIndep D (lvV Y 0) ∧ InnerIndep D (lvW Y 0) ∧ InnerIndep D (PsiLv L Y 0)) ∧
              (∀ q : ℕ, 1 ≤ q → q ≤ J + 2 → FlatCore D (calZ L Y q)) ∧
                ∀ n : ℕ, 1 ≤ n → n ≤ 2 * J + 4 →
                  FlatCore D (Stheta L Y n) ∧ FlatCore D (Stomega L Y n)

end Items

/-- The coefficients of the level construction are those of layer `m`: frequency `N_m`, rate scale
`σ_{m-1}`, unit vector `p_m`, and on the window the inverse flow map `M_m⁻¹` and the amplitude
coefficients `â` and `b̂`. -/
@[expose] def LayerPins (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs)
    (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ) : Prop :=
  L.N = N P N1 m ∧ L.sigma = S.sigma (m - 1) ∧ L.p = S.p m ∧
    ∀ t ∈ S.Iwin m, Minv t = S.Minv m t ∧ ah t = aHat P N1 k S m t ∧ bh t = S.bhat m t

section AtStage
open CascadeClasses

/-- Existence part of Proposition 5.7 at stage `m`. Under the cascade hypotheses without (H6), for
scales of layer `m` with `Y* ≤ θ*_m`, pinned coefficients and data satisfying `LevelDataOK` with the
planted amplitudes `ρ Θ_m` and `ρ Ω̂_m`, some family of levels satisfies `LevelFamilyOK` with
`J = 2 k_m + 8`. -/
@[expose] def StageLevelsExist (W : StageWindows) (Lc : CascadeLetters) (P : DesignParams)
    (B : ProfileBounds)
    (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb Cprime cj CRc : ℕ → ℝ) (K : ℝ)
    (Kmaster : ℕ → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ) (Sc : Scales) : Prop :=
  CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster →
  IsLayerScales P N1 S m Sc → LayerPins P N1 k S m L Minv ah bh →
    Sc.Ystar ≤ thetaStar P N1 W.CTheta m →
  LevelDataOK Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
      (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh →
  ∃ Y : ℕ → LevelPair,
    LevelFamilyOK Sc.toFrame L (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y

end AtStage

section Closed
open CascadeClasses

/-- Proposition 5.7(i) at stage `m`. Under the same hypotheses, for a family of levels in the
`LevelSetting` of layer `m`, the family truncated after level `J` satisfies the bounds
`LevelBounds` with the level gain `δ = Π_m^5 N_m^(-7/8)`, `r* = 9 k_m + 41` and the stream
factor `pfrak`. -/
@[expose] def StageLevelBounds (W : StageWindows) (Lc : CascadeLetters) (P : DesignParams)
    (B : ProfileBounds)
    (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb Cprime cj CRc : ℕ → ℝ) (K : ℝ)
    (Kmaster : ℕ → ℝ) (LC : LevelTableCoeffs) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
    (Sc : Scales) (Y : ℕ → LevelPair) : Prop :=
  CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster →
  IsLayerScales P N1 S m Sc → LayerPins P N1 k S m L Minv ah bh →
    Sc.Ystar ≤ thetaStar P N1 W.CTheta m →
  LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
      (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y →
  LevelBounds Sc.toFrame L (levelGain P N1 m) Sc.Ystar (J k m) (rStar k m)
      (k m) LC (pfrak W Cb) (truncLv Y (J k m + 1))

/-- Proposition 5.7(ii) at stage `m`: in the same setting the truncated family has the structure
`LevelStructure`. -/
@[expose] def StageLevelStructure (W : StageWindows) (Lc : CascadeLetters) (P : DesignParams)
    (B : ProfileBounds)
    (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb Cprime cj CRc : ℕ → ℝ) (K : ℝ)
    (Kmaster : ℕ → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ) (Sc : Scales)
    (Y : ℕ → LevelPair) : Prop :=
  CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster →
  IsLayerScales P N1 S m Sc → LayerPins P N1 k S m L Minv ah bh →
    Sc.Ystar ≤ thetaStar P N1 W.CTheta m →
  LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
      (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y →
  LevelStructure Sc.toFrame L (J k m) (truncLv Y (J k m + 1))

/-- For all letters and constants there are nonnegative table coefficients and a threshold `N*` such
that, under `StdHypA`, a valid cascade letter and `N* ≤ N1`, Proposition 5.7(i) holds at every stage
`m ≥ 1` for all data. -/
@[expose] def LevelBoundsStatement : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Kmaster : ℕ → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
        (Sc : Scales) (Y : ℕ → LevelPair),
            StageLevelBounds W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster LC L Minv ah bh Sc Y

/-- For all letters and constants there is a threshold `N*` such that, under `StdHypA`, a valid
cascade letter and `N* ≤ N1`, at every stage `m ≥ 1` Proposition 5.7(ii) holds for every family of
levels and its existence part holds. -/
@[expose] def LevelStructureStatement : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Kmaster : ℕ → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ →
          ℝ) (Sc : Scales),
            (∀ Y : ℕ → LevelPair, StageLevelStructure W Lc P B ε N1 k S m Cb Cprime cj CRc K
              Kmaster L Minv ah bh Sc Y) ∧
              StageLevelsExist W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster L Minv ah bh Sc

end Closed

end Cascade

end AffineCore
