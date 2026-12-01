/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.FieldRows
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.PsiData.Sectors
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.PsiData.Sums
public import NavierStokes.Nonuniqueness.Exact.Ball.ModeFrame
public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.Grid
public import NavierStokes.Nonuniqueness.Exact.Candidates.FiniteRank
public import NavierStokes.Nonuniqueness.Ball.RootBasisParameters

/-!
# The rows of the retained eigenfunctions of the November data at a node

## Motivation

The bounds (4.77) to (4.84) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) are about the
fields `Q ψ̄_j` with the retained eigenfunctions `ψ̄_j` of `eig.mat`, 18 even and 25 odd. A
certificate computes with rows of integers at the nodes of a radial rule. What do the rows that
level 8's kernel computes from the eigenvectors of `eig.mat` have to do with `ψ̄_j`?

## The idea

`ψ̄_j` is an `L²` class on the ball. Almost everywhere it is the smooth function
`∑_p σ_p V[p, j] ψ_p`, a combination of the Bessel fields with the stored coordinates and the
signs of the raw modes (`psiEven_ae`). At a meridian point with radius `r ≠ 0` and polar angle
`θ` this function has the component `frame … r θ I` in the direction `I` of the spherical frame
(`evenPsiFun_point`).

The kernel reads the coordinates as integers over `2⁹⁶`. The capture certificate has them as
integers over `2⁹⁷` and `2⁹⁸`, so they are rounded once, with an error of at most `2⁻⁹⁷`. With the
six tests of `ExactCert/Forcing/PsiData/Sums.lean` the general theorem of `FieldRows.lean`
applies: at a node `u / v` whose guard passes, the row of field `a` and component `I` is a packed
row of `199` coefficients on the grid `2⁻⁵⁶`, and its two-sided sum is within `1.2·10⁻¹³` (even)
or `5·10⁻¹⁴` (odd) of `√(π/2)` times the frame component of `ψ̄_a` at radius `32 u / v`, at every
polar angle. The factor `√(π/2) = 1 / √(2/π)` is there because the kernel's weights are the
frame weights over `√(2/π)`. Level 8's factor `psiScale` has one more factor `√(4π)`: its own
eigenvectors are normalized for integrals divided by `4π`, and those of `eig.mat` are not.

## Main results

All for one example, the eigenvectors of the November data.

* `evenCoeff`, `oddCoeff`, `evenCoeff_eq`, `oddCoeff_eq`: the signed coordinates `σ_p V[p, j]`
  and their numerators over `2⁹⁷` and `2⁹⁸`.
* `abs_evenPsiNum_sub_le`, `abs_oddPsiNum_sub_le`: the numerators of the kernel are within
  `2⁻⁹⁷` of the coordinates.
* `evenPsiFun`, `oddPsiFun`, `psiEven_ae`, `psiOdd_ae`: the smooth functions of the retained
  eigenfunctions.
* `evenPsiFun_point`, `oddPsiFun_point`: their components in the spherical frame at a meridian
  point are `evenRows.frame evenCoeff` and `oddRows.frame oddCoeff`.
* `evenPsiData_spec`, `oddPsiData_spec`: the sector data of the certificate hold the sectors.
* `evenPsiNodeInputs`, `oddPsiNodeInputs`: with entry rows and a moment row they are inputs of
  level 8's node kernel (`NodeInputs`).
* `evenRows_nodeRow`, `oddRows_nodeRow`: the node rows of the two sectors are level 8's.
* `evenRowError`, `oddRowError`, `evenRowError_le`, `oddRowError_le`: the two error bounds, at
  most `1.2·10⁻¹³` and `5·10⁻¹⁴`.
* `abs_fieldTrig_evenPsi_sub_le`, `abs_fieldTrig_oddPsi_sub_le`: the two-sided sums of the
  coefficients of the rows against the frame components, with no guard.
* `evenPsiRow_eq`, `oddPsiRow_eq`: the rows of the kernel are the packed rows of these
  coefficients, when the guard of a node passes.
* `evenPsiRow_spec`, `oddPsiRow_spec`: the two together.

## Relations

The general theorems are `RowSector.Valid.abs_fieldTrig_sub_le`, `RowSector.Valid.fieldRow_eq`
and `RowSector.Valid.nodeInputs_of` (`FieldRows.lean`) for level 8's sectors `evenRows`,
`oddRows`. The data are `evenPsiData`, `oddPsiData` with `evenPsiGroupLits_eq`,
`oddPsiGroupLits_eq` and the six tests of `ExactCert/Forcing/PsiData/`. The coordinates are
those of `evenEigenTable`, `oddEigenTable` (`Exact/Ball/NovemberSetting.lean`), decoded by
`evenVecLit_check`, `oddVecLit_check` (`ExactCert/Capture/`). `evenCoeff` is the matrix
`evenSignedCoeff` of `ExactCert/Capture/Even/K6.lean`, and `evenCoeff_eq` is its
`evenSignedCoeff_eq`; `oddCoeff`, `oddCoeff_eq` are `oddSignedCoeff`, `oddSignedCoeff_eq` of
`Odd/K6.lean` in the same way. They are stated again here because those modules import the whole
capture certificate. `psiEven`, `psiOdd` are of `Candidates/FiniteRank.lean`.

## What stays open

* The guard `(gramPsiSums …).2 = true` of a node is a hypothesis here. The kernel
  `forcingNodeOut` evaluates it as a part of its flag, which `evenQ_node_cs`
  (`Forcing/EvenQNode.lean`) takes as a hypothesis for the even family. The odd sector has no node
  program, and the odd statements have no user yet.
* A bound of the sum of the absolute values of the coefficients of a row is not proved here;
  `nodeOut_bounds` gives it from the flag of a node.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics MeasureTheory
open PDE.Fluid.Stokes.Ball PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball
open NavierStokes.Nonuniqueness.Exact.Ball.Capture NavierStokes.Nonuniqueness.Exact.Forcing
open scoped ENNReal RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

/-! ### The coordinates and their numerators -/

/-- The signed coordinate `σ_p V[p, j]` of the retained even eigenfunction `j` on the Bessel
field of the even mode `p`: the stored coordinate times the sign of the raw mode. -/
def evenCoeff (p : Fin 1257) (j : Fin 18) : ℝ :=
  evenEigenTable.sign p * evenEigenTable.coeff p j

/-- The signed coordinate `σ_p V[p, j]` of the retained odd eigenfunction `j` on the Bessel
field of the odd mode `p`. -/
def oddCoeff (p : Fin 1260) (j : Fin 25) : ℝ :=
  oddEigenTable.sign p * oddEigenTable.coeff p j

/-- The signed even coordinates are the stored numerators, with the sign of the raw mode, over
`2 ^ 97`. -/
theorem evenCoeff_eq (k : Fin 1257) (a : Fin 18) :
    evenCoeff k a = (((if (evenRadialMode k).kind = .azimuthal then -1 else 1) *
      signedSlot 99 a (slot (99 * 18) k evenVecLit) : ℤ) : ℝ) / 2 ^ 97 := by
  have hv := (value_eq_of_storedRowCheck (evenVecLit_check k) a.isLt).1
  have hk := (evenRadialMode_spec k).1
  have hc : evenEigenTable.coeff k a =
      ((Data.value Data.BallEigenpairs.evenVectors k a : ℚ) : ℝ) := rfl
  have hs : evenEigenTable.sign k = if (evenMode k).kind = .azimuthal then -1 else 1 := rfl
  rw [evenCoeff, hc, hv, hs, hk]
  split_ifs <;> push_cast <;> ring

/-- The signed odd coordinates are the stored numerators, with the sign of the raw mode, over
`2 ^ 98`. -/
theorem oddCoeff_eq (k : Fin 1260) (a : Fin 25) :
    oddCoeff k a = (((if (oddRadialMode k).kind = .azimuthal then -1 else 1) *
      signedSlot 96 a (slot (96 * 25) k oddVecLit) : ℤ) : ℝ) / 2 ^ 98 := by
  have hv := (value_eq_of_storedRowCheck (oddVecLit_check k) a.isLt).1
  have hk := (oddRadialMode_spec k).1
  have hc : oddEigenTable.coeff k a =
      ((Data.value Data.BallEigenpairs.oddVectors k a : ℚ) : ℝ) := rfl
  have hs : oddEigenTable.sign k = if (oddMode k).kind = .azimuthal then -1 else 1 := rfl
  rw [oddCoeff, hc, hv, hs, hk]
  split_ifs <;> push_cast <;> ring

/-- **The even numerators of the kernel are within `2 ^ (-97)` of the coordinates**: one bit of
the stored numerator is rounded away. -/
theorem abs_evenPsiNum_sub_le (k : ℕ) (hk : k < 1257) (a : Fin 18) :
    |(evenPsiNum k a : ℝ) / 2 ^ 96 - evenCoeff ⟨k, hk⟩ a| ≤ 1 / 2 ^ 97 := by
  rw [evenCoeff_eq ⟨k, hk⟩ a]
  have h := abs_zShift_div_sub_le (g := 1) (by norm_num) 96
    ((if (evenRadialMode k).kind = .azimuthal then -1 else 1) *
      signedSlot 99 a (slot (99 * 18) k evenVecLit))
  -- One rewrite serves both exponents: `rw` finds `96 + 1` too, the same literal as `1 + 96`.
  rw [show (1 + 96 : ℕ) = 97 from rfl] at h
  unfold evenPsiNum
  exact h

/-- **The odd numerators of the kernel are within `2 ^ (-97)` of the coordinates**: two bits of
the stored numerator are rounded away. -/
theorem abs_oddPsiNum_sub_le (k : ℕ) (hk : k < 1260) (a : Fin 25) :
    |(oddPsiNum k a : ℝ) / 2 ^ 96 - oddCoeff ⟨k, hk⟩ a| ≤ 1 / 2 ^ 97 := by
  rw [oddCoeff_eq ⟨k, hk⟩ a]
  have h := abs_zShift_div_sub_le (g := 2) (by norm_num) 96
    ((if (oddRadialMode k).kind = .azimuthal then -1 else 1) *
      signedSlot 96 a (slot (96 * 25) k oddVecLit))
  rw [show (2 + 96 : ℕ) = 98 from rfl, show (96 + 1 : ℕ) = 97 from rfl] at h
  unfold oddPsiNum
  exact h

/-! ### The retained eigenfunctions as functions -/

/-- The smooth function of the retained even eigenfunction `ψ̄_j^U`: the combination
`∑_p σ_p V[p, j] ψ_p` of the even Bessel fields with the signed coordinates of `eig.mat`. -/
def evenPsiFun (j : Fin 18) (x : ℝ^3) : ℝ^3 :=
  ∑ p, evenCoeff p j • evenBasisFunction p (evenRoot p) x

/-- The smooth function of the retained odd eigenfunction `ψ̄_j^v`: the combination
`∑_p σ_p V[p, j] ψ_p` of the odd Bessel fields, `e_z` first. -/
def oddPsiFun (j : Fin 25) (x : ℝ^3) : ℝ^3 :=
  ∑ p, oddCoeff p j • oddBasisFunction p (oddRoot p) x

/-- **The retained even eigenfunction is its smooth function almost everywhere on the ball.**
The function `psiEven j` is a representative of an `L²` class; on `B(0, 32)` it agrees almost
everywhere with the combination `evenPsiFun j` of the Bessel fields. -/
theorem psiEven_ae (j : Fin 18) :
    psiEven j =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) 32)] evenPsiFun j := by
  have hφ : ∀ p : Fin 1257, (sectorValue 32 false (evenBasisField p) : ℝ^3 → ℝ^3)
      =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) 32)] evenBasisFunction p (evenRoot p) := by
    intro p
    unfold evenBasisField
    exact sectorValue_smoothSectorField_ae _ _ _ _
  have h := evenEigenTable.sectorValue_mode_ae (fun p ↦ evenBasisFunction p (evenRoot p)) hφ j
  unfold psiEven
  -- The mode is a sum over 1257 basis fields. It becomes a variable before `h` is compared with
  -- the goal: the unfolded `psiEven` and `h` differ in implicit arguments, and with the mode in
  -- place the unifier evaluates the sum.
  generalize evenEigenTable.mode j = v at h ⊢
  exact h

/-- **The retained odd eigenfunction is its smooth function almost everywhere on the ball.** -/
theorem psiOdd_ae (j : Fin 25) :
    psiOdd j =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) 32)] oddPsiFun j := by
  have hφ : ∀ p : Fin 1260, (sectorValue 32 true (oddBasisField p) : ℝ^3 → ℝ^3)
      =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) 32)] oddBasisFunction p (oddRoot p) := by
    intro p
    unfold oddBasisField
    exact sectorValue_smoothSectorField_ae _ _ _ _
  have h := oddEigenTable.sectorValue_mode_ae (fun p ↦ oddBasisFunction p (oddRoot p)) hφ j
  unfold psiOdd
  -- As for the even sector: the mode becomes a variable before `h` is compared with the goal.
  generalize oddEigenTable.mode j = v at h ⊢
  exact h

/-- **The frame components of the retained even eigenfunction at a meridian point.** At the
point with radius `r ≠ 0`, polar angle `θ` and azimuth `0`, the smooth function of `ψ̄_j^U` has
the component `evenRows.frame evenCoeff j r θ I` in the direction `I` of the spherical frame. -/
theorem evenPsiFun_point (j : Fin 18) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    evenPsiFun j (point r θ 0) = ∑ I : Fin 3, evenRows.frame evenCoeff j r θ I • frame θ 0 I := by
  have h := sum_smul_besselBasis_point (R := 32) (by norm_num)
    (fun p : Fin 1257 ↦ (evenMode p).kind) (fun p ↦ (evenMode p).degree) evenRoot
    basisParameters_evenRoot (fun p ↦ evenCoeff p j) hr θ
  unfold evenPsiFun evenBasisFunction
  refine h.trans (Finset.sum_congr rfl fun I _ ↦ ?_)
  refine congrArg (fun c : ℝ ↦ c • frame θ 0 I) ?_
  unfold RowSector.frame
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  obtain ⟨hk, hd, -⟩ := evenRadialMode_spec p
  simp only [evenRows, hk, hd]

/-- **The frame components of the retained odd eigenfunction at a meridian point.** At the point
with radius `r ≠ 0`, polar angle `θ` and azimuth `0`, the smooth function of `ψ̄_j^v` has the
component `oddRows.frame oddCoeff j r θ I` in the direction `I` of the spherical frame. -/
theorem oddPsiFun_point (j : Fin 25) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    oddPsiFun j (point r θ 0) = ∑ I : Fin 3, oddRows.frame oddCoeff j r θ I • frame θ 0 I := by
  have h := sum_smul_besselBasis_point (R := 32) (by norm_num)
    (fun p : Fin 1260 ↦ (oddMode p).kind) (fun p ↦ (oddMode p).degree) oddRoot
    basisParameters_oddRoot (fun p ↦ oddCoeff p j) hr θ
  unfold oddPsiFun oddBasisFunction
  refine h.trans (Finset.sum_congr rfl fun I _ ↦ ?_)
  refine congrArg (fun c : ℝ ↦ c • frame θ 0 I) ?_
  unfold RowSector.frame
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  obtain ⟨hk, hd, -⟩ := oddRadialMode_spec p
  simp only [oddRows, hk, hd]

/-! ### The sector data and the error bounds -/

/-- **The even sector data of the certificate hold the even sector** for the November
numerators: the literal groups are the groups of the sector with their rows, and the kernel has
checked that every coefficient is at most `2 ^ 163`. -/
theorem evenPsiData_spec : evenRows.Data 64 20 evenPsiNum evenPsiData where
  groups := evenPsiGroupLits_eq
  stride := rfl
  spread := rfl
  fields_le := by norm_num [evenPsiData]
  cw_le := fun k hk _ ha ↦ abs_le_of_cwRowOk (evenPsiCw_check ⟨k, hk⟩) ha

/-- **The odd sector data of the certificate hold the odd sector** for the November
numerators. -/
theorem oddPsiData_spec : oddRows.Data 80 25 oddPsiNum oddPsiData where
  groups := oddPsiGroupLits_eq
  stride := rfl
  spread := rfl
  fields_le := by norm_num [oddPsiData]
  cw_le := fun k hk _ ha ↦ abs_le_of_cwRowOk (oddPsiCw_check ⟨k, hk⟩) ha

/-- **The inputs of the node kernel for the even November data.** For node rows below
`2 ^ (80 · 1257)`, entry rows `q` that pack coefficients `Qc` of `601` slots, and a moment row
`μ` of coefficients at most `2 ^ 49`, the even sector data of the certificate with these rows
are `NodeInputs` of level 8's node kernel. -/
theorem evenPsiNodeInputs {row0 row1 : ℕ} (h0 : row0 < 2 ^ (80 * 1257))
    (h1 : row1 < 2 ^ (80 * 1257)) {q : Six} {μ : ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}
    (hq : ∀ s, q.get s = zPack 128 601 (Qc s)) (hfit : ∀ s, ZFits 128 601 (Qc s))
    (hsupp : ∀ s x, 601 ≤ x → Qc s x = 0) (hμ : μ = zPack 128 1597 μc)
    (hμle : ∀ x, |μc x| ≤ 2 ^ 49) :
    NodeInputs evenPsiData 1257 q μ row0 row1 (evenRows.cwOf evenPsiNum 20 18) angA0Of angA1Of
      Qc μc :=
  evenRows_valid.nodeInputs_of evenPsiData_spec h0 h1 hq hfit hsupp hμ hμle

/-- **The inputs of the node kernel for the odd November data**, as for the even sector, with
`1260` modes and `25` fields. -/
theorem oddPsiNodeInputs {row0 row1 : ℕ} (h0 : row0 < 2 ^ (80 * 1260))
    (h1 : row1 < 2 ^ (80 * 1260)) {q : Six} {μ : ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}
    (hq : ∀ s, q.get s = zPack 128 601 (Qc s)) (hfit : ∀ s, ZFits 128 601 (Qc s))
    (hsupp : ∀ s x, 601 ≤ x → Qc s x = 0) (hμ : μ = zPack 128 1597 μc)
    (hμle : ∀ x, |μc x| ≤ 2 ^ 49) :
    NodeInputs oddPsiData 1260 q μ row0 row1 (oddRows.cwOf oddPsiNum 25 25) angA0Of angA1Of
      Qc μc :=
  oddRows_valid.nodeInputs_of oddPsiData_spec h0 h1 hq hfit hsupp hμ hμle

/-- The error bound of the rows of the even fields of the November data: `psiError` of the even
sector with the bounds `15.52`, `5555`, `78961541` of the three sums and the rounding `2 ^ (-97)`
of the numerators. -/
def evenRowError : ℝ := evenRows.psiError 1552 5555 78961541 (1 / 2 ^ 97)

/-- The error bound of the rows of the odd fields of the November data: `psiError` of the odd
sector with the bounds `2.85`, `1287`, `79892509` of the three sums and the rounding `2 ^ (-97)`
of the numerators. -/
def oddRowError : ℝ := oddRows.psiError 285 1287 79892509 (1 / 2 ^ 97)

/-- The error bound of the rows of the even fields is at most `1.2 · 10 ^ (-13)`. -/
theorem evenRowError_le : evenRowError ≤ 12 / 10 ^ 14 := by
  have h := nodeEta_le
  have hsum : (evenRows.groups.map (·.degree)).sum = 4656 := by
    change (evenGroupList.map (·.degree)).sum = 4656
    decide
  have hlen : evenRows.groups.length = 96 := by
    change evenGroupList.length = 96
    decide
  have h1 : (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * (1552 / 100) ≤
      ((7746 / 10000 : ℝ) / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * (1552 / 100) := by gcongr
  have h2 : (199 : ℝ) / 2 ^ 57 + (4656 + (4656 + 96) / 2 ^ 57) / 2 ^ 57 +
      (((7746 / 10000 : ℝ) / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * (1552 / 100) +
        (1 + 1 / 2 ^ 63) / 2 ^ 57 * 5555 +
        1 / 2 ^ 97 * ((1 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * 78961541)) ≤ 12 / 10 ^ 14 := by
    norm_num
  unfold evenRowError RowSector.psiError
  rw [hsum, hlen]
  push_cast
  linarith

/-- The error bound of the rows of the odd fields is at most `5 · 10 ^ (-14)`. -/
theorem oddRowError_le : oddRowError ≤ 5 / 10 ^ 14 := by
  have h := nodeEta_le
  have hsum : (oddRows.groups.map (·.degree)).sum = 4560 := by
    change (oddGroupList.map (·.degree)).sum = 4560
    decide
  have hlen : oddRows.groups.length = 95 := by
    change oddGroupList.length = 95
    decide
  have h1 : (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * (285 / 100) ≤
      ((7746 / 10000 : ℝ) / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * (285 / 100) := by gcongr
  have h2 : (199 : ℝ) / 2 ^ 57 + (4560 + (4560 + 95) / 2 ^ 57) / 2 ^ 57 +
      (((7746 / 10000 : ℝ) / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * (285 / 100) +
        (1 + 1 / 2 ^ 63) / 2 ^ 57 * 1287 +
        1 / 2 ^ 97 * ((1 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * 79892509)) ≤ 5 / 10 ^ 14 := by
    norm_num
  unfold oddRowError RowSector.psiError
  rw [hsum, hlen]
  push_cast
  linarith

/-! ### The rows of the kernel against the eigenfunctions -/

/-- The coefficients of the row of frame component `I` of the even field `a` at the node
`u / v`: `199` integers on the grid `2 ^ (-56)`, level 8's `psiModel` for the even sector data
of the November eigenvectors and the node rows of the even modes. -/
def evenPsiModel (u v a : ℕ) : Fin 3 → ℕ → ℤ :=
  psiModel evenPsiData (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
    (evenRadialValueAt 1 u v % 2 ^ (80 * 1257)) (evenRows.cwOf evenPsiNum 20 18) angA0Of
    angA1Of a

/-- The coefficients of the row of frame component `I` of the odd field `a` at the node
`u / v`. -/
def oddPsiModel (u v a : ℕ) : Fin 3 → ℕ → ℤ :=
  psiModel oddPsiData (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
    (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) (oddRows.cwOf oddPsiNum 25 25) angA0Of
    angA1Of a

/-- The node rows of the even sector are level 8's rows `evenRadialValueAt`. The equation is
between the two functions and is proved by unfolding the sector, so that a rewrite replaces one
by the other and the unifier never unfolds the rows themselves. -/
theorem evenRows_nodeRow : evenRows.nodeRow = evenRadialValueAt := by
  simp only [evenRows]

/-- The node rows of the odd sector are level 8's rows `oddRadialValueAt`. -/
theorem oddRows_nodeRow : oddRows.nodeRow = oddRadialValueAt := by
  simp only [oddRows]

/-- **The coefficients of the rows of the retained even eigenfunctions against the
eigenfunctions.** At a point `s = u / v` of `[0, 1]`, for every retained even eigenfunction
`a < 18`, every direction `I` of the spherical frame and every polar angle `θ`, the two-sided
sum of the coefficients `evenPsiModel u v a I` (cosines for `I = 0`, sines for `I = 1, 2`) is
within `evenRowError`, at most `1.2 · 10 ^ (-13)`, of `1 / √(2/π)` times the component `I` of
`ψ̄_a^U` at radius `32 s` and polar angle `θ`. For `u ≠ 0` the component is that of the smooth
function `evenPsiFun a` (`evenPsiFun_point`), which is `psiEven a` almost everywhere
(`psiEven_ae`). No guard of the kernel is needed for this half. -/
theorem abs_fieldTrig_evenPsi_sub_le {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (a : Fin 18)
    (I : Fin 3) (θ : ℝ) :
    |fieldTrig (evenPsiModel u v a) I θ -
      1 / √(2 / π) * evenRows.frame evenCoeff a (32 * u / v) θ I| ≤ evenRowError := by
  have h := evenRows_valid.abs_fieldTrig_sub_le evenPsiData_spec (C := evenCoeff)
    (δ := 1 / 2 ^ 97) (by positivity) abs_evenPsiNum_sub_le
    (fun b ↦ (sums_le_of_fieldSumsOk (evenPsiSums_check b)).1)
    (fun b ↦ (sums_le_of_fieldSumsOk (evenPsiSums_check b)).2)
    (sum_le_of_weightSumOk evenPsiWeight_check) hv huv a I θ
  rw [evenRows_nodeRow] at h
  exact h

/-- **The coefficients of the rows of the retained odd eigenfunctions against the
eigenfunctions**: as for the even sector, with `oddRowError`, at most `5 · 10 ^ (-14)`, the
`25` odd eigenfunctions and the `1260` odd modes. -/
theorem abs_fieldTrig_oddPsi_sub_le {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (a : Fin 25)
    (I : Fin 3) (θ : ℝ) :
    |fieldTrig (oddPsiModel u v a) I θ -
      1 / √(2 / π) * oddRows.frame oddCoeff a (32 * u / v) θ I| ≤ oddRowError := by
  have h := oddRows_valid.abs_fieldTrig_sub_le oddPsiData_spec (C := oddCoeff)
    (δ := 1 / 2 ^ 97) (by positivity) abs_oddPsiNum_sub_le
    (fun b ↦ (sums_le_of_fieldSumsOk (oddPsiSums_check b)).1)
    (fun b ↦ (sums_le_of_fieldSumsOk (oddPsiSums_check b)).2)
    (sum_le_of_weightSumOk oddPsiWeight_check) hv huv a I θ
  rw [oddRows_nodeRow] at h
  exact h

/-- **The row of a retained even eigenfunction is the packed row of its coefficients.** When the
guard of `gramPsiSums` passes at the node `u / v` for the even sector data of the November
eigenvectors, the row `fieldRow 20 a` of direction `I` that level 8's kernel computes is the
signed packing of the `199` coefficients `evenPsiModel u v a I` on the grid `2 ^ (-56)`. -/
theorem evenPsiRow_eq {u v : ℕ}
    (hg : (gramPsiSums evenPsiData (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
      (evenRadialValueAt 1 u v % 2 ^ (80 * 1257))).2 = true) (a : Fin 18) (I : Fin 3) :
    fieldRow 20 a (tri (gramPsiSums evenPsiData (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
        (evenRadialValueAt 1 u v % 2 ^ (80 * 1257))).1 I) =
      zPack 128 199 (evenPsiModel u v a I) :=
  evenRows_valid.fieldRow_eq evenPsiData_spec (Nat.mod_lt _ (by positivity))
    (Nat.mod_lt _ (by positivity)) hg a.isLt I

/-- **The row of a retained odd eigenfunction is the packed row of its coefficients**, when the
guard of `gramPsiSums` passes at the node `u / v` for the odd sector data. -/
theorem oddPsiRow_eq {u v : ℕ}
    (hg : (gramPsiSums oddPsiData (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
      (oddRadialValueAt 1 u v % 2 ^ (80 * 1260))).2 = true) (a : Fin 25) (I : Fin 3) :
    fieldRow 25 a (tri (gramPsiSums oddPsiData (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
        (oddRadialValueAt 1 u v % 2 ^ (80 * 1260))).1 I) =
      zPack 128 199 (oddPsiModel u v a I) :=
  oddRows_valid.fieldRow_eq oddPsiData_spec (Nat.mod_lt _ (by positivity))
    (Nat.mod_lt _ (by positivity)) hg a.isLt I

/-- **The rows of the retained even eigenfunctions at a node.** Let `s = u / v` be a point of
`[0, 1]` at which the guard of `gramPsiSums` passes for the even sector data of the November
eigenvectors. For every retained even eigenfunction `a < 18` and every direction `I` of the
spherical frame, the row `fieldRow 20 a` that level 8's kernel computes is the signed packing
of the `199` coefficients `evenPsiModel u v a I` on the grid `2 ^ (-56)`, and the two-sided
sum of these coefficients is within `evenRowError` of `1 / √(2/π)` times
`evenRows.frame evenCoeff a` at radius `32 s`, polar angle `θ` and component `I`, for every `θ`.
For `u ≠ 0` this is the component `I` of the smooth function `evenPsiFun a` of `ψ̄_a^U`
(`evenPsiFun_point`). -/
theorem evenPsiRow_spec {u v : ℕ} (hv : 0 < v) (huv : u ≤ v)
    (hg : (gramPsiSums evenPsiData (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
      (evenRadialValueAt 1 u v % 2 ^ (80 * 1257))).2 = true) (a : Fin 18) (I : Fin 3) :
    fieldRow 20 a (tri (gramPsiSums evenPsiData (evenRadialValueAt 0 u v % 2 ^ (80 * 1257))
        (evenRadialValueAt 1 u v % 2 ^ (80 * 1257))).1 I) =
      zPack 128 199 (evenPsiModel u v a I) ∧
    ∀ θ, |fieldTrig (evenPsiModel u v a) I θ -
      1 / √(2 / π) * evenRows.frame evenCoeff a (32 * u / v) θ I| ≤ evenRowError :=
  ⟨evenPsiRow_eq hg a I, fun θ ↦ abs_fieldTrig_evenPsi_sub_le hv huv a I θ⟩

/-- **The rows of the retained odd eigenfunctions at a node.** Let `s = u / v` be a point of
`[0, 1]` at which the guard of `gramPsiSums` passes for the odd sector data of the November
eigenvectors. For every retained odd eigenfunction `a < 25` and every direction `I` of the
spherical frame, the row `fieldRow 25 a` that level 8's kernel computes is the signed packing
of the `199` coefficients `oddPsiModel u v a I` on the grid `2 ^ (-56)`, and the two-sided sum
of these coefficients is within `oddRowError` of `1 / √(2/π)` times
`oddRows.frame oddCoeff a` at radius `32 s`, polar angle `θ` and component `I`, for every `θ`.
For `u ≠ 0` this is the component `I` of the smooth function `oddPsiFun a` of `ψ̄_a^v`
(`oddPsiFun_point`). -/
theorem oddPsiRow_spec {u v : ℕ} (hv : 0 < v) (huv : u ≤ v)
    (hg : (gramPsiSums oddPsiData (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
      (oddRadialValueAt 1 u v % 2 ^ (80 * 1260))).2 = true) (a : Fin 25) (I : Fin 3) :
    fieldRow 25 a (tri (gramPsiSums oddPsiData (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
        (oddRadialValueAt 1 u v % 2 ^ (80 * 1260))).1 I) =
      zPack 128 199 (oddPsiModel u v a I) ∧
    ∀ θ, |fieldTrig (oddPsiModel u v a) I θ -
      1 / √(2 / π) * oddRows.frame oddCoeff a (32 * u / v) θ I| ≤ oddRowError :=
  ⟨oddPsiRow_eq hg a I, fun θ ↦ abs_fieldTrig_oddPsi_sub_le hv huv a I θ⟩

end NavierStokes.Nonuniqueness.Exact.November
