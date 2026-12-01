/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.Assembly
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.RadialRows
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.AngularRows
public import NavierStokes.Nonuniqueness.Ball.QMatrix.BlockWeight
public import NavierStokes.Nonuniqueness.Ball.MassMatrix

/-!
# The node weights of a block for any expansion of the compensation matrix

## Motivation

At a quadrature node `x` the contribution of a frame pair `(i, j)` to an entry of the matrix
(6.6) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 63) is the product of two radial factors of
the modes and of the weight `h wₖ x² ∑ₙ Aₙ ∑ₘ qₘₙ ρₘ(π x / 64)`, where `Aₙ` are the angular
integrals of the pair. The kernel computes this weight from two packed rows. How far is the
computed weight from the real one, for the `Q` of any expansion and not only for the March
matrix of level 8?

## The idea

The computed weight is the rounded scalar product of the row of the angular values (grid
`2⁻⁵⁴`, each within `7` units of `2⁵⁴ Aₙ`) and the row of the radial combinations (grid `2⁻⁵⁴`,
each within `1/2` unit plus a small multiple of the coefficients of the true combination). The
error of a product of two approximate vectors is bounded by the errors of the factors times the
sizes of the other factor, and the sizes are bounded by the sum of the absolute coefficients of
`Q`, at most `12`. This gives `900` units of `2⁻⁴⁸`, as in level 8, whose argument uses nothing
about the March matrix beyond these two enclosures. Of the `900` units, `720` come from the size
`2⁶³` of a slot of an angular row. The angular integrals themselves are at most `100` for
degrees below `100`, by the Cauchy-Schwarz inequality, and with this bound the error is `311`
units.

## Main results

All for every expansion of size `300` by `150`, every table of radial combinations that
satisfies `RadialTable` and every block of degrees below `100` (scope: all); the angular rows
cover the four families.

* `Expansion.angularFixed`, `Expansion.angularRow_spec`: what the angular row `angularRowOf` of
  a frame pair certifies when it is not `0`; the row is level 8's packed row when the family of
  the entry is the March family `marchAngular`, and the general row otherwise.
* `Expansion.radialSum`, `Expansion.pairFactor`, `Expansion.radialFunction_eq_pairFactor`: the
  radial integrand of the pairing as `r² ∑ᵢⱼ Rᵢ R'ⱼ` times the factor of the frame pair.
* `RowsOf`, `RadialTable`, `radialTable_of_rows`: the two enclosures of a table of radial
  combinations, and that level 8's program gives them for the coefficient rows of an expansion.
* `weightAt_eq`, `abs_weightAt_sub_le`: with the angular rows `blockAngularRows` of a block that
  passes `blockAngularCheck`, the node weight is within `900 / 2 ^ 48` of the real weight.
* `abs_angularIntegral_le_hundred`, `abs_weightAt_sub_le_fine`: the angular integrals are at
  most `100`, and the node weight is within `311 / 2 ^ 48` of the real weight. Both are cases
  of `abs_weightAt_sub_le_of_angular`, for any bound of the angular integrals, which rests on
  `abs_cNode_sub_le_of_abs_le`.
* `NodeWeightBound`, `RadialTable.nodeWeightBound`, `RadialTable.nodeWeightBound_fine`: the two
  errors as one property of the expansion and the table, which the entry theorem takes as an
  argument.
* `sum_abs_weightReal_le`: the sum of the absolute node weights is read from the certificate.

## Relations

The programs `marchAngular`, `angularRowOf`, `blockAngularRows`, `blockAngularCheck` are defined
in `Pairing/Programs.lean`. `cNodeFast_eq`, `abs_cNode_sub_le`, `angularPairCheck_spec`,
`blockCert_weight` are level 8's
(`NavierStokes/Nonuniqueness/Ball/QMatrix/`). `abs_weightAt_sub_le` is level 8's theorem of
that name with the expansion as an argument, and `abs_cNode_sub_le_of_abs_le` is level 8's
`abs_cNode_sub_le` with the bound of the angular values as an argument. The Cauchy-Schwarz
bound is `Expansion.abs_angularIntegral_le_sqrt_mul_sqrt` (`Compensation/EntryIntegral.lean`)
with level 8's `massAngularIntegral_self`. `Pairing/Entry.lean` uses it for the entries of a
block.

## What stays open

Level 8's own statement for the March matrix is not derived from the one here: its table of
radial combinations is built from narrower coefficient rows.
-/

@[expose] public section

open Finset Real PDE.Fluid.Stokes.Ball CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Ball (ModeGroup fpCount fpI fpJ fpEntry fpEntry_eq fpWeight
  pairAt cNodeConst cNodeBias cNodeFast_eq abs_cNode_sub_le angularRowFast angularModeFixed
  angularModeRow angularPairCheck angularPairCheck_spec compensationSlot
  compensationAngularIntegral nodeR nodeWAt nodeW nodeW_le nodeW_nonneg gNodeRowWith gHighMask
  gHighMask_eq rhoType blockCert blockCert_weight blockWeightSum certWeight basisFrameRadial)

namespace NavierStokes.Nonuniqueness.Exact

/-! ### The angular row of a frame pair -/

/-- The functions of the March families are level 8's angular modes. -/
theorem marchAngular_mode (s : Fin 6) (n : ℕ) (θ : ℝ) :
    (marchAngular s).mode n θ = compensationAngularMode s n θ := by
  fin_cases s <;> simp [marchAngular, TrigFamily.mode, compensationAngularMode]

namespace Expansion

variable {M L : ℕ} (Q : Expansion M L)

/-- When the entry `(i, j)` of an expansion has the March family, its angular integrals are
level 8's. -/
theorem angularIntegral_eq_march {i j : Fin 3}
    (h : Q.angular (compensationSlot i j) = marchAngular (compensationSlot i j)) (k : ModeKind)
    (l : ℕ) (k' : ModeKind) (l' : ℕ) (n : ℕ) :
    Q.angularIntegral k l k' l' i j n = compensationAngularIntegral k l k' l' i j n := by
  rw [angularIntegral, compensationAngularIntegral, h]
  exact intervalIntegral.integral_congr fun θ _ ↦ by rw [marchAngular_mode]

/-- The value of the `n`-th angular integral of a frame pair on the grid `2 ^ (-54)`. -/
def angularFixed (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) (n : ℕ) : ℤ :=
  if Q.angular (compensationSlot i j) = marchAngular (compensationSlot i j) then
    angularModeFixed k l k' l' i j n
  else termFixed ((Q.angular (compensationSlot i j)).term n) k l k' l' i j

/-- **What an angular row certifies.** For degrees below `100`, an angular row that is not `0`
is the packed row of the values `angularFixed + 2 ^ 63`, reversed; each value is below `2 ^ 63`
in absolute value and within `7` of `2 ^ 54` times the angular integral of the expansion. -/
theorem angularRow_spec {k : ModeKind} {l : ℕ} {k' : ModeKind} {l' : ℕ} {i j : Fin 3}
    (hl : l < 100) (hl' : l' < 100) (h : angularRowOf Q.angular k l k' l' i j ≠ 0) :
    angularRowOf Q.angular k l k' l' i j = packSlots 136 150 (fun q ↦
        (Q.angularFixed k l k' l' i j (149 - q) + 2 ^ 63).toNat) ∧
      ∀ n < 150, |(Q.angularFixed k l k' l' i j n : ℝ)| < 2 ^ 63 ∧
        |(Q.angularFixed k l k' l' i j n : ℝ) - 2 ^ 54 * Q.angularIntegral k l k' l' i j n| ≤
          7 := by
  unfold angularRowOf angularFixed at *
  by_cases hm : Q.angular (compensationSlot i j) = marchAngular (compensationSlot i j)
  · simp only [hm, ↓reduceIte] at h ⊢
    have hb : Nat.beq (angularRowFast k l k' l' i j) 0 = false := by
      cases hb : Nat.beq (angularRowFast k l k' l' i j) 0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
    have hc : angularPairCheck k l k' l' i j = true := by
      unfold angularPairCheck
      rw [hb]
      rfl
    obtain ⟨hrow, hT⟩ := angularPairCheck_spec hl hl' hc
    refine ⟨hrow, fun n hn ↦ ?_⟩
    rw [Q.angularIntegral_eq_march hm]
    exact hT n hn
  · simp only [hm, ↓reduceIte] at h ⊢
    exact Ball.Pairing.familyRow_spec Q hl hl' h

/-! ### The radial integrand by frame pairs -/

/-- The radial combination `∑ₘ qₘₙ ρₘ(π r / (2 R₀))` of the entry `s` for the angular mode `n`
(`0` for `n ≥ L`). -/
noncomputable def radialSum (R₀ : ℝ) (s : Fin 6) (n : ℕ) (r : ℝ) : ℝ :=
  if h : n < L then
    ∑ m : Fin M, Q.coefficient s m ⟨n, h⟩ * (Q.radial s).mode m (π * r / (2 * R₀))
  else 0

/-- The factor `∑ₙ Aₙ ∑ₘ qₘₙ ρₘ(π r / (2 R₀))` of the frame pair `(i, j)` of two modes in the
radial integrand, with the angular integrals `Aₙ` of the pair. -/
noncomputable def pairFactor (R₀ : ℝ) (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ)
    (i j : Fin 3) (r : ℝ) : ℝ :=
  ∑ n ∈ range L, Q.angularIntegral k l k' l' i j n * Q.radialSum R₀ (compensationSlot i j) n r

/-- **The radial integrand by frame pairs**: `r² ∑ᵢⱼ Rᵢ(r) R'ⱼ(r) pairFactor(i, j; r)`. -/
theorem radialFunction_eq_pairFactor (R₀ : ℝ) (k : ModeKind) (l : ℕ) (α : ℝ) (k' : ModeKind)
    (l' : ℕ) (α' r : ℝ) :
    Q.radialFunction R₀ k l α k' l' α' r =
      r ^ 2 * ∑ i, ∑ j, basisFrameRadial R₀ k l α r i * basisFrameRadial R₀ k' l' α' r j *
        Q.pairFactor R₀ k l k' l' i j r := by
  unfold radialFunction pairFactor
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [sum_comm, ← Fin.sum_univ_eq_sum_range
    (fun n ↦ Q.angularIntegral k l k' l' i j n * Q.radialSum R₀ (compensationSlot i j) n r) L]
  refine sum_congr rfl fun n _ ↦ ?_
  simp only [radialSum, n.isLt, ↓reduceDIte, Fin.eta, mul_sum]
  exact sum_congr rfl fun m _ ↦ by ring

end Expansion

namespace Ball.Pairing

/-! ### Coefficient rows and radial combinations of an expansion -/

/-- The entry of level 8 whose radial family is `f`: `0` for `cos((2m+1) t)` and `2` for
`sin((2m+2) t)`, the two families that level 8 tabulates at its nodes. -/
def rhoSlot : TrigFamily → Fin 6
  | .sinEven => 2
  | _ => 0

/-- For the two tabulated families, the radial mode of level 8's entry is the function of the
family. -/
theorem compensationRadialMode_rhoSlot {f : TrigFamily} (hf : f = .cosOdd ∨ f = .sinEven)
    (m : ℕ) (t : ℝ) : compensationRadialMode (rhoSlot f) m t = f.mode m t := by
  rcases hf with rfl | rfl <;> simp [rhoSlot, compensationRadialMode, TrigFamily.mode]

/-- The lists `rows s` are the coefficient rows of the six entries of the expansion `Q`: every
coefficient is its numerator over `2 ^ 128`, and every radial family is one of the two that
level 8 tabulates at its nodes. -/
structure RowsOf (Q : Expansion 300 150) (rows : Fin 6 → List ℕ) : Prop where
  /-- Each list is a list of coefficient rows. -/
  fits : ∀ s, CoefficientRows (rows s)
  /-- Each coefficient is its numerator over `2 ^ 128`. -/
  coefficient : ∀ s (m : Fin 300) (n : Fin 150),
    Q.coefficient s m n = (numerator (rows s) m n : ℝ) / 2 ^ 128
  /-- Each radial family is `cos((2m+1) t)` or `sin((2m+2) t)`. -/
  radial : ∀ s, Q.radial s = .cosOdd ∨ Q.radial s = .sinEven

/-- A table `g` holds the radial combinations of the expansion `Q` at the `768` nodes: `g k s`
is a row of `150` slots of `136` bits, each below `2 ^ 64`, and the slots minus `2 ^ 63` are
`2 ^ 54 h wₖ x² ∑ₘ qₘₙ ρₘ(π x / 64)` up to a total error of `90` over the angular modes, with
total size at most `2 ^ 54 · 129 · 12`. -/
structure RadialTable (Q : Expansion 300 150) (g : ℕ → Fin 6 → ℕ) : Prop where
  /-- Every row fits `150` slots of `136` bits. -/
  lt : ∀ k < 768, ∀ s, g k s < 2 ^ (136 * 150)
  /-- Every slot is below `2 ^ 64`. -/
  slot_lt : ∀ k < 768, ∀ s, ∀ n < 150, slot 136 n (g k s) < 2 ^ 64
  /-- The errors of the slots of a row add up to at most `90`. -/
  sum_abs_sub_le : ∀ k < 768, ∀ s, ∑ n ∈ range 150,
    |((slot 136 n (g k s) : ℝ) - 2 ^ 63) - 2 ^ 54 * (nodeWAt k * Q.radialSum 32 s n (nodeR k))| ≤
      90
  /-- The real combinations of a row add up to at most `2 ^ 54 · 129 · 12` in absolute value. -/
  sum_abs_le : ∀ k < 768, ∀ s, ∑ n ∈ range 150,
    |(2 : ℝ) ^ 54 * (nodeWAt k * Q.radialSum 32 s n (nodeR k))| ≤ 2 ^ 54 * 129 * 12

/-- The radial combination of an expansion from the numerators of its rows. -/
theorem radialSum_eq_numerator {Q : Expansion 300 150} {rows : Fin 6 → List ℕ}
    (h : RowsOf Q rows) (s : Fin 6) {n : ℕ} (hn : n < 150) (r : ℝ) :
    Q.radialSum 32 s n r = ∑ m ∈ range 300, (numerator (rows s) m n : ℝ) / 2 ^ 128 *
      compensationRadialMode (rhoSlot (Q.radial s)) m (π * r / 64) := by
  unfold Expansion.radialSum
  simp only [hn, ↓reduceDIte]
  rw [← Fin.sum_univ_eq_sum_range (fun m ↦ (numerator (rows s) m n : ℝ) / 2 ^ 128 *
    compensationRadialMode (rhoSlot (Q.radial s)) m (π * r / 64)) 300]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [h.coefficient s m ⟨n, hn⟩, compensationRadialMode_rhoSlot (h.radial s),
    show π * r / (2 * 32) = π * r / 64 by ring]

set_option exponentiation.threshold 30000 in
/-- **Level 8's program gives a table of radial combinations.** If `g k s` is the row of level
8's program for the coefficient rows of the entry `s` of an expansion at node `k`, every slot is
below `2 ^ 64` and the absolute numerators of every entry add up to at most `12 · 2 ^ 128`, then
`g` is a table of radial combinations of the expansion. -/
theorem radialTable_of_rows {Q : Expansion 300 150} {rows : Fin 6 → List ℕ} {g : ℕ → Fin 6 → ℕ}
    (h : RowsOf Q rows)
    (hg : ∀ k < 768, ∀ s, g k s = gNodeRowWith (rows s) (rhoSlot (Q.radial s)) (k / 32) (k % 32))
    (hhigh : ∀ k < 768, ∀ s, Nat.land (g k s) gHighMask = 0)
    (hbudget : ∀ s, natSum 300 (rowAbsSum (rows s)) ≤ 12 * 2 ^ 128) : RadialTable Q g := by
  have hQ (s : Fin 6) := sum_abs_numerator_le (hbudget s)
  have hslot : ∀ k < 768, ∀ s, ∀ n < 150, slot 136 n (g k s) < 2 ^ 64 := fun k hk s n hn ↦ by
    have hh := hhigh k hk s
    rw [gHighMask_eq] at hh
    exact allSlots_lt_of_guardMask hh hn
  have hnode (k : ℕ) (hk : k < 768) (s : Fin 6) (n : ℕ) (hn : n < 150) :
      |((slot 136 n (g k s) : ℝ) - 2 ^ 63) -
          2 ^ 54 * (nodeWAt k * Q.radialSum 32 s n (nodeR k))| ≤
        1 / 2 + 310000 * ∑ m ∈ range 300, |(numerator (rows s) m n : ℝ)| / 2 ^ 146 := by
    have hp : k / 32 < 24 := by omega
    have hh := hhigh k hk s
    rw [hg k hk s] at hh ⊢
    have := abs_gNodeRowWith_sub_le (h.fits s) (rhoSlot (Q.radial s)) hp
      ⟨k % 32, Nat.mod_lt _ (by norm_num)⟩ hn hh
    rw [radialSum_eq_numerator h s hn]
    convert this using 2
    simp only [nodeWAt, nodeR]
    ring
  refine ⟨fun k hk s ↦ ?_, hslot, fun k hk s ↦ ?_, fun k hk s ↦ ?_⟩
  · rw [hg k hk s]
    unfold gNodeRowWith
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · calc ∑ n ∈ range 150, |((slot 136 n (g k s) : ℝ) - 2 ^ 63) -
          2 ^ 54 * (nodeWAt k * Q.radialSum 32 s n (nodeR k))|
        ≤ ∑ n ∈ range 150,
            (1 / 2 + 310000 * ∑ m ∈ range 300, |(numerator (rows s) m n : ℝ)| / 2 ^ 146) :=
          sum_le_sum fun n hn ↦ hnode k hk s n (mem_range.mp hn)
      _ = 75 + 310000 / 2 ^ 146 *
            ∑ m ∈ range 300, ∑ n ∈ range 150, |(numerator (rows s) m n : ℝ)| := by
          rw [sum_add_distrib, sum_comm]
          simp only [sum_const, card_range, nsmul_eq_mul, ← sum_div, ← mul_sum]
          ring
      _ ≤ 75 + 310000 / 2 ^ 146 * (12 * 2 ^ 128) := by
          have := hQ s
          push_cast at this
          gcongr
      _ ≤ 90 := by norm_num
  · have hp : k / 32 < 24 := by omega
    have hWk : nodeWAt k ≤ 129 := nodeW_le hp _
    have hW0 : 0 ≤ nodeWAt k := nodeW_nonneg _ _
    calc ∑ n ∈ range 150, |(2 : ℝ) ^ 54 * (nodeWAt k * Q.radialSum 32 s n (nodeR k))|
        ≤ ∑ n ∈ range 150,
            2 ^ 54 * (129 * ∑ m ∈ range 300, |(numerator (rows s) m n : ℝ)| / 2 ^ 128) := by
          refine sum_le_sum fun n hn ↦ ?_
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 54)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [abs_mul, abs_of_nonneg hW0, radialSum_eq_numerator h s (mem_range.mp hn)]
          refine mul_le_mul hWk ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ ?_))
            (abs_nonneg _) (by norm_num)
          rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]
          exact mul_le_of_le_one_right (by positivity) (abs_compensationRadialMode_le_one _ _ _)
      _ = 2 ^ 54 * 129 *
            ((∑ m ∈ range 300, ∑ n ∈ range 150, |(numerator (rows s) m n : ℝ)|) / 2 ^ 128) := by
          rw [sum_comm]
          simp only [mul_sum, sum_div]
          refine sum_congr rfl fun n _ ↦ sum_congr rfl fun m _ ↦ ?_
          ring
      _ ≤ 2 ^ 54 * 129 * ((12 * 2 ^ 128) / 2 ^ 128) := by
          have := hQ s
          push_cast at this
          gcongr
      _ = 2 ^ 54 * 129 * 12 := by field_simp

/-! ### The node weights of a block -/

/-- A frame slot pair of a block selects its angular row with the constant of the row. -/
theorem pairAt_blockAngularRows (fam : Fin 6 → TrigFamily) (G G' : ModeGroup) {j : ℕ}
    (hj : j < fpCount G.kind G'.kind) :
    pairAt (blockAngularRows fam G G') j =
      (angularRowOf fam G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
          (fpJ G.kind G'.kind j),
        cNodeConst (angularRowOf fam G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
          (fpJ G.kind G'.kind j))) := by
  obtain ⟨kA, lA, _, _⟩ := G
  obtain ⟨kB, lB, _, _⟩ := G'
  cases kA <;> cases kB <;> simp only [fpCount] at hj <;> interval_cases j <;> rfl

/-- A passing block check gives every angular row of the block as not `0`. -/
theorem angularRow_ne_zero_of_check {fam : Fin 6 → TrigFamily} {G G' : ModeGroup}
    (h : blockAngularCheck fam G G' = true) {j : ℕ} (hj : j < fpCount G.kind G'.kind) :
    angularRowOf fam G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
      (fpJ G.kind G'.kind j) ≠ 0 := by
  have := natAll_spec h hj
  intro h0
  rw [h0] at this
  exact absurd this (by decide)

variable {Q : Expansion 300 150} {g : ℕ → Fin 6 → ℕ}

/-- **The node weight as a rounded scalar product.** The node weight of frame slot pair `j` of
a block at node `k`, computed from the table `g` and the angular rows of the expansion, is the
rounded sum `∑ₙ Tₙ (gₙ - 2 ^ 63) / 2 ^ 60` of the angular values `Tₙ` and the slots of the row
of radial combinations of the entry of the pair. -/
theorem weightAt_eq (hg : RadialTable Q g) {G G' : ModeGroup} {k j : ℕ} (hk : k < 768)
    (hj : j < fpCount G.kind G'.kind) (hl : G.degree < 100) (hl' : G'.degree < 100)
    (hc : angularRowOf Q.angular G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
      (fpJ G.kind G'.kind j) ≠ 0) :
    (weightAt g G G' (blockAngularRows Q.angular G G') k j : ℤ) - 2 ^ 140 =
      (∑ n ∈ range 150, Q.angularFixed G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
          (fpJ G.kind G'.kind j) n *
        ((slot 136 n (g k (fpEntry G.kind G'.kind j)) : ℤ) - 2 ^ 63) + 2 ^ 59) / 2 ^ 60 := by
  obtain ⟨hrow, hT⟩ := Q.angularRow_spec hl hl' hc
  set T := Q.angularFixed G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
    (fpJ G.kind G'.kind j) with hTdef
  set x := g k (fpEntry G.kind G'.kind j) with hx
  have hT63 : ∀ n < 150, |T n| < 2 ^ 63 := fun n hn ↦ by
    have := (hT n hn).1
    exact_mod_cast this
  have htf : ∀ q, (T (149 - q) + 2 ^ 63).toNat < 2 ^ 64 := fun q ↦ by
    have := hT63 (149 - q) (by omega)
    rw [abs_lt] at this
    omega
  have hxlt : x < 2 ^ (136 * 150) := hg.lt k hk _
  have hgf : ∀ q, slot 136 q x < 2 ^ 64 := fun q ↦ by
    rcases lt_or_ge q 150 with hq | hq
    · exact hg.slot_lt k hk _ q hq
    · rw [slot_eq_zero_of_lt hxlt hq]
      norm_num
  have hxpack : x = packSlots 136 150 fun q ↦ slot 136 q x := (packSlots_slot hxlt).symm
  unfold weightAt fpWeight
  rw [pairAt_blockAngularRows Q.angular G G' hj, hrow]
  dsimp only
  rw [← hx, hxpack, cNodeFast_eq htf hgf, add_sub_cancel_right]
  congr 2
  refine sum_congr rfl fun n hn ↦ ?_
  have hn' : n < 150 := mem_range.mp hn
  have hpos := hT63 n hn'
  rw [abs_lt] at hpos
  rw [show 149 - (149 - n) = n by omega, Int.toNat_of_nonneg (by omega), add_sub_cancel_right,
    ← hxpack]

/-- **Rounded products of two rows, for a bound of the angular integrals.** For angular values
`Tₙ` within `eT` of `2 ^ 54 Aₙ`, with `|2 ^ 54 Aₙ| ≤ τ`, the rounded sum
`⌊(∑ₙ Tₙ G'ₙ + 2 ^ 59) / 2 ^ 60⌋` lies within
`1/2 + (eT ∑ |G'ₙ| + τ ∑ |G'ₙ - 2 ^ 54 Gₙ|) / 2 ^ 60` of `2 ^ 48 ∑ₙ Aₙ Gₙ`. Level 8's
`abs_cNode_sub_le` is the case `τ = 2 ^ 63 + eT`, which the size of a slot gives; a bound of the
integrals themselves gives a smaller `τ`. -/
theorem abs_cNode_sub_le_of_abs_le {T Gp : ℕ → ℤ} {A Gt : ℕ → ℝ} {eT τ : ℝ}
    (hT : ∀ n < 150, |(T n : ℝ) - 2 ^ 54 * A n| ≤ eT)
    (hA : ∀ n < 150, |(2 : ℝ) ^ 54 * A n| ≤ τ) :
    |((((∑ n ∈ range 150, T n * Gp n + 2 ^ 59) / 2 ^ 60 : ℤ)) : ℝ) -
        2 ^ 48 * ∑ n ∈ range 150, A n * Gt n| ≤
      1 / 2 + (eT * ∑ n ∈ range 150, |(Gp n : ℝ)| +
        τ * ∑ n ∈ range 150, |(Gp n : ℝ) - 2 ^ 54 * Gt n|) / 2 ^ 60 := by
  set X := ∑ n ∈ range 150, T n * Gp n with hX
  have hround : |((((X + 2 ^ 59) / 2 ^ 60 : ℤ)) : ℝ) - X / 2 ^ 60| ≤ 1 / 2 := by
    have h := abs_roundShift_sub_le 60 (by norm_num) X
    have e : roundShift 60 X = (X + 2 ^ 59) / 2 ^ 60 := by
      rw [roundShift]
      norm_num
    rwa [e] at h
  have hdiff : (X : ℝ) / 2 ^ 60 - 2 ^ 48 * ∑ n ∈ range 150, A n * Gt n =
      (∑ n ∈ range 150, (((T n : ℝ) - 2 ^ 54 * A n) * Gp n +
        2 ^ 54 * A n * ((Gp n : ℝ) - 2 ^ 54 * Gt n))) / 2 ^ 60 := by
    rw [hX]
    push_cast
    rw [mul_sum, sum_div, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    ring
  have hsum : |∑ n ∈ range 150, (((T n : ℝ) - 2 ^ 54 * A n) * Gp n +
        2 ^ 54 * A n * ((Gp n : ℝ) - 2 ^ 54 * Gt n))| ≤
      eT * ∑ n ∈ range 150, |(Gp n : ℝ)| +
        τ * ∑ n ∈ range 150, |(Gp n : ℝ) - 2 ^ 54 * Gt n| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun n hn ↦ ?_
    have hn' := mem_range.mp hn
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hT n hn') (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hA n hn') (abs_nonneg _)
  calc |((((X + 2 ^ 59) / 2 ^ 60 : ℤ)) : ℝ) - 2 ^ 48 * ∑ n ∈ range 150, A n * Gt n|
      = |(((((X + 2 ^ 59) / 2 ^ 60 : ℤ)) : ℝ) - X / 2 ^ 60) +
          ((X : ℝ) / 2 ^ 60 - 2 ^ 48 * ∑ n ∈ range 150, A n * Gt n)| := by ring_nf
    _ ≤ 1 / 2 + (eT * ∑ n ∈ range 150, |(Gp n : ℝ)| +
        τ * ∑ n ∈ range 150, |(Gp n : ℝ) - 2 ^ 54 * Gt n|) / 2 ^ 60 := by
      refine (abs_add_le _ _).trans (add_le_add hround ?_)
      rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60)]
      exact div_le_div_of_nonneg_right hsum (by positivity)

/-- **The angular integrals of two modes of degrees below `100` are at most `100`.** By the
Cauchy-Schwarz inequality an angular integral is at most the product of the norms of the two
angular functions in `L²(sin θ dθ)`, whose squares are `2 / (2l + 1)` and `2l (l + 1) / (2l + 1)`,
both at most `100` for `l < 100`. The slots of a checked row only give `513`. -/
theorem abs_angularIntegral_le_hundred (k : ModeKind) {l : ℕ} (k' : ModeKind) {l' : ℕ}
    (hl : l < 100) (hl' : l' < 100) (i j : Fin 3) (n : ℕ) :
    |Q.angularIntegral k l k' l' i j n| ≤ 100 := by
  have hm : ∀ (k : ModeKind) (l : ℕ) (i : Fin 3), l < 100 →
      NavierStokes.Nonuniqueness.Ball.massAngularIntegral k l k l i ≤ 100 := by
    intro k l i hl
    have h99 : (l : ℝ) ≤ 99 := by exact_mod_cast Nat.le_of_lt_succ hl
    have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hd : (0 : ℝ) < 2 * (l : ℝ) + 1 := by positivity
    have h1 : 2 / (2 * (l : ℝ) + 1) ≤ 100 := by
      rw [div_le_iff₀ hd]
      linarith
    have h2 : 2 * (l : ℝ) * (l + 1) / (2 * l + 1) ≤ 100 := by
      rw [div_le_iff₀ hd]
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr h99)]
    rw [NavierStokes.Nonuniqueness.Ball.massAngularIntegral_self]
    have h3 : (0 : ℝ) ≤ 100 := by norm_num
    cases k <;> fin_cases i <;> first | exact h1 | exact h2 | exact h3
  calc |Q.angularIntegral k l k' l' i j n|
      ≤ √(NavierStokes.Nonuniqueness.Ball.massAngularIntegral k l k l i) *
          √(NavierStokes.Nonuniqueness.Ball.massAngularIntegral k' l' k' l' j) :=
        Q.abs_angularIntegral_le_sqrt_mul_sqrt k l k' l' i j n
    _ ≤ √100 * √100 := mul_le_mul (Real.sqrt_le_sqrt (hm k l i hl))
        (Real.sqrt_le_sqrt (hm k' l' j hl')) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = 100 := Real.mul_self_sqrt (by norm_num)

/-- **The node weights of a block, for a bound of the angular integrals.** For a table of radial
combinations of the expansion `Q` and a checked angular row, let `τ` bound `2 ^ 54` times the
angular integrals of the frame slot pair `j` of a block. Then the node weight of the pair at
node `k` lies within `(1/2 + (7 (2 ^ 54 · 129 · 12 + 90) + 90 τ) / 2 ^ 60) / 2 ^ 48` of
`h wₖ x² pairFactor`, the real weight of the pair at the node. The three terms are the rounding
of the product, the error `7` of an angular value times the size of the radial row, and the
error `90` of the radial row times the size of the angular values. -/
theorem abs_weightAt_sub_le_of_angular (hg : RadialTable Q g) {G G' : ModeGroup} {k j : ℕ}
    (hk : k < 768) (hj : j < fpCount G.kind G'.kind) (hl : G.degree < 100)
    (hl' : G'.degree < 100)
    (hc : angularRowOf Q.angular G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
      (fpJ G.kind G'.kind j) ≠ 0) {τ : ℝ}
    (hτ : ∀ n < 150, |(2 : ℝ) ^ 54 * Q.angularIntegral G.kind G.degree G'.kind G'.degree
      (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j) n| ≤ τ) :
    |((weightAt g G G' (blockAngularRows Q.angular G G') k j : ℝ) - 2 ^ 140) / 2 ^ 48 - nodeWAt k *
        Q.pairFactor 32 G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
          (fpJ G.kind G'.kind j) (nodeR k)| ≤
      (1 / 2 + (7 * (2 ^ 54 * 129 * 12 + 90) + τ * 90) / 2 ^ 60) / 2 ^ 48 := by
  set s := fpEntry G.kind G'.kind j with hs
  have hse : compensationSlot (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j) = s :=
    (fpEntry_eq hj).symm
  obtain ⟨-, hT⟩ := Q.angularRow_spec hl hl' hc
  have hw := weightAt_eq hg hk hj hl hl' hc
  set T := Q.angularFixed G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
    (fpJ G.kind G'.kind j)
  set A := Q.angularIntegral G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
    (fpJ G.kind G'.kind j)
  set Gp : ℕ → ℤ := fun n ↦ (slot 136 n (g k s) : ℤ) - 2 ^ 63
  set Gt : ℕ → ℝ := fun n ↦ nodeWAt k * Q.radialSum 32 s n (nodeR k)
  have hc' := abs_cNode_sub_le_of_abs_le (T := T) (Gp := Gp) (A := A) (Gt := Gt) (eT := 7)
    (τ := τ) (fun n hn ↦ (hT n hn).2) hτ
  have hτ0 : 0 ≤ τ := (abs_nonneg _).trans (hτ 0 (by norm_num))
  have hGsum : ∑ n ∈ range 150, |(Gp n : ℝ) - 2 ^ 54 * Gt n| ≤ 90 := by
    have := hg.sum_abs_sub_le k hk s
    simp only [Gp, Gt, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
    exact this
  have hGt : ∑ n ∈ range 150, |(2 : ℝ) ^ 54 * Gt n| ≤ 2 ^ 54 * 129 * 12 := hg.sum_abs_le k hk s
  have hGp : ∑ n ∈ range 150, |(Gp n : ℝ)| ≤ 2 ^ 54 * 129 * 12 + 90 := by
    calc ∑ n ∈ range 150, |(Gp n : ℝ)|
        ≤ ∑ n ∈ range 150, (|(2 : ℝ) ^ 54 * Gt n| + |(Gp n : ℝ) - 2 ^ 54 * Gt n|) :=
          sum_le_sum fun n _ ↦ by
            calc |(Gp n : ℝ)| = |2 ^ 54 * Gt n + ((Gp n : ℝ) - 2 ^ 54 * Gt n)| := by ring_nf
              _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add hGt hGsum
  have hw' : ((weightAt g G G' (blockAngularRows Q.angular G G') k j : ℝ) - 2 ^ 140) =
      ((((∑ n ∈ range 150, T n * Gp n + 2 ^ 59) / 2 ^ 60 : ℤ)) : ℝ) := by
    rw [← hw, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  have hsplit : nodeWAt k * Q.pairFactor 32 G.kind G.degree G'.kind G'.degree
      (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j) (nodeR k) = ∑ n ∈ range 150, A n * Gt n := by
    unfold Expansion.pairFactor
    rw [mul_sum, hse]
    refine sum_congr rfl fun n _ ↦ ?_
    simp only [Gt]
    ring
  rw [hw', hsplit]
  have e : ((((∑ n ∈ range 150, T n * Gp n + 2 ^ 59) / 2 ^ 60 : ℤ)) : ℝ) / 2 ^ 48 -
      ∑ n ∈ range 150, A n * Gt n = (((((∑ n ∈ range 150, T n * Gp n + 2 ^ 59) / 2 ^ 60 : ℤ)) : ℝ) -
        2 ^ 48 * ∑ n ∈ range 150, A n * Gt n) / 2 ^ 48 := by ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
  refine div_le_div_of_nonneg_right (hc'.trans ?_) (by positivity)
  have h7 : (7 : ℝ) * ∑ n ∈ range 150, |(Gp n : ℝ)| ≤ 7 * (2 ^ 54 * 129 * 12 + 90) := by gcongr
  have h8 : τ * ∑ n ∈ range 150, |(Gp n : ℝ) - 2 ^ 54 * Gt n| ≤ τ * 90 :=
    mul_le_mul_of_nonneg_left hGsum hτ0
  have h60 : (0 : ℝ) < 2 ^ 60 := by positivity
  have := div_le_div_of_nonneg_right (add_le_add h7 h8) h60.le
  linarith

/-- **The node weights of a block.** For a table of radial combinations of the expansion `Q`
and a checked angular row, the node weight of frame slot pair `j` of a block at node `k` lies
within `900 / 2 ^ 48` of `h wₖ x² pairFactor`, the real weight of the pair at the node. This is
level 8's `abs_weightAt_sub_le` for any expansion: the case of `abs_weightAt_sub_le_of_angular`
in which the angular values are bounded by the size `2 ^ 63` of their slots. -/
theorem abs_weightAt_sub_le (hg : RadialTable Q g) {G G' : ModeGroup} {k j : ℕ} (hk : k < 768)
    (hj : j < fpCount G.kind G'.kind) (hl : G.degree < 100) (hl' : G'.degree < 100)
    (hc : angularRowOf Q.angular G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
      (fpJ G.kind G'.kind j) ≠ 0) :
    |((weightAt g G G' (blockAngularRows Q.angular G G') k j : ℝ) - 2 ^ 140) / 2 ^ 48 - nodeWAt k *
        Q.pairFactor 32 G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
          (fpJ G.kind G'.kind j) (nodeR k)| ≤ 900 / 2 ^ 48 := by
  obtain ⟨-, hT⟩ := Q.angularRow_spec hl hl' hc
  refine (abs_weightAt_sub_le_of_angular hg hk hj hl hl' hc (τ := 2 ^ 63 + 7)
    fun n hn ↦ ?_).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have h1 := (hT n hn).2
  have h2 := (hT n hn).1.le
  calc |(2 : ℝ) ^ 54 * Q.angularIntegral G.kind G.degree G'.kind G'.degree
        (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j) n|
      = |(Q.angularFixed G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
          (fpJ G.kind G'.kind j) n : ℝ) -
        ((Q.angularFixed G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
          (fpJ G.kind G'.kind j) n : ℝ) - 2 ^ 54 * Q.angularIntegral G.kind G.degree G'.kind
            G'.degree (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j) n)| := by ring_nf
    _ ≤ _ := (abs_sub _ _).trans (add_le_add h2 h1)

/-- **The node weights of a block, with the bound `100` of the angular integrals.** Under the
hypotheses of `abs_weightAt_sub_le` the node weight lies within `311 / 2 ^ 48` of the real
weight. The term of the angular values is `90 · 100 · 2 ^ 54 / 2 ^ 60`, about `141`, in place
of `720`. -/
theorem abs_weightAt_sub_le_fine (hg : RadialTable Q g) {G G' : ModeGroup} {k j : ℕ}
    (hk : k < 768) (hj : j < fpCount G.kind G'.kind) (hl : G.degree < 100)
    (hl' : G'.degree < 100)
    (hc : angularRowOf Q.angular G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
      (fpJ G.kind G'.kind j) ≠ 0) :
    |((weightAt g G G' (blockAngularRows Q.angular G G') k j : ℝ) - 2 ^ 140) / 2 ^ 48 - nodeWAt k *
        Q.pairFactor 32 G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
          (fpJ G.kind G'.kind j) (nodeR k)| ≤ 311 / 2 ^ 48 := by
  refine (abs_weightAt_sub_le_of_angular hg hk hj hl hl' hc (τ := 2 ^ 54 * 100)
    fun n _ ↦ ?_).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 54)]
  exact mul_le_mul_of_nonneg_left (abs_angularIntegral_le_hundred (Q := Q) _ _ hl hl' _ _ n)
    (by positivity)

/-- `η` bounds the error of every node weight of the expansion `Q` and the table `g`: for every
block of degrees below `100`, every node `k` and every frame slot pair `j` whose angular row is
not `0`, the node weight is within `η` of the real weight. -/
def NodeWeightBound (Q : Expansion 300 150) (g : ℕ → Fin 6 → ℕ) (η : ℝ) : Prop :=
  ∀ ⦃G G' : ModeGroup⦄ ⦃k j : ℕ⦄, k < 768 → j < fpCount G.kind G'.kind → G.degree < 100 →
    G'.degree < 100 →
    angularRowOf Q.angular G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
      (fpJ G.kind G'.kind j) ≠ 0 →
    |((weightAt g G G' (blockAngularRows Q.angular G G') k j : ℝ) - 2 ^ 140) / 2 ^ 48 -
      nodeWAt k * Q.pairFactor 32 G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
        (fpJ G.kind G'.kind j) (nodeR k)| ≤ η

/-- A table of radial combinations has the node weight error `900 / 2 ^ 48`. -/
theorem RadialTable.nodeWeightBound (hg : RadialTable Q g) :
    NodeWeightBound Q g (900 / 2 ^ 48) :=
  fun _ _ _ _ hk hj hl hl' hc ↦ abs_weightAt_sub_le hg hk hj hl hl' hc

/-- A table of radial combinations has the node weight error `311 / 2 ^ 48`, by the bound `100`
of the angular integrals. -/
theorem RadialTable.nodeWeightBound_fine (hg : RadialTable Q g) :
    NodeWeightBound Q g (311 / 2 ^ 48) :=
  fun _ _ _ _ hk hj hl hl' hc ↦ abs_weightAt_sub_le_fine hg hk hj hl hl' hc

/-- The node weight of frame slot pair `j` of a block at node `k`, as a real number. -/
noncomputable def weightReal (g : ℕ → Fin 6 → ℕ) (G G' : ModeGroup) (t : List (ℕ × ℕ))
    (k j : ℕ) : ℝ :=
  ((weightAt g G G' t k j : ℝ) - 2 ^ 140) / 2 ^ 48

/-- **Weight sums.** For a block certificate that is not `0`, the absolute node weights add up
to at most the weight stored in the certificate over `2 ^ 48`. -/
theorem sum_abs_weightReal_le {S d : ℕ} {nodeRow : ℕ → ℕ → ℕ → ℕ} {G G' : ModeGroup}
    {t : List (ℕ × ℕ)} (g : ℕ → Fin 6 → ℕ) (hr : G.size + 1 < S) (hs : G'.size + 1 < S)
    (h : blockCert S G.size G'.size d (blockAccOf g S nodeRow G G' t) ≠ 0) :
    ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind), |weightReal g G G' t k j| ≤
      (certWeight (blockCert S G.size G'.size d (blockAccOf g S nodeRow G G' t)) : ℝ) /
        2 ^ 48 := by
  rw [blockCert_weight h, blockAccOf_eq g nodeRow G G' t hr.le hs]
  set w := weightAt g G G' t
  have hq : G.size + S * G'.size < S * (G'.size + 1) := by rw [Nat.mul_succ]; omega
  have h1 := le_shiftRight_packSlots (w := 210) (accPos w S nodeRow G G') hq
  have h2 := le_shiftRight_packSlots (w := 210) (accNeg w S nodeRow G G') hq
  rw [accPos_corner hr] at h1
  rw [accNeg_corner hr] at h2
  have hW : ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind),
      ((w k j - 2 ^ 140) + (2 ^ 140 - w k j)) ≤
      blockWeightSum S G.size G'.size (packSlots 210 (S * (G'.size + 1)) (accPos w S nodeRow G G'),
        packSlots 210 (S * (G'.size + 1)) (accNeg w S nodeRow G G')) := by
    unfold blockWeightSum
    simp only [Nat.add_eq, sum_add_distrib]
    exact Nat.add_le_add h1 h2
  have hW' : ((∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind),
      ((w k j - 2 ^ 140) + (2 ^ 140 - w k j)) : ℕ) : ℝ) ≤
      (blockWeightSum S G.size G'.size (packSlots 210 (S * (G'.size + 1))
        (accPos w S nodeRow G G'), packSlots 210 (S * (G'.size + 1))
          (accNeg w S nodeRow G G')) : ℝ) := by exact_mod_cast hW
  refine le_trans ?_ (div_le_div_of_nonneg_right hW' (by positivity))
  rw [Nat.cast_sum, sum_div]
  refine sum_le_sum fun k _ ↦ ?_
  rw [Nat.cast_sum, sum_div]
  refine sum_le_sum fun j _ ↦ le_of_eq ?_
  unfold weightReal
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
  congr 1
  change |(w k j : ℝ) - 2 ^ 140| = _
  rcases le_total (2 ^ 140) (w k j) with hw | hw
  · rw [Nat.sub_eq_zero_of_le hw, add_zero, Nat.cast_sub hw, abs_of_nonneg (by
      have : ((2 ^ 140 : ℕ) : ℝ) ≤ (w k j : ℝ) := by exact_mod_cast hw
      push_cast at this ⊢
      linarith)]
    push_cast
    ring
  · rw [Nat.sub_eq_zero_of_le hw, zero_add, Nat.cast_sub hw, abs_of_nonpos (by
      have : (w k j : ℝ) ≤ ((2 ^ 140 : ℕ) : ℝ) := by exact_mod_cast hw
      push_cast at this ⊢
      linarith)]
    push_cast
    ring

end Ball.Pairing

end NavierStokes.Nonuniqueness.Exact
