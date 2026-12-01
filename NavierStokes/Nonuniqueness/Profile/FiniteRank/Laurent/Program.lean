/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.Coefficients
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionFactors
public import CAS.Numerics.LaurentGram
public import CAS.Numerics.PackedSpreadSteps

/-!
# The interaction rows of a family of decaying fields in exponential coefficients

`LaurentKernel` holds the packed inputs of one `β` row of the interaction rule for `F` fields:
the stored words of the `β` mesh, the data of all fields side by side (radial, polar stencil,
swirl), the rounded Laurent rows of the six cosine kinds grouped by data array and `β` kind, the
moment row of the sine rule, and the widths and offsets. At the `β` node `a`:

* `stageOne` sums the data over the radial modes with the `β` words, for all fields at once;
* `stageTwo` applies the Laurent rows of a group to the window of one field;
* `block` rounds one block of `stageTwo` to the scale `2^p`: the cosine part of one velocity
  factor of one field (`cosPart`), which `toOffset` moves to the offset `c`;
* `gramRow` is the field sum of the products of two cosine parts, an exact Laurent row on the
  window `2T`, moved to the offset `cG` and spread to the width `Wp`;
* `cosMul` multiplies a Laurent row by `2 cos θ`, `widen` moves it to a larger window, and
  `pairing` is the moment form of two rows on the window `Tp`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open CAS.Numerics

/-- The packed inputs and widths of the Laurent interaction rows. -/
structure LaurentKernel where
  /-- The `β` mesh `j π / (2N)`. -/
  N : ℕ
  /-- The literal of the stored words of the `β` mesh. -/
  lit : ℕ
  /-- The number of fields. -/
  F : ℕ
  /-- The number of radial modes. -/
  M : ℕ
  /-- The number of angular columns. -/
  L : ℕ
  /-- The window of the cosine parts. -/
  T : ℕ
  /-- The window of the pairings. -/
  Tp : ℕ
  /-- The slot width of the data and of the first stage. -/
  w₁ : ℕ
  /-- The slot width of the second stage and of the cosine parts. -/
  W : ℕ
  /-- The slot width of the pairings. -/
  Wp : ℕ
  /-- The shift of the first-stage slots before the second stage. -/
  r₁ : ℕ
  /-- The shift of the second stage. -/
  r₂ : ℕ
  /-- The offset of the cosine parts. -/
  c : ℕ
  /-- The offset of the Gram rows. -/
  cG : ℕ
  /-- The offset of the applied rows. -/
  d : ℕ
  /-- The central moment. -/
  c0 : ℕ
  /-- The concatenated data rows `data A m` (`A`: `0` radial, `1` polar stencil, `2` swirl). -/
  data : ℕ → ℕ → ℕ
  /-- The grouped Laurent rows `lam g l`. -/
  lam : ℕ → ℕ → ℕ
  /-- The negated off-central moments in `2 qp - 1` slots of width `Wp`, `qp = 2 Tp + 1`. -/
  moment : ℕ

/-- The number of kinds of the group `g`. -/
def groupSize (g : ℕ) : ℕ := if g = 0 ∨ g = 1 ∨ g = 2 then 2 else 1

namespace LaurentKernel

variable (K : LaurentKernel)

/-- The number of slots of a cosine part. -/
def q : ℕ := 2 * K.T + 1

/-- The number of slots of a Gram row. -/
def qG : ℕ := 4 * K.T + 1

/-- The number of slots of a pairing row. -/
def qp : ℕ := 2 * K.Tp + 1

/-- The number of radial rows of the data array `A`: one more for the polar stencil. -/
def nrows (A : ℕ) : ℕ := if A = 1 then K.M + 1 else K.M

/-- The first stage at the node `a` for the array `A` and the `β` kind `βk`, all fields side by
side. -/
def stageOne (a A : ℕ) (βk : Bool) : ℕ :=
  packedRowCombination K.w₁ (K.F * K.L) (K.nrows A) (betaOffset βk K.M)
    (betaCoef βk K.N K.M K.lit a) (K.data A)

/-- The window of the field `j` in a first-stage vector. -/
def fieldWindow (S j : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight S (K.w₁ * K.L * j)) (slotMask (K.w₁ * K.L))

/-- The second stage of the group `g` on the first-stage window `H` of one field. -/
def stageTwo (H g : ℕ) : ℕ :=
  packedRowCombination K.W (K.q * groupSize g) K.L (Nat.shiftRight (slotBias K.w₁) K.r₁)
    (fun l ↦ Nat.shiftRight (slot K.w₁ l H) K.r₁) (K.lam g)

/-- The block `t` of a second-stage row, shifted down by `r₂` and back at the bias of `W`. -/
def roundBlock (P t : ℕ) : ℕ :=
  Nat.add (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight P (K.W * K.q * t))
      (slotMask (K.W * K.q))) K.r₂) (constSlots K.W K.q (2 ^ (K.W - K.r₂) - 1)))
    (constSlots K.W K.q (slotBias K.W - 2 ^ (K.W - 1 - K.r₂)))

/-- A biased row moved to the offset `c`. -/
def toOffset (x : ℕ) : ℕ := Nat.sub x (constSlots K.W K.q (slotBias K.W - K.c))

/-- The rounded block `t` of the group `g` of the field `j` at the node `a`, at the bias of `W`.
The first-stage vectors appear with literal arguments. -/
def block (a g t j : ℕ) : ℕ :=
  match g with
  | 0 => K.roundBlock (K.stageTwo (K.fieldWindow (K.stageOne a 0 false) j) 0) t
  | 1 => K.roundBlock (K.stageTwo (K.fieldWindow (K.stageOne a 1 false) j) 1) t
  | 2 => K.roundBlock (K.stageTwo (K.fieldWindow (K.stageOne a 2 false) j) 2) t
  | 3 => K.roundBlock (K.stageTwo (K.fieldWindow (K.stageOne a 0 true) j) 3) t
  | 4 => K.roundBlock (K.stageTwo (K.fieldWindow (K.stageOne a 1 true) j) 4) t
  | _ => K.roundBlock (K.stageTwo (K.fieldWindow (K.stageOne a 2 true) j) 5) t

/-- The cosine part `v` of the field `j` at the node `a`, at the bias of `W`
(`v = 2` is the swirl over `sin θ`, the part of `v = 9`). -/
def cosPart (a v j : ℕ) : ℕ :=
  match v with
  | 0 => K.block a 0 0 j
  | 1 => K.block a 1 0 j
  | 3 => K.block a 3 0 j
  | 4 => K.block a 4 0 j
  | 5 => K.block a 5 0 j
  | 6 => K.block a 0 1 j
  | 7 => K.block a 1 1 j
  | 8 => K.block a 2 1 j
  | _ => K.block a 2 0 j

/-- The row of ones of a cosine part. -/
def ones : ℕ := constSlots K.W K.q 1

/-- The Gram row `∑ⱼ φ_{jv} * φ_{jv'}` of two cosine parts at the node `a`, at the bias of `W`:
the field sum of the products of the parts at the offset `c`, corrected by the field sums. -/
def gramW (a v v' : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add (natSum K.F fun j ↦ Nat.mul (K.toOffset (K.cosPart a v j))
      (K.toOffset (K.cosPart a v' j)))
      (Nat.mul (Nat.mul K.F (Nat.mul K.c K.c)) (Nat.mul K.ones K.ones)))
      (constSlots K.W K.qG (slotBias K.W)))
    (Nat.mul K.c (Nat.mul (Nat.add (natSum K.F fun j ↦ K.toOffset (K.cosPart a v j))
      (natSum K.F fun j ↦ K.toOffset (K.cosPart a v' j))) K.ones))

/-- The Gram row at the offset `cG`, spread to the width `Wp` (`2^11` slots). -/
def gramRow (a v v' : ℕ) : ℕ :=
  spread K.W K.Wp 11 (Nat.sub (K.gramW a v v') (constSlots K.W K.qG (slotBias K.W - K.cG)))

/-- `2 cos θ` times a row of `n` slots at the offset `cG`, on the window one larger. -/
def cosMul (n x : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add x (Nat.shiftLeft x (2 * K.Wp)))
      (Nat.add (constSlots K.Wp 2 K.cG) (Nat.shiftLeft (constSlots K.Wp 2 K.cG) (K.Wp * n))))
    (constSlots K.Wp (n + 2) K.cG)

/-- A row of `n` slots at the offset `cG` moved `e` slots up, on the window `e` larger. -/
def widen (n e x : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.shiftLeft x (K.Wp * e)) (constSlots K.Wp e K.cG))
    (Nat.shiftLeft (constSlots K.Wp e K.cG) (K.Wp * (n + e)))

/-- `(2 cos θ)^e` times a Gram row, on the window `2T + e`. -/
def cosPow (e x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) x (fun i y ↦ K.cosMul (K.qG + 2 * i) y) e

/-- The row of ones of a pairing row. -/
def onesP : ℕ := constSlots K.Wp K.qp 1

/-- The constant row of the applied rows. -/
def cst : ℕ :=
  constSlots K.Wp K.qp (K.d - K.c0 * K.cG) + K.cG * laurentWindow K.Wp K.qp K.moment K.onesP

/-- The moment form of the Gram row `(v₁, v₂)` with `(2 cos θ)^e` times the Gram row
`(v₃, v₄)`, both on the window `Tp`. -/
def pairing (a v₁ v₂ v₃ v₄ e : ℕ) : ℤ :=
  laurentGramValue K.Wp K.qp K.cG K.d (K.widen K.qG (K.Tp - 2 * K.T) (K.gramRow a v₁ v₂))
    (laurentApply K.Wp K.qp K.c0 K.moment K.cst
      (K.widen (K.qG + 2 * e) (K.Tp - 2 * K.T - e) (K.cosPow e (K.gramRow a v₃ v₄))))

end LaurentKernel

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
