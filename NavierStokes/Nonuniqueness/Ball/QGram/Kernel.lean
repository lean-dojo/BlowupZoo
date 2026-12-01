/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.RadialNodes
public import NavierStokes.Nonuniqueness.Ball.QTables.GRowDefs
public import NavierStokes.Nonuniqueness.Ball.QMatrix.Assembly
public import NavierStokes.Nonuniqueness.Ball.CompensationNodeModes
public import NavierStokes.Nonuniqueness.Ball.AngularCollected
public import CAS.Numerics.PackedSignedRows
public import CAS.Numerics.TrigRotation

/-!
# The per-node kernel of the Gram matrices of the fields `Q ψ̄_j`

All rows are signed packed rows (`Numerics/Certificates/PackedSignedRows`): integers
`∑_q c_q 2 ^ (W q)`, so that sums and products are exact, with slots read, cut out and rounded
through the biased natural form. Every definition calls the primitive operations directly and
keeps shared values in vectors and lists of evaluated terms, which the kernel shares between
their uses.

At a node, every frame component of `ψ̄_a` is a two-sided cosine or sine row of `199` slots
(frequencies `-99, …, 99`), every stored entry of `Q` a doubled two-sided row of `601` slots, the
products `M_IJ = ∑_i Q_iI Q_iJ` rows of `1201` slots split by type, and the pairing of two fields
is one coefficient of `ψ^a_I ∗ N_IJ ∗ ψ^b_J`, `N_IJ` the product of `M_IJ` with the moment row.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Fluid.Stokes.Ball

/-- The rounding `zShift` of the kernel rows is `roundShift`. -/
theorem zShift_eq_roundShift (g : ℕ) (c : ℤ) : zShift g c = roundShift g c := by
  rw [zShift_eq, roundShift, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]

/-! ### Step 1: the radial combinations of a group -/

/-- The node values of the modes `start, …, start + K - 1` of a node row (biased `80`-bit slots),
mode `start + k` at slot `F k` of width `256`, as a signed row; `F * 256 = 80 * S`. -/
def nodeWindow (S F row start K : ℕ) : ℤ :=
  Int.sub (Int.ofNat (spreadSlots 80 S K (Nat.land (Nat.shiftRight row (Nat.mul 80 start))
    (slotMask (Nat.mul 80 K))))) (Int.ofNat (constSlots (Nat.mul 256 F) K (Nat.pow 2 79)))

/-- The radial combinations `∑_{k ∈ g} C_{k a} w_k n_k` of the `F` fields over a group of `K`
modes, from the group row `cg` (`C_{k a} w_k` at slot `F (K - 1 - k) + a` of width `256`): a
signed row of `F` slots on the grid `2 ^ (-208)`. -/
def groupSum (S F row start K : ℕ) (cg : ℤ) : ℤ :=
  zRestrict 256 (Nat.mul 2 (Nat.mul F K)) (Nat.mul F (Nat.sub K 1)) F
    (Int.mul (nodeWindow S F row start K) cg)

/-- The radial combinations of a group rounded to the grid `2 ^ (-56)`. -/
def groupRounded (S F row start K : ℕ) (cg : ℤ) : ℤ :=
  zRound 256 F 152 (groupSum S F row start K cg)

/-! ### Step 3: the products of the compensation entries -/

/-- Six evaluated rows, one per stored entry. -/
structure Six where
  /-- Entry `0`. -/ r0 : ℤ
  /-- Entry `1`. -/ r1 : ℤ
  /-- Entry `2`. -/ r2 : ℤ
  /-- Entry `3`. -/ r3 : ℤ
  /-- Entry `4`. -/ r4 : ℤ
  /-- Entry `5`. -/ r5 : ℤ

/-- Row `s` of six rows. -/
def Six.get (x : Six) (s : Fin 6) : ℤ :=
  if s = 0 then x.r0 else if s = 1 then x.r1 else if s = 2 then x.r2 else if s = 3 then x.r3
  else if s = 4 then x.r4 else x.r5

/-- Nine evaluated rows indexed by pairs of frame components. -/
structure Nine where
  /-- `(0, 0)`. -/ e00 : ℤ
  /-- `(0, 1)`. -/ e01 : ℤ
  /-- `(0, 2)`. -/ e02 : ℤ
  /-- `(1, 0)`. -/ e10 : ℤ
  /-- `(1, 1)`. -/ e11 : ℤ
  /-- `(1, 2)`. -/ e12 : ℤ
  /-- `(2, 0)`. -/ e20 : ℤ
  /-- `(2, 1)`. -/ e21 : ℤ
  /-- `(2, 2)`. -/ e22 : ℤ

/-- Row `(I, J)` of nine rows. -/
def Nine.get (x : Nine) (I J : Fin 3) : ℤ :=
  if I = 0 then (if J = 0 then x.e00 else if J = 1 then x.e01 else x.e02)
  else if I = 1 then (if J = 0 then x.e10 else if J = 1 then x.e11 else x.e12)
  else (if J = 0 then x.e20 else if J = 1 then x.e21 else x.e22)

/-- The nine rows `f I J`. -/
def Nine.ofFun (f : Fin 3 → Fin 3 → ℤ) : Nine :=
  ⟨f 0 0, f 0 1, f 0 2, f 1 0, f 1 1, f 1 2, f 2 0, f 2 1, f 2 2⟩

/-- Whether all nine rows satisfy `p`. -/
def Nine.all (x : Nine) (p : ℤ → Bool) : Bool :=
  p x.e00 && p x.e01 && p x.e02 && p x.e10 && p x.e11 && p x.e12 && p x.e20 && p x.e21 && p x.e22


/-- Whether the stored entry `s` has sine angular modes. -/
def entryIsSin (s : Fin 6) : Bool := s = 1 ∨ s = 2 ∨ s = 4

/-- Whether the frame component `I` of the fields is a sine row. -/
def compIsSin (I : Fin 3) : Bool := I ≠ 0

/-- `-x` for a product of two sines, `x` otherwise. -/
def zSigned (s t : Bool) (x : ℤ) : ℤ := if s && t then Int.neg x else x

/-- The part of type `τ` of `M_IJ = ∑_i Q_iI Q_iJ` (doubled rows, so `4 Q²`), `1201` slots on
the grid `2 ^ (-104)`. -/
def mPart (q : Fin 6 → ℤ) (I J : Fin 3) (τ : Bool) : ℤ :=
  let term (i : Fin 3) : ℤ :=
    let s := compensationSlot i I
    let t := compensationSlot i J
    if (entryIsSin s != entryIsSin t) = τ then
      zSigned (entryIsSin s) (entryIsSin t) (Int.mul (q s) (q t))
    else 0
  Int.add (Int.add (term 0) (term 1)) (term 2)

/-- The type of the parts of `M_IJ` that pair with rational moments. -/
def ratType (I J : Fin 3) : Bool := compIsSin I != compIsSin J

/-- The sign of the triple product `ψ_I M^τ ψ_J` against its two-sided product, applied. -/
def tripleSigned (I J : Fin 3) (τ : Bool) (x : ℤ) : ℤ :=
  zSigned (compIsSin I) τ (zSigned (compIsSin I != τ) (compIsSin J) x)

/-- The rounded moment `2 ^ 48 ∫₀^π cos (k θ) sin θ dθ` at `k = r - 798`. -/
def momentFixed48 (r : ℕ) : ℤ :=
  let k := if 798 ≤ r then r - 798 else 798 - r
  if k % 2 = 1 then 0 else if k = 0 then 2 ^ 49 else
    -(((2 ^ 49 + (k * k - 1) / 2) / (k * k - 1) : ℕ) : ℤ)

/-- The moment row of `1597` slots of width `128`. -/
def momentRowZ : ℤ := zSum 1597 fun r ↦ zUp 128 r (momentFixed48 r)

/-- The rational kernel row `N_IJ` (slots `1200, …, 1596` of `M ∗ μ`), rounded to `2 ^ (-48)`,
from the rounded parts `mr τ` of `M`. -/
def nRat (mr : Bool → Nine) (μ : ℤ) (I J : Fin 3) : ℤ :=
  zRound 128 397 56 (zRestrict 128 2797 1200 397
    (tripleSigned I J (ratType I J) (Int.mul ((mr (ratType I J)).get I J) μ)))

/-- The kernel row of the part multiplying `π / 2`: `M[y + 403] - M[y + 401]`, rounded from the
grid `2 ^ (-56)` to `2 ^ (-48)`. -/
def nPi (mr : Bool → Nine) (I J : Fin 3) : ℤ :=
  let m := (mr (!ratType I J)).get I J
  zRound 128 397 8 (tripleSigned I J (!ratType I J)
    (Int.sub (zRestrict 128 1201 403 397 m) (zRestrict 128 1201 401 397 m)))

/-! ### Steps 4 and 5: the fields and the pairings -/

/-- The kernel rows `h_I = ∑_J (N_IJ ∗ ψ_J)` on the slots `198, …, 396`, rounded from the grid
`2 ^ (-104)` to `2 ^ (-48)`. -/
def hRow (N : Nine) (psi : Fin 3 → ℤ) (I : Fin 3) : ℤ :=
  zRound 128 199 56 (zRestrict 128 595 198 199
    (Int.add (Int.add (Int.mul (N.get I 0) (psi 0)) (Int.mul (N.get I 1) (psi 1)))
      (Int.mul (N.get I 2) (psi 2))))

/-- The pairing row `[ψ_0 | ψ_1 | ψ_2]` of a field. -/
def uRow (psi : Fin 3 → ℤ) : ℤ :=
  Int.add (Int.add (psi 0) (zUp 128 199 (psi 1))) (zUp 128 398 (psi 2))

/-- The paired row `[h_2 | h_1 | h_0]` and, `1194` slots up, the same for the `π` part. -/
def vRow (h hp : Fin 3 → ℤ) : ℤ :=
  Int.add (Int.add (Int.add (h 2) (zUp 128 199 (h 1))) (zUp 128 398 (h 0)))
    (zUp 128 1194 (Int.add (Int.add (hp 2) (zUp 128 199 (hp 1))) (zUp 128 398 (hp 0))))

/-! ### The compensation entries at a node -/

/-- Column `n` of the rounded coefficients of entry `s`: coefficient `(m, n)` at slot `300 - m`
of width `128`, on the grid `2 ^ (-64)`. -/
def qColumn64 (s : Fin 6) (n : ℕ) : ℤ :=
  zSum 300 fun m ↦
    zUp 128 (300 - m) (zShift 64 (signedSlot (gridWidth s (m / 30)) n (gridRowNat s m)))

/-- The coefficient matrix of entry `s` for one product with the radial values: coefficient
`(m, n)` at slot `302 n + 300 - m` of width `128` (`n` reversed when `rev`). -/
def qMatrix64 (s : Fin 6) (rev : Bool) : ℤ :=
  zSum 150 fun n ↦ zUp 128 (302 * (if rev then 149 - n else n)) (qColumn64 s n)

/-- One step of the rotation: `rotationStep` with the primitive operations. -/
def rotStep (p : ℕ) (w z : ℤ × ℤ) : ℤ × ℤ :=
  (zShift p (Int.sub (Int.mul z.1 w.1) (Int.mul z.2 w.2)),
    zShift p (Int.add (Int.mul z.1 w.2) (Int.mul z.2 w.1)))

/-- The radial modes `cos ((2m + 1) t)` and `sin ((2m + 2) t)` at `t = π u / (2 v)`, from the
powers of the rotation on the grid `2 ^ (-72)` rounded to `2 ^ (-48)`, plus `2 ^ 127`, at the
slots `m < 300` of width `128`; `w` is the rotation on the grid `2 ^ (-72)`. -/
def rhoPacked (w : ℤ × ℤ) : ℕ × ℕ :=
  (Nat.rec (motive := fun _ ↦ (ℤ × ℤ) × ℕ × ℕ) ((Int.ofNat (Nat.pow 2 72), 0), 0, 0)
    (fun m st ↦
      let z1 := rotStep 72 w st.1
      let z2 := rotStep 72 w z1
      (z2, Nat.add st.2.1 (Nat.shiftLeft (Int.toNat (Int.add (zShift 24 z1.1)
          (Int.ofNat (Nat.pow 2 127)))) (Nat.mul 128 m)),
        Nat.add st.2.2 (Nat.shiftLeft (Int.toNat (Int.add (zShift 24 z2.2)
          (Int.ofNat (Nat.pow 2 127)))) (Nat.mul 128 m)))) 300).2

/-- The mask of the slots `300 (n + 1) + 2 n` (`n < 150`) of width `128`. -/
def gTargetMask : ℕ := natSum 150 fun n ↦ Nat.shiftLeft (slotMask 128) (Nat.mul 128 (302 * n + 300))

/-- The bias of the even slots `2 n` (`n < 150`). -/
def evenBias : ℕ := natSum 150 fun n ↦ Nat.shiftLeft (Nat.pow 2 127) (Nat.mul 256 n)

/-- The `150` coefficients `∑ₘ ρₘ qₘₙ` of an entry at the even slots `2 n`, rounded to
`2 ^ (-52)`: one product with the coefficient matrix, the target slots kept by a mask and
folded onto `2 n` by the remainder modulo `2 ^ (128 · 300) - 1`. -/
def gFromMatrix (ρ Q : ℤ) : ℤ :=
  let P := Int.toNat (Int.add (Int.mul ρ Q) (zBias 128 45600))
  zRound 128 300 60 (Int.sub (Int.ofNat (Nat.mod (Nat.land P gTargetMask)
    (Nat.sub (Nat.shiftLeft 1 38400) 1))) (Int.ofNat evenBias))

/-- The frequency offset `f (n) - 2 n` of the angular modes of entry `s`. -/
def freqOffset (s : Fin 6) : ℕ := if s = 0 ∨ s = 3 ∨ s = 5 then 0 else if s = 2 then 1 else 2

/-- The doubled two-sided row of entry `s` (`601` slots of width `128`) from the coefficients
`G` of its angular modes at the even slots and the reversed ones `R`. -/
def qTwoSidedZ (s : Fin 6) (G R : ℤ) : ℤ :=
  if entryIsSin s then
    Int.sub (zUp 128 (300 + freqOffset s) G) (zUp 128 (2 - freqOffset s) R)
  else Int.add (zUp 128 (300 + freqOffset s) G) (zUp 128 (2 - freqOffset s) R)

/-- The doubled two-sided rows of the six entries at `s = u / v`, on the grid `2 ^ (-52)`, as a
vector of six evaluated rows (the kernel shares a row between all its uses); `Q s rev` is
`qMatrix64 s rev`. -/
def gramQRows (Q : Fin 6 → Bool → ℤ) (u v : ℕ) : Six :=
  let ρ := rhoPacked (trigPi v 72 u)
  let ρc := Int.sub (Int.ofNat ρ.1) (zBias 128 300)
  let ρs := Int.sub (Int.ofNat ρ.2) (zBias 128 300)
  ⟨qTwoSidedZ 0 (gFromMatrix ρc (Q 0 false)) (gFromMatrix ρc (Q 0 true)),
    qTwoSidedZ 1 (gFromMatrix ρc (Q 1 false)) (gFromMatrix ρc (Q 1 true)),
    qTwoSidedZ 2 (gFromMatrix ρs (Q 2 false)) (gFromMatrix ρs (Q 2 true)),
    qTwoSidedZ 3 (gFromMatrix ρc (Q 3 false)) (gFromMatrix ρc (Q 3 true)),
    qTwoSidedZ 4 (gFromMatrix ρs (Q 4 false)) (gFromMatrix ρs (Q 4 true)),
    qTwoSidedZ 5 (gFromMatrix ρs (Q 5 false)) (gFromMatrix ρs (Q 5 true))⟩

/-! ### Step 2: the frame components of the fields -/

/-- The angular coefficient at slot `q` (frequency `q - 99`) of `S_l` (`isSin = false`) or `S_l'`,
on the grid `2 ^ (-56)`. -/
def angCoeff56 (isSin : Bool) (l q : ℕ) : ℤ :=
  let f := if 99 ≤ q then q - 99 else 99 - q
  if f % 2 ≠ l % 2 ∨ l < f then 0 else
    let j := (f - l % 2) / 2
    if isSin then
      if f = 0 then 0 else
        let c : ℤ := roundShift (2 * l + 1) ((angularSinCoeff l j : ℤ) * 2 ^ 56)
        if 99 ≤ q then -c else c
    else
      if f = 0 then roundShift (2 * l) ((angularCoeff l j : ℤ) * 2 ^ 56)
      else roundShift (2 * l + 1) ((angularCoeff l j : ℤ) * 2 ^ 56)

/-- The angular row of degree `l`: `199` signed slots of width `128`. -/
def angRowZ (isSin : Bool) (l : ℕ) : ℤ := zSum 199 fun q ↦ zUp 128 q (angCoeff56 isSin l q)

/-- The data of a sector for the Gram kernel. -/
structure GramData where
  /-- The number of fields. -/
  nFields : ℕ
  /-- The field stride of the group rows (`nFields ≤ F`, `256 F = 80 S`). -/
  F : ℕ
  /-- The spread stride `F · 256 / 80`. -/
  S : ℕ
  /-- The mode groups with their rows `C_{k a} w_k` (slot `F (K - 1 - k) + a` of width `256`)
  and the angular rows `S_l`, `S_l'` of their degree. -/
  groups : List (ModeGroup × ℤ × ℤ × ℤ)

/-- A signed row of `F` slots of width `256` with entries below `2 ^ 119` spread to the field
stride `200` (slots of width `128`). -/
def groupSpreadZ (F : ℕ) (x : ℤ) : ℤ :=
  Int.sub (Int.ofNat (spreadSlots 256 100 F
      (Int.toNat (Int.add x (Int.ofNat (constSlots 256 F (Nat.pow 2 119)))))))
    (Int.ofNat (constSlots 25600 F (Nat.pow 2 119)))

/-- One group of the frame components: the products of its rounded, spread combinations with
its angular rows added to the sums, and the guards of the rounded combinations. -/
def psiStep (D : GramData) (row0 row1 : ℕ) (acc : (ℤ × ℤ × ℤ) × Bool)
    (gc : ModeGroup × ℤ × ℤ × ℤ) : (ℤ × ℤ × ℤ) × Bool :=
  let r0 := groupRounded D.S D.F row0 gc.1.start gc.1.size gc.2.1
  let u0 := groupSpreadZ D.F r0
  if gc.1.kind = .meridional then
    let r1 := groupRounded D.S D.F row1 gc.1.start gc.1.size gc.2.1
    let u1 := groupSpreadZ D.F r1
    ((Int.add acc.1.1 (Int.mul u0 gc.2.2.1), Int.add acc.1.2.1 (Int.mul u1 gc.2.2.2), acc.1.2.2),
      acc.2 && zGuard 256 D.F 58 r0 && zGuard 256 D.F 58 r1)
  else ((acc.1.1, acc.1.2.1, Int.add acc.1.2.2 (Int.mul u0 gc.2.2.2)),
    acc.2 && zGuard 256 D.F 58 r0)

/-- The frame components `∑_g û_{a g} A_g` of all fields at a node with the node rows `row0`,
`row1` of the two radial components, field `a` at the slots `200 a, …, 200 a + 198`, on the grid
`2 ^ (-112)`, and the guards of the rounded group combinations. -/
def gramPsiSums (D : GramData) (row0 row1 : ℕ) : (ℤ × ℤ × ℤ) × Bool :=
  D.groups.foldl (psiStep D row0 row1) ((0, 0, 0), true)

/-! ### The node -/

/-- The two parts of the pairing of the rows `U` of one field and `V` of another, biased by
`2 ^ 127`, at slots `k` and `k + 1` of width `128`. -/
def pairSlots (U V : ℤ) (k : ℕ) : ℕ :=
  let P := Int.toNat (Int.add (Int.mul U V) (zBias 128 2388))
  Nat.add (Nat.shiftLeft (slot 128 596 P) (Nat.mul 128 k))
    (Nat.shiftLeft (slot 128 1790 P) (Nat.mul 128 (Nat.add k 1)))

/-- The pairings of all pairs `a ≤ b` of a list of rows `(U, V)`, in the order
`(0, 0), (0, 1), …, (0, n - 1), (1, 1), …`, two slots of width `128` per pair, after the state
`(packed, next free slot)`. -/
def pairsPackedFrom : List (ℤ × ℤ) → ℕ × ℕ → ℕ × ℕ
  | [], st => st
  | x :: xs, st => pairsPackedFrom xs ((x :: xs).foldl (fun (st' : ℕ × ℕ) y ↦
      (Nat.add st'.1 (pairSlots x.1 y.2 st'.2), Nat.add st'.2 2)) st)

/-- The pairings of all pairs `a ≤ b` of a list of rows, with the next free slot. -/
def pairsPacked (rows : List (ℤ × ℤ)) : ℕ × ℕ := pairsPackedFrom rows (0, 0)

/-- The frame component of field `a` from the batched sums, rounded from the grid `2 ^ (-112)` to
`2 ^ (-56)`. -/
def fieldRow (F a : ℕ) (x : ℤ) : ℤ :=
  zRound 128 199 56 (zRestrict 128 (Nat.mul 200 F) (Nat.mul 200 a) 199 x)

/-- The rows of one field at a node: its frame components and the rows `h`, `h^π`. -/
structure FieldRows where
  /-- The frame components. -/ psi : ℤ × ℤ × ℤ
  /-- The rows `h_I`. -/ h : ℤ × ℤ × ℤ
  /-- The rows `h^π_I`. -/ hp : ℤ × ℤ × ℤ

/-- A triple as a function of the frame component. -/
def tri (x : ℤ × ℤ × ℤ) (I : Fin 3) : ℤ := if I = 0 then x.1 else if I = 1 then x.2.1 else x.2.2

/-- The rows of field `a` at a node from the batched sums and the kernel rows. -/
def fieldRows (F a : ℕ) (sums : ℤ × ℤ × ℤ) (N Np : Nine) : FieldRows :=
  let p0 := fieldRow F a sums.1
  let p1 := fieldRow F a sums.2.1
  let p2 := fieldRow F a sums.2.2
  let psi := tri (p0, p1, p2)
  ⟨(p0, p1, p2), (hRow N psi 0, hRow N psi 1, hRow N psi 2),
    (hRow Np psi 0, hRow Np psi 1, hRow Np psi 2)⟩

/-- The guards of the rows of a field: the frame components fit `58` bits, the rows `h` `54`. -/
def FieldRows.ok (f : FieldRows) : Bool :=
  zGuard 128 199 58 f.psi.1 && zGuard 128 199 58 f.psi.2.1 && zGuard 128 199 58 f.psi.2.2 &&
    zGuard 128 199 54 f.h.1 && zGuard 128 199 54 f.h.2.1 && zGuard 128 199 54 f.h.2.2 &&
    zGuard 128 199 54 f.hp.1 && zGuard 128 199 54 f.hp.2.1 && zGuard 128 199 54 f.hp.2.2

/-- The self-pairing `∑_I ± ∑_q ψ_I[q] ψ_I[198 - q]` of the frame components of a field (plus for
the cosine component, minus for the sine ones): the squared norm of its coefficient rows when
they are exactly two-sided. -/
def fieldNorm (f : FieldRows) : ℤ :=
  Int.sub (zSlot 128 397 198 (Int.mul f.psi.1 f.psi.1))
    (Int.add (zSlot 128 397 198 (Int.mul f.psi.2.1 f.psi.2.1))
      (zSlot 128 397 198 (Int.mul f.psi.2.2 f.psi.2.2)))

/-- The self-pairings of a list of fields, plus `2 ^ 127`, in consecutive slots of width `128`. -/
def fieldNormsPacked (fields : List FieldRows) : ℕ :=
  (fields.foldl (fun (st : ℕ × ℕ) f ↦ (Nat.add st.1 (Nat.shiftLeft (Int.toNat (Int.add
    (fieldNorm f) (Int.ofNat (Nat.pow 2 127)))) (Nat.mul 128 st.2)), Nat.add st.2 1)) (0, 0)).1

/-- The sums of absolute values of the six entry rows are at most `gc`. -/
def entryL1Ok (q : Six) (gc : ℕ) : Bool :=
  Nat.ble (zAbsSum 128 601 q.r0) gc && Nat.ble (zAbsSum 128 601 q.r1) gc &&
    Nat.ble (zAbsSum 128 601 q.r2) gc && Nat.ble (zAbsSum 128 601 q.r3) gc &&
    Nat.ble (zAbsSum 128 601 q.r4) gc && Nat.ble (zAbsSum 128 601 q.r5) gc

/-- The sums of absolute values of the pairing rows `[ψ_0 | ψ_1 | ψ_2]` are at most `ac`. -/
def fieldL1Ok (rows : List (ℤ × ℤ)) (ac : ℕ) : Bool :=
  rows.all fun p ↦ Nat.ble (zAbsSum 128 597 p.1) ac

/-- The output of a node: the pairings `(rational part, part multiplying π / 2)` of all pairs
`a ≤ b` of the fields of `D`, packed in the order of `pairsPacked`, each part plus `2 ^ 127` in
`128` bits; one slot above them `1` if every guard of the node passes; above it the self-pairings
of the fields (`fieldNormsPacked`). The guards: the entry rows fit
`56` bits, the rounded group combinations `58`, the rounded parts of `M` `63`, the rows `N` `56`
and `N^π` `56`, the rows of every field (`FieldRows.ok`), and the sums of absolute values of the
entry rows and of the field rows against the caps `gc` and `ac` (`entryL1Ok`, `fieldL1Ok`). -/
def gramNodeOut (D : GramData) (q : Six) (μ : ℤ) (row0 row1 ac gc : ℕ) : ℕ :=
  let mr0 := Nine.ofFun fun I J ↦ zRound 128 1201 48 (mPart q.get I J false)
  let mr1 := Nine.ofFun fun I J ↦ zRound 128 1201 48 (mPart q.get I J true)
  let mr : Bool → Nine := fun τ ↦ if τ then mr1 else mr0
  let N := Nine.ofFun (nRat mr μ)
  let Np := Nine.ofFun (nPi mr)
  let sums := gramPsiSums D row0 row1
  let fields := (List.range D.nFields).map fun a ↦ fieldRows D.F a sums.1 N Np
  let rows := fields.map fun f ↦ (uRow (tri f.psi), vRow (tri f.h) (tri f.hp))
  let P := pairsPacked rows
  let ok := zGuard 128 601 56 q.r0 && zGuard 128 601 56 q.r1 && zGuard 128 601 56 q.r2 &&
    zGuard 128 601 56 q.r3 && zGuard 128 601 56 q.r4 && zGuard 128 601 56 q.r5 &&
    mr0.all (zGuard 128 1201 63) && mr1.all (zGuard 128 1201 63) && N.all (zGuard 128 397 56) &&
    Np.all (zGuard 128 397 56) &&
    sums.2 && fields.all FieldRows.ok && entryL1Ok q gc && fieldL1Ok rows ac
  Nat.add P.1 (Nat.shiftLeft (Nat.add (if ok then 1 else 0)
    (Nat.shiftLeft (fieldNormsPacked fields) 128)) (Nat.mul 128 P.2))

end NavierStokes.Nonuniqueness.Ball
