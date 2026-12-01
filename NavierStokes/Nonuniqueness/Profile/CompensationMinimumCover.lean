/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.Binary64
public import CAS.Numerics.PackedSlots
public import CAS.Numerics.VectorLookup
public meta import CAS.Numerics.PackedJson
public import CAS.Numerics.PackedJson

/-!
# The block table of the compensation lower bound

The spectral square `[0, π / 2] ^ 2` is divided into `64 × 64` blocks of `32 × 32` cells of the
fine grid of spacing `π / 4096`. `compensationMinimumField p q f` is field `f` of block `(p, q)`,
read from `Data/Compensation/minimum-cover.json` (row `p` holds the `16` fields of each of the `64`
blocks of radial band `p` in `24`-bit slots):

* `0` and `1`: the exponents `a` and `c` of the vertex cover of the block, `2 ^ a` radial and
  `2 ^ c` angular cells;
* `2`: the vertex threshold `τ`, the test of `V + (τ - 2 ^ 22) 2 ^ (-24) I` at every vertex;
* `3` to `8` and `9` to `14`: the bounds `b` of the radial and the angular second differences of
  the six entries on the samples of the block, in units of `2 ^ 72` of the packed values;
* `15`: whether the band has a block with `32` radial cells, whose vertices include odd nodes.

The table is a proposal of the design script; the certificates check every claim it enters.
`compensationMinimumKt` and `compensationMinimumKh` are integer bounds of the moment terms of the
cell remainders, and `compensationMinimumAngularFourthMoment` the integer moments of the grid
coefficients that bound the angular fourth moment.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The `64` rows of the block table, `1024` fields in biased `24`-bit slots each. -/
def compensationMinimumCoverRows : Binary64WordTree 64 :=
  packed_int_rows% 24 1024 (include_str "Data/Compensation/minimum-cover.json") "fields"

/-- Field `f` of block `(p, q)`. -/
def compensationMinimumField (p q f : ℕ) : ℕ :=
  Nat.sub (slot 24 (Nat.add (Nat.mul 16 q) f) (compensationMinimumCoverRows.getNat p))
    (slotBias 24)

/-- Integer bounds of `(11 / 12) M₄ + M₂₂ / 8` of the six entries (index `s`), with the radial
fourth moment `M₄` and the mixed moment `M₂₂` of the coefficients. -/
def compensationMinimumKt (s : ℕ) : ℕ :=
  cond (Nat.blt s 3)
    (cond (Nat.blt s 1)
      139824277
      (cond (Nat.blt s 2)
        44982092
        38061986))
    (cond (Nat.blt s 4)
      126322778
      (cond (Nat.blt s 5)
        29877871
        21307791))

/-- Integer bounds of `(11 / 48) A₄ + M₂₂ / 2` of the six entries, with the angular fourth
moment `A₄`. -/
def compensationMinimumKh (s : ℕ) : ℕ :=
  cond (Nat.blt s 3)
    (cond (Nat.blt s 1)
      42802005
      (cond (Nat.blt s 2)
        16246386
        9314578))
    (cond (Nat.blt s 4)
      39454326
      (cond (Nat.blt s 5)
        5976988
        3606080))

/-- The sums `∑ m, ∑ l, |c m l| k l ^ 4` of the grid coefficients `c` of the six entries, with the
angular frequencies `k`. -/
def compensationMinimumAngularFourthMoment (s : ℕ) : ℕ :=
  cond (Nat.blt s 3)
    (cond (Nat.blt s 1)
      138323056310240994496
      (cond (Nat.blt s 2)
        55090916940203143024
        23614574072098021241))
    (cond (Nat.blt s 4)
      111627897341899320816
      (cond (Nat.blt s 5)
        16589362953248115952
        7987819539503338368))

end NavierStokes.SpectralProfile
