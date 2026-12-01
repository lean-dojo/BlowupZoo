/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.NatLiteralPrivate
public import CAS.Numerics.PackedLinearAlgebra

-- Private compiled producers used by nat_literal_priv% while elaborating these tables.
meta import CAS.Numerics.PackedLinearAlgebra -- shake: keep

/-!
# The subtracted table `P` of the residual kernel, component 2, rows 240 to 300

The component `2` of the table `P` subtracted from the velocity residual of the 25 stored odd
fields, the swirl (odd sines in β, sin ((2l+2)θ)) part: row `m` holds the coefficients of the `β`
mode `m`, slot `150 a + l` of 128 bits for the field `a` and the angular index `l`. The rows are
read ten at a time at `2^28` from the compact files `Computation/Determinant/Data/residual-p`
(written by `Computation/Determinant/residual-p-fit.py`; any table is valid) and stored at `2^37`,
the precision of the field data, as `2^9` times the signed slots. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The rows `240` to `249` of the component `2` of `P` at `2^28`. -/
def resPBlock2_24 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c2-24.hex")

/-- Row `240` of the component `2` of `P` at `2^37`. -/
def resPRow2_240 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_24.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `241` of the component `2` of `P` at `2^37`. -/
def resPRow2_241 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_24.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `242` of the component `2` of `P` at `2^37`. -/
def resPRow2_242 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_24.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `243` of the component `2` of `P` at `2^37`. -/
def resPRow2_243 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_24.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `244` of the component `2` of `P` at `2^37`. -/
def resPRow2_244 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_24.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `245` of the component `2` of `P` at `2^37`. -/
def resPRow2_245 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_24.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `246` of the component `2` of `P` at `2^37`. -/
def resPRow2_246 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_24.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `247` of the component `2` of `P` at `2^37`. -/
def resPRow2_247 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_24.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `248` of the component `2` of `P` at `2^37`. -/
def resPRow2_248 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_24.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `249` of the component `2` of `P` at `2^37`. -/
def resPRow2_249 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_24.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `250` to `259` of the component `2` of `P` at `2^28`. -/
def resPBlock2_25 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c2-25.hex")

/-- Row `250` of the component `2` of `P` at `2^37`. -/
def resPRow2_250 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_25.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `251` of the component `2` of `P` at `2^37`. -/
def resPRow2_251 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_25.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `252` of the component `2` of `P` at `2^37`. -/
def resPRow2_252 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_25.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `253` of the component `2` of `P` at `2^37`. -/
def resPRow2_253 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_25.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `254` of the component `2` of `P` at `2^37`. -/
def resPRow2_254 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_25.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `255` of the component `2` of `P` at `2^37`. -/
def resPRow2_255 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_25.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `256` of the component `2` of `P` at `2^37`. -/
def resPRow2_256 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_25.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `257` of the component `2` of `P` at `2^37`. -/
def resPRow2_257 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_25.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `258` of the component `2` of `P` at `2^37`. -/
def resPRow2_258 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_25.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `259` of the component `2` of `P` at `2^37`. -/
def resPRow2_259 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_25.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `260` to `269` of the component `2` of `P` at `2^28`. -/
def resPBlock2_26 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c2-26.hex")

/-- Row `260` of the component `2` of `P` at `2^37`. -/
def resPRow2_260 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_26.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `261` of the component `2` of `P` at `2^37`. -/
def resPRow2_261 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_26.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `262` of the component `2` of `P` at `2^37`. -/
def resPRow2_262 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_26.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `263` of the component `2` of `P` at `2^37`. -/
def resPRow2_263 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_26.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `264` of the component `2` of `P` at `2^37`. -/
def resPRow2_264 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_26.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `265` of the component `2` of `P` at `2^37`. -/
def resPRow2_265 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_26.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `266` of the component `2` of `P` at `2^37`. -/
def resPRow2_266 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_26.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `267` of the component `2` of `P` at `2^37`. -/
def resPRow2_267 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_26.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `268` of the component `2` of `P` at `2^37`. -/
def resPRow2_268 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_26.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `269` of the component `2` of `P` at `2^37`. -/
def resPRow2_269 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_26.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `270` to `279` of the component `2` of `P` at `2^28`. -/
def resPBlock2_27 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c2-27.hex")

/-- Row `270` of the component `2` of `P` at `2^37`. -/
def resPRow2_270 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_27.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `271` of the component `2` of `P` at `2^37`. -/
def resPRow2_271 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_27.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `272` of the component `2` of `P` at `2^37`. -/
def resPRow2_272 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_27.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `273` of the component `2` of `P` at `2^37`. -/
def resPRow2_273 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_27.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `274` of the component `2` of `P` at `2^37`. -/
def resPRow2_274 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_27.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `275` of the component `2` of `P` at `2^37`. -/
def resPRow2_275 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_27.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `276` of the component `2` of `P` at `2^37`. -/
def resPRow2_276 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_27.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `277` of the component `2` of `P` at `2^37`. -/
def resPRow2_277 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_27.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `278` of the component `2` of `P` at `2^37`. -/
def resPRow2_278 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_27.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `279` of the component `2` of `P` at `2^37`. -/
def resPRow2_279 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_27.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `280` to `289` of the component `2` of `P` at `2^28`. -/
def resPBlock2_28 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c2-28.hex")

/-- Row `280` of the component `2` of `P` at `2^37`. -/
def resPRow2_280 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_28.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `281` of the component `2` of `P` at `2^37`. -/
def resPRow2_281 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_28.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `282` of the component `2` of `P` at `2^37`. -/
def resPRow2_282 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_28.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `283` of the component `2` of `P` at `2^37`. -/
def resPRow2_283 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_28.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `284` of the component `2` of `P` at `2^37`. -/
def resPRow2_284 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_28.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `285` of the component `2` of `P` at `2^37`. -/
def resPRow2_285 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_28.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `286` of the component `2` of `P` at `2^37`. -/
def resPRow2_286 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_28.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `287` of the component `2` of `P` at `2^37`. -/
def resPRow2_287 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_28.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `288` of the component `2` of `P` at `2^37`. -/
def resPRow2_288 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_28.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `289` of the component `2` of `P` at `2^37`. -/
def resPRow2_289 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_28.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `290` to `299` of the component `2` of `P` at `2^28`. -/
def resPBlock2_29 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c2-29.hex")

/-- Row `290` of the component `2` of `P` at `2^37`. -/
def resPRow2_290 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_29.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `291` of the component `2` of `P` at `2^37`. -/
def resPRow2_291 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_29.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `292` of the component `2` of `P` at `2^37`. -/
def resPRow2_292 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_29.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `293` of the component `2` of `P` at `2^37`. -/
def resPRow2_293 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_29.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `294` of the component `2` of `P` at `2^37`. -/
def resPRow2_294 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_29.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `295` of the component `2` of `P` at `2^37`. -/
def resPRow2_295 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_29.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `296` of the component `2` of `P` at `2^37`. -/
def resPRow2_296 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_29.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `297` of the component `2` of `P` at `2^37`. -/
def resPRow2_297 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_29.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `298` of the component `2` of `P` at `2^37`. -/
def resPRow2_298 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_29.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `299` of the component `2` of `P` at `2^37`. -/
def resPRow2_299 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_29.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `300` to `300` of the component `2` of `P` at `2^28`. -/
def resPBlock2_30 : Binary64WordTree 1 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c2-30.hex")

/-- Row `300` of the component `2` of `P` at `2^37`. -/
def resPRow2_300 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_30.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

end NavierStokes.Nonuniqueness.Determinant
