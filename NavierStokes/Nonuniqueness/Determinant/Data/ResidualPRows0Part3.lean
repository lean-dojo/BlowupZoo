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
# The subtracted table `P` of the residual kernel, component 0, rows 240 to 300

The component `0` of the table `P` subtracted from the velocity residual of the 25 stored odd
fields, the radial (odd sines in β, cos ((2l+1)θ)) part: row `m` holds the coefficients of the `β`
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

/-- The rows `240` to `249` of the component `0` of `P` at `2^28`. -/
def resPBlock0_24 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-24.hex")

/-- Row `240` of the component `0` of `P` at `2^37`. -/
def resPRow0_240 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_24.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `241` of the component `0` of `P` at `2^37`. -/
def resPRow0_241 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_24.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `242` of the component `0` of `P` at `2^37`. -/
def resPRow0_242 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_24.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `243` of the component `0` of `P` at `2^37`. -/
def resPRow0_243 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_24.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `244` of the component `0` of `P` at `2^37`. -/
def resPRow0_244 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_24.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `245` of the component `0` of `P` at `2^37`. -/
def resPRow0_245 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_24.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `246` of the component `0` of `P` at `2^37`. -/
def resPRow0_246 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_24.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `247` of the component `0` of `P` at `2^37`. -/
def resPRow0_247 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_24.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `248` of the component `0` of `P` at `2^37`. -/
def resPRow0_248 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_24.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `249` of the component `0` of `P` at `2^37`. -/
def resPRow0_249 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_24.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `250` to `259` of the component `0` of `P` at `2^28`. -/
def resPBlock0_25 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-25.hex")

/-- Row `250` of the component `0` of `P` at `2^37`. -/
def resPRow0_250 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_25.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `251` of the component `0` of `P` at `2^37`. -/
def resPRow0_251 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_25.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `252` of the component `0` of `P` at `2^37`. -/
def resPRow0_252 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_25.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `253` of the component `0` of `P` at `2^37`. -/
def resPRow0_253 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_25.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `254` of the component `0` of `P` at `2^37`. -/
def resPRow0_254 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_25.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `255` of the component `0` of `P` at `2^37`. -/
def resPRow0_255 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_25.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `256` of the component `0` of `P` at `2^37`. -/
def resPRow0_256 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_25.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `257` of the component `0` of `P` at `2^37`. -/
def resPRow0_257 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_25.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `258` of the component `0` of `P` at `2^37`. -/
def resPRow0_258 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_25.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `259` of the component `0` of `P` at `2^37`. -/
def resPRow0_259 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_25.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `260` to `269` of the component `0` of `P` at `2^28`. -/
def resPBlock0_26 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-26.hex")

/-- Row `260` of the component `0` of `P` at `2^37`. -/
def resPRow0_260 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_26.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `261` of the component `0` of `P` at `2^37`. -/
def resPRow0_261 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_26.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `262` of the component `0` of `P` at `2^37`. -/
def resPRow0_262 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_26.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `263` of the component `0` of `P` at `2^37`. -/
def resPRow0_263 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_26.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `264` of the component `0` of `P` at `2^37`. -/
def resPRow0_264 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_26.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `265` of the component `0` of `P` at `2^37`. -/
def resPRow0_265 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_26.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `266` of the component `0` of `P` at `2^37`. -/
def resPRow0_266 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_26.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `267` of the component `0` of `P` at `2^37`. -/
def resPRow0_267 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_26.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `268` of the component `0` of `P` at `2^37`. -/
def resPRow0_268 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_26.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `269` of the component `0` of `P` at `2^37`. -/
def resPRow0_269 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_26.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `270` to `279` of the component `0` of `P` at `2^28`. -/
def resPBlock0_27 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-27.hex")

/-- Row `270` of the component `0` of `P` at `2^37`. -/
def resPRow0_270 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_27.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `271` of the component `0` of `P` at `2^37`. -/
def resPRow0_271 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_27.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `272` of the component `0` of `P` at `2^37`. -/
def resPRow0_272 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_27.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `273` of the component `0` of `P` at `2^37`. -/
def resPRow0_273 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_27.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `274` of the component `0` of `P` at `2^37`. -/
def resPRow0_274 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_27.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `275` of the component `0` of `P` at `2^37`. -/
def resPRow0_275 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_27.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `276` of the component `0` of `P` at `2^37`. -/
def resPRow0_276 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_27.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `277` of the component `0` of `P` at `2^37`. -/
def resPRow0_277 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_27.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `278` of the component `0` of `P` at `2^37`. -/
def resPRow0_278 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_27.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `279` of the component `0` of `P` at `2^37`. -/
def resPRow0_279 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_27.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `280` to `289` of the component `0` of `P` at `2^28`. -/
def resPBlock0_28 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-28.hex")

/-- Row `280` of the component `0` of `P` at `2^37`. -/
def resPRow0_280 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_28.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `281` of the component `0` of `P` at `2^37`. -/
def resPRow0_281 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_28.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `282` of the component `0` of `P` at `2^37`. -/
def resPRow0_282 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_28.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `283` of the component `0` of `P` at `2^37`. -/
def resPRow0_283 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_28.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `284` of the component `0` of `P` at `2^37`. -/
def resPRow0_284 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_28.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `285` of the component `0` of `P` at `2^37`. -/
def resPRow0_285 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_28.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `286` of the component `0` of `P` at `2^37`. -/
def resPRow0_286 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_28.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `287` of the component `0` of `P` at `2^37`. -/
def resPRow0_287 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_28.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `288` of the component `0` of `P` at `2^37`. -/
def resPRow0_288 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_28.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `289` of the component `0` of `P` at `2^37`. -/
def resPRow0_289 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_28.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `290` to `299` of the component `0` of `P` at `2^28`. -/
def resPBlock0_29 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-29.hex")

/-- Row `290` of the component `0` of `P` at `2^37`. -/
def resPRow0_290 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_29.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `291` of the component `0` of `P` at `2^37`. -/
def resPRow0_291 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_29.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `292` of the component `0` of `P` at `2^37`. -/
def resPRow0_292 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_29.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `293` of the component `0` of `P` at `2^37`. -/
def resPRow0_293 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_29.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `294` of the component `0` of `P` at `2^37`. -/
def resPRow0_294 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_29.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `295` of the component `0` of `P` at `2^37`. -/
def resPRow0_295 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_29.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `296` of the component `0` of `P` at `2^37`. -/
def resPRow0_296 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_29.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `297` of the component `0` of `P` at `2^37`. -/
def resPRow0_297 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_29.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `298` of the component `0` of `P` at `2^37`. -/
def resPRow0_298 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_29.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `299` of the component `0` of `P` at `2^37`. -/
def resPRow0_299 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_29.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `300` to `300` of the component `0` of `P` at `2^28`. -/
def resPBlock0_30 : Binary64WordTree 1 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-30.hex")

/-- Row `300` of the component `0` of `P` at `2^37`. -/
def resPRow0_300 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_30.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

end NavierStokes.Nonuniqueness.Determinant
