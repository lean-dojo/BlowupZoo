/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.NatLiteralPrivate

-- Private compiled producers used by nat_literal_priv% while elaborating these tables.
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The table `Q` of the lower family, component 0, rows 240 to 300

The component `0` of the tables `Q` subtracted from the residuals of the shifted fields of the lower
endpoint: row `m` holds the coefficients of the `β` mode `m`, slot `150 a + l` of 128 bits for the
field `a` and the angular index `l`, at `2^37`, read from the compact files
`Computation/Determinant/Data/residual-p-lower` (written by `Computation/Shifted/shifted-tables.py`;
any table is valid, the remainder check bounds it). Written by
`Computation/Shifted/remainder-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics

/-- The rows `240` to `249` of the component `0` of `Q`. -/
def qBlock0_24 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c0-24.hex")

/-- The rows `250` to `259` of the component `0` of `Q`. -/
def qBlock0_25 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c0-25.hex")

/-- The rows `260` to `269` of the component `0` of `Q`. -/
def qBlock0_26 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c0-26.hex")

/-- The rows `270` to `279` of the component `0` of `Q`. -/
def qBlock0_27 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c0-27.hex")

/-- The rows `280` to `289` of the component `0` of `Q`. -/
def qBlock0_28 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c0-28.hex")

/-- The rows `290` to `299` of the component `0` of `Q`. -/
def qBlock0_29 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c0-29.hex")

/-- The rows `300` to `300` of the component `0` of `Q`. -/
def qBlock0_30 : Binary64WordTree 1 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c0-30.hex")

/-- Row `240` of the component `0` of `Q`. -/
def qRow0_240 : ℕ :=
  nat_literal_priv% (qBlock0_24.getNat 0)

/-- Row `241` of the component `0` of `Q`. -/
def qRow0_241 : ℕ :=
  nat_literal_priv% (qBlock0_24.getNat 1)

/-- Row `242` of the component `0` of `Q`. -/
def qRow0_242 : ℕ :=
  nat_literal_priv% (qBlock0_24.getNat 2)

/-- Row `243` of the component `0` of `Q`. -/
def qRow0_243 : ℕ :=
  nat_literal_priv% (qBlock0_24.getNat 3)

/-- Row `244` of the component `0` of `Q`. -/
def qRow0_244 : ℕ :=
  nat_literal_priv% (qBlock0_24.getNat 4)

/-- Row `245` of the component `0` of `Q`. -/
def qRow0_245 : ℕ :=
  nat_literal_priv% (qBlock0_24.getNat 5)

/-- Row `246` of the component `0` of `Q`. -/
def qRow0_246 : ℕ :=
  nat_literal_priv% (qBlock0_24.getNat 6)

/-- Row `247` of the component `0` of `Q`. -/
def qRow0_247 : ℕ :=
  nat_literal_priv% (qBlock0_24.getNat 7)

/-- Row `248` of the component `0` of `Q`. -/
def qRow0_248 : ℕ :=
  nat_literal_priv% (qBlock0_24.getNat 8)

/-- Row `249` of the component `0` of `Q`. -/
def qRow0_249 : ℕ :=
  nat_literal_priv% (qBlock0_24.getNat 9)

/-- Row `250` of the component `0` of `Q`. -/
def qRow0_250 : ℕ :=
  nat_literal_priv% (qBlock0_25.getNat 0)

/-- Row `251` of the component `0` of `Q`. -/
def qRow0_251 : ℕ :=
  nat_literal_priv% (qBlock0_25.getNat 1)

/-- Row `252` of the component `0` of `Q`. -/
def qRow0_252 : ℕ :=
  nat_literal_priv% (qBlock0_25.getNat 2)

/-- Row `253` of the component `0` of `Q`. -/
def qRow0_253 : ℕ :=
  nat_literal_priv% (qBlock0_25.getNat 3)

/-- Row `254` of the component `0` of `Q`. -/
def qRow0_254 : ℕ :=
  nat_literal_priv% (qBlock0_25.getNat 4)

/-- Row `255` of the component `0` of `Q`. -/
def qRow0_255 : ℕ :=
  nat_literal_priv% (qBlock0_25.getNat 5)

/-- Row `256` of the component `0` of `Q`. -/
def qRow0_256 : ℕ :=
  nat_literal_priv% (qBlock0_25.getNat 6)

/-- Row `257` of the component `0` of `Q`. -/
def qRow0_257 : ℕ :=
  nat_literal_priv% (qBlock0_25.getNat 7)

/-- Row `258` of the component `0` of `Q`. -/
def qRow0_258 : ℕ :=
  nat_literal_priv% (qBlock0_25.getNat 8)

/-- Row `259` of the component `0` of `Q`. -/
def qRow0_259 : ℕ :=
  nat_literal_priv% (qBlock0_25.getNat 9)

/-- Row `260` of the component `0` of `Q`. -/
def qRow0_260 : ℕ :=
  nat_literal_priv% (qBlock0_26.getNat 0)

/-- Row `261` of the component `0` of `Q`. -/
def qRow0_261 : ℕ :=
  nat_literal_priv% (qBlock0_26.getNat 1)

/-- Row `262` of the component `0` of `Q`. -/
def qRow0_262 : ℕ :=
  nat_literal_priv% (qBlock0_26.getNat 2)

/-- Row `263` of the component `0` of `Q`. -/
def qRow0_263 : ℕ :=
  nat_literal_priv% (qBlock0_26.getNat 3)

/-- Row `264` of the component `0` of `Q`. -/
def qRow0_264 : ℕ :=
  nat_literal_priv% (qBlock0_26.getNat 4)

/-- Row `265` of the component `0` of `Q`. -/
def qRow0_265 : ℕ :=
  nat_literal_priv% (qBlock0_26.getNat 5)

/-- Row `266` of the component `0` of `Q`. -/
def qRow0_266 : ℕ :=
  nat_literal_priv% (qBlock0_26.getNat 6)

/-- Row `267` of the component `0` of `Q`. -/
def qRow0_267 : ℕ :=
  nat_literal_priv% (qBlock0_26.getNat 7)

/-- Row `268` of the component `0` of `Q`. -/
def qRow0_268 : ℕ :=
  nat_literal_priv% (qBlock0_26.getNat 8)

/-- Row `269` of the component `0` of `Q`. -/
def qRow0_269 : ℕ :=
  nat_literal_priv% (qBlock0_26.getNat 9)

/-- Row `270` of the component `0` of `Q`. -/
def qRow0_270 : ℕ :=
  nat_literal_priv% (qBlock0_27.getNat 0)

/-- Row `271` of the component `0` of `Q`. -/
def qRow0_271 : ℕ :=
  nat_literal_priv% (qBlock0_27.getNat 1)

/-- Row `272` of the component `0` of `Q`. -/
def qRow0_272 : ℕ :=
  nat_literal_priv% (qBlock0_27.getNat 2)

/-- Row `273` of the component `0` of `Q`. -/
def qRow0_273 : ℕ :=
  nat_literal_priv% (qBlock0_27.getNat 3)

/-- Row `274` of the component `0` of `Q`. -/
def qRow0_274 : ℕ :=
  nat_literal_priv% (qBlock0_27.getNat 4)

/-- Row `275` of the component `0` of `Q`. -/
def qRow0_275 : ℕ :=
  nat_literal_priv% (qBlock0_27.getNat 5)

/-- Row `276` of the component `0` of `Q`. -/
def qRow0_276 : ℕ :=
  nat_literal_priv% (qBlock0_27.getNat 6)

/-- Row `277` of the component `0` of `Q`. -/
def qRow0_277 : ℕ :=
  nat_literal_priv% (qBlock0_27.getNat 7)

/-- Row `278` of the component `0` of `Q`. -/
def qRow0_278 : ℕ :=
  nat_literal_priv% (qBlock0_27.getNat 8)

/-- Row `279` of the component `0` of `Q`. -/
def qRow0_279 : ℕ :=
  nat_literal_priv% (qBlock0_27.getNat 9)

/-- Row `280` of the component `0` of `Q`. -/
def qRow0_280 : ℕ :=
  nat_literal_priv% (qBlock0_28.getNat 0)

/-- Row `281` of the component `0` of `Q`. -/
def qRow0_281 : ℕ :=
  nat_literal_priv% (qBlock0_28.getNat 1)

/-- Row `282` of the component `0` of `Q`. -/
def qRow0_282 : ℕ :=
  nat_literal_priv% (qBlock0_28.getNat 2)

/-- Row `283` of the component `0` of `Q`. -/
def qRow0_283 : ℕ :=
  nat_literal_priv% (qBlock0_28.getNat 3)

/-- Row `284` of the component `0` of `Q`. -/
def qRow0_284 : ℕ :=
  nat_literal_priv% (qBlock0_28.getNat 4)

/-- Row `285` of the component `0` of `Q`. -/
def qRow0_285 : ℕ :=
  nat_literal_priv% (qBlock0_28.getNat 5)

/-- Row `286` of the component `0` of `Q`. -/
def qRow0_286 : ℕ :=
  nat_literal_priv% (qBlock0_28.getNat 6)

/-- Row `287` of the component `0` of `Q`. -/
def qRow0_287 : ℕ :=
  nat_literal_priv% (qBlock0_28.getNat 7)

/-- Row `288` of the component `0` of `Q`. -/
def qRow0_288 : ℕ :=
  nat_literal_priv% (qBlock0_28.getNat 8)

/-- Row `289` of the component `0` of `Q`. -/
def qRow0_289 : ℕ :=
  nat_literal_priv% (qBlock0_28.getNat 9)

/-- Row `290` of the component `0` of `Q`. -/
def qRow0_290 : ℕ :=
  nat_literal_priv% (qBlock0_29.getNat 0)

/-- Row `291` of the component `0` of `Q`. -/
def qRow0_291 : ℕ :=
  nat_literal_priv% (qBlock0_29.getNat 1)

/-- Row `292` of the component `0` of `Q`. -/
def qRow0_292 : ℕ :=
  nat_literal_priv% (qBlock0_29.getNat 2)

/-- Row `293` of the component `0` of `Q`. -/
def qRow0_293 : ℕ :=
  nat_literal_priv% (qBlock0_29.getNat 3)

/-- Row `294` of the component `0` of `Q`. -/
def qRow0_294 : ℕ :=
  nat_literal_priv% (qBlock0_29.getNat 4)

/-- Row `295` of the component `0` of `Q`. -/
def qRow0_295 : ℕ :=
  nat_literal_priv% (qBlock0_29.getNat 5)

/-- Row `296` of the component `0` of `Q`. -/
def qRow0_296 : ℕ :=
  nat_literal_priv% (qBlock0_29.getNat 6)

/-- Row `297` of the component `0` of `Q`. -/
def qRow0_297 : ℕ :=
  nat_literal_priv% (qBlock0_29.getNat 7)

/-- Row `298` of the component `0` of `Q`. -/
def qRow0_298 : ℕ :=
  nat_literal_priv% (qBlock0_29.getNat 8)

/-- Row `299` of the component `0` of `Q`. -/
def qRow0_299 : ℕ :=
  nat_literal_priv% (qBlock0_29.getNat 9)

/-- Row `300` of the component `0` of `Q`. -/
def qRow0_300 : ℕ :=
  nat_literal_priv% (qBlock0_30.getNat 0)

end NavierStokes.Nonuniqueness.Shifted.Lower
