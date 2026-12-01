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
# The table `Q` of the upper family, component 1, rows 240 to 300

The component `1` of the tables `Q` subtracted from the residuals of the shifted fields of the upper
endpoint: row `m` holds the coefficients of the `β` mode `m`, slot `150 a + l` of 128 bits for the
field `a` and the angular index `l`, at `2^37`, read from the compact files
`Computation/Determinant/Data/residual-p-upper` (written by `Computation/Shifted/shifted-tables.py`;
any table is valid, the remainder check bounds it). Written by
`Computation/Shifted/remainder-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics

/-- The rows `240` to `249` of the component `1` of `Q`. -/
def qBlock1_24 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-24.hex")

/-- The rows `250` to `259` of the component `1` of `Q`. -/
def qBlock1_25 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-25.hex")

/-- The rows `260` to `269` of the component `1` of `Q`. -/
def qBlock1_26 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-26.hex")

/-- The rows `270` to `279` of the component `1` of `Q`. -/
def qBlock1_27 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-27.hex")

/-- The rows `280` to `289` of the component `1` of `Q`. -/
def qBlock1_28 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-28.hex")

/-- The rows `290` to `299` of the component `1` of `Q`. -/
def qBlock1_29 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-29.hex")

/-- The rows `300` to `300` of the component `1` of `Q`. -/
def qBlock1_30 : Binary64WordTree 1 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-30.hex")

/-- Row `240` of the component `1` of `Q`. -/
def qRow1_240 : ℕ :=
  nat_literal_priv% (qBlock1_24.getNat 0)

/-- Row `241` of the component `1` of `Q`. -/
def qRow1_241 : ℕ :=
  nat_literal_priv% (qBlock1_24.getNat 1)

/-- Row `242` of the component `1` of `Q`. -/
def qRow1_242 : ℕ :=
  nat_literal_priv% (qBlock1_24.getNat 2)

/-- Row `243` of the component `1` of `Q`. -/
def qRow1_243 : ℕ :=
  nat_literal_priv% (qBlock1_24.getNat 3)

/-- Row `244` of the component `1` of `Q`. -/
def qRow1_244 : ℕ :=
  nat_literal_priv% (qBlock1_24.getNat 4)

/-- Row `245` of the component `1` of `Q`. -/
def qRow1_245 : ℕ :=
  nat_literal_priv% (qBlock1_24.getNat 5)

/-- Row `246` of the component `1` of `Q`. -/
def qRow1_246 : ℕ :=
  nat_literal_priv% (qBlock1_24.getNat 6)

/-- Row `247` of the component `1` of `Q`. -/
def qRow1_247 : ℕ :=
  nat_literal_priv% (qBlock1_24.getNat 7)

/-- Row `248` of the component `1` of `Q`. -/
def qRow1_248 : ℕ :=
  nat_literal_priv% (qBlock1_24.getNat 8)

/-- Row `249` of the component `1` of `Q`. -/
def qRow1_249 : ℕ :=
  nat_literal_priv% (qBlock1_24.getNat 9)

/-- Row `250` of the component `1` of `Q`. -/
def qRow1_250 : ℕ :=
  nat_literal_priv% (qBlock1_25.getNat 0)

/-- Row `251` of the component `1` of `Q`. -/
def qRow1_251 : ℕ :=
  nat_literal_priv% (qBlock1_25.getNat 1)

/-- Row `252` of the component `1` of `Q`. -/
def qRow1_252 : ℕ :=
  nat_literal_priv% (qBlock1_25.getNat 2)

/-- Row `253` of the component `1` of `Q`. -/
def qRow1_253 : ℕ :=
  nat_literal_priv% (qBlock1_25.getNat 3)

/-- Row `254` of the component `1` of `Q`. -/
def qRow1_254 : ℕ :=
  nat_literal_priv% (qBlock1_25.getNat 4)

/-- Row `255` of the component `1` of `Q`. -/
def qRow1_255 : ℕ :=
  nat_literal_priv% (qBlock1_25.getNat 5)

/-- Row `256` of the component `1` of `Q`. -/
def qRow1_256 : ℕ :=
  nat_literal_priv% (qBlock1_25.getNat 6)

/-- Row `257` of the component `1` of `Q`. -/
def qRow1_257 : ℕ :=
  nat_literal_priv% (qBlock1_25.getNat 7)

/-- Row `258` of the component `1` of `Q`. -/
def qRow1_258 : ℕ :=
  nat_literal_priv% (qBlock1_25.getNat 8)

/-- Row `259` of the component `1` of `Q`. -/
def qRow1_259 : ℕ :=
  nat_literal_priv% (qBlock1_25.getNat 9)

/-- Row `260` of the component `1` of `Q`. -/
def qRow1_260 : ℕ :=
  nat_literal_priv% (qBlock1_26.getNat 0)

/-- Row `261` of the component `1` of `Q`. -/
def qRow1_261 : ℕ :=
  nat_literal_priv% (qBlock1_26.getNat 1)

/-- Row `262` of the component `1` of `Q`. -/
def qRow1_262 : ℕ :=
  nat_literal_priv% (qBlock1_26.getNat 2)

/-- Row `263` of the component `1` of `Q`. -/
def qRow1_263 : ℕ :=
  nat_literal_priv% (qBlock1_26.getNat 3)

/-- Row `264` of the component `1` of `Q`. -/
def qRow1_264 : ℕ :=
  nat_literal_priv% (qBlock1_26.getNat 4)

/-- Row `265` of the component `1` of `Q`. -/
def qRow1_265 : ℕ :=
  nat_literal_priv% (qBlock1_26.getNat 5)

/-- Row `266` of the component `1` of `Q`. -/
def qRow1_266 : ℕ :=
  nat_literal_priv% (qBlock1_26.getNat 6)

/-- Row `267` of the component `1` of `Q`. -/
def qRow1_267 : ℕ :=
  nat_literal_priv% (qBlock1_26.getNat 7)

/-- Row `268` of the component `1` of `Q`. -/
def qRow1_268 : ℕ :=
  nat_literal_priv% (qBlock1_26.getNat 8)

/-- Row `269` of the component `1` of `Q`. -/
def qRow1_269 : ℕ :=
  nat_literal_priv% (qBlock1_26.getNat 9)

/-- Row `270` of the component `1` of `Q`. -/
def qRow1_270 : ℕ :=
  nat_literal_priv% (qBlock1_27.getNat 0)

/-- Row `271` of the component `1` of `Q`. -/
def qRow1_271 : ℕ :=
  nat_literal_priv% (qBlock1_27.getNat 1)

/-- Row `272` of the component `1` of `Q`. -/
def qRow1_272 : ℕ :=
  nat_literal_priv% (qBlock1_27.getNat 2)

/-- Row `273` of the component `1` of `Q`. -/
def qRow1_273 : ℕ :=
  nat_literal_priv% (qBlock1_27.getNat 3)

/-- Row `274` of the component `1` of `Q`. -/
def qRow1_274 : ℕ :=
  nat_literal_priv% (qBlock1_27.getNat 4)

/-- Row `275` of the component `1` of `Q`. -/
def qRow1_275 : ℕ :=
  nat_literal_priv% (qBlock1_27.getNat 5)

/-- Row `276` of the component `1` of `Q`. -/
def qRow1_276 : ℕ :=
  nat_literal_priv% (qBlock1_27.getNat 6)

/-- Row `277` of the component `1` of `Q`. -/
def qRow1_277 : ℕ :=
  nat_literal_priv% (qBlock1_27.getNat 7)

/-- Row `278` of the component `1` of `Q`. -/
def qRow1_278 : ℕ :=
  nat_literal_priv% (qBlock1_27.getNat 8)

/-- Row `279` of the component `1` of `Q`. -/
def qRow1_279 : ℕ :=
  nat_literal_priv% (qBlock1_27.getNat 9)

/-- Row `280` of the component `1` of `Q`. -/
def qRow1_280 : ℕ :=
  nat_literal_priv% (qBlock1_28.getNat 0)

/-- Row `281` of the component `1` of `Q`. -/
def qRow1_281 : ℕ :=
  nat_literal_priv% (qBlock1_28.getNat 1)

/-- Row `282` of the component `1` of `Q`. -/
def qRow1_282 : ℕ :=
  nat_literal_priv% (qBlock1_28.getNat 2)

/-- Row `283` of the component `1` of `Q`. -/
def qRow1_283 : ℕ :=
  nat_literal_priv% (qBlock1_28.getNat 3)

/-- Row `284` of the component `1` of `Q`. -/
def qRow1_284 : ℕ :=
  nat_literal_priv% (qBlock1_28.getNat 4)

/-- Row `285` of the component `1` of `Q`. -/
def qRow1_285 : ℕ :=
  nat_literal_priv% (qBlock1_28.getNat 5)

/-- Row `286` of the component `1` of `Q`. -/
def qRow1_286 : ℕ :=
  nat_literal_priv% (qBlock1_28.getNat 6)

/-- Row `287` of the component `1` of `Q`. -/
def qRow1_287 : ℕ :=
  nat_literal_priv% (qBlock1_28.getNat 7)

/-- Row `288` of the component `1` of `Q`. -/
def qRow1_288 : ℕ :=
  nat_literal_priv% (qBlock1_28.getNat 8)

/-- Row `289` of the component `1` of `Q`. -/
def qRow1_289 : ℕ :=
  nat_literal_priv% (qBlock1_28.getNat 9)

/-- Row `290` of the component `1` of `Q`. -/
def qRow1_290 : ℕ :=
  nat_literal_priv% (qBlock1_29.getNat 0)

/-- Row `291` of the component `1` of `Q`. -/
def qRow1_291 : ℕ :=
  nat_literal_priv% (qBlock1_29.getNat 1)

/-- Row `292` of the component `1` of `Q`. -/
def qRow1_292 : ℕ :=
  nat_literal_priv% (qBlock1_29.getNat 2)

/-- Row `293` of the component `1` of `Q`. -/
def qRow1_293 : ℕ :=
  nat_literal_priv% (qBlock1_29.getNat 3)

/-- Row `294` of the component `1` of `Q`. -/
def qRow1_294 : ℕ :=
  nat_literal_priv% (qBlock1_29.getNat 4)

/-- Row `295` of the component `1` of `Q`. -/
def qRow1_295 : ℕ :=
  nat_literal_priv% (qBlock1_29.getNat 5)

/-- Row `296` of the component `1` of `Q`. -/
def qRow1_296 : ℕ :=
  nat_literal_priv% (qBlock1_29.getNat 6)

/-- Row `297` of the component `1` of `Q`. -/
def qRow1_297 : ℕ :=
  nat_literal_priv% (qBlock1_29.getNat 7)

/-- Row `298` of the component `1` of `Q`. -/
def qRow1_298 : ℕ :=
  nat_literal_priv% (qBlock1_29.getNat 8)

/-- Row `299` of the component `1` of `Q`. -/
def qRow1_299 : ℕ :=
  nat_literal_priv% (qBlock1_29.getNat 9)

/-- Row `300` of the component `1` of `Q`. -/
def qRow1_300 : ℕ :=
  nat_literal_priv% (qBlock1_30.getNat 0)

end NavierStokes.Nonuniqueness.Shifted.Upper
