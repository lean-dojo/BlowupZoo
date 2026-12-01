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
# The table `Q` of the upper family, component 1, rows 160 to 239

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

/-- The rows `160` to `169` of the component `1` of `Q`. -/
def qBlock1_16 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-16.hex")

/-- The rows `170` to `179` of the component `1` of `Q`. -/
def qBlock1_17 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-17.hex")

/-- The rows `180` to `189` of the component `1` of `Q`. -/
def qBlock1_18 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-18.hex")

/-- The rows `190` to `199` of the component `1` of `Q`. -/
def qBlock1_19 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-19.hex")

/-- The rows `200` to `209` of the component `1` of `Q`. -/
def qBlock1_20 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-20.hex")

/-- The rows `210` to `219` of the component `1` of `Q`. -/
def qBlock1_21 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-21.hex")

/-- The rows `220` to `229` of the component `1` of `Q`. -/
def qBlock1_22 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-22.hex")

/-- The rows `230` to `239` of the component `1` of `Q`. -/
def qBlock1_23 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-23.hex")

/-- Row `160` of the component `1` of `Q`. -/
def qRow1_160 : ℕ :=
  nat_literal_priv% (qBlock1_16.getNat 0)

/-- Row `161` of the component `1` of `Q`. -/
def qRow1_161 : ℕ :=
  nat_literal_priv% (qBlock1_16.getNat 1)

/-- Row `162` of the component `1` of `Q`. -/
def qRow1_162 : ℕ :=
  nat_literal_priv% (qBlock1_16.getNat 2)

/-- Row `163` of the component `1` of `Q`. -/
def qRow1_163 : ℕ :=
  nat_literal_priv% (qBlock1_16.getNat 3)

/-- Row `164` of the component `1` of `Q`. -/
def qRow1_164 : ℕ :=
  nat_literal_priv% (qBlock1_16.getNat 4)

/-- Row `165` of the component `1` of `Q`. -/
def qRow1_165 : ℕ :=
  nat_literal_priv% (qBlock1_16.getNat 5)

/-- Row `166` of the component `1` of `Q`. -/
def qRow1_166 : ℕ :=
  nat_literal_priv% (qBlock1_16.getNat 6)

/-- Row `167` of the component `1` of `Q`. -/
def qRow1_167 : ℕ :=
  nat_literal_priv% (qBlock1_16.getNat 7)

/-- Row `168` of the component `1` of `Q`. -/
def qRow1_168 : ℕ :=
  nat_literal_priv% (qBlock1_16.getNat 8)

/-- Row `169` of the component `1` of `Q`. -/
def qRow1_169 : ℕ :=
  nat_literal_priv% (qBlock1_16.getNat 9)

/-- Row `170` of the component `1` of `Q`. -/
def qRow1_170 : ℕ :=
  nat_literal_priv% (qBlock1_17.getNat 0)

/-- Row `171` of the component `1` of `Q`. -/
def qRow1_171 : ℕ :=
  nat_literal_priv% (qBlock1_17.getNat 1)

/-- Row `172` of the component `1` of `Q`. -/
def qRow1_172 : ℕ :=
  nat_literal_priv% (qBlock1_17.getNat 2)

/-- Row `173` of the component `1` of `Q`. -/
def qRow1_173 : ℕ :=
  nat_literal_priv% (qBlock1_17.getNat 3)

/-- Row `174` of the component `1` of `Q`. -/
def qRow1_174 : ℕ :=
  nat_literal_priv% (qBlock1_17.getNat 4)

/-- Row `175` of the component `1` of `Q`. -/
def qRow1_175 : ℕ :=
  nat_literal_priv% (qBlock1_17.getNat 5)

/-- Row `176` of the component `1` of `Q`. -/
def qRow1_176 : ℕ :=
  nat_literal_priv% (qBlock1_17.getNat 6)

/-- Row `177` of the component `1` of `Q`. -/
def qRow1_177 : ℕ :=
  nat_literal_priv% (qBlock1_17.getNat 7)

/-- Row `178` of the component `1` of `Q`. -/
def qRow1_178 : ℕ :=
  nat_literal_priv% (qBlock1_17.getNat 8)

/-- Row `179` of the component `1` of `Q`. -/
def qRow1_179 : ℕ :=
  nat_literal_priv% (qBlock1_17.getNat 9)

/-- Row `180` of the component `1` of `Q`. -/
def qRow1_180 : ℕ :=
  nat_literal_priv% (qBlock1_18.getNat 0)

/-- Row `181` of the component `1` of `Q`. -/
def qRow1_181 : ℕ :=
  nat_literal_priv% (qBlock1_18.getNat 1)

/-- Row `182` of the component `1` of `Q`. -/
def qRow1_182 : ℕ :=
  nat_literal_priv% (qBlock1_18.getNat 2)

/-- Row `183` of the component `1` of `Q`. -/
def qRow1_183 : ℕ :=
  nat_literal_priv% (qBlock1_18.getNat 3)

/-- Row `184` of the component `1` of `Q`. -/
def qRow1_184 : ℕ :=
  nat_literal_priv% (qBlock1_18.getNat 4)

/-- Row `185` of the component `1` of `Q`. -/
def qRow1_185 : ℕ :=
  nat_literal_priv% (qBlock1_18.getNat 5)

/-- Row `186` of the component `1` of `Q`. -/
def qRow1_186 : ℕ :=
  nat_literal_priv% (qBlock1_18.getNat 6)

/-- Row `187` of the component `1` of `Q`. -/
def qRow1_187 : ℕ :=
  nat_literal_priv% (qBlock1_18.getNat 7)

/-- Row `188` of the component `1` of `Q`. -/
def qRow1_188 : ℕ :=
  nat_literal_priv% (qBlock1_18.getNat 8)

/-- Row `189` of the component `1` of `Q`. -/
def qRow1_189 : ℕ :=
  nat_literal_priv% (qBlock1_18.getNat 9)

/-- Row `190` of the component `1` of `Q`. -/
def qRow1_190 : ℕ :=
  nat_literal_priv% (qBlock1_19.getNat 0)

/-- Row `191` of the component `1` of `Q`. -/
def qRow1_191 : ℕ :=
  nat_literal_priv% (qBlock1_19.getNat 1)

/-- Row `192` of the component `1` of `Q`. -/
def qRow1_192 : ℕ :=
  nat_literal_priv% (qBlock1_19.getNat 2)

/-- Row `193` of the component `1` of `Q`. -/
def qRow1_193 : ℕ :=
  nat_literal_priv% (qBlock1_19.getNat 3)

/-- Row `194` of the component `1` of `Q`. -/
def qRow1_194 : ℕ :=
  nat_literal_priv% (qBlock1_19.getNat 4)

/-- Row `195` of the component `1` of `Q`. -/
def qRow1_195 : ℕ :=
  nat_literal_priv% (qBlock1_19.getNat 5)

/-- Row `196` of the component `1` of `Q`. -/
def qRow1_196 : ℕ :=
  nat_literal_priv% (qBlock1_19.getNat 6)

/-- Row `197` of the component `1` of `Q`. -/
def qRow1_197 : ℕ :=
  nat_literal_priv% (qBlock1_19.getNat 7)

/-- Row `198` of the component `1` of `Q`. -/
def qRow1_198 : ℕ :=
  nat_literal_priv% (qBlock1_19.getNat 8)

/-- Row `199` of the component `1` of `Q`. -/
def qRow1_199 : ℕ :=
  nat_literal_priv% (qBlock1_19.getNat 9)

/-- Row `200` of the component `1` of `Q`. -/
def qRow1_200 : ℕ :=
  nat_literal_priv% (qBlock1_20.getNat 0)

/-- Row `201` of the component `1` of `Q`. -/
def qRow1_201 : ℕ :=
  nat_literal_priv% (qBlock1_20.getNat 1)

/-- Row `202` of the component `1` of `Q`. -/
def qRow1_202 : ℕ :=
  nat_literal_priv% (qBlock1_20.getNat 2)

/-- Row `203` of the component `1` of `Q`. -/
def qRow1_203 : ℕ :=
  nat_literal_priv% (qBlock1_20.getNat 3)

/-- Row `204` of the component `1` of `Q`. -/
def qRow1_204 : ℕ :=
  nat_literal_priv% (qBlock1_20.getNat 4)

/-- Row `205` of the component `1` of `Q`. -/
def qRow1_205 : ℕ :=
  nat_literal_priv% (qBlock1_20.getNat 5)

/-- Row `206` of the component `1` of `Q`. -/
def qRow1_206 : ℕ :=
  nat_literal_priv% (qBlock1_20.getNat 6)

/-- Row `207` of the component `1` of `Q`. -/
def qRow1_207 : ℕ :=
  nat_literal_priv% (qBlock1_20.getNat 7)

/-- Row `208` of the component `1` of `Q`. -/
def qRow1_208 : ℕ :=
  nat_literal_priv% (qBlock1_20.getNat 8)

/-- Row `209` of the component `1` of `Q`. -/
def qRow1_209 : ℕ :=
  nat_literal_priv% (qBlock1_20.getNat 9)

/-- Row `210` of the component `1` of `Q`. -/
def qRow1_210 : ℕ :=
  nat_literal_priv% (qBlock1_21.getNat 0)

/-- Row `211` of the component `1` of `Q`. -/
def qRow1_211 : ℕ :=
  nat_literal_priv% (qBlock1_21.getNat 1)

/-- Row `212` of the component `1` of `Q`. -/
def qRow1_212 : ℕ :=
  nat_literal_priv% (qBlock1_21.getNat 2)

/-- Row `213` of the component `1` of `Q`. -/
def qRow1_213 : ℕ :=
  nat_literal_priv% (qBlock1_21.getNat 3)

/-- Row `214` of the component `1` of `Q`. -/
def qRow1_214 : ℕ :=
  nat_literal_priv% (qBlock1_21.getNat 4)

/-- Row `215` of the component `1` of `Q`. -/
def qRow1_215 : ℕ :=
  nat_literal_priv% (qBlock1_21.getNat 5)

/-- Row `216` of the component `1` of `Q`. -/
def qRow1_216 : ℕ :=
  nat_literal_priv% (qBlock1_21.getNat 6)

/-- Row `217` of the component `1` of `Q`. -/
def qRow1_217 : ℕ :=
  nat_literal_priv% (qBlock1_21.getNat 7)

/-- Row `218` of the component `1` of `Q`. -/
def qRow1_218 : ℕ :=
  nat_literal_priv% (qBlock1_21.getNat 8)

/-- Row `219` of the component `1` of `Q`. -/
def qRow1_219 : ℕ :=
  nat_literal_priv% (qBlock1_21.getNat 9)

/-- Row `220` of the component `1` of `Q`. -/
def qRow1_220 : ℕ :=
  nat_literal_priv% (qBlock1_22.getNat 0)

/-- Row `221` of the component `1` of `Q`. -/
def qRow1_221 : ℕ :=
  nat_literal_priv% (qBlock1_22.getNat 1)

/-- Row `222` of the component `1` of `Q`. -/
def qRow1_222 : ℕ :=
  nat_literal_priv% (qBlock1_22.getNat 2)

/-- Row `223` of the component `1` of `Q`. -/
def qRow1_223 : ℕ :=
  nat_literal_priv% (qBlock1_22.getNat 3)

/-- Row `224` of the component `1` of `Q`. -/
def qRow1_224 : ℕ :=
  nat_literal_priv% (qBlock1_22.getNat 4)

/-- Row `225` of the component `1` of `Q`. -/
def qRow1_225 : ℕ :=
  nat_literal_priv% (qBlock1_22.getNat 5)

/-- Row `226` of the component `1` of `Q`. -/
def qRow1_226 : ℕ :=
  nat_literal_priv% (qBlock1_22.getNat 6)

/-- Row `227` of the component `1` of `Q`. -/
def qRow1_227 : ℕ :=
  nat_literal_priv% (qBlock1_22.getNat 7)

/-- Row `228` of the component `1` of `Q`. -/
def qRow1_228 : ℕ :=
  nat_literal_priv% (qBlock1_22.getNat 8)

/-- Row `229` of the component `1` of `Q`. -/
def qRow1_229 : ℕ :=
  nat_literal_priv% (qBlock1_22.getNat 9)

/-- Row `230` of the component `1` of `Q`. -/
def qRow1_230 : ℕ :=
  nat_literal_priv% (qBlock1_23.getNat 0)

/-- Row `231` of the component `1` of `Q`. -/
def qRow1_231 : ℕ :=
  nat_literal_priv% (qBlock1_23.getNat 1)

/-- Row `232` of the component `1` of `Q`. -/
def qRow1_232 : ℕ :=
  nat_literal_priv% (qBlock1_23.getNat 2)

/-- Row `233` of the component `1` of `Q`. -/
def qRow1_233 : ℕ :=
  nat_literal_priv% (qBlock1_23.getNat 3)

/-- Row `234` of the component `1` of `Q`. -/
def qRow1_234 : ℕ :=
  nat_literal_priv% (qBlock1_23.getNat 4)

/-- Row `235` of the component `1` of `Q`. -/
def qRow1_235 : ℕ :=
  nat_literal_priv% (qBlock1_23.getNat 5)

/-- Row `236` of the component `1` of `Q`. -/
def qRow1_236 : ℕ :=
  nat_literal_priv% (qBlock1_23.getNat 6)

/-- Row `237` of the component `1` of `Q`. -/
def qRow1_237 : ℕ :=
  nat_literal_priv% (qBlock1_23.getNat 7)

/-- Row `238` of the component `1` of `Q`. -/
def qRow1_238 : ℕ :=
  nat_literal_priv% (qBlock1_23.getNat 8)

/-- Row `239` of the component `1` of `Q`. -/
def qRow1_239 : ℕ :=
  nat_literal_priv% (qBlock1_23.getNat 9)

end NavierStokes.Nonuniqueness.Shifted.Upper
