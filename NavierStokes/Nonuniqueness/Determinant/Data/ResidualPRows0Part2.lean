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
# The subtracted table `P` of the residual kernel, component 0, rows 160 to 239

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

/-- The rows `160` to `169` of the component `0` of `P` at `2^28`. -/
def resPBlock0_16 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-16.hex")

/-- Row `160` of the component `0` of `P` at `2^37`. -/
def resPRow0_160 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_16.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `161` of the component `0` of `P` at `2^37`. -/
def resPRow0_161 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_16.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `162` of the component `0` of `P` at `2^37`. -/
def resPRow0_162 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_16.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `163` of the component `0` of `P` at `2^37`. -/
def resPRow0_163 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_16.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `164` of the component `0` of `P` at `2^37`. -/
def resPRow0_164 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_16.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `165` of the component `0` of `P` at `2^37`. -/
def resPRow0_165 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_16.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `166` of the component `0` of `P` at `2^37`. -/
def resPRow0_166 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_16.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `167` of the component `0` of `P` at `2^37`. -/
def resPRow0_167 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_16.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `168` of the component `0` of `P` at `2^37`. -/
def resPRow0_168 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_16.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `169` of the component `0` of `P` at `2^37`. -/
def resPRow0_169 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_16.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `170` to `179` of the component `0` of `P` at `2^28`. -/
def resPBlock0_17 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-17.hex")

/-- Row `170` of the component `0` of `P` at `2^37`. -/
def resPRow0_170 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_17.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `171` of the component `0` of `P` at `2^37`. -/
def resPRow0_171 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_17.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `172` of the component `0` of `P` at `2^37`. -/
def resPRow0_172 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_17.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `173` of the component `0` of `P` at `2^37`. -/
def resPRow0_173 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_17.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `174` of the component `0` of `P` at `2^37`. -/
def resPRow0_174 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_17.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `175` of the component `0` of `P` at `2^37`. -/
def resPRow0_175 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_17.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `176` of the component `0` of `P` at `2^37`. -/
def resPRow0_176 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_17.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `177` of the component `0` of `P` at `2^37`. -/
def resPRow0_177 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_17.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `178` of the component `0` of `P` at `2^37`. -/
def resPRow0_178 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_17.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `179` of the component `0` of `P` at `2^37`. -/
def resPRow0_179 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_17.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `180` to `189` of the component `0` of `P` at `2^28`. -/
def resPBlock0_18 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-18.hex")

/-- Row `180` of the component `0` of `P` at `2^37`. -/
def resPRow0_180 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_18.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `181` of the component `0` of `P` at `2^37`. -/
def resPRow0_181 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_18.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `182` of the component `0` of `P` at `2^37`. -/
def resPRow0_182 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_18.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `183` of the component `0` of `P` at `2^37`. -/
def resPRow0_183 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_18.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `184` of the component `0` of `P` at `2^37`. -/
def resPRow0_184 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_18.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `185` of the component `0` of `P` at `2^37`. -/
def resPRow0_185 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_18.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `186` of the component `0` of `P` at `2^37`. -/
def resPRow0_186 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_18.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `187` of the component `0` of `P` at `2^37`. -/
def resPRow0_187 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_18.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `188` of the component `0` of `P` at `2^37`. -/
def resPRow0_188 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_18.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `189` of the component `0` of `P` at `2^37`. -/
def resPRow0_189 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_18.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `190` to `199` of the component `0` of `P` at `2^28`. -/
def resPBlock0_19 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-19.hex")

/-- Row `190` of the component `0` of `P` at `2^37`. -/
def resPRow0_190 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_19.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `191` of the component `0` of `P` at `2^37`. -/
def resPRow0_191 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_19.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `192` of the component `0` of `P` at `2^37`. -/
def resPRow0_192 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_19.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `193` of the component `0` of `P` at `2^37`. -/
def resPRow0_193 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_19.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `194` of the component `0` of `P` at `2^37`. -/
def resPRow0_194 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_19.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `195` of the component `0` of `P` at `2^37`. -/
def resPRow0_195 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_19.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `196` of the component `0` of `P` at `2^37`. -/
def resPRow0_196 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_19.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `197` of the component `0` of `P` at `2^37`. -/
def resPRow0_197 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_19.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `198` of the component `0` of `P` at `2^37`. -/
def resPRow0_198 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_19.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `199` of the component `0` of `P` at `2^37`. -/
def resPRow0_199 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_19.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `200` to `209` of the component `0` of `P` at `2^28`. -/
def resPBlock0_20 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-20.hex")

/-- Row `200` of the component `0` of `P` at `2^37`. -/
def resPRow0_200 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_20.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `201` of the component `0` of `P` at `2^37`. -/
def resPRow0_201 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_20.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `202` of the component `0` of `P` at `2^37`. -/
def resPRow0_202 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_20.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `203` of the component `0` of `P` at `2^37`. -/
def resPRow0_203 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_20.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `204` of the component `0` of `P` at `2^37`. -/
def resPRow0_204 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_20.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `205` of the component `0` of `P` at `2^37`. -/
def resPRow0_205 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_20.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `206` of the component `0` of `P` at `2^37`. -/
def resPRow0_206 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_20.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `207` of the component `0` of `P` at `2^37`. -/
def resPRow0_207 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_20.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `208` of the component `0` of `P` at `2^37`. -/
def resPRow0_208 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_20.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `209` of the component `0` of `P` at `2^37`. -/
def resPRow0_209 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_20.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `210` to `219` of the component `0` of `P` at `2^28`. -/
def resPBlock0_21 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-21.hex")

/-- Row `210` of the component `0` of `P` at `2^37`. -/
def resPRow0_210 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_21.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `211` of the component `0` of `P` at `2^37`. -/
def resPRow0_211 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_21.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `212` of the component `0` of `P` at `2^37`. -/
def resPRow0_212 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_21.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `213` of the component `0` of `P` at `2^37`. -/
def resPRow0_213 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_21.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `214` of the component `0` of `P` at `2^37`. -/
def resPRow0_214 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_21.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `215` of the component `0` of `P` at `2^37`. -/
def resPRow0_215 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_21.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `216` of the component `0` of `P` at `2^37`. -/
def resPRow0_216 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_21.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `217` of the component `0` of `P` at `2^37`. -/
def resPRow0_217 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_21.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `218` of the component `0` of `P` at `2^37`. -/
def resPRow0_218 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_21.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `219` of the component `0` of `P` at `2^37`. -/
def resPRow0_219 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_21.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `220` to `229` of the component `0` of `P` at `2^28`. -/
def resPBlock0_22 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-22.hex")

/-- Row `220` of the component `0` of `P` at `2^37`. -/
def resPRow0_220 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_22.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `221` of the component `0` of `P` at `2^37`. -/
def resPRow0_221 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_22.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `222` of the component `0` of `P` at `2^37`. -/
def resPRow0_222 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_22.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `223` of the component `0` of `P` at `2^37`. -/
def resPRow0_223 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_22.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `224` of the component `0` of `P` at `2^37`. -/
def resPRow0_224 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_22.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `225` of the component `0` of `P` at `2^37`. -/
def resPRow0_225 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_22.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `226` of the component `0` of `P` at `2^37`. -/
def resPRow0_226 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_22.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `227` of the component `0` of `P` at `2^37`. -/
def resPRow0_227 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_22.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `228` of the component `0` of `P` at `2^37`. -/
def resPRow0_228 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_22.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `229` of the component `0` of `P` at `2^37`. -/
def resPRow0_229 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_22.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `230` to `239` of the component `0` of `P` at `2^28`. -/
def resPBlock0_23 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-23.hex")

/-- Row `230` of the component `0` of `P` at `2^37`. -/
def resPRow0_230 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_23.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `231` of the component `0` of `P` at `2^37`. -/
def resPRow0_231 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_23.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `232` of the component `0` of `P` at `2^37`. -/
def resPRow0_232 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_23.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `233` of the component `0` of `P` at `2^37`. -/
def resPRow0_233 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_23.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `234` of the component `0` of `P` at `2^37`. -/
def resPRow0_234 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_23.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `235` of the component `0` of `P` at `2^37`. -/
def resPRow0_235 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_23.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `236` of the component `0` of `P` at `2^37`. -/
def resPRow0_236 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_23.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `237` of the component `0` of `P` at `2^37`. -/
def resPRow0_237 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_23.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `238` of the component `0` of `P` at `2^37`. -/
def resPRow0_238 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_23.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `239` of the component `0` of `P` at `2^37`. -/
def resPRow0_239 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_23.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

end NavierStokes.Nonuniqueness.Determinant
