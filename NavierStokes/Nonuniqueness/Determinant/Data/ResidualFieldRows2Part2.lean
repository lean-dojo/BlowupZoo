/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.NatLiteralPrivate
public import Mathlib.Data.Nat.Notation
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Private compiled producers used by nat_literal_priv% while elaborating these tables.
import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyData -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyData -- shake: keep
import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.Family -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.Family -- shake: keep

/-!
# Stored data rows of the residual kernel, source 2, rows 201 to 300

The packed data rows `Shifted.dataFast Shifted.Zero.family 2 m`, `201 ≤ m < 301`, of the 25 stored
odd fields (slot `150 a + l` of 128 bits), computed during elaboration. They copy the energy data
rows in modules whose consumers need no other import. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- Stored data row `201` of source `2`. -/
def resFieldRow2_201 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 201)

/-- Stored data row `202` of source `2`. -/
def resFieldRow2_202 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 202)

/-- Stored data row `203` of source `2`. -/
def resFieldRow2_203 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 203)

/-- Stored data row `204` of source `2`. -/
def resFieldRow2_204 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 204)

/-- Stored data row `205` of source `2`. -/
def resFieldRow2_205 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 205)

/-- Stored data row `206` of source `2`. -/
def resFieldRow2_206 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 206)

/-- Stored data row `207` of source `2`. -/
def resFieldRow2_207 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 207)

/-- Stored data row `208` of source `2`. -/
def resFieldRow2_208 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 208)

/-- Stored data row `209` of source `2`. -/
def resFieldRow2_209 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 209)

/-- Stored data row `210` of source `2`. -/
def resFieldRow2_210 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 210)

/-- Stored data row `211` of source `2`. -/
def resFieldRow2_211 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 211)

/-- Stored data row `212` of source `2`. -/
def resFieldRow2_212 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 212)

/-- Stored data row `213` of source `2`. -/
def resFieldRow2_213 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 213)

/-- Stored data row `214` of source `2`. -/
def resFieldRow2_214 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 214)

/-- Stored data row `215` of source `2`. -/
def resFieldRow2_215 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 215)

/-- Stored data row `216` of source `2`. -/
def resFieldRow2_216 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 216)

/-- Stored data row `217` of source `2`. -/
def resFieldRow2_217 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 217)

/-- Stored data row `218` of source `2`. -/
def resFieldRow2_218 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 218)

/-- Stored data row `219` of source `2`. -/
def resFieldRow2_219 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 219)

/-- Stored data row `220` of source `2`. -/
def resFieldRow2_220 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 220)

/-- Stored data row `221` of source `2`. -/
def resFieldRow2_221 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 221)

/-- Stored data row `222` of source `2`. -/
def resFieldRow2_222 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 222)

/-- Stored data row `223` of source `2`. -/
def resFieldRow2_223 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 223)

/-- Stored data row `224` of source `2`. -/
def resFieldRow2_224 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 224)

/-- Stored data row `225` of source `2`. -/
def resFieldRow2_225 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 225)

/-- Stored data row `226` of source `2`. -/
def resFieldRow2_226 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 226)

/-- Stored data row `227` of source `2`. -/
def resFieldRow2_227 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 227)

/-- Stored data row `228` of source `2`. -/
def resFieldRow2_228 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 228)

/-- Stored data row `229` of source `2`. -/
def resFieldRow2_229 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 229)

/-- Stored data row `230` of source `2`. -/
def resFieldRow2_230 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 230)

/-- Stored data row `231` of source `2`. -/
def resFieldRow2_231 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 231)

/-- Stored data row `232` of source `2`. -/
def resFieldRow2_232 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 232)

/-- Stored data row `233` of source `2`. -/
def resFieldRow2_233 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 233)

/-- Stored data row `234` of source `2`. -/
def resFieldRow2_234 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 234)

/-- Stored data row `235` of source `2`. -/
def resFieldRow2_235 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 235)

/-- Stored data row `236` of source `2`. -/
def resFieldRow2_236 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 236)

/-- Stored data row `237` of source `2`. -/
def resFieldRow2_237 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 237)

/-- Stored data row `238` of source `2`. -/
def resFieldRow2_238 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 238)

/-- Stored data row `239` of source `2`. -/
def resFieldRow2_239 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 239)

/-- Stored data row `240` of source `2`. -/
def resFieldRow2_240 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 240)

/-- Stored data row `241` of source `2`. -/
def resFieldRow2_241 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 241)

/-- Stored data row `242` of source `2`. -/
def resFieldRow2_242 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 242)

/-- Stored data row `243` of source `2`. -/
def resFieldRow2_243 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 243)

/-- Stored data row `244` of source `2`. -/
def resFieldRow2_244 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 244)

/-- Stored data row `245` of source `2`. -/
def resFieldRow2_245 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 245)

/-- Stored data row `246` of source `2`. -/
def resFieldRow2_246 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 246)

/-- Stored data row `247` of source `2`. -/
def resFieldRow2_247 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 247)

/-- Stored data row `248` of source `2`. -/
def resFieldRow2_248 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 248)

/-- Stored data row `249` of source `2`. -/
def resFieldRow2_249 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 249)

/-- Stored data row `250` of source `2`. -/
def resFieldRow2_250 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 250)

/-- Stored data row `251` of source `2`. -/
def resFieldRow2_251 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 251)

/-- Stored data row `252` of source `2`. -/
def resFieldRow2_252 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 252)

/-- Stored data row `253` of source `2`. -/
def resFieldRow2_253 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 253)

/-- Stored data row `254` of source `2`. -/
def resFieldRow2_254 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 254)

/-- Stored data row `255` of source `2`. -/
def resFieldRow2_255 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 255)

/-- Stored data row `256` of source `2`. -/
def resFieldRow2_256 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 256)

/-- Stored data row `257` of source `2`. -/
def resFieldRow2_257 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 257)

/-- Stored data row `258` of source `2`. -/
def resFieldRow2_258 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 258)

/-- Stored data row `259` of source `2`. -/
def resFieldRow2_259 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 259)

/-- Stored data row `260` of source `2`. -/
def resFieldRow2_260 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 260)

/-- Stored data row `261` of source `2`. -/
def resFieldRow2_261 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 261)

/-- Stored data row `262` of source `2`. -/
def resFieldRow2_262 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 262)

/-- Stored data row `263` of source `2`. -/
def resFieldRow2_263 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 263)

/-- Stored data row `264` of source `2`. -/
def resFieldRow2_264 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 264)

/-- Stored data row `265` of source `2`. -/
def resFieldRow2_265 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 265)

/-- Stored data row `266` of source `2`. -/
def resFieldRow2_266 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 266)

/-- Stored data row `267` of source `2`. -/
def resFieldRow2_267 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 267)

/-- Stored data row `268` of source `2`. -/
def resFieldRow2_268 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 268)

/-- Stored data row `269` of source `2`. -/
def resFieldRow2_269 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 269)

/-- Stored data row `270` of source `2`. -/
def resFieldRow2_270 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 270)

/-- Stored data row `271` of source `2`. -/
def resFieldRow2_271 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 271)

/-- Stored data row `272` of source `2`. -/
def resFieldRow2_272 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 272)

/-- Stored data row `273` of source `2`. -/
def resFieldRow2_273 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 273)

/-- Stored data row `274` of source `2`. -/
def resFieldRow2_274 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 274)

/-- Stored data row `275` of source `2`. -/
def resFieldRow2_275 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 275)

/-- Stored data row `276` of source `2`. -/
def resFieldRow2_276 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 276)

/-- Stored data row `277` of source `2`. -/
def resFieldRow2_277 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 277)

/-- Stored data row `278` of source `2`. -/
def resFieldRow2_278 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 278)

/-- Stored data row `279` of source `2`. -/
def resFieldRow2_279 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 279)

/-- Stored data row `280` of source `2`. -/
def resFieldRow2_280 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 280)

/-- Stored data row `281` of source `2`. -/
def resFieldRow2_281 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 281)

/-- Stored data row `282` of source `2`. -/
def resFieldRow2_282 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 282)

/-- Stored data row `283` of source `2`. -/
def resFieldRow2_283 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 283)

/-- Stored data row `284` of source `2`. -/
def resFieldRow2_284 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 284)

/-- Stored data row `285` of source `2`. -/
def resFieldRow2_285 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 285)

/-- Stored data row `286` of source `2`. -/
def resFieldRow2_286 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 286)

/-- Stored data row `287` of source `2`. -/
def resFieldRow2_287 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 287)

/-- Stored data row `288` of source `2`. -/
def resFieldRow2_288 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 288)

/-- Stored data row `289` of source `2`. -/
def resFieldRow2_289 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 289)

/-- Stored data row `290` of source `2`. -/
def resFieldRow2_290 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 290)

/-- Stored data row `291` of source `2`. -/
def resFieldRow2_291 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 291)

/-- Stored data row `292` of source `2`. -/
def resFieldRow2_292 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 292)

/-- Stored data row `293` of source `2`. -/
def resFieldRow2_293 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 293)

/-- Stored data row `294` of source `2`. -/
def resFieldRow2_294 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 294)

/-- Stored data row `295` of source `2`. -/
def resFieldRow2_295 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 295)

/-- Stored data row `296` of source `2`. -/
def resFieldRow2_296 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 296)

/-- Stored data row `297` of source `2`. -/
def resFieldRow2_297 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 297)

/-- Stored data row `298` of source `2`. -/
def resFieldRow2_298 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 298)

/-- Stored data row `299` of source `2`. -/
def resFieldRow2_299 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 299)

/-- Stored data row `300` of source `2`. -/
def resFieldRow2_300 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 300)

end NavierStokes.Nonuniqueness.Determinant
