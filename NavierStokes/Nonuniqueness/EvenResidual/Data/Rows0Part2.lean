/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.NatLiteralPrivate
public import Mathlib.Data.Nat.Notation
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Positivity.Finset

-- Private compiled producers used by nat_literal_priv% while elaborating these tables.
import NavierStokes.Nonuniqueness.EvenResidual.DataRows -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.DataRows -- shake: keep

/-!
# Stored data rows of the even residual kernel, source 0, rows 200 to 299

The packed data rows `evenDataFast 0 m`, `200 ≤ m < 300`, (the radial coefficients of the 19 stored
even fields, slot `150 a + l` of 128 bits), computed during elaboration. Written by
`Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored data row `200` of the source `0`. -/
def evRow0_200 : ℕ :=
  nat_literal_priv% (evenDataFast 0 200)

/-- Stored data row `201` of the source `0`. -/
def evRow0_201 : ℕ :=
  nat_literal_priv% (evenDataFast 0 201)

/-- Stored data row `202` of the source `0`. -/
def evRow0_202 : ℕ :=
  nat_literal_priv% (evenDataFast 0 202)

/-- Stored data row `203` of the source `0`. -/
def evRow0_203 : ℕ :=
  nat_literal_priv% (evenDataFast 0 203)

/-- Stored data row `204` of the source `0`. -/
def evRow0_204 : ℕ :=
  nat_literal_priv% (evenDataFast 0 204)

/-- Stored data row `205` of the source `0`. -/
def evRow0_205 : ℕ :=
  nat_literal_priv% (evenDataFast 0 205)

/-- Stored data row `206` of the source `0`. -/
def evRow0_206 : ℕ :=
  nat_literal_priv% (evenDataFast 0 206)

/-- Stored data row `207` of the source `0`. -/
def evRow0_207 : ℕ :=
  nat_literal_priv% (evenDataFast 0 207)

/-- Stored data row `208` of the source `0`. -/
def evRow0_208 : ℕ :=
  nat_literal_priv% (evenDataFast 0 208)

/-- Stored data row `209` of the source `0`. -/
def evRow0_209 : ℕ :=
  nat_literal_priv% (evenDataFast 0 209)

/-- Stored data row `210` of the source `0`. -/
def evRow0_210 : ℕ :=
  nat_literal_priv% (evenDataFast 0 210)

/-- Stored data row `211` of the source `0`. -/
def evRow0_211 : ℕ :=
  nat_literal_priv% (evenDataFast 0 211)

/-- Stored data row `212` of the source `0`. -/
def evRow0_212 : ℕ :=
  nat_literal_priv% (evenDataFast 0 212)

/-- Stored data row `213` of the source `0`. -/
def evRow0_213 : ℕ :=
  nat_literal_priv% (evenDataFast 0 213)

/-- Stored data row `214` of the source `0`. -/
def evRow0_214 : ℕ :=
  nat_literal_priv% (evenDataFast 0 214)

/-- Stored data row `215` of the source `0`. -/
def evRow0_215 : ℕ :=
  nat_literal_priv% (evenDataFast 0 215)

/-- Stored data row `216` of the source `0`. -/
def evRow0_216 : ℕ :=
  nat_literal_priv% (evenDataFast 0 216)

/-- Stored data row `217` of the source `0`. -/
def evRow0_217 : ℕ :=
  nat_literal_priv% (evenDataFast 0 217)

/-- Stored data row `218` of the source `0`. -/
def evRow0_218 : ℕ :=
  nat_literal_priv% (evenDataFast 0 218)

/-- Stored data row `219` of the source `0`. -/
def evRow0_219 : ℕ :=
  nat_literal_priv% (evenDataFast 0 219)

/-- Stored data row `220` of the source `0`. -/
def evRow0_220 : ℕ :=
  nat_literal_priv% (evenDataFast 0 220)

/-- Stored data row `221` of the source `0`. -/
def evRow0_221 : ℕ :=
  nat_literal_priv% (evenDataFast 0 221)

/-- Stored data row `222` of the source `0`. -/
def evRow0_222 : ℕ :=
  nat_literal_priv% (evenDataFast 0 222)

/-- Stored data row `223` of the source `0`. -/
def evRow0_223 : ℕ :=
  nat_literal_priv% (evenDataFast 0 223)

/-- Stored data row `224` of the source `0`. -/
def evRow0_224 : ℕ :=
  nat_literal_priv% (evenDataFast 0 224)

/-- Stored data row `225` of the source `0`. -/
def evRow0_225 : ℕ :=
  nat_literal_priv% (evenDataFast 0 225)

/-- Stored data row `226` of the source `0`. -/
def evRow0_226 : ℕ :=
  nat_literal_priv% (evenDataFast 0 226)

/-- Stored data row `227` of the source `0`. -/
def evRow0_227 : ℕ :=
  nat_literal_priv% (evenDataFast 0 227)

/-- Stored data row `228` of the source `0`. -/
def evRow0_228 : ℕ :=
  nat_literal_priv% (evenDataFast 0 228)

/-- Stored data row `229` of the source `0`. -/
def evRow0_229 : ℕ :=
  nat_literal_priv% (evenDataFast 0 229)

/-- Stored data row `230` of the source `0`. -/
def evRow0_230 : ℕ :=
  nat_literal_priv% (evenDataFast 0 230)

/-- Stored data row `231` of the source `0`. -/
def evRow0_231 : ℕ :=
  nat_literal_priv% (evenDataFast 0 231)

/-- Stored data row `232` of the source `0`. -/
def evRow0_232 : ℕ :=
  nat_literal_priv% (evenDataFast 0 232)

/-- Stored data row `233` of the source `0`. -/
def evRow0_233 : ℕ :=
  nat_literal_priv% (evenDataFast 0 233)

/-- Stored data row `234` of the source `0`. -/
def evRow0_234 : ℕ :=
  nat_literal_priv% (evenDataFast 0 234)

/-- Stored data row `235` of the source `0`. -/
def evRow0_235 : ℕ :=
  nat_literal_priv% (evenDataFast 0 235)

/-- Stored data row `236` of the source `0`. -/
def evRow0_236 : ℕ :=
  nat_literal_priv% (evenDataFast 0 236)

/-- Stored data row `237` of the source `0`. -/
def evRow0_237 : ℕ :=
  nat_literal_priv% (evenDataFast 0 237)

/-- Stored data row `238` of the source `0`. -/
def evRow0_238 : ℕ :=
  nat_literal_priv% (evenDataFast 0 238)

/-- Stored data row `239` of the source `0`. -/
def evRow0_239 : ℕ :=
  nat_literal_priv% (evenDataFast 0 239)

/-- Stored data row `240` of the source `0`. -/
def evRow0_240 : ℕ :=
  nat_literal_priv% (evenDataFast 0 240)

/-- Stored data row `241` of the source `0`. -/
def evRow0_241 : ℕ :=
  nat_literal_priv% (evenDataFast 0 241)

/-- Stored data row `242` of the source `0`. -/
def evRow0_242 : ℕ :=
  nat_literal_priv% (evenDataFast 0 242)

/-- Stored data row `243` of the source `0`. -/
def evRow0_243 : ℕ :=
  nat_literal_priv% (evenDataFast 0 243)

/-- Stored data row `244` of the source `0`. -/
def evRow0_244 : ℕ :=
  nat_literal_priv% (evenDataFast 0 244)

/-- Stored data row `245` of the source `0`. -/
def evRow0_245 : ℕ :=
  nat_literal_priv% (evenDataFast 0 245)

/-- Stored data row `246` of the source `0`. -/
def evRow0_246 : ℕ :=
  nat_literal_priv% (evenDataFast 0 246)

/-- Stored data row `247` of the source `0`. -/
def evRow0_247 : ℕ :=
  nat_literal_priv% (evenDataFast 0 247)

/-- Stored data row `248` of the source `0`. -/
def evRow0_248 : ℕ :=
  nat_literal_priv% (evenDataFast 0 248)

/-- Stored data row `249` of the source `0`. -/
def evRow0_249 : ℕ :=
  nat_literal_priv% (evenDataFast 0 249)

/-- Stored data row `250` of the source `0`. -/
def evRow0_250 : ℕ :=
  nat_literal_priv% (evenDataFast 0 250)

/-- Stored data row `251` of the source `0`. -/
def evRow0_251 : ℕ :=
  nat_literal_priv% (evenDataFast 0 251)

/-- Stored data row `252` of the source `0`. -/
def evRow0_252 : ℕ :=
  nat_literal_priv% (evenDataFast 0 252)

/-- Stored data row `253` of the source `0`. -/
def evRow0_253 : ℕ :=
  nat_literal_priv% (evenDataFast 0 253)

/-- Stored data row `254` of the source `0`. -/
def evRow0_254 : ℕ :=
  nat_literal_priv% (evenDataFast 0 254)

/-- Stored data row `255` of the source `0`. -/
def evRow0_255 : ℕ :=
  nat_literal_priv% (evenDataFast 0 255)

/-- Stored data row `256` of the source `0`. -/
def evRow0_256 : ℕ :=
  nat_literal_priv% (evenDataFast 0 256)

/-- Stored data row `257` of the source `0`. -/
def evRow0_257 : ℕ :=
  nat_literal_priv% (evenDataFast 0 257)

/-- Stored data row `258` of the source `0`. -/
def evRow0_258 : ℕ :=
  nat_literal_priv% (evenDataFast 0 258)

/-- Stored data row `259` of the source `0`. -/
def evRow0_259 : ℕ :=
  nat_literal_priv% (evenDataFast 0 259)

/-- Stored data row `260` of the source `0`. -/
def evRow0_260 : ℕ :=
  nat_literal_priv% (evenDataFast 0 260)

/-- Stored data row `261` of the source `0`. -/
def evRow0_261 : ℕ :=
  nat_literal_priv% (evenDataFast 0 261)

/-- Stored data row `262` of the source `0`. -/
def evRow0_262 : ℕ :=
  nat_literal_priv% (evenDataFast 0 262)

/-- Stored data row `263` of the source `0`. -/
def evRow0_263 : ℕ :=
  nat_literal_priv% (evenDataFast 0 263)

/-- Stored data row `264` of the source `0`. -/
def evRow0_264 : ℕ :=
  nat_literal_priv% (evenDataFast 0 264)

/-- Stored data row `265` of the source `0`. -/
def evRow0_265 : ℕ :=
  nat_literal_priv% (evenDataFast 0 265)

/-- Stored data row `266` of the source `0`. -/
def evRow0_266 : ℕ :=
  nat_literal_priv% (evenDataFast 0 266)

/-- Stored data row `267` of the source `0`. -/
def evRow0_267 : ℕ :=
  nat_literal_priv% (evenDataFast 0 267)

/-- Stored data row `268` of the source `0`. -/
def evRow0_268 : ℕ :=
  nat_literal_priv% (evenDataFast 0 268)

/-- Stored data row `269` of the source `0`. -/
def evRow0_269 : ℕ :=
  nat_literal_priv% (evenDataFast 0 269)

/-- Stored data row `270` of the source `0`. -/
def evRow0_270 : ℕ :=
  nat_literal_priv% (evenDataFast 0 270)

/-- Stored data row `271` of the source `0`. -/
def evRow0_271 : ℕ :=
  nat_literal_priv% (evenDataFast 0 271)

/-- Stored data row `272` of the source `0`. -/
def evRow0_272 : ℕ :=
  nat_literal_priv% (evenDataFast 0 272)

/-- Stored data row `273` of the source `0`. -/
def evRow0_273 : ℕ :=
  nat_literal_priv% (evenDataFast 0 273)

/-- Stored data row `274` of the source `0`. -/
def evRow0_274 : ℕ :=
  nat_literal_priv% (evenDataFast 0 274)

/-- Stored data row `275` of the source `0`. -/
def evRow0_275 : ℕ :=
  nat_literal_priv% (evenDataFast 0 275)

/-- Stored data row `276` of the source `0`. -/
def evRow0_276 : ℕ :=
  nat_literal_priv% (evenDataFast 0 276)

/-- Stored data row `277` of the source `0`. -/
def evRow0_277 : ℕ :=
  nat_literal_priv% (evenDataFast 0 277)

/-- Stored data row `278` of the source `0`. -/
def evRow0_278 : ℕ :=
  nat_literal_priv% (evenDataFast 0 278)

/-- Stored data row `279` of the source `0`. -/
def evRow0_279 : ℕ :=
  nat_literal_priv% (evenDataFast 0 279)

/-- Stored data row `280` of the source `0`. -/
def evRow0_280 : ℕ :=
  nat_literal_priv% (evenDataFast 0 280)

/-- Stored data row `281` of the source `0`. -/
def evRow0_281 : ℕ :=
  nat_literal_priv% (evenDataFast 0 281)

/-- Stored data row `282` of the source `0`. -/
def evRow0_282 : ℕ :=
  nat_literal_priv% (evenDataFast 0 282)

/-- Stored data row `283` of the source `0`. -/
def evRow0_283 : ℕ :=
  nat_literal_priv% (evenDataFast 0 283)

/-- Stored data row `284` of the source `0`. -/
def evRow0_284 : ℕ :=
  nat_literal_priv% (evenDataFast 0 284)

/-- Stored data row `285` of the source `0`. -/
def evRow0_285 : ℕ :=
  nat_literal_priv% (evenDataFast 0 285)

/-- Stored data row `286` of the source `0`. -/
def evRow0_286 : ℕ :=
  nat_literal_priv% (evenDataFast 0 286)

/-- Stored data row `287` of the source `0`. -/
def evRow0_287 : ℕ :=
  nat_literal_priv% (evenDataFast 0 287)

/-- Stored data row `288` of the source `0`. -/
def evRow0_288 : ℕ :=
  nat_literal_priv% (evenDataFast 0 288)

/-- Stored data row `289` of the source `0`. -/
def evRow0_289 : ℕ :=
  nat_literal_priv% (evenDataFast 0 289)

/-- Stored data row `290` of the source `0`. -/
def evRow0_290 : ℕ :=
  nat_literal_priv% (evenDataFast 0 290)

/-- Stored data row `291` of the source `0`. -/
def evRow0_291 : ℕ :=
  nat_literal_priv% (evenDataFast 0 291)

/-- Stored data row `292` of the source `0`. -/
def evRow0_292 : ℕ :=
  nat_literal_priv% (evenDataFast 0 292)

/-- Stored data row `293` of the source `0`. -/
def evRow0_293 : ℕ :=
  nat_literal_priv% (evenDataFast 0 293)

/-- Stored data row `294` of the source `0`. -/
def evRow0_294 : ℕ :=
  nat_literal_priv% (evenDataFast 0 294)

/-- Stored data row `295` of the source `0`. -/
def evRow0_295 : ℕ :=
  nat_literal_priv% (evenDataFast 0 295)

/-- Stored data row `296` of the source `0`. -/
def evRow0_296 : ℕ :=
  nat_literal_priv% (evenDataFast 0 296)

/-- Stored data row `297` of the source `0`. -/
def evRow0_297 : ℕ :=
  nat_literal_priv% (evenDataFast 0 297)

/-- Stored data row `298` of the source `0`. -/
def evRow0_298 : ℕ :=
  nat_literal_priv% (evenDataFast 0 298)

/-- Stored data row `299` of the source `0`. -/
def evRow0_299 : ℕ :=
  nat_literal_priv% (evenDataFast 0 299)

end NavierStokes.Nonuniqueness.EvenResidual
