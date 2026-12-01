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
# Stored data rows of the even residual kernel, source 1, rows 201 to 300

The packed data rows `evenDataFast 1 m`, `201 ≤ m < 301`, (the doubled polar stencil of the 19
stored even fields, slot `150 a + l` of 128 bits), computed during elaboration. Written by
`Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored data row `201` of the source `1`. -/
def evRow1_201 : ℕ :=
  nat_literal_priv% (evenDataFast 1 201)

/-- Stored data row `202` of the source `1`. -/
def evRow1_202 : ℕ :=
  nat_literal_priv% (evenDataFast 1 202)

/-- Stored data row `203` of the source `1`. -/
def evRow1_203 : ℕ :=
  nat_literal_priv% (evenDataFast 1 203)

/-- Stored data row `204` of the source `1`. -/
def evRow1_204 : ℕ :=
  nat_literal_priv% (evenDataFast 1 204)

/-- Stored data row `205` of the source `1`. -/
def evRow1_205 : ℕ :=
  nat_literal_priv% (evenDataFast 1 205)

/-- Stored data row `206` of the source `1`. -/
def evRow1_206 : ℕ :=
  nat_literal_priv% (evenDataFast 1 206)

/-- Stored data row `207` of the source `1`. -/
def evRow1_207 : ℕ :=
  nat_literal_priv% (evenDataFast 1 207)

/-- Stored data row `208` of the source `1`. -/
def evRow1_208 : ℕ :=
  nat_literal_priv% (evenDataFast 1 208)

/-- Stored data row `209` of the source `1`. -/
def evRow1_209 : ℕ :=
  nat_literal_priv% (evenDataFast 1 209)

/-- Stored data row `210` of the source `1`. -/
def evRow1_210 : ℕ :=
  nat_literal_priv% (evenDataFast 1 210)

/-- Stored data row `211` of the source `1`. -/
def evRow1_211 : ℕ :=
  nat_literal_priv% (evenDataFast 1 211)

/-- Stored data row `212` of the source `1`. -/
def evRow1_212 : ℕ :=
  nat_literal_priv% (evenDataFast 1 212)

/-- Stored data row `213` of the source `1`. -/
def evRow1_213 : ℕ :=
  nat_literal_priv% (evenDataFast 1 213)

/-- Stored data row `214` of the source `1`. -/
def evRow1_214 : ℕ :=
  nat_literal_priv% (evenDataFast 1 214)

/-- Stored data row `215` of the source `1`. -/
def evRow1_215 : ℕ :=
  nat_literal_priv% (evenDataFast 1 215)

/-- Stored data row `216` of the source `1`. -/
def evRow1_216 : ℕ :=
  nat_literal_priv% (evenDataFast 1 216)

/-- Stored data row `217` of the source `1`. -/
def evRow1_217 : ℕ :=
  nat_literal_priv% (evenDataFast 1 217)

/-- Stored data row `218` of the source `1`. -/
def evRow1_218 : ℕ :=
  nat_literal_priv% (evenDataFast 1 218)

/-- Stored data row `219` of the source `1`. -/
def evRow1_219 : ℕ :=
  nat_literal_priv% (evenDataFast 1 219)

/-- Stored data row `220` of the source `1`. -/
def evRow1_220 : ℕ :=
  nat_literal_priv% (evenDataFast 1 220)

/-- Stored data row `221` of the source `1`. -/
def evRow1_221 : ℕ :=
  nat_literal_priv% (evenDataFast 1 221)

/-- Stored data row `222` of the source `1`. -/
def evRow1_222 : ℕ :=
  nat_literal_priv% (evenDataFast 1 222)

/-- Stored data row `223` of the source `1`. -/
def evRow1_223 : ℕ :=
  nat_literal_priv% (evenDataFast 1 223)

/-- Stored data row `224` of the source `1`. -/
def evRow1_224 : ℕ :=
  nat_literal_priv% (evenDataFast 1 224)

/-- Stored data row `225` of the source `1`. -/
def evRow1_225 : ℕ :=
  nat_literal_priv% (evenDataFast 1 225)

/-- Stored data row `226` of the source `1`. -/
def evRow1_226 : ℕ :=
  nat_literal_priv% (evenDataFast 1 226)

/-- Stored data row `227` of the source `1`. -/
def evRow1_227 : ℕ :=
  nat_literal_priv% (evenDataFast 1 227)

/-- Stored data row `228` of the source `1`. -/
def evRow1_228 : ℕ :=
  nat_literal_priv% (evenDataFast 1 228)

/-- Stored data row `229` of the source `1`. -/
def evRow1_229 : ℕ :=
  nat_literal_priv% (evenDataFast 1 229)

/-- Stored data row `230` of the source `1`. -/
def evRow1_230 : ℕ :=
  nat_literal_priv% (evenDataFast 1 230)

/-- Stored data row `231` of the source `1`. -/
def evRow1_231 : ℕ :=
  nat_literal_priv% (evenDataFast 1 231)

/-- Stored data row `232` of the source `1`. -/
def evRow1_232 : ℕ :=
  nat_literal_priv% (evenDataFast 1 232)

/-- Stored data row `233` of the source `1`. -/
def evRow1_233 : ℕ :=
  nat_literal_priv% (evenDataFast 1 233)

/-- Stored data row `234` of the source `1`. -/
def evRow1_234 : ℕ :=
  nat_literal_priv% (evenDataFast 1 234)

/-- Stored data row `235` of the source `1`. -/
def evRow1_235 : ℕ :=
  nat_literal_priv% (evenDataFast 1 235)

/-- Stored data row `236` of the source `1`. -/
def evRow1_236 : ℕ :=
  nat_literal_priv% (evenDataFast 1 236)

/-- Stored data row `237` of the source `1`. -/
def evRow1_237 : ℕ :=
  nat_literal_priv% (evenDataFast 1 237)

/-- Stored data row `238` of the source `1`. -/
def evRow1_238 : ℕ :=
  nat_literal_priv% (evenDataFast 1 238)

/-- Stored data row `239` of the source `1`. -/
def evRow1_239 : ℕ :=
  nat_literal_priv% (evenDataFast 1 239)

/-- Stored data row `240` of the source `1`. -/
def evRow1_240 : ℕ :=
  nat_literal_priv% (evenDataFast 1 240)

/-- Stored data row `241` of the source `1`. -/
def evRow1_241 : ℕ :=
  nat_literal_priv% (evenDataFast 1 241)

/-- Stored data row `242` of the source `1`. -/
def evRow1_242 : ℕ :=
  nat_literal_priv% (evenDataFast 1 242)

/-- Stored data row `243` of the source `1`. -/
def evRow1_243 : ℕ :=
  nat_literal_priv% (evenDataFast 1 243)

/-- Stored data row `244` of the source `1`. -/
def evRow1_244 : ℕ :=
  nat_literal_priv% (evenDataFast 1 244)

/-- Stored data row `245` of the source `1`. -/
def evRow1_245 : ℕ :=
  nat_literal_priv% (evenDataFast 1 245)

/-- Stored data row `246` of the source `1`. -/
def evRow1_246 : ℕ :=
  nat_literal_priv% (evenDataFast 1 246)

/-- Stored data row `247` of the source `1`. -/
def evRow1_247 : ℕ :=
  nat_literal_priv% (evenDataFast 1 247)

/-- Stored data row `248` of the source `1`. -/
def evRow1_248 : ℕ :=
  nat_literal_priv% (evenDataFast 1 248)

/-- Stored data row `249` of the source `1`. -/
def evRow1_249 : ℕ :=
  nat_literal_priv% (evenDataFast 1 249)

/-- Stored data row `250` of the source `1`. -/
def evRow1_250 : ℕ :=
  nat_literal_priv% (evenDataFast 1 250)

/-- Stored data row `251` of the source `1`. -/
def evRow1_251 : ℕ :=
  nat_literal_priv% (evenDataFast 1 251)

/-- Stored data row `252` of the source `1`. -/
def evRow1_252 : ℕ :=
  nat_literal_priv% (evenDataFast 1 252)

/-- Stored data row `253` of the source `1`. -/
def evRow1_253 : ℕ :=
  nat_literal_priv% (evenDataFast 1 253)

/-- Stored data row `254` of the source `1`. -/
def evRow1_254 : ℕ :=
  nat_literal_priv% (evenDataFast 1 254)

/-- Stored data row `255` of the source `1`. -/
def evRow1_255 : ℕ :=
  nat_literal_priv% (evenDataFast 1 255)

/-- Stored data row `256` of the source `1`. -/
def evRow1_256 : ℕ :=
  nat_literal_priv% (evenDataFast 1 256)

/-- Stored data row `257` of the source `1`. -/
def evRow1_257 : ℕ :=
  nat_literal_priv% (evenDataFast 1 257)

/-- Stored data row `258` of the source `1`. -/
def evRow1_258 : ℕ :=
  nat_literal_priv% (evenDataFast 1 258)

/-- Stored data row `259` of the source `1`. -/
def evRow1_259 : ℕ :=
  nat_literal_priv% (evenDataFast 1 259)

/-- Stored data row `260` of the source `1`. -/
def evRow1_260 : ℕ :=
  nat_literal_priv% (evenDataFast 1 260)

/-- Stored data row `261` of the source `1`. -/
def evRow1_261 : ℕ :=
  nat_literal_priv% (evenDataFast 1 261)

/-- Stored data row `262` of the source `1`. -/
def evRow1_262 : ℕ :=
  nat_literal_priv% (evenDataFast 1 262)

/-- Stored data row `263` of the source `1`. -/
def evRow1_263 : ℕ :=
  nat_literal_priv% (evenDataFast 1 263)

/-- Stored data row `264` of the source `1`. -/
def evRow1_264 : ℕ :=
  nat_literal_priv% (evenDataFast 1 264)

/-- Stored data row `265` of the source `1`. -/
def evRow1_265 : ℕ :=
  nat_literal_priv% (evenDataFast 1 265)

/-- Stored data row `266` of the source `1`. -/
def evRow1_266 : ℕ :=
  nat_literal_priv% (evenDataFast 1 266)

/-- Stored data row `267` of the source `1`. -/
def evRow1_267 : ℕ :=
  nat_literal_priv% (evenDataFast 1 267)

/-- Stored data row `268` of the source `1`. -/
def evRow1_268 : ℕ :=
  nat_literal_priv% (evenDataFast 1 268)

/-- Stored data row `269` of the source `1`. -/
def evRow1_269 : ℕ :=
  nat_literal_priv% (evenDataFast 1 269)

/-- Stored data row `270` of the source `1`. -/
def evRow1_270 : ℕ :=
  nat_literal_priv% (evenDataFast 1 270)

/-- Stored data row `271` of the source `1`. -/
def evRow1_271 : ℕ :=
  nat_literal_priv% (evenDataFast 1 271)

/-- Stored data row `272` of the source `1`. -/
def evRow1_272 : ℕ :=
  nat_literal_priv% (evenDataFast 1 272)

/-- Stored data row `273` of the source `1`. -/
def evRow1_273 : ℕ :=
  nat_literal_priv% (evenDataFast 1 273)

/-- Stored data row `274` of the source `1`. -/
def evRow1_274 : ℕ :=
  nat_literal_priv% (evenDataFast 1 274)

/-- Stored data row `275` of the source `1`. -/
def evRow1_275 : ℕ :=
  nat_literal_priv% (evenDataFast 1 275)

/-- Stored data row `276` of the source `1`. -/
def evRow1_276 : ℕ :=
  nat_literal_priv% (evenDataFast 1 276)

/-- Stored data row `277` of the source `1`. -/
def evRow1_277 : ℕ :=
  nat_literal_priv% (evenDataFast 1 277)

/-- Stored data row `278` of the source `1`. -/
def evRow1_278 : ℕ :=
  nat_literal_priv% (evenDataFast 1 278)

/-- Stored data row `279` of the source `1`. -/
def evRow1_279 : ℕ :=
  nat_literal_priv% (evenDataFast 1 279)

/-- Stored data row `280` of the source `1`. -/
def evRow1_280 : ℕ :=
  nat_literal_priv% (evenDataFast 1 280)

/-- Stored data row `281` of the source `1`. -/
def evRow1_281 : ℕ :=
  nat_literal_priv% (evenDataFast 1 281)

/-- Stored data row `282` of the source `1`. -/
def evRow1_282 : ℕ :=
  nat_literal_priv% (evenDataFast 1 282)

/-- Stored data row `283` of the source `1`. -/
def evRow1_283 : ℕ :=
  nat_literal_priv% (evenDataFast 1 283)

/-- Stored data row `284` of the source `1`. -/
def evRow1_284 : ℕ :=
  nat_literal_priv% (evenDataFast 1 284)

/-- Stored data row `285` of the source `1`. -/
def evRow1_285 : ℕ :=
  nat_literal_priv% (evenDataFast 1 285)

/-- Stored data row `286` of the source `1`. -/
def evRow1_286 : ℕ :=
  nat_literal_priv% (evenDataFast 1 286)

/-- Stored data row `287` of the source `1`. -/
def evRow1_287 : ℕ :=
  nat_literal_priv% (evenDataFast 1 287)

/-- Stored data row `288` of the source `1`. -/
def evRow1_288 : ℕ :=
  nat_literal_priv% (evenDataFast 1 288)

/-- Stored data row `289` of the source `1`. -/
def evRow1_289 : ℕ :=
  nat_literal_priv% (evenDataFast 1 289)

/-- Stored data row `290` of the source `1`. -/
def evRow1_290 : ℕ :=
  nat_literal_priv% (evenDataFast 1 290)

/-- Stored data row `291` of the source `1`. -/
def evRow1_291 : ℕ :=
  nat_literal_priv% (evenDataFast 1 291)

/-- Stored data row `292` of the source `1`. -/
def evRow1_292 : ℕ :=
  nat_literal_priv% (evenDataFast 1 292)

/-- Stored data row `293` of the source `1`. -/
def evRow1_293 : ℕ :=
  nat_literal_priv% (evenDataFast 1 293)

/-- Stored data row `294` of the source `1`. -/
def evRow1_294 : ℕ :=
  nat_literal_priv% (evenDataFast 1 294)

/-- Stored data row `295` of the source `1`. -/
def evRow1_295 : ℕ :=
  nat_literal_priv% (evenDataFast 1 295)

/-- Stored data row `296` of the source `1`. -/
def evRow1_296 : ℕ :=
  nat_literal_priv% (evenDataFast 1 296)

/-- Stored data row `297` of the source `1`. -/
def evRow1_297 : ℕ :=
  nat_literal_priv% (evenDataFast 1 297)

/-- Stored data row `298` of the source `1`. -/
def evRow1_298 : ℕ :=
  nat_literal_priv% (evenDataFast 1 298)

/-- Stored data row `299` of the source `1`. -/
def evRow1_299 : ℕ :=
  nat_literal_priv% (evenDataFast 1 299)

/-- Stored data row `300` of the source `1`. -/
def evRow1_300 : ℕ :=
  nat_literal_priv% (evenDataFast 1 300)

end NavierStokes.Nonuniqueness.EvenResidual
