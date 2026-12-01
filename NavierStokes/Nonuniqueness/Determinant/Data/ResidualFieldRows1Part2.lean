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
# Stored data rows of the residual kernel, source 1, rows 202 to 301

The packed data rows `Shifted.dataFast Shifted.Zero.family 1 m`, `202 ≤ m < 302`, of the 25 stored
odd fields (slot `150 a + l` of 128 bits), computed during elaboration. They copy the energy data
rows in modules whose consumers need no other import. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- Stored data row `202` of source `1`. -/
def resFieldRow1_202 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 202)

/-- Stored data row `203` of source `1`. -/
def resFieldRow1_203 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 203)

/-- Stored data row `204` of source `1`. -/
def resFieldRow1_204 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 204)

/-- Stored data row `205` of source `1`. -/
def resFieldRow1_205 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 205)

/-- Stored data row `206` of source `1`. -/
def resFieldRow1_206 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 206)

/-- Stored data row `207` of source `1`. -/
def resFieldRow1_207 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 207)

/-- Stored data row `208` of source `1`. -/
def resFieldRow1_208 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 208)

/-- Stored data row `209` of source `1`. -/
def resFieldRow1_209 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 209)

/-- Stored data row `210` of source `1`. -/
def resFieldRow1_210 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 210)

/-- Stored data row `211` of source `1`. -/
def resFieldRow1_211 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 211)

/-- Stored data row `212` of source `1`. -/
def resFieldRow1_212 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 212)

/-- Stored data row `213` of source `1`. -/
def resFieldRow1_213 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 213)

/-- Stored data row `214` of source `1`. -/
def resFieldRow1_214 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 214)

/-- Stored data row `215` of source `1`. -/
def resFieldRow1_215 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 215)

/-- Stored data row `216` of source `1`. -/
def resFieldRow1_216 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 216)

/-- Stored data row `217` of source `1`. -/
def resFieldRow1_217 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 217)

/-- Stored data row `218` of source `1`. -/
def resFieldRow1_218 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 218)

/-- Stored data row `219` of source `1`. -/
def resFieldRow1_219 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 219)

/-- Stored data row `220` of source `1`. -/
def resFieldRow1_220 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 220)

/-- Stored data row `221` of source `1`. -/
def resFieldRow1_221 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 221)

/-- Stored data row `222` of source `1`. -/
def resFieldRow1_222 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 222)

/-- Stored data row `223` of source `1`. -/
def resFieldRow1_223 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 223)

/-- Stored data row `224` of source `1`. -/
def resFieldRow1_224 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 224)

/-- Stored data row `225` of source `1`. -/
def resFieldRow1_225 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 225)

/-- Stored data row `226` of source `1`. -/
def resFieldRow1_226 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 226)

/-- Stored data row `227` of source `1`. -/
def resFieldRow1_227 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 227)

/-- Stored data row `228` of source `1`. -/
def resFieldRow1_228 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 228)

/-- Stored data row `229` of source `1`. -/
def resFieldRow1_229 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 229)

/-- Stored data row `230` of source `1`. -/
def resFieldRow1_230 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 230)

/-- Stored data row `231` of source `1`. -/
def resFieldRow1_231 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 231)

/-- Stored data row `232` of source `1`. -/
def resFieldRow1_232 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 232)

/-- Stored data row `233` of source `1`. -/
def resFieldRow1_233 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 233)

/-- Stored data row `234` of source `1`. -/
def resFieldRow1_234 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 234)

/-- Stored data row `235` of source `1`. -/
def resFieldRow1_235 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 235)

/-- Stored data row `236` of source `1`. -/
def resFieldRow1_236 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 236)

/-- Stored data row `237` of source `1`. -/
def resFieldRow1_237 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 237)

/-- Stored data row `238` of source `1`. -/
def resFieldRow1_238 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 238)

/-- Stored data row `239` of source `1`. -/
def resFieldRow1_239 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 239)

/-- Stored data row `240` of source `1`. -/
def resFieldRow1_240 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 240)

/-- Stored data row `241` of source `1`. -/
def resFieldRow1_241 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 241)

/-- Stored data row `242` of source `1`. -/
def resFieldRow1_242 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 242)

/-- Stored data row `243` of source `1`. -/
def resFieldRow1_243 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 243)

/-- Stored data row `244` of source `1`. -/
def resFieldRow1_244 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 244)

/-- Stored data row `245` of source `1`. -/
def resFieldRow1_245 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 245)

/-- Stored data row `246` of source `1`. -/
def resFieldRow1_246 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 246)

/-- Stored data row `247` of source `1`. -/
def resFieldRow1_247 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 247)

/-- Stored data row `248` of source `1`. -/
def resFieldRow1_248 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 248)

/-- Stored data row `249` of source `1`. -/
def resFieldRow1_249 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 249)

/-- Stored data row `250` of source `1`. -/
def resFieldRow1_250 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 250)

/-- Stored data row `251` of source `1`. -/
def resFieldRow1_251 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 251)

/-- Stored data row `252` of source `1`. -/
def resFieldRow1_252 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 252)

/-- Stored data row `253` of source `1`. -/
def resFieldRow1_253 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 253)

/-- Stored data row `254` of source `1`. -/
def resFieldRow1_254 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 254)

/-- Stored data row `255` of source `1`. -/
def resFieldRow1_255 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 255)

/-- Stored data row `256` of source `1`. -/
def resFieldRow1_256 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 256)

/-- Stored data row `257` of source `1`. -/
def resFieldRow1_257 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 257)

/-- Stored data row `258` of source `1`. -/
def resFieldRow1_258 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 258)

/-- Stored data row `259` of source `1`. -/
def resFieldRow1_259 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 259)

/-- Stored data row `260` of source `1`. -/
def resFieldRow1_260 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 260)

/-- Stored data row `261` of source `1`. -/
def resFieldRow1_261 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 261)

/-- Stored data row `262` of source `1`. -/
def resFieldRow1_262 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 262)

/-- Stored data row `263` of source `1`. -/
def resFieldRow1_263 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 263)

/-- Stored data row `264` of source `1`. -/
def resFieldRow1_264 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 264)

/-- Stored data row `265` of source `1`. -/
def resFieldRow1_265 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 265)

/-- Stored data row `266` of source `1`. -/
def resFieldRow1_266 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 266)

/-- Stored data row `267` of source `1`. -/
def resFieldRow1_267 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 267)

/-- Stored data row `268` of source `1`. -/
def resFieldRow1_268 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 268)

/-- Stored data row `269` of source `1`. -/
def resFieldRow1_269 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 269)

/-- Stored data row `270` of source `1`. -/
def resFieldRow1_270 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 270)

/-- Stored data row `271` of source `1`. -/
def resFieldRow1_271 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 271)

/-- Stored data row `272` of source `1`. -/
def resFieldRow1_272 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 272)

/-- Stored data row `273` of source `1`. -/
def resFieldRow1_273 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 273)

/-- Stored data row `274` of source `1`. -/
def resFieldRow1_274 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 274)

/-- Stored data row `275` of source `1`. -/
def resFieldRow1_275 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 275)

/-- Stored data row `276` of source `1`. -/
def resFieldRow1_276 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 276)

/-- Stored data row `277` of source `1`. -/
def resFieldRow1_277 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 277)

/-- Stored data row `278` of source `1`. -/
def resFieldRow1_278 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 278)

/-- Stored data row `279` of source `1`. -/
def resFieldRow1_279 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 279)

/-- Stored data row `280` of source `1`. -/
def resFieldRow1_280 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 280)

/-- Stored data row `281` of source `1`. -/
def resFieldRow1_281 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 281)

/-- Stored data row `282` of source `1`. -/
def resFieldRow1_282 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 282)

/-- Stored data row `283` of source `1`. -/
def resFieldRow1_283 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 283)

/-- Stored data row `284` of source `1`. -/
def resFieldRow1_284 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 284)

/-- Stored data row `285` of source `1`. -/
def resFieldRow1_285 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 285)

/-- Stored data row `286` of source `1`. -/
def resFieldRow1_286 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 286)

/-- Stored data row `287` of source `1`. -/
def resFieldRow1_287 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 287)

/-- Stored data row `288` of source `1`. -/
def resFieldRow1_288 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 288)

/-- Stored data row `289` of source `1`. -/
def resFieldRow1_289 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 289)

/-- Stored data row `290` of source `1`. -/
def resFieldRow1_290 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 290)

/-- Stored data row `291` of source `1`. -/
def resFieldRow1_291 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 291)

/-- Stored data row `292` of source `1`. -/
def resFieldRow1_292 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 292)

/-- Stored data row `293` of source `1`. -/
def resFieldRow1_293 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 293)

/-- Stored data row `294` of source `1`. -/
def resFieldRow1_294 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 294)

/-- Stored data row `295` of source `1`. -/
def resFieldRow1_295 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 295)

/-- Stored data row `296` of source `1`. -/
def resFieldRow1_296 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 296)

/-- Stored data row `297` of source `1`. -/
def resFieldRow1_297 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 297)

/-- Stored data row `298` of source `1`. -/
def resFieldRow1_298 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 298)

/-- Stored data row `299` of source `1`. -/
def resFieldRow1_299 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 299)

/-- Stored data row `300` of source `1`. -/
def resFieldRow1_300 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 300)

/-- Stored data row `301` of source `1`. -/
def resFieldRow1_301 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 301)

end NavierStokes.Nonuniqueness.Determinant
