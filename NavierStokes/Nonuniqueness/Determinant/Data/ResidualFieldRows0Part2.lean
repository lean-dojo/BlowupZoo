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
# Stored data rows of the residual kernel, source 0, rows 201 to 300

The packed data rows `Shifted.dataFast Shifted.Zero.family 0 m`, `201 ≤ m < 301`, of the 25 stored
odd fields (slot `150 a + l` of 128 bits), computed during elaboration. They copy the energy data
rows in modules whose consumers need no other import. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- Stored data row `201` of source `0`. -/
def resFieldRow0_201 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 201)

/-- Stored data row `202` of source `0`. -/
def resFieldRow0_202 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 202)

/-- Stored data row `203` of source `0`. -/
def resFieldRow0_203 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 203)

/-- Stored data row `204` of source `0`. -/
def resFieldRow0_204 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 204)

/-- Stored data row `205` of source `0`. -/
def resFieldRow0_205 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 205)

/-- Stored data row `206` of source `0`. -/
def resFieldRow0_206 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 206)

/-- Stored data row `207` of source `0`. -/
def resFieldRow0_207 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 207)

/-- Stored data row `208` of source `0`. -/
def resFieldRow0_208 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 208)

/-- Stored data row `209` of source `0`. -/
def resFieldRow0_209 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 209)

/-- Stored data row `210` of source `0`. -/
def resFieldRow0_210 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 210)

/-- Stored data row `211` of source `0`. -/
def resFieldRow0_211 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 211)

/-- Stored data row `212` of source `0`. -/
def resFieldRow0_212 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 212)

/-- Stored data row `213` of source `0`. -/
def resFieldRow0_213 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 213)

/-- Stored data row `214` of source `0`. -/
def resFieldRow0_214 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 214)

/-- Stored data row `215` of source `0`. -/
def resFieldRow0_215 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 215)

/-- Stored data row `216` of source `0`. -/
def resFieldRow0_216 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 216)

/-- Stored data row `217` of source `0`. -/
def resFieldRow0_217 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 217)

/-- Stored data row `218` of source `0`. -/
def resFieldRow0_218 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 218)

/-- Stored data row `219` of source `0`. -/
def resFieldRow0_219 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 219)

/-- Stored data row `220` of source `0`. -/
def resFieldRow0_220 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 220)

/-- Stored data row `221` of source `0`. -/
def resFieldRow0_221 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 221)

/-- Stored data row `222` of source `0`. -/
def resFieldRow0_222 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 222)

/-- Stored data row `223` of source `0`. -/
def resFieldRow0_223 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 223)

/-- Stored data row `224` of source `0`. -/
def resFieldRow0_224 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 224)

/-- Stored data row `225` of source `0`. -/
def resFieldRow0_225 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 225)

/-- Stored data row `226` of source `0`. -/
def resFieldRow0_226 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 226)

/-- Stored data row `227` of source `0`. -/
def resFieldRow0_227 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 227)

/-- Stored data row `228` of source `0`. -/
def resFieldRow0_228 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 228)

/-- Stored data row `229` of source `0`. -/
def resFieldRow0_229 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 229)

/-- Stored data row `230` of source `0`. -/
def resFieldRow0_230 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 230)

/-- Stored data row `231` of source `0`. -/
def resFieldRow0_231 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 231)

/-- Stored data row `232` of source `0`. -/
def resFieldRow0_232 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 232)

/-- Stored data row `233` of source `0`. -/
def resFieldRow0_233 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 233)

/-- Stored data row `234` of source `0`. -/
def resFieldRow0_234 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 234)

/-- Stored data row `235` of source `0`. -/
def resFieldRow0_235 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 235)

/-- Stored data row `236` of source `0`. -/
def resFieldRow0_236 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 236)

/-- Stored data row `237` of source `0`. -/
def resFieldRow0_237 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 237)

/-- Stored data row `238` of source `0`. -/
def resFieldRow0_238 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 238)

/-- Stored data row `239` of source `0`. -/
def resFieldRow0_239 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 239)

/-- Stored data row `240` of source `0`. -/
def resFieldRow0_240 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 240)

/-- Stored data row `241` of source `0`. -/
def resFieldRow0_241 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 241)

/-- Stored data row `242` of source `0`. -/
def resFieldRow0_242 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 242)

/-- Stored data row `243` of source `0`. -/
def resFieldRow0_243 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 243)

/-- Stored data row `244` of source `0`. -/
def resFieldRow0_244 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 244)

/-- Stored data row `245` of source `0`. -/
def resFieldRow0_245 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 245)

/-- Stored data row `246` of source `0`. -/
def resFieldRow0_246 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 246)

/-- Stored data row `247` of source `0`. -/
def resFieldRow0_247 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 247)

/-- Stored data row `248` of source `0`. -/
def resFieldRow0_248 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 248)

/-- Stored data row `249` of source `0`. -/
def resFieldRow0_249 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 249)

/-- Stored data row `250` of source `0`. -/
def resFieldRow0_250 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 250)

/-- Stored data row `251` of source `0`. -/
def resFieldRow0_251 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 251)

/-- Stored data row `252` of source `0`. -/
def resFieldRow0_252 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 252)

/-- Stored data row `253` of source `0`. -/
def resFieldRow0_253 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 253)

/-- Stored data row `254` of source `0`. -/
def resFieldRow0_254 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 254)

/-- Stored data row `255` of source `0`. -/
def resFieldRow0_255 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 255)

/-- Stored data row `256` of source `0`. -/
def resFieldRow0_256 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 256)

/-- Stored data row `257` of source `0`. -/
def resFieldRow0_257 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 257)

/-- Stored data row `258` of source `0`. -/
def resFieldRow0_258 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 258)

/-- Stored data row `259` of source `0`. -/
def resFieldRow0_259 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 259)

/-- Stored data row `260` of source `0`. -/
def resFieldRow0_260 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 260)

/-- Stored data row `261` of source `0`. -/
def resFieldRow0_261 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 261)

/-- Stored data row `262` of source `0`. -/
def resFieldRow0_262 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 262)

/-- Stored data row `263` of source `0`. -/
def resFieldRow0_263 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 263)

/-- Stored data row `264` of source `0`. -/
def resFieldRow0_264 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 264)

/-- Stored data row `265` of source `0`. -/
def resFieldRow0_265 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 265)

/-- Stored data row `266` of source `0`. -/
def resFieldRow0_266 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 266)

/-- Stored data row `267` of source `0`. -/
def resFieldRow0_267 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 267)

/-- Stored data row `268` of source `0`. -/
def resFieldRow0_268 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 268)

/-- Stored data row `269` of source `0`. -/
def resFieldRow0_269 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 269)

/-- Stored data row `270` of source `0`. -/
def resFieldRow0_270 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 270)

/-- Stored data row `271` of source `0`. -/
def resFieldRow0_271 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 271)

/-- Stored data row `272` of source `0`. -/
def resFieldRow0_272 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 272)

/-- Stored data row `273` of source `0`. -/
def resFieldRow0_273 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 273)

/-- Stored data row `274` of source `0`. -/
def resFieldRow0_274 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 274)

/-- Stored data row `275` of source `0`. -/
def resFieldRow0_275 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 275)

/-- Stored data row `276` of source `0`. -/
def resFieldRow0_276 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 276)

/-- Stored data row `277` of source `0`. -/
def resFieldRow0_277 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 277)

/-- Stored data row `278` of source `0`. -/
def resFieldRow0_278 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 278)

/-- Stored data row `279` of source `0`. -/
def resFieldRow0_279 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 279)

/-- Stored data row `280` of source `0`. -/
def resFieldRow0_280 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 280)

/-- Stored data row `281` of source `0`. -/
def resFieldRow0_281 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 281)

/-- Stored data row `282` of source `0`. -/
def resFieldRow0_282 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 282)

/-- Stored data row `283` of source `0`. -/
def resFieldRow0_283 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 283)

/-- Stored data row `284` of source `0`. -/
def resFieldRow0_284 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 284)

/-- Stored data row `285` of source `0`. -/
def resFieldRow0_285 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 285)

/-- Stored data row `286` of source `0`. -/
def resFieldRow0_286 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 286)

/-- Stored data row `287` of source `0`. -/
def resFieldRow0_287 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 287)

/-- Stored data row `288` of source `0`. -/
def resFieldRow0_288 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 288)

/-- Stored data row `289` of source `0`. -/
def resFieldRow0_289 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 289)

/-- Stored data row `290` of source `0`. -/
def resFieldRow0_290 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 290)

/-- Stored data row `291` of source `0`. -/
def resFieldRow0_291 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 291)

/-- Stored data row `292` of source `0`. -/
def resFieldRow0_292 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 292)

/-- Stored data row `293` of source `0`. -/
def resFieldRow0_293 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 293)

/-- Stored data row `294` of source `0`. -/
def resFieldRow0_294 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 294)

/-- Stored data row `295` of source `0`. -/
def resFieldRow0_295 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 295)

/-- Stored data row `296` of source `0`. -/
def resFieldRow0_296 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 296)

/-- Stored data row `297` of source `0`. -/
def resFieldRow0_297 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 297)

/-- Stored data row `298` of source `0`. -/
def resFieldRow0_298 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 298)

/-- Stored data row `299` of source `0`. -/
def resFieldRow0_299 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 299)

/-- Stored data row `300` of source `0`. -/
def resFieldRow0_300 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 300)

end NavierStokes.Nonuniqueness.Determinant
