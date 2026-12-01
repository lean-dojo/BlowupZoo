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
import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualPressureData -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualPressureData -- shake: keep
import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.Family -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.Family -- shake: keep

/-!
# Stored pressure rows of the residual kernel, rows 200 to 299

The packed pressure rows `Shifted.pressFast Shifted.Zero.family m`, `200 ≤ m < 300`, of the 25
stored odd fields (slot `150 a + l` of 128 bits), computed during elaboration. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored pressure row `200`. -/
def pressData_200 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 200)

/-- Stored pressure row `201`. -/
def pressData_201 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 201)

/-- Stored pressure row `202`. -/
def pressData_202 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 202)

/-- Stored pressure row `203`. -/
def pressData_203 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 203)

/-- Stored pressure row `204`. -/
def pressData_204 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 204)

/-- Stored pressure row `205`. -/
def pressData_205 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 205)

/-- Stored pressure row `206`. -/
def pressData_206 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 206)

/-- Stored pressure row `207`. -/
def pressData_207 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 207)

/-- Stored pressure row `208`. -/
def pressData_208 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 208)

/-- Stored pressure row `209`. -/
def pressData_209 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 209)

/-- Stored pressure row `210`. -/
def pressData_210 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 210)

/-- Stored pressure row `211`. -/
def pressData_211 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 211)

/-- Stored pressure row `212`. -/
def pressData_212 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 212)

/-- Stored pressure row `213`. -/
def pressData_213 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 213)

/-- Stored pressure row `214`. -/
def pressData_214 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 214)

/-- Stored pressure row `215`. -/
def pressData_215 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 215)

/-- Stored pressure row `216`. -/
def pressData_216 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 216)

/-- Stored pressure row `217`. -/
def pressData_217 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 217)

/-- Stored pressure row `218`. -/
def pressData_218 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 218)

/-- Stored pressure row `219`. -/
def pressData_219 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 219)

/-- Stored pressure row `220`. -/
def pressData_220 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 220)

/-- Stored pressure row `221`. -/
def pressData_221 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 221)

/-- Stored pressure row `222`. -/
def pressData_222 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 222)

/-- Stored pressure row `223`. -/
def pressData_223 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 223)

/-- Stored pressure row `224`. -/
def pressData_224 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 224)

/-- Stored pressure row `225`. -/
def pressData_225 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 225)

/-- Stored pressure row `226`. -/
def pressData_226 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 226)

/-- Stored pressure row `227`. -/
def pressData_227 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 227)

/-- Stored pressure row `228`. -/
def pressData_228 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 228)

/-- Stored pressure row `229`. -/
def pressData_229 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 229)

/-- Stored pressure row `230`. -/
def pressData_230 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 230)

/-- Stored pressure row `231`. -/
def pressData_231 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 231)

/-- Stored pressure row `232`. -/
def pressData_232 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 232)

/-- Stored pressure row `233`. -/
def pressData_233 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 233)

/-- Stored pressure row `234`. -/
def pressData_234 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 234)

/-- Stored pressure row `235`. -/
def pressData_235 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 235)

/-- Stored pressure row `236`. -/
def pressData_236 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 236)

/-- Stored pressure row `237`. -/
def pressData_237 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 237)

/-- Stored pressure row `238`. -/
def pressData_238 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 238)

/-- Stored pressure row `239`. -/
def pressData_239 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 239)

/-- Stored pressure row `240`. -/
def pressData_240 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 240)

/-- Stored pressure row `241`. -/
def pressData_241 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 241)

/-- Stored pressure row `242`. -/
def pressData_242 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 242)

/-- Stored pressure row `243`. -/
def pressData_243 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 243)

/-- Stored pressure row `244`. -/
def pressData_244 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 244)

/-- Stored pressure row `245`. -/
def pressData_245 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 245)

/-- Stored pressure row `246`. -/
def pressData_246 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 246)

/-- Stored pressure row `247`. -/
def pressData_247 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 247)

/-- Stored pressure row `248`. -/
def pressData_248 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 248)

/-- Stored pressure row `249`. -/
def pressData_249 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 249)

/-- Stored pressure row `250`. -/
def pressData_250 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 250)

/-- Stored pressure row `251`. -/
def pressData_251 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 251)

/-- Stored pressure row `252`. -/
def pressData_252 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 252)

/-- Stored pressure row `253`. -/
def pressData_253 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 253)

/-- Stored pressure row `254`. -/
def pressData_254 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 254)

/-- Stored pressure row `255`. -/
def pressData_255 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 255)

/-- Stored pressure row `256`. -/
def pressData_256 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 256)

/-- Stored pressure row `257`. -/
def pressData_257 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 257)

/-- Stored pressure row `258`. -/
def pressData_258 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 258)

/-- Stored pressure row `259`. -/
def pressData_259 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 259)

/-- Stored pressure row `260`. -/
def pressData_260 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 260)

/-- Stored pressure row `261`. -/
def pressData_261 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 261)

/-- Stored pressure row `262`. -/
def pressData_262 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 262)

/-- Stored pressure row `263`. -/
def pressData_263 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 263)

/-- Stored pressure row `264`. -/
def pressData_264 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 264)

/-- Stored pressure row `265`. -/
def pressData_265 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 265)

/-- Stored pressure row `266`. -/
def pressData_266 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 266)

/-- Stored pressure row `267`. -/
def pressData_267 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 267)

/-- Stored pressure row `268`. -/
def pressData_268 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 268)

/-- Stored pressure row `269`. -/
def pressData_269 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 269)

/-- Stored pressure row `270`. -/
def pressData_270 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 270)

/-- Stored pressure row `271`. -/
def pressData_271 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 271)

/-- Stored pressure row `272`. -/
def pressData_272 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 272)

/-- Stored pressure row `273`. -/
def pressData_273 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 273)

/-- Stored pressure row `274`. -/
def pressData_274 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 274)

/-- Stored pressure row `275`. -/
def pressData_275 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 275)

/-- Stored pressure row `276`. -/
def pressData_276 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 276)

/-- Stored pressure row `277`. -/
def pressData_277 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 277)

/-- Stored pressure row `278`. -/
def pressData_278 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 278)

/-- Stored pressure row `279`. -/
def pressData_279 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 279)

/-- Stored pressure row `280`. -/
def pressData_280 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 280)

/-- Stored pressure row `281`. -/
def pressData_281 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 281)

/-- Stored pressure row `282`. -/
def pressData_282 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 282)

/-- Stored pressure row `283`. -/
def pressData_283 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 283)

/-- Stored pressure row `284`. -/
def pressData_284 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 284)

/-- Stored pressure row `285`. -/
def pressData_285 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 285)

/-- Stored pressure row `286`. -/
def pressData_286 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 286)

/-- Stored pressure row `287`. -/
def pressData_287 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 287)

/-- Stored pressure row `288`. -/
def pressData_288 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 288)

/-- Stored pressure row `289`. -/
def pressData_289 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 289)

/-- Stored pressure row `290`. -/
def pressData_290 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 290)

/-- Stored pressure row `291`. -/
def pressData_291 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 291)

/-- Stored pressure row `292`. -/
def pressData_292 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 292)

/-- Stored pressure row `293`. -/
def pressData_293 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 293)

/-- Stored pressure row `294`. -/
def pressData_294 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 294)

/-- Stored pressure row `295`. -/
def pressData_295 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 295)

/-- Stored pressure row `296`. -/
def pressData_296 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 296)

/-- Stored pressure row `297`. -/
def pressData_297 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 297)

/-- Stored pressure row `298`. -/
def pressData_298 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 298)

/-- Stored pressure row `299`. -/
def pressData_299 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 299)

end NavierStokes.Nonuniqueness.Determinant
