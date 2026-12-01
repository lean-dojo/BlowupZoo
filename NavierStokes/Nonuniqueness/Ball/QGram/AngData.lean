/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Kernel
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Kernel


/-!
# The angular rows of the Gram kernel

The two-sided rows `angRowZ false l` (`S_l`) and `angRowZ true l` (`S_l'`), `l < 100`, as biased
natural literals computed during elaboration, and the kernel check that they are the rows.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics


/-- The row `angRowZ false 0` plus the bias. -/
def angCosLit0 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 0) (zBias 128 199)))

/-- The row `angRowZ true 0` plus the bias. -/
def angSinLit0 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 0) (zBias 128 199)))

/-- The row `angRowZ false 1` plus the bias. -/
def angCosLit1 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 1) (zBias 128 199)))

/-- The row `angRowZ true 1` plus the bias. -/
def angSinLit1 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 1) (zBias 128 199)))

/-- The row `angRowZ false 2` plus the bias. -/
def angCosLit2 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 2) (zBias 128 199)))

/-- The row `angRowZ true 2` plus the bias. -/
def angSinLit2 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 2) (zBias 128 199)))

/-- The row `angRowZ false 3` plus the bias. -/
def angCosLit3 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 3) (zBias 128 199)))

/-- The row `angRowZ true 3` plus the bias. -/
def angSinLit3 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 3) (zBias 128 199)))

/-- The row `angRowZ false 4` plus the bias. -/
def angCosLit4 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 4) (zBias 128 199)))

/-- The row `angRowZ true 4` plus the bias. -/
def angSinLit4 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 4) (zBias 128 199)))

/-- The row `angRowZ false 5` plus the bias. -/
def angCosLit5 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 5) (zBias 128 199)))

/-- The row `angRowZ true 5` plus the bias. -/
def angSinLit5 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 5) (zBias 128 199)))

/-- The row `angRowZ false 6` plus the bias. -/
def angCosLit6 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 6) (zBias 128 199)))

/-- The row `angRowZ true 6` plus the bias. -/
def angSinLit6 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 6) (zBias 128 199)))

/-- The row `angRowZ false 7` plus the bias. -/
def angCosLit7 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 7) (zBias 128 199)))

/-- The row `angRowZ true 7` plus the bias. -/
def angSinLit7 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 7) (zBias 128 199)))

/-- The row `angRowZ false 8` plus the bias. -/
def angCosLit8 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 8) (zBias 128 199)))

/-- The row `angRowZ true 8` plus the bias. -/
def angSinLit8 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 8) (zBias 128 199)))

/-- The row `angRowZ false 9` plus the bias. -/
def angCosLit9 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 9) (zBias 128 199)))

/-- The row `angRowZ true 9` plus the bias. -/
def angSinLit9 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 9) (zBias 128 199)))

/-- The row `angRowZ false 10` plus the bias. -/
def angCosLit10 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 10) (zBias 128 199)))

/-- The row `angRowZ true 10` plus the bias. -/
def angSinLit10 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 10) (zBias 128 199)))

/-- The row `angRowZ false 11` plus the bias. -/
def angCosLit11 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 11) (zBias 128 199)))

/-- The row `angRowZ true 11` plus the bias. -/
def angSinLit11 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 11) (zBias 128 199)))

/-- The row `angRowZ false 12` plus the bias. -/
def angCosLit12 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 12) (zBias 128 199)))

/-- The row `angRowZ true 12` plus the bias. -/
def angSinLit12 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 12) (zBias 128 199)))

/-- The row `angRowZ false 13` plus the bias. -/
def angCosLit13 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 13) (zBias 128 199)))

/-- The row `angRowZ true 13` plus the bias. -/
def angSinLit13 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 13) (zBias 128 199)))

/-- The row `angRowZ false 14` plus the bias. -/
def angCosLit14 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 14) (zBias 128 199)))

/-- The row `angRowZ true 14` plus the bias. -/
def angSinLit14 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 14) (zBias 128 199)))

/-- The row `angRowZ false 15` plus the bias. -/
def angCosLit15 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 15) (zBias 128 199)))

/-- The row `angRowZ true 15` plus the bias. -/
def angSinLit15 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 15) (zBias 128 199)))

/-- The row `angRowZ false 16` plus the bias. -/
def angCosLit16 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 16) (zBias 128 199)))

/-- The row `angRowZ true 16` plus the bias. -/
def angSinLit16 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 16) (zBias 128 199)))

/-- The row `angRowZ false 17` plus the bias. -/
def angCosLit17 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 17) (zBias 128 199)))

/-- The row `angRowZ true 17` plus the bias. -/
def angSinLit17 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 17) (zBias 128 199)))

/-- The row `angRowZ false 18` plus the bias. -/
def angCosLit18 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 18) (zBias 128 199)))

/-- The row `angRowZ true 18` plus the bias. -/
def angSinLit18 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 18) (zBias 128 199)))

/-- The row `angRowZ false 19` plus the bias. -/
def angCosLit19 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 19) (zBias 128 199)))

/-- The row `angRowZ true 19` plus the bias. -/
def angSinLit19 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 19) (zBias 128 199)))

/-- The row `angRowZ false 20` plus the bias. -/
def angCosLit20 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 20) (zBias 128 199)))

/-- The row `angRowZ true 20` plus the bias. -/
def angSinLit20 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 20) (zBias 128 199)))

/-- The row `angRowZ false 21` plus the bias. -/
def angCosLit21 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 21) (zBias 128 199)))

/-- The row `angRowZ true 21` plus the bias. -/
def angSinLit21 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 21) (zBias 128 199)))

/-- The row `angRowZ false 22` plus the bias. -/
def angCosLit22 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 22) (zBias 128 199)))

/-- The row `angRowZ true 22` plus the bias. -/
def angSinLit22 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 22) (zBias 128 199)))

/-- The row `angRowZ false 23` plus the bias. -/
def angCosLit23 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 23) (zBias 128 199)))

/-- The row `angRowZ true 23` plus the bias. -/
def angSinLit23 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 23) (zBias 128 199)))

/-- The row `angRowZ false 24` plus the bias. -/
def angCosLit24 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 24) (zBias 128 199)))

/-- The row `angRowZ true 24` plus the bias. -/
def angSinLit24 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 24) (zBias 128 199)))

/-- The row `angRowZ false 25` plus the bias. -/
def angCosLit25 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 25) (zBias 128 199)))

/-- The row `angRowZ true 25` plus the bias. -/
def angSinLit25 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 25) (zBias 128 199)))

/-- The row `angRowZ false 26` plus the bias. -/
def angCosLit26 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 26) (zBias 128 199)))

/-- The row `angRowZ true 26` plus the bias. -/
def angSinLit26 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 26) (zBias 128 199)))

/-- The row `angRowZ false 27` plus the bias. -/
def angCosLit27 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 27) (zBias 128 199)))

/-- The row `angRowZ true 27` plus the bias. -/
def angSinLit27 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 27) (zBias 128 199)))

/-- The row `angRowZ false 28` plus the bias. -/
def angCosLit28 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 28) (zBias 128 199)))

/-- The row `angRowZ true 28` plus the bias. -/
def angSinLit28 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 28) (zBias 128 199)))

/-- The row `angRowZ false 29` plus the bias. -/
def angCosLit29 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 29) (zBias 128 199)))

/-- The row `angRowZ true 29` plus the bias. -/
def angSinLit29 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 29) (zBias 128 199)))

/-- The row `angRowZ false 30` plus the bias. -/
def angCosLit30 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 30) (zBias 128 199)))

/-- The row `angRowZ true 30` plus the bias. -/
def angSinLit30 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 30) (zBias 128 199)))

/-- The row `angRowZ false 31` plus the bias. -/
def angCosLit31 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 31) (zBias 128 199)))

/-- The row `angRowZ true 31` plus the bias. -/
def angSinLit31 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 31) (zBias 128 199)))

/-- The row `angRowZ false 32` plus the bias. -/
def angCosLit32 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 32) (zBias 128 199)))

/-- The row `angRowZ true 32` plus the bias. -/
def angSinLit32 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 32) (zBias 128 199)))

/-- The row `angRowZ false 33` plus the bias. -/
def angCosLit33 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 33) (zBias 128 199)))

/-- The row `angRowZ true 33` plus the bias. -/
def angSinLit33 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 33) (zBias 128 199)))

/-- The row `angRowZ false 34` plus the bias. -/
def angCosLit34 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 34) (zBias 128 199)))

/-- The row `angRowZ true 34` plus the bias. -/
def angSinLit34 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 34) (zBias 128 199)))

/-- The row `angRowZ false 35` plus the bias. -/
def angCosLit35 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 35) (zBias 128 199)))

/-- The row `angRowZ true 35` plus the bias. -/
def angSinLit35 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 35) (zBias 128 199)))

/-- The row `angRowZ false 36` plus the bias. -/
def angCosLit36 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 36) (zBias 128 199)))

/-- The row `angRowZ true 36` plus the bias. -/
def angSinLit36 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 36) (zBias 128 199)))

/-- The row `angRowZ false 37` plus the bias. -/
def angCosLit37 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 37) (zBias 128 199)))

/-- The row `angRowZ true 37` plus the bias. -/
def angSinLit37 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 37) (zBias 128 199)))

/-- The row `angRowZ false 38` plus the bias. -/
def angCosLit38 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 38) (zBias 128 199)))

/-- The row `angRowZ true 38` plus the bias. -/
def angSinLit38 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 38) (zBias 128 199)))

/-- The row `angRowZ false 39` plus the bias. -/
def angCosLit39 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 39) (zBias 128 199)))

/-- The row `angRowZ true 39` plus the bias. -/
def angSinLit39 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 39) (zBias 128 199)))

/-- The row `angRowZ false 40` plus the bias. -/
def angCosLit40 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 40) (zBias 128 199)))

/-- The row `angRowZ true 40` plus the bias. -/
def angSinLit40 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 40) (zBias 128 199)))

/-- The row `angRowZ false 41` plus the bias. -/
def angCosLit41 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 41) (zBias 128 199)))

/-- The row `angRowZ true 41` plus the bias. -/
def angSinLit41 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 41) (zBias 128 199)))

/-- The row `angRowZ false 42` plus the bias. -/
def angCosLit42 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 42) (zBias 128 199)))

/-- The row `angRowZ true 42` plus the bias. -/
def angSinLit42 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 42) (zBias 128 199)))

/-- The row `angRowZ false 43` plus the bias. -/
def angCosLit43 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 43) (zBias 128 199)))

/-- The row `angRowZ true 43` plus the bias. -/
def angSinLit43 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 43) (zBias 128 199)))

/-- The row `angRowZ false 44` plus the bias. -/
def angCosLit44 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 44) (zBias 128 199)))

/-- The row `angRowZ true 44` plus the bias. -/
def angSinLit44 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 44) (zBias 128 199)))

/-- The row `angRowZ false 45` plus the bias. -/
def angCosLit45 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 45) (zBias 128 199)))

/-- The row `angRowZ true 45` plus the bias. -/
def angSinLit45 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 45) (zBias 128 199)))

/-- The row `angRowZ false 46` plus the bias. -/
def angCosLit46 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 46) (zBias 128 199)))

/-- The row `angRowZ true 46` plus the bias. -/
def angSinLit46 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 46) (zBias 128 199)))

/-- The row `angRowZ false 47` plus the bias. -/
def angCosLit47 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 47) (zBias 128 199)))

/-- The row `angRowZ true 47` plus the bias. -/
def angSinLit47 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 47) (zBias 128 199)))

/-- The row `angRowZ false 48` plus the bias. -/
def angCosLit48 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 48) (zBias 128 199)))

/-- The row `angRowZ true 48` plus the bias. -/
def angSinLit48 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 48) (zBias 128 199)))

/-- The row `angRowZ false 49` plus the bias. -/
def angCosLit49 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 49) (zBias 128 199)))

/-- The row `angRowZ true 49` plus the bias. -/
def angSinLit49 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 49) (zBias 128 199)))

/-- The row `angRowZ false 50` plus the bias. -/
def angCosLit50 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 50) (zBias 128 199)))

/-- The row `angRowZ true 50` plus the bias. -/
def angSinLit50 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 50) (zBias 128 199)))

/-- The row `angRowZ false 51` plus the bias. -/
def angCosLit51 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 51) (zBias 128 199)))

/-- The row `angRowZ true 51` plus the bias. -/
def angSinLit51 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 51) (zBias 128 199)))

/-- The row `angRowZ false 52` plus the bias. -/
def angCosLit52 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 52) (zBias 128 199)))

/-- The row `angRowZ true 52` plus the bias. -/
def angSinLit52 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 52) (zBias 128 199)))

/-- The row `angRowZ false 53` plus the bias. -/
def angCosLit53 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 53) (zBias 128 199)))

/-- The row `angRowZ true 53` plus the bias. -/
def angSinLit53 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 53) (zBias 128 199)))

/-- The row `angRowZ false 54` plus the bias. -/
def angCosLit54 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 54) (zBias 128 199)))

/-- The row `angRowZ true 54` plus the bias. -/
def angSinLit54 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 54) (zBias 128 199)))

/-- The row `angRowZ false 55` plus the bias. -/
def angCosLit55 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 55) (zBias 128 199)))

/-- The row `angRowZ true 55` plus the bias. -/
def angSinLit55 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 55) (zBias 128 199)))

/-- The row `angRowZ false 56` plus the bias. -/
def angCosLit56 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 56) (zBias 128 199)))

/-- The row `angRowZ true 56` plus the bias. -/
def angSinLit56 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 56) (zBias 128 199)))

/-- The row `angRowZ false 57` plus the bias. -/
def angCosLit57 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 57) (zBias 128 199)))

/-- The row `angRowZ true 57` plus the bias. -/
def angSinLit57 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 57) (zBias 128 199)))

/-- The row `angRowZ false 58` plus the bias. -/
def angCosLit58 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 58) (zBias 128 199)))

/-- The row `angRowZ true 58` plus the bias. -/
def angSinLit58 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 58) (zBias 128 199)))

/-- The row `angRowZ false 59` plus the bias. -/
def angCosLit59 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 59) (zBias 128 199)))

/-- The row `angRowZ true 59` plus the bias. -/
def angSinLit59 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 59) (zBias 128 199)))

/-- The row `angRowZ false 60` plus the bias. -/
def angCosLit60 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 60) (zBias 128 199)))

/-- The row `angRowZ true 60` plus the bias. -/
def angSinLit60 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 60) (zBias 128 199)))

/-- The row `angRowZ false 61` plus the bias. -/
def angCosLit61 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 61) (zBias 128 199)))

/-- The row `angRowZ true 61` plus the bias. -/
def angSinLit61 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 61) (zBias 128 199)))

/-- The row `angRowZ false 62` plus the bias. -/
def angCosLit62 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 62) (zBias 128 199)))

/-- The row `angRowZ true 62` plus the bias. -/
def angSinLit62 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 62) (zBias 128 199)))

/-- The row `angRowZ false 63` plus the bias. -/
def angCosLit63 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 63) (zBias 128 199)))

/-- The row `angRowZ true 63` plus the bias. -/
def angSinLit63 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 63) (zBias 128 199)))

/-- The row `angRowZ false 64` plus the bias. -/
def angCosLit64 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 64) (zBias 128 199)))

/-- The row `angRowZ true 64` plus the bias. -/
def angSinLit64 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 64) (zBias 128 199)))

/-- The row `angRowZ false 65` plus the bias. -/
def angCosLit65 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 65) (zBias 128 199)))

/-- The row `angRowZ true 65` plus the bias. -/
def angSinLit65 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 65) (zBias 128 199)))

/-- The row `angRowZ false 66` plus the bias. -/
def angCosLit66 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 66) (zBias 128 199)))

/-- The row `angRowZ true 66` plus the bias. -/
def angSinLit66 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 66) (zBias 128 199)))

/-- The row `angRowZ false 67` plus the bias. -/
def angCosLit67 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 67) (zBias 128 199)))

/-- The row `angRowZ true 67` plus the bias. -/
def angSinLit67 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 67) (zBias 128 199)))

/-- The row `angRowZ false 68` plus the bias. -/
def angCosLit68 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 68) (zBias 128 199)))

/-- The row `angRowZ true 68` plus the bias. -/
def angSinLit68 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 68) (zBias 128 199)))

/-- The row `angRowZ false 69` plus the bias. -/
def angCosLit69 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 69) (zBias 128 199)))

/-- The row `angRowZ true 69` plus the bias. -/
def angSinLit69 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 69) (zBias 128 199)))

/-- The row `angRowZ false 70` plus the bias. -/
def angCosLit70 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 70) (zBias 128 199)))

/-- The row `angRowZ true 70` plus the bias. -/
def angSinLit70 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 70) (zBias 128 199)))

/-- The row `angRowZ false 71` plus the bias. -/
def angCosLit71 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 71) (zBias 128 199)))

/-- The row `angRowZ true 71` plus the bias. -/
def angSinLit71 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 71) (zBias 128 199)))

/-- The row `angRowZ false 72` plus the bias. -/
def angCosLit72 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 72) (zBias 128 199)))

/-- The row `angRowZ true 72` plus the bias. -/
def angSinLit72 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 72) (zBias 128 199)))

/-- The row `angRowZ false 73` plus the bias. -/
def angCosLit73 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 73) (zBias 128 199)))

/-- The row `angRowZ true 73` plus the bias. -/
def angSinLit73 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 73) (zBias 128 199)))

/-- The row `angRowZ false 74` plus the bias. -/
def angCosLit74 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 74) (zBias 128 199)))

/-- The row `angRowZ true 74` plus the bias. -/
def angSinLit74 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 74) (zBias 128 199)))

/-- The row `angRowZ false 75` plus the bias. -/
def angCosLit75 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 75) (zBias 128 199)))

/-- The row `angRowZ true 75` plus the bias. -/
def angSinLit75 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 75) (zBias 128 199)))

/-- The row `angRowZ false 76` plus the bias. -/
def angCosLit76 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 76) (zBias 128 199)))

/-- The row `angRowZ true 76` plus the bias. -/
def angSinLit76 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 76) (zBias 128 199)))

/-- The row `angRowZ false 77` plus the bias. -/
def angCosLit77 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 77) (zBias 128 199)))

/-- The row `angRowZ true 77` plus the bias. -/
def angSinLit77 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 77) (zBias 128 199)))

/-- The row `angRowZ false 78` plus the bias. -/
def angCosLit78 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 78) (zBias 128 199)))

/-- The row `angRowZ true 78` plus the bias. -/
def angSinLit78 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 78) (zBias 128 199)))

/-- The row `angRowZ false 79` plus the bias. -/
def angCosLit79 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 79) (zBias 128 199)))

/-- The row `angRowZ true 79` plus the bias. -/
def angSinLit79 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 79) (zBias 128 199)))

/-- The row `angRowZ false 80` plus the bias. -/
def angCosLit80 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 80) (zBias 128 199)))

/-- The row `angRowZ true 80` plus the bias. -/
def angSinLit80 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 80) (zBias 128 199)))

/-- The row `angRowZ false 81` plus the bias. -/
def angCosLit81 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 81) (zBias 128 199)))

/-- The row `angRowZ true 81` plus the bias. -/
def angSinLit81 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 81) (zBias 128 199)))

/-- The row `angRowZ false 82` plus the bias. -/
def angCosLit82 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 82) (zBias 128 199)))

/-- The row `angRowZ true 82` plus the bias. -/
def angSinLit82 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 82) (zBias 128 199)))

/-- The row `angRowZ false 83` plus the bias. -/
def angCosLit83 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 83) (zBias 128 199)))

/-- The row `angRowZ true 83` plus the bias. -/
def angSinLit83 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 83) (zBias 128 199)))

/-- The row `angRowZ false 84` plus the bias. -/
def angCosLit84 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 84) (zBias 128 199)))

/-- The row `angRowZ true 84` plus the bias. -/
def angSinLit84 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 84) (zBias 128 199)))

/-- The row `angRowZ false 85` plus the bias. -/
def angCosLit85 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 85) (zBias 128 199)))

/-- The row `angRowZ true 85` plus the bias. -/
def angSinLit85 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 85) (zBias 128 199)))

/-- The row `angRowZ false 86` plus the bias. -/
def angCosLit86 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 86) (zBias 128 199)))

/-- The row `angRowZ true 86` plus the bias. -/
def angSinLit86 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 86) (zBias 128 199)))

/-- The row `angRowZ false 87` plus the bias. -/
def angCosLit87 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 87) (zBias 128 199)))

/-- The row `angRowZ true 87` plus the bias. -/
def angSinLit87 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 87) (zBias 128 199)))

/-- The row `angRowZ false 88` plus the bias. -/
def angCosLit88 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 88) (zBias 128 199)))

/-- The row `angRowZ true 88` plus the bias. -/
def angSinLit88 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 88) (zBias 128 199)))

/-- The row `angRowZ false 89` plus the bias. -/
def angCosLit89 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 89) (zBias 128 199)))

/-- The row `angRowZ true 89` plus the bias. -/
def angSinLit89 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 89) (zBias 128 199)))

/-- The row `angRowZ false 90` plus the bias. -/
def angCosLit90 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 90) (zBias 128 199)))

/-- The row `angRowZ true 90` plus the bias. -/
def angSinLit90 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 90) (zBias 128 199)))

/-- The row `angRowZ false 91` plus the bias. -/
def angCosLit91 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 91) (zBias 128 199)))

/-- The row `angRowZ true 91` plus the bias. -/
def angSinLit91 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 91) (zBias 128 199)))

/-- The row `angRowZ false 92` plus the bias. -/
def angCosLit92 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 92) (zBias 128 199)))

/-- The row `angRowZ true 92` plus the bias. -/
def angSinLit92 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 92) (zBias 128 199)))

/-- The row `angRowZ false 93` plus the bias. -/
def angCosLit93 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 93) (zBias 128 199)))

/-- The row `angRowZ true 93` plus the bias. -/
def angSinLit93 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 93) (zBias 128 199)))

/-- The row `angRowZ false 94` plus the bias. -/
def angCosLit94 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 94) (zBias 128 199)))

/-- The row `angRowZ true 94` plus the bias. -/
def angSinLit94 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 94) (zBias 128 199)))

/-- The row `angRowZ false 95` plus the bias. -/
def angCosLit95 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 95) (zBias 128 199)))

/-- The row `angRowZ true 95` plus the bias. -/
def angSinLit95 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 95) (zBias 128 199)))

/-- The row `angRowZ false 96` plus the bias. -/
def angCosLit96 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 96) (zBias 128 199)))

/-- The row `angRowZ true 96` plus the bias. -/
def angSinLit96 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 96) (zBias 128 199)))

/-- The row `angRowZ false 97` plus the bias. -/
def angCosLit97 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 97) (zBias 128 199)))

/-- The row `angRowZ true 97` plus the bias. -/
def angSinLit97 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 97) (zBias 128 199)))

/-- The row `angRowZ false 98` plus the bias. -/
def angCosLit98 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 98) (zBias 128 199)))

/-- The row `angRowZ true 98` plus the bias. -/
def angSinLit98 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 98) (zBias 128 199)))

/-- The row `angRowZ false 99` plus the bias. -/
def angCosLit99 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ false 99) (zBias 128 199)))

/-- The row `angRowZ true 99` plus the bias. -/
def angSinLit99 : ℕ := computed_nat% (Int.toNat (Int.add (angRowZ true 99) (zBias 128 199)))

/-- The angular row of degree `l` from the literals. -/
def angLit (isSin : Bool) (l : ℕ) : ℕ :=
  match isSin, l with
  | false, 0 => angCosLit0
  | true, 0 => angSinLit0
  | false, 1 => angCosLit1
  | true, 1 => angSinLit1
  | false, 2 => angCosLit2
  | true, 2 => angSinLit2
  | false, 3 => angCosLit3
  | true, 3 => angSinLit3
  | false, 4 => angCosLit4
  | true, 4 => angSinLit4
  | false, 5 => angCosLit5
  | true, 5 => angSinLit5
  | false, 6 => angCosLit6
  | true, 6 => angSinLit6
  | false, 7 => angCosLit7
  | true, 7 => angSinLit7
  | false, 8 => angCosLit8
  | true, 8 => angSinLit8
  | false, 9 => angCosLit9
  | true, 9 => angSinLit9
  | false, 10 => angCosLit10
  | true, 10 => angSinLit10
  | false, 11 => angCosLit11
  | true, 11 => angSinLit11
  | false, 12 => angCosLit12
  | true, 12 => angSinLit12
  | false, 13 => angCosLit13
  | true, 13 => angSinLit13
  | false, 14 => angCosLit14
  | true, 14 => angSinLit14
  | false, 15 => angCosLit15
  | true, 15 => angSinLit15
  | false, 16 => angCosLit16
  | true, 16 => angSinLit16
  | false, 17 => angCosLit17
  | true, 17 => angSinLit17
  | false, 18 => angCosLit18
  | true, 18 => angSinLit18
  | false, 19 => angCosLit19
  | true, 19 => angSinLit19
  | false, 20 => angCosLit20
  | true, 20 => angSinLit20
  | false, 21 => angCosLit21
  | true, 21 => angSinLit21
  | false, 22 => angCosLit22
  | true, 22 => angSinLit22
  | false, 23 => angCosLit23
  | true, 23 => angSinLit23
  | false, 24 => angCosLit24
  | true, 24 => angSinLit24
  | false, 25 => angCosLit25
  | true, 25 => angSinLit25
  | false, 26 => angCosLit26
  | true, 26 => angSinLit26
  | false, 27 => angCosLit27
  | true, 27 => angSinLit27
  | false, 28 => angCosLit28
  | true, 28 => angSinLit28
  | false, 29 => angCosLit29
  | true, 29 => angSinLit29
  | false, 30 => angCosLit30
  | true, 30 => angSinLit30
  | false, 31 => angCosLit31
  | true, 31 => angSinLit31
  | false, 32 => angCosLit32
  | true, 32 => angSinLit32
  | false, 33 => angCosLit33
  | true, 33 => angSinLit33
  | false, 34 => angCosLit34
  | true, 34 => angSinLit34
  | false, 35 => angCosLit35
  | true, 35 => angSinLit35
  | false, 36 => angCosLit36
  | true, 36 => angSinLit36
  | false, 37 => angCosLit37
  | true, 37 => angSinLit37
  | false, 38 => angCosLit38
  | true, 38 => angSinLit38
  | false, 39 => angCosLit39
  | true, 39 => angSinLit39
  | false, 40 => angCosLit40
  | true, 40 => angSinLit40
  | false, 41 => angCosLit41
  | true, 41 => angSinLit41
  | false, 42 => angCosLit42
  | true, 42 => angSinLit42
  | false, 43 => angCosLit43
  | true, 43 => angSinLit43
  | false, 44 => angCosLit44
  | true, 44 => angSinLit44
  | false, 45 => angCosLit45
  | true, 45 => angSinLit45
  | false, 46 => angCosLit46
  | true, 46 => angSinLit46
  | false, 47 => angCosLit47
  | true, 47 => angSinLit47
  | false, 48 => angCosLit48
  | true, 48 => angSinLit48
  | false, 49 => angCosLit49
  | true, 49 => angSinLit49
  | false, 50 => angCosLit50
  | true, 50 => angSinLit50
  | false, 51 => angCosLit51
  | true, 51 => angSinLit51
  | false, 52 => angCosLit52
  | true, 52 => angSinLit52
  | false, 53 => angCosLit53
  | true, 53 => angSinLit53
  | false, 54 => angCosLit54
  | true, 54 => angSinLit54
  | false, 55 => angCosLit55
  | true, 55 => angSinLit55
  | false, 56 => angCosLit56
  | true, 56 => angSinLit56
  | false, 57 => angCosLit57
  | true, 57 => angSinLit57
  | false, 58 => angCosLit58
  | true, 58 => angSinLit58
  | false, 59 => angCosLit59
  | true, 59 => angSinLit59
  | false, 60 => angCosLit60
  | true, 60 => angSinLit60
  | false, 61 => angCosLit61
  | true, 61 => angSinLit61
  | false, 62 => angCosLit62
  | true, 62 => angSinLit62
  | false, 63 => angCosLit63
  | true, 63 => angSinLit63
  | false, 64 => angCosLit64
  | true, 64 => angSinLit64
  | false, 65 => angCosLit65
  | true, 65 => angSinLit65
  | false, 66 => angCosLit66
  | true, 66 => angSinLit66
  | false, 67 => angCosLit67
  | true, 67 => angSinLit67
  | false, 68 => angCosLit68
  | true, 68 => angSinLit68
  | false, 69 => angCosLit69
  | true, 69 => angSinLit69
  | false, 70 => angCosLit70
  | true, 70 => angSinLit70
  | false, 71 => angCosLit71
  | true, 71 => angSinLit71
  | false, 72 => angCosLit72
  | true, 72 => angSinLit72
  | false, 73 => angCosLit73
  | true, 73 => angSinLit73
  | false, 74 => angCosLit74
  | true, 74 => angSinLit74
  | false, 75 => angCosLit75
  | true, 75 => angSinLit75
  | false, 76 => angCosLit76
  | true, 76 => angSinLit76
  | false, 77 => angCosLit77
  | true, 77 => angSinLit77
  | false, 78 => angCosLit78
  | true, 78 => angSinLit78
  | false, 79 => angCosLit79
  | true, 79 => angSinLit79
  | false, 80 => angCosLit80
  | true, 80 => angSinLit80
  | false, 81 => angCosLit81
  | true, 81 => angSinLit81
  | false, 82 => angCosLit82
  | true, 82 => angSinLit82
  | false, 83 => angCosLit83
  | true, 83 => angSinLit83
  | false, 84 => angCosLit84
  | true, 84 => angSinLit84
  | false, 85 => angCosLit85
  | true, 85 => angSinLit85
  | false, 86 => angCosLit86
  | true, 86 => angSinLit86
  | false, 87 => angCosLit87
  | true, 87 => angSinLit87
  | false, 88 => angCosLit88
  | true, 88 => angSinLit88
  | false, 89 => angCosLit89
  | true, 89 => angSinLit89
  | false, 90 => angCosLit90
  | true, 90 => angSinLit90
  | false, 91 => angCosLit91
  | true, 91 => angSinLit91
  | false, 92 => angCosLit92
  | true, 92 => angSinLit92
  | false, 93 => angCosLit93
  | true, 93 => angSinLit93
  | false, 94 => angCosLit94
  | true, 94 => angSinLit94
  | false, 95 => angCosLit95
  | true, 95 => angSinLit95
  | false, 96 => angCosLit96
  | true, 96 => angSinLit96
  | false, 97 => angCosLit97
  | true, 97 => angSinLit97
  | false, 98 => angCosLit98
  | true, 98 => angSinLit98
  | false, 99 => angCosLit99
  | true, 99 => angSinLit99
  | _, _ => 0

/-- The literals are the biased angular rows. -/
theorem angLit_eq : ∀ l : Fin 100, ∀ isSin : Bool,
    (angLit isSin l : ℤ) = Int.add (angRowZ isSin l) (zBias 128 199) := by
  cega [fast, batch := 20]

end NavierStokes.Nonuniqueness.Ball
