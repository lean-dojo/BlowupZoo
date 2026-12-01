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
# Stored data rows of the even residual kernel, source 0, rows 100 to 199

The packed data rows `evenDataFast 0 m`, `100 ≤ m < 200`, (the radial coefficients of the 19 stored
even fields, slot `150 a + l` of 128 bits), computed during elaboration. Written by
`Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored data row `100` of the source `0`. -/
def evRow0_100 : ℕ :=
  nat_literal_priv% (evenDataFast 0 100)

/-- Stored data row `101` of the source `0`. -/
def evRow0_101 : ℕ :=
  nat_literal_priv% (evenDataFast 0 101)

/-- Stored data row `102` of the source `0`. -/
def evRow0_102 : ℕ :=
  nat_literal_priv% (evenDataFast 0 102)

/-- Stored data row `103` of the source `0`. -/
def evRow0_103 : ℕ :=
  nat_literal_priv% (evenDataFast 0 103)

/-- Stored data row `104` of the source `0`. -/
def evRow0_104 : ℕ :=
  nat_literal_priv% (evenDataFast 0 104)

/-- Stored data row `105` of the source `0`. -/
def evRow0_105 : ℕ :=
  nat_literal_priv% (evenDataFast 0 105)

/-- Stored data row `106` of the source `0`. -/
def evRow0_106 : ℕ :=
  nat_literal_priv% (evenDataFast 0 106)

/-- Stored data row `107` of the source `0`. -/
def evRow0_107 : ℕ :=
  nat_literal_priv% (evenDataFast 0 107)

/-- Stored data row `108` of the source `0`. -/
def evRow0_108 : ℕ :=
  nat_literal_priv% (evenDataFast 0 108)

/-- Stored data row `109` of the source `0`. -/
def evRow0_109 : ℕ :=
  nat_literal_priv% (evenDataFast 0 109)

/-- Stored data row `110` of the source `0`. -/
def evRow0_110 : ℕ :=
  nat_literal_priv% (evenDataFast 0 110)

/-- Stored data row `111` of the source `0`. -/
def evRow0_111 : ℕ :=
  nat_literal_priv% (evenDataFast 0 111)

/-- Stored data row `112` of the source `0`. -/
def evRow0_112 : ℕ :=
  nat_literal_priv% (evenDataFast 0 112)

/-- Stored data row `113` of the source `0`. -/
def evRow0_113 : ℕ :=
  nat_literal_priv% (evenDataFast 0 113)

/-- Stored data row `114` of the source `0`. -/
def evRow0_114 : ℕ :=
  nat_literal_priv% (evenDataFast 0 114)

/-- Stored data row `115` of the source `0`. -/
def evRow0_115 : ℕ :=
  nat_literal_priv% (evenDataFast 0 115)

/-- Stored data row `116` of the source `0`. -/
def evRow0_116 : ℕ :=
  nat_literal_priv% (evenDataFast 0 116)

/-- Stored data row `117` of the source `0`. -/
def evRow0_117 : ℕ :=
  nat_literal_priv% (evenDataFast 0 117)

/-- Stored data row `118` of the source `0`. -/
def evRow0_118 : ℕ :=
  nat_literal_priv% (evenDataFast 0 118)

/-- Stored data row `119` of the source `0`. -/
def evRow0_119 : ℕ :=
  nat_literal_priv% (evenDataFast 0 119)

/-- Stored data row `120` of the source `0`. -/
def evRow0_120 : ℕ :=
  nat_literal_priv% (evenDataFast 0 120)

/-- Stored data row `121` of the source `0`. -/
def evRow0_121 : ℕ :=
  nat_literal_priv% (evenDataFast 0 121)

/-- Stored data row `122` of the source `0`. -/
def evRow0_122 : ℕ :=
  nat_literal_priv% (evenDataFast 0 122)

/-- Stored data row `123` of the source `0`. -/
def evRow0_123 : ℕ :=
  nat_literal_priv% (evenDataFast 0 123)

/-- Stored data row `124` of the source `0`. -/
def evRow0_124 : ℕ :=
  nat_literal_priv% (evenDataFast 0 124)

/-- Stored data row `125` of the source `0`. -/
def evRow0_125 : ℕ :=
  nat_literal_priv% (evenDataFast 0 125)

/-- Stored data row `126` of the source `0`. -/
def evRow0_126 : ℕ :=
  nat_literal_priv% (evenDataFast 0 126)

/-- Stored data row `127` of the source `0`. -/
def evRow0_127 : ℕ :=
  nat_literal_priv% (evenDataFast 0 127)

/-- Stored data row `128` of the source `0`. -/
def evRow0_128 : ℕ :=
  nat_literal_priv% (evenDataFast 0 128)

/-- Stored data row `129` of the source `0`. -/
def evRow0_129 : ℕ :=
  nat_literal_priv% (evenDataFast 0 129)

/-- Stored data row `130` of the source `0`. -/
def evRow0_130 : ℕ :=
  nat_literal_priv% (evenDataFast 0 130)

/-- Stored data row `131` of the source `0`. -/
def evRow0_131 : ℕ :=
  nat_literal_priv% (evenDataFast 0 131)

/-- Stored data row `132` of the source `0`. -/
def evRow0_132 : ℕ :=
  nat_literal_priv% (evenDataFast 0 132)

/-- Stored data row `133` of the source `0`. -/
def evRow0_133 : ℕ :=
  nat_literal_priv% (evenDataFast 0 133)

/-- Stored data row `134` of the source `0`. -/
def evRow0_134 : ℕ :=
  nat_literal_priv% (evenDataFast 0 134)

/-- Stored data row `135` of the source `0`. -/
def evRow0_135 : ℕ :=
  nat_literal_priv% (evenDataFast 0 135)

/-- Stored data row `136` of the source `0`. -/
def evRow0_136 : ℕ :=
  nat_literal_priv% (evenDataFast 0 136)

/-- Stored data row `137` of the source `0`. -/
def evRow0_137 : ℕ :=
  nat_literal_priv% (evenDataFast 0 137)

/-- Stored data row `138` of the source `0`. -/
def evRow0_138 : ℕ :=
  nat_literal_priv% (evenDataFast 0 138)

/-- Stored data row `139` of the source `0`. -/
def evRow0_139 : ℕ :=
  nat_literal_priv% (evenDataFast 0 139)

/-- Stored data row `140` of the source `0`. -/
def evRow0_140 : ℕ :=
  nat_literal_priv% (evenDataFast 0 140)

/-- Stored data row `141` of the source `0`. -/
def evRow0_141 : ℕ :=
  nat_literal_priv% (evenDataFast 0 141)

/-- Stored data row `142` of the source `0`. -/
def evRow0_142 : ℕ :=
  nat_literal_priv% (evenDataFast 0 142)

/-- Stored data row `143` of the source `0`. -/
def evRow0_143 : ℕ :=
  nat_literal_priv% (evenDataFast 0 143)

/-- Stored data row `144` of the source `0`. -/
def evRow0_144 : ℕ :=
  nat_literal_priv% (evenDataFast 0 144)

/-- Stored data row `145` of the source `0`. -/
def evRow0_145 : ℕ :=
  nat_literal_priv% (evenDataFast 0 145)

/-- Stored data row `146` of the source `0`. -/
def evRow0_146 : ℕ :=
  nat_literal_priv% (evenDataFast 0 146)

/-- Stored data row `147` of the source `0`. -/
def evRow0_147 : ℕ :=
  nat_literal_priv% (evenDataFast 0 147)

/-- Stored data row `148` of the source `0`. -/
def evRow0_148 : ℕ :=
  nat_literal_priv% (evenDataFast 0 148)

/-- Stored data row `149` of the source `0`. -/
def evRow0_149 : ℕ :=
  nat_literal_priv% (evenDataFast 0 149)

/-- Stored data row `150` of the source `0`. -/
def evRow0_150 : ℕ :=
  nat_literal_priv% (evenDataFast 0 150)

/-- Stored data row `151` of the source `0`. -/
def evRow0_151 : ℕ :=
  nat_literal_priv% (evenDataFast 0 151)

/-- Stored data row `152` of the source `0`. -/
def evRow0_152 : ℕ :=
  nat_literal_priv% (evenDataFast 0 152)

/-- Stored data row `153` of the source `0`. -/
def evRow0_153 : ℕ :=
  nat_literal_priv% (evenDataFast 0 153)

/-- Stored data row `154` of the source `0`. -/
def evRow0_154 : ℕ :=
  nat_literal_priv% (evenDataFast 0 154)

/-- Stored data row `155` of the source `0`. -/
def evRow0_155 : ℕ :=
  nat_literal_priv% (evenDataFast 0 155)

/-- Stored data row `156` of the source `0`. -/
def evRow0_156 : ℕ :=
  nat_literal_priv% (evenDataFast 0 156)

/-- Stored data row `157` of the source `0`. -/
def evRow0_157 : ℕ :=
  nat_literal_priv% (evenDataFast 0 157)

/-- Stored data row `158` of the source `0`. -/
def evRow0_158 : ℕ :=
  nat_literal_priv% (evenDataFast 0 158)

/-- Stored data row `159` of the source `0`. -/
def evRow0_159 : ℕ :=
  nat_literal_priv% (evenDataFast 0 159)

/-- Stored data row `160` of the source `0`. -/
def evRow0_160 : ℕ :=
  nat_literal_priv% (evenDataFast 0 160)

/-- Stored data row `161` of the source `0`. -/
def evRow0_161 : ℕ :=
  nat_literal_priv% (evenDataFast 0 161)

/-- Stored data row `162` of the source `0`. -/
def evRow0_162 : ℕ :=
  nat_literal_priv% (evenDataFast 0 162)

/-- Stored data row `163` of the source `0`. -/
def evRow0_163 : ℕ :=
  nat_literal_priv% (evenDataFast 0 163)

/-- Stored data row `164` of the source `0`. -/
def evRow0_164 : ℕ :=
  nat_literal_priv% (evenDataFast 0 164)

/-- Stored data row `165` of the source `0`. -/
def evRow0_165 : ℕ :=
  nat_literal_priv% (evenDataFast 0 165)

/-- Stored data row `166` of the source `0`. -/
def evRow0_166 : ℕ :=
  nat_literal_priv% (evenDataFast 0 166)

/-- Stored data row `167` of the source `0`. -/
def evRow0_167 : ℕ :=
  nat_literal_priv% (evenDataFast 0 167)

/-- Stored data row `168` of the source `0`. -/
def evRow0_168 : ℕ :=
  nat_literal_priv% (evenDataFast 0 168)

/-- Stored data row `169` of the source `0`. -/
def evRow0_169 : ℕ :=
  nat_literal_priv% (evenDataFast 0 169)

/-- Stored data row `170` of the source `0`. -/
def evRow0_170 : ℕ :=
  nat_literal_priv% (evenDataFast 0 170)

/-- Stored data row `171` of the source `0`. -/
def evRow0_171 : ℕ :=
  nat_literal_priv% (evenDataFast 0 171)

/-- Stored data row `172` of the source `0`. -/
def evRow0_172 : ℕ :=
  nat_literal_priv% (evenDataFast 0 172)

/-- Stored data row `173` of the source `0`. -/
def evRow0_173 : ℕ :=
  nat_literal_priv% (evenDataFast 0 173)

/-- Stored data row `174` of the source `0`. -/
def evRow0_174 : ℕ :=
  nat_literal_priv% (evenDataFast 0 174)

/-- Stored data row `175` of the source `0`. -/
def evRow0_175 : ℕ :=
  nat_literal_priv% (evenDataFast 0 175)

/-- Stored data row `176` of the source `0`. -/
def evRow0_176 : ℕ :=
  nat_literal_priv% (evenDataFast 0 176)

/-- Stored data row `177` of the source `0`. -/
def evRow0_177 : ℕ :=
  nat_literal_priv% (evenDataFast 0 177)

/-- Stored data row `178` of the source `0`. -/
def evRow0_178 : ℕ :=
  nat_literal_priv% (evenDataFast 0 178)

/-- Stored data row `179` of the source `0`. -/
def evRow0_179 : ℕ :=
  nat_literal_priv% (evenDataFast 0 179)

/-- Stored data row `180` of the source `0`. -/
def evRow0_180 : ℕ :=
  nat_literal_priv% (evenDataFast 0 180)

/-- Stored data row `181` of the source `0`. -/
def evRow0_181 : ℕ :=
  nat_literal_priv% (evenDataFast 0 181)

/-- Stored data row `182` of the source `0`. -/
def evRow0_182 : ℕ :=
  nat_literal_priv% (evenDataFast 0 182)

/-- Stored data row `183` of the source `0`. -/
def evRow0_183 : ℕ :=
  nat_literal_priv% (evenDataFast 0 183)

/-- Stored data row `184` of the source `0`. -/
def evRow0_184 : ℕ :=
  nat_literal_priv% (evenDataFast 0 184)

/-- Stored data row `185` of the source `0`. -/
def evRow0_185 : ℕ :=
  nat_literal_priv% (evenDataFast 0 185)

/-- Stored data row `186` of the source `0`. -/
def evRow0_186 : ℕ :=
  nat_literal_priv% (evenDataFast 0 186)

/-- Stored data row `187` of the source `0`. -/
def evRow0_187 : ℕ :=
  nat_literal_priv% (evenDataFast 0 187)

/-- Stored data row `188` of the source `0`. -/
def evRow0_188 : ℕ :=
  nat_literal_priv% (evenDataFast 0 188)

/-- Stored data row `189` of the source `0`. -/
def evRow0_189 : ℕ :=
  nat_literal_priv% (evenDataFast 0 189)

/-- Stored data row `190` of the source `0`. -/
def evRow0_190 : ℕ :=
  nat_literal_priv% (evenDataFast 0 190)

/-- Stored data row `191` of the source `0`. -/
def evRow0_191 : ℕ :=
  nat_literal_priv% (evenDataFast 0 191)

/-- Stored data row `192` of the source `0`. -/
def evRow0_192 : ℕ :=
  nat_literal_priv% (evenDataFast 0 192)

/-- Stored data row `193` of the source `0`. -/
def evRow0_193 : ℕ :=
  nat_literal_priv% (evenDataFast 0 193)

/-- Stored data row `194` of the source `0`. -/
def evRow0_194 : ℕ :=
  nat_literal_priv% (evenDataFast 0 194)

/-- Stored data row `195` of the source `0`. -/
def evRow0_195 : ℕ :=
  nat_literal_priv% (evenDataFast 0 195)

/-- Stored data row `196` of the source `0`. -/
def evRow0_196 : ℕ :=
  nat_literal_priv% (evenDataFast 0 196)

/-- Stored data row `197` of the source `0`. -/
def evRow0_197 : ℕ :=
  nat_literal_priv% (evenDataFast 0 197)

/-- Stored data row `198` of the source `0`. -/
def evRow0_198 : ℕ :=
  nat_literal_priv% (evenDataFast 0 198)

/-- Stored data row `199` of the source `0`. -/
def evRow0_199 : ℕ :=
  nat_literal_priv% (evenDataFast 0 199)

end NavierStokes.Nonuniqueness.EvenResidual
