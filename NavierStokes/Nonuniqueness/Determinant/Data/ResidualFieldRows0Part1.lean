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
# Stored data rows of the residual kernel, source 0, rows 101 to 200

The packed data rows `Shifted.dataFast Shifted.Zero.family 0 m`, `101 ≤ m < 201`, of the 25 stored
odd fields (slot `150 a + l` of 128 bits), computed during elaboration. They copy the energy data
rows in modules whose consumers need no other import. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- Stored data row `101` of source `0`. -/
def resFieldRow0_101 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 101)

/-- Stored data row `102` of source `0`. -/
def resFieldRow0_102 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 102)

/-- Stored data row `103` of source `0`. -/
def resFieldRow0_103 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 103)

/-- Stored data row `104` of source `0`. -/
def resFieldRow0_104 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 104)

/-- Stored data row `105` of source `0`. -/
def resFieldRow0_105 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 105)

/-- Stored data row `106` of source `0`. -/
def resFieldRow0_106 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 106)

/-- Stored data row `107` of source `0`. -/
def resFieldRow0_107 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 107)

/-- Stored data row `108` of source `0`. -/
def resFieldRow0_108 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 108)

/-- Stored data row `109` of source `0`. -/
def resFieldRow0_109 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 109)

/-- Stored data row `110` of source `0`. -/
def resFieldRow0_110 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 110)

/-- Stored data row `111` of source `0`. -/
def resFieldRow0_111 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 111)

/-- Stored data row `112` of source `0`. -/
def resFieldRow0_112 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 112)

/-- Stored data row `113` of source `0`. -/
def resFieldRow0_113 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 113)

/-- Stored data row `114` of source `0`. -/
def resFieldRow0_114 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 114)

/-- Stored data row `115` of source `0`. -/
def resFieldRow0_115 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 115)

/-- Stored data row `116` of source `0`. -/
def resFieldRow0_116 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 116)

/-- Stored data row `117` of source `0`. -/
def resFieldRow0_117 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 117)

/-- Stored data row `118` of source `0`. -/
def resFieldRow0_118 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 118)

/-- Stored data row `119` of source `0`. -/
def resFieldRow0_119 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 119)

/-- Stored data row `120` of source `0`. -/
def resFieldRow0_120 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 120)

/-- Stored data row `121` of source `0`. -/
def resFieldRow0_121 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 121)

/-- Stored data row `122` of source `0`. -/
def resFieldRow0_122 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 122)

/-- Stored data row `123` of source `0`. -/
def resFieldRow0_123 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 123)

/-- Stored data row `124` of source `0`. -/
def resFieldRow0_124 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 124)

/-- Stored data row `125` of source `0`. -/
def resFieldRow0_125 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 125)

/-- Stored data row `126` of source `0`. -/
def resFieldRow0_126 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 126)

/-- Stored data row `127` of source `0`. -/
def resFieldRow0_127 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 127)

/-- Stored data row `128` of source `0`. -/
def resFieldRow0_128 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 128)

/-- Stored data row `129` of source `0`. -/
def resFieldRow0_129 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 129)

/-- Stored data row `130` of source `0`. -/
def resFieldRow0_130 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 130)

/-- Stored data row `131` of source `0`. -/
def resFieldRow0_131 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 131)

/-- Stored data row `132` of source `0`. -/
def resFieldRow0_132 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 132)

/-- Stored data row `133` of source `0`. -/
def resFieldRow0_133 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 133)

/-- Stored data row `134` of source `0`. -/
def resFieldRow0_134 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 134)

/-- Stored data row `135` of source `0`. -/
def resFieldRow0_135 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 135)

/-- Stored data row `136` of source `0`. -/
def resFieldRow0_136 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 136)

/-- Stored data row `137` of source `0`. -/
def resFieldRow0_137 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 137)

/-- Stored data row `138` of source `0`. -/
def resFieldRow0_138 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 138)

/-- Stored data row `139` of source `0`. -/
def resFieldRow0_139 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 139)

/-- Stored data row `140` of source `0`. -/
def resFieldRow0_140 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 140)

/-- Stored data row `141` of source `0`. -/
def resFieldRow0_141 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 141)

/-- Stored data row `142` of source `0`. -/
def resFieldRow0_142 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 142)

/-- Stored data row `143` of source `0`. -/
def resFieldRow0_143 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 143)

/-- Stored data row `144` of source `0`. -/
def resFieldRow0_144 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 144)

/-- Stored data row `145` of source `0`. -/
def resFieldRow0_145 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 145)

/-- Stored data row `146` of source `0`. -/
def resFieldRow0_146 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 146)

/-- Stored data row `147` of source `0`. -/
def resFieldRow0_147 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 147)

/-- Stored data row `148` of source `0`. -/
def resFieldRow0_148 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 148)

/-- Stored data row `149` of source `0`. -/
def resFieldRow0_149 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 149)

/-- Stored data row `150` of source `0`. -/
def resFieldRow0_150 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 150)

/-- Stored data row `151` of source `0`. -/
def resFieldRow0_151 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 151)

/-- Stored data row `152` of source `0`. -/
def resFieldRow0_152 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 152)

/-- Stored data row `153` of source `0`. -/
def resFieldRow0_153 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 153)

/-- Stored data row `154` of source `0`. -/
def resFieldRow0_154 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 154)

/-- Stored data row `155` of source `0`. -/
def resFieldRow0_155 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 155)

/-- Stored data row `156` of source `0`. -/
def resFieldRow0_156 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 156)

/-- Stored data row `157` of source `0`. -/
def resFieldRow0_157 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 157)

/-- Stored data row `158` of source `0`. -/
def resFieldRow0_158 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 158)

/-- Stored data row `159` of source `0`. -/
def resFieldRow0_159 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 159)

/-- Stored data row `160` of source `0`. -/
def resFieldRow0_160 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 160)

/-- Stored data row `161` of source `0`. -/
def resFieldRow0_161 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 161)

/-- Stored data row `162` of source `0`. -/
def resFieldRow0_162 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 162)

/-- Stored data row `163` of source `0`. -/
def resFieldRow0_163 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 163)

/-- Stored data row `164` of source `0`. -/
def resFieldRow0_164 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 164)

/-- Stored data row `165` of source `0`. -/
def resFieldRow0_165 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 165)

/-- Stored data row `166` of source `0`. -/
def resFieldRow0_166 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 166)

/-- Stored data row `167` of source `0`. -/
def resFieldRow0_167 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 167)

/-- Stored data row `168` of source `0`. -/
def resFieldRow0_168 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 168)

/-- Stored data row `169` of source `0`. -/
def resFieldRow0_169 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 169)

/-- Stored data row `170` of source `0`. -/
def resFieldRow0_170 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 170)

/-- Stored data row `171` of source `0`. -/
def resFieldRow0_171 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 171)

/-- Stored data row `172` of source `0`. -/
def resFieldRow0_172 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 172)

/-- Stored data row `173` of source `0`. -/
def resFieldRow0_173 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 173)

/-- Stored data row `174` of source `0`. -/
def resFieldRow0_174 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 174)

/-- Stored data row `175` of source `0`. -/
def resFieldRow0_175 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 175)

/-- Stored data row `176` of source `0`. -/
def resFieldRow0_176 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 176)

/-- Stored data row `177` of source `0`. -/
def resFieldRow0_177 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 177)

/-- Stored data row `178` of source `0`. -/
def resFieldRow0_178 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 178)

/-- Stored data row `179` of source `0`. -/
def resFieldRow0_179 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 179)

/-- Stored data row `180` of source `0`. -/
def resFieldRow0_180 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 180)

/-- Stored data row `181` of source `0`. -/
def resFieldRow0_181 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 181)

/-- Stored data row `182` of source `0`. -/
def resFieldRow0_182 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 182)

/-- Stored data row `183` of source `0`. -/
def resFieldRow0_183 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 183)

/-- Stored data row `184` of source `0`. -/
def resFieldRow0_184 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 184)

/-- Stored data row `185` of source `0`. -/
def resFieldRow0_185 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 185)

/-- Stored data row `186` of source `0`. -/
def resFieldRow0_186 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 186)

/-- Stored data row `187` of source `0`. -/
def resFieldRow0_187 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 187)

/-- Stored data row `188` of source `0`. -/
def resFieldRow0_188 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 188)

/-- Stored data row `189` of source `0`. -/
def resFieldRow0_189 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 189)

/-- Stored data row `190` of source `0`. -/
def resFieldRow0_190 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 190)

/-- Stored data row `191` of source `0`. -/
def resFieldRow0_191 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 191)

/-- Stored data row `192` of source `0`. -/
def resFieldRow0_192 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 192)

/-- Stored data row `193` of source `0`. -/
def resFieldRow0_193 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 193)

/-- Stored data row `194` of source `0`. -/
def resFieldRow0_194 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 194)

/-- Stored data row `195` of source `0`. -/
def resFieldRow0_195 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 195)

/-- Stored data row `196` of source `0`. -/
def resFieldRow0_196 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 196)

/-- Stored data row `197` of source `0`. -/
def resFieldRow0_197 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 197)

/-- Stored data row `198` of source `0`. -/
def resFieldRow0_198 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 198)

/-- Stored data row `199` of source `0`. -/
def resFieldRow0_199 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 199)

/-- Stored data row `200` of source `0`. -/
def resFieldRow0_200 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 200)

end NavierStokes.Nonuniqueness.Determinant
