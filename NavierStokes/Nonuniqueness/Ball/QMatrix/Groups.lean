/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.SectorRows
public import CAS.Numerics.Tactic

/-!
# The mode groups of the two sectors

The modes of a sector are consecutive in blocks of equal kind and degree (`evenBlocks`,
`oddBlocks`). `evenGroup g` is block `g` with its first mode index and size, and
`evenGroupOf a` the block of mode `a`; `evenGroupOf_spec` checks that mode `a` is entry
`(evenMode a).column` of its group.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Fluid.Stokes.Ball

/-- The column groups `grp (slot 7 j idx)`, `j < L`, of a tile. -/
def tileCols (grp : ℕ → ModeGroup) (L idx : ℕ) : List ModeGroup :=
  (List.range L).map fun j ↦ grp (slot 7 j idx)

/-- The blocks of a tile with row group `grp r`: the column groups with their angular rows. -/
def tileInput (grp : ℕ → ModeGroup) (r L idx : ℕ) : List (ModeGroup × List (ℕ × ℕ)) :=
  (tileCols grp L idx).map fun G' ↦ (G', blockAngularRows (grp r) G')

/-- The location table of the blocks of `T` tiles with row groups `row n`, `L n` column groups
with indices in slots of `7` bits of `idx n`: for the groups `(gA, gB)` slot `gA G + gB` of `32`
bits holds `n + 2 ^ 16 j` for block `j` of tile `n`, plus `2 ^ 24` when the block is stored as
`(gB, gA)`. -/
def buildLoc (G T : ℕ) (row L idx : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 0 (fun n acc ↦
    Nat.rec (motive := fun _ ↦ ℕ) acc (fun j acc' ↦
      let c := slot 7 j (idx n)
      let e := Nat.add n (Nat.mul 65536 j)
      if c = row n then Nat.add acc' (Nat.shiftLeft e (32 * (row n * G + c)))
      else Nat.add (Nat.add acc' (Nat.shiftLeft e (32 * (row n * G + c))))
        (Nat.shiftLeft (Nat.add e (2 ^ 24)) (32 * (c * G + row n)))) (L n)) T

/-- The 96 mode groups of the even sector, in mode order. -/
def evenGroupList : List ModeGroup :=
  [⟨.meridional, 2, 0, 31⟩,
    ⟨.meridional, 4, 31, 30⟩,
    ⟨.meridional, 6, 61, 29⟩,
    ⟨.meridional, 8, 90, 28⟩,
    ⟨.meridional, 10, 118, 28⟩,
    ⟨.meridional, 12, 146, 27⟩,
    ⟨.meridional, 14, 173, 26⟩,
    ⟨.meridional, 16, 199, 25⟩,
    ⟨.meridional, 18, 224, 24⟩,
    ⟨.meridional, 20, 248, 23⟩,
    ⟨.meridional, 22, 271, 22⟩,
    ⟨.meridional, 24, 293, 21⟩,
    ⟨.meridional, 26, 314, 20⟩,
    ⟨.meridional, 28, 334, 20⟩,
    ⟨.meridional, 30, 354, 19⟩,
    ⟨.meridional, 32, 373, 18⟩,
    ⟨.meridional, 34, 391, 17⟩,
    ⟨.meridional, 36, 408, 16⟩,
    ⟨.meridional, 38, 424, 16⟩,
    ⟨.meridional, 40, 440, 15⟩,
    ⟨.meridional, 42, 455, 14⟩,
    ⟨.meridional, 44, 469, 14⟩,
    ⟨.meridional, 46, 483, 13⟩,
    ⟨.meridional, 48, 496, 12⟩,
    ⟨.meridional, 50, 508, 11⟩,
    ⟨.meridional, 52, 519, 11⟩,
    ⟨.meridional, 54, 530, 10⟩,
    ⟨.meridional, 56, 540, 9⟩,
    ⟨.meridional, 58, 549, 9⟩,
    ⟨.meridional, 60, 558, 8⟩,
    ⟨.meridional, 62, 566, 8⟩,
    ⟨.meridional, 64, 574, 7⟩,
    ⟨.meridional, 66, 581, 6⟩,
    ⟨.meridional, 68, 587, 6⟩,
    ⟨.meridional, 70, 593, 5⟩,
    ⟨.meridional, 72, 598, 5⟩,
    ⟨.meridional, 74, 603, 4⟩,
    ⟨.meridional, 76, 607, 4⟩,
    ⟨.meridional, 78, 611, 3⟩,
    ⟨.meridional, 80, 614, 3⟩,
    ⟨.meridional, 82, 617, 3⟩,
    ⟨.meridional, 84, 620, 2⟩,
    ⟨.meridional, 86, 622, 2⟩,
    ⟨.meridional, 88, 624, 1⟩,
    ⟨.meridional, 90, 625, 1⟩,
    ⟨.meridional, 92, 626, 1⟩,
    ⟨.meridional, 94, 627, 1⟩,
    ⟨.meridional, 96, 628, 1⟩,
    ⟨.azimuthal, 1, 629, 31⟩,
    ⟨.azimuthal, 3, 660, 30⟩,
    ⟨.azimuthal, 5, 690, 29⟩,
    ⟨.azimuthal, 7, 719, 28⟩,
    ⟨.azimuthal, 9, 747, 27⟩,
    ⟨.azimuthal, 11, 774, 27⟩,
    ⟨.azimuthal, 13, 801, 26⟩,
    ⟨.azimuthal, 15, 827, 25⟩,
    ⟨.azimuthal, 17, 852, 24⟩,
    ⟨.azimuthal, 19, 876, 23⟩,
    ⟨.azimuthal, 21, 899, 22⟩,
    ⟨.azimuthal, 23, 921, 21⟩,
    ⟨.azimuthal, 25, 942, 20⟩,
    ⟨.azimuthal, 27, 962, 20⟩,
    ⟨.azimuthal, 29, 982, 19⟩,
    ⟨.azimuthal, 31, 1001, 18⟩,
    ⟨.azimuthal, 33, 1019, 17⟩,
    ⟨.azimuthal, 35, 1036, 16⟩,
    ⟨.azimuthal, 37, 1052, 16⟩,
    ⟨.azimuthal, 39, 1068, 15⟩,
    ⟨.azimuthal, 41, 1083, 14⟩,
    ⟨.azimuthal, 43, 1097, 13⟩,
    ⟨.azimuthal, 45, 1110, 13⟩,
    ⟨.azimuthal, 47, 1123, 12⟩,
    ⟨.azimuthal, 49, 1135, 11⟩,
    ⟨.azimuthal, 51, 1146, 11⟩,
    ⟨.azimuthal, 53, 1157, 10⟩,
    ⟨.azimuthal, 55, 1167, 9⟩,
    ⟨.azimuthal, 57, 1176, 9⟩,
    ⟨.azimuthal, 59, 1185, 8⟩,
    ⟨.azimuthal, 61, 1193, 8⟩,
    ⟨.azimuthal, 63, 1201, 7⟩,
    ⟨.azimuthal, 65, 1208, 6⟩,
    ⟨.azimuthal, 67, 1214, 6⟩,
    ⟨.azimuthal, 69, 1220, 5⟩,
    ⟨.azimuthal, 71, 1225, 5⟩,
    ⟨.azimuthal, 73, 1230, 4⟩,
    ⟨.azimuthal, 75, 1234, 4⟩,
    ⟨.azimuthal, 77, 1238, 3⟩,
    ⟨.azimuthal, 79, 1241, 3⟩,
    ⟨.azimuthal, 81, 1244, 3⟩,
    ⟨.azimuthal, 83, 1247, 2⟩,
    ⟨.azimuthal, 85, 1249, 2⟩,
    ⟨.azimuthal, 87, 1251, 2⟩,
    ⟨.azimuthal, 89, 1253, 1⟩,
    ⟨.azimuthal, 91, 1254, 1⟩,
    ⟨.azimuthal, 93, 1255, 1⟩,
    ⟨.azimuthal, 95, 1256, 1⟩]

/-- Group `g` of the even modes. -/
def evenGroup (g : ℕ) : ModeGroup := evenGroupList.getD g ⟨.meridional, 0, 0, 0⟩

/-- The group of the even mode `a`. -/
def evenGroupOf (a : Fin 1257) : ℕ :=
  if (evenMode a).kind = .meridional then (evenMode a).degree / 2 - 1
  else 48 + ((evenMode a).degree - 1) / 2

/-- Mode `a` is entry `(evenMode a).column` of its group, which has the kind and degree of the
mode. -/
theorem evenGroupOf_spec : ∀ a : Fin 1257, evenGroupOf a < 96 ∧
    (evenGroup (evenGroupOf a)).kind = (evenMode a).kind ∧
    (evenGroup (evenGroupOf a)).degree = (evenMode a).degree ∧
    (evenGroup (evenGroupOf a)).start + (evenMode a).column = a ∧
    (evenMode a).column < (evenGroup (evenGroupOf a)).size := by
  cega [fast, batch := 128]

/-- The 95 mode groups of the odd sector, in mode order. -/
def oddGroupList : List ModeGroup :=
  [⟨.meridional, 1, 0, 32⟩,
    ⟨.meridional, 3, 32, 31⟩,
    ⟨.meridional, 5, 63, 30⟩,
    ⟨.meridional, 7, 93, 29⟩,
    ⟨.meridional, 9, 122, 28⟩,
    ⟨.meridional, 11, 150, 27⟩,
    ⟨.meridional, 13, 177, 26⟩,
    ⟨.meridional, 15, 203, 25⟩,
    ⟨.meridional, 17, 228, 24⟩,
    ⟨.meridional, 19, 252, 23⟩,
    ⟨.meridional, 21, 275, 23⟩,
    ⟨.meridional, 23, 298, 22⟩,
    ⟨.meridional, 25, 320, 21⟩,
    ⟨.meridional, 27, 341, 20⟩,
    ⟨.meridional, 29, 361, 19⟩,
    ⟨.meridional, 31, 380, 18⟩,
    ⟨.meridional, 33, 398, 18⟩,
    ⟨.meridional, 35, 416, 17⟩,
    ⟨.meridional, 37, 433, 16⟩,
    ⟨.meridional, 39, 449, 15⟩,
    ⟨.meridional, 41, 464, 15⟩,
    ⟨.meridional, 43, 479, 14⟩,
    ⟨.meridional, 45, 493, 13⟩,
    ⟨.meridional, 47, 506, 12⟩,
    ⟨.meridional, 49, 518, 12⟩,
    ⟨.meridional, 51, 530, 11⟩,
    ⟨.meridional, 53, 541, 10⟩,
    ⟨.meridional, 55, 551, 10⟩,
    ⟨.meridional, 57, 561, 9⟩,
    ⟨.meridional, 59, 570, 9⟩,
    ⟨.meridional, 61, 579, 8⟩,
    ⟨.meridional, 63, 587, 7⟩,
    ⟨.meridional, 65, 594, 7⟩,
    ⟨.meridional, 67, 601, 6⟩,
    ⟨.meridional, 69, 607, 6⟩,
    ⟨.meridional, 71, 613, 5⟩,
    ⟨.meridional, 73, 618, 5⟩,
    ⟨.meridional, 75, 623, 4⟩,
    ⟨.meridional, 77, 627, 4⟩,
    ⟨.meridional, 79, 631, 3⟩,
    ⟨.meridional, 81, 634, 3⟩,
    ⟨.meridional, 83, 637, 2⟩,
    ⟨.meridional, 85, 639, 2⟩,
    ⟨.meridional, 87, 641, 2⟩,
    ⟨.meridional, 89, 643, 1⟩,
    ⟨.meridional, 91, 644, 1⟩,
    ⟨.meridional, 93, 645, 1⟩,
    ⟨.meridional, 95, 646, 1⟩,
    ⟨.azimuthal, 2, 647, 31⟩,
    ⟨.azimuthal, 4, 678, 30⟩,
    ⟨.azimuthal, 6, 708, 29⟩,
    ⟨.azimuthal, 8, 737, 28⟩,
    ⟨.azimuthal, 10, 765, 27⟩,
    ⟨.azimuthal, 12, 792, 26⟩,
    ⟨.azimuthal, 14, 818, 25⟩,
    ⟨.azimuthal, 16, 843, 24⟩,
    ⟨.azimuthal, 18, 867, 23⟩,
    ⟨.azimuthal, 20, 890, 23⟩,
    ⟨.azimuthal, 22, 913, 22⟩,
    ⟨.azimuthal, 24, 935, 21⟩,
    ⟨.azimuthal, 26, 956, 20⟩,
    ⟨.azimuthal, 28, 976, 19⟩,
    ⟨.azimuthal, 30, 995, 18⟩,
    ⟨.azimuthal, 32, 1013, 18⟩,
    ⟨.azimuthal, 34, 1031, 17⟩,
    ⟨.azimuthal, 36, 1048, 16⟩,
    ⟨.azimuthal, 38, 1064, 15⟩,
    ⟨.azimuthal, 40, 1079, 14⟩,
    ⟨.azimuthal, 42, 1093, 14⟩,
    ⟨.azimuthal, 44, 1107, 13⟩,
    ⟨.azimuthal, 46, 1120, 12⟩,
    ⟨.azimuthal, 48, 1132, 12⟩,
    ⟨.azimuthal, 50, 1144, 11⟩,
    ⟨.azimuthal, 52, 1155, 10⟩,
    ⟨.azimuthal, 54, 1165, 10⟩,
    ⟨.azimuthal, 56, 1175, 9⟩,
    ⟨.azimuthal, 58, 1184, 8⟩,
    ⟨.azimuthal, 60, 1192, 8⟩,
    ⟨.azimuthal, 62, 1200, 7⟩,
    ⟨.azimuthal, 64, 1207, 7⟩,
    ⟨.azimuthal, 66, 1214, 6⟩,
    ⟨.azimuthal, 68, 1220, 6⟩,
    ⟨.azimuthal, 70, 1226, 5⟩,
    ⟨.azimuthal, 72, 1231, 5⟩,
    ⟨.azimuthal, 74, 1236, 4⟩,
    ⟨.azimuthal, 76, 1240, 4⟩,
    ⟨.azimuthal, 78, 1244, 3⟩,
    ⟨.azimuthal, 80, 1247, 3⟩,
    ⟨.azimuthal, 82, 1250, 2⟩,
    ⟨.azimuthal, 84, 1252, 2⟩,
    ⟨.azimuthal, 86, 1254, 2⟩,
    ⟨.azimuthal, 88, 1256, 1⟩,
    ⟨.azimuthal, 90, 1257, 1⟩,
    ⟨.azimuthal, 92, 1258, 1⟩,
    ⟨.azimuthal, 94, 1259, 1⟩]

/-- Group `g` of the odd modes. -/
def oddGroup (g : ℕ) : ModeGroup := oddGroupList.getD g ⟨.meridional, 0, 0, 0⟩

/-- The group of the odd mode `a`. -/
def oddGroupOf (a : Fin 1260) : ℕ :=
  if (oddMode a).kind = .meridional then ((oddMode a).degree - 1) / 2
  else 48 + (oddMode a).degree / 2 - 1

/-- Mode `a` is entry `(oddMode a).column` of its group, which has the kind and degree of the
mode. -/
theorem oddGroupOf_spec : ∀ a : Fin 1260, oddGroupOf a < 95 ∧
    (oddGroup (oddGroupOf a)).kind = (oddMode a).kind ∧
    (oddGroup (oddGroupOf a)).degree = (oddMode a).degree ∧
    (oddGroup (oddGroupOf a)).start + (oddMode a).column = a ∧
    (oddMode a).column < (oddGroup (oddGroupOf a)).size := by
  cega [fast, batch := 128]

end NavierStokes.Nonuniqueness.Ball
