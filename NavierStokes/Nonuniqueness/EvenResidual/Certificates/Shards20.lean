/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes40
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes41
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 1000 to 1049

The stored packed pairings of the node `1000 + i` (`evNodeLitG20 i`) and the checks of the nodes
1000 to 1049 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `1000 + i`. -/
def evNodeLitG20 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode1000
          else
            if i < 2 then
              evNode1001
            else
              evNode1002
        else
          if i < 4 then
            evNode1003
          else
            if i < 5 then
              evNode1004
            else
              evNode1005
      else
        if i < 9 then
          if i < 7 then
            evNode1006
          else
            if i < 8 then
              evNode1007
            else
              evNode1008
        else
          if i < 10 then
            evNode1009
          else
            if i < 11 then
              evNode1010
            else
              evNode1011
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode1012
          else
            if i < 14 then
              evNode1013
            else
              evNode1014
        else
          if i < 16 then
            evNode1015
          else
            if i < 17 then
              evNode1016
            else
              evNode1017
      else
        if i < 21 then
          if i < 19 then
            evNode1018
          else
            if i < 20 then
              evNode1019
            else
              evNode1020
        else
          if i < 23 then
            if i < 22 then
              evNode1021
            else
              evNode1022
          else
            if i < 24 then
              evNode1023
            else
              evNode1024
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode1025
          else
            if i < 27 then
              evNode1026
            else
              evNode1027
        else
          if i < 29 then
            evNode1028
          else
            if i < 30 then
              evNode1029
            else
              evNode1030
      else
        if i < 34 then
          if i < 32 then
            evNode1031
          else
            if i < 33 then
              evNode1032
            else
              evNode1033
        else
          if i < 35 then
            evNode1034
          else
            if i < 36 then
              evNode1035
            else
              evNode1036
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode1037
          else
            if i < 39 then
              evNode1038
            else
              evNode1039
        else
          if i < 41 then
            evNode1040
          else
            if i < 42 then
              evNode1041
            else
              evNode1042
      else
        if i < 46 then
          if i < 44 then
            evNode1043
          else
            if i < 45 then
              evNode1044
            else
              evNode1045
        else
          if i < 48 then
            if i < 47 then
              evNode1046
            else
              evNode1047
          else
            if i < 49 then
              evNode1048
            else
              evNode1049

/-- For `i < 50`, the stored values of node `1000 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG20 i`. -/
theorem evShard20_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (1000 + i))
      (fun v ↦ evenKernel.profStage1 v (1000 + i)) (1000 + i) (evNodeLitG20 i) = true := by
  interval_cases i
  · exact evNode1000_check
  · exact evNode1001_check
  · exact evNode1002_check
  · exact evNode1003_check
  · exact evNode1004_check
  · exact evNode1005_check
  · exact evNode1006_check
  · exact evNode1007_check
  · exact evNode1008_check
  · exact evNode1009_check
  · exact evNode1010_check
  · exact evNode1011_check
  · exact evNode1012_check
  · exact evNode1013_check
  · exact evNode1014_check
  · exact evNode1015_check
  · exact evNode1016_check
  · exact evNode1017_check
  · exact evNode1018_check
  · exact evNode1019_check
  · exact evNode1020_check
  · exact evNode1021_check
  · exact evNode1022_check
  · exact evNode1023_check
  · exact evNode1024_check
  · exact evNode1025_check
  · exact evNode1026_check
  · exact evNode1027_check
  · exact evNode1028_check
  · exact evNode1029_check
  · exact evNode1030_check
  · exact evNode1031_check
  · exact evNode1032_check
  · exact evNode1033_check
  · exact evNode1034_check
  · exact evNode1035_check
  · exact evNode1036_check
  · exact evNode1037_check
  · exact evNode1038_check
  · exact evNode1039_check
  · exact evNode1040_check
  · exact evNode1041_check
  · exact evNode1042_check
  · exact evNode1043_check
  · exact evNode1044_check
  · exact evNode1045_check
  · exact evNode1046_check
  · exact evNode1047_check
  · exact evNode1048_check
  · exact evNode1049_check

end NavierStokes.Nonuniqueness.EvenResidual
