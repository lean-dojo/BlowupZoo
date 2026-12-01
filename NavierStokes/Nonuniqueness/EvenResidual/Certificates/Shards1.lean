/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes2
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes3
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 50 to 99

The stored packed pairings of the node `50 + i` (`evNodeLitG1 i`) and the checks of the nodes 50 to
99 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `50 + i`. -/
def evNodeLitG1 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode50
          else
            if i < 2 then
              evNode51
            else
              evNode52
        else
          if i < 4 then
            evNode53
          else
            if i < 5 then
              evNode54
            else
              evNode55
      else
        if i < 9 then
          if i < 7 then
            evNode56
          else
            if i < 8 then
              evNode57
            else
              evNode58
        else
          if i < 10 then
            evNode59
          else
            if i < 11 then
              evNode60
            else
              evNode61
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode62
          else
            if i < 14 then
              evNode63
            else
              evNode64
        else
          if i < 16 then
            evNode65
          else
            if i < 17 then
              evNode66
            else
              evNode67
      else
        if i < 21 then
          if i < 19 then
            evNode68
          else
            if i < 20 then
              evNode69
            else
              evNode70
        else
          if i < 23 then
            if i < 22 then
              evNode71
            else
              evNode72
          else
            if i < 24 then
              evNode73
            else
              evNode74
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode75
          else
            if i < 27 then
              evNode76
            else
              evNode77
        else
          if i < 29 then
            evNode78
          else
            if i < 30 then
              evNode79
            else
              evNode80
      else
        if i < 34 then
          if i < 32 then
            evNode81
          else
            if i < 33 then
              evNode82
            else
              evNode83
        else
          if i < 35 then
            evNode84
          else
            if i < 36 then
              evNode85
            else
              evNode86
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode87
          else
            if i < 39 then
              evNode88
            else
              evNode89
        else
          if i < 41 then
            evNode90
          else
            if i < 42 then
              evNode91
            else
              evNode92
      else
        if i < 46 then
          if i < 44 then
            evNode93
          else
            if i < 45 then
              evNode94
            else
              evNode95
        else
          if i < 48 then
            if i < 47 then
              evNode96
            else
              evNode97
          else
            if i < 49 then
              evNode98
            else
              evNode99

/-- For `i < 50`, the stored values of node `50 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG1 i`. -/
theorem evShard1_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (50 + i))
      (fun v ↦ evenKernel.profStage1 v (50 + i)) (50 + i) (evNodeLitG1 i) = true := by
  interval_cases i
  · exact evNode50_check
  · exact evNode51_check
  · exact evNode52_check
  · exact evNode53_check
  · exact evNode54_check
  · exact evNode55_check
  · exact evNode56_check
  · exact evNode57_check
  · exact evNode58_check
  · exact evNode59_check
  · exact evNode60_check
  · exact evNode61_check
  · exact evNode62_check
  · exact evNode63_check
  · exact evNode64_check
  · exact evNode65_check
  · exact evNode66_check
  · exact evNode67_check
  · exact evNode68_check
  · exact evNode69_check
  · exact evNode70_check
  · exact evNode71_check
  · exact evNode72_check
  · exact evNode73_check
  · exact evNode74_check
  · exact evNode75_check
  · exact evNode76_check
  · exact evNode77_check
  · exact evNode78_check
  · exact evNode79_check
  · exact evNode80_check
  · exact evNode81_check
  · exact evNode82_check
  · exact evNode83_check
  · exact evNode84_check
  · exact evNode85_check
  · exact evNode86_check
  · exact evNode87_check
  · exact evNode88_check
  · exact evNode89_check
  · exact evNode90_check
  · exact evNode91_check
  · exact evNode92_check
  · exact evNode93_check
  · exact evNode94_check
  · exact evNode95_check
  · exact evNode96_check
  · exact evNode97_check
  · exact evNode98_check
  · exact evNode99_check

end NavierStokes.Nonuniqueness.EvenResidual
