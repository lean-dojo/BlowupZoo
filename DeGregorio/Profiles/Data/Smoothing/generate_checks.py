#!/usr/bin/env python3
"""Write the smoothing transition modules Transitions<i>.lean and the assembling Checks.lean.

usage: generate_checks.py [SPEC]
SPEC lists the region ranges of each closed statement, modules separated by '|', for example
'0:3,3:6|6:9,9:12'. The default reproduces the committed modules: three modules of seven
statements, each statement covering three regions of thirty transitions.
"""
import os
import sys
root = os.path.dirname(os.path.abspath(__file__)) + '/'
default = '|'.join(','.join('%d:%d' % (a, a + 3) for a in range(m, m + 21, 3)) for m in (0, 21, 42))
spec = sys.argv[1] if len(sys.argv) > 1 else default
mods=[[tuple(map(int,r.split(':'))) for r in m.split(',')] for m in spec.split('|')]
hdr='''/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

'''
allranges=[]
for mi,ranges in enumerate(mods):
    lo=ranges[0][0]; hi=ranges[-1][1]
    out=hdr+'''public import DeGregorio.Profiles.Data.SmoothingTables
public meta import DeGregorio.Profiles.Data.SmoothingTables
public import CAS.Numerics.Tactic

/-!
# Smoothing transitions of regions %d to %d

The smoothing transitions of these regions, from natural-number checks of every node.
Written by `generate_checks.py`.
-/

@[expose] public section

namespace DeGregorio.Profiles.ReplayTables

open CAS.Numerics
''' % (lo, hi-1)
    for (a,b) in ranges:
        out+='''
/-- The thirty transitions of each region from %d to %d pass the natural-number checks. -/
theorem transitions_checked_%d :
    natAll %d (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (%d + u) + k))) = true := by
  cega [fast]
''' % (a, b-1, a, b-a, a)
        allranges.append((a,b,mi))
    out+='''
end DeGregorio.Profiles.ReplayTables
'''
    open(root+'Transitions%d.lean'%mi,'w').write(out)
# Checks module
out=hdr
for mi in range(len(mods)):
    out+='public import DeGregorio.Profiles.Data.Smoothing.Transitions%d\n'%mi
out+='''public meta import DeGregorio.Profiles.Data.SmoothingTables
public import CAS.Numerics.PairChecks
public import CAS.Numerics.Tactic

/-!
# Checks of the smoothing replay

The initial windows and all transitions of the smoothing replay pass their natural-number
checks. Written with the transition modules by `generate_checks.py`.
-/

@[expose] public section

namespace DeGregorio.Profiles.ReplayTables

open CAS.Numerics

/-- The initial window of every region agrees with the original words. -/
theorem initial_checked : natAll 63 (fun r ↦ initialCheck (31 * r)) = true := by
  cega [fast]

/-- The thirty transitions of every region pass the natural-number checks. -/
theorem transitions_checked {r : ℕ} (hr : r < 63) :
    natAll 30 (fun k ↦ transitionCheck (31 * r + k)) = true := by
'''
for idx,(a,b,mi) in enumerate(allranges):
    last = idx == len(allranges)-1
    if not last:
        out+='  by_cases h%d : r < %d\n' % (b, b)
        out+='  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))\n'
        out+='      transitions_checked_%d (by omega) (by omega)\n' % a
    else:
        out+='  exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))\n'
        out+='    transitions_checked_%d (by omega) (by omega)\n' % a
out+='''
end DeGregorio.Profiles.ReplayTables
'''
open(root+'Checks.lean','w').write(out)
print('modules',len(mods),'theorems',len(allranges))
