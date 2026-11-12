#!/usr/bin/env python3
"""Write the regular-cell range modules GramIntegration/RegularCells/TableChecks/*.lean.

usage: generate_table_checks.py [OUTPUT_DIRECTORY]
The default output directory is the TableChecks folder next to this Computation folder.
"""
import os
import sys
D = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),
    '..', 'GramIntegration', 'RegularCells', 'TableChecks')
NS='DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells'
HDR='''/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

{imports}

/-!
# {title}

{body}
-/

@[expose] public section

namespace {ns}

open CAS.Numerics

'''
def imp(mod):
    return f'public import {NS}.{mod}\npublic import CAS.Numerics.Tactic\npublic meta import {NS}.{mod}'
def ranges_case(name_fn, starts, counts, var, fname, check, lo, hi, doc):
    # lemma: lo ≤ var → var < hi → check var = true
    lines=[f'/-- {doc} -/',
           f'theorem {fname} {{{var} : ℕ}} (h₁ : {lo} ≤ {var}) (h₂ : {var} < {hi}) :',
           f'    {check} {var} = true := by']
    for idx,(s,c) in enumerate(zip(starts,counts)):
        e=s+c
        if idx < len(starts)-1:
            lines.append(f'  rcases Nat.lt_or_ge {var} {e} with h | h')
            lines.append(f'  · exact natAll_range_spec {name_fn(s)} (by omega) (by omega)')
        else:
            lines.append(f'  exact natAll_range_spec {name_fn(s)} (by omega) (by omega)')
    return '\n'.join(lines)+'\n\n'
# ordinary rows
per_mod=792; per_thm=132
for m in range(10):
    lo=m*per_mod; hi=lo+per_mod
    starts=list(range(lo,hi,per_thm)); counts=[per_thm]*len(starts)
    s=HDR.format(imports=imp('ReplayBalls'), title=f'Ball checks of the ordinary signed Gram rows {lo} to {hi-1}',
        body=f'The ordinary rows `{lo}` to `{hi-1}` (panels `{lo+16}` to `{hi+15}`) pass `ordinaryBallCheck`, in ranges of\n{per_thm} rows.', ns=NS)
    for st in starts:
        s+=f'''/-- The ordinary rows `{st}` to `{st+per_thm-1}` pass the ball check. -/
theorem ordinary_rows_checked_{st} :
    natAll {per_thm} (fun k ↦ ordinaryBallCheck ({st} + k)) = true := by
  cega [fast]

'''
    s+=ranges_case(lambda x: f'ordinary_rows_checked_{x}', starts, counts, 'k', f'ordinaryBallCheck_of_range_{m}', 'ordinaryBallCheck', lo, hi,
        f'The ordinary rows `{lo}` to `{hi-1}` pass the ball check.')
    s+=f'end {NS}\n'
    open(f'{D}/Ordinary{m}.lean','w').write(s)
# integral blocks
blocks=[(0,33),(33,33),(66,33)]
per=5
for m,(lo,cnt) in enumerate(blocks):
    hi=lo+cnt
    starts=list(range(lo,hi,per)); counts=[min(per,hi-x) for x in starts]
    s=HDR.format(imports=imp('IntegralBlocks'), title=f'Exact checks of the integral blocks {lo} to {hi-1}',
        body=f'The integral matrices of the ordinary blocks `{lo}` to `{hi-1}` pass `integralBlockPairCheck`, in ranges\nof {per} blocks.', ns=NS)
    for st,c in zip(starts,counts):
        s+=f'''/-- The blocks `{st}` to `{st+c-1}` pass the pair check. -/
theorem integral_blocks_checked_{st} :
    natAll {c} (fun k ↦ integralBlockPairCheck ({st} + k)) = true := by
  cega [fast]

'''
    s+=ranges_case(lambda x: f'integral_blocks_checked_{x}', starts, counts, 'b', f'integralBlockPairCheck_of_range_{m}', 'integralBlockPairCheck', lo, hi,
        f'The blocks `{lo}` to `{hi-1}` pass the pair check.')
    s+=f'end {NS}\n'
    open(f'{D}/Integral{m}.lean','w').write(s)
# right
s=HDR.format(imports=imp('RightRangesBalls')+'\n'+imp('IntegralBlocks').split('\n')[0]+'\n'+imp('IntegralBlocks').split('\n')[2], title='Checks of the normalized right-collar rows and their integral',
    body='The sixty-three normalized rows pass `rightBallCheck`, and their integral matrix passes\n`rightIntegralPairCheck`.', ns=NS)
s=s.replace('public import CAS.Numerics.Tactic\npublic meta import '+NS+'.RightRangesBalls\npublic import '+NS+'.IntegralBlocks','public import '+NS+'.IntegralBlocks\npublic import CAS.Numerics.Tactic\npublic meta import '+NS+'.RightRangesBalls')
s+='''/-- The normalized rows pass the ball check. -/
theorem right_rows_checked : natAll 63 (fun k ↦ rightBallCheck (0 + k)) = true := by
  cega [fast]

/-- The integral matrix of the normalized rows passes the pair check. -/
theorem right_integral_checked : rightIntegralPairCheck = true := by
  cega [fast]

'''+f'end {NS}\n'
open(f'{D}/Right.lean','w').write(s)
print('ok')
