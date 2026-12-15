/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Chains
import HolderConstants.Vertical.Walks
import HolderConstants.Vertical.Steps.Part15

/-!
# The kernel checks of the walks of `C₃(τ)`, part 16 of 16

The kernel checks the steps 230 to 334 of the walk of rows of `C₃(τ)` and the steps 0 to 1321 of the
walk of the remainder of `C₃(τ)`, one theorem a step (`chain_steps`).
-/

namespace HolderConstants

set_option maxRecDepth 100000 in
chain_steps verticalRows verticalRowStep 230 100

set_option maxRecDepth 100000 in
chain_steps verticalRows verticalRowStep 330 5

set_option maxRecDepth 100000 in
chain_steps verticalRemainder verticalRemainderStep 0 100

set_option maxRecDepth 100000 in
chain_steps verticalRemainder verticalRemainderStep 100 100

set_option maxRecDepth 100000 in
chain_steps verticalRemainder verticalRemainderStep 200 100

set_option maxRecDepth 100000 in
chain_steps verticalRemainder verticalRemainderStep 300 100

set_option maxRecDepth 100000 in
chain_steps verticalRemainder verticalRemainderStep 400 100

set_option maxRecDepth 100000 in
chain_steps verticalRemainder verticalRemainderStep 500 100

set_option maxRecDepth 100000 in
chain_steps verticalRemainder verticalRemainderStep 600 100

set_option maxRecDepth 100000 in
chain_steps verticalRemainder verticalRemainderStep 700 100

set_option maxRecDepth 100000 in
chain_steps verticalRemainder verticalRemainderStep 800 100

set_option maxRecDepth 100000 in
chain_steps verticalRemainder verticalRemainderStep 900 100

set_option maxRecDepth 100000 in
chain_steps verticalRemainder verticalRemainderStep 1000 100

set_option maxRecDepth 100000 in
chain_steps verticalRemainder verticalRemainderStep 1100 100

set_option maxRecDepth 100000 in
chain_steps verticalRemainder verticalRemainderStep 1200 100

set_option maxRecDepth 100000 in
chain_steps verticalRemainder verticalRemainderStep 1300 22

end HolderConstants
