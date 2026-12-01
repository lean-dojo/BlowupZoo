/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0544
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4448` to `4455` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4448` to `4455`
add?

## The idea

For each of these nodes the kernel computes the rows of the 25 residual tables and of the
weighted velocity of the eigenfunction from the stored coefficients, and tests the stored
value of the node: the form `⟨V, V⟩`, and for every field the forms `⟨R_j, V⟩` and
`⟨T_j, T_j⟩`, each against a stored number with a tolerance, with the caps of the rows. The
stored numbers are floating point values written here as literals; they prove nothing. A
node is two declarations, because the kernel keeps every value that it computes until the
end of a declaration. Each is closed by `cega`, which in the default build has the kernel
evaluate the test.

## Main results

All for one example, the November data.

* `node4448` to `node4455`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4448_first`, `_second` to `node4455_first`, `_second`: the two tests of a
  node.

## Relations

`firstCheck` and `fieldsCheck` are those of `NodeCheck.lean`. The import of an earlier module of
nodes orders the build only: nothing of that module is used here.

## What stays open

That a passed test encloses the integrals in `θ` at the node is not proved in this module.
Written by `Computation/Exact/generate-odd-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored value of the node `4448`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4448 : ℕ :=
  consChunk 288 0x80000000000003dc26929b1b8000000000000506c3fdd5607ffffffffffffa75dd27ce45 <|
  consChunk 288 0x80000000000001e2669b45f17ffffffffffffdc70682fe5f7ffffffffffffd3d56d3e4df <|
  consChunk 288 0x7ffffffffffffeee98d3be3980000000000000771cb51d537ffffffffffffe9799d97ac8 <|
  consChunk 288 0x80000000000000556b5cee2b7fffffffffffff62893c960680000000000000c882d2f551 <|
  consChunk 288 0x7fffffffffffff8dd61b8ee27fffffffffffffab158162098000000000000083d1f43059 <|
  consChunk 288 0x7fffffffffffffdde33082d1800000000000005f4f4b59918000000000000007eaeccbfd <|
  consChunk 288 0x7fffffffffffffeaf4db098b80000000000000377ca963537fffffffffffffbd73964cfd <|
  consChunk 288 0x7fffffffffffffcca3202c457ffffffffffffff96bda6f967fffffffffffffbf623d4759 <|
  consChunk 288 0x80000004d45cc2a89db341e080000005bb550790d70ab5ea7ffffffffffffffe18c52c2e <|
  consChunk 288 0x80000000c27280e523b012d280000001619b1180b23f814c80000002e5b7e8b9600fa22b <|
  consChunk 288 0x8000000008d2241ce441dd4a800000004dfc19aa1897b19e800000007f1b84c17a208b6e <|
  consChunk 288 0x800000000fcc3e12dc6ab892800000001f4063f7ce9fdd818000000036b2ff7f6d828ffb <|
  consChunk 288 0x8000000005a6bf77a75ab2998000000008d201f8d671056b80000000043b27664c2093e9 <|
  consChunk 288 0x8000000005339b13d5cae43d8000000000326eec71a89fd7800000000734532958a7b9c5 <|
  consChunk 288 0x8000000002c5e679e2f5c97d800000000224bd02144bc84f80000000014d79be4bf03b11 <|
  consChunk 288 0x80000000003ce6a179c4dc2780000000037b35ab6fb5cf798000000000462830084d40dd <|
  consChunk 288 0x800000000000000076bf0a898000000000247f6ea8ed25d98000000001e6a0a19ba98eb1 <|
  0x800000000009f2e78066d52d800000000009f328b2d73f3e8000000000000000040af641

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4448` pass. -/
theorem node4448_first : firstCheck 4448 node4448 = true := by
  cega

/-- The fields `13` to `24` of the node `4448` pass. -/
theorem node4448_second : fieldsCheck 13 12 4448 node4448 = true := by
  cega

/-- The stored value of the node `4449`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4449 : ℕ :=
  consChunk 288 0x80000000000003d4ed629f5f800000000000050039ccde5f7ffffffffffffa7a67930629 <|
  consChunk 288 0x80000000000001dfeeaba14a7ffffffffffffdca74d8840f7ffffffffffffd42bcdba144 <|
  consChunk 288 0x7ffffffffffffef0ea7389f88000000000000076477182f17ffffffffffffe99f4dcdaa2 <|
  consChunk 288 0x8000000000000055109468eb7fffffffffffff6340d0c84c80000000000000c6ee7f9c51 <|
  consChunk 288 0x7fffffffffffff8ea669c1017fffffffffffffabbf9146048000000000000083598c3ef2 <|
  consChunk 288 0x7fffffffffffffde89c7834b800000000000005e8b347b3c8000000000000007ecbf0b82 <|
  consChunk 288 0x7fffffffffffffeb23fd6c138000000000000036f1ce89617fffffffffffffbdb18323b3 <|
  consChunk 288 0x7fffffffffffffccd746926e7ffffffffffffff9da6e8d797fffffffffffffbfb2580c5d <|
  consChunk 288 0x80000004ce9f18a0604a998f80000005b5a638dd76f8a0977ffffffffffffffdcf958482 <|
  consChunk 288 0x80000000c1697a0213b8d4f9800000015fb4f03d832256b780000002e1c961d364bac45e <|
  consChunk 288 0x8000000008c7c7f7d15d1c31800000004da434e5e510409c800000007e7d985d1b628dd1 <|
  consChunk 288 0x800000000fb2bcafaee1354f800000001f11f735e7e43d3e80000000367177046175233d <|
  consChunk 288 0x80000000059e7481315e0bc18000000008c75c96c8d8685c800000000434aaa3c30181d3 <|
  consChunk 288 0x80000000052d7f2d36d2b22480000000003221cca8938f7780000000072b9f3ba315d9ee <|
  consChunk 288 0x8000000002c304a6342047868000000002234b8fdf6a252a80000000014cedbee757baa8 <|
  consChunk 288 0x80000000003d366a6a965247800000000376ee5895b0bea980000000004688b7bb7f989b <|
  consChunk 288 0x800000000000000078be96bf800000000024499de5f28fd28000000001e22e6d3fe0a689 <|
  0x800000000009f6dd55d67ff2800000000009f718a4ac82f680000000000000000417c728

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4449` pass. -/
theorem node4449_first : firstCheck 4449 node4449 = true := by
  cega

/-- The fields `13` to `24` of the node `4449` pass. -/
theorem node4449_second : fieldsCheck 13 12 4449 node4449 = true := by
  cega

/-- The stored value of the node `4450`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4450 : ℕ :=
  consChunk 288 0x80000000000003cd7d9fe19780000000000004f9693eed257ffffffffffffa7f3953043e <|
  consChunk 288 0x80000000000001dd621bd16b7ffffffffffffdcdf8eda5e27ffffffffffffd4843aeedd9 <|
  consChunk 288 0x7ffffffffffffef34b67bc6680000000000000756b6972307ffffffffffffe9c63c968a8 <|
  consChunk 288 0x8000000000000054b33a850e7fffffffffffff63fc84c5c880000000000000c552d406bb <|
  consChunk 288 0x7fffffffffffff8f7f0b0f007fffffffffffffac6dd8f4e68000000000000082da6ae960 <|
  consChunk 288 0x7fffffffffffffdf335c0156800000000000005dc204bac28000000000000007f0c0fb63 <|
  consChunk 288 0x7fffffffffffffeb579aee10800000000000003666d289117fffffffffffffbdf28c4c50 <|
  consChunk 288 0x7fffffffffffffcd0e7b85767ffffffffffffffa4baf852a7fffffffffffffc003c2bcf9 <|
  consChunk 288 0x80000004c8e4806db11df6e580000005aff59c39f00425937ffffffffffffffd8852279d <|
  consChunk 288 0x80000000c062ba8c24108016800000015dd37a49debcea3a80000002dde19da6f71ed3d0 <|
  consChunk 288 0x8000000008bd7aae73097fbe800000004d4ce0ee5f9660ff800000007de0b8057cf3f656 <|
  consChunk 288 0x800000000f9980c98663a75e800000001ee3d76080bf92298000000036305350abd27b20 <|
  consChunk 288 0x8000000005963784dd7f76618000000008bcce5660d2e15780000000042e44b907f311a2 <|
  consChunk 288 0x8000000005277a638b263232800000000031d721d58ca6df800000000723012ac6d3338f <|
  consChunk 288 0x8000000002c01648c8e70ef9800000000221de6319733a8f80000000014c66b2b8ca9740 <|
  consChunk 288 0x80000000003d8694a2b9c0e2800000000372a19aaf0abcdf800000000046e8c0e304e47d <|
  consChunk 288 0x80000000000000007ac8b09d8000000000240e4ee1bc97778000000001ddc57a7f568adf <|
  0x800000000009faba1b4db5d0800000000009faef713d991680000000000000000424b035

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4450` pass. -/
theorem node4450_first : firstCheck 4450 node4450 = true := by
  cega

/-- The fields `13` to `24` of the node `4450` pass. -/
theorem node4450_second : fieldsCheck 13 12 4450 node4450 = true := by
  cega

/-- The stored value of the node `4451`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4451 : ℕ :=
  consChunk 288 0x80000000000003c5d7c1734280000000000004f252959b467ffffffffffffa84524d707b <|
  consChunk 288 0x80000000000001dac11b455b7ffffffffffffdd19265c8847ffffffffffffd4deacd5bec <|
  consChunk 288 0x7ffffffffffffef5bb69166e800000000000007488ae81577ffffffffffffe9ee677be7c <|
  consChunk 288 0x800000000000005453537b8d7fffffffffffff64bc3bae9380000000000000c3b0193fe3 <|
  consChunk 288 0x7fffffffffffff905ff916197fffffffffffffad204999cd800000000000008254843be7 <|
  consChunk 288 0x7fffffffffffffdfdfbe78e7800000000000005cf3db869c8000000000000007f6f2e273 <|
  consChunk 288 0x7fffffffffffffeb8fbf6a468000000000000035dbebcd257fffffffffffffbe36b3b6d5 <|
  consChunk 288 0x7fffffffffffffcd48d317fa7ffffffffffffffabf7bbbd97fffffffffffffc05677963e <|
  consChunk 288 0x80000004c32d8265ca93945180000005aa43adec2dc0fc067ffffffffffffffd432c02f8 <|
  consChunk 288 0x80000000bf5e622b8f9e8063800000015bf6e64b6dd1283e80000002da01057f91140996 <|
  consChunk 288 0x8000000008b33e83cf02f7a9800000004cf630632ebad4ca800000007d44fb560084fb80 <|
  consChunk 288 0x800000000f808ef216b14b65800000001eb60e89567177c18000000035efa39fe1724eb5 <|
  consChunk 288 0x80000000058e08d78f6d645b8000000008b25906692b10bd800000000427f6b222f2d32e <|
  consChunk 288 0x8000000005218def80fa13758000000000318ef830dcd32f80000000071a7bcce96e408d <|
  consChunk 288 0x8000000002bd1c3d7a4518eb80000000022075a1963b90ec80000000014be4d3c7218d13 <|
  consChunk 288 0x80000000003dd6cda0c4c8a380000000036e510e832e2d4c800000000047487344645a92 <|
  consChunk 288 0x80000000000000007cdd8966800000000023cd1fddd2bf7d8000000001d96610b24a2c6b <|
  0x800000000009fe7dbaf2cb5e800000000009fead02785bea80000000000000000431b18f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4451` pass. -/
theorem node4451_first : firstCheck 4451 node4451 = true := by
  cega

/-- The fields `13` to `24` of the node `4451` pass. -/
theorem node4451_second : fieldsCheck 13 12 4451 node4451 = true := by
  cega

/-- The stored value of the node `4452`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4452 : ℕ :=
  consChunk 288 0x80000000000003bdfc1db9e580000000000004eaf5efe4827ffffffffffffa89b289002f <|
  consChunk 288 0x80000000000001d80bc13f7c7ffffffffffffdd540fec1f77ffffffffffffd53b1d34918 <|
  consChunk 288 0x7ffffffffffffef83a41e09980000000000000739f4b74647ffffffffffffea17cd44dba <|
  consChunk 288 0x8000000000000053f0db282f7fffffffffffff657fe639f880000000000000c206885d65 <|
  consChunk 288 0x7fffffffffffff9149355af07fffffffffffffadd6d57a8f8000000000000081c7c17e00 <|
  consChunk 288 0x7fffffffffffffe08ec4240b800000000000005c20d356548000000000000007ff56f0a6 <|
  consChunk 288 0x7fffffffffffffebcc73047680000000000000355149cca37fffffffffffffbe7dfcb847 <|
  consChunk 288 0x7fffffffffffffcd866496777ffffffffffffffb35ad3dce7fffffffffffffc0aa771dfe <|
  consChunk 288 0x80000004bd7a7221ef324a4f80000005a490b56fff715f917ffffffffffffffd0055d182 <|
  consChunk 288 0x80000000be5c825e2082a3aa800000015a1f5406cde742ce80000002d627dac06acb746c <|
  consChunk 288 0x8000000008a914cdb90c4e3e800000004ca02e456ae4786a800000007caa6f8901c166cf <|
  consChunk 288 0x800000000f67e95b7d7a85fd800000001e88a2564dce33e88000000035af70a24f36f3f2 <|
  consChunk 288 0x800000000585e8ce5261138d8000000008a7fd3b7820edce800000000421c0ea160d45b1 <|
  consChunk 288 0x80000000051bba87228ef031800000000031496140d058d980000000071210ff3bbcfdbe <|
  consChunk 288 0x8000000002ba16e6de3a699780000000021f116ccbb59e4280000000014b67eb9d3353c8 <|
  consChunk 288 0x80000000003e26d2a647e7bc800000000369fdeed939baab800000000047a80622afdd63 <|
  consChunk 288 0x80000000000000007efd532d80000000002385c7b13f79da8000000001d510509ae1b620 <|
  0x80000000000a022820b9e92e80000000000a02514417e04c8000000000000000043ecb5c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4452` pass. -/
theorem node4452_first : firstCheck 4452 node4452 = true := by
  cega

/-- The fields `13` to `24` of the node `4452` pass. -/
theorem node4452_second : fieldsCheck 13 12 4452 node4452 = true := by
  cega

/-- The stored value of the node `4453`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4453 : ℕ :=
  consChunk 288 0x80000000000003b5eadb8dac80000000000004e35339f16d7ffffffffffffa8f5a3d1022 <|
  consChunk 288 0x80000000000001d54203ef6e7ffffffffffffdd9049b39337ffffffffffffd5998862f5b <|
  consChunk 288 0x7ffffffffffffefac7d3e3118000000000000072af41d60a7ffffffffffffea426e6755d <|
  consChunk 288 0x80000000000000538bc305507fffffffffffff6647863d3380000000000000c05645b72a <|
  consChunk 288 0x7fffffffffffff923acbc6367fffffffffffffae917165a6800000000000008133fe769d <|
  consChunk 288 0x7fffffffffffffe140481361800000000000005b48ff522b800000000000000809f111cb <|
  consChunk 288 0x7fffffffffffffec0dba8ac08000000000000034c713253d7fffffffffffffbec86da949 <|
  consChunk 288 0x7fffffffffffffcdc74c40d67ffffffffffffffbae1a01987fffffffffffffc0ffca3890 <|
  consChunk 288 0x80000004b7cb63f7306b7b67800000059edcbc14bb86cbe87ffffffffffffffcc003d12b <|
  consChunk 288 0x80000000bd5d1aa90924683d80000001584cc6627e33383680000002d2562d90de2554e5 <|
  consChunk 288 0x80000000089efdbeeca547d5800000004c4adc3407c7b35d800000007c1114e345c21fac <|
  consChunk 288 0x800000000f4f8f684b8630d5800000001e5b9317b3cc453e80000000356fbb10136aa61c <|
  consChunk 288 0x80000000057dd7b41fb4ae3180000000089dba158edb6f3a80000000041ba2e9569e44df <|
  consChunk 288 0x80000000051600360855c94980000000003106746868c3d5800000000709c16d8e80858f <|
  consChunk 288 0x8000000002b7060e7c9ebb3380000000021db1da0fae82f780000000014aef3e863d99da <|
  consChunk 288 0x80000000003e76754bf094a0800000000365a8fdc6009fb980000000004807c244cb88b7 <|
  consChunk 288 0x8000000000000000812840df80000000002338193b6f5d6c8000000001d0c42bddd04476 <|
  0x80000000000a05b93a352e6780000000000a05dc237496508000000000000000044bfdc2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4453` pass. -/
theorem node4453_first : firstCheck 4453 node4453 = true := by
  cega

/-- The fields `13` to `24` of the node `4453` pass. -/
theorem node4453_second : fieldsCheck 13 12 4453 node4453 = true := by
  cega

/-- The stored value of the node `4454`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4454 : ℕ :=
  consChunk 288 0x80000000000003ada3ee765480000000000004db6a28b1677ffffffffffffa9549d60630 <|
  consChunk 288 0x80000000000001d263b708147ffffffffffffddcdd44adb07ffffffffffffd5f9ed7749f <|
  consChunk 288 0x7ffffffffffffefd6418c94d8000000000000071b889bd5a7ffffffffffffea6e4d1501c <|
  consChunk 288 0x800000000000005323f25c247fffffffffffff67132e8ca280000000000000be9f60cf0b <|
  consChunk 288 0x7fffffffffffff9334d27c0f7fffffffffffffaf50158ef180000000000000809909b3dd <|
  consChunk 288 0x7fffffffffffffe1f42aaa23800000000000005a6c6adb2d800000000000000816c622ae <|
  consChunk 288 0x7fffffffffffffec5398434780000000000000343d658caf7fffffffffffffbf1610d84c <|
  consChunk 288 0x7fffffffffffffce0babecb27ffffffffffffffc2894b1137fffffffffffffc15682bea1 <|
  consChunk 288 0x80000004b22030425bac7df580000005992791389c9b31667ffffffffffffffc826b0a96 <|
  consChunk 288 0x80000000bc6018ba1e45aec280000001567f23b33bf4a51a80000002ce8bde41aab7f794 <|
  consChunk 288 0x800000000894f870d10abb19800000004bf632b6c1732642800000007b78def8c80ff4c7 <|
  consChunk 288 0x800000000f377dd70b8acb2d800000001e2edc080286a3658000000035307bf87d0e9079 <|
  consChunk 288 0x800000000575d5c1a98975b28000000008938d59c3b9ca768000000004159b722c3f8744 <|
  consChunk 288 0x8000000005105e592f9bb8d3800000000030c64da1da30838000000007018c9d5125a51c <|
  consChunk 288 0x8000000002b3e8ea8a53e1a480000000021c56ed8961b98980000000014a79923b20fb5a <|
  consChunk 288 0x80000000003ec599b99ddd4a80000000036152877b721b4f80000000004868005ee997ad <|
  consChunk 288 0x8000000000000000835e863d800000000022e402362e23018000000001cc81663762c0d8 <|
  0x80000000000a0930f4392a5580000000000a094d8d28c0858000000000000000045948e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4454` pass. -/
theorem node4454_first : firstCheck 4454 node4454 = true := by
  cega

/-- The fields `13` to `24` of the node `4454` pass. -/
theorem node4454_second : fieldsCheck 13 12 4454 node4454 = true := by
  cega

/-- The stored value of the node `4455`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4455 : ℕ :=
  consChunk 288 0x80000000000003a5271ec38180000000000004d33a4224e97ffffffffffffa9b81ed9a38 <|
  consChunk 288 0x80000000000001cf709210fd7ffffffffffffde0cb24c7257ffffffffffffd65c4dd2fd8 <|
  consChunk 288 0x7fffffffffffff000f1ce96a8000000000000070bb13c7ea7ffffffffffffea9b6ce1bf4 <|
  consChunk 288 0x8000000000000052b94899877fffffffffffff67e2ff483980000000000000bce1d8dfac <|
  consChunk 288 0x7fffffffffffff9437671b4b7fffffffffffffb012bdab8e800000000000007ff6a7c162 <|
  consChunk 288 0x7fffffffffffffe2aa4fa25880000000000000598b1b095e800000000000000825dab750 <|
  consChunk 288 0x7fffffffffffffec9e0cf46d8000000000000033b457922b7fffffffffffffbf66f49a26 <|
  consChunk 288 0x7fffffffffffffce53aa688e7ffffffffffffffca4edcc5a7fffffffffffffc1aeba75a2 <|
  consChunk 288 0x80000004ac7883b298cfcd1e800000059370db1b21ce7eea7ffffffffffffffc47c04e5e <|
  consChunk 288 0x80000000bb655c64aa02eb638000000154b63c2de6c274d680000002cac8a901e75b98f9 <|
  consChunk 288 0x80000000088b032a5b9d30ab800000004ba22383ce52d97c800000007ae1b7b4f2feb692 <|
  consChunk 288 0x800000000f1faf7d2ba90675800000001e0274a35f55de638000000034f1a6b8ef1041b1 <|
  consChunk 288 0x80000000056de318ed30baee80000000088973d973d018f380000000040fa8b77391f0b8 <|
  consChunk 288 0x80000000050ad3bf31e5f2ea800000000030890aec650b808000000006f971392a7a8396 <|
  consChunk 288 0x8000000002b0be47aa3c4dc780000000021b0098e18bc0e480000000014a054edb5c6021 <|
  consChunk 288 0x80000000003f142eca31987180000000035cfa7d6c73b9ed800000000048c923e7124fd2 <|
  consChunk 288 0x800000000000000085a057e88000000000228985e31590138000000001c847a034339bac <|
  0x80000000000a0c8f3cd8145d80000000000a0ca56f0bb67180000000000000000466acf5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4455` pass. -/
theorem node4455_first : firstCheck 4455 node4455 = true := by
  cega

/-- The fields `13` to `24` of the node `4455` pass. -/
theorem node4455_second : fieldsCheck 13 12 4455 node4455 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
