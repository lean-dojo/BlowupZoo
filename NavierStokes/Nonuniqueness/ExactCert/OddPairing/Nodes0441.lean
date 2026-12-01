/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0429
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3528` to `3535` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3528` to `3535`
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

* `node3528` to `node3535`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3528_first`, `_second` to `node3535_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3528`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3528 : ℕ :=
  consChunk 288 0x80000000000007a9d3c42b3980000000000009c0083fd6f77ffffffffffff5e89f542edb <|
  consChunk 288 0x80000000000002f62ba857ea7ffffffffffffc75d1029a677ffffffffffffaf66940799e <|
  consChunk 288 0x7ffffffffffffde0f3eb00b680000000000000e3b15bdd7c7ffffffffffffd7e6a52e5e1 <|
  consChunk 288 0x80000000000000783a3c81c87fffffffffffff089c2566348000000000000174165a8a68 <|
  consChunk 288 0x7fffffffffffff3560c7561c7fffffffffffff5f66d623a580000000000000cba514bcf5 <|
  consChunk 288 0x7fffffffffffffa84de0a9fe80000000000000aec6fde5a57ffffffffffffffed0c40aad <|
  consChunk 288 0x7fffffffffffffd42aa90099800000000000006ab03120377fffffffffffff932518379a <|
  consChunk 288 0x7fffffffffffffac41dc92367fffffffffffffe0d0d35e4c7fffffffffffff95f2bbb184 <|
  consChunk 288 0x80000005e3a900ef641c2a7b800000064ec4c95d91d8bdad80000000000000056f8c0bc9 <|
  consChunk 288 0x80000000e4b3680736ac274a80000001bdde0607dfd4a2a580000003c838b9e10973b860 <|
  consChunk 288 0x800000000b936ec89efb1e9f80000000664598b1303bd2f48000000096fb2681c9c01fb3 <|
  consChunk 288 0x80000000113d818a97217c73800000002572d8c1f6c7898280000000489d3c3911201468 <|
  consChunk 288 0x800000000777984b4ae91692800000000a983ff6136daf968000000004d8fa4be3b69318 <|
  consChunk 288 0x8000000007214ae14fb1880580000000004279d0d2c68328800000000a6aaeebe7c19ce0 <|
  consChunk 288 0x8000000002f776a11b7a8a6380000000027e10d4c8d52c898000000001f72db251ab64a7 <|
  consChunk 288 0x8000000000577c37d7806cae8000000003801bd795d68d4a80000000006d1d164c01f424 <|
  consChunk 288 0x800000000000000140bba6c6800000000020a928745bd27d80000000025d2847e3463d99 <|
  0x80000000000cda4d95691fe880000000000cde390598077f8000000000000000078831a8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3528` pass. -/
theorem node3528_first : firstCheck 3528 node3528 = true := by
  cega

/-- The fields `13` to `24` of the node `3528` pass. -/
theorem node3528_second : fieldsCheck 13 12 3528 node3528 = true := by
  cega

/-- The stored value of the node `3529`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3529 : ℕ :=
  consChunk 288 0x80000000000007a2c9b9252280000000000009b37b0552f97ffffffffffff5f67f97bb4f <|
  consChunk 288 0x80000000000002f3472b832a7ffffffffffffc77315ad6a67ffffffffffffaf8a9054c50 <|
  consChunk 288 0x7ffffffffffffde27e81101980000000000000e287b992437ffffffffffffd818f5fe392 <|
  consChunk 288 0x8000000000000077ef1c6aa27fffffffffffff08dd7dfca78000000000000174314222bc <|
  consChunk 288 0x7fffffffffffff36aeee335d7fffffffffffff5fb0d38c7180000000000000ca232f8643 <|
  consChunk 288 0x7fffffffffffffa8158a301880000000000000ae405495f27fffffffffffffff49d8ece7 <|
  consChunk 288 0x7fffffffffffffd4c7d73497800000000000006b412cbc4a7fffffffffffff93ca1c9804 <|
  consChunk 288 0x7fffffffffffffacf67fafd97fffffffffffffe08946227a7fffffffffffff961825b19a <|
  consChunk 288 0x80000005e663180cf17ee21e80000006508b9ea14e81ab5c80000000000000063b16becd <|
  consChunk 288 0x80000000e5d41748b9b0d49c80000001c0229ac466875ab180000003cb97efb2c9824034 <|
  consChunk 288 0x800000000b99c2539879dcb980000000666b4e82349c760580000000975d3919e01f65fd <|
  consChunk 288 0x800000001155c0ca1cc4c7388000000025b71c48474c26188000000048eaa6b6b5e071f8 <|
  consChunk 288 0x8000000007803ce273cdee45800000000a943330cbfd3d258000000004dce389bf32a917 <|
  consChunk 288 0x80000000072b9981e372de028000000000435804fb8583bc800000000a6a2183cf801c2d <|
  consChunk 288 0x800000000300fc80e76fe3d980000000027e8f56c96bb3828000000001fc256c20c204a8 <|
  consChunk 288 0x800000000058344764566ac080000000038141369282a82680000000006be9de544f6527 <|
  consChunk 288 0x80000000000000013aea72fa800000000021b282b850c01080000000025c3236f440a697 <|
  0x80000000000cda186ce02b0a80000000000cddf83d5f4b4180000000000000000775e3cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3529` pass. -/
theorem node3529_first : firstCheck 3529 node3529 = true := by
  cega

/-- The fields `13` to `24` of the node `3529` pass. -/
theorem node3529_second : fieldsCheck 13 12 3529 node3529 = true := by
  cega

/-- The stored value of the node `3530`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3530 : ℕ :=
  consChunk 288 0x800000000000079babf1ab5c80000000000009a6e32813517ffffffffffff6046a1a8f59 <|
  consChunk 288 0x80000000000002f062c6666f7ffffffffffffc789bb75f4e7ffffffffffffafafd32e992 <|
  consChunk 288 0x7ffffffffffffde4163da94680000000000000e15c4cb9ff7ffffffffffffd84b7cf7cdb <|
  consChunk 288 0x8000000000000077a7e4ddda7fffffffffffff091cb99bc9800000000000017442715834 <|
  consChunk 288 0x7fffffffffffff380021dd857fffffffffffff5ffd47530380000000000000c8a74c7abf <|
  consChunk 288 0x7fffffffffffffa7e7b2238380000000000000adb3a8a6627fffffffffffffffc636289c <|
  consChunk 288 0x7fffffffffffffd56985c327800000000000006bcdbf875b7fffffffffffff946f19fc5b <|
  consChunk 288 0x7fffffffffffffada73ad6d27fffffffffffffe04b4f12a57fffffffffffff96389c8b0f <|
  consChunk 288 0x80000005e913e67aa32310c1800000065248f46febba258380000000000000070387ed0f <|
  consChunk 288 0x80000000e6f573382b9cd68b80000001c26682476e389f4480000003cef190b79dc122b2 <|
  consChunk 288 0x800000000b9fe790a7756bc080000000668feb57963d99568000000097bf70c1f51de825 <|
  consChunk 288 0x80000000116e70782085a9eb8000000025fb78ceb95553e4800000004936cb826c6c560d <|
  consChunk 288 0x800000000788dd9b077f3e24800000000a904bfabbb88e6c8000000004e0f2b65e0d2834 <|
  consChunk 288 0x800000000735af68bdf50a8280000000004437f875aad21a800000000a69385deddb095a <|
  consChunk 288 0x80000000030aa4dcc09b6ab380000000027f108149291583800000000200f6522432eb8d <|
  consChunk 288 0x800000000058da4c8e3162918000000003829f3341882f9980000000006aa94fcf5c8b1d <|
  consChunk 288 0x80000000000000013534dd28800000000022c5ede4ff177b80000000025b341fa002231f <|
  0x80000000000cd9d8ed5a7b2980000000000cddad3718be9b80000000000000000763b4cd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3530` pass. -/
theorem node3530_first : firstCheck 3530 node3530 = true := by
  cega

/-- The fields `13` to `24` of the node `3530` pass. -/
theorem node3530_second : fieldsCheck 13 12 3530 node3530 = true := by
  cega

/-- The stored value of the node `3531`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3531 : ℕ :=
  consChunk 288 0x800000000000079479df182a800000000000099a3ff7bc2a7ffffffffffff6125f7428be <|
  consChunk 288 0x80000000000002ed7deabdd57ffffffffffffc7a10b2c2957ffffffffffffafd664b3a25 <|
  consChunk 288 0x7ffffffffffffde5bb4ee78280000000000000e02f00ce3e7ffffffffffffd87e3e4604b <|
  consChunk 288 0x800000000000007764506fcc7fffffffffffff095a5c650380000000000001744974f83b <|
  consChunk 288 0x7fffffffffffff39543ac4f17fffffffffffff604c3d0a8280000000000000c73149910f <|
  consChunk 288 0x7fffffffffffffa7c466b76c80000000000000ad20ff03d1800000000000000045b838fb <|
  consChunk 288 0x7fffffffffffffd60f58daff800000000000006c556b87e57fffffffffffff95140c6a3b <|
  consChunk 288 0x7fffffffffffffae53e24c027fffffffffffffe016d0cf537fffffffffffff96547d7546 <|
  consChunk 288 0x80000005ebbb79608a85c8b58000000653fcdfc78cc184ec8000000000000007c88d0e6c <|
  consChunk 288 0x80000000e8177d9480a5420c80000001c4a9b80a5683787e80000003d2459bbdce982bd6 <|
  consChunk 288 0x800000000ba5def5130aefb38000000066b37553a2e43d22800000009821d3bb51912b11 <|
  consChunk 288 0x80000000118790e72bd7905880000000263fe9cc6eafae9a800000004981a7391fc9875a <|
  consChunk 288 0x80000000079179f3e06dc730800000000a8c8de9fc5fe8d68000000004e52877b318ed63 <|
  consChunk 288 0x80000000073f8b9c8cb2342f8000000000451a09ed73f68f800000000a67f7147e352a51 <|
  consChunk 288 0x8000000003146d7813c7b4df80000000027f94832a97d4958000000002059e17fe6d36b1 <|
  consChunk 288 0x8000000000596d34ee9eb50a800000000384364691141ea78000000000695c469c693139 <|
  consChunk 288 0x80000000000000012f9a6822800000000023e311388a6bb880000000025a304527fdfc7a <|
  0x80000000000cd98f263cebaa80000000000cdd5801f1d80780000000000000000751a47c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3531` pass. -/
theorem node3531_first : firstCheck 3531 node3531 = true := by
  cega

/-- The fields `13` to `24` of the node `3531` pass. -/
theorem node3531_second : fieldsCheck 13 12 3531 node3531 = true := by
  cega

/-- The stored value of the node `3532`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3532 : ℕ :=
  consChunk 288 0x800000000000078d331a32f5800000000000098d90ed18bd7ffffffffffff6206014f2b4 <|
  consChunk 288 0x80000000000002ea98276c527ffffffffffffc7b90c7708b7ffffffffffffaffe4ad46bc <|
  consChunk 288 0x7ffffffffffffde76dcac86a80000000000000deffca29327ffffffffffffd8b13c88bff <|
  consChunk 288 0x80000000000000772422fb707fffffffffffff0996d9f5a4800000000000017445f074d0 <|
  consChunk 288 0x7fffffffffffff3aab06fb187fffffffffffff609dbf963080000000000000c5c10fc487 <|
  consChunk 288 0x7fffffffffffffa7abaa073780000000000000ac8865156f8000000000000000c836b331 <|
  consChunk 288 0x7fffffffffffffd6b8f8a71f800000000000006cd7bec6267fffffffffffff95b8ef9097 <|
  consChunk 288 0x7fffffffffffffaefc4c13697fffffffffffffdfebad9f167fffffffffffff966c22df22 <|
  consChunk 288 0x80000005ee59fd3dbafada9a8000000655a794dbcdd79504800000000000000889d434b5 <|
  consChunk 288 0x80000000e93a404c23501b4e80000001c6ec447ed8ce57c980000003d59426d1bcefecc8 <|
  consChunk 288 0x800000000baba998e868ac3b8000000066d5f7b24bbef8098000000098846ece56551697 <|
  consChunk 288 0x8000000011a1239f42d4a7dd8000000026846d1658b3c2a48000000049cb3aac56bc6168 <|
  consChunk 288 0x80000000079a116273887831800000000a88fd61a31ba9768000000004e985d1dca25af5 <|
  consChunk 288 0x8000000007492d95c2f5e9c0800000000045fe9eb5585c14800000000a66621e350003b3 <|
  consChunk 288 0x80000000031e543e97e290d28000000002801b887f8d612980000000020a1ac8186b3d6c <|
  consChunk 288 0x800000000059ebed67e81f8480000000038606fcc77e150e8000000000680396bb73fca5 <|
  consChunk 288 0x80000000000000012a1a99038000000000250978ab64bc0f80000000025928eff586cdba <|
  0x80000000000cd93b5960d16280000000000cdcf8df8d2a858000000000000000073fb2aa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3532` pass. -/
theorem node3532_first : firstCheck 3532 node3532 = true := by
  cega

/-- The fields `13` to `24` of the node `3532` pass. -/
theorem node3532_second : fieldsCheck 13 12 3532 node3532 = true := by
  cega

/-- The stored value of the node `3533`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3533 : ℕ :=
  consChunk 288 0x8000000000000785d781c95b8000000000000980d5ca5f637ffffffffffff62e6c27d4d2 <|
  consChunk 288 0x80000000000002e7b13dafcc7ffffffffffffc7d1c3850ff7ffffffffffffb02787ad105 <|
  consChunk 288 0x7ffffffffffffde92d9f1d0f80000000000000ddceac4d867ffffffffffffd8e477b57b1 <|
  consChunk 288 0x8000000000000076e73039927fffffffffffff09d28aa521800000000000017437ab94b4 <|
  consChunk 288 0x7fffffffffffff3c04427eee7fffffffffffff60f1d7e83980000000000000c4569c0be0 <|
  consChunk 288 0x7fffffffffffffa79d6d38e380000000000000abe9f5ea6580000000000000014d822db8 <|
  consChunk 288 0x7fffffffffffffd7661313bc800000000000006d5458ce397fffffffffffff965dbd438f <|
  consChunk 288 0x7fffffffffffffafa04d24cf7fffffffffffffdfc9c96db67fffffffffffff967fe02309 <|
  consChunk 288 0x80000005f0efb3a2c318df0a8000000657495c7c8264fbbf8000000000000009470aa5c2 <|
  consChunk 288 0x80000000ea5dcb4214d8d7a080000001c92e396ebbd8257180000003d8dd581ca26713f6 <|
  consChunk 288 0x800000000bb14908ecf528f38000000066f7814f653266f58000000098e7536f73355408 <|
  consChunk 288 0x8000000011bb2b024b5731968000000026c902332be3dcf6800000004a1389b56204ab8d <|
  consChunk 288 0x8000000007a2a35535570314800000000a859f4de637d3648000000004ee0c0cf7dd757b <|
  consChunk 288 0x8000000007529526f6ad3c84800000000046e61e5d84583d800000000a647e93ac57949c <|
  consChunk 288 0x800000000328573143fbcac1800000000280a5bbc8791b1580000000020e6ab1065316ac <|
  consChunk 288 0x80000000005a556886172bb380000000038811e9b6417c8d800000000066a0121658b903 <|
  consChunk 288 0x800000000000000124b4f72a8000000000263894ff230fd480000000025820686ee1d6a5 <|
  0x80000000000cd8ddc93af3e380000000000cdc9012295c168000000000000000072ddf2b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3533` pass. -/
theorem node3533_first : firstCheck 3533 node3533 = true := by
  cega

/-- The fields `13` to `24` of the node `3533` pass. -/
theorem node3533_second : fieldsCheck 13 12 3533 node3533 = true := by
  cega

/-- The stored value of the node `3534`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3534 : ℕ :=
  consChunk 288 0x800000000000077e674a1e3980000000000009740eabae487ffffffffffff63c8382bf41 <|
  consChunk 288 0x80000000000002e4c92b59b37ffffffffffffc7eb3054bc97ffffffffffffb05218b2dae <|
  consChunk 288 0x7ffffffffffffdeafa8a1a1080000000000000dc9bbcd6ac7ffffffffffffd917ec8f68b <|
  consChunk 288 0x8000000000000076ad5eb07f7fffffffffffff0a0da6a1af80000000000001741e98abc2 <|
  consChunk 288 0x7fffffffffffff3d5f93d0797fffffffffffff61488c1a2780000000000000c2f2035730 <|
  consChunk 288 0x7fffffffffffffa7998e911080000000000000ab45dcb8138000000000000001d563a978 <|
  consChunk 288 0x7fffffffffffffd8165c57aa800000000000006dcaed39427fffffffffffff97026c6c3a <|
  consChunk 288 0x7fffffffffffffb03fb7ddcd7fffffffffffffdfb10a7f3a7fffffffffffff968fff33f4 <|
  consChunk 288 0x80000005f37ce43020aab6b78000000658e284d87ccd94288000000000000009ffdc833b <|
  consChunk 288 0x80000000eb8230b418901cf980000001cb6fac36873d4bde80000003dc215b1eb0612aac <|
  consChunk 288 0x800000000bb6beff7b5a751580000000671822616cb94f5380000000994a94d55727b6d0 <|
  consChunk 288 0x8000000011d5a9ba1e6900f780000000270da944caccdc02800000004a5a996132f92a91 <|
  consChunk 288 0x8000000007ab2f371d349a86800000000a8278bdcec210cc8000000004f2bc8a7db0911d <|
  consChunk 288 0x80000000075bc25693a6c3ab800000000047d0eea424e624800000000a6251d682004bde <|
  consChunk 288 0x80000000033274461ceaddf98000000002813347bd2757478000000002128c46a23b6868 <|
  consChunk 288 0x80000000005aa8a79d35a8ba80000000038a57966655b0e3800000000065329099dd1873 <|
  consChunk 288 0x80000000000000011f690c308000000000276fbd3b7a522480000000025718ef8ba3c552 <|
  0x80000000000cd876d30abd4480000000000cdc1df6d04c6f8000000000000000071c29cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3534` pass. -/
theorem node3534_first : firstCheck 3534 node3534 = true := by
  cega

/-- The fields `13` to `24` of the node `3534` pass. -/
theorem node3534_second : fieldsCheck 13 12 3534 node3534 = true := by
  cega

/-- The stored value of the node `3535`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3535 : ℕ :=
  consChunk 288 0x8000000000000776e2f9e69380000000000009673c043d307ffffffffffff64aa5a97f87 <|
  consChunk 288 0x80000000000002e1e027e4797ffffffffffffc8054ee30c67ffffffffffffb07df6e298c <|
  consChunk 288 0x7ffffffffffffdecd41d183480000000000000db672273717ffffffffffffd94b94d3a2d <|
  consChunk 288 0x800000000000007676a662a17fffffffffffff0a4847ed008000000000000173fad20e23 <|
  consChunk 288 0x7fffffffffffff3ebc8d86f97fffffffffffff61a1df123380000000000000c19370c280 <|
  consChunk 288 0x7fffffffffffffa79fdae30880000000000000aa9c541d0580000000000000025f9d9d41 <|
  consChunk 288 0x7fffffffffffffd8c98e3052800000000000006e3b42baa87fffffffffffff97a6f0a8c7 <|
  consChunk 288 0x7fffffffffffffb0da5c09617fffffffffffffdfa158bbda7fffffffffffff969cc0b6aa <|
  consChunk 288 0x80000005f601cc20b0db75e6800000065a7350f1ff4c9dc0800000000000000ab3f59646 <|
  consChunk 288 0x80000000eca78109c564fc0380000001cdb0af1c1342caa080000003df60549e038e292e <|
  consChunk 288 0x800000000bbc0d13d4e0e449800000006737e9e7c4435ea38000000099ae44a2c7f7ed2c <|
  consChunk 288 0x8000000011f0a20f9ff2106f80000000275261c38e964e00800000004aa06ddb237f5c50 <|
  consChunk 288 0x8000000007b3b47387d7a257800000000a7f8e70c73d7b668000000004f798935ae16f03 <|
  consChunk 288 0x800000000764b5326084da31800000000048bf70a320207c800000000a5fe12d4eea8edf <|
  consChunk 288 0x80000000033ca941d3720c34800000000281c4593a2348d58000000002167dfe0dcce8fb <|
  consChunk 288 0x80000000005ae4c4f253253a80000000038cd86c1b33e37c800000000063bbf883fb25fd <|
  consChunk 288 0x80000000000000011a3663db800000000028ae316310935580000000025614b68fcd249e <|
  0x80000000000cd806c769411680000000000cdba2dde611098000000000000000070a926b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3535` pass. -/
theorem node3535_first : firstCheck 3535 node3535 = true := by
  cega

/-- The fields `13` to `24` of the node `3535` pass. -/
theorem node3535_second : fieldsCheck 13 12 3535 node3535 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
