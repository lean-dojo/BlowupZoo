/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0499
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4088` to `4095` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4088` to `4095`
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

* `node4088` to `node4095`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4088_first`, `_second` to `node4095_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4088`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4088 : ℕ :=
  consChunk 288 0x7ffffffffffffe7094e46e047ffffffffffffe507699628e80000000000001a3cb51c68a <|
  consChunk 288 0x7fffffffffffff0c92d934aa8000000000000119d709f4c8800000000000014aed269785 <|
  consChunk 288 0x80000000000000a504cf5bb77fffffffffffffbd62b4447380000000000000c3880f9bf8 <|
  consChunk 288 0x7fffffffffffffc7c16f0a798000000000000060805cab0d7fffffffffffff7ceca87db0 <|
  consChunk 288 0x80000000000000402010e03880000000000000193d395ea67fffffffffffffb60dabee0a <|
  consChunk 288 0x800000000000001d53fa58327fffffffffffffcd2e7af74c800000000000000343d32e9b <|
  consChunk 288 0x80000000000000034da8ea827fffffffffffffd97f5dd2e2800000000000001da51baf0c <|
  consChunk 288 0x800000000000001c28d3559380000000000000019e3ac2d8800000000000002566cb63f7 <|
  consChunk 288 0x80000001f8d6f6d8b4c002ec80000001dd402315ef2b9d727ffffffffffffffe0d92def1 <|
  consChunk 288 0x80000000d8f3a5728b171ac0800000012a12b0c557fd1e8b80000001b0f5956a30bf3ad1 <|
  consChunk 288 0x800000000c4833dea164c135800000006980f626dccec54f80000000a28ebd15a53288ee <|
  consChunk 288 0x800000001a777ca2f239fd6080000000304ad16ad6796188800000004bbfda211e1e0d8a <|
  consChunk 288 0x8000000001b5e9d667c76905800000000fd8ddf0db402733800000000919570a2f47f28f <|
  consChunk 288 0x80000000075ac0643e710256800000000026604af3c658ee800000000bfeb18996209676 <|
  consChunk 288 0x80000000049b9ab13f27db9380000000026150bda044e6a08000000002d618d2fd6a26d0 <|
  consChunk 288 0x800000000026d8ccd2790aeb8000000004280d5699d87516800000000022b6301ae16e1d <|
  consChunk 288 0x8000000000000000063eb65280000000002132d56507d610800000000265d66d359adaed <|
  0x80000000000312f385a32035800000000003129a96ec798a800000000000000000b577b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4088` pass. -/
theorem node4088_first : firstCheck 4088 node4088 = true := by
  cega

/-- The fields `13` to `24` of the node `4088` pass. -/
theorem node4088_second : fieldsCheck 13 12 4088 node4088 = true := by
  cega

/-- The stored value of the node `4089`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4089 : ℕ :=
  consChunk 288 0x7ffffffffffffe67d0cda04b7ffffffffffffe46e42e5ed080000000000001ad282c8138 <|
  consChunk 288 0x7fffffffffffff0786887529800000000000011fd1b280638000000000000152144d44d9 <|
  consChunk 288 0x80000000000000a839fda5797fffffffffffffbc0f393e0280000000000000c778c4d226 <|
  consChunk 288 0x7fffffffffffffc6cad0781280000000000000623a9aa4667fffffffffffff7a7b92de7d <|
  consChunk 288 0x8000000000000041345aaa3d8000000000000019e6d347877fffffffffffffb4ce7be651 <|
  consChunk 288 0x800000000000001dabab741d7fffffffffffffcc37e0a48a80000000000000031ea6dbce <|
  consChunk 288 0x80000000000000038d8485e97fffffffffffffd8e8a4d166800000000000001e5ab77ec0 <|
  consChunk 288 0x800000000000001cb17f622f8000000000000001d1443ac1800000000000002615f04498 <|
  consChunk 288 0x800000020480d2f35e20f49580000001e85f7a3dfef4c6057ffffffffffffffde3f3d292 <|
  consChunk 288 0x80000000dd9f37d78f10f22d8000000130aedd9fdc20a56880000001bacbc4e0ed748994 <|
  consChunk 288 0x800000000c85605e8db4cbe3800000006b98a9137366652680000000a5eeb3879ce0fe51 <|
  consChunk 288 0x800000001ae71736610426e9800000003123627a6d216fa1800000004d2b1a010b60c68c <|
  consChunk 288 0x8000000001c3702debfe8bf8800000001015ff086e6c2a5780000000093d34c59f91f871 <|
  consChunk 288 0x80000000077d35cd48473b24800000000026d4231b0f69f5800000000c2d1b312c9bed05 <|
  consChunk 288 0x8000000004abcb8c862187e1800000000271a566ba3408c78000000002dd17881a2689d4 <|
  consChunk 288 0x8000000000286edf976cf5b980000000043b1bf3518a121d80000000002494ceeafce154 <|
  consChunk 288 0x80000000000000000665f60080000000002283af2bedc48c800000000271b9b9a3dec5a5 <|
  0x8000000000031d4401e5cc8c8000000000031cea2d9e4d36800000000000000000b82536

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4089` pass. -/
theorem node4089_first : firstCheck 4089 node4089 = true := by
  cega

/-- The fields `13` to `24` of the node `4089` pass. -/
theorem node4089_second : fieldsCheck 13 12 4089 node4089 = true := by
  cega

/-- The stored value of the node `4090`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4090 : ℕ :=
  consChunk 288 0x7ffffffffffffe5f0b2f55037ffffffffffffe3d4e88fe7880000000000001b688f8e1d3 <|
  consChunk 288 0x7fffffffffffff027dba6ad98000000000000125ca488f0b80000000000001593b0700f3 <|
  consChunk 288 0x80000000000000ab69c25c907fffffffffffffbabd7fbb3a80000000000000cb65006043 <|
  consChunk 288 0x7fffffffffffffc5d7b5e6af8000000000000063efc420a47fffffffffffff781034975b <|
  consChunk 288 0x80000000000000424499d690800000000000001a91feea727fffffffffffffb39414e9d4 <|
  consChunk 288 0x800000000000001dffbc80267fffffffffffffcb42ffa1fb8000000000000002f6b3068e <|
  consChunk 288 0x8000000000000003cf5fbea17fffffffffffffd854d1f1b0800000000000001f111d3e66 <|
  consChunk 288 0x800000000000001d3955a259800000000000000206048c158000000000000026c3a81a1f <|
  consChunk 288 0x8000000210370eaf1f6d9a0980000001f38c036d8eeec5d37ffffffffffffffdb92f0c4b <|
  consChunk 288 0x80000000e24af0a68acbd14880000001374e1ede1faec20880000001c4aa0080f145bfcb <|
  consChunk 288 0x800000000cc233b88ab05f3e800000006dade92b99740b2080000000a94cfbf83f364d7b <|
  consChunk 288 0x800000001b54f6d95d0cd1eb8000000031f963624101beaa800000004e937cce321794ed <|
  consChunk 288 0x8000000001d1333457ef6562800000001051d75adf56dc498000000009605d6d20cf2c3b <|
  consChunk 288 0x80000000079f60ed763497cb8000000000274bee5cd7464e800000000c5a91a2198e89fa <|
  consChunk 288 0x8000000004bb8ba23e0a9b28800000000282269166fcc7a08000000002e3b24d1700709f <|
  consChunk 288 0x80000000002a0d674485a37580000000044df8f2f649ac5880000000002684533e5141b6 <|
  consChunk 288 0x8000000000000000068d8258800000000023d8b260975b7280000000027d872f567f90f3 <|
  0x800000000003278cdcf1d004800000000003273225db58a9800000000000000000bad386

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4090` pass. -/
theorem node4090_first : firstCheck 4090 node4090 = true := by
  cega

/-- The fields `13` to `24` of the node `4090` pass. -/
theorem node4090_second : fieldsCheck 13 12 4090 node4090 = true := by
  cega

/-- The stored value of the node `4091`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4091 : ℕ :=
  consChunk 288 0x7ffffffffffffe564517fbcd7ffffffffffffe33b6c3de8080000000000001bfeca8aff5 <|
  consChunk 288 0x7ffffffffffffefd792a63ad800000000000012bbffc51728000000000000160606a3510 <|
  consChunk 288 0x80000000000000ae9394883d7fffffffffffffb96dbdf32980000000000000cf4c257282 <|
  consChunk 288 0x7fffffffffffffc4e84f3f1d80000000000000659f877c4c7fffffffffffff75aafce49b <|
  consChunk 288 0x8000000000000043509dab5f800000000000001b3eaea7147fffffffffffffb25eb38604 <|
  consChunk 288 0x800000000000001e501a1bea7fffffffffffffca4ffad9408000000000000002cbf2f30d <|
  consChunk 288 0x800000000000000413325b2c7fffffffffffffd7c3fb2bc4800000000000001fc8375949 <|
  consChunk 288 0x800000000000001dc045ddd580000000000000023c71825380000000000000276fdd3768 <|
  consChunk 288 0x800000021bf96a2a8784022480000001fec5865045e597ca7ffffffffffffffd8d4f9032 <|
  consChunk 288 0x80000000e6f6a9ec2b79eb36800000013df0449f89ae7f0280000001ce900a91342d8725 <|
  consChunk 288 0x800000000cfeabea1436bf4e800000006fc0a43cda1ee10080000000aca9790d1734a879 <|
  consChunk 288 0x800000001bc11ba74af9f87c8000000032ccd0601c1d8ae2800000004ff8f7f3dbe1ff09 <|
  consChunk 288 0x8000000001df33329294e89b80000000108c69362bbb924c800000000982d1cbbed0ff74 <|
  consChunk 288 0x8000000007c141fa7f139fdd800000000027c8f0d6bcebd3800000000c87170f481a3d00 <|
  consChunk 288 0x8000000004cadcc198e3cea7800000000292d3ab286af21e8000000002e9eb9c066f2f4f <|
  consChunk 288 0x80000000002bb47ec1e9daf2800000000460a487f0de2bf98000000000288511b30b05a3 <|
  consChunk 288 0x800000000000000006b559a480000000002531b77bc787598000000002893e67098187f9 <|
  0x80000000000331cfebeb07eb800000000003317454c92900800000000000000000bd829d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4091` pass. -/
theorem node4091_first : firstCheck 4091 node4091 = true := by
  cega

/-- The fields `13` to `24` of the node `4091` pass. -/
theorem node4091_second : fieldsCheck 13 12 4091 node4091 = true := by
  cega

/-- The stored value of the node `4092`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4092 : ℕ :=
  consChunk 288 0x7ffffffffffffe4d7f955bfc7ffffffffffffe2a1df8dbe080000000000001c9522e805c <|
  consChunk 288 0x7ffffffffffffef879932b268000000000000131b1fe71958000000000000167838dce61 <|
  consChunk 288 0x80000000000000b1b6ebf11c7fffffffffffffb82029e17980000000000000d32d97c939 <|
  consChunk 288 0x7fffffffffffffc3fccbb84b8000000000000067499408f57fffffffffffff734c5a188f <|
  consChunk 288 0x8000000000000044583693df800000000000001becd4e9b27fffffffffffffb12e932c6d <|
  consChunk 288 0x800000000000001e9cb1ed4e7fffffffffffffc95ef4642a80000000000000029e62685a <|
  consChunk 288 0x800000000000000458f398177fffffffffffffd7363551e780000000000000207ff04ea5 <|
  consChunk 288 0x800000000000001e464080ed80000000000000027480510080000000000000281a7acb0a <|
  consChunk 288 0x8000000227c7893556b557b9800000020a0bb0ad7bc7e30a7ffffffffffffffd6060d5a6 <|
  consChunk 288 0x80000000eba22ebf68cc42428000000144950bfc3a5a49e480000001d87d8ba7bae64055 <|
  consChunk 288 0x800000000d3ac5e5c98f51a08000000071d0bf74c410bcd880000000b0040142b6d06542 <|
  consChunk 288 0x800000001c2b82d28db3b78280000000339da0daa1a3549d80000000515b7a07ef753a10 <|
  consChunk 288 0x8000000001ed7067c9532ebf8000000010c5b4eb60e4dbc88000000009a491942014dffa <|
  consChunk 288 0x8000000007e2d8853cc11d8b8000000000284c4948432159800000000cb2ac2de1b0d053 <|
  consChunk 288 0x8000000004d9c009ba02474b8000000002a3ac12e18417af8000000002efc54b38fc39ef <|
  consChunk 288 0x80000000002d642c9a216e7e8000000004731e867cf3f5cf80000000002a974974ed8fd9 <|
  consChunk 288 0x800000000000000006dd7a2f8000000000268e8e73ba1fcf800000000294decf517455ca <|
  0x8000000000033c0e3a34c5008000000000033bb1c5cc869f800000000000000000c03276

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4092` pass. -/
theorem node4092_first : firstCheck 4092 node4092 = true := by
  cega

/-- The fields `13` to `24` of the node `4092` pass. -/
theorem node4092_second : fieldsCheck 13 12 4092 node4092 = true := by
  cega

/-- The stored value of the node `4093`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4093 : ℕ :=
  consChunk 288 0x7ffffffffffffe44bba8b6e07ffffffffffffe208534abff80000000000001d2b889a20b <|
  consChunk 288 0x7ffffffffffffef37fa6bb7a80000000000001379f8936d0800000000000016ea3937ba4 <|
  consChunk 288 0x80000000000000b4d34783d67fffffffffffffb6d4f6cd9c80000000000000d708c2cc4a <|
  consChunk 288 0x7fffffffffffffc3155734628000000000000068ed9e51ec7fffffffffffff70f4b42914 <|
  consChunk 288 0x80000000000000455b3939b8800000000000001c9c6492fa7fffffffffffffb003eaa12b <|
  consChunk 288 0x800000000000001ee574a7687fffffffffffffc8700b811a80000000000000026dfea251 <|
  consChunk 288 0x8000000000000004a09970a37fffffffffffffd6ab91ef1d8000000000000021383337bc <|
  consChunk 288 0x800000000000001ecb37aaba8000000000000002ae24caee8000000000000028c36e6dfe <|
  consChunk 288 0x8000000233a0dd27df7b582c80000002155e021dde47ee707ffffffffffffffd326f6940 <|
  consChunk 288 0x80000000f04d2fa35b451477800000014b3c1043a211a53780000001e271feaab6376f36 <|
  consChunk 288 0x800000000d767cbe131732ca8000000073de1088b5669f6880000000b35c55680e94ad24 <|
  consChunk 288 0x800000001c94243869c4a74980000000346bc365539212378000000052bae5441e0b0ef0 <|
  consChunk 288 0x8000000001fbeafa3fe811ba8000000010fdb726871a3d068000000009c59a77374bdf66 <|
  consChunk 288 0x80000000080422e17a7651d1800000000028d6da0a778bbb800000000cdd4ef62e02ee4e <|
  consChunk 288 0x8000000004e8355e75c484648000000002b4af05d886e1af8000000002f54017c093be82 <|
  consChunk 288 0x80000000002f1c6508f2edf2800000000485660a1b8f8bb480000000002cbb22abf11c2a <|
  consChunk 288 0x80000000000000000705e241800000000027ef05983278448000000002a0677e3ce6ff16 <|
  0x8000000000034647f1163dc380000000000345eaa22dd2c6800000000000000000c2e30c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4093` pass. -/
theorem node4093_first : firstCheck 4093 node4093 = true := by
  cega

/-- The fields `13` to `24` of the node `4093` pass. -/
theorem node4093_second : fieldsCheck 13 12 4093 node4093 = true := by
  cega

/-- The stored value of the node `4094`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4094 : ℕ :=
  consChunk 288 0x7ffffffffffffe3bfa3cfe917ffffffffffffe16ed6cad2280000000000001dc1ecfe0b8 <|
  consChunk 288 0x7ffffffffffffeee8c07409d800000000000013d87e828b78000000000000175bfb02d0a <|
  consChunk 288 0x80000000000000b7e832c41e7fffffffffffffb58c53317580000000000000dadd1f89cb <|
  consChunk 288 0x7fffffffffffffc23217f6e5800000000000006a8b63cb917fffffffffffff6ea4680178 <|
  consChunk 288 0x800000000000004659813272800000000000001d4d51358e7fffffffffffffaedee8e25c <|
  consChunk 288 0x800000000000001f2a57da1d7fffffffffffffc7835adf4080000000000000023ac73944 <|
  consChunk 288 0x8000000000000004ea17e7627fffffffffffffd6241d70798000000000000021f0ec1edf <|
  consChunk 288 0x800000000000001f4f2001638000000000000002e9509f5580000000000000296aa969a9 <|
  consChunk 288 0x800000023f8499f2ca83b0de8000000220bbc2027baa26e97ffffffffffffffd03898a62 <|
  consChunk 288 0x80000000f4f73ced863b48a08000000151e4c3cff4f3610280000001ec6ca70283473c28 <|
  consChunk 288 0x800000000db1c9403c59e5848000000075e85a7765e8c5cd80000000b6b21c1179ebb8a6 <|
  consChunk 288 0x800000001cfaf14534e6c94b8000000035371be77dbb7b4b8000000054170cedc6c8dc90 <|
  consChunk 288 0x80000000020aa2eb36b6e32580000000113468319d1ca03f8000000009e5e7bb2dbe4bb8 <|
  consChunk 288 0x8000000008251ddcfa5451038000000000296940d0f3c0e6800000000d06fa170369fe85 <|
  consChunk 288 0x8000000004f63b31a1935ec38000000002c5db9173fe7ef48000000002fa5b7a63d68753 <|
  consChunk 288 0x800000000030dd1262189a81800000000497794b268aee0380000000002ef0b2aab7e50d <|
  consChunk 288 0x8000000000000000072e902380000000002952f3375c63de8000000002abd719fd36fabd <|
  0x800000000003507c4b548075800000000003501e24b2f38b800000000000000000c5945b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4094` pass. -/
theorem node4094_first : firstCheck 4094 node4094 = true := by
  cega

/-- The fields `13` to `24` of the node `4094` pass. -/
theorem node4094_second : fieldsCheck 13 12 4094 node4094 = true := by
  cega

/-- The stored value of the node `4095`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4095 : ℕ :=
  consChunk 288 0x7ffffffffffffe333c2167ad7ffffffffffffe0d57794dd380000000000001e58432d6b2 <|
  consChunk 288 0x7ffffffffffffee99f430b1f80000000000001436a7c6b8e800000000000017cd730dd2e <|
  consChunk 288 0x80000000000000baf5490e277fffffffffffffb446677b8680000000000000deaa383d57 <|
  consChunk 288 0x7fffffffffffffc1532d3ac9800000000000006c22ad14027fffffffffffff6c5bc4ace8 <|
  consChunk 288 0x800000000000004752f2a248800000000000001dff8f1a367fffffffffffffadbfb33f57 <|
  consChunk 288 0x800000000000001f6b571ecf7fffffffffffffc698f7a868800000000000000204beca4f <|
  consChunk 288 0x8000000000000005356079e17fffffffffffffd59fde077d8000000000000022aa081299 <|
  consChunk 288 0x800000000000001fd1f1195b800000000000000325f2cb3b800000000000002a10216805 <|
  consChunk 288 0x800000024b71b91741de5d97800000022c2402345ed9c6417ffffffffffffffcd3bf9e6e <|
  consChunk 288 0x80000000f99fc890e6592ede80000001588e72320be143cd80000001f66c9365930bd12b <|
  consChunk 288 0x800000000deca2189b2434b38000000077ef4eaf182ca96080000000ba04e3213a7401d7 <|
  consChunk 288 0x800000001d5fd56c1950ffa18000000035ff84579ec11a1980000000556fb64db18ecdb9 <|
  consChunk 288 0x8000000002199810a303015d800000001169bc4e6b68fe60800000000a05726b274a064c <|
  consChunk 288 0x800000000845c4d6b82773e680000000002a03de65d3513a800000000d2fa53bf5cbe6e3 <|
  consChunk 288 0x800000000503ceac744714cf8000000002d7308cf6cf51ce8000000002ff15cf97cbb607 <|
  consChunk 288 0x800000000032a620c09d682b8000000004a955ae08b3837e8000000000313803f4b446ac <|
  consChunk 288 0x80000000000000000757821c80000000002aba3ee9959ec28000000002b72bddd761c7a3 <|
  0x8000000000035aa9bdc4b3438000000000035a4ac2319d67800000000000000000c8465d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4095` pass. -/
theorem node4095_first : firstCheck 4095 node4095 = true := by
  cega

/-- The fields `13` to `24` of the node `4095` pass. -/
theorem node4095_second : fieldsCheck 13 12 4095 node4095 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
