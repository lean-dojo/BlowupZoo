/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0987
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7992` to `7999` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7992` to `7999`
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

* `node7992` to `node7999`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7992_first`, `_second` to `node7999_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7992`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7992 : ℕ :=
  consChunk 288 0x7fffffffffffffffbbbbaa527fffffffffffffffd9d883fc800000000000000050381717 <|
  consChunk 288 0x8000000000000000201f59f08000000000000000020505b780000000000000001afe3ac3 <|
  consChunk 288 0x7fffffffffffffff6f075d0380000000000000000d3bd30d7fffffffffffffffa48b36f4 <|
  consChunk 288 0x8000000000000001060e2b1b7fffffffffffffff31c6643d8000000000000000d4af0eb3 <|
  consChunk 288 0x7fffffffffffffff2278f963800000000000000366f83ed78000000000000000e9c16a54 <|
  consChunk 288 0x7ffffffffffffffdbb8bcf927fffffffffffffff2f0a598b7ffffffffffffffde8404e8e <|
  consChunk 288 0x800000000000000290a0b3788000000000000001299997618000000000000001a6c78466 <|
  consChunk 288 0x7fffffffffffffff969b8e118000000000000002463660757fffffffffffffffcd7d02da <|
  consChunk 288 0x80000000008710526bb0f2f280000000007c764a952be9227ffffffffffffffdf0d2c4d3 <|
  consChunk 288 0x800000000048a3599ba2d0e180000000005b727a7a4a7ed280000000007b21e957739e2c <|
  consChunk 288 0x800000000005559879cb01ce80000000002bb415aafc1f9480000000003bfeee4e3fe263 <|
  consChunk 288 0x800000000011a97c8bc804bd80000000001b70da7ac5a61280000000002425d3ec2cdfac <|
  consChunk 288 0x8000000000167bc08f73e80e80000000000db3f332740e2c80000000000847e657ef630f <|
  consChunk 288 0x800000000005d2d3ebc4ec45800000000009831d2a7ac9f980000000000b0018f328fdc3 <|
  consChunk 288 0x8000000000088eb62e762173800000000005b20c10322e9b80000000000e9a5d4a35f47c <|
  consChunk 288 0x80000000000bbaa1bbb5c9bc800000000003ae2ced0ee61180000000000dc53960853f69 <|
  consChunk 288 0x8000000000000000021dd8ab800000000009b1f6fa09ccd0800000000002902dabf5cd22 <|
  0x80000000000073c371be05c08000000000001a30585a85a3800000000000000003bcb2a1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7992` pass. -/
theorem node7992_first : firstCheck 7992 node7992 = true := by
  cega

/-- The fields `13` to `24` of the node `7992` pass. -/
theorem node7992_second : fieldsCheck 13 12 7992 node7992 = true := by
  cega

/-- The stored value of the node `7993`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7993 : ℕ :=
  consChunk 288 0x7ffffffffffffffffb6ba257800000000000000017fd8ba4800000000000000013f97f1a <|
  consChunk 288 0x800000000000000050ba7ae67fffffffffffffffcdc43abb7fffffffffffffffe278c527 <|
  consChunk 288 0x7fffffffffffffff4a7ae58080000000000000001cb8d3747fffffffffffffff7b9eba45 <|
  consChunk 288 0x80000000000000010f3ed2f97fffffffffffffff1ac133578000000000000000f2266a70 <|
  consChunk 288 0x7fffffffffffffff1296abae8000000000000003436c9c558000000000000000fc957cec <|
  consChunk 288 0x7ffffffffffffffdbe0751b27fffffffffffffff45e53e7f7ffffffffffffffdf191eebe <|
  consChunk 288 0x800000000000000284559098800000000000000132a794808000000000000001983363cf <|
  consChunk 288 0x7fffffffffffffff9179c7ee80000000000000023faeffa57fffffffffffffffc29630f3 <|
  consChunk 288 0x800000000074ec3ca66aaae380000000006b9e55cab790f27ffffffffffffffdf5b2739f <|
  consChunk 288 0x80000000003f04f3353f511780000000004f3c151408bd3580000000006a8e6f02af403e <|
  consChunk 288 0x800000000004a4be533e77bc80000000002633ba6252dee88000000000342b25f03d1359 <|
  consChunk 288 0x80000000000fd61b0f93977d8000000000186da68299661b80000000001fce2cb9812485 <|
  consChunk 288 0x800000000015a71b9174398e80000000000c7149bdf735c7800000000007afe91163ef80 <|
  consChunk 288 0x80000000000502d986ac49a9800000000009753e0b0815e380000000000a0480985b9368 <|
  consChunk 288 0x800000000008112aad9b777b8000000000058385420943b280000000000e5a0db3285457 <|
  consChunk 288 0x80000000000bbca1932ef46480000000000342c03bccdb5980000000000dba94337c8c56 <|
  consChunk 288 0x8000000000000000020455f4800000000009ba99d190c42580000000000255c62c51f717 <|
  0x8000000000006f960bd8bee980000000000018553a5b6331800000000000000003eb0019

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7993` pass. -/
theorem node7993_first : firstCheck 7993 node7993 = true := by
  cega

/-- The fields `13` to `24` of the node `7993` pass. -/
theorem node7993_second : fieldsCheck 13 12 7993 node7993 = true := by
  cega

/-- The stored value of the node `7994`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7994 : ℕ :=
  consChunk 288 0x80000000000000003517a0ac8000000000000000502daf697fffffffffffffffdd56eb70 <|
  consChunk 288 0x80000000000000007c7500487fffffffffffffff9ea503ea7fffffffffffffffaf6ae92e <|
  consChunk 288 0x7fffffffffffffff29f9469280000000000000002aa90ea17fffffffffffffff5702601e <|
  consChunk 288 0x800000000000000116a9552e7fffffffffffffff06a0e18380000000000000010c0d7ac9 <|
  consChunk 288 0x7fffffffffffffff04eb3a598000000000000003202619e380000000000000010cda998e <|
  consChunk 288 0x7ffffffffffffffdc24208827fffffffffffffff5b64fa6f7ffffffffffffffdfbe13ba5 <|
  consChunk 288 0x800000000000000276ecb506800000000000000139e514f08000000000000001897d33f2 <|
  consChunk 288 0x7fffffffffffffff8d26de48800000000000000237c5b91f7fffffffffffffffb8d18bf5 <|
  consChunk 288 0x800000000064ff82fa2bd4f980000000005cd1d83fcde25a7ffffffffffffffdfbeb253f <|
  consChunk 288 0x8000000000369e6c2a7088ce8000000000448bea636fd11780000000005c058fb5aef92f <|
  consChunk 288 0x8000000000040b3c4fecb9398000000000216d35eede8ea380000000002d599419afb27a <|
  consChunk 288 0x80000000000e46401fe3b9d2800000000015d6ce63cfaa4e80000000001c0d52c9940636 <|
  consChunk 288 0x800000000014d2d38e11bb7880000000000b5f400b0800888000000000072eaac7a22954 <|
  consChunk 288 0x80000000000449aeea260259800000000009658d51a3c09e8000000000092e94dd8c412a <|
  consChunk 288 0x800000000007a78b4a592ec380000000000555263476430b80000000000e22b907f20313 <|
  consChunk 288 0x80000000000bbcad2b3f4d2c800000000002e4e86851954680000000000dab6262e45cb4 <|
  consChunk 288 0x800000000000000001eb5c14800000000009c15ef6967878800000000002224c1ba25e24 <|
  0x8000000000006b72286b14a6800000000000168f9012810b8000000000000000041d1562

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7994` pass. -/
theorem node7994_first : firstCheck 7994 node7994 = true := by
  cega

/-- The fields `13` to `24` of the node `7994` pass. -/
theorem node7994_second : fieldsCheck 13 12 7994 node7994 = true := by
  cega

/-- The stored value of the node `7995`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7995 : ℕ :=
  consChunk 288 0x800000000000000068f0164b80000000000000008299667a7fffffffffffffffac22feff <|
  consChunk 288 0x8000000000000000a373d6bc7fffffffffffffff747f3ed07fffffffffffffff81a8f481 <|
  consChunk 288 0x7fffffffffffffff0d6689808000000000000000371754907fffffffffffffff3696a36e <|
  consChunk 288 0x80000000000000011c5952657ffffffffffffffef553badf8000000000000001227bae2b <|
  consChunk 288 0x7ffffffffffffffef96b498a8000000000000002fd2c84c680000000000000011a9f0420 <|
  consChunk 288 0x7ffffffffffffffdc82fef1a7fffffffffffffff6f8c4ad57ffffffffffffffe0724dc63 <|
  consChunk 288 0x80000000000000026870267680000000000000013f5aca7580000000000000017aa9b8d0 <|
  consChunk 288 0x7fffffffffffffff899ef93c80000000000000022e8459f57fffffffffffffffb02b38f8 <|
  consChunk 288 0x8000000000572e09c06cc43980000000004ff78ed23c23817ffffffffffffffe0373b4a4 <|
  consChunk 288 0x80000000002f5de305f9825e80000000003b4c9afbf6e7a780000000004f6c2c822d7cdf <|
  consChunk 288 0x80000000000387a6a19706da80000000001d5516bca1ba778000000000277addd46ec4d4 <|
  consChunk 288 0x80000000000cf59984501959800000000013a555e9f46a70800000000018d9c86b7652ff <|
  consChunk 288 0x800000000013ff1cb283f08480000000000a7ac18b02e8ee800000000006c28541273c2e <|
  consChunk 288 0x800000000003a6b6f29fbc458000000000095396c003c38b8000000000087c26299f0d3f <|
  consChunk 288 0x80000000000750a445ee588b80000000000526f48c75efc380000000000df30dbd909b1e <|
  consChunk 288 0x80000000000bba15abcec3aa8000000000029445f33bd59680000000000d9727b9cb0c10 <|
  consChunk 288 0x800000000000000001d2ecd2800000000009c5abdadff920800000000001f5926fb992b9 <|
  0x8000000000006764371721c880000000000014e3e8d60363800000000000000004525cd3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7995` pass. -/
theorem node7995_first : firstCheck 7995 node7995 = true := by
  cega

/-- The fields `13` to `24` of the node `7995` pass. -/
theorem node7995_second : fieldsCheck 13 12 7995 node7995 = true := by
  cega

/-- The stored value of the node `7996`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7996 : ℕ :=
  consChunk 288 0x8000000000000000971ed1a88000000000000000af6a152b7fffffffffffffff803744f0 <|
  consChunk 288 0x8000000000000000c5d7ee027fffffffffffffff4f2f7a3d7fffffffffffffff590cb957 <|
  consChunk 288 0x7ffffffffffffffef4a932288000000000000000420d6a287fffffffffffffff1a3f1acf <|
  consChunk 288 0x80000000000000012059cf227ffffffffffffffee6c937e680000000000000013586a591 <|
  consChunk 288 0x7ffffffffffffffef00bfb478000000000000002da883500800000000000000125f0514f <|
  consChunk 288 0x7ffffffffffffffdcfc4c6fc7fffffffffffffff825d63c27ffffffffffffffe13531c46 <|
  consChunk 288 0x800000000000000258eab1b380000000000000014311813680000000000000016bbe738a <|
  consChunk 288 0x7fffffffffffffff86de59f5800000000000000223f5a05a7fffffffffffffffa89f8b61 <|
  consChunk 288 0x80000000004b4fe3e15b1269800000000044eb276710753b7ffffffffffffffe0c41fd0f <|
  consChunk 288 0x8000000000292bcf2a56d7a7800000000033616b7f1786868000000000449ccf90262148 <|
  consChunk 288 0x80000000000318267c0bafea800000000019dc8e9fe2ca548000000000227b0e609bca0f <|
  consChunk 288 0x80000000000bde4dfd01af9d800000000011d001f9850c548000000000162732609f2699 <|
  consChunk 288 0x8000000000132c23715e1a4f800000000009bf797c377901800000000006693858703e7c <|
  consChunk 288 0x80000000000318c4300816bb8000000000093ecd6c15d6bc800000000007e9f2a937ea16 <|
  consChunk 288 0x8000000000070a8b2c43bffa800000000004f8e77eb9f25f80000000000dc9327dc1d25f <|
  consChunk 288 0x80000000000bb402adfb25888000000000025009648a479580000000000d7d4d89b88898 <|
  consChunk 288 0x800000000000000001bb09f3800000000009c6c59cd72b60800000000001cf2f140f922a <|
  0x8000000000006376ce5f2aad800000000000135556943f428000000000000000048a1ad9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7996` pass. -/
theorem node7996_first : firstCheck 7996 node7996 = true := by
  cega

/-- The fields `13` to `24` of the node `7996` pass. -/
theorem node7996_second : fieldsCheck 13 12 7996 node7996 = true := by
  cega

/-- The stored value of the node `7997`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7997 : ℕ :=
  consChunk 288 0x8000000000000000bfc889558000000000000000d6c39ffd7fffffffffffffff5972b55f <|
  consChunk 288 0x8000000000000000e3bf6b3c7fffffffffffffff2e95b0ef7fffffffffffffff35742df5 <|
  consChunk 288 0x7ffffffffffffffedfa9427380000000000000004b9468db7fffffffffffffff01e16a67 <|
  consChunk 288 0x800000000000000122b5a44f7ffffffffffffffedaf14ab7800000000000000145431300 <|
  consChunk 288 0x7ffffffffffffffee8c26c0d8000000000000002b8420ea180000000000000012edc0007 <|
  consChunk 288 0x7ffffffffffffffdd8f3b6b47fffffffffffffff93da3afb7ffffffffffffffe2061b1d9 <|
  consChunk 288 0x800000000000000248681bb6800000000000000145127a3780000000000000015cc1a26e <|
  consChunk 288 0x7fffffffffffffff84e140d8800000000000000218256d577fffffffffffffffa22ad170 <|
  consChunk 288 0x800000000041323cb8fe50f180000000003b7e1351d339b17ffffffffffffffe164ab26c <|
  consChunk 288 0x800000000023eb8f0e29816680000000002ca6ef1bdfc8e280000000003b688723c53965 <|
  consChunk 288 0x800000000002ba85cc342a75800000000016f1d1f8844ee080000000001e4212fd4de418 <|
  consChunk 288 0x80000000000af924f2340bc68000000000104b9779a7c4ed800000000013e6a9c801c49e <|
  consChunk 288 0x8000000000125a0d4fdc06ad80000000000927ef35a36c0b8000000000061ffa4fb65633 <|
  consChunk 288 0x8000000000029e1dc0e3cdcb8000000000092691631aa08a80000000000773ba4e539be8 <|
  consChunk 288 0x800000000006d2a7972125aa800000000004cae8a172a7f980000000000da2d2f5b63c6d <|
  consChunk 288 0x80000000000ba976c929d66880000000000216f5841cd3f580000000000d5d27868c55fc <|
  consChunk 288 0x800000000000000001a3b539800000000009c3d449918323800000000001ae7bab9e896a <|
  0x8000000000005fb0090a081d80000000000011e4a201f234800000000000000004c3aebd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7997` pass. -/
theorem node7997_first : firstCheck 7997 node7997 = true := by
  cega

/-- The fields `13` to `24` of the node `7997` pass. -/
theorem node7997_second : fieldsCheck 13 12 7997 node7997 = true := by
  cega

/-- The stored value of the node `7998`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7998 : ℕ :=
  consChunk 288 0x8000000000000000e31011208000000000000000f8c7bf8f7fffffffffffffff37b68638 <|
  consChunk 288 0x8000000000000000fd47fa4d7fffffffffffffff1292c3bf7fffffffffffffff16bea0c1 <|
  consChunk 288 0x7ffffffffffffffece4e67cd800000000000000053b572267ffffffffffffffeed6344d6 <|
  consChunk 288 0x8000000000000001237844f77ffffffffffffffed1bb20f3800000000000000151c64bee <|
  consChunk 288 0x7ffffffffffffffee382ca70800000000000000296636d6e80000000000000013570861c <|
  consChunk 288 0x7ffffffffffffffde3aeab177fffffffffffffffa4051ad27ffffffffffffffe2e456dfa <|
  consChunk 288 0x800000000000000236f56293800000000000000145680b6e80000000000000014dba26f7 <|
  consChunk 288 0x7fffffffffffffff83a3aa7e80000000000000020b2109887fffffffffffffff9cc8e831 <|
  consChunk 288 0x8000000000389acb8b0eb6a68000000000337ab9d6641e977ffffffffffffffe21812a4e <|
  consChunk 288 0x80000000001f7d2b9f3997e2800000000026f545dc81587b80000000003399f8f4fe236a <|
  consChunk 288 0x8000000000026c517cbd3141800000000014812cd93f54f380000000001ab5310c6c9db9 <|
  consChunk 288 0x80000000000a3e00e6c38aef80000000000f0b937ea3b29e80000000001207a89701d80c <|
  consChunk 288 0x80000000001188fbfeba2209800000000008ade6ea3cc90e800000000005e3a92a610738 <|
  consChunk 288 0x80000000000234a23b00330d8000000000090a3c1bc30b61800000000007148dba3c5398 <|
  consChunk 288 0x800000000006a5e462f5d00c8000000000049cd8415ccc9180000000000d7d4c585faee3 <|
  consChunk 288 0x80000000000b995fb997941b800000000001e77982b6618380000000000d3600e7e30146 <|
  consChunk 288 0x8000000000000000018cf063800000000009bbef5c63d37a80000000000192a360f8beca <|
  0x8000000000005c0fa153da7b800000000000108ffc3db440800000000000000004fee72c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7998` pass. -/
theorem node7998_first : firstCheck 7998 node7998 = true := by
  cega

/-- The fields `13` to `24` of the node `7998` pass. -/
theorem node7998_second : fieldsCheck 13 12 7998 node7998 = true := by
  cega

/-- The stored value of the node `7999`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7999 : ℕ :=
  consChunk 288 0x8000000000000001011a57438000000000000001159a2a757fffffffffffffff1ae2292d <|
  consChunk 288 0x800000000000000112919ae27ffffffffffffffefb0565507ffffffffffffffefcc9466f <|
  consChunk 288 0x7ffffffffffffffec07dd2d480000000000000005a7a85787ffffffffffffffedca807dc <|
  consChunk 288 0x800000000000000122aea2e17ffffffffffffffecb13b19c80000000000000015b2820f7 <|
  consChunk 288 0x7ffffffffffffffee03f498a800000000000000274f6003d800000000000000139be8665 <|
  consChunk 288 0x7ffffffffffffffdefe5a6d07fffffffffffffffb2e154777ffffffffffffffe3cf1e975 <|
  consChunk 288 0x800000000000000224a0fc1c8000000000000001441e596980000000000000013eaf58d8 <|
  consChunk 288 0x7fffffffffffffff8320f6748000000000000001fcf769977fffffffffffffff9874b4be <|
  consChunk 288 0x8000000000314c93db8aaffb80000000002ca8e61c6ddaa77ffffffffffffffe2dd7257a <|
  consChunk 288 0x80000000001bbfac02d15dd4800000000022231e3eb21a9180000000002cf991df64b1f6 <|
  consChunk 288 0x8000000000022b05bdce9e8c8000000000127668c82a84a5800000000017b8ed973f262b <|
  consChunk 288 0x800000000009a48110d042d080000000000e031a4d09eacb800000000010793a89a94f89 <|
  consChunk 288 0x800000000010b911b5a75fab8000000000084ae51ef60299800000000005b10ba9887e91 <|
  consChunk 288 0x800000000001d9fcc2398fd9800000000008e92fa06efad8800000000006c73d01f89de4 <|
  consChunk 288 0x80000000000680f9689fb9f18000000000046e93cf1b839980000000000d55eaf8824480 <|
  consChunk 288 0x80000000000b82ad72322776800000000001bfdabb579a1b80000000000d072ddee54513 <|
  consChunk 288 0x80000000000000000176bd2f800000000009ae300a9df03f8000000000017ab987e62936 <|
  0x800000000000588e2d9311978000000000000f533345dc848000000000000000053c5b01

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7999` pass. -/
theorem node7999_first : firstCheck 7999 node7999 = true := by
  cega

/-- The fields `13` to `24` of the node `7999` pass. -/
theorem node7999_second : fieldsCheck 13 12 7999 node7999 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
