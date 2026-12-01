/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0162
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1392` to `1399` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1392` to `1399`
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

* `node1392` to `node1399`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1392_first`, `_second` to `node1399_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1392`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1392 : ℕ :=
  consChunk 288 0x8000000000000001570e07f680000000000000075d1e98b67ffffffffffffff970ef430f <|
  consChunk 288 0x8000000000000001175529ef7ffffffffffffffe82a8834c7ffffffffffffffdf2578dac <|
  consChunk 288 0x7fffffffffffffff5e7c838e800000000000000096df16877fffffffffffffff24bab350 <|
  consChunk 288 0x80000000000000004cf7943a7fffffffffffffffadfd731780000000000000009a79eec1 <|
  consChunk 288 0x7fffffffffffffffc131e8ed7fffffffffffffffc452ca9680000000000000004c377d13 <|
  consChunk 288 0x7fffffffffffffffed47ed9480000000000000004661a7967fffffffffffffffffc581df <|
  consChunk 288 0x7ffffffffffffffff71dc68080000000000000002a30e2697fffffffffffffffdb9f7fa4 <|
  consChunk 288 0x7fffffffffffffffe0bab1b17ffffffffffffffff698577e7fffffffffffffffd3599652 <|
  consChunk 288 0x80000000000000005333a8d580000000000000004da215727ffffffffffffffffec4455b <|
  consChunk 288 0x800000000000000029b445078000000000000000354f14dd800000000000000049ee0988 <|
  consChunk 288 0x80000000000000000299c7d48000000000000000183a5f9e800000000000000021400387 <|
  consChunk 288 0x800000000000000007b9eab980000000000000000c4aaeaa800000000000000011003ce1 <|
  consChunk 288 0x800000000000000000477c83800000000000000005397abf800000000000000002aba00e <|
  consChunk 288 0x80000000000000000215cb2e8000000000000000002ea7b88000000000000000040a1e63 <|
  consChunk 288 0x8000000000000000020f205b80000000000000000063738c8000000000000000015ec702 <|
  consChunk 288 0x8000000000000000003054078000000000000000015c12e7800000000000000000164db0 <|
  consChunk 288 0x8000000000000000c307baf68000000000000000001223f9800000000000000000cd97a2 <|
  0x8000000000000116680f6d4e80000000000004368fc6993a8000000000000001a77f2930

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1392` pass. -/
theorem node1392_first : firstCheck 1392 node1392 = true := by
  cega

/-- The fields `13` to `24` of the node `1392` pass. -/
theorem node1392_second : fieldsCheck 13 12 1392 node1392 = true := by
  cega

/-- The stored value of the node `1393`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1393 : ℕ :=
  consChunk 288 0x800000000000000152eaea368000000000000007420193a27ffffffffffffff9890b6ab9 <|
  consChunk 288 0x800000000000000113f179f17ffffffffffffffe87865abf7ffffffffffffffdf94c3ed7 <|
  consChunk 288 0x7fffffffffffffff603fa659800000000000000094dd7c797fffffffffffffff274f3a23 <|
  consChunk 288 0x80000000000000004c1b51847fffffffffffffffaec03511800000000000000098be4ad6 <|
  consChunk 288 0x7fffffffffffffffc1cb66bd7fffffffffffffffc53ac03180000000000000004b798d3c <|
  consChunk 288 0x7fffffffffffffffed4e4c4c800000000000000045842eaa7fffffffffffffffff9efa51 <|
  consChunk 288 0x7ffffffffffffffff76288a5800000000000000029cadbe67fffffffffffffffdc2de371 <|
  consChunk 288 0x7fffffffffffffffe1231f217ffffffffffffffff6df620b7fffffffffffffffd3e411b8 <|
  consChunk 288 0x8000000000000000865acbae80000000000000007bf8eb7c7ffffffffffffffffeac1b34 <|
  consChunk 288 0x800000000000000046ca1925800000000000000059154421800000000000000079007ed5 <|
  consChunk 288 0x800000000000000004d7883780000000000000002a8ea282800000000000000039d48344 <|
  consChunk 288 0x80000000000000000ef44e21800000000000000017b3e07580000000000000002045f455 <|
  consChunk 288 0x800000000000000000617c7e80000000000000000a5eb83a8000000000000000057010c7 <|
  consChunk 288 0x8000000000000000038e8182800000000000000000c5cee1800000000000000007dea2cb <|
  consChunk 288 0x800000000000000003e07c6980000000000000000086a89c800000000000000003436546 <|
  consChunk 288 0x800000000000000000a64cb28000000000000000022d65da8000000000000000008765a4 <|
  consChunk 288 0x8000000000000000c01f18348000000000000000006176e180000000000000000127e8d7 <|
  0x80000000000001169a1543af800000000000042e5e30debf8000000000000001a780e8c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1393` pass. -/
theorem node1393_first : firstCheck 1393 node1393 = true := by
  cega

/-- The fields `13` to `24` of the node `1393` pass. -/
theorem node1393_second : fieldsCheck 13 12 1393 node1393 = true := by
  cega

/-- The stored value of the node `1394`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1394 : ℕ :=
  consChunk 288 0x80000000000000014e9ca4068000000000000007271315837ffffffffffffff9a101f69d <|
  consChunk 288 0x8000000000000001106c07267ffffffffffffffe8c82d0a27ffffffffffffffe005ac7af <|
  consChunk 288 0x7fffffffffffffff6223628f800000000000000092d51e447fffffffffffffff2a036214 <|
  consChunk 288 0x80000000000000004b30b5d07fffffffffffffffaf9c37bd800000000000000096e6e78a <|
  consChunk 288 0x7fffffffffffffffc27714777fffffffffffffffc61e176b80000000000000004aa6a805 <|
  consChunk 288 0x7fffffffffffffffed641cdc8000000000000000449ee72a7fffffffffffffffff82a95f <|
  consChunk 288 0x7ffffffffffffffff79dbcd18000000000000000295872657fffffffffffffffdcb92a5c <|
  consChunk 288 0x7fffffffffffffffe18d5bbd7ffffffffffffffff71cdd8c7fffffffffffffffd473fad7 <|
  consChunk 288 0x80000000000000009eef0bd380000000000000009068adeb7ffffffffffffffffe9b4239 <|
  consChunk 288 0x80000000000000005a45c53580000000000000006e96f39c800000000000000091c6b0a0 <|
  consChunk 288 0x800000000000000006beb3008000000000000000398d8eda80000000000000004c2add5c <|
  consChunk 288 0x80000000000000001638b8a3800000000000000022a5feb780000000000000002dfc6cee <|
  consChunk 288 0x80000000000000000055be0080000000000000000fc40ae580000000000000000854936c <|
  consChunk 288 0x8000000000000000048a5ba3800000000000000001b561e580000000000000000bbf4429 <|
  consChunk 288 0x800000000000000005af0dac800000000000000000747a9d800000000000000005a5190c <|
  consChunk 288 0x80000000000000000164676c8000000000000000028b21eb800000000000000001445303 <|
  consChunk 288 0x8000000000000000bd41d64e800000000000000000e1c659800000000000000001256977 <|
  0x8000000000000122221e2ce680000000000004262eb54f968000000000000001a788a02e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1394` pass. -/
theorem node1394_first : firstCheck 1394 node1394 = true := by
  cega

/-- The fields `13` to `24` of the node `1394` pass. -/
theorem node1394_second : fieldsCheck 13 12 1394 node1394 = true := by
  cega

/-- The stored value of the node `1395`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1395 : ℕ :=
  consChunk 288 0x800000000000000149fb519480000000000000070c288df07ffffffffffffff9b8fa18aa <|
  consChunk 288 0x80000000000000010ca532997ffffffffffffffe91bf69817ffffffffffffffe07a77e33 <|
  consChunk 288 0x7fffffffffffffff6441ebba800000000000000090bbefe77fffffffffffffff2cf33a82 <|
  consChunk 288 0x80000000000000004a2c25157fffffffffffffffb0a427ca800000000000000094dc8dcb <|
  consChunk 288 0x7fffffffffffffffc342945e7fffffffffffffffc6fc4034800000000000000049aec971 <|
  consChunk 288 0x7fffffffffffffffed939f1e800000000000000043aa4c977fffffffffffffffff76b26c <|
  consChunk 288 0x7ffffffffffffffff7c9f754800000000000000028d04c057fffffffffffffffdd40d76e <|
  consChunk 288 0x7fffffffffffffffe1fbd4807ffffffffffffffff74b4e1c7fffffffffffffffd50e6b06 <|
  consChunk 288 0x8000000000000000889877fc80000000000000007a064c127ffffffffffffffffe9641c4 <|
  consChunk 288 0x8000000000000000540d59c08000000000000000640d27eb80000000000000007fc2cc08 <|
  consChunk 288 0x800000000000000006bd6d35800000000000000038d524628000000000000000491ddf3a <|
  consChunk 288 0x80000000000000001788f8d58000000000000000241a20a380000000000000002ed49efe <|
  consChunk 288 0x8000000000000000002decdf800000000000000010f69412800000000000000008f6c916 <|
  consChunk 288 0x80000000000000000439418f80000000000000000238409a80000000000000000c7979f5 <|
  consChunk 288 0x800000000000000005fd3e9d8000000000000000003bd0958000000000000000068dacfe <|
  consChunk 288 0x800000000000000001ce49fe80000000000000000227a588800000000000000001b1ad20 <|
  consChunk 288 0x8000000000000000ba6fc60580000000000000000129774c800000000000000000c7d936 <|
  0x8000000000000145a4977429800000000000041e0938abb78000000000000001a79335b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1395` pass. -/
theorem node1395_first : firstCheck 1395 node1395 = true := by
  cega

/-- The fields `13` to `24` of the node `1395` pass. -/
theorem node1395_second : fieldsCheck 13 12 1395 node1395 = true := by
  cega

/-- The stored value of the node `1396`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1396 : ℕ :=
  consChunk 288 0x800000000000000144f5c49e8000000000000006f12e80b87ffffffffffffff9d1055661 <|
  consChunk 288 0x8000000000000001088f5c1f7ffffffffffffffe974aa59b7ffffffffffffffe0f424c75 <|
  consChunk 288 0x7fffffffffffffff66a66a9280000000000000008e8d87ad7fffffffffffffff302ad93a <|
  consChunk 288 0x80000000000000004908b9217fffffffffffffffb1dff2e4800000000000000092953ff5 <|
  consChunk 288 0x7fffffffffffffffc433b4b77fffffffffffffffc7d50d5a8000000000000000488b110e <|
  consChunk 288 0x7fffffffffffffffede128e7800000000000000042a322387fffffffffffffffff7d9be4 <|
  consChunk 288 0x7ffffffffffffffff7e4fe1b8000000000000000282e65c47fffffffffffffffddc4c2ef <|
  consChunk 288 0x7fffffffffffffffe26fa0e57ffffffffffffffff7686bbf7fffffffffffffffd5b596ba <|
  consChunk 288 0x8000000000000000553a64a680000000000000004aca05ac7ffffffffffffffffe9eff48 <|
  consChunk 288 0x800000000000000038f09782800000000000000041cc2fda80000000000000005154af20 <|
  consChunk 288 0x800000000000000004d18c99800000000000000028c69701800000000000000032eefb2a <|
  consChunk 288 0x800000000000000011beeb4680000000000000001ac5fafa80000000000000002201c9fd <|
  consChunk 288 0x8000000000000000000a982280000000000000000cee2cf9800000000000000006cc09d8 <|
  consChunk 288 0x800000000000000002da3ed2800000000000000001e24e7e8000000000000000096b103f <|
  consChunk 288 0x80000000000000000485b2768000000000000000000ae7418000000000000000053ab6ba <|
  consChunk 288 0x8000000000000000018c446c80000000000000000152b7b9800000000000000001754d8c <|
  consChunk 288 0x8000000000000000b7a8b8f8800000000000000000fd74c98000000000000000005af173 <|
  0x800000000000012b01032c4a800000000000041605dc99598000000000000001a796e2a5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1396` pass. -/
theorem node1396_first : firstCheck 1396 node1396 = true := by
  cega

/-- The fields `13` to `24` of the node `1396` pass. -/
theorem node1396_second : fieldsCheck 13 12 1396 node1396 = true := by
  cega

/-- The stored value of the node `1397`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1397 : ℕ :=
  consChunk 288 0x80000000000000013f94dc088000000000000006d62c0c7b7ffffffffffffff9e91c5fc8 <|
  consChunk 288 0x80000000000000010431889d7ffffffffffffffe9d1d32fb7ffffffffffffffe1723a092 <|
  consChunk 288 0x7fffffffffffffff694acf2c80000000000000008c4bf75f7fffffffffffffff33a3ff74 <|
  consChunk 288 0x800000000000000047c935d97fffffffffffffffb34b3a04800000000000000090162db5 <|
  consChunk 288 0x7fffffffffffffffc5474c817fffffffffffffffc8a8bfff8000000000000000473f1b77 <|
  consChunk 288 0x7fffffffffffffffee4a4b3f8000000000000000418b13fc7fffffffffffffffff95cfd7 <|
  consChunk 288 0x7ffffffffffffffff7f0397980000000000000002774dd217fffffffffffffffde4523a3 <|
  consChunk 288 0x7fffffffffffffffe2e84c8d7ffffffffffffffff77596317fffffffffffffffd6685fbe <|
  consChunk 288 0x80000000000000002e706867800000000000000028f79c5a7ffffffffffffffffeb45e7b <|
  consChunk 288 0x80000000000000001ece8e068000000000000000238a983e80000000000000002c14e805 <|
  consChunk 288 0x8000000000000000028b8a8d800000000000000016463da380000000000000001b804b22 <|
  consChunk 288 0x80000000000000000982c87480000000000000000e3239d0800000000000000011ea50a5 <|
  consChunk 288 0x800000000000000000089395800000000000000006e98dc280000000000000000394c019 <|
  consChunk 288 0x80000000000000000188f2d8800000000000000000f9450680000000000000000509d16b <|
  consChunk 288 0x8000000000000000027593338000000000000000000988f2800000000000000002bdfc4f <|
  consChunk 288 0x800000000000000000d365ee800000000000000000b8c4db800000000000000000c05379 <|
  consChunk 288 0x8000000000000000b4ec819b80000000000000000081afda80000000000000000036aea0 <|
  0x80000000000001161cf00af4800000000000040e2d3de1108000000000000001a78fe925

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1397` pass. -/
theorem node1397_first : firstCheck 1397 node1397 = true := by
  cega

/-- The fields `13` to `24` of the node `1397` pass. -/
theorem node1397_second : fieldsCheck 13 12 1397 node1397 = true := by
  cega

/-- The stored value of the node `1398`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1398 : ℕ :=
  consChunk 288 0x800000000000000139f9304f8000000000000006bb40a8127ffffffffffffffa01214c47 <|
  consChunk 288 0x8000000000000000ffa58a5d7ffffffffffffffea31bdf077ffffffffffffffe1f2e78d6 <|
  consChunk 288 0x7fffffffffffffff6c196251800000000000000089ff3c627fffffffffffffff3747bbf4 <|
  consChunk 288 0x8000000000000000467752c27fffffffffffffffb4d670c080000000000000008d725a71 <|
  consChunk 288 0x7fffffffffffffffc6720b9a7fffffffffffffffc977fb12800000000000000045d8137f <|
  consChunk 288 0x7fffffffffffffffeec6709c8000000000000000406845ed7fffffffffffffffffba0181 <|
  consChunk 288 0x7ffffffffffffffff7f05a84800000000000000026ab64687fffffffffffffffdec28382 <|
  consChunk 288 0x7fffffffffffffffe363f7167ffffffffffffffff7777d1a7fffffffffffffffd722a085 <|
  consChunk 288 0x8000000000000000339540d180000000000000002fe0a1af7ffffffffffffffffed288ef <|
  consChunk 288 0x80000000000000001abc0f3e800000000000000021bff4a280000000000000002e21e309 <|
  consChunk 288 0x800000000000000001c6a59e80000000000000001037e01a800000000000000015bbc738 <|
  consChunk 288 0x8000000000000000057d6dc1800000000000000008921b6380000000000000000ba5c836 <|
  consChunk 288 0x800000000000000000296f4f800000000000000003c7ab26800000000000000001eda911 <|
  consChunk 288 0x80000000000000000155fec88000000000000000003b673e800000000000000002e10f08 <|
  consChunk 288 0x80000000000000000176d13380000000000000000038996d8000000000000000011d4f4b <|
  consChunk 288 0x80000000000000000039fa1a800000000000000000d61c9880000000000000000026b491 <|
  consChunk 288 0x8000000000000000b23af32e8000000000000000001b8590800000000000000000779daa <|
  0x8000000000000118c410bebe800000000000040663e7a7048000000000000001a7894346

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1398` pass. -/
theorem node1398_first : firstCheck 1398 node1398 = true := by
  cega

/-- The fields `13` to `24` of the node `1398` pass. -/
theorem node1398_second : fieldsCheck 13 12 1398 node1398 = true := by
  cega

/-- The stored value of the node `1399`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1399 : ℕ :=
  consChunk 288 0x80000000000000013453a8978000000000000006a09ca7357ffffffffffffffa18e6af94 <|
  consChunk 288 0x8000000000000000fb12205c7ffffffffffffffea91dcc0d7ffffffffffffffe273709c2 <|
  consChunk 288 0x7fffffffffffffff6ef1b2b7800000000000000087b36a7e7fffffffffffffff3af3a288 <|
  consChunk 288 0x8000000000000000452186ae7fffffffffffffffb66a62a480000000000000008ac64be3 <|
  consChunk 288 0x7fffffffffffffffc7a30ac17fffffffffffffffca43a1c980000000000000004469b647 <|
  consChunk 288 0x7fffffffffffffffef48cd1380000000000000003f43ee287fffffffffffffffffe25eba <|
  consChunk 288 0x7ffffffffffffffff7ec4d2c800000000000000025dd844b7fffffffffffffffdf3da299 <|
  consChunk 288 0x7fffffffffffffffe3dfc22b7ffffffffffffffff77512527fffffffffffffffd7de1ddf <|
  consChunk 288 0x8000000000000000601d03a48000000000000000598d7b3b7ffffffffffffffffef3cb79 <|
  consChunk 288 0x80000000000000002fc62b9380000000000000003d9fa2b98000000000000000557be576 <|
  consChunk 288 0x80000000000000000322e15580000000000000001b52ca518000000000000000261a6962 <|
  consChunk 288 0x800000000000000008e4a84380000000000000000e6831b3800000000000000014410e9a <|
  consChunk 288 0x800000000000000000523a548000000000000000060a9c288000000000000000032bb46d <|
  consChunk 288 0x80000000000000000267f384800000000000000000434c32800000000000000004aab61b <|
  consChunk 288 0x80000000000000000253aef68000000000000000007170a3800000000000000001a9ebeb <|
  consChunk 288 0x8000000000000000003c4593800000000000000001914cb880000000000000000025b644 <|
  consChunk 288 0x8000000000000000af93e1b38000000000000000001e74cb800000000000000000e7b6f5 <|
  0x800000000000011aca49de3b80000000000003fea39c4c848000000000000001a7857859

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1399` pass. -/
theorem node1399_first : firstCheck 1399 node1399 = true := by
  cega

/-- The fields `13` to `24` of the node `1399` pass. -/
theorem node1399_second : fieldsCheck 13 12 1399 node1399 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
