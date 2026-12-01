/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0671
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5464` to `5471` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5464` to `5471`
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

* `node5464` to `node5471`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5464_first`, `_second` to `node5471_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5464`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5464 : ℕ :=
  consChunk 288 0x8000000000000000b9bccef180000000000000028daaea417ffffffffffffff8db346609 <|
  consChunk 288 0x800000000000000070e7865d7fffffffffffffff4d4c7c897fffffffffffffff331ac0b9 <|
  consChunk 288 0x7fffffffffffffffc041c150800000000000000055bd047a7fffffffffffffffa1eef595 <|
  consChunk 288 0x80000000000000002274ebf47fffffffffffffffdf266f51800000000000000046a77118 <|
  consChunk 288 0x7fffffffffffffffe56cf0be7fffffffffffffffe690254a8000000000000000223abb93 <|
  consChunk 288 0x7ffffffffffffffff76de2e780000000000000001efbfaef8000000000000000002e41ab <|
  consChunk 288 0x7ffffffffffffffffb462c528000000000000000127bf6147ffffffffffffffff1781a9b <|
  consChunk 288 0x7ffffffffffffffff31cb38f7ffffffffffffffffcadb5a77fffffffffffffffec555dc4 <|
  consChunk 288 0x800000000002b554fd11a181800000000076e42c7c1687fb7ffffffffffffffffede5330 <|
  consChunk 288 0x80000000000003a7a426a1798000000000000f7d2f227b978000000000001f3b028823a3 <|
  consChunk 288 0x80000000000009fcd9fca9ea8000000000000025566445578000000000000261c0414793 <|
  consChunk 288 0x800000000000004fee9ccc6c800000000000003445a39d7f80000000000001631d6dd621 <|
  consChunk 288 0x8000000000000001e51320fb8000000000000002faa727be800000000000000314102060 <|
  consChunk 288 0x8000000000000000bcdd177680000000000000018d522195800000000000000a631d03b6 <|
  consChunk 288 0x80000000000000009086a43b800000000000000a7ce021d8800000000000000026afbe77 <|
  consChunk 288 0x8000000000000002105fc18b80000000000000005c4a04f6800000000000000737bc0792 <|
  consChunk 288 0x8000000000000000547957ab8000000000000001420f839b8000000000000004229fd9f1 <|
  0x80000000000088593557033d80000000000026c0939854bd80000000000000001e4f4e70

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5464` pass. -/
theorem node5464_first : firstCheck 5464 node5464 = true := by
  cega

/-- The fields `13` to `24` of the node `5464` pass. -/
theorem node5464_second : fieldsCheck 13 12 5464 node5464 = true := by
  cega

/-- The stored value of the node `5465`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5465 : ℕ :=
  consChunk 288 0x8000000000000000b722b71d800000000000000283d140ae7ffffffffffffff8f462eca8 <|
  consChunk 288 0x80000000000000006f47a9e57fffffffffffffff4fdbb4347fffffffffffffff3619d1b6 <|
  consChunk 288 0x7fffffffffffffffc12a410f800000000000000054859ef37fffffffffffffffa346ee73 <|
  consChunk 288 0x800000000000000021f75abb7fffffffffffffffdf9bcdf5800000000000000045a779ea <|
  consChunk 288 0x7fffffffffffffffe5cbf0227fffffffffffffffe6f05574800000000000000021c07cae <|
  consChunk 288 0x7ffffffffffffffff78a18d880000000000000001e8a2bbc8000000000000000002bc0f0 <|
  consChunk 288 0x7ffffffffffffffffb596ce08000000000000000123a1f497ffffffffffffffff1af5e7c <|
  consChunk 288 0x7ffffffffffffffff34c687a7ffffffffffffffffcbc8da77fffffffffffffffec9d6165 <|
  consChunk 288 0x800000000002b09749aaa88b80000000007629c72301bcf77ffffffffffffffffee0bdeb <|
  consChunk 288 0x80000000000003a46ccd773d8000000000000f5acb5bdb138000000000001f180266f5c5 <|
  consChunk 288 0x80000000000009ee96e9baeb800000000000002482c9aa54800000000000025b23485b17 <|
  consChunk 288 0x800000000000004f03b80bc7800000000000003425d8bc00800000000000015f8fe2fd27 <|
  consChunk 288 0x8000000000000001dbb48ea08000000000000002f5856e1f800000000000000311f3d454 <|
  consChunk 288 0x8000000000000000b8ad951d80000000000000018afc342c800000000000000a342d1f85 <|
  consChunk 288 0x800000000000000089ff8bb4800000000000000a62b24fb0800000000000000025545acb <|
  consChunk 288 0x80000000000000020dc2e000800000000000000059d21e0680000000000000072cb9d662 <|
  consChunk 288 0x80000000000000005338f010800000000000000140a2b231800000000000000415a8c7e9 <|
  0x800000000000881ad91b55d3800000000000269aac49777380000000000000001e32c18d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5465` pass. -/
theorem node5465_first : firstCheck 5465 node5465 = true := by
  cega

/-- The fields `13` to `24` of the node `5465` pass. -/
theorem node5465_second : fieldsCheck 13 12 5465 node5465 = true := by
  cega

/-- The stored value of the node `5466`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5466 : ℕ :=
  consChunk 288 0x8000000000000000b4408372800000000000000279ca833c7ffffffffffffff90d89ee55 <|
  consChunk 288 0x80000000000000006d6d596a7fffffffffffffff52a5b2417fffffffffffffff3957094e <|
  consChunk 288 0x7fffffffffffffffc245223d8000000000000000533e57457fffffffffffffffa4d333c8 <|
  consChunk 288 0x80000000000000002163af357fffffffffffffffe035dde38000000000000000447bc02e <|
  consChunk 288 0x7fffffffffffffffe64590197fffffffffffffffe74dcb508000000000000000212735a5 <|
  consChunk 288 0x7ffffffffffffffff7bb0ca780000000000000001e0aadb1800000000000000000361740 <|
  consChunk 288 0x7ffffffffffffffffb611459800000000000000011e614e47ffffffffffffffff1e4b2a5 <|
  consChunk 288 0x7ffffffffffffffff380484e7ffffffffffffffffcbfc6687fffffffffffffffeceebac5 <|
  consChunk 288 0x800000000002abeade4a0e1b80000000007570514ca1bb4b7ffffffffffffffffeec8349 <|
  consChunk 288 0x80000000000003a0c91bcb278000000000000f39ddb801658000000000001ef39a78d916 <|
  consChunk 288 0x80000000000009e0309149368000000000000023c4ef9d568000000000000254fb042d87 <|
  consChunk 288 0x800000000000004e2e2ebc5e8000000000000033f12be56d800000000000015c459f5d85 <|
  consChunk 288 0x8000000000000001d27673b28000000000000002ec1ffcdd80000000000000030c8e733a <|
  consChunk 288 0x8000000000000000b4685fd68000000000000001889dcb88800000000000000a0a0bb526 <|
  consChunk 288 0x80000000000000008390b015800000000000000a48c04dc98000000000000000226f0e87 <|
  consChunk 288 0x800000000000000209af82fb8000000000000000577d7306800000000000000722a77cf5 <|
  consChunk 288 0x800000000000000051fd3c0780000000000000013e39287b8000000000000004099dcf8d <|
  0x80000000000087dce15726d6800000000000267512a106f380000000000000001e162f3d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5466` pass. -/
theorem node5466_first : firstCheck 5466 node5466 = true := by
  cega

/-- The fields `13` to `24` of the node `5466` pass. -/
theorem node5466_second : fieldsCheck 13 12 5466 node5466 = true := by
  cega

/-- The stored value of the node `5467`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5467 : ℕ :=
  consChunk 288 0x8000000000000000b1268e7980000000000000026fa6ae387ffffffffffffff9269ae727 <|
  consChunk 288 0x80000000000000006b658f9f7fffffffffffffff559ccd547fffffffffffffff3cc3d1b4 <|
  consChunk 288 0x7fffffffffffffffc38778d0800000000000000051eb2c747fffffffffffffffa6883e73 <|
  consChunk 288 0x800000000000000020becec97fffffffffffffffe0ecced28000000000000000432dd0b2 <|
  consChunk 288 0x7fffffffffffffffe6d421d57fffffffffffffffe7a8d7d480000000000000002075833b <|
  consChunk 288 0x7ffffffffffffffff7fc6d9f80000000000000001d8096cd8000000000000000004a9826 <|
  consChunk 288 0x7ffffffffffffffffb5f80a480000000000000001183b38a7ffffffffffffffff2185c04 <|
  consChunk 288 0x7ffffffffffffffff3b762a77ffffffffffffffffcb9bafd7fffffffffffffffed475579 <|
  consChunk 288 0x800000000002a74f5be02c44800000000074b7c76165bfd07ffffffffffffffffeffb54a <|
  consChunk 288 0x800000000000039cd96a800e8000000000000f1a7df50d768000000000001ece091f6e93 <|
  consChunk 288 0x80000000000009d1a8cef37c80000000000000232e046b15800000000000024f5cd07965 <|
  consChunk 288 0x800000000000004d748076a78000000000000033b2fc337d80000000000001594c0051e0 <|
  consChunk 288 0x8000000000000001c9640ee88000000000000002e37d67b48000000000000003068f1570 <|
  consChunk 288 0x8000000000000000b1744425800000000000000186c7824c8000000000000009e8568090 <|
  consChunk 288 0x80000000000000007ef95233800000000000000a2f0f670280000000000000001fd41362 <|
  consChunk 288 0x800000000000000204905efc8000000000000000560c1d60800000000000000719f10c01 <|
  consChunk 288 0x800000000000000050c6296680000000000000013b2234e18000000000000003fec3ca8e <|
  0x800000000000879f1a626e58800000000000264fab77d69180000000000000001df9ac5f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5467` pass. -/
theorem node5467_first : firstCheck 5467 node5467 = true := by
  cega

/-- The fields `13` to `24` of the node `5467` pass. -/
theorem node5467_second : fieldsCheck 13 12 5467 node5467 = true := by
  cega

/-- The stored value of the node `5468`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5468 : ℕ :=
  consChunk 288 0x8000000000000000adf30cdb80000000000000026583fc187ffffffffffffff93f7a1893 <|
  consChunk 288 0x8000000000000000694842857fffffffffffffff58a7c15b7fffffffffffffff40450c2b <|
  consChunk 288 0x7fffffffffffffffc4dd36e780000000000000005093929a7fffffffffffffffa850c779 <|
  consChunk 288 0x80000000000000002011abd47fffffffffffffffe1b24be6800000000000000041cf4b41 <|
  consChunk 288 0x7fffffffffffffffe76d34f07fffffffffffffffe80203ca80000000000000001fb796bd <|
  consChunk 288 0x7ffffffffffffffff84654bb80000000000000001cf198a0800000000000000000646e96 <|
  consChunk 288 0x7ffffffffffffffffb58f8548000000000000000111a1a387ffffffffffffffff24ace7b <|
  consChunk 288 0x7ffffffffffffffff3eff0d57ffffffffffffffffcaeb3f87fffffffffffffffeda358ac <|
  consChunk 288 0x800000000002a2c29bd34e5680000000007400315847df8a7fffffffffffffffff16cf3c <|
  consChunk 288 0x8000000000000398c5ced7c58000000000000efc756305ce8000000000001ea7bf046594 <|
  consChunk 288 0x80000000000009c30c2cf96f8000000000000022c3b242a6800000000000024a3e7ae6fc <|
  consChunk 288 0x800000000000004cd6ecbd658000000000000033770d5de080000000000001569e780615 <|
  consChunk 288 0x8000000000000001c07360b38000000000000002e0016cf18000000000000003027fd648 <|
  consChunk 288 0x8000000000000000b087d3188000000000000001860711f88000000000000009d0905bce <|
  consChunk 288 0x80000000000000007d60dda7800000000000000a15897d7c80000000000000001f4d5acf <|
  consChunk 288 0x8000000000000001ff219082800000000000000055bc730e800000000000000712d2833c <|
  consChunk 288 0x80000000000000004f93a64e800000000000000137e212df8000000000000003f4ed8fbf <|
  0x80000000000087616132fa69800000000000262a64792f6a80000000000000001ddd4721

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5468` pass. -/
theorem node5468_first : firstCheck 5468 node5468 = true := by
  cega

/-- The fields `13` to `24` of the node `5468` pass. -/
theorem node5468_second : fieldsCheck 13 12 5468 node5468 = true := by
  cega

/-- The stored value of the node `5469`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5469 : ℕ :=
  consChunk 288 0x8000000000000000aacb4d2d80000000000000025b8808f47ffffffffffffff95804f4fe <|
  consChunk 288 0x80000000000000006733093b7fffffffffffffff5ba756c37fffffffffffffff43b92411 <|
  consChunk 288 0x7fffffffffffffffc62da5ea80000000000000004f40c6aa7fffffffffffffffaa128864 <|
  consChunk 288 0x80000000000000001f6746b97fffffffffffffffe274ad6d80000000000000004075f38f <|
  consChunk 288 0x7fffffffffffffffe803eb337fffffffffffffffe859f29e80000000000000001efc7ded <|
  consChunk 288 0x7ffffffffffffffff88f070f80000000000000001c64ba918000000000000000007daff4 <|
  consChunk 288 0x7ffffffffffffffffb52b77d800000000000000010b213cc7ffffffffffffffff27c93da <|
  consChunk 288 0x7ffffffffffffffff427bbb87ffffffffffffffffca3f3b67fffffffffffffffedfe032d <|
  consChunk 288 0x8000000000029e411fa8ec3880000000007349a06067efd57fffffffffffffffff2d7e1b <|
  consChunk 288 0x8000000000000394ad0516908000000000000edf42a6d05a8000000000001e813bea2abb <|
  consChunk 288 0x80000000000009b46e2cc76a8000000000000022787fd40d800000000000024570f84c6f <|
  consChunk 288 0x800000000000004c4c3faedd80000000000000334222abdd800000000000015421bfc1aa <|
  consChunk 288 0x8000000000000001b78db1898000000000000002e21411a9800000000000000300f038dd <|
  consChunk 288 0x8000000000000000b118776e8000000000000001865b2f8b8000000000000009c01b7a7a <|
  consChunk 288 0x80000000000000007e4b9a348000000000000009fc0b8ac28000000000000000212467e5 <|
  consChunk 288 0x8000000000000001f9efcf4a8000000000000000561943ba80000000000000070cf4f333 <|
  consChunk 288 0x80000000000000004e65a121800000000000000134d9ac5e8000000000000003eb8b60e2 <|
  0x8000000000008723ac55a2738000000000002605390a04a880000000000000001dc10293

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5469` pass. -/
theorem node5469_first : firstCheck 5469 node5469 = true := by
  cega

/-- The fields `13` to `24` of the node `5469` pass. -/
theorem node5469_second : fieldsCheck 13 12 5469 node5469 = true := by
  cega

/-- The stored value of the node `5470`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5470 : ℕ :=
  consChunk 288 0x8000000000000000a7d3866e800000000000000251d776057ffffffffffffff97019ecde <|
  consChunk 288 0x800000000000000065429d0c7fffffffffffffff5e7d3f2a7fffffffffffffff46ff7220 <|
  consChunk 288 0x7fffffffffffffffc760d1dd80000000000000004dfbc54a7fffffffffffffffabb3ff88 <|
  consChunk 288 0x80000000000000001eca442f7fffffffffffffffe322d75580000000000000003f36eabc <|
  consChunk 288 0x7fffffffffffffffe88bcaa17fffffffffffffffe8b13fd180000000000000001e52d619 <|
  consChunk 288 0x7ffffffffffffffff8cd172e80000000000000001be0ceae80000000000000000090a756 <|
  consChunk 288 0x7ffffffffffffffffb51cac88000000000000000105429927ffffffffffffffff2ae2e6e <|
  consChunk 288 0x7ffffffffffffffff45c988d7ffffffffffffffffc9e90027fffffffffffffffee52b6b7 <|
  consChunk 288 0x80000000000299c6e02ef154800000000072942ab266641c7fffffffffffffffff3f92ce <|
  consChunk 288 0x8000000000000390a3093f708000000000000ec23df1add18000000000001e5afeb06788 <|
  consChunk 288 0x80000000000009a5e529a03b800000000000002230c7916c8000000000000240ae586786 <|
  consChunk 288 0x800000000000004bc3f871c080000000000000331169e6d38000000000000151aaf6f73b <|
  consChunk 288 0x8000000000000001aea7606f8000000000000002e604c82d80000000000000030054c4d7 <|
  consChunk 288 0x8000000000000000b1be7f468000000000000001870b37538000000000000009b0da98f4 <|
  consChunk 288 0x80000000000000007fc001b98000000000000009e287e202800000000000000023de0cc9 <|
  consChunk 288 0x8000000000000001f517b1e5800000000000000056510c678000000000000007075e995c <|
  consChunk 288 0x80000000000000004d3c08868000000000000001321a8c038000000000000003e1fa2460 <|
  0x80000000000086e5fbf5a8e080000000000025e02888986580000000000000001da4deda

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5470` pass. -/
theorem node5470_first : firstCheck 5470 node5470 = true := by
  cega

/-- The fields `13` to `24` of the node `5470` pass. -/
theorem node5470_second : fieldsCheck 13 12 5470 node5470 = true := by
  cega

/-- The stored value of the node `5471`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5471 : ℕ :=
  consChunk 288 0x8000000000000000a526ffd28000000000000002488de1487ffffffffffffff9879fe8b6 <|
  consChunk 288 0x8000000000000000638ca1537fffffffffffffff6112a7607fffffffffffffff49ff5241 <|
  consChunk 288 0x7fffffffffffffffc864b77a80000000000000004ccb56ca7fffffffffffffffad21f575 <|
  consChunk 288 0x80000000000000001e429fde7fffffffffffffffe3afebcc80000000000000003e221cd6 <|
  consChunk 288 0x7fffffffffffffffe8fb6fe07fffffffffffffffe9085e9580000000000000001dc5a322 <|
  consChunk 288 0x7ffffffffffffffff8f96e5580000000000000001b6af7868000000000000000009910a5 <|
  consChunk 288 0x7ffffffffffffffffb59f8d980000000000000001006cad37ffffffffffffffff2dffda1 <|
  consChunk 288 0x7ffffffffffffffff48ce14e7ffffffffffffffffca2595c7fffffffffffffffee9df7f1 <|
  consChunk 288 0x800000000002955042f4a3b3800000000071dfe66a6abe5d7fffffffffffffffff49e946 <|
  consChunk 288 0x800000000000038cbb5ff5768000000000000ea4cf6045c68000000000001e3582504f7c <|
  consChunk 288 0x800000000000099786916e9d8000000000000021d196b5fe800000000000023bb5039e25 <|
  consChunk 288 0x800000000000004b2d3ae3d48000000000000032e07bb2bb800000000000014f103d6a5e <|
  consChunk 288 0x8000000000000001a5d214688000000000000002e7379e938000000000000002fea4ec4f <|
  consChunk 288 0x8000000000000000b14012ec8000000000000001870cd95a80000000000000099c4cde42 <|
  consChunk 288 0x80000000000000007f8d4afd8000000000000009c91e964c8000000000000000256272bc <|
  consChunk 288 0x8000000000000001f06ecc5f800000000000000055d11d46800000000000000700d642d7 <|
  consChunk 288 0x80000000000000004c16cb6380000000000000012f8347b68000000000000003d7da2289 <|
  0x80000000000086a8598071a180000000000025bb378b6a6780000000000000001d88d813

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5471` pass. -/
theorem node5471_first : firstCheck 5471 node5471 = true := by
  cega

/-- The fields `13` to `24` of the node `5471` pass. -/
theorem node5471_second : fieldsCheck 13 12 5471 node5471 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
