/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0929
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7528` to `7535` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7528` to `7535`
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

* `node7528` to `node7535`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7528_first`, `_second` to `node7535_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7528`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7528 : ℕ :=
  consChunk 288 0x7ffffffffffffbb43d6606a67ffffffffffffb2df4d486008000000000000433778b671a <|
  consChunk 288 0x7ffffffffffffe6f8b1ffd5e80000000000001f6fa32427f80000000000002fd62300a2d <|
  consChunk 288 0x80000000000001406e6e66a47fffffffffffff788bc709d7800000000000016e41e89c59 <|
  consChunk 288 0x7fffffffffffffbe33ecdafa8000000000000079002671b87fffffffffffff3656cc66bc <|
  consChunk 288 0x8000000000000086d9c7544a800000000000005d7c4766a27fffffffffffff8a7706a270 <|
  consChunk 288 0x80000000000000365475dc027fffffffffffffa0848ebe5f7ffffffffffffffee063cf04 <|
  consChunk 288 0x800000000000001cac20e6aa7fffffffffffffd901c831f7800000000000003787d8fa58 <|
  consChunk 288 0x80000000000000407c22b64280000000000000187f98b138800000000000003d94db3ab4 <|
  consChunk 288 0x80000004f00d2a795597621c80000005b926af288d29223e8000000000000005c6e7ebdc <|
  consChunk 288 0x80000000bf447ce63c0cb133800000017261f6cf871014c18000000326bcff120da5a0b6 <|
  consChunk 288 0x8000000009cacf22f104986280000000574249126e3789928000000081647f1f7230d00a <|
  consChunk 288 0x800000000e9e7624386a46fd800000001dc848cc2fe77d25800000003b535f6f3cbe7eea <|
  consChunk 288 0x800000000600777da0ffdb7d8000000009b1c686754cc41f80000000045d9ab9bf834006 <|
  consChunk 288 0x8000000005a7d0d9ba8f63518000000000269e6c823e7cb380000000093a464ac645787e <|
  consChunk 288 0x8000000002279d7c57e2a5688000000001fbeff042fffae180000000015c4e7389e16c4e <|
  consChunk 288 0x8000000000374ee6bd6c4e9b80000000034f6f11769eee29800000000060908de039a075 <|
  consChunk 288 0x8000000000000001ae2f9c3480000000001674b7ef0ba45280000000023e472e57d9e7a8 <|
  0x8000000000089ce774db9a9e8000000000089bcc90ef1304800000000000000008bea636

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7528` pass. -/
theorem node7528_first : firstCheck 7528 node7528 = true := by
  cega

/-- The fields `13` to `24` of the node `7528` pass. -/
theorem node7528_second : fieldsCheck 13 12 7528 node7528 = true := by
  cega

/-- The stored value of the node `7529`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7529 : ℕ :=
  consChunk 288 0x7ffffffffffffbc7013722057ffffffffffffb45d2d03c76800000000000041bb3316cc8 <|
  consChunk 288 0x7ffffffffffffe771940beec80000000000001ef0a86035e80000000000002f1c02171de <|
  consChunk 288 0x800000000000013ba54615787fffffffffffff7ae98687668000000000000167653acaff <|
  consChunk 288 0x7fffffffffffffbfbb7879af8000000000000076cadc6a877fffffffffffff38cefaeff8 <|
  consChunk 288 0x800000000000008472bc422e800000000000005bfc01d1717fffffffffffff8d5836ce84 <|
  consChunk 288 0x80000000000000363b9e73bb7fffffffffffffa191f74b907ffffffffffffffede94ac60 <|
  consChunk 288 0x800000000000001c1ea4a98c7fffffffffffffd93d8be97b80000000000000366e2b83e3 <|
  consChunk 288 0x800000000000003f3111b33b8000000000000018ca909f7d800000000000003bdd486aa1 <|
  consChunk 288 0x80000004f46f476c5b317cea80000005bd14b7e8518ef7f580000000000000052496e769 <|
  consChunk 288 0x80000000c07c618f9082f5168000000174b729b1f3e782ce800000032a8d96c8cd8cd23c <|
  consChunk 288 0x8000000009d48dce03e5bf7f80000000578674589b66d03a8000000081ea16b3bacf9814 <|
  consChunk 288 0x800000000eb31f14b32bc9e8800000001e061120de9d0a17800000003badc4ee786f3b5e <|
  consChunk 288 0x800000000609496faf59bcc48000000009b241b69899b2c8800000000460e7ab6ee49ae1 <|
  consChunk 288 0x8000000005b4df0e63bb0ecf80000000002771972c69bab48000000009431392e53a047e <|
  consChunk 288 0x80000000022c97e59feddeb88000000001fc6975d6644cc0800000000161477484a0746b <|
  consChunk 288 0x80000000003871b0839d969b80000000034e25bc5383ac428000000000608e5c1440dec3 <|
  consChunk 288 0x8000000000000001a659ef6d800000000016981b93fe86c2800000000240eb3ec7eadc9d <|
  0x800000000008972beadd3d18800000000008961493d662d8800000000000000008a9651c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7529` pass. -/
theorem node7529_first : firstCheck 7529 node7529 = true := by
  cega

/-- The fields `13` to `24` of the node `7529` pass. -/
theorem node7529_second : fieldsCheck 13 12 7529 node7529 = true := by
  cega

/-- The stored value of the node `7530`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7530 : ℕ :=
  consChunk 288 0x7ffffffffffffbd9affbf1547ffffffffffffb5d85a85e948000000000000404264d6aed <|
  consChunk 288 0x7ffffffffffffe7e99cf22cc80000000000001e72121a18e80000000000002e62355ec56 <|
  consChunk 288 0x8000000000000136daeaa2007fffffffffffff7d4507dcc580000000000001609222e49e <|
  consChunk 288 0x7fffffffffffffc13ceabec880000000000000749d46e5647fffffffffffff3b482d4ee0 <|
  consChunk 288 0x8000000000000082099e3125800000000000005a7d7dbb547fffffffffffff9031f54ac3 <|
  consChunk 288 0x80000000000000361cf805f57fffffffffffffa2a3f50d2e7ffffffffffffffed9e3d81c <|
  consChunk 288 0x800000000000001b8d485cdd7fffffffffffffd9755b467a8000000000000035576d387a <|
  consChunk 288 0x800000000000003de2a88dcf80000000000000190f470cf9800000000000003a2f31d0d1 <|
  consChunk 288 0x80000004f8cdd959dd5d4fde80000005c0fa58b98f9b5d848000000000000004812ca0e9 <|
  consChunk 288 0x80000000c1b6097074412dc480000001770e1c9bca819e69800000032e5e3d79a7060006 <|
  consChunk 288 0x8000000009de3a9e7112559d8000000057ca4eeaa1ad7e65800000008270a375db7bb5bc <|
  consChunk 288 0x800000000ec82f5df1708094800000001e443a8e40145175800000003c07b249f4d02efa <|
  consChunk 288 0x8000000006121fd071c493718000000009b2cb71d2f5126b80000000046458e39b8d6f8c <|
  consChunk 288 0x8000000005c1eab75fb9bfa080000000002848163be3f8e180000000094b910e8973f336 <|
  consChunk 288 0x800000000231b8e1dbe77d118000000001fce974aed68d7680000000016644244b1c7c5b <|
  consChunk 288 0x80000000003998dcaf40d54580000000034cf53f1e4c566a800000000060795e39e09484 <|
  consChunk 288 0x80000000000000019ea91745800000000016bd00d2dd976d8000000002436b0aaaccee9d <|
  0x8000000000089168b0729f7a8000000000089054de2d45fe8000000000000000089449ed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7530` pass. -/
theorem node7530_first : firstCheck 7530 node7530 = true := by
  cega

/-- The fields `13` to `24` of the node `7530` pass. -/
theorem node7530_second : fieldsCheck 13 12 7530 node7530 = true := by
  cega

/-- The stored value of the node `7531`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7531 : ℕ :=
  consChunk 288 0x7ffffffffffffbec49349b0a7ffffffffffffb750d01355780000000000003ecd0f1fce2 <|
  consChunk 288 0x7ffffffffffffe860cc2c34180000000000001df3e250e5180000000000002da8c2b5378 <|
  consChunk 288 0x80000000000001320f8ef4f07fffffffffffff7f9e373db68000000000000159c8ccf242 <|
  consChunk 288 0x7fffffffffffffc2b850e2838000000000000072773623b07fffffffffffff3dc277274a <|
  consChunk 288 0x800000000000007f9eb491e5800000000000005900c2d0847fffffffffffff9304224f18 <|
  consChunk 288 0x8000000000000035f866e3da7fffffffffffffa3ba78992f7ffffffffffffffed25f899e <|
  consChunk 288 0x800000000000001af83fe5ad7fffffffffffffd9a9976874800000000000003443a102e7 <|
  consChunk 288 0x800000000000003c9155043f80000000000000194da7a43680000000000000388a9fb226 <|
  consChunk 288 0x80000004fd289770e23c22c380000005c4d75c362a883dc38000000000000003dcf79383 <|
  consChunk 288 0x80000000c2f162f6e51f6f84800000017966afd93ac940a180000003322ebb078801255d <|
  consChunk 288 0x8000000009e7d4c64e6e2b6380000000580dd420fa157ac38000000082f81ba5d719172a <|
  consChunk 288 0x800000000edda493fcd287a9800000001e82be8352085517800000003c611e51deb5776f <|
  consChunk 288 0x80000000061afa21d5ba1c868000000009b36562c37d3d3a800000000467ee129c60456c <|
  consChunk 288 0x8000000005cef1e62e7b0c7a80000000002921de07ee9fec800000000953bed4bf70f2ef <|
  consChunk 288 0x800000000236ffca5fdd68bf8000000001fd7022c9a6181180000000016b42e08a610030 <|
  consChunk 288 0x80000000003ac3a8d746fe4280000000034bde5709cccc11800000000060516a9cde7300 <|
  consChunk 288 0x8000000000000001971c6a44800000000016e41eef0d76c1800000000245c76fd6f5d077 <|
  0x8000000000088b9dd489fdfd8000000000088a8d7f03908b8000000000000000087f546a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7531` pass. -/
theorem node7531_first : firstCheck 7531 node7531 = true := by
  cega

/-- The fields `13` to `24` of the node `7531` pass. -/
theorem node7531_second : fieldsCheck 13 12 7531 node7531 = true := by
  cega

/-- The stored value of the node `7532`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7532 : ℕ :=
  consChunk 288 0x7ffffffffffffbfecc43c56f7ffffffffffffb8c685efefa80000000000003d5b3508751 <|
  consChunk 288 0x7ffffffffffffe8d7201023380000000000001d761c6038180000000000002cefb18c3d8 <|
  consChunk 288 0x800000000000012d4372f3537fffffffffffff81f4fbf483800000000000015309732332 <|
  consChunk 288 0x7fffffffffffffc42db4d23680000000000000705881d9967fffffffffffff403de0bc36 <|
  consChunk 288 0x800000000000007d324c247f800000000000005785db86e27fffffffffffff95ce9a0467 <|
  consChunk 288 0x8000000000000035cdd491867fffffffffffffa4d56bf4f97ffffffffffffffec8168c21 <|
  consChunk 288 0x800000000000001a5fc11c3a7fffffffffffffd9da9c9240800000000000003332ccf2d1 <|
  consChunk 288 0x800000000000003b3d87b1d2800000000000001985a1be138000000000000036ef9ad3d0 <|
  consChunk 288 0x80000005017f2078b60cb58280000005c8ab75d5002e24d08000000000000003384591cd <|
  consChunk 288 0x80000000c42e55ae34a2d3c2800000017bc0b81eb18a55208000000335fec3083272476e <|
  consChunk 288 0x8000000009f15af8ef495238800000005850faff2136fbbe800000008380700fd899b268 <|
  consChunk 288 0x800000000ef37b818e80a819800000001ec194c1907c8ee5800000003cb9fcac384733c5 <|
  consChunk 288 0x800000000623d7d6214e1d558000000009b410753628d22280000000046ba6979063379f <|
  consChunk 288 0x8000000005dbf2631c234e2a800000000029fedc81ae740980000000095b9c73756b6825 <|
  consChunk 288 0x80000000023c6bcc51e794328000000001fdfdac1a56604a80000000017041cfc79c3358 <|
  consChunk 288 0x80000000003bf14c5e25bde980000000034ae181c5385142800000000060167dd6638dc5 <|
  consChunk 288 0x80000000000000018fb3422b8000000000170e26abfd079f800000000248014bbdbfecf4 <|
  0x8000000000088c6e15a713d78000000000088a672341435c8000000000000000086a8452

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7532` pass. -/
theorem node7532_first : firstCheck 7532 node7532 = true := by
  cega

/-- The fields `13` to `24` of the node `7532` pass. -/
theorem node7532_second : fieldsCheck 13 12 7532 node7532 = true := by
  cega

/-- The stored value of the node `7533`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7533 : ℕ :=
  consChunk 288 0x7ffffffffffffc11386fa96d7ffffffffffffba39727fd2280000000000003becdb72b91 <|
  consChunk 288 0x7ffffffffffffe94c95ba51f80000000000001cf8c50b49280000000000002c370ae6f51 <|
  consChunk 288 0x800000000000012876e5cb537fffffffffffff844937b47f800000000000014c545f9f40 <|
  consChunk 288 0x7fffffffffffffc59d1b9a5e800000000000006e410b70377fffffffffffff42ba64891c <|
  consChunk 288 0x800000000000007ac4b885f880000000000000560cd3d8207fffffffffffff9891327b0a <|
  consChunk 288 0x80000000000000359d31b28c7fffffffffffffa5f4b277ea7ffffffffffffffebb1a036b <|
  consChunk 288 0x8000000000000019c401e2597fffffffffffffda08c0fa38800000000000003224f8d2e1 <|
  consChunk 288 0x8000000000000039e7b3134e8000000000000019b726b70c80000000000000355e2c4b31 <|
  consChunk 288 0x8000000505d1075b80835a4280000005cc764d410b79352780000000000000029364efa0 <|
  consChunk 288 0x80000000c56cc66aa7299085800000017e1c04ef612886ef8000000339cdff1ab2dda72e <|
  consChunk 288 0x8000000009facbac4f01d6ef800000005893b869a92b27f78000000084098f328ce641e6 <|
  consChunk 288 0x800000000f09b0b5014eb281800000001f00b4544c56d310800000003d123f6fa08bdda9 <|
  consChunk 288 0x80000000062cb85560f938d58000000009b4cd3da8842ac180000000046f81b2c097eb74 <|
  consChunk 288 0x8000000005e8e9d6a08499fd80000000002adef81ad7d7128000000009632942295a17c4 <|
  consChunk 288 0x800000000241fc00ab1fefec8000000001fe9236dedece468000000001753ef33b9623c7 <|
  consChunk 288 0x80000000003d20f8d2c3b2e0800000000349ff146488542480000000005fc8b676e07294 <|
  consChunk 288 0x8000000000000001886cfbe38000000000173bc22921ddec80000000024a19852d8b1151 <|
  0x80000000000895cd052e1d5280000000000893cda2058c5680000000000000000855d968

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7533` pass. -/
theorem node7533_first : firstCheck 7533 node7533 = true := by
  cega

/-- The fields `13` to `24` of the node `7533` pass. -/
theorem node7533_second : fieldsCheck 13 12 7533 node7533 = true := by
  cega

/-- The stored value of the node `7534`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7534 : ℕ :=
  consChunk 288 0x7ffffffffffffc238cea60d57ffffffffffffbba98ae2f9780000000000003a820878a90 <|
  consChunk 288 0x7ffffffffffffe9c1294537f80000000000001c7be230d3380000000000002b7ed8f41ed <|
  consChunk 288 0x8000000000000123aa44974e7fffffffffffff869ac757fc8000000000000145a9ea3f3c <|
  consChunk 288 0x7fffffffffffffc706854056800000000000006c30bdde2d7fffffffffffff4537efe9ad <|
  consChunk 288 0x80000000000000785653ff1b800000000000005495b7a2087fffffffffffff9b4bbb9906 <|
  consChunk 288 0x80000000000000356676e52d7fffffffffffffa71829e8e37ffffffffffffffeab7ec5b0 <|
  consChunk 288 0x8000000000000019253683fd7fffffffffffffda3454cfb780000000000000311a2c52cb <|
  consChunk 288 0x80000000000000389049db3b8000000000000019e2289c698000000000000033d65c5367 <|
  consChunk 288 0x800000050a1de26aebb0cd1f80000005d0378c63115fd3358000000000000001eea561a0 <|
  consChunk 288 0x80000000c6ac9c131479663f800000018078682fc9ae4b62800000033d9c1b7e3fc9db6a <|
  consChunk 288 0x800000000a0425690c433c828000000058d601d8fb40a4a280000000849368e97492a5a3 <|
  consChunk 288 0x800000000f204118d90cbe74800000001f4014af1aa2c317800000003d69d91e21e3d528 <|
  consChunk 288 0x8000000006359b04bda810f28000000009b59c70ac5cc1b28000000004737ebce7355ef2 <|
  consChunk 288 0x8000000005f5d5fbdf17c06980000000002bc21108fbdd8a80000000096a64c8973036c4 <|
  consChunk 288 0x800000000247af87a1e2bb568000000001ff2de95c4a91fd80000000017a383ed563d9f7 <|
  consChunk 288 0x80000000003e51d8547e6f21800000000349375685ea3ac180000000005f684c64a3253c <|
  consChunk 288 0x80000000000000018148f7708000000000176d966528a02f80000000024c1118089181b4 <|
  0x8000000000089f1192bbbe358000000000089d19a260f1a080000000000000000841536a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7534` pass. -/
theorem node7534_first : firstCheck 7534 node7534 = true := by
  cega

/-- The fields `13` to `24` of the node `7534` pass. -/
theorem node7534_second : fieldsCheck 13 12 7534 node7534 = true := by
  cega

/-- The stored value of the node `7535`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7535 : ℕ :=
  consChunk 288 0x7ffffffffffffc35c8dfae267ffffffffffffbd16c3eaa718000000000000391ac284cdb <|
  consChunk 288 0x7ffffffffffffea34d643e4880000000000001bff7a37c4e80000000000002ac7265af69 <|
  consChunk 288 0x800000000000011eddf599c57fffffffffffff88e984e3bf800000000000013f0a72a173 <|
  consChunk 288 0x7fffffffffffffc869ee1628800000000000006a278b1bfc7fffffffffffff47b666b284 <|
  consChunk 288 0x8000000000000075e77d96e88000000000000053209107b07fffffffffffff9dfe01092c <|
  consChunk 288 0x800000000000003529a458817fffffffffffffa83fac9d247ffffffffffffffe995dfb31 <|
  consChunk 288 0x80000000000000188390b89b7fffffffffffffda5da3706c8000000000000030126d2b7a <|
  consChunk 288 0x800000000000003737bce7d0800000000000001a06997ccc800000000000003258306cea <|
  consChunk 288 0x800000050e655a0cefafef3980000005d3eeed0f2781a7f680000000000000014a5856d1 <|
  consChunk 288 0x80000000c7edc3fe66b92aff8000000182d5bd4021cba062800000034168d32de346241f <|
  consChunk 288 0x800000000a0d6717952438c4800000005917cff1fb3c8e4380000000851df1ce645a209c <|
  consChunk 288 0x800000000f372a76cf2dc58a800000001f7faeb5f6f00ccb800000003dc0be92ae76374d <|
  consChunk 288 0x80000000063e7f4e28f180aa8000000009b67f4f7faaf3cc8000000004779d5734df4a34 <|
  consChunk 288 0x800000000602b4d186adfeb580000000002ca804ace91e048000000009714f22a94cfaf0 <|
  consChunk 288 0x80000000024d85a194aad87c8000000001ffd0efc86ff13180000000017f2bb2a46fab47 <|
  consChunk 288 0x80000000003f830a5f2f9c908000000003488a9bf40b964980000000005ef585df6bbe64 <|
  consChunk 288 0x80000000000000017a4697e0800000000017a4459e38f4c480000000024de91ffc4df8dc <|
  0x800000000008a83bd2cb4557800000000008a64b392716168000000000000000082cf21c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7535` pass. -/
theorem node7535_first : firstCheck 7535 node7535 = true := by
  cega

/-- The fields `13` to `24` of the node `7535` pass. -/
theorem node7535_second : fieldsCheck 13 12 7535 node7535 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
