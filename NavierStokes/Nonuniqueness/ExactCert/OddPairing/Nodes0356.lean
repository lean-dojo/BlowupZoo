/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0344
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2848` to `2855` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2848` to `2855`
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

* `node2848` to `node2855`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2848_first`, `_second` to `node2855_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2848`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2848 : ℕ :=
  consChunk 288 0x7ffffffffffffe1adb3a244e7ffffffffffffbaa4b4c1e42800000000000012abadf2207 <|
  consChunk 288 0x7ffffffffffffeb64119f8418000000000000112a6daca8680000000000001fc1b3fd2c9 <|
  consChunk 288 0x80000000000000bb53f597f07fffffffffffff681b29d4108000000000000090127c0ac7 <|
  consChunk 288 0x7fffffffffffffaff1af76e88000000000000068ff03a6187fffffffffffff94c9c5649f <|
  consChunk 288 0x8000000000000056140dd3f88000000000000037bf2832037fffffffffffffdbd5538b1e <|
  consChunk 288 0x8000000000000000143fd90c7fffffffffffffcb37d57f2780000000000000072a52f28c <|
  consChunk 288 0x80000000000000091d8b827e7fffffffffffffc8b107cab680000000000000234da01114 <|
  consChunk 288 0x80000000000000250cfd0627800000000000000c47419112800000000000001e54a5ebe9 <|
  consChunk 288 0x800000000712faf408a67351800000000454f6d4bf1de66e800000000000000829a0d2bb <|
  consChunk 288 0x8000000000b1beeeadd1a09c800000000153a51bf07d78278000000001f3b41ed09d9015 <|
  consChunk 288 0x8000000000134912f04d1fda80000000003e1c7cff4bb8da80000000008952170b00c4d2 <|
  consChunk 288 0x800000000011406eb63f0d8e80000000001930940e707753800000000031192b55fbeab7 <|
  consChunk 288 0x8000000000045269adca218c8000000000091cdcc96647d48000000000049bb34b7b1323 <|
  consChunk 288 0x8000000000051217cd23c9b78000000000007f496bbe7901800000000007b313f26984e5 <|
  consChunk 288 0x800000000002b1d2e1d19e14800000000002446d5ed8a1488000000000016fd10aa837b2 <|
  consChunk 288 0x80000000000033cc6eac3acf800000000002c92f91e8582d800000000000429a4ea7aa3f <|
  consChunk 288 0x800000000000002355c972f18000000000004a8f6b9c03108000000000016cc939be7288 <|
  0x8000000000013a10c66c4e56800000000000b584656b5f6380000000000000004a04ef33

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2848` pass. -/
theorem node2848_first : firstCheck 2848 node2848 = true := by
  cega

/-- The fields `13` to `24` of the node `2848` pass. -/
theorem node2848_second : fieldsCheck 13 12 2848 node2848 = true := by
  cega

/-- The stored value of the node `2849`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2849 : ℕ :=
  consChunk 288 0x7ffffffffffffe164c0fc42d7ffffffffffffb9d616abdb6800000000000012d5c0d307e <|
  consChunk 288 0x7ffffffffffffeb2628b1ea18000000000000115304063f480000000000002022621fca7 <|
  consChunk 288 0x80000000000000bd575335277fffffffffffff65f1b3c9c480000000000000914e69043c <|
  consChunk 288 0x7fffffffffffffae73726eaa8000000000000069d0eace7a7fffffffffffff93909fa31a <|
  consChunk 288 0x8000000000000056e86d34d58000000000000038790baa6c7fffffffffffffdba41bc41d <|
  consChunk 288 0x7fffffffffffffffedf284137fffffffffffffca7cf96ef980000000000000078d6c062f <|
  consChunk 288 0x800000000000000903eb44d97fffffffffffffc8284899078000000000000023baf6fbe0 <|
  consChunk 288 0x8000000000000025645a8796800000000000000c973b1ab4800000000000001eb974873b <|
  consChunk 288 0x80000000072af545a8c934fa80000000045ff8ae62c5d14080000000000000085926aa62 <|
  consChunk 288 0x8000000000b462f07ce4eb2a800000000157f227995c3e4e8000000001faf42b0a38614b <|
  consChunk 288 0x80000000001383dc1bbd81f280000000003f147ccc9ae2a280000000008b0765c7d636c5 <|
  consChunk 288 0x80000000001173e44042b04080000000001993e1bb571ad1800000000031b57f826c44f2 <|
  consChunk 288 0x800000000004617435ff14d6800000000009468985830d60800000000004af66c011eedb <|
  consChunk 288 0x800000000005269e442f787280000000000082de672f46e8800000000007c5a553a9f443 <|
  consChunk 288 0x800000000002b74ba9f925eb8000000000024c442e512c5e80000000000177610042a0f0 <|
  consChunk 288 0x800000000000358437e7e30e800000000002d54be32a7f1480000000000044178d3aee0a <|
  consChunk 288 0x80000000000000241785d1ea8000000000004cd57e3fc6478000000000016fec48818de7 <|
  0x8000000000013b639b1d54f1800000000000b726cb7138c780000000000000004a385fe1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2849` pass. -/
theorem node2849_first : firstCheck 2849 node2849 = true := by
  cega

/-- The fields `13` to `24` of the node `2849` pass. -/
theorem node2849_second : fieldsCheck 13 12 2849 node2849 = true := by
  cega

/-- The stored value of the node `2850`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2850 : ℕ :=
  consChunk 288 0x7ffffffffffffe11bc74c7b47ffffffffffffb905ceb12cb800000000000012ff95fd2d6 <|
  consChunk 288 0x7ffffffffffffeae7a8187988000000000000117b9bf5cba80000000000002084001247c <|
  consChunk 288 0x80000000000000bf5e76f22a7fffffffffffff63c066b24a800000000000009289f955f3 <|
  consChunk 288 0x7fffffffffffffaced12ed14800000000000006aa1dc71177fffffffffffff92545be279 <|
  consChunk 288 0x8000000000000057bd6e3eec800000000000003934fa8e407fffffffffffffdb73a57a6b <|
  consChunk 288 0x7fffffffffffffffc6cf30a47fffffffffffffc9bf70592a8000000000000007f428a3ac <|
  consChunk 288 0x8000000000000008e7b727f17fffffffffffffc79f5911df8000000000000024297d00ca <|
  consChunk 288 0x8000000000000025bb8a6854800000000000000ce92b1da5800000000000001f1fc65a00 <|
  consChunk 288 0x800000000743529cf44b924d80000000046b23cba1b396ae80000000000000088a1e77a7 <|
  consChunk 288 0x8000000000b71537b82c737780000000015c510fef8ee9b3800000000202596a063e8ec4 <|
  consChunk 288 0x800000000013bf7432e37e0c80000000004012262884541680000000008cc40d95a0b7dd <|
  consChunk 288 0x800000000011a858c2dc1294800000000019f980e7f7bfb080000000003254b15cba99ae <|
  consChunk 288 0x80000000000470b8cad0bf3d8000000000097145f270c37b800000000004c3875b4170de <|
  consChunk 288 0x8000000000053b9653982d3e800000000000868cbf57ecb6800000000007d883df9d8752 <|
  consChunk 288 0x800000000002bcd877375ade8000000000025437263662fe8000000000017f23fd376afb <|
  consChunk 288 0x8000000000003749e8786387800000000002e1abe7bba71880000000000045a34312353c <|
  consChunk 288 0x8000000000000024ddfcb71b8000000000004f2c9788346e800000000001731734be667c <|
  0x8000000000013cb8f689ad7d800000000000b8ce4b459dff80000000000000004a6c2d72

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2850` pass. -/
theorem node2850_first : firstCheck 2850 node2850 = true := by
  cega

/-- The fields `13` to `24` of the node `2850` pass. -/
theorem node2850_second : fieldsCheck 13 12 2850 node2850 = true := by
  cega

/-- The stored value of the node `2851`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2851 : ℕ :=
  consChunk 288 0x7ffffffffffffe0d2da10eb27ffffffffffffb833ec8ebf18000000000000132919222a9 <|
  consChunk 288 0x7ffffffffffffeaa897fae0c800000000000011a427b916a800000000000020e6846ce7d <|
  consChunk 288 0x80000000000000c168ea8c657fffffffffffff618752b1eb8000000000000093c48e05c6 <|
  consChunk 288 0x7fffffffffffffab5e9556c6800000000000006b71715f9d7fffffffffffff91155c715b <|
  consChunk 288 0x800000000000005892cbbc138000000000000039f2f6a3e57fffffffffffffdb443f160a <|
  consChunk 288 0x7fffffffffffffff9eaa20fa7fffffffffffffc8ff52775480000000000000085e8d7534 <|
  consChunk 288 0x8000000000000008c8e6a0917fffffffffffffc7166d381280000000000000249935fbb9 <|
  consChunk 288 0x80000000000000261275d9df800000000000000d3d35bc55800000000000001f878c9358 <|
  consChunk 288 0x80000000075c1326d1bccafd8000000004767820b906e09e8000000000000008bc827eca <|
  consChunk 288 0x8000000000b9d593210d924f800000000160c168f565fcc1800000000209e3aa0600b036 <|
  consChunk 288 0x800000000013fbd2acecafb480000000004115573c433d4480000000008e87c55b2f983d <|
  consChunk 288 0x800000000011ddbc2715ea5780000000001a615a9f1ff389800000000032f69941b672db <|
  consChunk 288 0x8000000000048038ccf3eb5b8000000000099d0a37da847e800000000004d81052fbfd56 <|
  consChunk 288 0x80000000000550fcef0b59c58000000000008a560ce833de800000000007eba682395ada <|
  consChunk 288 0x800000000002c2756b753c588000000000025c4701963d6a80000000000187181b1d2070 <|
  consChunk 288 0x800000000000391e6324bb2c800000000002ee4e64512ba0800000000000473ec9db595a <|
  consChunk 288 0x8000000000000025a94fb86c80000000000051954ffa61ea80000000000176495b57b9b8 <|
  0x8000000000013e117df5014a800000000000ba7bbdb3baf980000000000000004aa00a80

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2851` pass. -/
theorem node2851_first : firstCheck 2851 node2851 = true := by
  cega

/-- The fields `13` to `24` of the node `2851` pass. -/
theorem node2851_second : fieldsCheck 13 12 2851 node2851 = true := by
  cega

/-- The stored value of the node `2852`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2852 : ℕ :=
  consChunk 288 0x7ffffffffffffe08a123a7567ffffffffffffb76085eade98000000000000135230d5435 <|
  consChunk 288 0x7ffffffffffffea6904a7511800000000000011cc9510b9c80000000000002149e0fe86f <|
  consChunk 288 0x80000000000000c376004b507fffffffffffff5f469d4d4a8000000000000094fd4d7acf <|
  consChunk 288 0x7fffffffffffffa9c813ed8b800000000000006c3f19171f7fffffffffffff8fd432be83 <|
  consChunk 288 0x800000000000005968226d9a800000000000003ab30336227fffffffffffffdb16579a8a <|
  consChunk 288 0x7fffffffffffffff7542ec3e7fffffffffffffc83cc707408000000000000008cc93b374 <|
  consChunk 288 0x8000000000000008a77acfdb7fffffffffffffc68dcd94d380000000000000250a279023 <|
  consChunk 288 0x80000000000000266900fc08800000000000000d938b2a5f800000000000001ff0ae1b26 <|
  consChunk 288 0x800000000775361bf2e3b768800000000481f541a57432d98000000000000008f0438306 <|
  consChunk 288 0x8000000000bca39148893fea80000000016542648de7f59a800000000211923a7fa11252 <|
  consChunk 288 0x80000000001438e9483a6c0f8000000000421dcda27d2910800000000090520d4e9039b7 <|
  consChunk 288 0x80000000001213f2f7116a9d80000000001acb468060ff9a8000000000339af434cc364c <|
  consChunk 288 0x8000000000048ff5d9134fa6800000000009c9c7a41d4e69800000000004ecf9a46d948e <|
  consChunk 288 0x80000000000566cc8492217a8000000000008e3c3f3ada60800000000007fefea0081563 <|
  consChunk 288 0x800000000002c81c7d141bfb8000000000026474a0023a628000000000018f39fa8106c7 <|
  consChunk 288 0x8000000000003b02c58862ec800000000002fb30e2824a4980000000000048ebcdf59713 <|
  consChunk 288 0x800000000000002679a178f0800000000000541055aeaec68000000000017981b3074ec3 <|
  0x8000000000013f6cef89fd9b800000000000bc2ed4ce263a80000000000000004ad420fa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2852` pass. -/
theorem node2852_first : firstCheck 2852 node2852 = true := by
  cega

/-- The fields `13` to `24` of the node `2852` pass. -/
theorem node2852_second : fieldsCheck 13 12 2852 node2852 = true := by
  cega

/-- The stored value of the node `2853`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2853 : ℕ :=
  consChunk 288 0x7ffffffffffffe0418b667c27ffffffffffffb68bb3811558000000000000137ac13412a <|
  consChunk 288 0x7ffffffffffffea28fc5c933800000000000011f4cf92f93800000000000021ae0551fc1 <|
  consChunk 288 0x80000000000000c584f069117fffffffffffff5cfe76a7d280000000000000963342f4cc <|
  consChunk 288 0x7fffffffffffffa829b1a3d2800000000000006d0a2e908e7fffffffffffff8e91853e64 <|
  consChunk 288 0x800000000000005a3d00416f800000000000003b75245adb7fffffffffffffdaea6c8f14 <|
  consChunk 288 0x7fffffffffffffff4a50370d7fffffffffffffc777fbebc280000000000000093e301baa <|
  consChunk 288 0x800000000000000883785bd77fffffffffffffc605ccc7c980000000000000257c5898ec <|
  consChunk 288 0x8000000000000026bf0d83e1800000000000000dec6158d080000000000000205b0d4521 <|
  consChunk 288 0x80000000078eba5c42ec33fe80000000048d9aa48b23c1458000000000000009254de939 <|
  consChunk 288 0x8000000000bf7ea9acb7e28c800000000169d30fdecd6dc8800000000219643f6d752807 <|
  consChunk 288 0x80000000001476a7771092cb8000000000432b3ae7bdd78480000000009222512fd29428 <|
  consChunk 288 0x8000000000124add9277cf2880000000001b37158e41f8688000000000344174ffd747c1 <|
  consChunk 288 0x8000000000049ff1a9478c92800000000009f76cf17bbf3e800000000005023a06cbc73a <|
  consChunk 288 0x8000000000057cfe8a2b958580000000000092416716d1d4800000000008127b8c2048cf <|
  consChunk 288 0x800000000002cdc6d4e55c6b8000000000026cc0f2b3531a8000000000019785ab9430b1 <|
  consChunk 288 0x8000000000003cf848f7a1518000000000030850733bd0358000000000004aac1f9afef6 <|
  consChunk 288 0x80000000000000274f15b24e800000000000569e6399c3278000000000017cbf11ce4c97 <|
  0x80000000000140cbac44db5e800000000000bde829a9feb480000000000000004b083ebb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2853` pass. -/
theorem node2853_first : firstCheck 2853 node2853 = true := by
  cega

/-- The fields `13` to `24` of the node `2853` pass. -/
theorem node2853_second : fieldsCheck 13 12 2853 node2853 = true := by
  cega

/-- The stored value of the node `2854`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2854 : ℕ :=
  consChunk 288 0x7ffffffffffffdff9609b4387ffffffffffffb5b58dc3a18800000000000013a2af00e1d <|
  consChunk 288 0x7ffffffffffffe9e88cac7d08000000000000121cc36b2a580000000000002212e1a9cbe <|
  consChunk 288 0x80000000000000c794fbf3ef7fffffffffffff5aaf0c773580000000000000976583a8cc <|
  consChunk 288 0x7fffffffffffffa6838ab116800000000000006dd21138997fffffffffffff8d4df0abd6 <|
  consChunk 288 0x800000000000005b10f68cb8800000000000003c395dfb277fffffffffffffdac0f4b499 <|
  consChunk 288 0x7fffffffffffffff1d8d7bb47fffffffffffffc6b11bc9e58000000000000009b35b293b <|
  consChunk 288 0x80000000000000085ce032007fffffffffffffc57ebb10928000000000000025efd04f4d <|
  consChunk 288 0x8000000000000027147dc315800000000000000e47ec70608000000000000020c68e934a <|
  consChunk 288 0x8000000007a89f22d2e2b77e80000000049967eccc874fc880000000000000095b8fea3d <|
  consChunk 288 0x8000000000c2666bf936d0ab80000000016e7299e7f72a1e8000000002215910abcbc73a <|
  consChunk 288 0x800000000014b4fe542056888000000000443d5c2df37208800000000093f80f9309ecc3 <|
  consChunk 288 0x80000000001282606c9564b580000000001ba49ea8ab09ef800000000034e9d7d9f5a656 <|
  consChunk 288 0x800000000004b02df14ce32680000000000a25eb37b77bb280000000000517c92dc63627 <|
  consChunk 288 0x800000000005938d4a0fd9c680000000000096677bdf6010800000000008260e7d301010 <|
  consChunk 288 0x800000000002d36e5d3d6b57800000000002752ce678f5638000000000019ff7bcf8e2e3 <|
  consChunk 288 0x8000000000003f001e47ea4f80000000000315aa904da02d8000000000004c817e422b2e <|
  consChunk 288 0x800000000000002829d13e7c8000000000005940369e5eaa80000000000180007a9e9680 <|
  0x800000000001422d4fdabc22800000000000bfa744a319d080000000000000004b3c9e2c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2854` pass. -/
theorem node2854_first : firstCheck 2854 node2854 = true := by
  cega

/-- The fields `13` to `24` of the node `2854` pass. -/
theorem node2854_second : fieldsCheck 13 12 2854 node2854 = true := by
  cega

/-- The stored value of the node `2855`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2855 : ℕ :=
  consChunk 288 0x7ffffffffffffdfb1a93c26f7ffffffffffffb4de29adec8800000000000013c9e28275a <|
  consChunk 288 0x7ffffffffffffe9a7c0073a7800000000000012445fedaea8000000000000227869cd39e <|
  consChunk 288 0x80000000000000c9a58da3c17fffffffffffff58587d78fa80000000000000989351810f <|
  consChunk 288 0x7fffffffffffffa4d5a637b1800000000000006e963cadb77fffffffffffff8c09eb43ba <|
  consChunk 288 0x800000000000005be3ab5db9800000000000003cffb2d0367fffffffffffffda9a4c1fc8 <|
  consChunk 288 0x7ffffffffffffffeeec7ec037fffffffffffffc5e844c2d2800000000000000a2c18cf6a <|
  consChunk 288 0x800000000000000833a8c1317fffffffffffffc4f8da828a8000000000000026649555b6 <|
  consChunk 288 0x800000000000002769376619800000000000000ea657b6d68000000000000021331f1483 <|
  consChunk 288 0x8000000007c2e4ab8eb179d08000000004a55d2ea08884da800000000000000992ff7fb6 <|
  consChunk 288 0x8000000000c55aab3decadf48000000001732094171c8f598000000002297090dcc6e3c7 <|
  consChunk 288 0x800000000014f3e4445bb686800000000045540fdbcd1706800000000095d2fdbee22af9 <|
  consChunk 288 0x800000000012ba6b8bf47da180000000001c13ca033e92c580000000003593f45727eae7 <|
  consChunk 288 0x800000000004c0ac3d4c81a280000000000a553a795f9a3c8000000000052da1deff19c5 <|
  consChunk 288 0x800000000005aa758aa2b5768000000000009ab027fcb0dd80000000000839ae2686529d <|
  consChunk 288 0x800000000002d90f2bd2fd438000000000027db94f4a7dda800000000001a88e363cdf6e <|
  consChunk 288 0x800000000000411b4c3e7e36800000000003233deca70d9f8000000000004e6d69ae047a <|
  consChunk 288 0x800000000000002909fa21db8000000000005bf682aa18e08000000000018345628a66b0 <|
  0x80000000000143922f0096c5800000000000c16ca002c93880000000000000004b711a1d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2855` pass. -/
theorem node2855_first : firstCheck 2855 node2855 = true := by
  cega

/-- The fields `13` to `24` of the node `2855` pass. -/
theorem node2855_second : fieldsCheck 13 12 2855 node2855 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
