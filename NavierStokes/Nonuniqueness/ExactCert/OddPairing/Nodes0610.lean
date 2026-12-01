/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0598
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4880` to `4887` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4880` to `4887`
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

* `node4880` to `node4887`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4880_first`, `_second` to `node4887_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4880`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4880 : ℕ :=
  consChunk 288 0x7ffffffffffc7eb0ba090f127ffffffffff9e06dbfd687868000000000044be3e2d9e47d <|
  consChunk 288 0x7ffffffffffe89027760e0df8000000000023d5d782213bb8000000000024e7cef0db3ae <|
  consChunk 288 0x800000000000f3efc6d296517fffffffffff8ce3e5bc7dd2800000000001517f9137e046 <|
  consChunk 288 0x7fffffffffffc9cfc29dade7800000000000a030cdae28d07fffffffffff3e90b38c7983 <|
  consChunk 288 0x800000000000699c0f2480168000000000004b7e3b48feed7fffffffffff973a77881a64 <|
  consChunk 288 0x80000000000018336fd7dda07fffffffffffa6c5eb42a5657ffffffffffff6d35d844878 <|
  consChunk 288 0x8000000000000a274446bb047fffffffffffc4067f769a2880000000000033e5af2eeaea <|
  consChunk 288 0x8000000000002710142949268000000000000c3a6a81e35380000000000040ecc07619c5 <|
  consChunk 288 0x800000291a4e6daef5efbcc0800000103f3f0d3bf562334c7ffffffffffff9b6ca404061 <|
  consChunk 288 0x80000005bd36452d0e40cf3280000006e99b765cda30bef2800000111817707a3ba00cc4 <|
  consChunk 288 0x800000005bebadf417710a3680000001bc9199592c1a87d58000000351f7121e96e4a50e <|
  consChunk 288 0x80000000623292b1ade3740b80000000b08abb039b731f708000000155f3b52ba53d3c90 <|
  consChunk 288 0x80000000218612fda397c823800000003a165e9728a55c278000000028e3461eb530f628 <|
  consChunk 288 0x800000002ddea12e6ab8cf99800000000021f297a67bf6c380000000252ea133986ffaa3 <|
  consChunk 288 0x800000000cff4168e6aa115f8000000010951acec4193e3e80000000069dfa820bd327d7 <|
  consChunk 288 0x80000000007e55e0a75f38dc8000000013ee7b67f8629922800000000077b5a12f0bf211 <|
  consChunk 288 0x80000000000017b00d2456118000000000214ae572965bf6800000000acb06b535c5b217 <|
  0x80000000002826f325e04911800000000026ae1085ce4b1f80000000000000048f166cf0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4880` pass. -/
theorem node4880_first : firstCheck 4880 node4880 = true := by
  cega

/-- The fields `13` to `24` of the node `4880` pass. -/
theorem node4880_second : fieldsCheck 13 12 4880 node4880 = true := by
  cega

/-- The stored value of the node `4881`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4881 : ℕ :=
  consChunk 288 0x7ffffffffffc57b975d1ba4e7ffffffffff9a29d96365de78000000000047304d308edff <|
  consChunk 288 0x7ffffffffffe7829ee666fe1800000000002547cb2f66e2180000000000267529e167504 <|
  consChunk 288 0x800000000000fe8f1bf83da37fffffffffff8781e925a10d8000000000015e8735b60b86 <|
  consChunk 288 0x7fffffffffffc6e1014c20c6800000000000a62745b52ff37fffffffffff3662830e8fd8 <|
  consChunk 288 0x8000000000006d768a092a8f8000000000004ebfa95cef277fffffffffff92630e528780 <|
  consChunk 288 0x8000000000001983baa422fa7fffffffffffa2fc09e85d1f7ffffffffffff6596ac0fc7f <|
  consChunk 288 0x8000000000000ab4a49b6d1d7fffffffffffc16ff05864ac800000000000361af1b43641 <|
  consChunk 288 0x8000000000002908c953504e8000000000000cd744b47b72800000000000435efcf41a8d <|
  consChunk 288 0x8000002b158d6a15d94c33f080000010ffee3e2901961f587ffffffffffff9cc7e1c927c <|
  consChunk 288 0x8000000601f28f2e6c8cc320800000073798b972d4a7ece480000011d50a440ce052efac <|
  consChunk 288 0x8000000060498d9632f4c92280000001d1310b43af1af3138000000375be946da38933ba <|
  consChunk 288 0x800000006714486ca5148c2a80000000b82432042a8a47308000000164fea0f0deff0d40 <|
  consChunk 288 0x8000000022f9181b91805ac7800000003c550ac3b369e4d0800000002a7d5a162e7a040e <|
  consChunk 288 0x800000002ffcbd3548f22b2b800000000022fc84b0f1eee080000000270c69461b9ab28a <|
  consChunk 288 0x800000000d8d398e7ef2666780000000113a83ba6be8631a8000000006d75e9262e308c1 <|
  consChunk 288 0x800000000083cb2737d69a0b8000000014f9c77652ac760680000000007c74a12adbee22 <|
  consChunk 288 0x800000000000185de26ed22b8000000000225b721780eabc800000000b1b9be10a0e7f0d <|
  0x8000000000298121920aa1ae800000000027fc7533b84ab48000000000000004a4f4738d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4881` pass. -/
theorem node4881_first : firstCheck 4881 node4881 = true := by
  cega

/-- The fields `13` to `24` of the node `4881` pass. -/
theorem node4881_second : fieldsCheck 13 12 4881 node4881 = true := by
  cega

/-- The stored value of the node `4882`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4882 : ℕ :=
  consChunk 288 0x7ffffffffffc2ee86f6825817ffffffffff961861fd854e38000000000049c607d59086b <|
  consChunk 288 0x7ffffffffffe668824b52e238000000000026ccafca2f5e4800000000002815a7020bd51 <|
  consChunk 288 0x80000000000109b5634fcd6f7fffffffffff81d7ecda4a268000000000016c35e5f0624f <|
  consChunk 288 0x7fffffffffffc3cde5dd125e800000000000ac72e208ddba7fffffffffff2dd528cbbe6f <|
  consChunk 288 0x8000000000007183793526818000000000005229562599e57fffffffffff8d5656876636 <|
  consChunk 288 0x8000000000001ae5be91f2297fffffffffff9efeac05826c7ffffffffffff5da97c0e37a <|
  consChunk 288 0x8000000000000b4b31453a4c7fffffffffffbebed4b6ba3280000000000038695b63b8a4 <|
  consChunk 288 0x8000000000002b14d36f36068000000000000d76f4bad6c480000000000045f64c5e0201 <|
  consChunk 288 0x8000002d2683d5bded96ce5880000011cb455b44646d4cb07ffffffffffff9e0eb4e1852 <|
  consChunk 288 0x80000006495965584df6051b80000007883629b11755f7048000001297dddf36f86d26f0 <|
  consChunk 288 0x8000000064c9069cc7621f8180000001e6ab383ee4c82469800000039a8eda7ccf5073b1 <|
  consChunk 288 0x800000006c2f125f94de8a6780000000c0011ad52fa0ad29800000017481e7cfbb130d59 <|
  consChunk 288 0x800000002477080b5884871a800000003ea49a11a9eff4d9800000002c1b92e228e22d7a <|
  consChunk 288 0x80000000322bafa7289374d58000000000241bee04937fa28000000029025228f3ba5a2b <|
  consChunk 288 0x800000000e21ae7c7a30dbdf8000000011e4349e66e4877a800000000710d427bfc49c96 <|
  consChunk 288 0x80000000008987d0b3c6f80780000000160fdc96e697603e8000000000817016c8aabb81 <|
  consChunk 288 0x8000000000001911ceb9fb3e8000000000238cf45a492f35800000000b6d76a0b2d6508b <|
  0x80000000002adc446ee26c678000000000294c34449339718000000000000004baf3ef56

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4882` pass. -/
theorem node4882_first : firstCheck 4882 node4882 = true := by
  cega

/-- The fields `13` to `24` of the node `4882` pass. -/
theorem node4882_second : fieldsCheck 13 12 4882 node4882 = true := by
  cega

/-- The stored value of the node `4883`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4883 : ℕ :=
  consChunk 288 0x7ffffffffffc043e1b3d95587ffffffffff91d2185fffc2e800000000004c8004fa764d2 <|
  consChunk 288 0x7ffffffffffe541ddc9fb7698000000000028649c60094508000000000029c947108280d <|
  consChunk 288 0x80000000000115625c06ec0e7fffffffffff7be642d05ed68000000000017a8cd96eb814 <|
  consChunk 288 0x7fffffffffffc0976db33de1800000000000b314762a77147fffffffffff24e873dda1a7 <|
  consChunk 288 0x80000000000075c3ad3c596b80000000000055bb19f419dc7fffffffffff88147846bffb <|
  consChunk 288 0x8000000000001c590e94f5c77fffffffffff9acdfa046a537ffffffffffff556b22c261c <|
  consChunk 288 0x8000000000000beaf89cb77d7fffffffffffbbf2d7fef2928000000000003ad0bfdfb8d6 <|
  consChunk 288 0x8000000000002d33d8b02bde8000000000000e1984bc58f980000000000048b2e047cc37 <|
  consChunk 288 0x8000002f4cd566f3979a2b8880000012a14f4760a263458c7ffffffffffff9f3ec6f52d8 <|
  consChunk 288 0x80000006935a912d2a1159ac80000007db5bb0b25730f57e8000001360527a7a1daa8720 <|
  consChunk 288 0x80000000696832652e3e7e4380000001fcfc9677a6d7889280000003c05a98aa17b97ac9 <|
  consChunk 288 0x8000000071821977882330ec80000000c81f9f33b5750bd78000000184782de3e5a5691e <|
  consChunk 288 0x8000000025ff4e8f9dbb68378000000041047acd72d694d2800000002dbcc68994ef8be9 <|
  consChunk 288 0x80000000346a881e832852e980000000002551e5c5aec792800000002b1061311961178b <|
  consChunk 288 0x800000000ebcb80edc9ab77e800000001291e59e5b0df84180000000074a334b06d28f5b <|
  consChunk 288 0x80000000008f8e15735077848000000017304af67c0f880e800000000086a959f9becb30 <|
  consChunk 288 0x80000000000019cc023c84d0800000000024dc70f4078361800000000bc08343eb949d44 <|
  0x80000000002c37ee6983435280000000002a9cd0e731699a8000000000000004d112d466

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4883` pass. -/
theorem node4883_first : firstCheck 4883 node4883 = true := by
  cega

/-- The fields `13` to `24` of the node `4883` pass. -/
theorem node4883_second : fieldsCheck 13 12 4883 node4883 = true := by
  cega

/-- The stored value of the node `4884`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4884 : ℕ :=
  consChunk 288 0x7ffffffffffbd7bd5ac4d09f7ffffffffff8d56de2ba299c800000000004f5eb6e57a11b <|
  consChunk 288 0x7ffffffffffe40ece9bed030800000000002a0f90e120b67800000000002b8ff1a1f0f15 <|
  consChunk 288 0x8000000000012195147df5087fffffffffff75ada1c347f0800000000001898c7fd93b30 <|
  consChunk 288 0x7fffffffffffbd3ed7f12797800000000000ba0c706db16a7fffffffffff1b9cab22c925 <|
  consChunk 288 0x8000000000007a37bbbfaf8b800000000000597494a63d2a7fffffffffff829dd8b64f1d <|
  consChunk 288 0x8000000000001ddd261f6c4e7fffffffffff966a63da4c3a7ffffffffffff4cd83f04190 <|
  consChunk 288 0x8000000000000c94055613b07fffffffffffb90bbc71b1ab8000000000003d50cd33e90f <|
  consChunk 288 0x8000000000002f656b6ce5938000000000000ebefb5a6e4f8000000000004b94b3a6b764 <|
  consChunk 288 0x8000003188058be05a80368080000013820a463cb11ee18c7ffffffffffffa056303d052 <|
  consChunk 288 0x80000006dfe1a362b65d30d28000000830ec81d75fb6f234800000142e1d6ded561d087c <|
  consChunk 288 0x800000006e24e515aa7c7fba8000000214204f293f307bc080000003e712735a9c3a1a4e <|
  consChunk 288 0x80000000770c31623bbb7c1c80000000d07d7438c7827e488000000194db3783df926d3a <|
  consChunk 288 0x80000000279141b4dc78ba36800000004373fea80736c11a800000002f5fb68fc01c1ceb <|
  consChunk 288 0x8000000036b834ffa87df6198000000000269fa842565d66800000002d36793e0714a23b <|
  consChunk 288 0x800000000f5e6781936f192d80000000134345451b4bcd8680000000078352f996d6ed01 <|
  consChunk 288 0x800000000095e008110df9c680000000185a8d5845515acf80000000008c21efb5277b25 <|
  consChunk 288 0x8000000000001a8cac5bab268000000000264677ba48a81b800000000c14abd7dfbfb064 <|
  0x80000000002d93b55aba66fe80000000002bed6c91733e8a8000000000000004e74efc50

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4884` pass. -/
theorem node4884_first : firstCheck 4884 node4884 = true := by
  cega

/-- The fields `13` to `24` of the node `4884` pass. -/
theorem node4884_second : fieldsCheck 13 12 4884 node4884 = true := by
  cega

/-- The stored value of the node `4885`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4885 : ℕ :=
  consChunk 288 0x7ffffffffffba96baa487fb97ffffffffff88a6d92a618ad80000000000526267948377e <|
  consChunk 288 0x7ffffffffffe2cf843c746e4800000000002bcd744af2da7800000000002d697352b5321 <|
  consChunk 288 0x8000000000012e4bddd924dd7fffffffffff6f2f2c05cf02800000000001993470d0976a <|
  consChunk 288 0x7fffffffffffb9c5a860f385800000000000c15ad17da88b7fffffffffff11f2962ee1c7 <|
  consChunk 288 0x8000000000007edff9905e648000000000005d5529bce95f7fffffffffff7cf31e1f3abd <|
  consChunk 288 0x8000000000001f7168d04baf7fffffffffff91d4a5a0ddb27ffffffffffff43ed36b6034 <|
  consChunk 288 0x8000000000000d465e6289eb7fffffffffffb6095df450fa8000000000003fe9094ab0ed <|
  consChunk 288 0x80000000000031a9093ae9ae8000000000000f675a9246848000000000004e9b86e1680b <|
  consChunk 288 0x80000033d775c0112a4703e0800000146d67041b7d6a5df87ffffffffffffa153826711e <|
  consChunk 288 0x800000072ed5bde1c71f41328000000888c6e7173ce421208000001500e8c57cf53aa60c <|
  consChunk 288 0x8000000072fcab9885abc353800000022c102b21ac288334800000040ea4ea821e5bba49 <|
  consChunk 288 0x800000007ccbd3923dd1af7480000000d917d3b70ee9a0cc80000001a5a3dfaa57fb1255 <|
  consChunk 288 0x80000000292c2143fdf0ee1d8000000045f258ddba9c8c9a8000000031030ffd294eef7c <|
  consChunk 288 0x80000000391382a142a3961180000000002806a3f40f1a54800000002f7457e9cee5b1d3 <|
  consChunk 288 0x800000001006c680f43a00268000000013f7f84e978f0f748000000007bc0917dc6f4e93 <|
  consChunk 288 0x80000000009c7f860fd398cd80000000198e089e22755e24800000000091db8cebb7064d <|
  consChunk 288 0x8000000000001b53fb63f434800000000027c7318089d741800000000c69d7f51a6f536a <|
  0x80000000002eef30d4b0e4bb80000000002d3d92f0f7b9cc8000000000000004fdc69ed7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4885` pass. -/
theorem node4885_first : firstCheck 4885 node4885 = true := by
  cega

/-- The fields `13` to `24` of the node `4885` pass. -/
theorem node4885_second : fieldsCheck 13 12 4885 node4885 = true := by
  cega

/-- The stored value of the node `4886`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4886 : ℕ :=
  consChunk 288 0x7ffffffffffb79514f0a60d67ffffffffff83c2786f5fc4380000000000558b34f404637 <|
  consChunk 288 0x7ffffffffffe1844198fb6a0800000000002d9e12cb25294800000000002f557bf3fcae3 <|
  consChunk 288 0x8000000000013b843f4a87497fffffffffff686c76643d58800000000001a9835b58c553 <|
  consChunk 288 0x7fffffffffffb62daa5dfa5a800000000000c8ff238c45097fffffffffff07eb8685c22d <|
  consChunk 288 0x80000000000083bc7486b503800000000000615bfc870a297fffffffffff7715343fed86 <|
  consChunk 288 0x800000000000211522132c977fffffffffff8d0dcc3373f67ffffffffffff3aa63870c07 <|
  consChunk 288 0x8000000000000e0206e82ab87fffffffffffb2ebb527d6788000000000004298cf73bf7c <|
  consChunk 288 0x80000000000033fe19fd797180000000000010129ea3f8dd80000000000051c6dbe4eac0 <|
  consChunk 288 0x800000363a64075e7e191720800000156347a6f67457dd5c7ffffffffffffa235d1bd172 <|
  consChunk 288 0x80000007801964eafde6d94a80000008e2c4174ffdde099080000015d852e82be90d85c4 <|
  consChunk 288 0x8000000077ecca3e4385421d8000000244c481f7aff487638000000436fe4a5a3c2086ea <|
  consChunk 288 0x8000000082bf1af3d7ec5bb580000000e1eb7700c37b5a0880000001b6ca10af3e2936be <|
  consChunk 288 0x800000002acf164d9ad1e08180000000487e9cd8e45b16008000000032a56bd6a0f5f8f7 <|
  consChunk 288 0x800000003b7b1ac222347fab800000000029888160d680da8000000031c993041c2af7ab <|
  consChunk 288 0x8000000010b5d64deb8089208000000014af997e821e840f8000000007f42a7c849b1746 <|
  consChunk 288 0x8000000000a36e23cc8dba5f800000001aca0b7cccb6db54800000000097d81690fbcae5 <|
  consChunk 288 0x8000000000001c221c3d34028000000000295a6ec0d44d05800000000cbfec979b7f25e8 <|
  0x80000000003049cf125c3e2480000000002e8ccb4a7c15be800000000000000514caf3d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4886` pass. -/
theorem node4886_first : firstCheck 4886 node4886 = true := by
  cega

/-- The fields `13` to `24` of the node `4886` pass. -/
theorem node4886_second : fieldsCheck 13 12 4886 node4886 = true := by
  cega

/-- The stored value of the node `4887`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4887 : ℕ :=
  consChunk 288 0x7ffffffffffb47798508179b7ffffffffff7eaa797478aaf8000000000058d90d0a5c559 <|
  consChunk 288 0x7ffffffffffe02d5e4102a52800000000002f811be00b88e8000000000031539cb9a6fcb <|
  consChunk 288 0x800000000001493ae948b5f47fffffffffff61678eef0b44800000000001ba76f4ef4a92 <|
  consChunk 288 0x7fffffffffffb278f3a7bc1c800000000000d0f8715208797ffffffffffefd896119e02b <|
  consChunk 288 0x80000000000088cced1cf0e28000000000006587ec6af08d7fffffffffff710550d2f0e2 <|
  consChunk 288 0x80000000000022c784b67fe07fffffffffff881739b8de6e7ffffffffffff30ff3cd1970 <|
  consChunk 288 0x8000000000000ec6fe4b42bd7fffffffffffafb2dac8d2f1800000000000455f4dff966e <|
  consChunk 288 0x8000000000003663eedfe53a80000000000010c0bcf7fc3b8000000000005515f2555763 <|
  consChunk 288 0x80000038afe994ee199ba26880000016637eee378eecba287ffffffffffffa2fcbb92bef <|
  consChunk 288 0x80000007d38a590792495790800000093eb81789bb6234e480000016b3ee5621bd167660 <|
  consChunk 288 0x800000007cf23c24b28b31dd800000025e342c857754a291800000046008a22bd0c23832 <|
  consChunk 288 0x8000000088e3c08d5008f59480000000eaf4934d9230762a80000001c844bfd5cd1cd76c <|
  consChunk 288 0x800000002c7932d04d602fc7800000004b17bd613fa697108000000034455013032e738c <|
  consChunk 288 0x800000003ded845ca558aa8880000000002b272a78716d9e800000003435966fb01add87 <|
  consChunk 288 0x80000000116b8efa7ab88837800000001569b984327d0c2580000000082b8b1863940c28 <|
  consChunk 288 0x8000000000aaad1353d373d9800000001c0dce6565a56e0f80000000009e199ddb2843b5 <|
  consChunk 288 0x8000000000001cf73a19e0eb80000000002afbb67bedfbe7800000000d16cc0009d94f71 <|
  0x800000000031a310973f99d780000000002fda98aace8b4880000000000000052bea3303

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4887` pass. -/
theorem node4887_first : firstCheck 4887 node4887 = true := by
  cega

/-- The fields `13` to `24` of the node `4887` pass. -/
theorem node4887_second : fieldsCheck 13 12 4887 node4887 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
