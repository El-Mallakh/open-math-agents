# principia

Lean 4 と Mathlib で閉じた主張の束である。証明は一本残らず機械が検査したものだけを入れてある。

## 入っているもの

| 名前空間 | 本 | 主題 |
|---|---:|---|
| `Principia.APFree` | 64 | エルデシュ問題 #169（3-AP / 4-AP を含まない集合の逆数和） |
| `Principia.Collatz` | 7 | コラッツ写像（臨界の乗数・測度・階段の高さ・枝の生死・禁止語） |
| `Principia.DistinctCircumradii` | 100 | エルデシュ問題 #827（外接半径が相異なる 4 点・n₄ = 7） |
| `Principia.UnitDistance` | 42 | 単位距離グラフの候補類の非実現（n = 10, 11, 16） |
| `Principia.HadwigerNelson` | 1 | 独立数を抑えた単位距離グラフの下界（証人と族） |

合計 214 本。入口の `Principia.lean` は全モジュールを `import` するだけのファイルである。
モジュール名は `Principia.<主題>.<モジュール>`、宣言の名前空間は `<主題>.<中身>`（例 `APFree.BellmanLower`・
`UnitDistance.Order11`・`DistinctCircumradii`）。**定理名は一つも変えていない。**

## 環境

- Lean 4 `leanprover/lean4:v4.33.1`（`lean-toolchain`）
- Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`（タグ `v4.33.1`）。依存は `lake-manifest.json` で固定
- `sorry` 0・`native_decide` 不使用

## 検査の方法

```
lake exe cache get              # Mathlib のビルド済みキャッシュ
LEAN_NUM_THREADS=1 lake build Principia
```

**一本ずつ建てること。**証明の中に kernel へ大きな計算を閉じ込めるものがあり、
一本で最大 11.8 GiB（`Principia.UnitDistance.Order11`）を使う。
lake の既定は CPU の数だけ同時に建てるので、`LEAN_NUM_THREADS=1` で絞る。**RAM は 16 GB を見込む。**
全 215 本の合計は 22814 秒（約 6.3 時間。RAM 15 GiB・4 コアの機体で一本ずつ、`nice -n 19`）。
いちばん長い一本は `Principia.DistinctCircumradii.Unrealizable.Radical10` の 699 秒である。

一本だけ建て直すときは、そのモジュールを名指しする。

```
LEAN_NUM_THREADS=1 lake build Principia.APFree.RecordStatement
```

## 公理

各モジュールの末尾に、そのモジュールが宣言した主な定理の `#print axioms` が置いてある。
建てると依拠する公理がそのまま出力される。`[propext, Classical.choice, Quot.sound]` は
Lean / Mathlib の標準三公理である。

- `axioms-principia.txt` に、全モジュールの出力を依存の順に並べてある
- 全行が標準三公理の**部分集合**である（公理を一つも使わない定理は `does not depend on any axioms` と出る）
- `sorryAx`（未証明の穴）は 0 件、`Lean.ofReduceBool`（`native_decide`）は 0 件

## 機械が保証しないこと

機械検査が保証するのは「書いてある命題からその結論が出ること」だけである。
命題が意図した内容を書けているか、その主張が世の中で新しいかについて、機械は何も言わない。
各モジュールの冒頭のコメントに、**何を Lean の中に入れ、何を外に置いたか**を書いてある
（候補の列挙・同型判定・浮動小数の計算などは Lean の外である）。

## ファイルと sha256

| ファイル | sha256 |
|---|---|
| `Principia.lean` | `127f1b337dd1a7fce597c6ad5fe21936005f7191652e5ee4452ab8d5a78ca8ef` |
| `Principia/APFree/BellmanLower.lean` | `2b5f61b20507f3d5ef57bc7b1ac7a1f50217deebab1e531193425e6ec394c736` |
| `Principia/APFree/BellmanLowerLead.lean` | `a0c5bafc59e7ca8ab6750242f1a32e72d5b657847d90dbe8ee098cbedda08dda` |
| `Principia/APFree/BellmanLowerMid.lean` | `de08b5d982ab7b2283b3261068e942c0c68ed75d3c72beb91af5ba12a38fd358` |
| `Principia/APFree/BellmanLowerRest.lean` | `2e372f4f851bafd6be13c9ade6ab430eb08f2920951dd18c5cdf0fe257310d05` |
| `Principia/APFree/BellmanPolicy.lean` | `ac6b4ee2914f9a32ee4b749dcd34d33da8d8642b7dafe6acdca49c2e5b835faf` |
| `Principia/APFree/BellmanRecord.lean` | `fe5f5d73e395eace545310c9eb8ab999e460482b88a2e2c778a0906daa1a4ae1` |
| `Principia/APFree/BlockBounds.lean` | `4369e67ffeffb4de1e80c2cd961391da757a9de6b5417e4edb7b61d44f4a125b` |
| `Principia/APFree/BlockBoundsBudgetLead.lean` | `36338e2982ead43598c14775c56d7184b2ddf3429847a46803a4d6074ed1c4cb` |
| `Principia/APFree/BlockBoundsBudgetRest.lean` | `8d980ae9d14b7f78677e6d1b2cdbe4e861a6ad904c5108d65155d7c67c66b4da` |
| `Principia/APFree/BlockBoundsBudgetTotal.lean` | `21baf5b51a6867aab6d146fbcc4a358fc953634097b1a128b83c1f6aa22b29f4` |
| `Principia/APFree/BlockBoundsDigitCount.lean` | `37a776947d1f6ab7e2dc560ae48a01264fc6314ebcf3f255a981e08122927a89` |
| `Principia/APFree/BlockBoundsHead.lean` | `f9f3f60e744b4b80f1c4e16622427f52f8eb165573ceccdd3e911844b3c1cf54` |
| `Principia/APFree/BlockBoundsHeadLower.lean` | `73056c65d3967f02aa0d1851e4809ea5495b0d96b7c498c362c663b27c2308f4` |
| `Principia/APFree/BlockBoundsHeadUpper.lean` | `7fc2c6e7c16a4baa3595a4caf8e3d04f8686d354073487b1a3250fa3a85b32d6` |
| `Principia/APFree/BlockBoundsMixedDepth.lean` | `02bf75fe7980262a5185e437439e2a9272b9a45aa685bd3b572cce6128b25513` |
| `Principia/APFree/BlockBoundsMixedDepthLead.lean` | `0d09223db904b47147bc1a1e43420fef23c4224b1004ee527e57594f09e7351b` |
| `Principia/APFree/BlockBoundsMixedDepthRest.lean` | `b9e1f32c9be09474b3700872f5583ca213d31b6258fce3d38355f60ab285a5be` |
| `Principia/APFree/BlockBoundsMixedDepthTotal.lean` | `23ccf5973cf1e696e6da6e5f97024773956239cbbf1edffe135489c89cfdb23e` |
| `Principia/APFree/BlockBoundsStagesLead.lean` | `b935193e3c25d2a569c50d99c1564497797c919b3345d279f6e65fca2595e37f` |
| `Principia/APFree/BlockBoundsStagesMid.lean` | `467460915aa10b36bdc5df9ac49a1cea9a12ab1564c79fb2add650f99b5b8e50` |
| `Principia/APFree/BlockBoundsStagesRest.lean` | `a65b7fadeba8c4b6e5f06b03017f18302d0f45b1bae1212daac2af53c3dd1877` |
| `Principia/APFree/BlockBoundsTotalDepthTwo.lean` | `137c4ee33f7c874b1f7d117113c16a8f91db6fb5810b51c7b55be89414614265` |
| `Principia/APFree/BlockBoundsWindows100.lean` | `793149d73fe7d4452734c880bddc952f25dc81f50084e8f7781346a015eff162` |
| `Principia/APFree/BlockBoundsWindows20.lean` | `35cffc0c0253ccb4a248b509f67afdafb4b63c78220bd0965c98d47d114742c8` |
| `Principia/APFree/BlockBoundsWindows50.lean` | `2281c61fd72bbeec4e820d082055c993dd4c4332d65e043adb711b57e74f59a2` |
| `Principia/APFree/ChainRecord.lean` | `71e0d0e4902dddd9d2999d175be30110023c2767e19668b443e6b85ad8c907fd` |
| `Principia/APFree/ChainRecordCore.lean` | `0499cdf421b235051b8ee5ee1a3e76e6766f50cb39baa6b0979a7626f166f20c` |
| `Principia/APFree/FourTermBlockCount.lean` | `f8078293ac4d327d7bbbeb2541f44f71c70cbef341a7f4e029e055e965f85023` |
| `Principia/APFree/FourTermChain.lean` | `6d5698882362156662efed17d3774b56275a4a9d3887552a4f0e28de4f2d4353` |
| `Principia/APFree/FourTermHead.lean` | `8a8350275e9962057885f534c2213e0e2fb2538e9c5a8bc191541ed420d21ac9` |
| `Principia/APFree/FourTermHeadLead.lean` | `37d51a4a13832a9e6d52d7f6607b134bd0538bd99081324be73b5d91916e5423` |
| `Principia/APFree/FourTermHeadMid.lean` | `7215a239aaf08942a1acf1158283cc343089271218857da17767f65fbfa88aee` |
| `Principia/APFree/FourTermHeadRest.lean` | `2901bfe631f7732699859b55127f25f5e847ef69105ca55b010f0c1bdfd33941` |
| `Principia/APFree/FourTermHeadUnion.lean` | `c6079984ae3d4d122be52455410a3626da4add8f3aec0cf3b74f5bffada07aab` |
| `Principia/APFree/FourTermKempner.lean` | `80976c7ad0637fa974b7772ec2b01453cbb636b5d3c5df8cc3cc1ddfbf9a6ce3` |
| `Principia/APFree/FourTermLower.lean` | `289257dd9e1e5a6655de4e25c7e84d72d541bbdc43b6a220486d8812be021307` |
| `Principia/APFree/FourTermRecord.lean` | `30e8f7441afccdf6f71e69a4e93b95d9d16aa186e89245eb93ce77d944e4fded` |
| `Principia/APFree/FourTermStages.lean` | `9caff01d0da19a983c5a8b9e8a5ea57dcddafe8a4358c34cfb7b5d775583742d` |
| `Principia/APFree/FourTermTailStagesFourToSix.lean` | `b30fadb2ebcbd61bae9f64f27292f6d8c4e6cc804b36c561b56098024aeb0570` |
| `Principia/APFree/FourTermTailStagesOneToThree.lean` | `2232b143e39591023849f7a64ff0fb5f4ccbd82705631814bb6b96e93befea2d` |
| `Principia/APFree/FourTermTailStagesSevenToSixteen.lean` | `12b8d52d9822a6b46c4bc551f9470aab97b359e9cdf44c5223df7c3672536088` |
| `Principia/APFree/FourTermTailStagesToThirtyEight.lean` | `5073083a77f6ca23c01408d4857e7079ab7591e185d2fd7edd747e5ff7270ba0` |
| `Principia/APFree/FourTermTailStagesToTwentyEight.lean` | `4702d64481b0f70b7df3c67cbd8cd8f931767fcd3dad9079abc41146cb4fb36b` |
| `Principia/APFree/LabelledUnion.lean` | `e9c63cd95fcf967e200cd57680d08d6e4faf33521d1aea372679af1152fb57f5` |
| `Principia/APFree/LeafUpperBound.lean` | `6cd4580d97b109222f094f42daeb6855ed1d6a9d9a9bca1461038cf1efe162ef` |
| `Principia/APFree/Nesting.lean` | `f35888c242c4e00f6d6a862146f850c2a45c710c76b11f080a871ff44e3c8971` |
| `Principia/APFree/NonAveraging.lean` | `9d4446b60ae7e440d650e8f7b7878053f3b0d9d836ba560c702b11feb41f532c` |
| `Principia/APFree/PolicyLookahead2.lean` | `ed1b526f44b6e08f3e599cacf6b15b3c9dac1f5aa6c4d5622c3b7fc432b7705d` |
| `Principia/APFree/PolicyLookahead3.lean` | `17a390762b87bcbcb27406cd02bf7af10c7e461c9ad6b2ead2d9a50994f021b7` |
| `Principia/APFree/PolicyPrime26.lean` | `fa4e48532676b85004b4da5e5facd088b1c3fe4102fdbddbfea484b7c3c07204` |
| `Principia/APFree/PolicyRollout.lean` | `4c628729b7acf41ddcc93b296ca27be3675f34d3a2cfc1b9aaa3f3dade2f25e9` |
| `Principia/APFree/RecordStatement.lean` | `3e2e6cc1cadd7f99cac455324dfff1c07ace9fcc773102fb7ba829627fd2a7df` |
| `Principia/APFree/StepBlocks.lean` | `de23893437f4fb3ed4667032af7d24ef57b7b1bff49ab2444c9f3369bf921cf4` |
| `Principia/APFree/StepsMaxElement.lean` | `2a4b3e92ed8f632209fe9ca148bce67d1aa66fc4bcf545a60b038b2652707478` |
| `Principia/APFree/StepsRegroupedLower.lean` | `024ed71e244e47d1719b67e6d0e1531a552fce5db363e7825d69477a00c745a4` |
| `Principia/APFree/StepsRegroupedRecord.lean` | `5a757a1130964e40bfd6b8e382496e60b49f35e84847694ce21b5335b72c59a6` |
| `Principia/APFree/StepsRegroupedWindows.lean` | `d928ca40000827f6c2b02d3892db06803abbeb08a039bb504730fff79a36345d` |
| `Principia/APFree/StepsSeparated.lean` | `829046765b225a40a615685d6842de23355965fb95da4c775003f339c8dc384d` |
| `Principia/APFree/StepsWindows.lean` | `413ab8e4860225b60dbe1128388c7068333d579b020fa49870b4a2564e538b66` |
| `Principia/APFree/SzekeresHead.lean` | `e77737a8bb94a68a17bb86cb0206c5d4e0b3646f4087b901853fc5384f7cd76f` |
| `Principia/APFree/WindowSeparation.lean` | `c083066abfcbef1a3ea82bfecaad911b00a7f75c2bc44ecefb3a86f266880614` |
| `Principia/APFree/WindowSeparationM3.lean` | `f1c39e9147a30015b448a8f3808871df0c3f4e6100e1ee6875f24c4eb2fd158f` |
| `Principia/APFree/WindowSeparationM45.lean` | `1a42094592c1908d50c2aa5ea4d6a85051fb30f35132adaea5523f6a96ed69ae` |
| `Principia/APFree/WindowsDisjoint.lean` | `0d5e5a676b8180d167a5d2f327ad414182c75dccab5134cde1751e1ddda2cbd3` |
| `Principia/Collatz/BranchSurvival.lean` | `5dad06353fbf68ebe6e64721f9b96a62da1361e9140368a92166aecee34fef7d` |
| `Principia/Collatz/CriticalMultiplier.lean` | `29ab983798290525e1b2b6973004d2cd76cb837b559046957a215b06bff80346` |
| `Principia/Collatz/ForbiddenWord.lean` | `31e30e386e3ca36a082024361d232dc8a7e60dd83e4f91a7fd30c9ee76151af2` |
| `Principia/Collatz/HeadChildren.lean` | `d8af4003043dad5037ad3156b4afb2456091addd7f51a7d17a6ba44291984150` |
| `Principia/Collatz/LadderHeight.lean` | `1848bd1ae26f21be3ee750f2462f47d518b97f1cd0e40e3c6e9e0be83fdf59c0` |
| `Principia/Collatz/LambdaMeasure.lean` | `7a512527e0feefcb2a322bab581e61902cc4dc39a60959d19e572e3038958581` |
| `Principia/Collatz/SubtractionSteps.lean` | `96b9c49370f8ef285ddc645b12d4f9c679613c4870948edc06c30eb53f2e6315` |
| `Principia/DistinctCircumradii/Basic.lean` | `b316bf2e47c8115a81f42f4cef6745018992cb8ad3e208ca36bcf850c16c1db2` |
| `Principia/DistinctCircumradii/Census/Statement.lean` | `102244ddc8468b1556ba90dedb303f34e6ed11fe4324fbfebe371cffc2f88745` |
| `Principia/DistinctCircumradii/Census/Tree301.lean` | `505db1a7b835f57b39c3aee91a1259f285bac7521f7d702e889c68e8d0767848` |
| `Principia/DistinctCircumradii/Census/Tree302.lean` | `8fa9e12492335d7d90e7c8bb0104bde927165e500a2d547375f00f62b3e117b2` |
| `Principia/DistinctCircumradii/Census/Tree303.lean` | `fb6b323a66146e395a21a4caa55a6ea3adf673f798d251835987d45a38f1751b` |
| `Principia/DistinctCircumradii/Census/Tree304.lean` | `63fe29932705c62f8fb6f18916823c0e9e8083841f7d9f3a4d3f98b8846819b3` |
| `Principia/DistinctCircumradii/Census/Tree305.lean` | `3cfe87ae89d6d13b054c87a2664d328e36f20a313e9346df3270d49eb139ed59` |
| `Principia/DistinctCircumradii/Census/Tree306.lean` | `7ac4918c4595fb09b3d6cf1919335a5f4b1a26defc5b8c86aaeb9adcfbd78a13` |
| `Principia/DistinctCircumradii/Census/Tree307.lean` | `53bcdf91797b5466d0419db0592db441f023fd4f4f1786b961b1ac3cd7abb3e5` |
| `Principia/DistinctCircumradii/Census/Tree308.lean` | `96c41565cdd0d76cf10e83795f64a7c2a237d11def06071616071638890aff6b` |
| `Principia/DistinctCircumradii/Census/Tree309.lean` | `f63275b8de8a746b4c16891aa138b41e0de0c3496aa075c7fa5dd7f062a75e38` |
| `Principia/DistinctCircumradii/Census/Tree310.lean` | `6c87ff499af25512114a1e558a1589ed5bfb8a85e5de420735baa943ba491d2a` |
| `Principia/DistinctCircumradii/Census/Tree311.lean` | `171cbfc2ab994add1ae9f519d0cf9b044f2a5d8f7ec979e81899048c014b16a1` |
| `Principia/DistinctCircumradii/Census/Tree312.lean` | `6b75408b7bea98de071ce884441e25170fe16871975858302c7a81bed3af938c` |
| `Principia/DistinctCircumradii/Census/Tree313.lean` | `52338c28f60b8007e958efce9e54efcceb7a569f6ee879d8a5e3e719ca25c413` |
| `Principia/DistinctCircumradii/Census/Tree314.lean` | `8d713780a862db8f42c949fe1510d087d57f9dd749ba873d5829dd788a156e48` |
| `Principia/DistinctCircumradii/Census/Tree315.lean` | `7d00cc771017a40592d04e0f1a2c81d35d9642169d9d821f1885af34a4643ff5` |
| `Principia/DistinctCircumradii/Census/Tree316.lean` | `baa469cc07a1728a378294cd261e567aa3bb2a1c5e0c7281b14b94ea9bec22f8` |
| `Principia/DistinctCircumradii/Census/Tree317.lean` | `2821e192226cffadaceafe9b6d87b88845165b559875eeddf588ab5be2c8b8a9` |
| `Principia/DistinctCircumradii/Census/Tree318.lean` | `c0ae1f0a8f1d01fc587f5cc15f0ae51bd13a8965762353800d8ec5fae94461a2` |
| `Principia/DistinctCircumradii/Census/Tree319.lean` | `7e7a25ee81415874fbf3155576a38ee290500504ef7d43213d94c4057757a591` |
| `Principia/DistinctCircumradii/Census/Tree320.lean` | `958463b2cce1843dfb11f85abc15bbc90f62f88e32fd26b2767a3c52f5840d47` |
| `Principia/DistinctCircumradii/Census/Tree321.lean` | `1f45d0d838669adee61fdec71972b4346244afbcd7a5cfa66f64fb739028ca44` |
| `Principia/DistinctCircumradii/Census/Tree322.lean` | `0089e2df8fa81bf1487f68a246131158e765d56211e8239dd71f81d719e4c786` |
| `Principia/DistinctCircumradii/Census/Tree323.lean` | `fcaf9cc6c39e8efe3a8bf83f5df5748775f8d35d53acdce5391139b26aa0b1e8` |
| `Principia/DistinctCircumradii/Census/Tree324.lean` | `2b116a96cb4a2c15b5b573a2a1162b40f8f86276ab74a3fc3034f4e280d48e6a` |
| `Principia/DistinctCircumradii/Census/Tree325.lean` | `bdfbc058ed4136064351a6312dd63db4cb90185abedd9ab923996b4f90317cd7` |
| `Principia/DistinctCircumradii/Census/Tree326.lean` | `28fdc82859556a43a68d6b0e51bb8569ed46909a82289ebe8c57ca38673f75d9` |
| `Principia/DistinctCircumradii/Census/Tree327.lean` | `93f0d890578119224ccb4ed9dce8d86b4b27b98b415286d9efc771261027c3a3` |
| `Principia/DistinctCircumradii/Census/Tree328.lean` | `e420cedafb9d093b06fb3cc18f4eb41fc8493505226c6f0898bb06e170b933ce` |
| `Principia/DistinctCircumradii/Census/Tree329.lean` | `50da7ee40e26f557a5b2d68bbb0215496a56c77f393ea4a6dead20264baf0e6d` |
| `Principia/DistinctCircumradii/Census/Tree330.lean` | `252e0cf10a2b5b9eb7a0e77f6c986b2d234f25dd116abdd9b81c43797e17da64` |
| `Principia/DistinctCircumradii/Census/Tree331.lean` | `d1e6d676aab1d48d8d589c236940903a09cc1ab726227a7ab8b992e48770660e` |
| `Principia/DistinctCircumradii/Census/Tree332.lean` | `b72f22b0528dc46509d95c9f834d279901ddeea19b5b3198b399e56b5da5706b` |
| `Principia/DistinctCircumradii/Census/Tree333.lean` | `ded7e0843f49eab375f0889ae20b01b73d4659c95f37a1bec5adb82c3abc5691` |
| `Principia/DistinctCircumradii/Census/Tree334.lean` | `ff50869455d56a6674984e95af91c55ebe448161e3a6ff89345b3ae5e65937aa` |
| `Principia/DistinctCircumradii/Census/Tree335.lean` | `fac31709f8ce2c07fbe4577f4147737b26dcf51d3dbfbc4caabbcda7db677fbf` |
| `Principia/DistinctCircumradii/Census/Tree336.lean` | `80e8033fdc10ed08826e0e744175981fcea0305b28964cdc2bf504cc223a3ea3` |
| `Principia/DistinctCircumradii/Census/Tree337.lean` | `54ff86d74d71815811aa3490d235c6fd3f96d091ee23160738cc0206c9589426` |
| `Principia/DistinctCircumradii/Census/Tree338.lean` | `ee02ebb08112afaf9625801c4aa12f9e30484aea4044ae7d5381b1493a641d13` |
| `Principia/DistinctCircumradii/Census/Tree339.lean` | `1e839bb9dcb51342d87199fa5f58d81b3e089b906f31dd390503b87f9658fcb2` |
| `Principia/DistinctCircumradii/Census/Tree340.lean` | `039890242388d495efea6ed9db6054ac42247cb6a20d75064efe51b5cd5e22e2` |
| `Principia/DistinctCircumradii/Census/Tree341.lean` | `c95325b2b3f24c71b990f331abcc8d5e06bb352c567ae84453dc57a0ac92b808` |
| `Principia/DistinctCircumradii/Census/Tree342.lean` | `6c6922fff001658cb96c90522bf3ef56f667769462d793349cbcb1c2b66862cc` |
| `Principia/DistinctCircumradii/Census/Tree343.lean` | `ff94b8052c615964883268e4912058db90e87e3ea7aad04b23aac950aebc6aa8` |
| `Principia/DistinctCircumradii/Census/Tree344.lean` | `0586133478b76e24f9b446bb3081d999f17b0dd4722f19dc040cc3a8ad4ddb42` |
| `Principia/DistinctCircumradii/Census/Tree345.lean` | `ecd5339d1ef234c8e3d006faad9423bc0d2307259b9fa63f758a3d0afb27ed8e` |
| `Principia/DistinctCircumradii/Census/Tree346.lean` | `05be674b9f74a5a3d9125ffec2d9d29d8d00b00da5b8d0ceb197e1e4560fdea0` |
| `Principia/DistinctCircumradii/Census/Tree347.lean` | `1ba615c89bd15192bc3bd1292eb2a546239dda9993412c3ed2a6f28312b67ec2` |
| `Principia/DistinctCircumradii/Census/Tree348.lean` | `5cf4b777d3dc6536f2661ae2b1a9adb6621aefd812359f630bcea79e6d61a05c` |
| `Principia/DistinctCircumradii/Census/Tree349.lean` | `316dd68ad72f2c41b733eeef865a07226f5473d213a53abffa3fc136fab91e92` |
| `Principia/DistinctCircumradii/Census/Tree350.lean` | `6a8221c2f48513d1a7aeff4bf900354dfa24c9976895f50a8fa72fc3de46b169` |
| `Principia/DistinctCircumradii/Census/Tree351.lean` | `9260f01ef11b03f54b3752b5bb9e0704a123e5ce8c21fe2de835783741058de9` |
| `Principia/DistinctCircumradii/Census/Tree352.lean` | `4c75aa106a29daaa20bed7089e03754924a8824967fa84cceca92260f0ec9929` |
| `Principia/DistinctCircumradii/Census/Tree353.lean` | `63e7b9726b8df2873e0c535be813134c935c53fedf0eb0d97965e724adb58a58` |
| `Principia/DistinctCircumradii/Census/Tree354.lean` | `df358bac5fd5c3844cec0212adc7250114e852683940db43d0954f66c5428960` |
| `Principia/DistinctCircumradii/Census/Tree355.lean` | `df20b9255dabd71e58b33928fbcc40e30885320b5875966b3ea9e98458e7571c` |
| `Principia/DistinctCircumradii/Census/Tree356.lean` | `c7f9e4fd49c381ed515ddb4b42993d0d836d14cd1f333d4dc09f14902d5275f2` |
| `Principia/DistinctCircumradii/Census/Tree357.lean` | `7b5686c300671cd33344fb8fdf2b4792d7f713b85d12313b5b4b3a641c591c29` |
| `Principia/DistinctCircumradii/Census/Tree358.lean` | `b9c276307a709ac13c3d88ce6a04dac0c7bf088ffaf4d5eafecc34ef8218c895` |
| `Principia/DistinctCircumradii/Census/Tree359.lean` | `f6b6d31b4b03ccada5fd69170ec43ce9a2695a636bc3bef4c6266efead39bfa8` |
| `Principia/DistinctCircumradii/Census/Tree360.lean` | `3674b946c10c2648cf18cb25bc144e0e909d83f6ba0db4d1edea42fed03fd22b` |
| `Principia/DistinctCircumradii/Census/Tree361.lean` | `eb09154a2d044253890b58c540f0213de695b59f636bf34a6031906dec67f47a` |
| `Principia/DistinctCircumradii/Census/Tree362.lean` | `6703e7f76578c169520f9b72b72fa1605c65e1924e4f01f2d787e88e52a506d8` |
| `Principia/DistinctCircumradii/Census/Tree363.lean` | `9329a45e259d92441a48185c049d4af8bc8f3b2e41b0efda2e6454a577cfb77c` |
| `Principia/DistinctCircumradii/Census/Tree364.lean` | `16ce42dd2e9b25458e7461754314b09220fd55e2350cbf5a4059a6a07a2511b7` |
| `Principia/DistinctCircumradii/Census/Tree365.lean` | `4ae8e44c07cf85f19f47f3e847cbbf98caae66ed7de5b3d54cf80839fd301a17` |
| `Principia/DistinctCircumradii/Census/Tree366.lean` | `bbee596b43f776117c1021128f3fd6861fe5959d0f7acdb24333a2c49288a2ea` |
| `Principia/DistinctCircumradii/Census/Tree367.lean` | `0e4d27ade3d3e3bfc7a481f6e53740999b3a21eced4256f98cdadc23e6dde86e` |
| `Principia/DistinctCircumradii/Census/Tree368.lean` | `7118555a58c9b1e648231d6530fe1a667154c9295cfa0a8cd1138ac7eed2869d` |
| `Principia/DistinctCircumradii/Census/Tree369.lean` | `ad77057ddab537de022b45c8e982168d4c4edf010f430b83aa0583ad255d3059` |
| `Principia/DistinctCircumradii/Census/Tree370.lean` | `3d56788e80cdf562a65902614672c52d300604766fb9684dfe0054dad16d0f6e` |
| `Principia/DistinctCircumradii/Census/Tree371.lean` | `e02c4bc82191c00f832d8e87c8fc7a378cb9f10c1f37a5f232938732475c2162` |
| `Principia/DistinctCircumradii/Census/Tree372.lean` | `35695ef0d611bc85a93944727b61992145d97e7edbfaa141c7aa325e2a4e0550` |
| `Principia/DistinctCircumradii/Census/Tree373.lean` | `18847e014e2c2e2284cc6e27057f68d2fa09c9197e8556a76caf34ca08e57f93` |
| `Principia/DistinctCircumradii/Final.lean` | `3c46b017e9bd708f9d9531c4e5639fee75781c4564efaafcae8af5ab2cd3b5f9` |
| `Principia/DistinctCircumradii/SevenPoints.lean` | `302fa1836289d4d65c911802bdcf6cee10ff65add7aa0173ad4ccd7b87f04c9d` |
| `Principia/DistinctCircumradii/SixPoints.lean` | `4ad18c7f833cf1e5f569c2b6e2dca9a84e731ba8c18858d88bb1fbec6a2c0566` |
| `Principia/DistinctCircumradii/Unrealizable/Branches10.lean` | `50f453de1a732515ae587f982cb00563eaa8d59a0fd36de8447e0ddd64cec6fb` |
| `Principia/DistinctCircumradii/Unrealizable/Branches11.lean` | `403522457790692454f9580da720279bab3e9992fda47336f7db38ecbb1efd12` |
| `Principia/DistinctCircumradii/Unrealizable/Branches12.lean` | `b6d145476bb2c988bcc30cc8d133ab26d2dac33a3063128dd1a116836cc30425` |
| `Principia/DistinctCircumradii/Unrealizable/Branches13.lean` | `72b5138223d45fb92fb08936f38d4bec348686f28a0093406fbaa33d9efaac35` |
| `Principia/DistinctCircumradii/Unrealizable/Core.lean` | `14c5e555b09d8c936422b62cbde706d6909bba88dc3ce6e0d5a48071ae3db02c` |
| `Principia/DistinctCircumradii/Unrealizable/Orientation1.lean` | `6bf0f137088f91d2cd16be52f81c8f14a095a6409160e4a50eb764508ab36f72` |
| `Principia/DistinctCircumradii/Unrealizable/Orientation2.lean` | `3c06e036e6251fac9a76461249cf6a5e07b5a23ab0884e242b027758856a7636` |
| `Principia/DistinctCircumradii/Unrealizable/Orientation3.lean` | `13b34f887d6f846a8732e38c914f4fa232bbbd4971d51460cbdec09b62272b12` |
| `Principia/DistinctCircumradii/Unrealizable/Orientation4.lean` | `50f4799b9aa4a005d3bb28e1a63aee8d4a31858e30ad3a8c5e6bc671f600beaf` |
| `Principia/DistinctCircumradii/Unrealizable/Orientation5.lean` | `0e67208152598b916ff54f235b8d76debf7198c4d507ab6885f5b4c2757157bf` |
| `Principia/DistinctCircumradii/Unrealizable/Orientation6.lean` | `894a933820cdf2c5845c46ae6d088e6dcc3d32a4efa732a1b19cdca1b83dd04f` |
| `Principia/DistinctCircumradii/Unrealizable/Orientation7.lean` | `220fdd5ff004c2a7a3b14b05ed012be7ae1a91486e37aa2e5a7cd7a4a9d377ac` |
| `Principia/DistinctCircumradii/Unrealizable/Radical10.lean` | `e7e5fdc0b3b7b8f0bf96abd23c830cd0d7196eeee4cb2a50a691787b25bbb8cf` |
| `Principia/DistinctCircumradii/Unrealizable/Radical11.lean` | `7e337fc67cef4cadf0a9c7cbe84cc787b2a0efab769560cacbee2acd95ef648e` |
| `Principia/DistinctCircumradii/Unrealizable/Radical12.lean` | `1470653dd952948d82312dfd884507cabe112a0c533bd61ce3d80e88d5f649af` |
| `Principia/DistinctCircumradii/Unrealizable/Radical2.lean` | `356204571bc1caa443a906e923b96ba803ffd75f5b26825771997388a8b88a20` |
| `Principia/DistinctCircumradii/Unrealizable/Radical3.lean` | `1db228de5bf9de6dbfa950d4af699e32f05359f2ea97db4e03fe5012a39294e2` |
| `Principia/DistinctCircumradii/Unrealizable/Radical4.lean` | `273e49fadc6ee740774740976e9a6ca502bf0689045522bfa27dbd878cbc2501` |
| `Principia/DistinctCircumradii/Unrealizable/Radical5.lean` | `8e22139924ed717298a1d522b99703e0e6e735015ec5383ebdebb9c95054b32c` |
| `Principia/DistinctCircumradii/Unrealizable/Radical6.lean` | `23266dd8be3a538eb2d54db8883e45d1b4c5e253819825e843d1704de9046a09` |
| `Principia/DistinctCircumradii/Unrealizable/Radical7.lean` | `812b3a2a0391240a6cc599cadb21149fcf426a38d32a663afd526297d7a68899` |
| `Principia/DistinctCircumradii/Unrealizable/Radical8.lean` | `77cbac96a6c1d9d92a66574791f8f2500467828519fbce06f4d6b1c92ae20945` |
| `Principia/HadwigerNelson/LowerBound.lean` | `8852bc37e056bf6463b394768126ab991e220dd0f058da2d9383158f46893370` |
| `Principia/UnitDistance/Order10Calibration.lean` | `ec46c4318d27d68660c916113d289c2627e87cc1334393a957bb21819df6cbf7` |
| `Principia/UnitDistance/Order10Cert00.lean` | `335330bccc4572d27c60048f03a9a2f312e49c3c9a7be66c0ff484949a16c83d` |
| `Principia/UnitDistance/Order10Cert01.lean` | `b996c90373a6ed992e3ef608d8edfd4fefd3dc8dc9b11d925b70e60941edec16` |
| `Principia/UnitDistance/Order10Cert02.lean` | `7de1fb41f5fc8b474a4c950fadcec8fb129e1f2a86bb675f1bd8ab4e79efd462` |
| `Principia/UnitDistance/Order10Cert03.lean` | `27fee767e7df1a13f484d0f6fb16e767a0f5df5b5986e42d979ad1d938fd8a3f` |
| `Principia/UnitDistance/Order10Cert04.lean` | `9815805bb5408192bdf05527623e4631a4ddb8dc3a1afbe0e724a1c223eb5f31` |
| `Principia/UnitDistance/Order10Cert05.lean` | `2c10a9c7f37b0cb6afc137eda3f9c1141828f779a85216d19fd6003e1408321c` |
| `Principia/UnitDistance/Order10Cert06.lean` | `a80065cf9872c8396b5803247a5709ea80f15da4effb5900499acad27ae0af14` |
| `Principia/UnitDistance/Order10Cert07.lean` | `c33579ae3c0b08e75eeba8bee32cedf3d1639cd03ac28ceff9cb42f5eef5204b` |
| `Principia/UnitDistance/Order10Cert08.lean` | `59d8eb55dbe3cbeeff1c1044dbca9bf272143d33856b337bf6ea9488ba7f9414` |
| `Principia/UnitDistance/Order10Cert09.lean` | `f18b18ae723d9646d2d7d2c5b3fe867f9d76b87557dfe66378d380917d8b3116` |
| `Principia/UnitDistance/Order10CertExtra00.lean` | `bb9d659e8dfa1ddaa684d2cf65edd8619e48e0f337db22a24bdb6a61b28f2c61` |
| `Principia/UnitDistance/Order10CertExtra01.lean` | `d21e7b82db0a65befd9489a5e3e909162359097925e299a9d0a2db0c71f36469` |
| `Principia/UnitDistance/Order10CertExtra02.lean` | `2e4a46efcd15d2dccd81c04a5b07017b19ee57dd18b78afc6d4aed024c890bc8` |
| `Principia/UnitDistance/Order10CertExtra03.lean` | `66efaa8917e8415189d452915eadd7846b4a68cac9dc4c2abfa6ad5e0ea167bf` |
| `Principia/UnitDistance/Order10CertExtra04.lean` | `6553baa2ac96bc0ab4bd74644ee313f1218f3b6e7ec494d6f6fbd05a1d8c2f1a` |
| `Principia/UnitDistance/Order10Core.lean` | `ab06d589899a07f6b8de9711fd6a3572caa92ffb13d8d3f42a3e3bb10b56e252` |
| `Principia/UnitDistance/Order10Main.lean` | `6b11c47786a2ba26eabf6da927e907a37f9b2034b1aa2130b4f55bb296831572` |
| `Principia/UnitDistance/Order10MainExtra.lean` | `d99b1c413c0ab04da1e5f03fa981792317c5c4d4fad4934043691e89210b9172` |
| `Principia/UnitDistance/Order11.lean` | `e0bc870307af96609b4491483dc5a4977eb0f4625db7b4ff934d1480235d3868` |
| `Principia/UnitDistance/Order16Calibration.lean` | `9263fae986a2598ee5d09a5e152baeebbb2fa21f7772ba3d5d2eb13a1fefd04c` |
| `Principia/UnitDistance/Order16Cert00.lean` | `bd7483efe6fbf4870ab57c578a54e4a12ccab4eed50c805a4d49cf243e9c6189` |
| `Principia/UnitDistance/Order16Cert01.lean` | `e03fe050e316550c537fe189f7e6cdbc89743aad5ac7024b46cd7fb496c3a68d` |
| `Principia/UnitDistance/Order16Cert02.lean` | `0cb300b10c3a5eff99d56c9ea616b0e86d219d7ce26591106392c5f7040be885` |
| `Principia/UnitDistance/Order16Cert03.lean` | `5dfc4c1b3f4ef15bb28564f43eab0898452726aa81c281a6a0fc5fdb2be2d803` |
| `Principia/UnitDistance/Order16Cert04.lean` | `182dc1bd28e2c0b2586577c2a77711dcd55725107ffd2a791cd39fafbdaae865` |
| `Principia/UnitDistance/Order16Cert05.lean` | `d364999c01214fe0d95fce557551d0d330b8d36669fde59b69586d4df2161ecf` |
| `Principia/UnitDistance/Order16Cert06.lean` | `2817e291d99f79e9161a422077f43ea58f216c6109a2dd335bc51a0252a264d0` |
| `Principia/UnitDistance/Order16Cert07.lean` | `fba98d1ffd0061d2052e7cb5ccc1c74c3e697d02d79daa2dcb999e435ab85d2b` |
| `Principia/UnitDistance/Order16Cert08.lean` | `7f4338e6bed69204eecdc0572bd6424082e5bf554b75609d9af0f028638515b3` |
| `Principia/UnitDistance/Order16Cert09.lean` | `2f113dda271eb3d2f1b14a367e9f7b6889cb6064b725ec194a4e44e0a1e849da` |
| `Principia/UnitDistance/Order16Cert10.lean` | `51e68f1b3773c361b49aaae896b70a5be6e2cfe5b09c7fc9b987f43fb0d5c898` |
| `Principia/UnitDistance/Order16Cert11.lean` | `f8b3d1a2c2114a4ac2182a13b2a692ed691a2c18cf366c6ce95164712c68b980` |
| `Principia/UnitDistance/Order16Cert12.lean` | `4612f95d535581e5b0bd305be6e5a08b3bbcd9645f424bd4322fb3728ba46df3` |
| `Principia/UnitDistance/Order16Cert13.lean` | `641b934601ca69f7cfe71a1d377fcd0bb6c78560adf2229c8f9555ede99d3b29` |
| `Principia/UnitDistance/Order16Cert14.lean` | `9511763ade04d96ab4ddd0e30e6c981f6751c7b157c186841e4605f3629b5f11` |
| `Principia/UnitDistance/Order16Cert15.lean` | `5576639cb603951d7f5493b676ab12b3ee7e48ac9a54c42afff12eac2277abc6` |
| `Principia/UnitDistance/Order16Core.lean` | `0939cba78e5e4e38e1c5b352a58673ab3da980b1b86b4dab82246a9a0bb5e877` |
| `Principia/UnitDistance/Order16Lemmas.lean` | `3fce0c6683c31555f48fb5411f512af3801bd587cb41e7aad9fc6e81e71dc655` |
| `Principia/UnitDistance/Order16Main.lean` | `4a17d9a299e235e1920d2662ed197d9e902678f12a3ae621e964c58ea626069b` |
| `Principia/UnitDistance/Order16Parallelogram.lean` | `f5e70a24826cb94b45ddf4ebeed0bbbf760d8fcb7355502d5e4f0e4821c16a78` |
| `Principia/UnitDistance/Order16Relabel.lean` | `4f10f00ec7d4210922a08aaed7db0910814db1daed101a77302906158aa900f2` |
| `axioms-principia.txt` | `2bdf83e02e552d96287e3809e3ee4fe1c6fcd935e59a7e31c9f91e3f7cd12751` |
| `lake-manifest.json` | `13f4a6e5214181a95de7b85b383850a417723ff9a1fd9adbdd46ae69248a6eeb` |
| `lakefile.lean` | `bbd2d115625f69de79b6ebb321980649fc4e62f76809e158cc923c14c237568d` |
| `lean-toolchain` | `3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71` |

