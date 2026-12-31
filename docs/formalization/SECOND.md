# 第二篇的逐项核验

以下结论对应 [原稿](../three-paper-release-v1/papers/02-response-laws/main.tex) 的编号。Lean 的命名空间分别是 `TreeLaw.Generic` 和 `TreeLaw.Nested`。原稿和已发布代码保留原样。

## II.1 和 II.2　带权根树

[反演定理](code/trees/lean/TreeLaw/Generic/Inverse.lean)中的树由根和递归的孩子列表表示，每个非根节点带一个活动度和一个留存率。兄弟顺序用相邻交换消去，见 [Same 与 Reorder](code/trees/lean/TreeLaw/Generic/Recursive.lean)。匹配模型的活动度属于入边。独立集模型的活动度属于节点，根活动度也从数据恢复。`Root.generic` 要求非根活动度列表在有理数域上代数独立。根活动度只需为正，匹配模型中归一为 1。

1. [Masks](code/trees/lean/TreeLaw/Generic/Masks.lean)、[Partition](code/trees/lean/TreeLaw/Generic/Partition.lean)、[Response](code/trees/lean/TreeLaw/Generic/Response.lean) 给每个非根节点独立的一位掩码。每个匹配或独立集候选也用一位表示。合法性逐边或逐节点判断，允许删除节点下方的其他连通分量仍然参与配分函数求和。`partition_read` 逐掩码证明配分函数之比，`sampled_law` 证明整个原子分布与递推相同。
2. [Forest](code/trees/lean/TreeLaw/Generic/Forest.lean) 的 `at_cons` 与 `mem_support` 证明正质量支撑的正向递推，包括相同数值的质量合并。[Specialize](code/trees/lean/TreeLaw/Generic/Specialize.lean) 和 [Projection](code/trees/lean/TreeLaw/Generic/Projection.lean) 通过分母非零的有理表达式证明两种置零操作保持数值等式。置零只用于证明，解码器不需要补充观测。
3. [Grouping](code/trees/lean/TreeLaw/Generic/Grouping.lean) 的 `recover_group` 与 `recover_rest` 证明由一个不可分原子恢复单分支信号集和其余森林的支撑。所有不可分原子都能作为某个分支的代表，见 `expose`。比较两个候选的对应分支后，[Prices](code/trees/lean/TreeLaw/Generic/Prices.lean) 用极值找活动度，用缺席总质量找留存率，再从单分支质量中恢复子树分布。
4. [Rank](code/trees/lean/TreeLaw/Generic/Rank.lean) 的 `generated_field` 证明归一后的响应支撑和非根活动度生成同一个实数子域。`smallest` 用代数拟阵的秩比较节点数，等号时推出竞争树的活动度代数独立。
5. `Root.minimal_support` 证明任意正权竞争树不可能更小，等大时活动度和树形唯一。`Root.minimal_law` 还确定全部留存率。`Root.weighted_inverse` 和 `Root.generic_support` 在两棵树都满足代数独立时无需给定大小。

**必须保留的限定**　[Collision](code/trees/lean/TreeLaw/Generic/Collision.lean) 的 `larger_competitor` 对两种模型都证明存在代数独立的三节点根星形树与一个四节点根路径，具有相同的精确分布。`path_law` 给出对任意两种不同正活动度及任意两个严格在零与一之间的留存率均成立的构造。故原稿首句如果读作在所有大小、含非一般位置的树中唯一，就是假命题。最小实现与一般位置类中的唯一性都成立。这里只把代数独立作为明确的充分条件，不把原稿关于每个有界阶数仅需排除有限个代数集的说明计为已证明。

## II.3　平方质量判据

[Joint](code/trees/lean/TreeLaw/Joint.lean) 直接用可观测联合表定义顺序、上集质量、覆盖、列及比率。即使标签空间无限，逐个联合原子相等也推出任何事件的质量相等。[Antimatroid](code/trees/lean/TreeLaw/Antimatroid.lean) 从空集、并闭、可删性出发构造可行核心。路径分离表示到某个元素的极小可行路径与任意真可行子集响应不同。

| 结论 | 前提 | Lean 声明 |
|---|---|---|
| 判据等价于所有可行集响应互异 | 两次独立同分布的满支撑掩码，路径分离 | Antimatroid.square_law |
| 恢复顺序、覆盖与带标签的全部可行集 | 逐元素恢复还需每个元素至少属于一个可行集 | Antimatroid.support_order、support_cover、reconstruct |
| 恢复全部留存率并比较任意两个候选系统 | 另加每个坐标独立，留存率严格在零与一之间 | Antimatroid.decoder、identify |
| 不限制同一掩码内的相关性时，观测表恰好确定可行核心的分布 | 给定系统且响应互异，两张独立同分布掩码 | Channel.information |
| 该类掩码下，元素的边际留存率可辨识当且仅当其单点集可行 | 固定系统且响应互异 | Antimatroid.marginal_iff |
| 两次抽样各自为乘积掩码且独立，平方检验通过当且仅当两组留存率相同 | 所有元素均可出现且响应互异 | Channel.square_iff_rates |

[独立坐标的乘积求和](code/trees/lean/TreeLaw/Bernoulli.lean) · [可观测的列](code/trees/lean/TreeLaw/Names.lean) · [实际反演](code/trees/lean/TreeLaw/Identification.lean) · [边际可辨识性](code/trees/lean/TreeLaw/MaskInformation.lean) · [不同分布的抽样](code/trees/lean/TreeLaw/UnequalMasks.lean)

[三个反例](code/trees/lean/TreeLaw/SquareBoundary.lean)限定了结论的范围。即便标签互异，单元素留存率分别为 1/2 和 1/3 时也不满足平方检验。允许坐标相关时，两元链上可让第二个元素留存率相差 1/2 而观测表不变。最后，空底集和仅含一个永远不可行元素的系统也可能产生同一张表。原稿的备注提到独立同分布，定理前的模型定义只写了独立，正文需统一。原稿中的菱形连通证明由直接比较列的证明代替。

## II.4　有根图应用

本节单独核对。上面的有限集合反演尚不能独自推出任意连通根图的加权邻接关系。
