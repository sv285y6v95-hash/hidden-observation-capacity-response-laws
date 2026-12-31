# 论文原文与 Lean 证明逐项对照

核对基准为 [GitHub 的 9a33a24 版本](https://github.com/sv285y6v95-hash/hidden-observation-capacity-response-laws/tree/9a33a240dc2f76e21e14d94a15c3a3d0597b9e04)。以下是扩展前的清点。源文件链接指向本地保留的论文。只把正文及补充材料中明确写成 theorem、proposition、lemma 或 corollary 的条目列入，共 18 条，其中 6 条是 theorem。正文与补充材料同题的条目保留各自位置，因假设和量词可能不同。没有对这些条目按个数取平均，也没有把未编号的数学论断当作已证明。

## 第一篇

[正文](../three-paper-release-v1/papers/01-hidden-induced-observations/main.tex) · [补充材料](../three-paper-release-v1/papers/01-hidden-induced-observations/supplement.tex)

| 编号与原文行 | 陈述 | 已有证据 | 仍需证明或修正 |
|---|---|---|---|
| I.1 正文 123 | 直接见证编码 | Void.success_iff 证明无误报时的解码准则 | 字母表计数、随机选取最大见证、由对称性求单坐标边际 |
| **I.2 正文 143** | **最优样本曲线** | Void.factorial_to_void 证明给定阶乘矩收敛时的零遗漏极限，另有暴露、方向、距离等估计 | 从真实抽样过程导出阶乘矩，证明任意非平稳编码器的上界、无标号恢复和极限上下界吻合 |
| I.3 正文 201 | 平滑暴露稳定性 | PrecisionCheck.diagonal_exceeds 排除一般抽样器下的逐项翻转推断 | 正文逐项变化的翻转指标不同于补充材料的固定翻转。该反例不单独否定伯努利顶点模型的主定理 |
| I.S1 补充 53 | 字母表与条件上报概率 | 与 I.1 同一编码的条件版本 | 条件概率为 θ，无条件概率为 θ/2，须证明两者的关系 |
| I.S2 补充 85 | 共同背景 | Local.same_background，给定局部性条件 Avoid 的逐输出等式 | 具体图编码器应实例化该条件 |
| I.S3 补充 111 | 斜坡不等式 | Exposure.ramp_change 对正阈值和非负参数给出原不等式 | 本条代数结论已证 |
| I.S4 补充 122 | 固定翻转的稳定性 | Local.raw_stability 给出 8Lq，q 对应单坐标被抽样概率 | 从具体抽样机制导入局部性和载荷约束，截断时要重核 q |
| I.S5 补充 148 | 奇函数平方恒等式 | Orientation.odd_pair 是逐对恒等式，odd_square 是由此导出的上界 | 汇总到整式后需说明均匀分布的归一化 |
| I.S6 补充 236 | 模糊集合上的后验不变性 | Distance 有限变差、张量界、泊松亲和系数 | 模糊集合的联合构造、条件分布耦合、对坐标求和后的误差趋零 |

## 第二篇

[正文](../three-paper-release-v1/papers/02-response-laws/main.tex)

| 编号与原文行 | 陈述 | 已有证据 | 仍需证明或修正 |
|---|---|---|---|
| II.1 正文 82 | 支撑集递推 | 编码卷积、匹配数递推有部分对应 | 两个模型的真实支撑及代数独立活动度下的反向分组 |
| **II.2 正文 89** | **一般位置下的带权根树反演** | Weighted.identify 针对满足 Legal 的离散编码树 | 从实数响应推到编码的合法性、超越次数下界、最小实现唯一性、参数恢复。须区分最小实现与不限制大小的实现 |
| **II.3 正文 123** | **平方质量判据与参数恢复** | Channel.criterion 给出抽象双向命题，Channel.recover 另用可达性、全集可行和包含概率乘积假设 | 原文独立抽样没有明说同分布，边际恢复还要坐标乘积结构。SquareCheck.same_nested_law 是满支撑仍不能识别边际的反例。须从观测的联合原子质量导出可检验量 |
| II.4 正文 150 | 联通根图的重建 | Incidence 中的路径及局部边计算 | 图可行族满足假设，所有层间与同层边的完整反演、一般活动度的分离性 |

## 第三篇

[七坐标](../three-paper-release-v1/papers/03-deletion-decks/profile.tex) · [转移](../three-paper-release-v1/papers/03-deletion-decks/transport.tex) · [直接链](../three-paper-release-v1/papers/03-deletion-decks/rotor.tex) · [重复观测](../three-paper-release-v1/papers/03-deletion-decks/observations.tex)

| 编号与原文行 | 陈述 | 已有证据 | 仍需证明或修正 |
|---|---|---|---|
| **III.1 profile 35** | **七个删除深度的精确刻画** | Schedule.exact_cone、certificate、prefix_depth 证明排程可行性、区间计数、八种模块内成本最小和七个收缩量同时非零 | 从边表构造并证明二连通、度界、路宽；将实际多项式牌组与转移量相连；任意宿主和孤点修正；由多项式特化给出所有图对的必要性 |
| III.2 transport 23 | 共同传输 | Transport.common_bijection 对满足 System 的对象给出保持代价的共同对合 | 验证实际图上的半转、吸收、代价及命中集不变条件 |
| III.3 transport 84 | 复合 | Transfer.composition 和 square_moment 证明代数展开 | 把实际牌组的余项分为独立族、完成端点和奇偶分解的对应 |
| **III.4 rotor 22** | **任意 k 的 12k−1 直接链** | Direct、Bridges、Walk 给出有限计算和标量递推，strict_every_host 以非零整数参数为输入 | 所有 k 的实际图和所有宿主对应到该参数，低阶共同对合和第 k 阶牌组严格不同 |
| **III.5 observations 37** | **自适应询问的精确总变差与极小极大误差** | Parity、Trials、Walk 验证询问树消去、加权计数及局部步行表 | 从图导出精确隐藏事件和独立性；全部允许信息的上下界、批次组合、误差与最优性 |

判定原则是同时核对数学对象、前提、量词和结论。附加前提下的真命题单列。用 Lean 证明矛盾实例时，只否定该实例确实满足全部前提的版本。

## 扩展证明

上述表格保持为原发布版的审计记录。当前新增证明、原文需要调整的量词及严格反例按篇记录。

- [第二篇　带权根树反演与平方质量判据](SECOND.md)
- [第一篇　隐藏诱导观测的编码与极限](FIRST.md)

## 当前扩展与总审计

当前新增证明按篇记录在 [第一篇扩展](FIRST.md)、[第二篇扩展](SECOND.md) 和 [第三篇扩展](THIRD.md)。第三篇新增的 `Rotor.ParityTV` 已接入 `Rotor.lean` 与 `Audit.lean`，并通过有限图表重算、Lean 构建、命名公理审计和逐文件内核重放。

最新完整验证命令为 `python3 code/verify_lean.py --with-tables`。在固定环境中得到 98 个 Lean 源文件逐文件重放通过，206 个命名公理报告通过。该数字是形式化工程的审计结果，不等于三篇论文正文的 18 个原始条目已经全部覆盖。正文条目仍按上表逐项区分为已证、附加假设下已证和尚未完成。

随后加入的 `Rotor.ParityTVBounds` 还通过了单文件编译，并已接入总工程。它补上了查询预算单调性、批次幂单调性、零查询边界和满查询边界，仍保持未归一化的有限计数表述。

第一篇上界核心新增 `TreeLaw.Converse.FiniteConverse`，将常数测试和单位测试的有限逆不等式命名封装。

完整复现命令、最新文件计数和未完成边界集中记录在 [STATUS.md](STATUS.md)。
