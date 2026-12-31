# 第一篇的逐项核验

论文以有限顶点集上的 d 元子集为坐标，每个坐标只有 0、1 两个值。每次独立保留顶点，编码器看到保留下来的诱导子图。解码器只看到有限字母表里的符号。以下证明均在 `TreeLaw` 命名空间中。

## I.1、I.S1 与 I.2 的可达性

[主入口 Window.direct_window](code/trees/lean/TreeLaw/Capacity/Achievability.lean) 允许随索引变化的任意有限顶点集，其大小趋于无穷。假设固定 d ≥ 2，r ≥ d，正的 α，顶点保留率满足 np = α，且 Nθ − log m → c。对每个原图序列，显式编码器的成功率都趋于 exp(−exp(−c)/2)。在字母表下界下，每个足够大的实验的输出都可嵌入给定字母表。

1. [Alphabet](code/trees/lean/TreeLaw/Capacity/Alphabet.lean) 和 [Witness](code/trees/lean/TreeLaw/Capacity/Witness.lean) 给出字母表精确计数、最大见证存在性和并列时的均匀选择。[Encoder](code/trees/lean/TreeLaw/Capacity/Encoder.lean) 的 `Agree.local_encoder` 保证编码器只需要当前诱导子图。其 `Setting.direct` 及 [Direct](code/trees/lean/TreeLaw/Capacity/Direct.lean) 区分了无条件的 θ/2 和条件于该位活跃的 θ。
2. [Misses](code/trees/lean/TreeLaw/Capacity/Misses.lean) 的 `exact_success` 对固定原图和一次公开随机猜测给出零遗漏恒等式。多轮共用同一组例外标记，仅在给定该组标记后各轮独立。`all_probability` 给出任意 j 元集合全部活跃且遗漏的精确概率，`combinatorial_moment` 把它们相加成为二项矩。
3. [Overlap](code/trees/lean/TreeLaw/Capacity/Overlap.lean) 证明不同坐标同时可见的概率上界与整行求和上界。[UnionRate](code/trees/lean/TreeLaw/Capacity/UnionRate.lean) 和 [Influence](code/trees/lean/TreeLaw/Capacity/Influence.lean) 在 j 个指定坐标都活跃时，对一次试验至少命中其中一位的条件概率估计均值和翻转敏感度。
4. [BoundedDifferences](code/trees/lean/TreeLaw/Finite/BoundedDifferences.lean) 在均匀布尔立方体上逐位平均，证明指数矩界。[MissBounds](code/trees/lean/TreeLaw/Capacity/MissBounds.lean) 结合指数函数的切线下界，得到全体标记上平均的遗漏概率上下界。这个证明避免了把单轮平均直接取 N 次幂，也无需假定给定输出后遗漏的例外位仍独立公平。
5. [Scale](code/trees/lean/TreeLaw/Capacity/Scale.lean) 从掩码恰等于一条边的事件证明 θ 的下界。[Window](code/trees/lean/TreeLaw/Capacity/Window.lean) 从临界窗口本身推出误差趋于零。[Achievability](code/trees/lean/TreeLaw/Capacity/Achievability.lean) 由二项矩夹逼及 [Void](code/trees/lean/TreeLaw/Void.lean) 中的容斥截断得到极限。

## I.S5　奇函数平方恒等式

[Orientation.odd_square_identity](code/trees/lean/TreeLaw/Finite/Uniform.lean) 给出归一化后完全相等的式子，允许任意有限集合上的逐坐标置换。只需要对应函数在该置换下变号，无需坐标独立或函数有界。

## I.3、I.S2 至 I.S4　稳定性与反例

[Mask](code/trees/lean/TreeLaw/Converse/Mask.lean) 用实际的独立顶点抽样构造截断采样器，丢弃超过 K 个顶点的观测。截断后的每条边可见概率相同，记作 qCut，且 qCut ≤ q = pᵈ。载荷上界为 L = C(K,d)。[Channel](code/trees/lean/TreeLaw/Converse/Channel.lean) 只假设随机编码器在所见子图相同时给出相同的输出分布。由此导出共同背景、符号概率变化界、所有联合概率变化的总界和固定翻转的平滑稳定性，允许零概率符号。斜坡不等式由 [Exposure.ramp_change](code/trees/lean/TreeLaw/Exposure.lean) 证明。

**正文 I.3 有严格反例**　[Diagonal.counterexample](code/trees/lean/TreeLaw/Converse/Diagonal.lean) 的编码器只输出保留下来的子图里是否有边。取 64 个顶点、d = 2、p = 1/128、K = ⌈log 2016⌉、阈值 1/2，从空图出发。全零时单边的平滑暴露为 qCut min(1, 2qCut)。翻转这条边后暴露为 qCut。Lean 证明 qCut ≥ q/2 和 L ≤ 55。因此正文中随求和指标逐项翻转时，左侧至少为 2016 q/4 = 504 q，右侧至多为 440 q。这一反例满足正文的共同背景与变化界。补充材料 I.S4 先固定一个翻转坐标，再对所有坐标求和的写法已经证明。该反例不否定临界窗口结论。

## Finite converse packaging

`TreeLaw.Converse.FiniteConverse` adds two named corollaries to the finite upper core. `constant_test_bound` makes the stability term vanish for a constant test, and `unit_test_bound` records the unweighted bound. Both are kernel-checked finite inequalities. They do not supply the missing asymptotic converse for arbitrary encoders, because that would still require a formal encoder-to-channel construction and the relevant variation estimate.
