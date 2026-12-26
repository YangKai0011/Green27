# Green27 整合稿逐项复核表

复核对象为 [整合稿 TeX](../RANDOM%20REPAIR%20TREES%20AND%20THE%20LEAST%20SIZE%20OF%20A%20SET%20WITH%20NO%20UNIQUE%20SUMS.tex)，按整合稿的独立编号顺序排列。行号对应固定版本的 TeX 源稿。

“原式”表示所列 Lean 定理表达相应的结论。“定量版”用明确上界或充分大阈值表达渐近陈述。“有限化”把手稿中的充分大条件或分解条件展开为可检验的有限不等式和数据。“分项”表示同一命题的数项结论由多条定理共同承担。这些分类来自人工对照。Lean 逐一检查下列声明存在、属于本项目、类型为定理及其公理依赖。带 `TARGET` 标记的 14 项还进行了类型定义等价检查。不能从文件名和声明个数推断文字与形式化命题完全相同。

| 节号 | TeX 行号 | 内容 | 形式化方式与复核要点 |
|---|---:|---|---|
| 1.1 | 111 | 素域最小值双边界 | **原式**。由新归约和第 8 节得到绝对常数下界，合并第 9 节上界。另以展开的最小值定义检查所有奇素数。 |
| 1.2 | 147 | 重复和与任意阶增长 | **原式**。子集量词在所有正整数 h 之前。逐点伙伴条件下取全体。R 为差值重数的任意合格上界。 |
| 2.3 | 324 | 小列表同时逼近 | **定量版**。列表与两类标记分别分箱，精度参数先固定。允许任意正的辅助常数，取其最大值即可共用一个上界。 |
| 2.4 | 369 | 短路径吸收 | **定量版**。在被触及的非根顶点中选取闭邻域互不相交的极大族。至少一半被吸收，所有根保留，路径长度不超过二。 |
| 2.5 | 383 | 双侧抽样 | **定量版**。先取富行组成 S。无频繁符号支点时，样本总量不超过 2(s+M)/√s，至少 c₁c₂s/4 行命中。使用贪心双计数。 |
| 2.6 | 417 | 普通块收缩 | **定量版**。用有序对总数的下界。无序对假设足以给出此下界。至多标记 4M/√s 个点，吸收比例至少 min(c/8,c²/32)，保留池中所有停放根。 |
| 2.7 | 444 | 完成引理及偏移量变式 | **有限化**。用代表元集合 R 表示普通块，误差半径取 n⁻²⁰⁰。普通偏移量可以有显式表示，也可以在增强测试下统一受控。参数由固定误差预算选取。 |
| 3.1 | 536 | 小字母表的双项表示 | **原式**。直接检查 Proposition31，前提显式包含无唯一和及两类精细误差。 |
| 3.2 | 557 | 八次出现关系的分拆 | **定量版**。先消去异号同标签对，其余子块内同标签同号。统一新增至多 8n^0.4998 个标记，两个高度乘上绝对常数，邻域大小至多 n^0.023。 |
| 3.3 | 658 | 交叉配对和高点覆盖 | **有限化**。分拆给出交叉的类对。距大于二时得到图边。用高点覆盖的有限计数不等式处理另一部分。 |
| 3.4 | 699 | 高点 H* 的统一界 | **有限化**。把分拆误差与标签替换后的误差分开核算。加强四个输出位置的估计，允许图表测试误差 9τ，仍推出至多 100τ。 |
| 4.1 | 825 | 从部分表示扩张 | **原式**。检查 Extension41 以及充分大情形的数值预算，保留字母表指数 0.50002 和普通块数上界。 |
| 5.1 | 912 | 等式表归约 | **原式**。证明输出重数、交叉和轻关联上界、严格矩形条件以及块数与标记高度。用代表元映射的纤维给出分区。 |
| 6.2 | 1151 | 随机修复树 | **原式**。核对例外根、好树概率、条件交叠矩及带误差相位计数。符号、系数和抽样规则在整个解族中固定。 |
| 6.3 | 1228 | 好根 | **定量版**。存活质量至少 3/4，分别控制局部图和碰撞损失，得到同一阈值下的好树质量至少 1/2。 |
| 7.1 | 1310 | 带权交叠矩 | **定量版**。先控制未归一化带权量，再除以好树质量。保留固定测试集的大小及所有图的稀疏条件。 |
| 8.1 | 1505 | 通用矩形判据 | **原式**。对任意有限顶点、行集和参数范围，给出定向、三步扩散和三步矩阵的系数 1。复核文件另以逐行计数展开条件。 |
| 8.2 | 1581 | 好根的同时逼近 | **原式**。任意附加精细标记与归约标记分别处理。例外数 O(m^(1−β/4))，在其余根上得到任意固定精度。 |
| 9 | 1627 | 二进制前缀构造上界 | **直接构造**。覆盖所有奇素数，包含 p=3。该节是定理 1.1 上界的证明，没有单独的定理编号。 |
| 10.1 | 1696 | 精细覆盖 | **原式**。验证整数关系商群秩、实解空间维数、挠群大小和按任意 h 细分的分区。 |
| 10.2 | 1779 | 有符号和集及高阶整化 | **分项**。一般群用有限有理圆字符正交性替代可测分区，另证素域的乘子数及非零乘子给出的 Freiman 同构。 |
| 10.3 | 1843 | 稀疏违规下的计数 | **原式**。行违规集合可随解变化。保留实际带符号算子的行平方和参数和任意分离尺度，并处理多项式尺度。 |
| 11.1 | 1932 | 剪枝与定向 | **分项**。按实际保留的等式集合验证重数及频率界，并分别检查最小度、无缺行、扩散和维数。大 O 常数不要求最优。 |
| 11.2 | 1998 | 差值重数尾部 | **原式**。删除含高重数对侧差的等式，保留平方和阈值 δn²/4。 |
| 11.3 | 2029 | Freiman 群与解离集 | **分项**。同一子集上的秩、挠部分、有限域映射计数及大素数精确等式、解离集大小。 |
| 11.4 | 2059 | 近似保和映射 | **原式**。坏伙伴按存在被破坏的另一表示来计数。模数至少为二，不限素数。 |
| 11.5 | 2095 | 平衡子集 | **分项**。极小非空平衡子集用最高层论证。差生成子群受挠部分控制，并得到有限群最小素因子结论。 |
| 11.6 | 2119 | 随阶数增长的整化 | **分项**。同一个子集实现整化，处理向下取整指数阶和逐点中点假设。 |
| 12.1 | 2144 | 分层抛物线 | **分项**。分别验证精确差值重数、重复伙伴数、同层和唯一性、差额、投影二项式下界和秩下界。 |
| 12.2 | 2205 | 对数障碍 | **定量版**。任意固定 0<b<1 与比例 θ，取整参数下给出可比常数、渐近伙伴比例和对数下界。 |
| 12.3 | 2235 | 整数和素域反例 | **原式**。验证随机提升的共同选择、无进位编码、整数和超过阈值的每个素域，以及任意大带符号和集反例。 |

## 定义和注记

| 编号 | 对应定义或检查 |
|---|---|
| 2.1 | `FineBounds` 和 `Marks.contains`。四个正常数允许取最大值，见 `Review.common_allowance`。高度用自然数表示，取实数上界的下整不改变可取的整数向量。 |
| 2.2 | `Rows.Simultaneous`。精度和附加误差预算在测试之前确定，常数在具体素数、表与列表之前选取。 |
| 6.1 | `System.Spreading` 中六项为列和、单项、全局边、双向局部度、双向局部边和固定步数扩散。 |
| 7.2 | 两项代价的解释。二次项见 `System.perturb`，观测质量见 `Observe.env_total`，对数上界由 `Alignment.envelope` 给出。 |

## 声明索引

下列每个名称都在 [审计源码](../formal/WholeReview.lean) 的条目清单中。完整类型保存在 [审计输出](../formal/whole_check/WholeReview.build)。第 9 节列在编号条目之外。

### 1.1  素域最小值双边界

- `Green27.Repair.Rectangle.Exact.prime_field`
- `Green27.Repair.Rectangle.Exact.lower`
- `Green27.Closure.explicit_upper`
- `Green27.Closure.elementary`

### 1.2  重复和与任意阶增长

- `Green27.Repair.Selected.repeated_growth`
- `Green27.Repair.Selected.joint`

### 2.3  小列表同时逼近

- `Green27.Repair.Rectangle.short_lists`

### 2.4  短路径吸收

- `Green27.Repair.Rectangle.Blocks.absorption`

### 2.5  双侧抽样

- `Green27.Repair.Rectangle.Sampling.two_sided`

### 2.6  普通块收缩

- `Green27.Repair.Rectangle.Blocks.contraction`
- `Green27.Repair.Rectangle.Blocks.row_choice`

### 2.7  完成引理及偏移量变式

- `Green27.Repair.Rectangle.Completion.completion`
- `Green27.Repair.Rectangle.Completion.at_scale`
- `Green27.Sparse.Regime.State.finish`

### 3.1  小字母表的双项表示

- `Green27.Sparse.proposition31`
- `Green27.Sparse.alphabet_large`

### 3.2  八次出现关系的分拆

- `Green27.Repair.Rectangle.Pieces.eight`
- `Green27.Repair.Rectangle.Pieces.cut`

### 3.3  交叉配对和高点覆盖

- `Green27.Sparse.Chart.crossing_classes`
- `Green27.Sparse.Graph.high_cover`
- `Green27.Repair.Rectangle.Paper.cover`

### 3.4  高点 H* 的统一界

- `Green27.Sparse.Chart.sharp_high_phase_bound`
- `Green27.Repair.Rectangle.Paper.incident`

### 4.1  从部分表示扩张

- `Green27.Sparse.extension41`
- `Green27.Sparse.extension_large`

### 5.1  等式表归约

- `Green27.Repair.Rectangle.Exact.reduction`
- `Green27.Repair.Rectangle.Exact.output_two`
- `Green27.Repair.Rectangle.Exact.data`
- `Green27.Sparse.Tab.Strict.residual`

### 6.2  随机修复树

- `Green27.Repair.repair_tree`
- `Green27.Repair.System.all_roots`

### 6.3  好根

- `Green27.Repair.root_estimate`
- `Green27.Repair.System.good_mass`
- `Green27.Repair.mass_proof`

### 7.1  带权交叠矩

- `Green27.Repair.System.weighted_overlap`
- `Green27.Repair.System.weighted_bound`

### 8.1  通用矩形判据

- `Green27.Repair.Rectangle.criterion`
- `Green27.Repair.Rectangle.Rows.triple`
- `Green27.Repair.Rectangle.Rows.signs_valid`
- `Green27.Repair.Rectangle.Rows.records_count`
- `Green27.Repair.Rectangle.Rows.missing_count`

### 8.2  好根的同时逼近

- `Green27.Repair.Rectangle.at_table`
- `Green27.Repair.Rectangle.simultaneous`
- `Green27.Repair.Rectangle.Exact.testing`

### 9  二进制前缀构造上界

- `Green27.all_odd_prime_binary_construction`
- `Green27.Closure.upper_closed`

### 10.1  精细覆盖

- `Green27.Repair.Universal.fine_theorem`
- `Green27.Repair.Universal.rank_eq`
- `Green27.Repair.Universal.torsion_order`
- `Green27.Repair.Geometry.fine_cover`

### 10.2  有符号和集及高阶整化

- `Green27.Repair.Duality.signed_sumsets`
- `Green27.Repair.Duality.prime_rectification`

### 10.3  稀疏违规下的计数

- `Green27.Repair.Robust.robust_packing`
- `Green27.Repair.Robust.power_packing`
- `Green27.Repair.Robust.D_spread`

### 11.1  剪枝与定向

- `Green27.Repair.Selected.prune`
- `Green27.Repair.Selected.successors`
- `Green27.Repair.Selected.Frame.spread`
- `Green27.Repair.Selected.Frame.rank`
- `Green27.Repair.Selected.Table.On.bounded_of_freq`

### 11.2  差值重数尾部

- `Green27.Repair.Selected.difference_tail`

### 11.3  Freiman 群与解离集

- `Green27.Repair.Selected.joint`
- `Green27.Repair.Selected.freiman_count`
- `Green27.Repair.Selected.dissociated_bound`

### 11.4  近似保和映射

- `Green27.Repair.Robust.approx_maps`
- `Green27.Repair.Robust.power_maps`

### 11.5  平衡子集

- `Green27.Repair.Selected.balanced_bound`
- `Green27.Repair.Selected.least_prime`

### 11.6  随阶数增长的整化

- `Green27.Repair.Selected.rectify`
- `Green27.Repair.Selected.growing_order`
- `Green27.Repair.Selected.midpoint`

### 12.1  分层抛物线

- `Green27.Repair.Layers.prime_layers`
- `Green27.Repair.Layers.prime_deficit`
- `Green27.Repair.Layers.projection_bounds`
- `Green27.Repair.Layers.within`

### 12.2  对数障碍

- `Green27.Repair.Robust.obstruction_proof`
- `Green27.Repair.Layers.log_obstruction`

### 12.3  整数和素域反例

- `Green27.Repair.Robust.Coding.integer_lifts`
- `Green27.Repair.Robust.large_examples`
