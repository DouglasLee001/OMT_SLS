# OMT(NIA) 方法与消融证据

最新五组配对结果见 [从严格改善搜索到无界证书](OMT_NIA_方法与消融_20261217.md)。以下保留历史构建和历次实验，各组数据按对应实验解读。

这一页把冻结求解器的行为、全量对照和具体算子证据对起来。主实验固定 6,310 个实例，其中 5,744 个原始实例、566 个自生成实例。单例总时限为 1,200 秒，node3–5 各 180 并行。A1 表示证明无界，A2 表示证明有限最优。按实例比较，只要有对手的目标值更好，或有对手给出 A1/A2 而本组没有认证，就计一个联合负例。 [冻结配置](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/protocol.json)

## 全量对照

| 配置 | A1 | A2 | B | C | 联合负例 | 对完整组净增负例 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 完整组 | 2277 | 3576 | 436 | 21 | 25 | — |
| 严格界 SMT 替换目标 SLS | 1697 | 3516 | 1072 | 25 | 557 | 532 |
| 首界 Optimize 替换有界证明流程 | 2263 | 3083 | 943 | 21 | 313 | 288 |
| 关闭轨迹无界认证 | 0 | 3576 | 2713 | 21 | 1904 | 1879 |

完整组共认证 5,853 例。原式独立证据已覆盖 5,851 例，包含全部 2,277 份无界证书、独立枚举复验的 15 个有限最优值，以及后来通过直接严格界 Z3 和单独重放策略链重现的 10 个有限最优值。剩余 2 例的原式严格界已与在线认证公式逐例对齐，单独给每例 1,200 秒复验均返回 unknown。按已有原式可行值将它们记为 B 时，完整组为 5,851 个认证和 25 个联合负例。目标替代组新增 538 负、挽回 6 负，有界证明替代组新增 293 负、挽回 5 负。 [目标搜索结果](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/search-summary.md) · [有界证明归因](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/progress/seeded-finite-attribution.json) · [独立重放](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/progress/current-direct-quota-review/standalone-accepted/results.json) · [保守原式统计](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/progress/current-direct-quota-review/conservative-original-after-standalone.json)

无界关闭组新增 1,883 负、挽回 4 负，A2 总数仍为 3,576。表中的三项整条路径关闭或替换均超过 300 个绝对联合负例。独立验收将合并表逐条与十二个 Slurm 分片对齐，并执行 134,040 次同实例认证与可行结果的相容性检查，冲突为零。 [三项主消融终态及验收回执](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/progress/primary-terminal/comparison.json)

完整组与首界 Optimize 组均使用累计 120 秒专用有界证明额度，分别观察到至多 117.10、119.24 秒的有限认证耗时。严格界 SMT 替换目标搜索时，严格查询直接承担搜索并从单例剩余总时限取时间。它与完整组的差异包括谁负责寻找改善解、这些解提供的轨迹以及搜索与证明的时间分配。 [首界 Optimize 时额验收](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/progress/seeded-finite-budget-verified.json) · [严格界 SMT 时额验收](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/progress/objective-search-budget-verified.json)

## 算法层面的证据边界

| 机制 | 冻结实现的具体变化 | 细粒度实测支持 |
| --- | --- | --- |
| 目标驱动的局部搜索和改善轨迹 | 把单坐标、相邻改善位移和仿射联动方向写成整数步长。固定布尔值后，对子句可满足步域取交，再从可支持的二次表达式的端点或驻点提出改进。用完整硬约束和精确目标值验收。 | 保留原 SLS 并同时关闭整数步域、仿射联动和自适应目标评分的 360 例对照，联合负例从 4 增到 5。本轮同构建普通严格界 SLS 的 6,310 例对照为 25 对 81 负。 |
| 可行界驱动的分层有界认证 | 代入自身已验证目标值形成原式严格改善查询。用源式投影、守卫乘积、有限覆盖及 SMT 策略链获得证明，SAT 模型回验后进入搜索。 | 478 例在首界 Optimize 组达到同一最优值但停在 B。417 例进入 Optimize 时的首界已是最优值，其中 346 例在完整组累计最多用 5 秒证明。本轮直接严格界 Z3 的全量对照为 25 对 124 负。 |
| 从改善轨迹构造无界证书 | 用相邻已验收的可行解产生整数方向，验证每条硬子句是否有永久真文字，并用目标的首项符号验证发散。必要时从显式定义构造更一般的尾部。 | 2,277 份实际证书中 192 份移动多个原声明整数坐标。在这 192 例里，102 例在最后两份已验收模型上穷尽单坐标都得不到证书。实际 2,277 份证书采用一次坐标。高次坐标的表达能力由单独的合成回归验证。 |

首组替换给出整条目标搜索相对严格界 SMT 的比较。第二组比较有界认证流程与接收首界的 Optimize。第三组关闭无界认证阶段。表中的算子回放与强对照各自提供增量证据。 [目标步域源码](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/build/source/z3-nia/sls/src/nia_omt_step_domains.h:354) · [原式证明源码](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/build/source/z3-nia/sls/src/nia_omt_optimize.cpp:838) · [轨迹证书源码](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/build/source/z3-nia/sls/src/nia_omt_unbounded.cpp:1350)

同构建的普通严格界 SLS 保留初始化与两类认证，只替换目标步域、仿射联动和自适应目标评分组成的目标搜索。普通组认证 5,803 例，对外部对手为 81 负。以相同联合规则将两组直接互比，普通组有 302 例落后，完整组有 38 例落后。原始集上两数为 157 对 15，新集上为 145 对 23。对外部对手的新增 64 负、挽回 8 负，逐例及同源分块 p 分别为 \(5.77\times10^{-12}\) 和 \(9.58\times10^{-8}\)。557 负的主消融衡量将整条 SLS 目标搜索替换成严格界 SMT 的影响。 [普通 SLS 的全量双向对照](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/progress/ordinary-current-review/comparison.json) · [冻结比较选项](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/protocol.json)

直接启用 `--no-objective-sls` 会在首个模型验收后撤掉本地目标搜索。两组共享首解流程、原有停滞和 120 秒累计证明时额、Z3 改善模型回验以及无界证明。在按公式摘要固定的 480 例子集上，完整组和关闭组分别认证 425、337 例，联合负例为 7、93。关闭组新增 87 负，挽回 1 负。新增负例中 82 例两组的首个目标值相同，72 例完整组证出无界而关闭组停在 B 或 C。关闭组首解后的 1,510 个改善模型都来自原有 Z3 窗口。全量 6,310 例、每例 1,200 秒的同构建配对已经启动。 [480 例配对报告](/data/shared/lbh/OMT/result/ObjectiveSlsDeletionPilot_20261206_155109_JxUZSNiX/comparison.json) · [逐例归因](/data/shared/lbh/OMT/result/ObjectiveSlsDeletionPilot_20261206_155109_JxUZSNiX/attribution.json) · [全量配置](/data/shared/lbh/OMT/result/ObjectiveSlsDeletionFull_20261206_155816_HClsMXTn/protocol.json)

直接撤掉目标 SLS 的配对已收齐每组 6,310 例。完整组 A1/A2/B/C 为 2,272/3,571/448/19，关闭组为 1,389/3,469/1,430/22。认证数为 5,843 对 4,858，联合负例为 33 对 914。配对新增 887 负、挽回 6 负，净增 881。逐例、同源分块和大类分块 p 分别为 \(2.11\times10^{-254}\)、\(2.73\times10^{-69}\) 和 0.0048828125。 [全量终态](/data/shared/lbh/OMT/result/ObjectiveSlsDeletionFull_20261206_155816_HClsMXTn/summary.md) · [执行和一致性验收](/data/shared/lbh/OMT/result/ObjectiveSlsDeletionFull_20261206_155816_HClsMXTn/paired-quality-audit.json)

完整组的 5,843 个认证均有原式证据，包括本次独立复验的 7 条射线和 5 个有限最优值。关闭组的 914 个联合负例中，686 例仅目标值落后、9 例仅缺证明、219 例两项都落后。887 个新增负例中，838 例两组首个可行目标值相同。706 例从 A1 降为 B，其中 611 例在关闭组连完整组留存的有限见证值也没有达到。关闭组可独立确认的认证数为 4,857。将那例只独立验证到可行性的个案按 B 计，关闭组仍为 914 负。 [完整组新增原式复验](/data/shared/lbh/OMT/result/ObjectiveSlsDeletionFull_20261206_155816_HClsMXTn/progress/new-original-replay/results.json) · [关闭组新增原式复验](/data/shared/lbh/OMT/result/ObjectiveSlsDeletionFull_20261206_155816_HClsMXTn/progress/no-objective-sls-original-replay/results.json) · [逐例归因](/data/shared/lbh/OMT/result/ObjectiveSlsDeletionFull_20261206_155816_HClsMXTn/progress/final-loss-attribution.json) · [有限见证对照](/data/shared/lbh/OMT/result/ObjectiveSlsDeletionFull_20261206_155816_HClsMXTn/progress/finite-witness-attribution.json)

直接严格界 Z3 保留同构建的目标搜索和累计证明时额，默认 Z3 检查原式加当前严格目标界。6,310 例中认证 5,682 例、联合负例 124 例。比完整组新增 103 负、挽回 4 负，逐例及同源分块 p 分别为 \(6.61\times10^{-26}\) 和 \(4.98\times10^{-9}\)。两组在 3,405 例证明了相同的有限值，完整路径和直接 Z3 的有限证明耗时中位数分别为 1.842 秒和 0.417 秒。对同一批实际终态固定可行值并截断证明耗时，所测 17 个截止点均未同时得到完整组至少 5,300 个认证、至多 100 负以及直接组超过 300 负。 [终态对照](/data/shared/lbh/OMT/result/TrajectoryDirectProof_20261206_120002_0qW9By4N/summary.md) · [证明时额截断回放](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/progress/current-direct-quota-review/proof-cutoff.json)

各项细粒度对照的终态与逐例记录均已归档。 [保留原 SLS 的算子对照](/data/shared/lbh/OMT/result/SlsMechanismPilot_20261205_152756_XlcChCN8/summary.md) · [首界与证明耗时](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/progress/first-bound-ray-review/summary.md) · [同一模型的单轴对照](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/progress/axis-witness-review/summary.md) · [两组强对照的复算](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/progress/strong-control-review/summary.md)

只看完整组认证无界的 2,277 例，关闭轨迹认证后全部达到单例时限，其中 2,276 例仍有有限可行值。1,879 个新增对手负例来自完整组的 A1。完整组在同一批实例上的中位墙钟为 19.74 秒，关闭组为 1,200 秒。 [配对终态、有限见证和时间](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/progress/unbounded-effect-review/summary.md)

在已有轨迹证书的 288 个固定起点回放例上，两点轨迹在每次 20 毫秒内复现全部证明。原固定变量方向搜索在两份赋值上各给 20 毫秒能证明 239 例，各给 250 毫秒能证明 283 例。后者缺失的五例均来自同一对赋值上无单轴证书的多坐标组，其回放轨迹证书逐字段匹配已独立核验的原式证书。该回放选取在线已认证的实例，用于比较方向找到的难易。 [方向回放终态](/data/shared/lbh/OMT/result/RayDirectionControl_20261206_135636_5zqKsqDE/summary.json) · [五份原式证书对应关系](/data/shared/lbh/OMT/result/RayDirectionControl_20261206_135636_5zqKsqDE/five-trajectory-only.json)

源式投影结束了 629 个有限证明，其中 16 份实际加入了抽象反例违反的乘积关系。用同一个冻结版 Z3 重放这 16 份放松，加规则均为 UNSAT，撤下规则均为 SAT。Leipzig 的 `term-U3qtcQ@1.smt2` 是同值失证的一例，完整组在最优值 0 处使用 13 条关系。在同一放松上只保留 $n_3n_{25}$ 的零值与符号关系便已足够。这里的 16 例证据对应源式投影内的反例精化。 [逐例移除乘积关系的复验](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/progress/paper-evidence/projection-link-pairs.json)

直接严格界 Z3 的阶段快照中有 124 例已达到完整组的有限最优值且尚未写出终态。其中完整组用有限覆盖认证了 75 例，策略链 37 例，守卫乘积 11 例，源式投影 1 例。75 例有限覆盖中有 38 例具备可识别的固定整数预算和多仿射目标。独立原型以原式可行值作初始界，38 例都封住了该值。在相同离线内核中加入预算剪枝，进入末尾双变量闭合的前缀从 133,725 减至 9,378。 [未结束实例的证明来源](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/progress/current-direct-quota-review/pending-proof-stages.json) · [独立算术验收与剪枝对照](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/progress/budget-cutset-replay/summary.md)

三臂轴向补证试验在同一 184 例、相同 180 秒总时限下完成。关闭、接受可行解后立即检查、停滞后检查分别认证 55、126、103 例，外部联合负例分别为 7、6、7。88 例已知存在单轴证书的样本内分别证明无界 8、79、57 例。其余对照组的终态在前两种配置下一致，停滞组少一个有限最优证明。此试验估计已知单轴证书能在实际搜索中复现多少。 [三臂配对和固定选例](/data/shared/lbh/OMT/result/StalledAxisPilot_20261206_143128_4GpXZOvh/comparison.json)

整数 D-最优设计已有结合局部搜索、变量界收紧与凸放松的分支定界。OMT 候选从原始 SMT 断言中识别必真的预算等式和定义，用当前已验证的可行值检查多仿射目标的整数上界，经检查后可直接给出有限最优。整数预算下的乘积上界和末尾两个变量的闭式检查用于这一具体原式证明流程。 [整数 D-最优设计中的局部搜索与分支定界](https://arxiv.org/abs/2309.00117) · [混合整数凸放松](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SEA.2024.16)

同一构建只切换 `--integer-budget-proof`，在 node3–5 以每节点最多 180 并行、每例 180 秒完成 202 例探索性对照。关闭组 A1/A2/B/C 为 23/65/112/2，开启组为 24/74/102/2。开启组独认证 10 例，关闭组独认证 0 例。此处成功求解数的逐例、同源分块和大题族分块 p 分别为 0.00195、0.03125 和 0.25。对手联合负例由 4 降至 3。47 条从新路径产生的有限最优已逐条独立验证原式可行性与最优值，其中 8 个 design 实例在关闭组停在 B。其余两例状态改善来自已有的无界轨迹和有限证明流程。 [线上配对报告](/data/shared/lbh/OMT/result/IntegerBudgetPilot_20261206_152703_vmcAsSVp/comparison.json) · [47 条原式复核及证书](/data/shared/lbh/OMT/result/IntegerBudgetPilot_20261206_152703_vmcAsSVp/independent-online-proofs.json)

留住完整组全部 436 个 B 的终值做离线回放，150 毫秒内可封住 8 例，在较长时额下可封住 48 例，全部来自 design。另取直接严格界 Z3 在完整组已证有限值上停在 B 的 150 例，预算路径在 150 毫秒内封住其中 38 例。这里固定的是已经得到的终值，线上是否及时达到该值由两臂试验衡量。 [全量未认证值回放](/data/shared/lbh/OMT/result/IntegerBudgetPilot_20261206_152703_vmcAsSVp/incumbent-replay-census.json)

目标改善方向上的受阻信息已接到实际停滞证明窗口。在可行目标值附近，将改善端点破坏的硬子句与等步长的反向端点比较。两侧破坏率的差用来提高源变量对应的 Z3 理论原子的初始活动度。同一严格界的 240 例回放中，关闭组和同时引导新生理论原子的组各证明 159 例，各有一例独有证明。这两例的差异均在五次交替复验中重现。480 例在线关闭、仅引导起始原子和同时引导新生原子的组分别认证 345、347、343 例，联合负例分别为 14、13、15，逐例及同源分块校正 p 均为 1。在线开关保持默认关闭。 [固定查询对照](/data/shared/lbh/OMT/result/ObjectiveBranchActivityV2_20261206_162906_OZdVQzNd/comparison.json) · [在线对照结果](/data/shared/lbh/OMT/result/OnlineObjectiveActivityPilot_20261206_165059_XreDZztB/comparison.json)

守卫乘积的严格界放松已用联合整数二次割补跑。普通放松、单轴割、联合实切线和联合整数割证出的 59 条查询完全相同。另在同一 208 条严格界上使用当前布尔分支的等式加强实数放松，比逐式公因数取整多证出 3 条，探索性逐例 $p=0.25$。三条均来自 ITS，局部等式带来的 202 条加强逐条核验。把同一类型的固定值修改交给普通整数 Z3，证出的 81 条都被直接运行原式的 85 条所覆盖。两条原型各自保留实验记录。 [二次割补跑](/data/shared/lbh/OMT/result/PairedMomentCutRetry_20261206_183836_LgdIH4b5/summary.json) · [分支放松规则复核](/data/shared/lbh/OMT/result/BranchLatticeRelaxation_20261206_184535_pQafZUE4/audit/lattice-lemma-checks.json) · [严格原式对照](/data/shared/lbh/OMT/result/SparseBranchFixedProof_20261206_185532_YXXb7YhQ/cross-comparison.json)

在 97 条真实跨界轨迹上，从较松查询迁移独立复核过的源式短子句后，默认 SMT 的证明数由 28 变为 29，配对多证两条、少证一条。原生 SMT 保留学习状态和重新建立求解器均证出 37 条，各独证一条。向固定的守卫乘积放松追加子句，两组证出的 19 条完全相同。两个转移独证例之一在旧两套全量均以目标值 0 结束为 B，已独立验证该值可行且任何严格改善均不可满足。旧放松可重放为 UNSAT，当次运行在证书写入结束前耗尽阶段时额。 [严格查询复用对照](/data/shared/lbh/OMT/result/CrossIncumbentClauses_20261206_190904_MOdzYtVO/comparison.json) · [固定放松对照](/data/shared/lbh/OMT/result/FixedGuardClauseHandoff_20261206_192749_ADsdZVoV/comparison.json) · [原式补证](/data/shared/lbh/OMT/result/GuardedClauseHandoff_20261206_191639_zSsV47O1/independent-original/summary.json)

沿已验收的改善位移换整数基，8 条可精确消元的严格查询也可从原坐标直接消元。按公式二次项另选方向的 73 条查询中，原样求解证出 31 条，换元后消元证出 30 条。两条新增证明的换元和局部蕴含已复查。另在合成 Pell 等式和多项式增长例上验收了可行域的非平移递推证书。对 67 个真实实例回放时，候选没有通过一步可行改善的筛查。 [换元回放](/data/shared/lbh/OMT/result/DirectionalIntegerProjection_20261206_194031_426sohZS/comparison.json) · [真实递推回放](/data/shared/lbh/OMT/result/DerivedObjectiveGrowth_20261206_195610_hI0I1QPb/comparison.json)

在 175 条真实相邻目标界的回放中，将旧界学到的因数表带到新界并替换相应乘法分支，与只追加该表各证明 56 条、各独证 2 条。线性放松先行并回退原式时，直接 Z3 为 61 条，因子细化和输出细化各证明 75 条。带入旧表多证 1 条，计入旧界学习耗时后证出的查询与新界学习相同。额外冻结的 78 条查询中，各路线证明相同的 32 条。18 条新增候选均匹配历史独立原式证明，本次复验重新确认了其中 10 条。这两项候选的收益限于固定严界短测。 [乘积分段与线性优先对照](/data/shared/lbh/OMT/result/ProductBoundHandoff_20261207_003734_IyfJt4bD/summary.md)

在 830 个固定可行点上，按受阻硬子句产生补偿值并用差分编码联合搜索，改善数为 293。已有多步修复为 352，同离散域上的整数 SMT 为 285，等大小的独立取值对照为 294。条件补偿相对独立取值为 20 胜、800 平、10 负，同源分块 Holm 校正 $p=0.1907$。进一步重放显示，已有多步修复获胜的 84 例中有 43 例的更好赋值被候选域排除，另 41 例的更好赋值在域内。本轮保留全部固定起点结果和 1,200 份原式已验收的改善赋值。 [联合搜索及域覆盖对照](/data/shared/lbh/OMT/result/BooleanChoiceRepairV2_20261207_011700_ZIyyYPbW/summary.md)

对正定二次目标使用必要线性式的有理乘子缩小搜索区域，再精确枚举严格改善值。6,310 例结构普查得到 134 个直接适用输入。相同起点和 6 秒预算下，原式 Z3 证明 25 例，Z3 加同一椭球导出的坐标盒证明 41 例，精确枚举证明 111 例。其中 70 例是旧完整版的 B，全部按原式和独立枚举复核。对照坐标盒的逐例 Holm $p=5.08\times10^{-21}$，按生成模板分块为 0.09375。换用本次 Z3 初始解后仍认证 108 例，其中 67 例为旧 B。这批实例上旧完整版的联合负例为零，统计对应结构层有限最优的认证覆盖。 [二次目标全结构对照](/data/shared/lbh/OMT/result/ExactQuadraticNeighborhood_20261207_014140_v8T8LU99/summary.md)

原生证明阶段通过必真的定义等式展开目标，必要时消去带单位整数系数的仿射坐标，再把枚举点回填到原式。改进赋值须通过原式和原生约束检查，超时时可交回已校验的改善解。同一构建只切换 `--quadratic-ellipsoid`，在 node3–5 以每节点最多 180 并行、每例 180 秒完成 218 例对照。在 134 个正定二次目标实例上，A2 从 37 增至 118，开启组独认证 81 例，关闭组独认证 0 例。逐例 $p=8.27\times10^{-25}$，同源分块 $p=0.03125$。全部 218 例的认证数从 90 增至 169，同源分块 $p=0.0546875$，对手联合负例两组均为 7。117 份在线枚举证书均已复核原式可行性及最优值。该结果支持结构层有限最优认证，300 联合负例门槛仍需用全量对照衡量。 [原生配对结果](/data/shared/lbh/OMT/result/NIA_20261207_104323_375904/summary.md) · [117 份原式复核](/data/shared/lbh/OMT/result/NIA_20261207_104323_375904/source-audit.json)

全量 6,310 例的结构普查检查整数仿射换元能否扩大有限化的范围。与直接使用变量界相比，要求仿射组合含单位整数系数的换元多完整覆盖 1 例，另有 14 例只做到部分消元。固定 468 条严格改善查询，每条各给 2 秒时，原式直解、仅加乘积符号约束、全局有限域乘积和追加分支守卫分别证出 220、237、310、306 条。全局有限域乘积相对原式独证 100 条、少证 10 条，100 条均与已复核的原式最优值一致。36 个可满足对照均未误报 UNSAT。 [结构普查](/data/shared/lbh/OMT/result/AffineCoverCensus_20261207_031754_GIfqQ02B/census-summary.json) · [固定严格界对照](/data/shared/lbh/OMT/result/GuardedFiniteSupportV3_20261207_033837_AlluZ8Pi/summary.md)

原生符号覆盖在同一个线性整数公式内共享各乘积的有限值链接。某个乘积中至多有一个独立坐标无界时，为有限坐标的每种取值保留蕴含式，使对应代理乘积等于该取值乘剩余的线性项。其他乘积使用可推导的符号约束。只接受线性放松的 UNSAT，原严格界仍参与原有证明流程。非线性整数算术的有界变量分情况已有先例。 [原生编码](/home/lbh/OMT/z3-nia/sls/src/nia_omt_cutset.cpp) · [非线性整数算术分情况线性化](https://arxiv.org/abs/2008.13601)

同一原生构建只切换符号覆盖，每组在 node3–5 各最多 180 并行，从头优化同一批 468 例，单例 180 秒并共享 2 秒累计有界证明时额。有限最优证明由 190 增至 240，开启组独认证 58 例、关闭组独认证 8 例。逐例 p 为 \(1.80\times10^{-10}\)，同源分块 p 为 \(2.96\times10^{-6}\)，题族分块 p 为 0.1211。联合负例由 263 降至 213，关闭后新增 57 负、挽回 7 负。开组 223 份符号覆盖证书已重放线性式，原式赋值可行且最优值全部匹配以前独立核验的结果。样本偏向同值失证且使用短证明时额，用于筛选候选机制。 [在线对照](/data/shared/lbh/OMT/result/NIA_20261207_115140_865112/summary.md) · [223 份证书复核](/data/shared/lbh/OMT/result/NIA_20261207_115140_865112/source-audit.json)

从已展开的原式多项式提取公共因子和平移因子，用因子符号连接原有的整数乘积代理。在线性放松仍有反例时，按该反例的因子幅度加入条件幅度界。564 条同预算查询中，全局符号覆盖、添加因子符号和继续添加幅度界分别证明 402、400、398 条。因子符号和幅度细化各独证 2 条、少证 4 条。Z3 内置因式分解组和直接组分别为 312 与 311 条。此对照不支持把因子符号或幅度细化纳入当前配置。 [因子和幅度配对试验](/data/shared/lbh/OMT/result/IntegerFactorSign_20261207_041745_epSPZyRQ/summary.md)

乘积阈值可利用整数商在一段取值内保持不变，把严格改善条件转成由差分约束组成的区间析取。对 \(P=axy+bx+cy+d\)，使用 \((ax+c)(ay+b)=aP+bc-ad\) 处理含一次项的阈值，同时按 \(a\) 的符号转换比较方向。若剩余原式也能转成差分约束，就交给 QF_IDL 求解。预检使用实际算式结构。扩大后的普查覆盖 4,012 个留有历史整数可行值的实例，135 个 packing 和 87 个 AProVE 可以转写乘积阈值。基础整数乘积传播及差分求解已有成熟方法。这里测量的是把当前原式目标界编成差分查询并与全局符号覆盖接力的效果。 [阈值编译器](/home/lbh/OMT/z3-nia/sls/src/nia_omt_cutset.cpp:587) · [整数乘积传播及认证](https://ciaranm.github.io/papers/aaai2025-multiplication.pdf) · [Z3 的差分求解](https://microsoft.github.io/z3guide/docs/optimization/advancedtopics/)

固定 692 条严格改善查询并给每条每臂 2 秒时，原式直解、全局符号覆盖、同一阈值改写交给线性整数求解器、交给差分求解器、阈值与全局覆盖接力分别证出 332、435、370、380、473 条。接力相对全局覆盖独证 41 条、少证 3 条，同源分块 p 为 0.00415。接力组的 85 条差分证明均重放为 UNSAT，并匹配此前已独立核验的原式最优值。历史长窗口直接组的 124 个联合负例中，这批可精确编译的结构占 43 个，其中 33 个仅缺证明。单凭修复这部分同值失证无法覆盖 300 个全量联合负例。 [冻结配对及结构普查](/data/shared/lbh/OMT/result/IntegerProductThresholdV2_20261207_043204_wuJhxH49/summary.md) · [85 份重放](/data/shared/lbh/OMT/result/IntegerProductThresholdV2_20261207_043204_wuJhxH49/source-audit.json)

原生同构建只切换乘积阈值证明开关，在 node3–5 各 180 并行完成 480 例。两组均从头优化、单例限时 180 秒、累计有界证明额度 2 秒，符号覆盖保留。A2 由 301 增至 330，开启组独认证 32 例、关闭组独认证 3 例，认证同源分块 p 为 0.03613。联合负例由 120 降至 93，关闭后新增 35 负、挽回 8 负，同源分块 p 为 0.09692。原生运行留下的 79 份差分证书均复验了差分 UNSAT、源式可行性与已有原式最优值。87 个可平移为差分问题的 AProVE 两组均为 A2，增量主要来自另一结构层。样本和短窗口用于验证增量，保留全量消融的原标准。 [480 例原生短测](/data/shared/lbh/OMT/result/NIA_20261207_124624_637112/summary.md) · [79 份证书复核](/data/shared/lbh/OMT/result/NIA_20261207_124624_637112/source-audit.json)

差分改写的 SAT 模型另外在 304 条固定原式查询上复查。222 条实际首界上，原式与差分分别找到 125 和 132 个严格改善。82 条已找到可行值但未证明最优的终界上，原式在 2 秒内未决，差分改写找到 29 个经原式验收的改进并证明 36 个 UNSAT。其中 18 个终值曾落后对手，16 个找到改善，5 个追平对手、3 个超过对手。在只因目标值落后计负的实例中，有 6 个模型已足以避免目标值这一项失分。在线短测只接收差分 UNSAT，固定起点的 SAT 收益与其分开计量。 [真实首界及终界回放](/data/shared/lbh/OMT/result/IntegerThresholdWitness_20261207_045401_2isdJj0P/summary.md) · [18 例对手值核对](/data/shared/lbh/OMT/result/IntegerThresholdWitness_20261207_045401_2isdJj0P/peer-value-audit.json)

差分 SAT 回灌已接入原生求解器。开启 `--product-threshold-witness` 后，解码差分赋值，恢复消去的变量，再校验原式、严格目标界和原生硬约束。两轮同构建只切换该选项并交换运行顺序，每轮使用同一 480 例、单例 180 秒和累计源式证明时额 2 秒。先运行关闭组时，A2 为 287 对 338，联合负例为 130 对 80。先运行开启组时，相应为 326 对 336 和 97 对 84。共有 8 例在两轮都新增认证，8 例在两轮都挽回联合负例。后者有 7 例两轮都实际接收过差分模型。首轮另有 29 例两组终值相同、均未接收差分模型，关闭组的符号覆盖在时额处停止。 [交换顺序复测](/data/shared/lbh/OMT/result/NIA_20261207_133405_740717/replication.md)

两轮记录的 91 和 82 次改善模型回灌均已独立确认原式可行。其中 144 次用原式定值查询直接确认，剩余 29 次用有符号因数表和差分解恢复来构造原式赋值，再逐条检查。两轮开启组各 86 个差分最优证明也已复验。顺序复测的结果用于估计短窗内实际接收模型的增量。 [第一轮可行性复核](/data/shared/lbh/OMT/result/NIA_20261207_132027_538673/witness-source-models.json) · [第二轮可行性复核](/data/shared/lbh/OMT/result/NIA_20261207_133405_740717/witness-source-models.json) · [差分证明复核](/data/shared/lbh/OMT/result/NIA_20261207_133405_740717/source-audit.json)

对带乘积和的比较，试过用放松反例给各项分配共同阈值，从而排除整个不满足原不等式的区域。在相同每条 2 秒的 820 条查询上，原式直解、现有差分与全局覆盖接力、逐点排除先行、联合阈值先行分别证出 427、563、523 和 522 条。联合阈值阶段证出的 22 条均被现有接力覆盖，先运行它占用了后续证明时额。36 条已知 SAT 对照均无误报。 [联合阈值对照](/data/shared/lbh/OMT/result/JointSumThreshold_20261207_053030_jdEUSJpY/summary.md)

从线性放松反例的分支谓词传播整数变量界，可以在这些前提成立时恢复精确的乘积关系。在每条 2 秒的 1,300 条固定查询上，原式 Z3、现有差分与全局覆盖、静态守卫覆盖、反例分支覆盖分别证出 853、987、978、986 条。新规则在 33 条查询上生成了分支关系，其中 3 条由新阶段证出，既有全局覆盖也能证明这 3 条。3 条原式严格界均独立复现 UNSAT，原界都核实可行。纳入此前同一原式和界的短测，318 条历史同值失证中至少曾证出 251 条。余下 67 条有 43 条来自 AProVE 和 ITS。这些命中来自不同运行，用于定位现有证明规则尚未覆盖的结构。 [分支区间对照](/data/shared/lbh/OMT/result/BranchIntervalProof_20261207_055736_BK3a5nOy/summary.md) · [同界覆盖交集](/data/shared/lbh/OMT/result/BranchIntervalProof_20261207_055736_BK3a5nOy/overlap-census.json)

这 67 条共同未决的短查询有 59 条在历史在线完整组于相同值获得 A2。策略链证明 30 条，有限覆盖证明 15 条，守卫乘积证明 14 条。其中 20 条的历史累计有界证明耗时不超过 2 秒。这组逐条对应说明可以用共享的严格界继续比较证明入口与时额分配。 [历史阶段和用时](/data/shared/lbh/OMT/result/BranchIntervalProof_20261207_055736_BK3a5nOy/residual-provenance.json)

## 严格界复核和目标移动的新筛选

在相同 1,300 条原式严格改善查询上，每臂给 2 秒。有限覆盖将已证不可行的分支回传给同界 Z3 时，记录但不回传组证出 1,008 条，回传组 1,010 条。对 35 条实际发生回传的查询分别交换顺序重放两次，两组均为 30/70。另一项试验对原子中所有非常数项含同次幂的变量作整数幅度截断。74 条实际截断的主查询中，默认 Z3 由 65 变 66，既有证明序列仍为 65。两轮各 36 条已知可行查询均无误报。两份归档的独立探针可执行文件后来都与清单摘要不符，原文件已保留，禁止用它们复测。上述结果仅保留为探索记录。 [有限区域回传](/data/shared/lbh/OMT/result/FiniteCutsetTransfer_20261207_063303_yUgfLTiF/summary.md) · [整数幅度截断](/data/shared/lbh/OMT/result/SignDomain_20261217_024332_ATEggXoE/summary.md)

关闭目标 SLS 后的 914 个联合负例中，固定最终赋值的其他原生坐标，逐整数区间检查目标和所有相关子句。644 个输入存在朝优化方向发散的可行尾部，68 个只能找到有限的单轴改善，202 个没有单轴改善。644 份尾部证书均在原始 SMT2 上完成了多项式代入复验。恢复预处理消去的变量后，378 份证书实际同时改变 2 至 78 个原式整数坐标。原生单轴可能已经隐含原式中的联动，不应据此宣称独立发现了对应的多变量方向。

主实验 436 个 B 中已有的 88 个单轴候选也已用各自留存的模型恢复完整原式证书，均通过逐系数和尾部符号验证。两批输入重复 19 个，合计 713 个不同原式。88 个里只有 1 个在主实验计为联合负例，86 个在更早的其他运行中已有原式证据。离线补证不改变限时 A1 和负例统计。 [方法、回执与复验命令](/data/shared/lbh/OMT/result/RepairProfilePilot_20261217_025816_qpLvUkhf/static/summary.md)

按研究本子 D2、D3 尝试了基于子句受阻区间的补偿。以严格改善步域上的子句真值变化点切分候选，把违反子句集和目标值同时纳入筛选，先试较少重复碰到的障碍。使用原式验收后的最优赋值作锚，暂时破坏硬约束的候选只能用作修复初值。主要对照保留同一套单轴移动和普通严格界修复，只切换候选起点。另列单轴与原求解器两组。试验固定 480 例、每例 180 秒，之前的诊断样本与 240 个额外来源块分开统计。首次分发时二进制摘要发生变化，node5 校验阻断运行，node3 的原任务在排队中撤下。替换的作业在节点本地重新链接，必须匹配原协议的二进制摘要。 [筛选设计](/data/shared/lbh/OMT/result/RepairProfilePilot_20261217_025816_qpLvUkhf/design.md) · [重提回执](/data/shared/lbh/OMT/result/RepairProfilePilot_20261217_025816_qpLvUkhf/relink-jobs.tsv)

## 方向系数上的局部搜索

从一份已经通过校验的整数赋值 $a$ 出发，选取方向 $d$，考虑所有充分大的整数 $t$ 上的点 $a+td$。以往使用两个可行点的位移提出方向，这个原型允许从零方向直接开始。选择一个尾部为假的子句，尝试把第 $i$ 个坐标改成 $a_i+t d_i+k t^r$。当 $r=1$ 时改变方向，当 $r=0$ 时改变截距。保持截距的对照只允许第一种移动。允许改截距时也可改变布尔分支。

对当前算术文字代入后，按 $t$ 降幂检查各项系数。这些系数是关于整数 $k$ 的一元多项式。最高次系数非零的地方直接判别尾部符号，恰好抵消的 $k$ 交给下一阶判别。等式要求所有系数同时为零。目标必须有非零的正次项，并往优化方向发散。对子句内的文字域取并，合并相邻子句真值变化的端点，按加权满足子句数选择移动。搜索对次数、变量和步数均有限制，失败保留 unknown。

例如要让 $(k^2-4)t^2-kt\leq 0$ 最终成立，$k=2$ 时剩下 $-2t$，$k=-2$ 时剩下 $2t$。这两个边界不能统一接受。全部可用整数恰为 $-1,0,1,2$。若改变截距，新起点可能不可行。此时先求所有见证文字永久成立且目标优于原解的共同阈值 $T$，把参数改写为 $T+t$，再通过已有证书检查器验证新起点及整段尾部。

只允许额外一个坐标补偿时，在撤掉目标 SLS 后无单轴无界证书的 270 个负例中补出 29 条，均通过原始 SMT2 核验，原完整版也已证明这 29 例。主实验剩余 348 个没有单轴证书的 B 中新增 0 条。继续在这两份模型上比较多坐标修复。四组交叉切换能否改变起点及能否选取精确区间边界。各组限 2 秒和 256 步，探索性样本按来源分开。 [设计与诊断](/data/shared/lbh/OMT/result/DirectionDomain_20261217_034014_xF65nASg/design.md) · [双坐标证据](/data/shared/lbh/OMT/result/DirectionDomain_20261217_034014_xF65nASg/paired-source.json) · [四组配置](/data/shared/lbh/OMT/result/DirectionDomain_20261217_034014_xF65nASg/ray-protocol.json)

可复用原型接受一份原生输入和一份已经留存的整数模型，在仓库根目录可运行以下命令。输出 native_unbounded 表示原生格式的整数证书已验证，原始 SMT2 还需独立回代。原型不改变默认 C++ 求解器。冻结的集群版带有单独的统计与轨迹记录，在 80 份随机小公式、四种配置的 320 次比对中，两版给出的证书或未决结果一致。

```bash
python3 -B z3-nia/sls/tests/test_ray_domain_search.py
python3 -B z3-nia/experiment/ray_domain_search.py input.nia model.tsv --mode shift --seconds 2
```

已有 [cell-jump](https://arxiv.org/abs/2303.09072) 采用沿方向移动的多项式局部搜索，[MCSat 中的可行区间跳转](https://arxiv.org/abs/2503.01627) 利用一元整数可行集合，[非线性 OMT 的线性欠近似](https://es-static.fbk.eu/people/griggio/papers/frocos21.pdf#page=9) 也可以证出无界。这里可单独检验的想法是把局部移动施加在整数方向系数上，直接计算哪些更新能使整条子句在无限尾部成立，同时允许更换见证文字。是否首创和是否有足够大的实测增益仍需分别验证。

## 复测与方向搜索结果

对 1,300 条严格查询反向轮换调用顺序，普通 Z3 证出 838 条，符号截断证出 837 条，整数幅度截断证出 835 条。原有策略链在截断前后均证出 1,006 条。74 条真正触发幅度截断的查询中，直接调用为 66 对 66，策略链为 65 对 65。6 条出现外部超时或错误，按未证处理。未复现稳定增益。[复测回执](/data/shared/lbh/OMT/result/SignDomain_20261217_024332_ATEggXoE/recheck/summary.md)

在 480 例、各 180 秒的修复筛选中，旧引擎、单轴改善、单轴接普通修复、再加受阻区间修复分别认证 410、390、412、411 例，对手联合负例分别为 22、41、20、20。受阻区间修复在 243 例中实际尝试，128 例接受改善。普通修复已经能取得相同的最终负例数。[从头运行的四组对照](/data/shared/lbh/OMT/result/RepairProfilePilot_20261217_025816_qpLvUkhf/summary.md)

方向系数的局部搜索在 270 个无单轴证书的删除组端点上，固定起点时网格和区间均证出 54 例，允许改变起点后分别证出 67 和 65 例。四种配置的并集为 69。主实验无单轴证书的 348 个 B 中，四组均证明同样的 3 个实例无界。所有阳性均通过原式复验。增加搜索维度值得保留作候选，但这里没有证据表明精确区间能稳定超过网格。[方向搜索结果](/data/shared/lbh/OMT/result/DirectionDomain_20261217_034014_xF65nASg/summary.md)

## 从目标坐标恢复必要的联动位移

设 $a,b$ 为相邻两个通过验收的可行解，$b$ 的目标较好。用 $b+t d$ 作候选，先只在原生目标多项式出现的整数坐标上取 $d_i=b_i-a_i$，其余坐标取零。布尔量保持 $b$ 的取值。给定 $d$ 后对每个算术文字精确代入，用最高非零项判断尾部真值。若某条硬子句没有最终为真的文字，恢复它涉及的所有尚未选入的非零位移，并重新检查全部子句。只有每条子句都有永久成立的见证且目标向改善方向发散时才报 A1。对已通过的候选，输出逐坐标多项式、阈值和见证文字。

例如最大化 $x$，约束为 $x=y$、$y=z$、$0\leq w\leq 1$，两次可行解为 $(0,0,0,0)$ 和 $(1,1,1,1)$。直接沿完整位移走会违反 $w\leq 1$。只保留 $x$ 又会破坏 $x=y$。先恢复 $y$，再从新失效的 $y=z$ 恢复 $z$，最后得到 $(1+t,1+t,1+t,1)$。这条射线从 $t=0$ 起满足全部约束。

**有限步性质。** 若完整位移本身给出可行的改善尾部，且资源足够，每条失败子句必含尚未恢复的非零位移。否则它和完整位移上的最终真值一致，产生矛盾。每轮至少增加一个坐标，目标涉及的位移从未丢失，故最终至多扩张到完整位移。实现限制八轮和原有时间预算。完整位移失败时，批量恢复可能错过可行的小子集，失败仅返回未决。

[既有 OptiMathSAT 工作](https://es-static.fbk.eu/people/griggio/papers/frocos21.pdf)已能利用线性欠近似报告无界。[整数多项式优化中的射线研究](https://arxiv.org/abs/2511.02983)也讨论了无界与射线的关系。这里具体考察的是从改善轨迹中删除无关位移、按失败的布尔子句恢复位移、构造可独立检查的尾部证书。该差异尚不足以认定文献首创。

[离线逐例复核](/data/shared/lbh/OMT/result/EndpointExposure_20261217_035801_Jzoa7t83/summary.md)显示，原 2,277 例 A1 中，仅投影通过 2,175 例，恢复一、二、三轮分别补回 84、13、5 例。另一批关闭目标 SLS 的 914 个负例中，783 例留有可用的相邻模型对。直接位移、仅投影、投影加恢复分别能构造 7、602、610 份原生证书。这些是回放结果，未追加到限时认证数中。

先在既有轨迹失败后追加投影。480 例同构建、180 秒的在线筛选中，保留目标 SLS 时，旧方法、追加投影、追加投影和恢复分别为 21、22、22 负。关掉目标 SLS 时分别为 126、67、63 负，允许首解检查单轴为 56 负。在关闭目标 SLS 时，追加投影和恢复对比不追加，逐例与同源分块 Holm 校正 $p$ 为 $1.49\times10^{-15}$ 和 $1.78\times10^{-10}$。同一比较放在保留目标 SLS 时两值均为 1。新增方法产生的 306 份证书涉及 132 个不同实例，均通过原式多项式复验。此处的显著性局限于删除搜索后的背景。[配对结果](/data/shared/lbh/OMT/result/ProjectedTrajectory_20261217_041505_fG8uynzZ/summary.md) · [原式证据](/data/shared/lbh/OMT/result/ProjectedTrajectory_20261217_041505_fG8uynzZ/confirmation.json)

既有对手结果有 661 个实例至少一家报告 A1，其中 1 个双方均为 A1。完全关闭无界认证后，只要遵守有限值劣于改善方向无穷的计分规则，必有至少 661 负。这个下界衡量整个能力的必要性。具体构造方法还要与原始位移、单轴检查或其他保留认证能力的方案比较。

### 独立投影、恢复与旧方法的对照

原有[失败子句回放试验](/data/shared/lbh/OMT/result/TrajectorySupportRepair_20261206_095635_WHtQ036r/summary.md)已从相邻位移中枚举少量坐标子集。本次将目标坐标优先、整条失败子句批量恢复的规则接入在线 C++ 求解器。用三个独立开关复现不同候选算法。实验默认配置不变。下列参数均在开启无界证明的轨迹模式上使用。

| 轨迹配置 | 参数 |
| --- | --- |
| 原始位移与定义提升 | `--trajectory-ray --trajectory-only-ray --polynomial-trajectory-ray` |
| 仅投影 | `--trajectory-ray --trajectory-only-ray --projected-trajectory-ray --projected-trajectory-only` |
| 投影与逐轮恢复 | `--trajectory-ray --trajectory-only-ray --restore-trajectory-ray --projected-trajectory-only` |

后两组从头执行各自的独立检查，取消最后一个参数时才在普通轨迹失败后追加投影。三组均受单次 20 毫秒、累计 250 毫秒的轨迹预算限制。只改变轨迹生成时机和候选，不使用对手赋值。

在原有 480 例外加入 92 个与其不重叠的诊断例，使 102 个已知依赖联动的例子全部在场。下表每格均为“认证数 / 联合负例”。240 个额外来源样本已经包含在 480 例内，不能重复累加。

| 搜索与认证配置 | 全部 572 | 原有 480 | 额外来源 240 | 联动诊断 102 |
| --- | ---: | ---: | ---: | ---: |
| 目标 SLS 与原始位移、定义提升 | 499 / 24 | 409 / 22 | 217 / 8 | 100 / 2 |
| 目标 SLS 与仅投影 | 413 / 98 | 410 / 32 | 215 / 13 | 3 / 76 |
| 目标 SLS 与投影恢复 | 508 / 24 | 419 / 21 | 219 / 8 | 99 / 3 |
| 普通严格界 SLS 与投影恢复 | 498 / 32 | 413 / 27 | 216 / 11 | 94 / 6 |
| 关闭目标 SLS，保留原始位移、定义提升 | 347 / 166 | 309 / 127 | 191 / 25 | 41 / 46 |
| 关闭目标 SLS，保留投影恢复 | 434 / 84 | 376 / 65 | 199 / 19 | 64 / 23 |

与只投影相比，恢复坐标在 572 例上少 74 负，但联动诊断集本身就贡献 73 例净差。在额外来源样本上少 5 负，逐例和同源分块的 Holm 校正值均为 0.25。与原始位移和定义提升相比，572 例上双方各有 3 例从不负变成负。与普通严格界 SLS 的 8 例净差在六组校正后逐例为 0.115，同源分块为 0.077。整体删除目标 SLS 则净增 60 负。针对同一问题，应分别报告删除、替换与操作细节的对照。[完整分层统计](/data/shared/lbh/OMT/result/SupportClosure_20261217_042903_agwf56b1/summary.md)

投影恢复组的 245 条无界轨迹中，201 条在同一对模型上直接采用完整位移也可成功，149 条在同一起点可用单轴证明，两类有重叠。剩余的 11 条两种方法均失败，但旧方法在线运行时也在其他模型上证明了全部 11 例。[同点逐例回放](/data/shared/lbh/OMT/result/SupportClosure_20261217_042903_agwf56b1/displacements.json)

例如第 494 例 SortCount 的目标为最小化 lam25n15。按 lam25n15、lam26n7、lam25n25、lam25n13 的次序，原生赋值从 $(0,1,2,0)$ 改善为 $(-1,0,1,1)$。完整位移 $(-1,-1,-1,1)$ 失败。只保留首坐标会使八条子句在尾部失败。批量恢复第三、第四个坐标后，方向为 $(-1,0,-1,1)$。对应原生证书给出 $t\geq3$，目标为 $-1-t$。新方法在第二个解上找到证明，旧方法在第三个解上也给出 A1。[实际输出](/data/shared/lbh/OMT/result/SupportClosure_20261217_042903_agwf56b1/cases/0494/sls-restored/stdout.jsonl)

四种使用投影的配置共输出 819 份证书，涉及 247 例。原式复验首先通过 817 份。余下两份来自第 542 例，原生一次轨迹对应的原声明变量 lam3n10 分别为 $-3-3t-t^2$ 和 $4+11t+2t^2$。通过精确有理插值提出整数系数候选，再以完整原式的 81 条断言和目标多项式独立复验，最终 819 份均通过。有限点插值只提供候选，证明来自对整个整数尾部的符号代入。[原式证据](/data/shared/lbh/OMT/result/SupportClosure_20261217_042903_agwf56b1/full-check.json) · [跨运行相容性](/data/shared/lbh/OMT/result/SupportClosure_20261217_042903_agwf56b1/coherence.json)

### 反向删除受阻坐标

另试从完整位移出发，选择一条尾部为假的子句，只对仍有位移且出现在该子句中的坐标做删除分支。若所有这些坐标都保留，仅移除其他坐标无法改变该子句真值。按原子局部的活动坐标集合缓存多项式尾部。把同一对相邻整数解的位移限制为保持或清零，有限子集的穷尽只排除这组候选。对先前未能恢复的 550 对模型，20 对找到证书、472 对穷尽、58 对达到预算。20 份证书覆盖 17 个实例，全部通过原式复验。来自完整组原有 B 的 258 对均未获证。该算法单独作为离线原型保留。[方法和逐项回执](/data/shared/lbh/OMT/result/TailMaskReplay_20261217_055228_lOptt6Jp/summary.md)

## 投影恢复的全集验证

[试验协议](/data/shared/lbh/OMT/result/ProjectedSearchPair_20261217_043428_KT7Vaj2j/design.md)固定同一个构建和输入，在 node3、node5 各 180 并行。node4 当时不可用。所有 6,310 例均从验过摘要的原生输入起算 1,200 秒，不计预转换耗时。完整组和关闭目标 SLS 组仅相差一个开关。两组合计运行 12,620 次，执行错误为零。对手值只用于事后评分。

| 范围 | 配置 | A1 | A2 | B | C | 成功 | 仅目标差 | 仅缺证明 | 两者均差 | 联合负例 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 全集 | 目标 SLS 与投影恢复 | 2357 | 3575 | 355 | 23 | 5932 | 12 | 13 | 1 | 26 |
| 全集 | 删除目标 SLS | 2125 | 3493 | 669 | 23 | 5618 | 176 | 11 | 71 | 258 |

删除目标 SLS 后，原始集由 16 变 143 负，新集由 10 变 115 负。全集新增 236 负，挽回 4 负，净增 232。逐例双侧精确 McNemar 检验 $p=1.55\times 10^{-64}$，同源分块符号翻转 $p=3.26\times 10^{-25}$。这两数只针对主配对的一项比较，后续多重比较应按相应检验总数重新校正。删除组的绝对负例数为 258，低于预定的 300。认证数下降 314，含义不同。[统计和逐实例表](/data/shared/lbh/OMT/result/ProjectedSearchPair_20261217_043428_KT7Vaj2j/local-audit/summary.md) · [逐例 CSV](/data/shared/lbh/OMT/result/ProjectedSearchPair_20261217_043428_KT7Vaj2j/local-audit/values.csv)

**轨迹的来源和代价。** 完整组的 2,357 份证书中，2,263 份来自目标局部搜索接受的最新改善，94 份来自 Z3。关闭组 2,125 份都来自 Z3。保留原端点和前一赋值，直接使用完整位移即可复现的比例分别为 1,778/2,357 和 51/2,125。若允许仅沿一个原生坐标移动，则可复现 2,254 和 2,060 份。两种简单对照都不能在这对模型上复现的分别为 10 和 37 份。该统计以已成功的证书为条件，两组覆盖的实例集合和模型不同。[实际终点逐对回放](/data/shared/lbh/OMT/result/ProjectedSearchPair_20261217_043428_KT7Vaj2j/local-audit/displacements.json)

**跨版本比较。** 较前一版的 5,853 个认证、25 负，新版净增 79 个认证，多 1 负。82 个 B 变 A1，6 个 B 变 A2，另有 2 个 A1、7 个 A2 未再认证。82 个新增 A1 中，同一原生起点上有 80 个可用单轴证明，另有 2 个可由完整位移得到。代码构建和运行时间不同，不能把跨版本变化全部归给方向恢复。主配对的 4,482 份 A1 均已在原始 SMT2 上独立回验，涉及 2,358 个不同实例。A2 为当前求解器报告的认证状态，额外复验独立记录。[原式复验](/data/shared/lbh/OMT/result/ProjectedSearchPair_20261217_043428_KT7Vaj2j/local-audit/full-check.json) · [跨运行核对](/data/shared/lbh/OMT/result/ProjectedSearchPair_20261217_043428_KT7Vaj2j/local-audit/coherence.json)

**有限最优值的原式复验。** 完整组的 3,575 个 A2 中，3,568 个已有原式同值证据，本次另外确认 7 个。关闭组对应为 3,486 和 7，两组共有 6 个相同的补验实例。8 个不同实例都能在原式上复现该目标值。直接检查严格改善条件有 4 个 UNSAT，其余 4 个用满 1,200 秒返回 unknown。第 704 例经检查守卫乘积翻译和线性放松确认，第 2416 例用单独的策略链重放确认，第 4204 例将人工推导拆成 14 个小查询确认，第 6102 例按 7 对可能的整数因数逐个排除。这些检查只核实结论，没有用事后证据将任何 B 改成 A2，也没有将人工步骤算作算法能力。所有检查仍使用 Z3。历史记录中的 3773 本轮两组都未报 A2。[原式复验及证据清单](/data/shared/lbh/OMT/result/ProjectedFiniteAudit_20261217_063550_u84oybfD/summary.md)

### 删除整项功能与保留同类能力的对照

五组使用相同二进制、输入摘要、求解时限和节点分片。后补的三个对照分时运行，运行负载可能影响个别结果。每组只计对手比本组目标值好，或对手有 A1/A2 而本组没有的实例。

| 方案 | A1 | A2 | B | C | 认证数 | 联合负例 | 较完整组新增 | 挽回 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 目标搜索与投影恢复 | 2357 | 3575 | 355 | 23 | 5932 | 26 | — | — |
| 删除目标搜索 | 2125 | 3493 | 669 | 23 | 5618 | 258 | 236 | 4 |
| 删除无界认证 | 0 | 3568 | 2720 | 22 | 3568 | 1902 | 1885 | 9 |
| 保留旧方向搜索 | 2362 | 3567 | 359 | 22 | 5929 | 24 | 8 | 10 |
| 换用普通严格界 SLS | 2325 | 3545 | 418 | 22 | 5870 | 57 | 44 | 13 |

关闭无界认证时，对手的 661 个无界证明已构成联合负例的下界。比较两种方向搜索，只有投影恢复证出无界的有 7 例，只有旧方法证出的有 12 例。外部联合负例的逐例、同源分块、大类分块 Holm 校正 p 分别为 0.815、0.804 和 0.75。此处没有足够证据说明投影恢复优于旧方法。普通严格界 SLS 相比完整组净增 31 负，三个校正 p 分别为 0.0000942、0.000983 和 0.281。完整组与删除目标搜索的四项比较校正后分别为 $4.66\times10^{-64}$、$9.78\times10^{-25}$、0.00391。显著性与 300 个绝对负例是两个独立条件。[逐例对照及分组变化](/data/shared/lbh/OMT/result/ProjectedSearchControls_20261217_044709_hgVDReoK/paired-review/summary.md) · [五组结果](/data/shared/lbh/OMT/result/ProjectedSearchControls_20261217_044709_hgVDReoK/values.csv)

### 不同方向构造方法在相同模型对上的开销

反向删除最多探索 256 个坐标子集。离线给每对最多 2 秒时，目标搜索和关闭组分别在 2,357、2,123 对上得到方向，检查的子集数中位数分别为 1、22。给三个 C++ 检查器相同的 20 毫秒预算，轮换调用次序，阳性需通过原生证书独立检查。每个数字只计同一模型对的一次探测。此处原始检查器的限时结果可能低于无时间预算的代入检查。

| 范围 | 模型对数 | 原始位移 | 投影后恢复 | 完整位移反向删除 |
| --- | ---: | ---: | ---: | ---: |
| 完整组已有证书 | 2357 | 1721 | 2354 | 2296 |
| 删除目标搜索组已有证书 | 2125 | 47 | 2124 | 1958 |
| 旧主实验遗留 B 的未成功候选 | 258 | 0 | 0 | 0 |
| 旧删除目标组的未成功候选 | 173 | 0 | 0 | 11 |
| 旧严格界 SMT 的未成功候选 | 119 | 0 | 0 | 6 |

反向删除能处理某些互斥的子句见证，但会为大量不必要的位移付出搜索代价。完整组 61 个未能复现的候选均耗尽时间。不能将两种方法的阳性数直接相加，也不能直接从留存模型对推算重跑的最终负例。[离线原生回放](/data/shared/lbh/OMT/result/MaskDisplacements_20261217_061532_bZQUwJFl/results.json) · [等时复验协议与结果](/data/shared/lbh/OMT/result/MaskProbe_20261217_062357_iF34H2G4/results.sha256)

同一批已有证书的模型对上，反向删除通过的集合包含于投影恢复通过的集合，完整组和删除组分别少复现 58 和 166 份。它的额外覆盖来自之前未成功的候选。对 20 毫秒内未能通过的结果还要区分搜索预算耗尽、超时后才返回证书和确实未找到候选。[离线分组交叉表](/data/shared/lbh/OMT/result/MaskProbe_20261217_062357_iF34H2G4/summary.md) · [较长预算下的回放](/data/shared/lbh/OMT/result/MaskDisplacements_20261217_061532_bZQUwJFl/summary.md)

### 反向删除的在线筛选与一个真实例子

在 572 个筛选实例上，每次从头求解 180 秒。反向删除和投影恢复均认证了 510 例，对外部对手分别为 22 和 24 负。四舍五入到两位有效数字，逐例和同源分块 Holm 校正 p 分别为 0.96 和 0.97。反向删除组去掉目标搜索后为 440 个认证、77 负，改用普通严格界局部搜索后为 501 个认证、31 负。五组共 1,114 份 A1 均已回验原式。此样本包括特意挑选的联动位移诊断例。[五组筛选](/data/shared/lbh/OMT/result/SupportMaskPilot_20261217_064259_4wi6ckl0/summary.md)

对反向删除组得到的 247 份证书固定相同的两次改善赋值重新比较。182 份可直接使用完整位移，其余 65 份实际删除了坐标。31 份在同一模型对上用完整位移和任一单轴均失败。继续在同一模型对上尝试目标投影和整批恢复，仍有 22 份失败。其中 21 例用投影恢复从头运行时在其他模型上也得到 A1，只有 1 例未找到初始解。固定端点的分析说明两种算子的差异，单次在线终态差异还受前期搜索路径和超时影响。[模型对回放](/data/shared/lbh/OMT/result/SupportMaskPilot_20261217_064259_4wi6ckl0/replay/paired-directions.json)

**示例。** 在样本 542 的第 53 条原生子句中，布尔备选文字在新点为假。将本次未移动的两个整数代入后，要保持的等式为 $x-1+uv=0$。其中 $x$ 是待最小化的 lam3n9，$u$ 是 UndefCntr1_undef136，$v$ 是 lam3n14。两次验收得到 $(1,0,0)$ 和 $(0,1,1)$。从后一点沿整数方向 $d$ 外推，得到下表。

| 方向 | 等式左端 | 后果 |
| --- | --- | --- |
| 只移动目标，$d=(-1,0,0)$ | $-t$ | 每个正步长均失败 |
| 恢复该子句涉及的所有位移，$d=(-1,1,1)$ | $t+t^2$ | 两个因子同时变化，乘积增长过快 |
| 去掉 $u$ 的位移，$d=(-1,0,1)$ | $0$ | 等式恒成立，目标为 $-t$ |

对这个等式，去掉 $v$ 的位移也可行。实际证书选了 $u$ 保持不动的方向，检查全部 401 条原生子句后得到共同阈值 $t\ge 2$。单条等式成立还不够，最终另外检查了完整原式。新方法在第二个通过验收的解上得到 A1，投影恢复在第三个解上也成功。[实际求解记录](/data/shared/lbh/OMT/result/SupportMaskPilot_20261217_064259_4wi6ckl0/cases/0542/mask/stdout.jsonl)

## 题族和统计口径

| 消融 | 逐例 Holm p | 同源分块 Holm p | 大类分块 Holm p |
| --- | ---: | ---: | ---: |
| 严格界 SMT 替换目标 SLS | \(2.46\times10^{-150}\) | \(2.48\times10^{-50}\) | 0.005859375 |
| 首界 Optimize 替换有界证明流程 | \(7.56\times10^{-80}\) | \(1.14\times10^{-39}\) | 0.005859375 |
| 关闭轨迹无界认证 | \(2.86\times10^{-556}\) | \(2.00\times10^{-149}\) | 0.03515625 |

三列各自对三项预设主比较做 Holm 校正。逐例和同源分块属于预设验收口径，13 个基准大类的分块检验另作敏感性分析。 [三项校正及题族分层明细](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/progress/primary-terminal/effect-table.json)

早期守卫乘积的单开关消融以 A1+A2 变化为终点。37 例只在完整组获得认证，7 例只在关闭组获得认证。逐例 Holm p 为 \(5.30\times10^{-6}\)，同源分块 Holm p 为 \(2.78\times10^{-4}\)，两项均小于 0.05。将每个基准大类作为一个整体时，13 个大类只有 6 个净差非零，总净增 30 例中 ITS 和 CInteger 合计贡献 27 例。大类分块的原始 p 为 0.125，跨三项消融做 Holm 校正后为 0.128906。大类分块检验衡量收益能否在题族层面稳定重现，按 0.05 阈值未达到显著。 [早期认证配对表](/data/shared/lbh/OMT/result/Certification_20261204_072942_126209/summary.md:31)

主要影响来自不同家族。目标搜索替换的 532 个配对净增负例里，ITS 贡献 359 个。首界 Optimize 替换的 288 个净增负例里，Leipzig 贡献 116 个。分别移除本项最大贡献家族后，净增仍为 173 和 172。按原始集和新集分层，对同源块重复抽样 4,000 次得到的配对增幅 95% 描述性区间分别为 6.80–10.13 和 3.63–5.68 个百分点。固定 6,310 例上的门槛直接使用实际整数计数。 [分块效应复算](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/progress/primary-terminal/effect-table.json)

LocalSMT 用临界移动修复算术文字。Yices2 的 MCSat 可行区间跳转在一个理论变量的可行整数集合中选值。Li 等人的实数 cell-jump 已把多个坐标写成同一个方向，并对一个未满足文字做一元求根。当前搜索机制将已验收的整数改善位移及约束联动方向作为候选，按硬子句求共享整数步长域，再根据原目标选择改善点。论文中的贡献应对应这一整段算法以及保留普通 SLS 的配对对照。 [LocalSMT](https://arxiv.org/abs/2211.10219) · [MCSat 可行区间跳转 §4](https://arxiv.org/html/2503.01627#S4) · [多坐标 cell-jump §4.3](https://arxiv.org/html/2303.09072#S4.SS3)

Bigarella 等人已使用非线性可行解的目标值收紧严格界，并从抽象反例生成增量线性化约束。本轮有限认证的可测对象是可行值交接后的有界证明路径，以及守卫下的原式乘积精化实际封住哪些查询。原式严格界、抽象精化和调度的贡献范围以首界 Optimize、直接严格界 Z3 及同一放松上撤下乘积关系的结果为准。 [非线性 OMT 增量线性化，§4](https://es-static.fbk.eu/people/griggio/papers/frocos21.pdf#page=8) · [原式乘积关系对照](/data/shared/lbh/OMT/result/TrajectoryCheckpointFull_20261206_075245_ZyiJvOqg/progress/paper-evidence/projection-link-pairs.json)

线性目标的无界求解已有基于非标准数的单纯形算法。OptiMathSAT 使用线性欠近似，Del Pia 和 Rele–Nedić 分别研究整数多面体上的射线、实半代数集合上的多项式方向证书。这里的证书从实际整数改善序列推断联动方向，并逐子句检查整数参数尾部的全式可行性。新颖性集中在方向来源与证书构造的组合。同一对实际可行赋值上的固定变量方向搜索作为额外对照。 [νZ 架构](https://backend.orbit.dtu.dk/ws/files/110977246/Bj_rner_Phan_Fleckenstein_Unknown_Z_An_Optimizing_SMT_Solver_1.pdf#page=5) · [OptiMathSAT 欠近似](https://es-static.fbk.eu/people/griggio/papers/frocos21.pdf#page=9) · [整数细射线](https://arxiv.org/abs/2511.02983) · [实多项式方向证书](https://arxiv.org/abs/2605.09162)
