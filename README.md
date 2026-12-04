# MICA-OMT

**MICA-OMT 1.0.0**（Model-Informed Certificate Algorithm）是本分支唯一提供的求解器实现，用于非线性整数优化。默认配置和原生源码固定，预编译程序从本目录重建并清理历史构建路径；消融与参考基线只作为实验记录保留。

## 运行

预编译程序及运行库面向 Linux x86-64，已在 Ubuntu 24.04 / G++ 13 环境验证。运行不需要 Python、SoPlex 安装或重新编译 Z3。

```bash
./run.sh --version
./run.sh examples/two-count.smt2 --seed=1 --timeout=45
./run.sh input.smt2 --seed=1 --timeout=1200
```

标准输出包含 JSON 事件，最后一个 `event=final` 事件给出目标值、可行模型验证及认证状态。`model_validated=true` 表示已有可行值；有限最优还要求 `is_optimal=true`，无界使用 `is_unbounded=true`，不能只凭数值大小判断最优或无界。

## 算法

对硬约束 `F` 最小化整数目标 `p`。局部搜索找到可行模型 `m`，得到 `U=p(m)` 后，最优性还要求排除 `F ∧ p≤U−1`。

MICA-OMT 尝试精确合成以下恒等式：

```text
p − U = 非负系数 × 可核验非负项的和 + 原式等式的倍数之和。
```

可行模型也约束证明结构：在 `m` 处左边为零，各非负项之和也为零；某项在 `m` 处严格为正时，其非负系数必须为零。这个必要条件约简的是证明系数空间。

候选语言统一包含平方、整数相邻积、非负前提乘积及等式倍数。边界探针和修复观测提出方向与整数根；最终非负性和恒等式均返回原式精确核验。合成未决时，统一区域过程与 Z3 叶查询继续处理完整严格改善义务，并可把更优模型回灌搜索。搜索、投影、合成与核验共用实例预算。

例如 `x,y≥0` 为整数，`x+y=15`，最小化 `p=−xy(x+y)`。搜索找到值 `−840` 后，证书

```text
p + 840 = 15(x−7)(x−8) − x(y+15)(x+y−15)
```

证明所有可行点都有 `p≥−840`：整数相邻积非负，等式倍数为零。可行模型达到该值，便完成最优认证。

完整例子、伪代码、创新性评析、适用片段及实验说明见 [中文方法稿](paper/main.pdf)。候选语言有次数、容量和时间限制；证书合成失败保持未决，不能解释为原问题无解。

## 独立检查与重建

```bash
python3 -B tools/verify_release.py
python3 -B tools/verify_bound_certificate.py --source examples/two-count.smt2 --certificate examples/two-count.certificate.json
python3 -B tools/verify_source_witness.py --source examples/two-count.smt2 --witness examples/two-count.witness.json --expected-objective=-840
python3 -B tools/check_examples.py
./rebuild.sh build/solver 4
MICA_BINARY="$PWD/build/solver/mica-omt" ./run.sh examples/two-count.smt2 --seed=1 --timeout=45
```

构建需要 Python 3.9+、Bash、G++ 13 或兼容的 C++17 编译器。所需 Z3 API 头文件、SoPlex、Boost 和 GMP 开发依赖随目录提供。`MICA_CXX` 可指定编译器；构建记录写入输出目录的 `build.json`。固定 Z3 SDK 含项目既有补丁，接入本算法使用公开 API。

## 实验记录

固定 6310 个输入，种子 1—5，每例总预算 1200 秒。五个种子表示对同一批输入重复运行；每种配置共有 31550 次运行。认证计数包括无界证明与有限最优证明，两者分别记录。

| 配置 | 平均认证数 | 平均可行覆盖 | PAR2 秒 |
| --- | ---: | ---: | ---: |
| MICA-OMT | 5988.4 | 6290.2 | 152.375 |
| Reference（历史内部基线） | 5985.2 | 6289.2 | 153.245 |
| NoCert | 5974.8 | 6289.2 | 157.066 |
| Incumbent | 5985.4 | 6289.4 | 152.883 |
| NoReuse | 5984.0 | 6288.8 | 153.550 |

相对 Reference，累计目标结果为 128 胜、31265 平、157 负，未通过原定联合保效门槛。额外观测和受控复用的提速未通过预定题族显著性规则。338 份 Gram 证明来自 68 个不同补充输入，当前证据不支持一般 QF_NIA 上的普遍优势。

[实验目录](evaluation/README.md) 包含协议、输入身份、157750 条逐次结果和汇总，重命名配置不改变数值或统计规则。测量来自同一算法源码的归档二进制；本次目录整理和文件路径规范化后重建了提交程序，没有重新运行全量性能实验。历史 Z3、OptiMathSAT 参考另列并标明限制，同条件正式外部主实验尚未完成。

`benchmarks/` 保留正式实验选定的 566 个补充输入，逐文件与实验登记摘要一致；未纳入实验的开发变体不进入提交。原始集合的 5744 个外部输入保留逻辑身份和 SHA-256，不在本分支重复复制约 515 MB 的外部语料。

```bash
python3 -B tools/summarize_results.py
```

## 目录

| 路径 | 内容 |
| --- | --- |
| `src/`、`frontend/` | 唯一一份原生求解器源码 |
| `run.sh`、`solver/` | 唯一默认运行入口、二进制及运行库 |
| `sdk/` | 重建同一实现所需的开发依赖；Z3 动态库直接共用 `solver/lib/` |
| `tools/` | 构建、完整性检查、独立证书核验和统计工具 |
| `examples/` | 输入、证书与原式模型 |
| `benchmarks/` | 正式实验选定的 566 个补充输入 |
| `paper/` | 中文方法稿及 LaTeX 源码 |
| `evaluation/` | 已完成实验的记录与证据摘要 |

`release.json`、`dependencies.lock.json` 和 `SHA256SUMS` 绑定本提交的默认配置及文件内容。第三方组件的许可证与归属说明见 [licenses/](licenses/) 和 [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md)。
