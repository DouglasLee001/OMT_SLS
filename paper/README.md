# MICA-OMT 中文方法稿

[main.pdf](main.pdf) 是当前实现的算法与实验证据说明，源码入口为 [main.tex](main.tex)。

第 1 节以整数优化例子讲清搜索、证书合成与 Z3 的作用；第 2 节评析创新性及已有工作；后续给出正式算法、候选语言、状态复用和实验。Reference 是历史内部对照的记录标签，不是本分支提供的另一套实现；NoCert、Incumbent、NoReuse 为同一实现的组件消融。

数值、损失及统计边界沿用已完成实验。观测引导的隐式候选定价是研究方向，未作为已实现成果报告。

```bash
cd paper
./build.sh
```

需要包含 ctex、Fandol、TikZ、algorithm 和 algpseudocode 的 XeLaTeX，或用 `TECTONIC_BIN` 与 `TECTONIC_BUNDLE` 指定 Tectonic 工具链。生成文件位于忽略的 `build/`，最终 PDF 为 `main.pdf`。不在仓库内复制 TeX 工具链。
