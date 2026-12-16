# DELIVERY — `c549-nli6-432-port-probe-w1`

只读探针：NLI6/C549 kit 能否在 **Lean 4.32.2 + Mathlib 905b95818eb3 + 默认选项**下从源码编译。
**零落库、主仓 tracked 零改动**（开工/收工 `git status --porcelain` 均空；HEAD `a802a480`）。
工作区 `/tmp/c549-nli6-432-port-probe-w1/`；交付 `~/c17_backup/lane_snapshots/c549-nli6-432-port-probe-w1/`。

## 结论（一句话）

**NO-GO as-is（限定：当前源 + 4.32.2 + 默认选项）**：闭包 18 模块，需从源编 10 个；
拓扑序编 7 个（**6 绿 + 1 红**）即撞首个真实失败 —— `NLI6/AtanN.lean` 3 处
（`:446` `exact sq_nonneg t` 的 `↑(0:ℚ)` vs `(0:ℝ)` defeq；`:689:58`/`:691:20`
`ring_nf made no progress`）。**不是缺 lemma/Mathlib API**：`sq_nonneg` 两版陈述逐字相同，
`ring_nf` 两版都在；同一源在 4.36 rc=0、四定理标准三。**修复量 [EST] ≤15 行（保守 50），
全部 proof-body、不动陈述/定义/信任类别**；修后 GO 可行性高但本轮未验证。

## 数字

- lean 编译 **7/12**（#7 失败即停）：#1 Wt0JetKit 9.59 s/5.90 GB；#2 Wt0MatanData
  4.35 s/5.73 GB；#3 CellSound 1.15 s/1.35 GB；#4 Jet6 4.19 s/5.72 GB；
  #5 TaylorN 6.29 s/5.77 GB；#6 Sem 5.38 s/5.78 GB；#7 AtanN 8.18 s/5.68 GB rc=1。
- 4.32 池：`lean/.lake-432/build/lib/lean/Kepler/Text/TaylorSecond/NLI6/` **目录不存在**
  （0 olean）→ 复核 R7 判断；本轮用 APFS clone 池（9,569 oleans，0 symlink）+ 6 个新 olean。
- 首个真实失败全文：`logs/07_AtanN.log.out`（33 行，3 error）。
- 未覆盖：`Steps`/`Sound`/`SegKit`/`AccKit` + 冻结叶（按协议停在首个真实失败）= UNRESOLVED。

## 交付物

| 文件 | 内容 |
|---|---|
| `PORT_REPORT.md` | 完整报告：判词/闭包/编译表/错误全文/修复量 [EST]/复现 |
| `work/static_closure.txt`, `work/closure.json` | 18 模块闭包分类（MISSING-SRC / NEED-COMPILE / EXTERNAL-OK） |
| `work/env432.sh`, `work/compile.sh`, `work/chain.sh` | 4.32 环境 / 单文件岛编译包装 / 拓扑链 |
| `work/closure.py`, `work/verify_deps.py` | 静态闭包工具 + 4.32 olean 缺口深扫 |
| `work/source_sha256.txt` | 被编 7 源文件 SHA-256 |
| `logs/01…07_*.log{,.out,.time}` | 每件 rc/wall/RSS/完整输出 |
| `logs/chain_console.log`, `logs/clone.log` | 7 次 rc 一览 / 池 clone |
| `SHA256SUMS` | 全交付哈希；`find -type l` = 0 |

## 关键注意（给编排者）

1. **floating-olean 债**：`Kepler.Text.TaylorSecond.Wt0JetKit` 源码在
   `Wt0W/Wt0JetKit.lean`，但 `Wt0MatanData.lean:18` / `NLI6/Jet6.lean:24` import 顶层路径；
   该路径无源码（4.36 `.lake` 有一枚 11:03 的手工顶层 olean，4.32 池两者皆无）。
   本探针用 /tmp 路径垫片编顶层 olean 继续，**未改源**。永久修法需 SF/审批。
2. 失败点全部集中在 **`AtanN`（tag 10，5786e0bb 新落库的模块）**；老 NLI6 数据层
   （Jet6/TaylorN/Sem）在 4.32 下 rc=0，说明 4.32 池本身可用。
3. 失败编译的同次 `#print axioms` 里 `atanFirst_mem`/`atanSecond_mem`/`stepAtanN`
   带 `sorryAx` 只是 elaboration 失败的产物，**未落库**；修复后应回标准三（4.36 基线已如此）。
