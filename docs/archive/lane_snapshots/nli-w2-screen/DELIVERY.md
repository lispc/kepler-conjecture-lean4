# DELIVERY — nli-w2-screen（2026-10-28，基线 HEAD `9cc6ac29`）

## 0. 一页裁决

71 叶机械化筛余筛查完成：**(a) 0 命中、(b) 0 命中、(c) 命中 1 叶（nliCell3CJFZZDW）
且已纯 Lean 闭合出 kit，(c) 候选 10 叶只记不凑，NONE 60 叶归证书车道。**
全 71 叶在 TSV 151/157 直源表内；kit 落库则 SORRIED 151 → 150。

## 1. 交付物清单（本目录）

| 文件 | 内容 |
|---|---|
| WORKORDER.md | 任务理解 + 三段机械化筛查方法 + 硬约束执行记录 |
| Evidence.md | 71 行全表（id/bank/PA21 行/判据/理由）+ 命中叶判据证据 + 候选 10 叶边界 + 垃圾域注记 + 在锥标注 |
| kit-w2.diff | 对 lean/Kepler/Assembly.lean 的单 hunk 补丁（:386-561 区间）：nliCell3CJFZZDW 由 sorry 换真证明 + 5 枚 private w2 前缀服务引理 + docstring 资产状态更新。**陈述逐字未动** |
| probe_cjfzzdw.log | ProbeCJFZZDW.lean 探针日志：RC=0，axioms = 标准三 |
| probe_kit.log | ProbeKit.lean（与 kit 逐字同体、Assembly 命名空间模拟）探针日志：RC=0，`'Kepler.Assembly.nliCell3CJFZZDW' depends on axioms: [propext, Classical.choice, Quot.sound]` |

## 2. 预算实账

- 工具调用：约 64 / 110（未触顶）。
- 墙钟：约 1.3 h / 2 h。
- Lean 探针：4 次编译（ProbeSig.lean 签名探针 + ProbeCJFZZDW 三个版本迭代），
  全部单进程串行 + nice -n 19 + script pty 日志；无 lake 子命令、未触 lean/.lake/、
  未写 /tmp/lfainteg/ 与 /tmp/pm12_oleans；/tmp/leanpath_pm12.txt 全程有效。
- 主仓 tracked 零改动（只读）；工作树在途改动（la1concl-reroute）未触碰。

## 3. 编排者落库清单

1. **核对基线**：kit-w2.diff 基于 HEAD `9cc6ac29` 素文件（`git show HEAD:lean/Kepler/Assembly.lean`
   实测生成，git apply --check + git apply + 逐字节 diff 演练全过）。工作树在途的
   la1concl-reroute（Assembly +18 行）与 kit hunk（:386-561，nliCell3CIHTIUM 之后）
   无行级交集，但保险起见建议在干净基线上 apply 或 `git apply -3`。
2. **落库后必做**：`lake build Kepler.Assembly`（编排者编译区执行；本车道按纪律未做
   Assembly 级编译，闭合证据 = ProbeKit.lean 同体探针 RC=0 + 标准三公理）。
3. **刻度更新**：TSV `docs/e2e-reachability-map.tsv` 重生成（SORRIED 151 → 150，
   Kepler.Assembly.nliCell3CJFZZDW 摘除）；docs 侧 nli 台账（priority-queue / scouts）
   记账「W2 筛余命中 1/71，cell3 6/7 开放余」。
4. **NLI 债面新余额**：71 → 70 开放（rest 56、tsk 8、cell3 6）。
5. **后续车道建议（非本车道义务）**：
   - R-W2 续件：证 `3/2 < hminus ^ 2`（marchalQuartic=lmfun 根隔离，[1.2,1.225] 上
     mq−lf < 0 的 nlinarith 论证）→ CIHTIUM/JSPEVYT 可平移 CJFZZDW 证明模板直闭（+2）。
   - rad2X 族候选（MKFKQWU、ZTGIJCF4×4、QITNPEA1_2_1）：rhoX/(4·deltaX) 六变元
     保序引理若立项，按同型差分恒等式展开（本车道 w2etaStep1/3 的推广）。
   - 其余 NONE 叶维持 HOLD-HW 联动（R-W3 证书灌装，A2 模板已两验）。

## 4. 诚实边界（未验项明说）

- **kit 未做 Assembly 级编译**（车道纪律禁全文件编译）。闭合证据是 ProbeKit.lean
  （kit 块逐字 + `import Kepler.Text.PackingAuto21` + `open Kepler.Text` +
  `namespace Kepler.Assembly`，模拟 Assembly 语境）RC=0 标准三。残留风险：
  Assembly.lean 内与 w2 前缀服务引理重名（grep 全文件 0 命中，已排除）或
  import 面差异（Assembly import 超集含 PackingAuto21，已核对 :29）。
- **(c) 数值证据是必要非充分**：稠密采样单调性（432 线/叶）不等于全盒单调证明；
  10 候选叶的 mono 均未做 Lean 侧证明，只按工单「只标记」记档。
- **垃圾域筛查语义近似**：junk 模式按 `Real.sqrt x = 0 (x≤0)` + arcsin 截断实现，
  与 Lean Real.arcsin 的实际 junk 定义（arctan 公式）不完全一致；该 5 叶 + asnFnhk 叶
  判 NA-junk-domain（不记 NONE 的「证伪」强度），与 recon R3 病灶裁定一致。
- **零命中 (a)/(b) 是筛查结论而非空转**：与 W1 手工初筛（3/3 候选不过）及侦察
  「5/71 先例全部已闭」三方一致；无硬凑件。
- **hminus 数值 1.2317544220…** 系 python 二分（marchalQuartic=lmfun 于 [1.2,1.3)），
  仅用于筛查数值采样，不进入任何 Lean 交付。

## 5. 探针复现命令

```
cd ~/repos/kepler-conjecture-lean4/lean
LEAN_PATH="$(cat /tmp/leanpath_pm12.txt)" nice -n 19 script -q /tmp/nliw2/logs/probe_kit.log \
  /usr/bin/env lean /tmp/nliw2/ProbeKit.lean   # RC=0, axioms 标准三
```
