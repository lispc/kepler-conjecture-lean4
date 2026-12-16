# DELIVERY — nli-w2b-hminus（2026-10-28）

判定：**GO**。CIHTIUM / JSPEVYT 双叶纯 Lean 闭合，卡点 `3/2 < hminus²` 已由
spec 方程 + 区间定号自足解锁。三探针 RC=0，axioms 标准三，零 sorryAx/native_decide。

## 1. 交付物清单（$S/nli-w2b-hminus/）

| 文件 | 内容 |
|---|---|
| `kit-w2b.diff` | 基线 `ce9521ae`，单文件 `lean/Kepler/Assembly.lean`，2 hunks（@@ -378,11 +378,327 @@ 与 @@ -880,9 +1196,140 @@），+454/−7。基线 blob `6382e30` 与 kit-w2.diff 的 post-image 哈希一致（ce9521ae..09d48116 该文件零变化，实测）。`git apply --check` + apply 后与构造件 ROUNDTRIP IDENTICAL |
| `WORKORDER.md` | hminus 定义勘察 + 可导性判定（GO）+ 方法 |
| `Evidence.md` | 定义处 file:line 全录、导出链、数值证书、两叶角点/保序证据、探针摘录、手跑闸 |
| `probe_cihtium.log` / `probe_jspevyt.log` / `probe_merged.log` | 三探针原始 pty 日志（`tr -d '\r'` 可读），全部 RC=0 |

## 2. kit 结构（陈述冻结，只加证明）

- 新增 9 枚 `private` w2b 前缀服务引理（w2b 块，插于 CIHTIUM docstring 前）：
  `w2bsqrt2, w2bMqLtLfun, w2bHminusGt, w2bHminusSq, w2bdivCross, w2bhsymP,
  w2betaStep1, w2betaStep3, w2bupsPos`。
- `nliCell3CIHTIUM` / `nliRestJSPEVYT`：docstring 真实化（照 W2 格式：
  资产状态 → **W2b 纯 Lean 闭合** + 方法一句 + 探针路径 + axioms + 陈述逐字声明），
  `:= sorry` → `:= by`（证明体与探针逐字同体）。定理行逐字未动。
- `:= sorry` 计数：82 → 80（恰 −2，SORRIED −2）。

## 3. 验证闸（lake 禁 → 手跑等价，照 W2 规则 2/3/5）

| 规则 | 结果 |
|---|---|
| 规则 2 陈述逐字 | diff 仅 2 hunks，两叶定理行逐字；`git apply` 回验 IDENTICAL |
| 规则 3 探针等价 | 探针体 = kit 体逐字（程序切分 assert + roundtrip）；四 import + 双 open 头逐字复刻 Assembly.lean:58-67 消歧环境；`#print axioms` 全名：`Kepler.Assembly.nliCell3CIHTIUM` / `Kepler.Assembly.nliRestJSPEVYT` = `[propext, choice, Quot.sound]` |
| 规则 5 axioms 卫生 | 零 sorryAx / 零 native_decide；新件本体零 `open Classical`（探针头那组 open 仅限探针保真检查） |

探针执行：单进程串行、`nice -n 19`、`script` pty、`LEAN_PATH=$(cat /tmp/leanpath_pm12.txt)`、
cwd `/tmp/nliw2b`；主仓 tracked 零改动；未触 `lean/.lake/`、`/tmp/lfainteg/`、
`/tmp/pm12_oleans`、`/tmp/nliw2/`（只读）。

## 4. 诚实边界

- 本 kit 证得的是 `49/40 < hminus` 与 `3/2 < hminus²`，**不是** hminus 的精确值
  （≈1.2317544 只作数值对照，未入库）；下界裕量 1/1600（hminus² 口径），
  区间证书角点在 x = 1.225（margin 1.3e-3，数值网格一致）。
- `w2bsqrt2` 为 `Kepler.Interval.sqrt2_bounds`（Interval/Sqrt.lean:169）的自足重证——
  原因是探针 import 闭包不可达 Interval.*；若编排者落库后允许提升，
  w2bMqLtLfun 可改引既有定理（一行替换），非必需。
- w2b 块 9 枚均为 private（同 W2 惯例）；**`w2bHminusSq`（及 w2bHminusGt）日后
  应提升为公共引理**（建议挂 PA21 `mi_hminus_prop` 旁），其余 etaStep 三件套
  与 W2 的 w2 件重复度高，可日后合并去重（本 kit 为 CIHTIUM 位置约束所迫
  自足复制，见 Evidence §2）。
- CIHTIUM/JSPEVYT 保序机件与 W2/CJFZZDW 同构（差分恒等式逐字同型），
  数值 margin：CIHTIUM 角点 2.023（>2），JSPEVYT 角点 1.8165（>1.7956，
  落库链走 ≥ 9/5 更强）。

## 5. 编排者落库清单

1. 于 `ce9521ae`（或其后任一 Assembly.lean 未再动的 commit；当前 `09d48116`
   已核对等价）应用 `kit-w2b.diff`：`git apply kit-w2b.diff`（已回验可干净应用；
   工作树在途改动 `M lean/Kepler/Text/LocalAuto25.lean` 与本 kit 无行级交集，
   若 Assembly.lean 工作树有新在途改动请先核对 @@ -378 / @@ -880 两区）。
2. e2e 直源记账：151 → **149**（SORRIED −2：`Kepler.Assembly.nliCell3CIHTIUM`、
   `Kepler.Assembly.nliRestJSPEVYT`）；TSV 重生成随 β 绿。
3. 锚（docs/e2e-reachability-map.tsv 既有行，无需改 parent）：
   `Kepler.Assembly.nliCell3CIHTIUM parent=Kepler.Assembly.nliCell3Bank`；
   `Kepler.Assembly.nliRestJSPEVYT parent=Kepler.Assembly.nliPackNonlinearRest`。
4. 可选提升件（不阻塞落库）：`3/2 < hminus ^ 2` 提公共引理（W3+ 候选）；
   w2/w2b etaStep 件合并去重。

## 6. 预算实账

- 工具调用 ≈36 次（上限 90），墙钟 ≈1.2h（上限 1.5h）；45 次中途简报线未触发。
- Lean 探针共 9 次（mini ×1 + 合并 ×7 轮迭代 + 逐叶 ×2；其中合并迭代 6 轮为
  API 形状/槽序/字面量归一化修正，最终 3 件全绿）。
- 复算指引：`cd /tmp/nliw2b && LEAN_PATH="$(cat /tmp/leanpath_pm12.txt)" nice -n 19
  script -q <log> lean ProbeW2bCIHTIUM.lean`（JSPEVYT/Merged 同式）；
  数值复核脚本随历史存于 /tmp/nliw2b 会话（系数已全文录于 Evidence §3）。
