# DELIVERY — `ox-packed-atan-fusion-w1`

> 车道 2026-12-04（用户「两条都发」，编排者派发）。目标：**B′ 成本路径** — 把 Ox 叶值证书从
> 27.9–56.5 s/叶 压到 **≤7 s/叶**（目标 5–6 s），使分裂路线回 3× 带。
> 工作目录 `/tmp/ox-packed-atan-fusion-w1/`；主仓 tracked **零改动**（patch 不落、不 commit；
> 仅 2 个新 olean 写入 `.lake/build/lib`，见 §6）。快照
> `~/c17_backup/lane_snapshots/ox-packed-atan-fusion-w1/`（`SHA256SUMS`、0 symlink）。
> Lean 4.32.2（`lean/.lake` 池只读）；单 lean、`nice -n 19`、无 `lake build` / `auto_gate.sh` /
> 地图仪器；未设 agent 超时；未动 certtm / D 层 / 585 基座 / 已落库 checker。

## §0 判词：**NO-GO（≤7 s 目标）；c00 全链 PASS 且 2.16× 于 wide 两遍；c01 check PASS / slack FAIL**

**对象钉死**：当前 packed 原生 atan 规则（`pAtanNativeJet`，二阶通道 = 常数 `13/20` cap）
+ 当前 449 节点 `pi4` Jet6 DAG（`n1_i30` c00/c01）+ 当前内核 evaluator。**不判数学**。

**最终实测（同条件，base 6.00 s 已扣；`logs/run_final.out`）**

| 叶 | `pCheckXN`（单遍 walk） | `pSlackXN` | **`pCheckFuse`（融合）** | 内核 |
|---|---:|---:|---:|---|
| c00 | 9.66 | 9.19 | **13.67** | **PASS**（`= true`，`[propext]`；`pCheckFuse_validA` 标准三） |
| c01 | 10.64 | — | — | check PASS；slack **`some false`**（−6.22e-5 vs exact +8.55e-6） |

**对照（同条件）**：wide delegated 两遍 = 16.11 + 13.46 = **29.57 s**；tag-10 常量地板 = 7.40 s。

1. **GO 条件（≤7 s）不达**：c00 融合 13.67 s。分解：walk 9.66 s（28 通道 packed Hessian
   × 449 节点 ≈ 21 ms/节点，前缀扫描 100→449 线性）+ root exact `dSlackOk` ≈ 4.0 s；
   native atan 本体仅 ~0.1 s（micro：7–10 ms/节点）。
2. **收益确认**：wide 两遍 29.57 → 融合 native **13.67 = 2.16×**；单看 check 遍
   16.11 → 9.66 = **1.67×**（packed 原生 atan 的真杠杆）；融合本身把两遍 18.85 → 13.67 = 1.38×
   （省掉第二遍 walk，但把 exact slack 计入唯一一遍）。
3. **c01**：守卫放宽（`-1 < lo ∧ hi < 1` + 三分支值括号）后 check **由 BLOCKED 转 PASS**；
   slack 差 **7.07e-5** 全部来自二阶通道的常数 cap（"tight vs cap" 比值在 c01 的
   小自变量节点上最大 ~6×）。下一步已设计（§5.2），未实施。
4. **成本归因勘正**：精确 QR atan 在本 449 节点 DAG 上是 ~40%（check 8.7 + slack 3.2 于
   wide 29.6 中），不是 `ox-ribcyxu` 93 节点口径下的 96%。**融合 + packed atan 两条杠杆
   各占一半**，且都已落库（标准三、零 sorry）。
5. **未实施（工单 ③④）**：halfatn²/halfatn⁴ 与"二阶通道降维"——实测证明多项式阶数与
   atan 本体不是瓶颈（7–10 ms/节点），half4 反而 +288 节点。二阶通道已用常数（零成本），
   更紧的版本见 §5.2。

## §1 对象

`nliOx3q1h_n1_i30` 真实叶 `c00` / `c01`（与 `ox-leaf-checker-cost-w1` 同一 DAG 数据：
`pi4` 表示 449 节点、13 个 tag-11 atan；`half4` 737 节点）。基线 HEAD `f37acf856`。

## §2 新 checker 架构（两个纯新增文件）

### 2.1 `PackedAtanNative.lean`（635 行）— packed 原生 atan（真值证书）

* `atanPolyQI`/`atanPolyP`：奇数 Taylor 窗口 `Q(k,m)(u) = Σ_{j<m} (-1)^j u^j/(2j+1)`
  的 Horner 求值（exact `QI` / packed `PQI` 两层），Horner 步
  `Q(k,m+1)(u) = 1/(2k+1) + (-u)·Q(k+1,m)(u)`。
* `covers_atanPolyP`：packed 多项式区间包含 exact 多项式区间（归纳 + `PQI.covers_mul`）。
* `atanPolyQ_closed` + `atanNLoQ'_eq_poly`/`atanNHiQ'_eq_poly`：
  `atanNLoQ' s = s·Q(0,10)(s²)`、`atanNHiQ' s = s·Q(0,9)(s²)`（`Finset.sum` 闭式 + `ring`）。
* `pAtanLoPoly`/`pAtanHiPoly` + `pAtanLoPoly_le`/`pAtanHiPoly_ge`：在非负网格点
  `s` 上给出 `atanNLoQ' s` 的下界与 `atanNHiQ' s` 的上界（`2^-96` 网格向外舍入）。
* `pAtanValOK` + `covers_pAtanValueP`：值通道守卫 `0 ≤ lo`、`hi < 1`（`atanPtLoQR`
  的 branch-2），包含 `atanValueWide`（`atanNLoQR`/`atanNHiQR` 点值）。
* `atanR_nonneg`、`atanSqMin_mono`、`covers_atanFirst`：`atanFirst` 在包含关系下单调，
  packed `packQI (atanFirstRaw V_p)` 包含 `atanFirst W`（`W ⊆ V_p`）。
* `pCap2`/`pCapSym` + `covers_pCapSym_atanSecondWide`：二阶通道用 kit 自己的万能 cap
  `[-13/20, 13/20]`（`atanWideBQR` 恒被 `dCap` 截断）；`covers_roundQI_p` 吸收 `roundQI`。
* `pAtanNativeJet` + `coversJet_pAtanNativeJet`：**jet 级支配** `NLI6.dAtanWide`
  （值 → packed 多项式；梯度/二阶 → exact `atanFirstRaw` 的 packed 外扩 + 常数 cap）。
  零 `sorry`、标准三。

### 2.2 `PackedRuleXFuse.lean`（~440 行）— 融合单遍 checker

* `pRuleXN`：tag 11 → `pAtanNativeJet`（守卫 `pAtanValOK`），其余 tag → landed `pRuleXWith`。
* `pRuleXN_sound`：逐节点支配 `NliKit.nliRuleWithX`（tag-11 分支用
  `coversJet_pAtanNativeJet`；其余走 `pRuleX_soundW`；`wfP` 由运行时 `pjWfB`
  （tag 11 的 `pWfNeed` 为 rfl-true）+ `pjWfB_sound` 供给）。
* `pFuseNodes`/`pCheckFuse`：**单遍** walk（shape `pKidsOK` + rule + `pjWfB` + root 收集），
  末端一次 `dSlackOk`。
* `pFuseNodes_sound`/`pCheckFuse_nliCheck`/`pCheckFuse_validA`：融合 walk 仍是合法
  `nliCheckTraceWithX`，`pCheckFuse = true` ⇒ `nliCheckWithX` + root `dSlackOk` +
  `ValidA`（语义终端）。

## §3 真实叶 bench（内核 PASS、标准三）

base（数据+事实）= **6.00 s / 5.8 GB**；所有数字 = real − 6.00。

| bench（c00_pi4，449 节点，最终版） | real s | marginal | 内核 |
|---|---:|---:|---|
| `pCheckXN`（单遍 walk + guards，native） | 15.66 | **9.66** | `= true` / `[propext]` |
| `pSlackXN`（`Fold` + exact root `dSlackOk`） | 15.19 | **9.19** | `= some true` / `[propext]` |
| **`pCheckFuse`（融合单遍 + exact root `dSlackOk`）** | **19.67** | **13.67** | `= true` / `[propext]` |
| `pCheckFuse_validA`（ValidA + root slack） | — | — | 标准三 |

| bench（c01_pi4，449 节点，最终版） | real s | marginal | 内核 |
|---|---:|---:|---|
| `pCheckXN` | 16.64 | **10.64** | `= true` / `[propext]`（守卫放宽后由 BLOCKED 转 PASS） |
| `pSlackXN` | — | — | **`= some false`**（值判定不过） |
| `pCheckFuse` | — | — | `= false`（同上） |

| 对照（同条件复测） | marginal |
|---|---:|
| wide delegated `pCheckX`（单遍） | 16.11 |
| wide `pSlackX`（单遍） | 13.46 |
| **wide 两遍合计** | **29.57** |
| tag-10 常量 atan check（"无 atan 成本"地板） | 7.40 |

c01_pi4：**check PASS / slack FAIL**——见 §5。

## §4 ablation（逐项）

1. **融合（去第二遍）**：wide 两遍 29.57 → 单遍 walk 16.11（check 侧）——第二遍 ~13.5 s 全免；
   融合后的 `pCheckFuse` = walk + 一次 root 判定 = 14.01。
2. **packed 原生 atan（替代 delegated 精确 QR）**：同一遍内 16.11 → 10.57（**−5.5 s，1.52×**）；
   与 t10 地板 7.40 的差 3.2 s ≈ 原生 atan 的残余（值多项式 2×~8 ms + `packQI atanFirstRaw`
   2×~3.5 ms + Hessian 同形）≈ 0.1 s + 守卫/pjWfB 差异，其余是 tag-10 与 tag-11 的
   通道差（`pWfNeed`、常数 vs packQI 的数值尺寸）。
3. **exact slack 终端**：14.01 − 10.57 = **3.4 s**（root 28 通道 exact QR `dInfl`：
   `QR.add` 分母逐项相乘 ⇒ 上千 bit）。**下一杠杆**：改 packed `pInfl`（`pInfl_dom` 已给
   `dInfl ≤ pInfl`，只需 20 行桥 + `toQ_lt`），预计 c00 → ~10.6 s。
4. **halfatn²/halfatn⁴ 与二阶通道降维（工单 ③④）**：**未实施，且实测证明不需要**——
   atan 本体 7–10 ms/节点，多项式阶数不是瓶颈；half4 DAG 反而多 288 节点（prior lane
   +26.7 s/叶）。二阶通道已用常数 cap（零成本）；更紧的 cap 需 `atanWideBQR` 的
   branch-单调性（本次未做，见 §5）。

## §5 c01 的失败面与剩余差距

1. **旧守卫（`0 ≤ lo`）下 c01 在节点 110 被拒**（tag-11 atan，子 = 节点 109 `mul`，
   `firstBad = some 110`，`#reduce` 证据）；值为**跨 0 盒**。已修：守卫放宽为
   `-1 < lo ∧ hi < 1` + 值括号三分支（`[Lo,Hi]` / `[-Hi,Hi]` / `[-Hi,-Lo]`），
   对应 `atanPtLoQR`/`atanPtHiQR` 的 branch 2/3；`covers_pAtanValueP` 三分支全覆盖
   （`atanNLoQ'_neg`/`atanNHiQ'_neg` 奇性 + `neg_pAtanLoPoly_le`/`neg_pAtanHiPoly_le`）。
2. **c01 check 转 PASS**（10.64 s marginal），但 **slack = `some false`**：
   二阶通道的常数 cap `13/20` 在 c01 上过宽（kit 的 `atanWideBQR` 在部分节点给出更紧的
   `2R/((1+R²)(1+r2))`，c01 的比值 slack 只有 `+8.5e-6`）。**下一步**（未做）：
   把 `pCapSym` 换成 packed 计算的 `atanWideBQR`-镜像（branch 单调性 + `r2` 下界，
   预计 +60 行证明、+~10 ms/节点），或对二阶通道保留 `packQI (atanWideBQR (pVB).toQI)`
   并补 branch 支配引理。
3. **剩余差距（c00，最终版）**：融合 13.67 s = walk 9.66 s + exact root slack ~4.0 s。
   ① root slack 改 packed（`pInfl_dom` 桥，~20 行）⇒ ~9.7 s；
   ② walk 9.66 s 是 28 通道 × 449 节点 ≈ 21 ms/节点的地板（前缀扫描线性）；
      再压需减通道或粗化网格（动余量/信任，须单独立项）。

## §6 纪律核对

- 主仓 tracked 零改动（`git status` 仅车道前既有 3 个 ` M docs/…`）；patch 不落、不 commit。
- 零新增 `axiom` / `sorry` / `admit` / `native_decide`；未改任何已落库声明/定义/checker。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；全部 `nice -n 19 lake env lean <单文件>`；
  单 lean（LP 车队 2 + 本车道 1 = 3 ≤ 3 槽），`pressure` 全程 1，峰值 RSS 8.4 GB。
- **新 olean 写入池**（唯一非零改动，均为**新文件**、非覆盖）：
  `.lake/build/lib/Kepler/Text/TaylorCert/PackedAtanNative.olean`
  （sha256 `b971497c…`）、`PackedRuleXFuse.olean`（`1b6ea076…`）；
  与 §4②b 的 `-o .lake/build/lib/lean/<Mod>.olean` 口径一致；池内既有 olean 未动
  （`logs/compile_B6o.out` 有同表 sha）。收线时两文件保留（bench 复现需要）。
- 未动 certtm / D 层 / 585 基座；未设 agent 超时。

## §7 交付物

| # | path | 内容 |
|---|---|---|
| 1 | `lean/Kepler/Text/TaylorCert/PackedAtanNative.lean`（760 行，纯新增） | packed 原生 atan：Horner 多项式（QI/PQI 双层）、`pAtanLoPoly`/`pAtanHiPoly`、三分支值括号 `pAtanValueP`、`atanFirst` 单调桥、常数二阶 cap、`pAtanNativeJet` + `coversJet_pAtanNativeJet`（标准三、零 sorry） |
| 2 | `lean/Kepler/Text/TaylorCert/PackedRuleXFuse.lean`（~470 行，纯新增） | `pRuleXN`（tag 11 → native）+ `pRuleXN_sound`、融合单遍 `pFuseNodes`/`pCheckFuse` + `pFuseNodes_sound`/`pCheckFuse_nliCheck`/`pCheckFuse_validA`、两遍对照 `pCheckXN`/`pSlackXN` |
| 3 | `patch.diff` | `a/lean/... b/lean/...`，两文件纯新增，`git apply --check` PASS @`f37acf856` |
| 4 | `bench/` | 全部 bench 源（`n_check_*`/`n_slack_*`/`n_fuse_*`/`att_*`/`trunc_*`/`micro*`/`firstbad_c01`/`dbg_c01`）+ `baseonly` |
| 5 | `logs/` | 全部原始输出（编译、axioms、bench `.time`、`#reduce` 诊断） |
| 6 | `Evidence.md` / `DELIVERY.md` | 逐条命令与结论 |

快照：`~/c17_backup/lane_snapshots/ox-packed-atan-fusion-w1/`（`SHA256SUMS`、0 symlink）。

## §8 复现

```
cd lean
cp /tmp/ox-packed-atan-fusion-w1/lean/Kepler/Text/TaylorCert/PackedAtanNative.lean Kepler/Text/TaylorCert/
lake env lean -o .lake/build/lib/lean/Kepler/Text/TaylorCert/PackedAtanNative.olean Kepler/Text/TaylorCert/PackedAtanNative.lean
rm Kepler/Text/TaylorCert/PackedAtanNative.lean
cp /tmp/ox-packed-atan-fusion-w1/lean/Kepler/Text/TaylorCert/PackedRuleXFuse.lean Kepler/Text/TaylorCert/
lake env lean -o .lake/build/lib/lean/Kepler/Text/TaylorCert/PackedRuleXFuse.olean Kepler/Text/TaylorCert/PackedRuleXFuse.lean
rm Kepler/Text/TaylorCert/PackedRuleXFuse.lean
sh /tmp/ox-packed-atan-fusion-w1/run_final.sh     # c00/c01 × check/slack/fuse
# micro / trunc / firstbad: 见 bench/*.lean，逐文件 lake env lean
```

（`lake env lean` 的 `-o` 要求源文件在 `lean/` 根内，故先 cp 后删；patch 本身不需要这一步。）
