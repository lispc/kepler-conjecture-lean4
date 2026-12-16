# DELIVERY — `ox-bprime-residual-w1`

> 车道 2026-12-05（编排者派发，用户明批「批」）。目标：实现 B′ 成本路径的两个设计增量
> （① 融合末端 root slack 改 packed；② c01 二阶通道 cap 收紧）并实测。
> 工作目录 `/tmp/ox-bprime-residual-w1/`；主仓 tracked **零改动**（patch 不落、不 commit；
> 仅 4 个**新** olean 写入 `.lake/build/lib/lean/Kepler/Text/TaylorCert/`，见 §6）。
> 快照 `~/c17_backup/lane_snapshots/ox-bprime-residual-w1/`（`SHA256SUMS`、0 symlink）。
> 基线 HEAD `62c1e7112`；Lean 4.32.2；池只读；单 lean、`nice -n 19`；无 `lake build` /
> `auto_gate.sh` / 地图仪器；未设 agent 超时；未动 certtm / D 层 / 585 基座。

## §0 判词：**GO**

**对象**：`nliOx3q1h_n1_i30` 真实叶 `c00`/`c01` 的 `pi4` 449 节点 Jet6 DAG + 当前内核
evaluator + 新增的三个 packed 组件（`pSlackOk` / `pAtanNativeJetT` / 静态 `wfP` 的
tag-11 通道）。

| GO 条件 | 结果 |
|---|---|
| c00 `pCheckFuseTPS` PASS | **PASS**（`= true`，`[propext]`） |
| c00 marginal ≤10.0 s | **9.77 s**（base 5.91；base 6.00 口径 **9.68 s**） |
| c01 slack PASS | **PASS**：`pSlackXNTS = some true`（9.78 s），`pCheckFuseTPS = true`（9.87 s） |
| 新定理标准三 / 零 sorryAx | **全部 `[propext, Classical.choice, Quot.sound]` 或子集**，零 `sorryAx` |
| ≥2 条内核负控 | **4 条**（`[propext]`，零 sorry），见 §5 |

**在飞基线（同条件复现，`logs/base_fuse_c00.*` / `logs/base_slack_c01.*`）**：
landed `pCheckFuse` c00 = 19.89 real → marginal **13.98**（与上车道 13.67 同量级）；
landed `pSlackXN` c01 的 `= some true` 被内核**证否**（即 `some false`，−6.22e-5）。

## §1 三个成本机制与实测（base = 5.91 s / 5.82 GB，`logs/t_base.time`）

### 1.1 最终 checker（静态 tag-11 有效性 + tight 通道 + packed 终端）

| bench | real s | marginal | 内核 |
|---|---:|---:|---|
| **`pCheckFuseTPS` c00** | **15.68** | **9.77** | **`= true` / `[propext]`** |
| **`pCheckFuseTPS` c01** | **15.78** | **9.87** | **`= true` / `[propext]`** |
| `pSlackXNTS` c00（两遍） | 15.61 | 9.70 | `= some true` / `[propext]` |
| `pSlackXNTS` c01（两遍） | 15.69 | 9.78 | **`= some true`** / `[propext]` |
| `pCheckXNTS` c00 | 10.63 | 4.72 | `= true` |
| `pCheckXNTS` c01 | 10.82 | 4.91 | `= true` |

### 1.2 三个增量的分解（c00，融合单遍）

| 变体 | real | marginal | 说明 |
|---|---:|---:|---|
| landed `pCheckFuse`（exact `dSlackOk`、runtime tag-11 `pjWfB`） | 19.89 | 13.98 | 基线 |
| `pCheckFuseP`（landed 规则 + **packed 终端**，runtime `pjWfB`） | 19.44 | 13.53 | 增量① 单独：**−0.45 s** |
| `pCheckFuseTP`（**tight 通道** + packed 终端，runtime `pjWfB`） | 19.39 | 13.48 | 增量①+②：−0.50 s |
| unsound probe：去掉 tag-11 `pjWfB`（无证明，仅测上限） | 15.64 | 9.73 | 证明增量③的收益 |
| **`pCheckFuseTPS`**（tight + packed 终端 + **静态 tag-11 `wfP`**） | **15.68** | **9.77** | **GO 线** |

### 1.3 成本归因（**勘正上车道**：exact slack 的 3.4–4.0 s 不是 QR 算术）

c00 融合 walk 逐项强制 root 通道（`t_fold_p_c00` = 16.16 → 10.25 walk）：

| 终端访问 | real | marginal | 相对 walk |
|---|---:|---:|---:|
| 仅 value 通道 | 16.29 | 10.38 | +0.13 |
| `pSum2`（6 个 g 通道） | 17.23 | 11.32 | +1.07 |
| `pErr`（21 个 Hessian 通道） | 19.33 | 13.42 | **+3.17** |
| 完整 `pInfl`（packed 终端） | 19.44 | 13.53 | +3.28 |
| exact `dSlackOk` | 19.89 | 13.98 | +3.73 |

⇒ **终端成本的 95% 是 Hessian 通道的惰性重展开**（`PJet` 的 g/e 是函数，root 每次访问
按通道重走子树），只有 ~0.45 s 是 `QR` 精确算术。因此 packed 终端单独只省 0.45 s；
≤10 s 的真正杠杆是**去掉 13 个 tag-11 `pjWfB`**（runtime 有效性测试每次强制 28 个通道），
这由 tight jet 的**符号有效性证明** `wfP_pAtanNativeJetT` 实现（`pWfNeedT 11 = false`）。
上车道 DELIVERY §5 的「exact root slack ~4.0 s」归因需要 ERRATA（见 §7）。

## §2 增量①：packed root slack

`PackedFusePack.lean`（164 行，纯新增）：

* `pSlackOk wp X := (pInfl wp X).lt X.v.lo`（PInt 定点，`2^-96`）。
* `pSlackOk_sound`：`w ≤ wp`、`0 ≤ w`、`wfP X` ⇒ `dSlackOk w X.toJet`。
  桥 = `pInfl_dom`（`dInfl ≤ pInfl`）+ `PInt.toQ_lt` 反向 + `PJet.toJet_v_lo`。
* `pCheckFuseP`（packed 终端的融合 checker）+ `pCheckFuseP_nliCheck` /
  `pCheckFuseP_validA`（复用 `pFuseNodes_sound`，只换终端）。
* `pSlackXNP`（两遍 ablation，packed 终端）。

测量：c00 融合 13.98 → **13.53**（−0.45 s）；c00 两遍 `pSlackXNP` = 9.54（`some true`）；
c01 两遍 `pSlackXNP` = **`some false`**（9.77 s）——旧 cap 的缺口与增量①无关，
由增量②修复。

## §3 增量②：tight 二阶通道（packed `atanWideBQR` 镜像）

`PackedAtanTightNative.lean`（552 行，纯新增）：

* `pR`（packed `max|lo||hi|`，格点精确）、`pSqMinLo`（`atanSqMin` 的格点下界：
  packed 盒跨 0 → 0；正/负定 → 近端点的 floor 平方）。
* `pQuotUp`（`ceil(a·2^S/b)`，一次 `Int` 乘 + 一次 `Int.ediv`）、`pMulLo`（floor 点积）。
* `pWideB`：**与 kit 同分支**的 packed 镜像
  `if R_p ≤ 1 then min(⌈2R_p/((1+R_p²)(1+r2_p))⌉, 13/20) else min(⌈1/(1+r2_p)⌉, 13/20)`。
* `le_pWideB`：`atanWideBQR V ≤ pWideB (pR Vp) (pSqMinLo Vp)`，覆盖 kit 的
  le/gt × packed 的 R≤1/R>1 四种组合（`atanR_mono` / `atanSqMin_mono` 给 `R_e ≤ R_p`、
  `r2_p ≤ r2_e`；`2R ≤ 1+R²` 给 "tight ≤ inv"）。
* `covers_pCapTight_atanSecondWide` + `pAtanNativeJetT` +
  `coversJet_pAtanNativeJetT`（**`pAtanNativeJet` 未改**；value/gradient 通道逐字复用）。
* **`wfP_pAtanNativeJetT`**：tight jet 的符号有效性（value 通道 = `covers_pAtanValueP`
  + `validQI_atanValueWide`；g/e = `wfI_mul`/`wfI_add`）。这是增量③的证明基础。

测量：c01 slack `some false` → **`some true`**（A/B 干净：`pSlackXNP` 仍 `some false`，
`pSlackXNTS` 转正）；c00 无回归。tight 通道的算术成本在噪声内（±0.1 s）。

## §4 增量③（达标必需，工单未列）：去掉冗余的 tag-11 `pjWfB`

`PackedFuseTight.lean`（682 行，纯新增）在 tight 规则之上加：

* `pWfNeedT`：tag `11` → `false`（符号 `wfP`），其余沿用 landed `pWfNeed`；
* `pRuleXNT_soundS`：tag-11 分支用 `wfP_pAtanNativeJetT` 替代 `pjWfB` 义务；
* `pFuseNodesTS` / `pCheckFuseTPS` + `pFuseNodesTS_sound` /
  `pCheckFuseTPS_nliCheck` / `pCheckFuseTPS_validA`；
* 两遍 ablation `pCheckXNTS` / `pSlackXNTS`。

测量：`pCheckXNTS` 10.63/10.82（4.72/4.91 marginal，证明 13 个 `pjWfB` 是 walk 的主体）；
`pCheckFuseTPS` 9.77/9.87；`pSlackXNTS` 9.70/9.78（c01 `some true`）。

## §5 内核负控（`PackedAtanTightNeg.lean`，112 行，`decide +kernel`）

| 负控 | 内容 | 内核 |
|---|---|---|
| `neg_cap_too_small` | 常数 cap `1/2` 不含 `atanSecondWide (t=1/2)`（kit 值 16/25=0.64） | `= false`，`[propext]` |
| `neg_floor_quotient` | tight 商改 floor 舍入 → 在 `t=1/2` 被拒（16/25 不在格上） | `= false`，`[propext]` |
| `neg_no_R_branch` | 去掉 `R>1` 的 inv 分支（branch-free `min(tight,cap)`）→ 在 `t=2` 被拒（kit 0.2 vs tight 0.16） | `= false`，`[propext]` |
| `neg_slack_weight_direction` | `wp=0 < w=1` 时 packed slack `true` 而 kit `dSlackOk false`（`w ≤ wp` 假设是必需的） | `= true ∧ = false`，`[propext]` |

## §6 纪律核对

- 主仓 tracked 零改动（`git status --short` 空）；patch **纯新增**（4 文件，
  `a/lean/... b/lean/...`，`git apply --check` PASS @`62c1e7112`）。
- 零新增 `axiom`/`sorry`/`admit`/`native_decide`（`rg` 扫描 4 文件仅命中注释文字）。
- **新 olean 写入池（唯一非零改动，均为新文件、非覆盖）**：
  `PackedFusePack`（sha256 `336387f0…`）、`PackedAtanTightNative`（`06d696ff…`）、
  `PackedFuseTight`（`f6a1862f…`）、`PackedAtanTightNeg`（`b430fea1…`）；
  池内既有 olean 未动。全部 `lake env lean -o …` 单进程、`nice -n 19`。
- 并发：本车道任意时刻 ≤1 lean（LP 车队 2 常驻，全局 ≤3）；`pressure` 全程 1；
  峰值 RSS 8.42 GB（c01 fused bench），4 个编译峰值 ≤5.82 GB。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；未设 agent 超时；未动
  certtm / TM3 / Mono* / D 层 / 585 基座。

## §7 ERRATA（对上车道 `ox-packed-atan-fusion-w1`）

1. **「exact root `dSlackOk` ≈ 4.0 s = QR 算术」不成立**。实测（本车道 §1.3）：终端
   3.73 s 中 ~3.17 s 是 **Hessian 通道（21 个 e 通道）的惰性重展开**，QR 算术只占
   ~0.45 s（packed 终端实测省 0.45 s：13.98 → 13.53）。
2. **「root slack 改 packed ⇒ ~9.7 s」的推断因此不成立**（实测 13.53）；≤10 s 需
   同时去掉 tag-11 的 runtime `pjWfB`（符号 `wfP`，增量③），实测 9.77。
3. **walk 9.66 s 的分解**：本条件 `pFuseNodes` walk-only = 10.25 s；其中 13 个
   tag-11 `pjWfB` 是主体（去掉后两遍 check 10.35 → 4.72）。

## §8 未测边界

- 只测 `n1_i30` c00/c01 的 `pi4` 449 节点；`half4`（737 节点）与其他债务叶未测。
- tight 通道的算术成本未单独隔离（13 节点，<0.1 s，落在噪声内）。
- 未测 `t_slackXNP`/`pSlackXNT` 之外的 c01 计时变体（c01 无时间目标）。
- 未对最终 checker 做半规模/其他 DAG 的负控（负控为合成小盒，见 §5）。

## §9 交付物

| # | path | 内容 |
|---|---|---|
| 1 | `lean/Kepler/Text/TaylorCert/PackedFusePack.lean`（164 行） | `pSlackOk` + `pSlackOk_sound` + `pCheckFuseP`/`pSlackXNP` + 终端定理 |
| 2 | `lean/Kepler/Text/TaylorCert/PackedAtanTightNative.lean`（552 行） | packed `atanWideBQR` 镜像 + `pAtanNativeJetT` + dominance + `wfP_pAtanNativeJetT` |
| 3 | `lean/Kepler/Text/TaylorCert/PackedFuseTight.lean`（682 行） | tight 规则/融合 walk/静态有效性 walk + 全部 soundness + 两遍 ablation |
| 4 | `lean/Kepler/Text/TaylorCert/PackedAtanTightNeg.lean`（112 行） | 4 条内核负控 |
| 5 | `patch.diff` | 4 文件纯新增，`git apply --check` PASS @`62c1e7112` |
| 6 | `bench/` | 基准数据文件（自上一车道复制）+ 全部新 bench（`t_*`/`s_*`/`p_nwf_*`） |
| 7 | `logs/` | 全部原始输出（编译、axioms、bench `.time`、olean sha） |
| 8 | `Evidence.md` / `DELIVERY.md` | 逐条命令与结论 |

快照：`~/c17_backup/lane_snapshots/ox-bprime-residual-w1/`（`SHA256SUMS`、0 symlink）。

## §10 复现

```
cd lean
for m in PackedFusePack PackedAtanTightNative PackedFuseTight PackedAtanTightNeg; do
  cp /tmp/ox-bprime-residual-w1/lean/Kepler/Text/TaylorCert/$m.lean Kepler/Text/TaylorCert/
  lake env lean -o .lake/build/lib/lean/Kepler/Text/TaylorCert/$m.olean Kepler/Text/TaylorCert/$m.lean
  rm Kepler/Text/TaylorCert/$m.lean
done
# 或 git apply /tmp/ox-bprime-residual-w1/patch.diff 后同上编译（不需要 cp/rm）
nice -n 19 lake env lean /tmp/ox-bprime-residual-w1/bench/t_base.lean          # base
nice -n 19 lake env lean /tmp/ox-bprime-residual-w1/bench/s_fuse_c00.lean      # GO: 9.77
nice -n 19 lake env lean /tmp/ox-bprime-residual-w1/bench/s_fuse_c01.lean
nice -n 19 lake env lean /tmp/ox-bprime-residual-w1/bench/s_slack_c01.lean     # some true
```
