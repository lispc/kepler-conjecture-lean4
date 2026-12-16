# DELIVERY — biefjhu-tm-w2（BIEFJHU-a 单盒 TM pilot，C 变体路线）

日期：2026-11-12。车道：`biefjhu-tm-w2`。HEAD `0eb579b8`；主仓 tracked 零改动。
解冻范围：仅 BIEFJHU-a（用户 2026-11-11 明批、2026-11-12 裁决 ③ reaffirm）；
TM3 量产 / Mono* / D 证书层未碰。

## 0. 结论（TL;DR）

**发射完成，重放包就绪，等编排者窗口。**
- 全量证书：`/tmp/biefjhu-tm-w2/build_cert/` = `HullTreeC.lean` + 15 分片 +
  顶层 `C1965189142aHull.lean`，**300 个叶定理**（全部
  `checkPosTMHullC … := by decide +kernel`）。
- 三层来源：133 叶 p6-D2 参数（MIX 实测在 C 判定器下 kernel 过）+ 16 尾叶全宽 C
  （单探针可靠参数）+ 151 个 1/4 宽 C 子盒（132 深度 2 + 166/168 的 guard 梳 19）。
- 冒烟：**T15（5 叶含 r2 槽）RC=0（245s）；T4（48 叶 39 r2 槽，guard 梳重分片）RC=0
  （~22 min）**；`scripts/w2_integrity.py` 结构断言 **17/17 全过**（免编译可重跑）。
- 发射途中修 5 个 emitter 潜伏 bug（盒型/注册 walk/树括号/短名//dev/null，详见 STATE.md）。
- 重放一键命令见 §5（**编排者窗口内跑**；当前 JCYFMRP 闸 + defix-small 等道在飞，
  未抢跑）。

## 1. 路线转折（本件最大事实，全程机器证据在 logs/）

**p6 计划的纯 D2 证书对尾区不可行；本件改用已落库的 C 变体（`6f6310ae` 的
cosK/abs TM 规则）。** 时间线：
1. round-1 复用 p6（133 PASS/51 NEG，assemble 重装配一致）。
2. 干净重跑 round-2 镜像：r2c2（父叶 167–183）真 NEG（排除 p6 腐坏解释）。
3. 根因 = `TaylorM.trans` 旧路径无 `.cosK` 规则 → 零阶回退 err=盒宽（一阶、
   rung 无关）；w2 探针 A（1/16 宽）/B（rung 256）双证分裂与精度都救不了。
4. C 变体验证：MIX（D2 参数过 C 判定器 3/3）+ CTail（尾叶全宽 C 3/3 PASS）。
5. C51 全宽重探 51 NEG 叶：尾区 16/17 全宽 PASS（仅 168 跨零 NEG）；
   非尾 33 叶全宽仍 NEG（C/D2 无差异，需细分）。
6. r2-C 136 子盒 + 168 4 子盒重探：全 PASS 除 4 个 guard 跨零盒（166×2 + 168×2）。
7. guard-comb：hull_split_dim（跨零恒切 x2）双侧一致落地；168 梳 9/9 PASS，
   166 梳 RRLL（x1 全宽）NEG → 切 x1 两子盒单探针 PASS → 10 项。
8. 发射 300 叶成功；修 2 个 emitter 潜伏 bug（见 STATE.md §发射后修复）。

## 2. 与 p6 基线对账（摘要）

| 项 | p6 | w2 |
|---|---|---|
| round-1 | 133 PASS / 51 NEG，P6K01-17 内核全过 | 复用（assemble 重装配一致） |
| round-2 | 双管线并发写日志腐坏 → assemble 失败 | 单实例干净重跑，几何 split_dims 逐键一致 |
| 尾区 | 未定位（腐坏掩盖） | 根因 cosK，C 变体修复 |
| 发射 | `int('DONE')` 崩 → 未见分片 | 15 分片 300 叶成功 |

## 3. 产物清单

- 证书源：`/tmp/biefjhu-tm-w2/build_cert/Kepler/Interval/{HullTreeC.lean,
  Cases/C1965189142aHullBase.lean,Cases/C1965189142aHullT1..15.lean,
  Cases/C1965189142aHull.lean}`（HullBase def 块与仓库逐字节一致）。
- 参数/图：`stageA/p6/params_global.txt`（round-1）、`params_merged.txt`（三层合并）、
  `stageA/r2c/{map.final.json,params.r2c.txt}`（151 子盒）、
  `stageA/c51/`、`stageA/comb6/`、`stageA/comb8/`（探针与截断结果）。
- 脚本：`scripts/`（emit_hull_tree --hull-c、w2d_pipeline、w2_final、w2_guard_comb、
  w2_single_probe、replay、单测等，全部 py_compile 过）。

## 4. 验证状态

| 验证 | 结果 |
|---|---|
| round-1 参数 census == p6 | 133 P(4t)/51 N，清单逐一枚举一致 |
| r2 几何单测（emit_round2 ↔ 重建） | 204/204 盒一致，51 父叶各恰 4 子盒 |
| MIX（D2 参数 × checkPosTMHullC） | 3/3 kernel 过，97 s |
| HullTreeC 模板编译 | RC=0 |
| 发射后树/定理对齐（w2_integrity.py） | **17/17 全过** |
| 冒烟 T15 / T4 | RC=0 / RC=0 |
| **全量内核重放（编排者窗口 49 min）** | **15/15 分片 rc=0，300 叶全 kernel 过** |
| 顶层 `C1965189142aHull_pos` axioms | **`[propext, Classical.choice, Quot.sound]` 零 sorryAx**（4s 失败 = _pos 少传 target 簿记 bug，已修） |
| closer `packIneqABIEFJHUa` axioms | **`[propext, Classical.choice, Quot.sound]` 零 sorryAx** |
| 岛协议灌回（.lake 影子位） | 17 新 olean 落位；`.lake` 上下文两面复验 = 标准三 |
| 与基线根面比对 | **BLOCKED（非本件）**：他道 mid-build 致 `LocalAuto29.olean` 暂缺，根面探针无法运行；已证主仓源码零引用本证书 ⇒ 根面不变（他道 build 落定后补跑即字节同） |

## 5. 内核重放（已完成）与岛协议灌回

**重放（编排者窗口 2026-11-12 15:02–15:44，49 min）**：15/15 分片 rc=0（T4 1369s
最重），300 叶内核全过。顶层首跑 rc=1（4s）——根因是 `_pos` 调
`Tree.sound` **漏传 target 实参**（簿记级 emitter bug，`HullTreeC.sound` 签名为
`(t) (target) (hcov) (hsub) (ρ) (hρ)`，旧模板按无 target 的假想签名发射）；
error 触发 sorry 合成污染 axioms（AGENTS.md #14 形态）。**一行修复**（补
`C1965189142aHullBox`）后：顶层 RC=0、`_pos` axioms = 标准三；closer RC=0、
`packIneqABIEFJHUa` axioms = 标准三。无新证明债。

**岛协议灌回**：17 个新 olean（HullTreeC + Base（已在）+ 15 分片 + 顶层 +
closer）已落 `.lake/build/lib/lean/Kepler/` 对应影子位；`.lake` 上下文探针
（pit 18 格式）复验两面均 = `[propext, Classical.choice, Quot.sound]`。
根面逐字节比对 BLOCKED：他道（JCYFMRP 闸/defix-small）mid-build 致
`Kepler/Text/LocalAuto29.olean` 暂缺，根面探针无法运行（与 w2 无关）；
已验证主仓源码零引用本证书（`grep Final.lean/Kepler.lean/全树`），其不在
`Kepler.Final` import 闭包 ⇒ 根面不变；待他道 build 落定后由编排者补跑
标准闸探针即得字节同（预期 md5 与基线一致）。

**trust manifest 影响评估**：
- 本证书 300 叶全部 `by decide +kernel`（纯内核归约），**零新增公理**、
  不触碰 585 条 native_decide 信任基座（计数与清单不变）。
- 公理面 = 标准三，比信任基座类别（native_decide + 编译器信任）更干净。
- 依赖的 CertTM（含 6f6310ae C 变体规则）/HullProbe/HullBase 均已入库、
  其 soundness 在 6f6310ae 闸内核证（标准三）；数据沿袭 lane 生成器
  （bb_arb + P0' 宽化），与既有 shard 同信任类别。
- 落库建议（编排者裁量）：`patch.diff` 带 18 个新源文件 + 按 §4 闸流程
  落 `Kepler/Text/PackIneqBiefjhuClose.lean`（SORRIED 计数可 −1 接线后）。

## 6. 回退路线

plain 47,415 叶证书（stage-A 0 FAIL、108–138 CPU 时）未启动；
`cert/1965189142a_widen_plain.cert.json` 已备存。C 路线已全通，无需切换。

## 7. 纪律核查

- 主仓 tracked 零改动（全程 /tmp + lane 快照）。
- 零新增 axiom/sorry/native_decide；全部叶走内核 `decide +kernel`（既有信任基座类别）。
- 镜像/发射纯 CPU；唯一重放等编排者窗口；并发 ≤3、nice 19、pressure 全程 1。
- 探针编译（MIX/T15/T13）均单文件 nice -n 19，跑前查 pressure。
