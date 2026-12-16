# DELIVERY — fanchain-w1（W1 波：LocalAuto11 `PROPERTIES_OF_FAN_IN_B_SY_p11` 填体）

日期：2026-10-28。主仓 ~/repos/kepler-conjecture-lean4 tracked 零改动
（全程只读；收尾复核 `git status --porcelain` = 0）。基线 HEAD 65e8e270（kit a/b 与
当前工作树内容 byte-identical，f5e899f5 上游落库未触本件，见 Evidence §0）。

## 1. 交付物（$S/fanchain-w1/）

| 文件 | 内容 |
|---|---|
| kit-fw1.diff | 单文件 LocalAuto11.lean 补丁；+36/−2（净 +34 行）；头形 `--- a/lean/Kepler/Text/LocalAuto11.lean` / `+++ b/lean/Kepler/Text/LocalAuto11.lean`（grep 自检过） |
| Evidence.md | HOL↔Lean 步骤对照、探针与 EV32 日志、冻结/卫生核、GATE_ROOTS |
| DELIVERY.md | 本件 |

scratch（/tmp/fanw1/）：kit/a、kit/b（完整文件对）、LA11_verify.lean、
LA11_baseline.lean、att.lean、att.log/out、ev32_1.log/out、ev32_base.log/out、
inspect*.lean、kit-fw1.diff。

## 2. 落库清单

1. `git apply`（或 patch）kit-fw1.diff → lean/Kepler/Text/LocalAuto11.lean；
2. 重建 olean（lake 侧，本车道禁 lake 未执行）：`Kepler.Text.LocalAuto11` 及其下游
   （唯一 importer `Kepler.Text.LocalConcl` → Assembly 链）；
3. 复跑归因探针（Evidence §1 att 形），预期：`SORRIED 0`（原 TOTAL 244/SORRIED 1
   出清本根）；全锥 map 的 LocalAuto11 死代码根减一（本根原不在全锥 SORRIED 节，
   属 LA23 链启用后的预置件账面，与 recon W1 行一致）。
4. W2（LA9 `INJ_ROW_B_SY_p9`/`INJ_B_SY_p9` + G1 桥）可直接接力：本件已是
   PROPERTIES 无 sorry 状态，LA9 +import LocalAuto11 后零障碍。

## 3. EV32 验证实账（W1 完成判据，全数达标）

- 整文件 standalone 编译（HEAD 拷贝 kit b + 尾追
  `#print axioms Kepler.Text.PROPERTIES_OF_FAN_IN_B_SY_p11`）：**RC=0**；
- 公理面 = `[propext, Classical.choice, Quot.sound]`（标准三，无 sorryAx）；
- 基线对照：HEAD 同法 RC=0、公理面含 sorryAx、sorry 警告 26 → 填体后 25
  （python 位移集合比对：恰缺基线 :1489 一条，其余逐位相同，零新增警告）；
- 归因探针 att（recon pC 复现）：TOTAL 244 / SORRIED 1 = 自身 / AXIOMS 0（叶确认）。

## 4. 预算实账

- 工具调用：发车至交付 ≈ **45 次**（上限 100）；中途简报阈值 50 未触。
- 墙钟：≈ 1 小时（上限 2h）；探针串行 + nice -n 19，主编译 2 发（基线/填体）各
  数分钟，与其余车道无并发冲突。
- Lean 体量：净 +34 行（证明体 26 行 + 服务引理 fw1_row 5 行 + docstring 5 行，
  含空行），低于估 40–80 的下沿 —— recon「浅件」判定实测成立。

## 5. 诚实边界

(a) **docstring 非逐字**：定理签名行逐字冻结（diff 验证），但原 docstring 末行被
改写以追加 HOL 证明形注记（纯注释、零形式影响）。若编排者要求连注释也逐字，
可退回原 docstring 重出 kit（5 分钟内）。
(b) **锥面探针未复跑**：落地态的 `SORRIED 0` 复跑需重建 olean，本车道禁 lake，
故以 EV32 standalone（工单 W1 判据原文）为完成判据；olean 重建后按 §2.3 复核。
(c) **HOL 中段簿记未逐行移植**：TECOXBM 原证明的 convex_local_fan/local_fan 剥离
与 MOD 四分支未移植 —— 前者按 recon Evidence §5 的文本级结论（末步组合器只吃
CONDITION1 + 条款 2）判定为 ℕ 分支簿记噪声，后者被 `Fin k` 索引整体吸收
（FIDELITY §C 已审平移）。实证支撑：更少前提证同陈述（陈述 FAITHFUL 已审）
编译通过 + 公理面标准三。**回退通路**（recon 已备）：若下游 W2+ 波发现本件另有
深坑，按 TECOXBM 原证明补 Local_lemmas 深件再扩前提。
(d) `hk : 2 < k`、`hvbody.1`（ballAnnulus）、`hvbody.2.2`（CONDITION2）在本件证明
中未动用（HOL 末步同样未吃这些）；陈述冻结故保留在签名里。

## 6. GATE_ROOTS

主 = `Kepler.Text.LocalConcl`（LocalAuto11 唯一 importer，grep 实证）；本波零
编辑其陈述。建议编排者在 olean 重建后以 LocalConcl + att 双探针收 W1 账。
