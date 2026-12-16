# ContraFan W4 交付报告（原子接线收官：LEMMA_4_POINTS_FINAL 转净）

- 车道：ContraFan 四点链 Wave-4（Lane S）。工作区 /tmp/p4pD（APFS 克隆）。
- 基线：ContraFanDeep.lean md5 160e678f4e7a5c3a156e57f122f6d5c9（= W3 交付副本，
  3,998 行，动手前已核验）；ContraFan.lean md5 54040b35faf749380ce45860b0d1645a
  （1,068 行）。备份 /tmp/origContraFanDeep.lean、/tmp/origContraFan.lean。
- 白名单：双文件（编排者特批）。`git status --porcelain` 实证仅两 lane 文件
  Modified，其余全净。
- 验收：
  - 收笔终查（闸门同款，带锁、自然退出）：
    `lock_build nice -n 19 lake build Kepler.Text.ContraFan Kepler.Text.ContraFanDeep`
    → **EXIT=0，0 error，"Build completed successfully (8693 jobs)"**
    （/tmp/w4_gatebuild1.log；8693 = W3 的 8692 + 新终件 1 job）。
  - axiom 探针（/tmp/axprobe_w4.lean，`lake env lean`，0 error）——四目标全部
    **[propext, Classical.choice, Quot.sound] 标准三**：
    - `Kepler.Text.ContraFan.LEMMA_4_POINTS_FINAL`（接线目标）
    - `Kepler.Text.ContraFan.CKQOWSA`（章 capstone）
    - `Kepler.Text.ContraFan.contraveningFanTl`（TameLp/LpSemantics 消费点）
    - `Kepler.Text.ContraFanDeep.cf4_LEMMA_4_POINTS_FINAL`（W4 终件真身）

## 0. 接线动作（ContraFan.lean diff 全摘要，对备份共 +3/−1 行）

1. :43 新增一行 import：`import Kepler.Text.ContraFanDeep  -- W4：…（其闭包
   {Geom.Aff, PackingAuto2, IneqClosureDefs} 均不 import 本模块，无环）`
   （插入非删改；闭环实测：ContraFanDeep 先建后 ContraFan 一次过，无环路）。
2. :613 唯一删行 = `  sorry`（bare，无行尾注记）；原位替换为两行装配：
   ```lean
   exact Kepler.Text.ContraFanDeep.cf4_LEMMA_4_POINTS_FINAL hb1 hb2 hb3 hb4 hd13l hd24l
     hd12 hd14 hd23 hd34 hd13 hd24
   ```
   **陈述（:606-612）逐字冻结**，未动。零其他删行/改行。
3. 未触碰项（有意保留，见 §4）：:32/:511/:601 三处注释性 sorry 字样与
   :599-604 docstring 的"DISCHARGES：骨架占位"陈旧注记——硬性纪律只允许删
   :613 一行，docstring 改写有闸门 dels-扫描风险，留给编排者一句话刷新
   （DELIVERY W3 §5 亦将其列为编排者动作）。

## 1. 填证清单

| # | 定理 | 文件:行 | HOL 锚点 | 证法 |
|---|---|---|---|---|
| 1 | `cf4_LEMMA_4_POINTS_FINAL`（公开终件） | ContraFanDeep.lean:4001-4058（交付后） | `LEMMA_4_POINTS_FINAL`（CKQOWSA_4.hl:4093-4096） | 陈述照 ContraFan.lean:605-612 逐字（假设面 12 条：annulus×4、hd13l/hd24l、六对 ≥2）。`ext p` 双向：⊂ 侧 `rintro ⟨hp1,hp2⟩`+`show p = 0`+`by_contra` 后四步装配到 False；⊃ 侧 `rintro rfl` 后以 `affGe_0_2_char` 零系数见证给 `0 ∈` 双锥。四步装配（W3 交付 §5 的顺序，签名强制）：①`cf4_cone_inter_imp_segment_conv`（非零点 p + h13/h24 由 dist ≥ 2 导出）⟹ segment∩凸包形（WLOG 对换内含）；②`cf4_rotation_2_full` ⟹ ‖·‖ 恰 2 + 四交叉距原值保持 + 穿锥形；③`cf4_rotation_1_full` ⟹ 四交叉距恰 2（`by rw [haXX]; exact hwXX` 四处原值桥接）；④`cf4_4_points_contradiction` 收口（**hd32 `dist b3 w2 = 2` 经 `dist_comm` 定向**，即 Q 线 §5 预警处；hn1/hn3 经 `.trans` 链 ‖b1‖=‖a1‖=2）。|

装配顺序勘误：任务书括号内写 `…→ cf4_rotation_1_full → cf4_rotation_2_full → …`，
实际按 W3 交付 §5 顺序 `cone_inter → rotation_2_full → rotation_1_full →
contradiction` 装配——rotation_2_full 的输入是凸包形、输出锥形，rotation_1_full
输入锥形，签名强制此序。**第一遍即 0 error（ContraFanDeep 侧），接线一次成。**

## 2. 剩余 sorry

- ContraFan.lean：1 → **0**（:613 清偿；余 3 处 sorry 字样均在注释/docstring，非战术）。
- ContraFanDeep.lean：0 → 0（纯追加 +61 行，diff 0 删改）。
- **ContraFan 全模块（两文件）归零。e2e 直源 −1**（ContraFan.lean:613 为 W3 账面
  最后一条直源 sorry，W3 交付 §2 明载）。

## 3. 三分类统计

- 机械未填：0。卡桥或外部锚：0。疑似假陈述：0。

## 4. 陈述问题清单 / 移交注记

无陈述问题。两条移交注记：

1. **docstring 刷新**（编排者一句话动作）：ContraFan.lean:599-604 的
   "DISCHARGES：骨架占位（sorry）… 后续轮次移植"已陈旧，建议改写为指向
   `Kepler.Text.ContraFanDeep.cf4_LEMMA_4_POINTS_FINAL`（W4 未动以保 :613-唯一删行
   纪律；本 lane :32 头注 "仍 sorry" 同理）。
2. **下游转净（凭消费链 + 标准三推得，闸门 GATE_ROOTS 机检背书）**：
   `fan7_4_0`（ContraFan:930）直套 LEMMA_4_POINTS_FINAL → fan7_4_1_* → fan7_4_2 →
   ESTD_fan7 → CKQOWSA(:1056) → contraveningFanTl(:1066)；TameLp:803
   `contravening_fanTl`、:829 `contravening_lp_fan` 为二行转发；主仓
   LP/LpSemantics.lean:71 `contraveningLpFan` 直引 `ContraFan.contraveningFanTl`。
   本克隆快照无 LpSemantics.lean（主仓在快照后新增），故 TameLp/LpSemantics 两侧
   未本机重建——闸门 GATE_ROOTS 覆盖之；预期 `#print axioms` 均标准三。

## 5. 给下一波的上下文笔记

- **接线坑（新）**：`open Kepler.Text` 不含嵌套 namespace 成员——ContraFan.lean 里
  引 `Kepler.Text.ContraFanDeep.cf4_*` 必须**全限定**，裸名/`ContraFanDeep.` 前缀
  报 unknownIdentifier（前者实测，后者推论）。且 `lake env lean` 对"依赖模块新加
  声明"必假报 unknownIdentifier（旧 olean）——先 `lake build` 依赖再 env 自查，
  build 才是权威。
- 错误格式新例：`error(lean.unknownIdentifier):`（§5.3 CF-4b 条已录，自查 grep
  须用裸 `grep -nE "error"` 兜底——本轮 iter2 即靠它抓住，双格式 `(^|[ :])error:`
  计数为 0 假绿一例）。
- ContraFanDeep.lean 现含 11 个公开 `cf4_*` 件 + W4 终件，全部无 sorry；下游任何
  链（TameLp 反例通道）可安全直引 `Kepler.Text.ContraFan.LEMMA_4_POINTS_FINAL`。
- 编译开销：ContraFanDeep 单文件 env-lean ~3 分钟；带锁 build 双模块 ~5 分钟
  （缓存全热，仅两模块重建）。
