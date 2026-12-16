# DELIVERY — w1asm-w2（波 1 修订施工图 + 落库 kit）

- 车道：w1asm-w2 ｜ 基线：主仓 `8c451a6d`（twinprobe-w1 入档后）
- 输入：twinprobe-w1 判词（2 放行 + 2 扣留改道 + funlist 加挂）、w1asm-w1
  施工图 §22、la2027-scout 波 1 计划、主仓 LA1/LA16/LA20/LA22/LA23 +
  HOL OCBICBY.hl/terminal.hl/JOTSWIX.hl/hexagons.hl。
- 方法：`lake env lean` 单文件探针四枚（/tmp，nice -n 19，零构建零锁零锁碰）；
  四枚全部 exit 0 零 error、axiom 面全标准三。

## 每 kit 状态

| kit | 件 | 状态 | 公理面（探针原文） |
|---|---|---|---|
| kit1 | `is_scs_3M1_p22` | **/tmp 已验** | `[propext, Classical.choice, Quot.sound]` |
| kit2 | `s_init_list_alt_p23` | **/tmp 已验** | `[propext, Classical.choice, Quot.sound]` |
| kit3 | `is_scs_3T1_p22` + `is_scs_3T5_p22` | **/tmp 已验** | 同上（两件各一行） |
| kit4 | `is_scs_funlist_basic_p22` | **/tmp 已验**（附路线死端披露） | 同上 |

无 NEEDS-WINDOW 件——四 kit 全部可 /tmp 完整预验（探针 import
LocalAuto22/LocalAuto23，落库 diff 与探针体仅定理名/落位差异，机械转写）。

## 核心判词修订（对 twinprobe）

1. **3T1/3T5 改道落定 = 路线 (b)（LA20 直证同款）**。路线 (a)「先灌生成器」
   结构性不可行：Lean 骨架单 d（<0.9）vs 注册表两表默认 ≥2，探针
   `w1kit_route_a_dead` 验净取证；活路需 STATEMENT-FIX，不入波 1。
2. **funlist 灌证降级**：路线 (b) 下非 3T1/3T5 必要前置；kit4 仍交付（含 HOL
   terminal.hl:1002 全 kit 证明体，SF 修复陈述的现成前置），排波 1 末位或
   降级记账。

## 修订后波 1 直源账

**−4**（14→10）：3M1 −1、s_init −1、3T1/3T5 −2；funlist −0（场外，文件级
sorry 89→88）。红利：BKOSSGE_p16 isScs 半自愈（taint 收敛至 XWNHLMD 链）、
BKOSSGE_discharged/LA16:467 消费点自动真化，零接线改动。

## 编译窗序列

kit1 → kit2 → kit3（3T1/3T5 同提交双闸）→（裕量）kit4；命令全文见
`REVISED-PLAN.md` §4。估算 1.5-2.5 小时（含 fix 循环）+ kit4 0.5 小时。

## 交付文件

`REVISED-PLAN.md`、`kits/`（4 kit + 4 探针原文）、`DELIVERY.md`（本文件）、
`PROGRESS.md`。

## 给编排者的一句话

波 1 四件全部即插即用（四探针验净、零 NEEDS-WINDOW），按 kit1→2→3 顺序当窗
可清 −4 直源；kit4 自主裁量，并建议立 `is_scs_funlist_basic_p22` 单-d 陈述的
STATEMENT-FIX 提案（解锁 16 件 case-bank 批量生成的唯一路）。
