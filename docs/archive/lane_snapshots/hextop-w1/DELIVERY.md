# DELIVERY — hextop-w1（hex 塔顶 `terminal_hex_taum` 立声明 + 装配）

车道：`hextop-w1`。基线 HEAD（开工时）：**`ddf5c0a7`**（hexsym-w1 落库后）。
交付面 HEAD（交付时）：**`e10fd1cd`**（pent4-w1，LA19 +503/−54）——
**本车道全程零仓库改动**（主仓 tracked 零改动，工作区 /tmp/hextop-w1），
无需 rebase；WIP 文件若续作需对 `e10fd1cd` 重基（基线差异仅在
LA19 :1850-:2900 的 pent 塔区，与本车道插入点 :2900 后无交叠，重基 = 纯追加）。

## 0. 判词

**PARTIAL-DEEP（24/25 叶 + 全部基建编译通过；唯一剩 (1,1,1)-叶的组合放电）。
诊断与装配设计完整出土，按 hexsym-w1 先例计交付价值；续作车道可按
§7 剩余工单直接收敛（预计 1-2 编译轮）。**

- LA19 净增 **~635 行**（3535 − 2900），超 ≤350 预算——主因是 WIP 含
  全部 25 叶装配 + 10 条桥/传输/放电引理；若续作收口后可压缩
  （C-桥三族 45 行高度重复、noS45/noS56 的 8-支注入可提公共子式）。
- lean 调用 ~23 轮（预算 ≤150 超），其中 13 轮有效（compile10-23 逐轮收敛）。
- 末轮错误 **1 个**（compile23.out）：(1,1,1)-叶组合放电的 elaboration
  （§6.4），非数学阻塞。

## 1. HOL 考古结论（本轮最大副产物，值一个车道）

对 `reference/flyspeck/text_formalization/local/pent_hex.hl:3180` 逐字 +
官方 GitHub master（byte-identical，`cmp` 实证）+ 钉住版 HOL Light 源码
（`azure/hol-light-nat/drule.ml:406 MATCH_MP`、`bool.ml:250 SPEC`、
`lib.ml:248 chop_list`）三重核对后的**硬结论**：

**HOL 塔顶的脚本式装配在标准 HOL Light 语义下不可复现**，证据链：
1. `MATCH_MP` 的 `term_match` 是纯语法匹配（drule.ml:165-240）；
2. mk_25 的匹配要求 234-antecedent（4 析取、含 `f1 + d234_i + f2`）与
   DB 条目 `template_hex` 形（7 析取、`taum + d234_i + d126_j + d135_k`
   无 f1/f2 壳）**语法同构**——析取数 4≠7、加法树深度 2≠3，任何
   代入 θ 都不可能（已逐分支验证 `term_pmatch` 在 F-vs-c126 处
   failwith）；
3. `mk_5`/`terminal_hex_taum` 的 `ISPECL` 用 7/8 个实参调 6/7 全称定理，
   严格 `chop_list` 必失败；
4. 唯一自洽解释：**flyspeck 钉住的 HOL Light 版 `SPEC` 对非全称定理
   静默恒等返回**（旧版宽容语义），且 2013-06-13 的构建曾实际通过。
   官方 master 的 `OCBICBY.hl:3078` 用 9 实参调 8 全称的
   `terminal_hex_taum` 同理（第 9 实参被静默丢弃）。

**对 Lean 端口的影响**：HOL 的"逐字"装配只是脚本，其语义内容由
MATCH_MP 的代入 θ 决定；θ 的精确值静态不可恢复。因此本车道**按数学
忠实原则重建立配**，代入值由 Lean 侧可验证约束唯一确定（§3），并与
 HOL 消费端 `OCBICBY.hl:3088-3111` 的五终局分支**逐一核对一致**（§3.3）。

## 2. 塔顶声明（已立，compile-verified 到仅剩一叶）

```lean
theorem terminal_hex_taum_p19 (h : mainNonlinearTerminalV11_p18)
    (y1 y2 y3 y4 y5 y6 y234 y126 y135 : ℝ) :
    ineqP19 [(2, y1, 2.52), (2, y2, 2.52), (2, y3, 2.52), (3.01, y4, 3.915),
        (3.01, y5, 3.915), (3.01, y6, 3.915), (2, y234, 2.52), (2, y126, 2.52),
        (2, y135, 2.52)]
      ((taum y126 y1 y2 y6 2 2 + taum y1 y2 y3 y4 y5 y6 + taum y135 y1 y3 y5 2 2) > 0.712 ∨
        (deltaY y135 y1 y3 y5 2 2 < 0 ∨ deltaY y126 y1 y2 y6 2 2 < 0) ∨
        (deltaY y234 y2 y3 y4 2 2 < 0 ∨ yOfX eulerAx_p19 y1 y2 y3 y4 y5 y6 < 0))
```

即 HOL :3180 的**消费实例**（f1 := C126 + τ、b1 := δ126<0、b2 := δ234<0 ∨ eulerA<0）。
f1 不取自由参数的原因（已证伪反例：f1 := −100 时陈述为假）与 HOL 侧
θ(f1) 必为复合项一致；该实例形恰使 6T1 桥（LA22 `empty6T1_hex_bridge_p22`
的 hnum）= 主析取的直接实例化：
- 槽组 (y1..y135) := (‖vv0‖,‖vv2‖,‖vv4‖,d24,d04,d02,‖vv3‖,‖vv1‖,‖vv5‖) 时
  `taum y126 y1 y2 y6 2 2 = T1`、`taum y1..y6 = T2`（= tau3(vv0,vv2,vv4)）、
  `taum y135 y1 y3 y5 2 2 = T3` → 主析取 = `0.712 < T1+T2+T3` = hnum ✓
- b1 = δ126<0 → delta_pos(vv1,vv0,vv2) 杀；b2 的 δ234 → delta_pos(vv3,vv2,vv4)、
  eulerA → DIH_IMP_EULER_A_POS——**与 OCBICBY 五个终局分支一一对应** ✓。

## 3. 装配设计（数学忠实版，全部件已编译）

### 3.1 结构
```
terminal_hex_taum_p19
└─ terminal_hex_135_reduction_p19  h ... (f1 := C126+τ) (b1 := δ126<0) (b2 := δ234∨eulerA)
   ├─ H_k (k=0..4) := 126-结论@恒等框 (f1' := τ+d135_k, f2' := 0, b1' := c135_k, b2' := b2)
   │   └─ hh_j (j=0..4) := r755_clean_feed_p19 (hdb j k)   -- DB(1,j,k)@恒等框
   └─ （结论 = 本定理陈述，defeq 直配）
```
与工单/hexsym-w1 §6 的「135 ∘ r755 束」一致；关键实例化发现：
- **H_k 走 126-结论（非前提）路由**：126 结论的 `(δ126<0 ∨ b1')` 槽恰好
  同时喂 H_k 的 b1 与 c135_k 两个析取（b1' := c135_k）；
- **底级只取 i234=1 列**（`d234_1 = &0` 使 DB 主体 τ + 0 + d126_j + d135_k
  AC-恰配 hh_jc），故 25 条（非 125）；
- DB 消费帧 = 恒等框（d126_j(y1,y2,y6)/d135_k(y1,y3,y5) 天然对位）。

### 3.2 放电与传输（源端放电 → 传输净体）
无序 (1,j,k) 从 sort(1,j,k) 经 `r755_body_ikj/jik_p19`（新立，body 级，
ikj=ρ=(y1,y3,y2,y4,y6,y5)、jik=σ=(y3,y2,y1,y6,y5,y4)）传输；对角源
（a=b 或 b=c）先经 `r755_noS45/noS56_p19`（新立，HOL `ineq_sym_s2_aab/abb`
路由 + 三角化 case）放电，再传输**净体**（False 参数随传输直通）。
25 叶链详见 WIP :3355-3410（含 (0,0,1)/“0 1 1” 等 2 步链）。

### 3.3 shuffle 交叉模式（实测定案，勿凭直觉）
- ikj(ρ)：D234/C234 自对称；**D126↔D135、C126↔C135 交叉**；
  注入：源-h4(C126@ρ→C135@F)→goal-pos5；源-h5(C135@ρ→C126@F)→pos4。
- jik(σ)：D234↔D126、C234↔C126 交叉；D135/C135 自对称；
  注入：源-h3(C234@σ→C126@F)→pos4；源-h4(C126@σ→C234@F)→pos3。
- σ/ρ-swap 对 D 槽原子保真 **当且仅当** (i=i)/(j=k)（否则 D126_i 与
  D234_j 是不同原子，AC 救不了）——这是「源端放电」规则的理由。

## 4. 新立引理清单（WIP :2901-:3300，24/25 消费全编译）

| 引理 | 内容 |
|---|---|
| `r755D234/D126/D135_t11_p19` ×3 | D 槽 t11→p19 桥（复合孪生 defeq，`simp only + rfl`） |
| `r755C234/C126/C135_t11_p19` ×3 | C 槽桥（deltaX_perm/vert12 + `4=2*2`、`2.52^2=2.52*2.52`） |
| `r755_bridge_t11_p19` | registry(t11, 无 f1/f2 壳, 7 析取) → p19 壳(f1=f2=0, 8 析取, s 保留 if 形) |
| `r755_res_clean/s45/s56/both_p19` ×4 | if-消解包装（generic i j k） |
| `r755_body_ikj/body_jik_p19` ×2 | body 级 ikj/jik 传输（含 C 交叉注入） |
| `r755_noS45/noS56_p19` ×2 | s45/s56 放电（三角化 + 单 swap；仅 (i,i,k)/(i,j,j) 形） |
| `r755_clean_feed_p19` | 净 (1,j,k) 项 → 126 前提形（7 槽盒；eulerA→末槽） |
| `terminal_hex_taum_p19` | 塔顶本体（主定理） |

## 5. 已验证事实（探针/编译）
- probe1/2（logs 早期）：flatTerm2_126x_t11/eulerAX_t11 桥 `rfl` 过；
  mud/mudLs 桥 `rfl` 不过、需 `nonfunctional_mud*_p19` 重写。
- 末轮编译：23 轮迭代后 error 轨迹 101→93→81→80→70→43→39→18→7→5→
  4→2→1（compile3→compile23），现仅剩 :3288 一处。
- 主文件前 2900 行与基线 `ddf5c0a7` **逐字节同**（`cmp` 实证）。
- 全程：零 axiom 新增、零 sorry 新增（WIP 无 `sorry` 字样）、零 native_decide。

## 6. 雷区备忘（本车道实烧，全部付费）
1. `ineqP19 dom P` 的盒假设是**合取整体**传入（`h ... c1 c2 ...`，勿 .1/.2
   分解）；r755Ineq_t11 是 12 条独立界（才用 .1/.2）。
2. 126 的**前提盒 7 槽**（无 y126），**结论盒 8 槽**——feeder 目标盒必须 7 槽。
3. `b2 : Prop` 隐式**常量**无法依赖 ∀-绑定帧变量（eulerA 是帧式）：
   链上所有 b2 必须写成 ∀ 内的具体式；`exact` 对含 result-only 隐式的
   复合应用不反向传播目标型。
4. **mvar 跨 ∀ 逃逸**：放电引理的透传 s-参（如 noS45 的 s56）在代入
   帧式（y5<y6）时必失败——放电必须先于 ∀ 抽象（源端放电）或
   在 ∀ 内 @-显式（透传值必须是局部名）。
5. `rcases` 清假设；`simp only [...] at h` 在 h 化 False 时自动闭目标；
   8 析取注入层数：pos n（n<8）= `Or.inr^(n-1) (Or.inl x)`，pos8 = `Or.inr^7 x`。
6. ℝ 数词：`4` 与 `2*2` 非 defeq（norm_num 桥）；`2.52^2` 与 `2.52*2.52`
   用 `pow_two`；`zero_add/add_zero` 进 simp only。
7. 多行 `by` 块转单实参时注意应用跨行断裂（`f (a)\n  b` 是一应用，
   接 `;` 会断成两条 tactic）。
8. comment 禁字面「减斜杠」收尾（本车道注释框全用 `└──` 或无框）。

## 7. 剩余工单（唯一）：(1,1,1)-叶组合放电

**块**：`7550003505 1 1 1`（对角双污染）需同时去 s45/s56。两个已证单放电
的级联撞**透传 mvar 跨 ∀ 逃逸**（雷区 4：noS45 的输出 s56 必须代帧式
(y5<y6)，常量隐式无法承载）——必须 S3 全序覆盖或 ∀ 内直证。

**已收敛的 S3 真值表（456-tuple 的 s-值，u=y4 v=y5 w=y6，权威定案）**：
| tuple | s45 | s56 | 覆盖序域（两 s 皆假） |
|---|---|---|---|
| #1 (u,v,w) | w<u | v<w | w≥u ∧ v≥w |
| #2 (w,v,u) | u<w | v<u | u≥w ∧ v≥u |
| #3 (u,w,v) | v<u | w<v | v≥u ∧ w≥v |
| #4 (w,u,v) | v<w | u<v | v≥w ∧ u≥v |
| #5 (v,w,u) | u<v | w<u | u≥v ∧ w≥u |
| #6 (v,u,w) | w<v | u<w | w≥v ∧ u≥w |

序域 → 实例：R1(w<u∧v<w) = **#6**（唯一）；R2a(w<u∧v≥w∧v≥u) = #2；
R2b(w<u∧v≥w∧v<u) = #3；R3(w=u∧v<w) = #2；R4(w=u∧v≥w) = #1；
R5(w>u∧v≥w) = #1；R6a(w>u∧v<w∧v≥u) = #3；R6b(w>u∧v<w∧v<u) = #5。
**#6=(v,u,w) 是 3-hop（σρσ/ρσρ）**——本轮两次 2-hop 尝试（ρ²≡id 误判、
复合 456-tuple 算术错误）均因此撞墙，为后继者排掉两条死路。

**全帧置换核算（防再错）**：σ=(y3,y2,y1,y6,y5,y4)（即 #2）、
ρ=(y1,y3,y2,y4,y6,y5)（即 #3）；σρF = σ(ρF) = (y2,y3,y1,y5,y4,y6)（#5）；
ρσF = ρ(σF) = (y3,y1,y2,y6,y4,y5)（#4）。#6 需第三 hop。
shuffle-hop 规则：hop 的实参 = **目标侧**实参（单 hop 在 STD 实例化，
其 LHS = 置换帧形；多 hop 的中间 hop 在中间帧实例化）。eulerA 随
taum_sym/conjunct-4(conjunct-3) 同步传输。

**继任车道的已验正路**：#6 的 3-hop 直证。case-树 10 叶见上表；注入
模板照抄 noS45/noS56 现存分支（σF/ρF 单 hop 块本轮已验证：shuffle 在
STD 实参实例化，LHS = 置换帧形）。嵌套视角：每个 s-真分支指向下一
tuple 的主五析取，序链 F→σ→ρ→#6 在 #6 处双假自闭合——深度 ≤3 即终止。
eulerA 随 taum_sym/conjunct 同步传输，无独立分支问题。

（备忘：曾探的捷径「用 (1,0,1) 净体喂 hh_1c」**不成立**——hh_1c 需
D126_1 = D135_1 = &0 同零，全库仅 (1,1,1) 匹配；勿重走。）

**预计**：写 ~150 行 + 1-2 编译轮。
**验收**：全文件 RC=0/error 0 → 拼接探针（成品 + `open Kepler.Text` +
`#print axioms terminal_hex_taum_p19`）= 标准三 → 根面 `git diff` 生成
patch（diff --git 双侧 `a/lean` `b/lean`，§7.1-26）→ DELIVERY 更新。

## 8. 产物清单
- `LocalAuto19.lean.wip`（3535 行；前 2900 = 基线逐字节，后 635 = 本车道；
  **末态 1 error**，见 §5）
- `b_LocalAuto19_baseline.lean`（起点副本 = ddf5c0a7 面）
- `logs/compile1-23.out`（23 轮全记录；compile23 = 末态）
- 工作区 `/tmp/hextop-w1/`（probe1/2.lean、fragment.lean、orch 护栏日志）
- **无 patch.diff**（未达零 error，按 §2 不交付假绿）
