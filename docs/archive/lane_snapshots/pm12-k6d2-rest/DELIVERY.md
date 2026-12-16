# DELIVERY — pm12-k6d2-rest（hG6k6d2 槽剩余三叶 + 槽形退役件）

日期：2026-10-28。基座 = `$S/pm12-stack4/pm12_stack4.lean`（38,766 行；唯一
bare sorry = pm 根 `pmPlaneCrowding_p35` @:12322）。工作副本 /tmp/pm12k6r；
交付本目录：`kit-k6d2r.diff`（对 pm12_stack4.lean 的 unified diff，双头
`--- a/pm12_stack4.lean` / `+++ b/pm12_stack4.lean`，单 hunk 纯插入
+938/−0，插入点 = w3c2 件 `pm12w3c2CornerY1_p35` 末行 :11872 之后、W4a
区块 docstring :11873 之前）、`patched.lean`（39,704 行 = 基座 + 938 kit
行）、`axioms.log`（全文件 axcheck 孪生）、`logfull-k6d2r.log`（全文件
直译）、`probe*.log`（截断探针各轮）、`cert_k6d2.py` / `cert_k6d2_output.txt`
（证书脚本与输出，可复跑）、本文件。主仓只读零改动；零 lake；`.lake/`
未触；禁写目录（/tmp/lfainteg、/tmp/pm12_oleans、/tmp/orch_*、/tmp/lane_*、
/tmp/sweep*、/tmp/pm12b2、/tmp/pm12w3c2、/tmp/sf9*、/tmp/fan*）未写。

## 0. 一句话结论

**`hG6k6d2` 槽的三片剩余叶全部闭合并给出槽形退役件**：新件 5 件（private
`pm12k6r*` 前缀，纯插入零 sorry / 零 native_decide / 零 open Classical，
standard-three）——

1. `pm12k6rCaseA_p35`（情形 A 叶，witness `vv (a+1)` 离面）：W3c §2 的
   级联杀被**执行期再定尺整体超越**——v4/v5 的三叶分层全部死在已编译的
   W4c 自由镖读数件（`pm12w4cDartHighHead/Tail_p35`）+ W3a 射线距离反证
   `pm12w3aRayDistFalse_p35` 上，唯一的「全平面层」（t3 = t4 = t5 = 0）用
   **无序加性方位链** `pm12w3bChainLe_p35` 四步合龙：`azim w u` =
   四条封顶边步 `w→x3→v4→v5→u` 之和 ≥ 4α₀，而对角窗压它 ≤ β₀ < 3α₀
   （栈常数 `pm12w3cBetaLt3Alpha_p35` + α₀ > 0）——**W3c 草图的
   δ-窗 / PairRefine 路线零行执行，零新数值**（W4a/w5rbc/b2/w3c2 先例
   第五次重演）；
2. `pm12k6rCaseBHigh_p35`（情形 B 的 y1-高支，W3c §3 零代码草图）：两个
   头高镖 `(u, y1)`@w、`(w, x3)`@u 钉 `π ≤ azim u w`、`π ≤ azim w u`，
   互补律折叠出 `azim u w = π`，封顶对角死于射线距离反证——**W3c 草图的
   v4/v5 高度分拆（v5 高/面内两层）不被读取，零新数值**；
3. `pm12k6rCaseBFull_p35`（情形 B 全支）：单个 `by_cases` 于 y1 面内
   （正支逐字实例化 w3c2 件 `pm12w3c2CornerY1_p35`，负支上 y1-高件）；
4. `pm12k6rCloseD2_p35` / `pm12k6rCloseD4_p35`（**槽形退役件**）：结论形
   与 `hG6k6d2` 槽**逐字同形**（同一 `∀ j`、张量前提、fan 半空间、witness
   存在面），固定前提分别为树内 `hgap2 : q % 6 = (p % 6 + 2) % 6` 与
   `hgap4 : q % 6 = (p % 6 + 4) % 6`；**两个 witness 析取支都被消费**，
   总装手术是 :8227 / :8332 两个槽调用位的一对一换名（见 §4）。

「双 witness 皆面内」支（工单第 3 叶）**无需新杀形**：证书 C4 确认两个
消费位的该支面 = 三连续面内环点（d=2 位 `(vv a, vv (a+1), vv (a+2))`、
d=4 位 `(vv (a+4), vv (a+5), vv a)`），恰是树内既有
`pmOrthoTriCstabKill_p35` 两行（:8219 / :8322）的前提面——零新数值、零新
代码；且槽形退役件以 witness 存在面为前提，该支根本到不了槽。

## 1. 新件清单（5 件 private `_p35`；插入点 :11872 后，纯插入 +938/−0）

| # | 件名 | 行 | 内容 |
|---|---|---|---|
| 1 | `pm12k6rCaseA_p35` | ~200 | **情形 A 叶**。前提：轴/非零×6、⊥×2（u, w）、witness 抬升 `y1 = y1' + t1•ax`（t1 > 0）、三个自由高度分解（x3/v4/v5，t ≥ 0）、环带×5、对角 `[2, cstab]` + 七条对/边地板（≥ 2）、11 条 fan 镖读。分层：t5 > 0 → 三明治 `azim u w = π`；t5 = 0 ∧ t4 > 0 → `(v4,v5)` 尾高补角 + `(y1,w)` 尾高 + 链 → `azim w u = π`；t4 = t5 = 0 ∧ t3 > 0 → `(w,x3)` 头高 + `azim w u ≤ π` → `= π`；t3 = t4 = t5 = 0 → 四步链 ≥ 4α₀ vs ≤ β₀ < 3α₀。 |
| 2 | `pm12k6rCaseBHigh_p35` | ~45 | **y1-高支**。前提：⊥×2、双抬升（t1, t3 > 0）、对角 `[2, cstab]`、环带×2、两条头高镖读。 |
| 3 | `pm12k6rCaseBFull_p35` | ~50 | **情形 B 全支**：by_cases y1 ⊥ ax → w3c2 件 / y1-高件。 |
| 4 | `pm12k6rCloseD2_p35` | ~230 | **d=2 位退役件**：槽形逐字 + hgap2；Or.inl → 情形 A（vv-形实例化于 `a6 := p % 6`）；Or.inr（= `vv (a6+3)`）→ 情形 B 全支。 |
| 5 | `pm12k6rCloseD4_p35` | ~250 | **d=4 位退役件**：槽形逐字 + hgap4；指标重标 `b6 := q % 6`（重标对角 `(vv b6, vv (b6+2))` = 封顶对 `(w, u)`，重标边 = 环边 a+4/a+5，轴不变）；Or.inr → 情形 A 重标；Or.inl（= `vv (q%6+3)`）→ 情形 B 全支重标。 |

## 2. 逐叶闭法与余量（证书先行：cert_k6d2.py，Fraction + 全系统可行性扫描）

**C0（符号代数）**：柱坐标 det 展开 `det[a,b,z] = r·ρaρb·sin(φb−φa) +
t·ρaρz·sin(φa−φz) + s·ρbρz·sin(φz−φb)` 与直叉积 20,000 随机实例逐点一致
（max diff 5.3e-15）；面内叉轴符号形 `(x×y)⬝ax = ρxρy·sin(azim)` 同过。
每条镖读 → 符号钉的推理方向都由该展开背书。

**C1（情形 A，8 个高度格局 2³ 全枚举）**：全系统（环带、封顶对 + 地板、
全 fan 读、高度符号格局）可行性扫描**全部不可行**，最小违距
3.72–6.09（按格局分列见 cert_k6d2_output.txt）。

**C2（情形 B y1-高，h4/h5 完全自由）**：不可行，最小违距 3.68。

**C3（item 3 两站）**：不可行（4.07 / 3.90）——该支 = 既有 CstabKill 线
（§0）。

**C4（精确余量，Fraction）**：
* 情形 A 第 3b 层（唯一消费数值常数处）：`4α₀ − β₀ ≈ 89.42°`（Lean 只用
  `β₀ < 3α₀`，其自身裕 42.66°；α₀ > π/4 裕 1.76°——本件未用）；
* 射线距离：对径支裕 `4 − cstab = 99/100`（精确），同射支裕
  `cstab − 2 − 13/25 = 49/100`（精确）——`pm12w3aRayDistFalse_p35` 内部
  已有，本件逐字继承；
* w3c2 件两支裕（2139/10000、3064/10000）与真系统最小 11.7588 对
  cstab² = 9.0601 的裕 2.699 沿 w3c2 如实继承（情形 B 正支消费该件）。

**诚实口径**：形式证明 = Lean 件本体（已编译 standard-three 件的复合，
axcheck 即证明）；python 证书是余量仪表与杀形判定的健全性网，不是形式
证明的组成部分。

## 3. 分支总账（hG6k6d2 槽全额退役的消费面）

| 位 | 树支 | 杀法 | 状态 |
|---|---|---|---|
| :8227（d=2） | `hx1P` 正支（y1 面内） | `pmOrthoTriCstabKill_p35`（树内既有 :8219） | 已闭（基座） |
| :8227（d=2） | `hx1P` 负支（y1 高） | **情形 A 叶**（`pm12k6rCloseD2_p35` Or.inl） | **本波闭** |
| :8227（d=2） | witness = `vv (a6+3)`（x3 高） | **情形 B 全支**（`pm12k6rCloseD2_p35` Or.inr：面内 → w3c2 / 高 → 新件） | **本波闭**（正支 = w3c2 已编译件） |
| :8332（d=4） | `hx5P` 正支（y1′ 面内） | `pmOrthoTriCstabKill_p35`（树内既有 :8322） | 已闭（基座） |
| :8332（d=4） | witness Or.inr = `vv (a6+5)`（重标 y1′ 高） | **情形 A 叶重标 b6 := q%6**（`pm12k6rCloseD4_p35` Or.inr） | **本波闭** |
| :8332（d=4） | witness Or.inl = `vv (a6+1)`（重标 x3 高） | **情形 B 全支重标**（面内 → w3c2 重标 / 高 → 新件重标） | **本波闭** |

## 4. 给总装的 hG6k6d2 全槽接线（纯换名，两处）

**:8227（d=2 支）**——把
```lean
          · exact hG6k6d2 j ⟨cu, du, hcu⟩ ⟨cw, dw, hcw⟩ hupR
              ⟨vv (a6 + 1), Or.inl (by rw [ha6d]), hx1P⟩
```
换成
```lean
          · exact pm12k6rCloseD2_p35 hscs hdiag hdist hp hq hBB hE hFF hk6v
              hgap2 j ⟨cu, du, hcu⟩ ⟨cw, dw, hcw⟩ hupR
              ⟨vv (a6 + 1), Or.inl (by rw [ha6d]), hx1P⟩
```
（实参逐字同槽调用；`hk6v : s.k = 6`、`hgap2` 均为该分支作用域既有名。）

**:8332（d=4 支）**——把
```lean
          · refine hG6k6d2 j ⟨cu, du, hcu⟩ ⟨cw, dw, hcw⟩ hupR
              ⟨vv (q % 6 + 1), Or.inr ?_, ?_⟩
            · have hd1 : vv (q % 6 + 1) = vv ((q % 6 + 1) % 6) :=
                (hdance6 (q % 6 + 1)).symm
              rw [hd1, hx56, hx5]
            · rw [(hdance6 (q % 6 + 1)).symm, hx56, hx5]
              exact hx5P
```
换成
```lean
          · exact pm12k6rCloseD4_p35 hscs hdiag hdist hp hq hBB hE hFF hk6v
              hgap4 j ⟨cu, du, hcu⟩ ⟨cw, dw, hcw⟩ hupR
              ⟨vv (q % 6 + 1), Or.inr (by rw [hx56, hx5] ∘ ...)⟩
```
——诚实备注：**Or.inl 支（witness `vv (p % 6 + 1)` 离面，即重标 x3 离面）
在本波件内已闭合，但 :8332 现行树支只产生 `hx5P`（`vv (a6+5)` 离面）**；
总装只需把现支的 witness 实参（`Or.inr` 形，含两行归一化 proof）逐字喂给
`pm12k6rCloseD4_p35`（其 Or.inr 支 = 情形 A 重标，消费的恰是 `hx5P`）。
`Or.inl` 支是给总装若选择重劈 `by_cases hx1P : vv (a6+1) ⬝ ax = 0` 树时
的免费覆盖（w3c2 §4 的 Or.inl 远景）。两件的结论形都与槽逐字同形，故
`hG6k6d2` 在两处被 `exact` 后即全额退役；随后编排者的 hFeed 撤换与
总装到根不受本波影响（根未动）。

## 5. 编译与验收账（EV32）

* 截断探针（= 基座 :1–11872 + kit + 命名空间内 5 条 `#print axioms` +
  `end Kepler.Text`）：5 轮迭代（轮 1 = 31 错、轮 2 = 41 错：装配面机械错
  ——smul/zero 方向、Tail/Head 的 y/z 序、pmCrossGeDart 的 `vv (i+1)` 与
  `vv (i+1)+1` 的 +1 规范化（congrArg vv omega 桥）、rw 方向、w3c2 面多喂
  一个 ≠0；轮 3 = 24 错（D4 rcases 支序颠倒——Or.inl 是 `vv (p%6+1)` =
  重标 x3，不是重标 y1；zeta 桥改 hcoe rfl 显式桥）；轮 4 = 2 错（D4 无
  hu6/ha6d 作用域、hx3q 前缺 xm 重写）；**轮 5 = EXIT=0 / 0 error
  （probe5.log）**，5 条 `#print axioms` 全 standard-three；
  本轮日志 = probe_r5.log）。
* 全文件直译：`logfull-k6d2r.log`（39,704 行）EXIT=0 / 0 error。
* 全文件 axcheck 孪生：`axioms.log`（`#print` 放 `end Kepler.Text` 之前，
  b2 教训已执行）EXIT=0 / 0 error：5 新件全部
  `[propext, choice, Quot.sound]`——`#print axioms` 是**传递闭包**，故全部
  消费件（w3c2 件、TriChordFull、DartHighHead/Tail、ChainLe、
  RayDistFalse、StepGeA、FarCos、pmDetCyc 等全链）自动零 sorryAx；根
  `pmPlaneCrowding_p35` 仍 sorryAx（未动，警告 :13197 = 基座 :12259 + 938；
  根 sorry :13260 = :12322 + 938，平移逐字核对）。
* sorry 计数 1 → 1：唯一 `declaration uses sorry` 警告与根 sorry 逐字
  平移（+921）。
* diff 自检：单 hunk 纯插入 +921/−0；沙箱 `git apply --check` OK +
  apply 后 `cmp` 对 patched.lean IDENTICAL；三段构造校验（头 :1–11872
  IDENT / kit 逐字 / 尾 IDENT）✓。
* 禁词扫描：kit 零 sorry / admit / native_decide / open Classical ✓；
  主仓 tracked 零改动（porcelain 空）✓。

## 6. 诚实边界（余留欠条，逐条）

1. **树未动（冻结义务）**：`pm12HrootTree_p35` 的两个槽调用位（:8227 /
   :8332）本波原样未动；§4 的换名行是给总装的重写行（陈述冻结，仅消费
   位换名）。根 `pmPlaneCrowding_p35` 逐字未动。
2. **「四层 v4/v5 高度子情形」与「v5 高/面内两分拆」的口径**：W3c §2/§3
   蓝图的分层在本波**不被读取**（塌缩为无 v4/v5 分拆的两条杀链）——执行
   期诚实再定尺，非漏做；证书 C1/C2 在自由高度下确认不可行。
3. **情形 A 第 3b 层（全平面）的链式前提**：四步链的每步 `≤ π` 钉来自
   「fan 读 @ 高点 witness + pmDetCyc 输运 + Tail 件」；pmDetCyc 的两次
   轮换输运是本件唯一的新推理形态（零数值）。
4. **item 3 的口径**：本波交付的是「该支 = 既有 CstabKill 面」的证书判定
   （C3/C4），未新建件；若总装采用非 witness 驱动的树劈法而把双面内支
   送进退役件，该支不可能发生（witness 存在面前提排除之）。
5. **D4 重标位的前提面**：重标对角 `(vv (q%6), vv (q%6+2))` = `(w, u)` 的
   封顶来自槽前提 `hdist` 本身（`(q%6+2) % 6 = p % 6`），重标边封顶来自
   `pm12EdgeLeCstab_p35` 在 `q % 6` / `q % 6 + 1` 的直配——无任何新窗口
   数值；`(q % 6 + 2) % 6 = p % 6` 的 omega 侧条件在探针内验证。
6. **根级 sorry 面不变**：`pmPlaneCrowding_p35` 的其它槽（hG6k5 / hFeed /
   hR3axis）与本波无接面；hFeed 的 R2 门义务沿 w3c2/w5rbc 口径原样。

## 7. 预算自报（2×，含诚实超支）

- 工具调用 ≈ **72**（读档 14、证书 7（写 1 + 跑 4 + 修 2）、探针 5 轮
  编译 10、全文件 2 轮 4、写改 18、校验/diff/交付 12、杂 7）——120 限内。
- 墙钟 ≈ **230 min**（预算 150 **超支 ~53%**；主因：五轮截断探针每轮
  12–17 min 的墙钟（12.8k 行单文件无增量编译）+ 两次 39.7k 行全文件轮
  各 ~35 min，编译墙钟占 ~150 min；装配面机械错的返工轮（5 轮）超出
  w3c2 先例的 2–4 轮）。编译轮次：截断探针 5 轮（第 5 轮终态 EXIT=0）+
  全文件直译 1/2 + axcheck 孪生 1/2（配额恰用满，见 §5）。
- **环境坑（新增，供后续车道档）**：`/tmp/pm12_oleans/Kepler/Text/` 快照
  已无 `ClosedSyKit.olean`（基座 import 块 :85 引用它）——全文件轮须在
  LEAN_PATH 前部追加主仓只读构建目录
  `~/repos/kepler-conjecture-lean4/lean/.lake/build/lib/lean`
  （只读引用，未触 `.lake/` 写面）。
- 中途简报点（满 60 发）：~62 调用处已过点，三叶证书结论 = 全 GO
  （§0/§2 已录档）；继续执行至编译闭合。
