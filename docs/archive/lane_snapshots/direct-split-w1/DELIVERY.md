# DELIVERY — direct-split-w1（2026-11-30）

车道：`direct-split-w1`（用户明批「四条直挂全拆，拆完立即解封三件可闭项：好」——
本车道只做拆债；三件可闭项由编排者在拆债落库后另发收尾车道）。
基线：`c35d762d`（Lean 4.32.2 legacy 锥）。**不落库、不 push；主仓 tracked 零改动**
（`git status --porcelain` = 0 行，`git apply --check` PASS 亲跑）。

## 1. 交付物一览

| 件 | 内容 |
|---|---|
| `patch.diff` | 相对 `c35d762d`，双侧 `a/lean/... b/lean/...`，2 个 `diff --git`：`lean/Kepler/Nli/Assembly/Nli.lean`（改，1,766→4,496 行）+ `lean/Kepler/Nli/Assembly/NliKcblrqcSplit.lean`（**新模块**，262 行） |
| `SPLIT_MAP.md` + `gen/out/split_map.tsv` | 前台↔子债↔registry id 三列映射（496 行机读全表 + 分债叙述表） |
| `SORRIED_ACCOUNTING.md` | 46→542（锥口径）精确记账与两口径分解 |
| `GATE.md` | 四道闸全部证据（编译 rc、axioms 探针、根面 589 逐字节、apply --check、接口预留） |
| `gen/gen_split.py` + `gen/out/*.lean` | 生成器（确定性、带断言）与四债生成块；sha256 见 `SHA256SUMS` |
| `logs/` | 全部编译/探针日志（基线、两轮失败迭代、终版、Assembly/Final、根面探针） |
| `probes/` | 探针源与输出（`axioms_before/after.out`、`root_before/after.out`） |
| `src/`（参考件） | 改后 Nli.lean + NliKcblrqcSplit.lean 全文；`src_orig/` 为拆前副本 |

## 2. 拆债结果（496 条子债；前台名字与陈述逐字节冻结）

| 前台债（registry） | 拆成 | 子债陈述形态 | 前台新证明体 |
|---|---|---|---|
| `nliOx3q1h`（`ox3q1hIds` 230/230） | **230** `nliOx3q1h_nX_iY` | `ox3q1hP25` 合取支逐字转录（核验：230 支、184 γ4、周期-5 形状循环断言） | `unfold` + 229×`constructor`/`exact` 链 |
| `nliMainNonlinearTerminalV11`（`mainNonlinearTerminalV11Ids` **109**/109） | **109** `nliT11_<id>` | LA1 具名语句债 `mainEstimate_*`（三方 109↔109↔109 精确双射实测） | 位置分派（1×`simp only [List.mem_cons]` 全展开 + 109×`rcases rfl`） |
| `nliLpIneqs`（`lpIneqsIds` 127/127） | **127** `nliLp_<id>` | `CertifiedIneqHolds "<id>"`（lpIneqTable 127/127 真键；`lpIneqs_domain_covered` 真证无 False 回落） | 同上（127 轮） |
| `nliKcblrqcIneqDef`（`kcblrqcIneqDefIds` 28，LP 共享） | **30** `nliKcblrqc*`（新模块） | 冻结合取的 30 个语义原子逐字转录 | 切片① λ-装配 + 切片②③位置分派（`Prod.mk.injEq` + `⟨rfl,rfl⟩`）+ 切片④直引原子 |

既有人类消费者零改动：`Kepler/Assembly.lean`（六分量装配 `Assembly.lean:260-261`）、
全部 `proj_nli_*`、AllDebts 合取、`nliPackIneqDefA` 真闭合（探针 = 标准三，不受扰）。
**Ids 侧骨架五件零改动**（仍 sorry；见 SORRIED_ACCOUNTING §2 注）。

## 3. 与任务书的两处偏差（均须编排者/用户知悉）

### 3.1 TerminalV11「100/109」→ 实拆 109（无「9 条不在 Ids」问题）

任务书前提「registry `nliMainNonlinearTerminalV11Ids` 100/109」经三方复算为
**Ids 侧查表覆盖口径**：109 条 id 中仅 9 条在 `lpIneqTable`（LP 共享：
`6184614449`、`4821120729`、`6762190381`、`8346775862`、`8631418063`、
`9563139965 d`、`9563139965 e`、`9563139965 f`、`5691615370`），其余 100 条
`CertifiedIneqHolds` 命中 else-True 回落（Ids 侧骨架 VACUOUS，campaign §1.1，
本就不在接线主波）。
**语句侧**注册表（`mainNonlinearTerminalV11Ids_t11`、`get_main_nonlinear` 显式分支、
`IdLists.mainNonlinearTerminalV11Ids`）= 109↔109↔109 精确双射（本车道复算 +
campaign §1.3 编排者复核同判；旧「108」漏 `OMKYNLT 3336871894` 的勘误已在案）。
⇒ 拆分 = 全 109 条语句原子（前台陈述 `∀ id ∈ _t11, get_main_nonlinear id` 需要
全部 109 支，少一支即不可证）；「补 Ids 或保留在前台」的二选一**不发生**——
9 条 LP-shared 在 LP 块已有同键子债，100 条回落侧属 Ids 侧、本车道不动仍 sorry。

### 3.2 Kcblrqc「28 条 per-id」→ 实拆 30 条语义原子（+registry 精确对位 3 条）

前台 `KcblrqcIneqDef`（TameLp/Part01.lean:486-507，冻结）的语义合取原子 = 30
（3 azim + 20 r=0 行 + 6 r>0 False 行 + 1 三角和）≠ 28；且 25 条非 azim id 的
行级映射未盘点（RECON §8）。28 条 id **全部为 LP 共享（28/28 在 lpIneqTable）**，
其 per-id 语句债已由 LP 块逐键具名——「一次接线两处受益」落地。若强行按 28 per-id
拆前台，要么伪造 id↔行映射、要么引入整段 HOL `lp_data` 构造（真数学，越出拆债车道）。
故按 RECON §4.0 路线 C 的诚实修正：**30 语义原子 + 3 条 azim id 精确对位
（5735387903→TriLo / 5490182221→TriHi / 2570626711→Nontri）+ 28 键 LP 共享对账**。
SORRIED 相应为 +30（recon 估 +29，差 1，见 SORRIED_ACCOUNTING §3）。

## 4. 实施中的关键发现（影响后续车道）

1. **实例盾 vs 冻结陈述**：`KcblrqcIneqDef` 冻结体（TameLp/Part01.lean:486-507）的
   `hypermapOfFanTl`/`typeOfNode` 携带 `[DecidableEq (V3×V3)]` 实例；Assembly 脊柱
   （含 Nli.lean）顶部有 `dartDecEq2 [local instance 0]` 实例盾（A7，2026-10-12）。
   在盾下逐字重写合取原子，合成的 Decidable 实例与冻结体**非 defeq**（实测 53 条
   instance-mismatch，`logs/nli_split.log`）。⇒ 30 条原子移入独立模块
   `Kepler/Nli/Assembly/NliKcblrqcSplit.lean`（import 面 = TameLp 同源、无盾），
   前台证明在该模块之**上**引用（前台定理仍在 Nli.lean，名字/陈述/消费者不变）。
   **后续任何 Kcblrqc 切片抽取向（含 `2570626711` 接线收尾车道）必须沿用此模块布局。**
2. **`rcases` 对 `List.Mem` 字面清单的 `_` 模式不可用**（不可达重绑 + 元变量，实测）；
   可靠分派 = 一次 `simp only [List.mem_cons]`（注意：`simp only` 会**一次性递归展开
   整张清单**为等价析取，逐轮插会报 no-progress）+ 纯 `rcases rfl |` 轮 + `cases` 收尾；
   二元组等式用 `rw [Prod.mk.injEq] at` + `⟨rfl, rfl⟩`。已固化在生成器里。
3. `Kepler.Assembly.KcblrqcIneqDef`（TextCapstone.lean:930）:=delta `Kepler.Text.TameLp.KcblrqcIneqDef`
   ——前台名解析走的是 Assembly 侧镜像 def（非 TameLp 原名），拆债后不变。

## 5. 闸门（详见 GATE.md，全绿）

1. 拆后岛编译 rc=0/0 error（新模块 + Nli.lean）；前台四债 `#print axioms` 与拆前
   **逐字节相同**（`= [propext, sorryAx, Classical.choice, Quot.sound]`，经子债传导）；
   14 个子债抽样全含 `sorryAx`。
2. 根面岛回灌重编 Assembly + Final rc=0/0；根面探针 589 行**逐字节不变**。
3. 主仓 `git status` = 0；patch 双侧 `a/lean/... b/lean/...`；`git apply --check` PASS。
4. 三件可闭项接口预留已标注（GATE.md §闸 4）：Ox 46 线性（`nliOx3q1h_n0_i0..i45`）、
   T11 3 MATH + 2 粘合（`nliT11_6459846571` / `nliT11_6843920790` / `nliT11_4828966562` /
   `nliT11_4717061266` / `nliT11_8405387449`）、Kc 切片① `nliKcblrqcAzimNontri`
   （`2570626711`，证书幸存 legacy 位）。**全部未证明，留收尾车道。**

## 6. 红线自检

- 主仓 tracked 零改动 ✓（`git status --porcelain` = 0）；`.lake`/`.lake-432` 只读 ✓
- 池复制式（APFS clone `cp -Rc`），`find <池> -type l | wc -l` = 0 ✓
- ≤1 Lean 并发（`GUARD_LEAN_MAX=1` + orch_guard）✓；`nice -n 19` ✓；无超时设定 ✓
- 禁 `lake build` / `auto_gate.sh` / 地图仪器 / `exec` ✓
- 零新增 `axiom` / `native_decide`；无 `sorry` 假关闭（删 4 添 496，删的面 = 4 前台
  证明体，恰好被真（组合）证明替换）；禁改任何既有陈述 ✓（前台行前缀逐字节断言 +
  根面/前台 axioms 逐字节比对）；禁提 `maxRecDepth` ✓（新增块零 `set_option`）
- 子债陈述全部为注册表真实语句，禁 `True` 占位 ✓（Ox=冻结合取支、T11=具名
  `mainEstimate_*`、LP=lpIneqTable 真键、Kc=冻结合取原子；无一处 `True`）

## 7. UNRESOLVED / 移交项

- Kc 27 条行级原子（20 r=0 + 6 False + 1 tausum）与剩余 25 条 registry id 的
  一一对应 = **UNRESOLVED**（RECON §8 deferred-compute 盘点口径；不阻塞接线——
  证书按 id 查表灌装后经 LP 块键位受益，Kc 行原子各自独立闭合）。
- Ox 子债名↔id 的 i/n 记法：子债名 `nliOx3q1h_nX_iY` 镜像 id `OXLZLEZ 6346351218 X Y`
  的两个数字（IdLists 头注称两数字为 i/n，即名 `nX`↔id 第 1 数、名 `iY`↔id 第 2 数）；
  46 线性支 = `n0_i*`（id 首数 0）。收尾车道按 TSV 对表即可，勿凭记忆。
- 仪器复跑（`e2e_reach_map` 根面/锥 SORRIED 刷新至 542）与 pq §1/§8 记账 = 编排者。
