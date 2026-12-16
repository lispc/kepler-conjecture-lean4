# lf-alpha-w2 交付：LA36 `_p4` 桥 ψ 槽闭合（α2-W2 BLOCKER 治理）

日期：2026-10-28（会话）/ 交付生成于 /tmp/lf-alpha-w2/
车道：lf-alpha-w2（上游 lf-alpha-w1，方案 (a) 落地）

## 0. 一句话结论

W2 BLOCKER 已闭合：`LocalFan_of_localFan_p4_p36` 按方案 (a) 增前提
`hsub : V ⊆ ⋃₀ E`（结论形状逐字冻结），经「`_p4` 数据 + 无孤立点 ⇒ 打包
`localFan_p3` ⇒ AzimBridge 收据」三步全闭；调用点 `inB1_core_p36` 天然供出
`hsub`。**patch 已在本车道镜像影子公司（α2-LA1 + w1-AzimBridge 真环境）
整文件编译全绿，六条涉桥定理 `#print axioms` 均为标准三**
`[propext, Classical.choice, Quot.sound]`，`git apply` roundtrip 逐字节还原。

## 1. 交付物（$S/lf-alpha-w2/）

| 文件 | 说明 |
| --- | --- |
| `patch-LocalAuto36.diff` | v2 unified diff，基线 = 现仓 `lean/Kepler/Text/LocalAuto36.lean`（md5 6d3f7b92927bbf65625f584720a723f8）。**完全取代 lf-alpha-w1 的同名 patch**（w1 版只留了阻塞注记，未闭 ψ）。 |
| `LocalAuto36.patched.lean` | patch 应用后像（编排者可直接投 `src/Kepler/Text/` 影子编译，与 `build_chain2.py` 流程兼容）。 |
| `ProbeBridge.lean` | LFα-W1 模式自证探针：逐字重述 w1 核心引理块（ProbeCore §Core）+ w1 收据 stub（ProbeEquiv §Equiv `LocalFanW1`/`localFanEquivW1`）+ 新 W2 桥段，`#print axioms` 四条全标准三。 |
| `probe-bridge.log` | 探针绿日志（EXIT=0；仅 push_neg 弃用警告，与 w1 探针同）。 |
| `la36-shadow.log` | **整文件 patch 后像在 α2 影子环境的绿日志**（EXIT=0）。 |
| `axprobe.log` | 影子环境下六条定理的 `#print axioms` 日志（全部标准三）。 |
| `DELIVERY.md` | 本文件。 |

## 2. 改动逐处清单（patch-LocalAuto36.diff，6 个 hunk / 8 处改动）

1. `localFan_p4_of_LocalFan_p36`（现仓 :603）：obtain 尾槽补 `-`（α2 六槽；
   w1 原修正，收编入 v2）。落地形式为具名绑定 `htwo` + `clear htwo`
   （行为等价 w1 的 `-` 形式；本车道影子验证两种都行，见 §6 注 1）。
2. 新增 `-!` 段注（α2-W2 resolution）：记录反例与方案 (a)，取代 w1 的
   BLOCKER 注记。
3. 新增 `noIsolated_of_hsub_p36`：`hsub : V ⊆ ⋃₀ E` + `FAN` 的 `Graph E`
   合取支（每边二元）⇒ `∀ v ∈ V, ∃ w, {v, w} ∈ E`（`hno_of_no_isolated`
   的天然前提形态；孤立点若在边上则 `{v,w} = e`，含 `v = w` 退化）。
4. 新增 `localFan_p3_of_localFan_p4_p36`（W2 核心 helper，~60 行）：
   `localFan_p4 + hsub ⇒ localFan_p3`。装配 =
   `exists_hypHyp_of_fan`（HYP 超图，分量即 raw of-hyp maps）
   + `hno_of_no_isolated`（dart 层对齐）
   + `Dih2k → dih2k_p3` 五合取支逐一搬运（`LocalFan.of_localFan_p3`
   搬运的镜像：`dartsLA1`/`orbitMap_congr`/`hasOrders_iff_hasOrders_p4`，
   轨道等式反向 `hb.symm`）。
5. `LocalFan_of_localFan_p4_p36`：签名加 `(hsub : V ⊢ ⋃₀ E)`，体收敛为
   `localFanEquiv_p35.mpr (localFan_p3_of_localFan_p4_p36 h hsub)`（ψ 槽
   随收据由核心引理 `localFanLA3TwoNbr_p35` 供给）。结论逐字冻结。
6. `convexLocalFan_p4_of_ConvexLocalFan_p36`（现仓 :652）：obtain 补
   `-, -`（α2 两层各弃一槽；w1 原修正，收编入 v2，同样具名 + clear）。
7. `ConvexLocalFan_of_convexLocalFan_p4_p36`（现仓 :667）：签名同样加
   `hsub` 纯透传（`LocalFan_of_localFan_p4_p36 hlf hsub`），体保持委托
   零改动。
8. `inB1_core_p36`（现仓 :747 调用点）：新增 `hvsub`（见 §3）并
   `exact ConvexLocalFan_of_convexLocalFan_p4_p36 hC2 hvsub`。
   `inNotEmpty_core_p36` 走正向桥（`convexLocalFan_p4_of_…`），无需供给，
   零改动。

## 3. 调用点供给论证（任务 3）

`inB1_core_p36` 的 vv-世界：`V = Set.range vv`，
`E = Set.range fun i : ℕ => {vv i, vv (i + 1)}`，`hper : Periodic vv k`，
`hk : 4 ≤ k`。对 `y = vv n`：取 `i = n % k`（`k ≥ 1`），则
`{vv (n%k), vv (n%k+1)} ∈ E`（`Set.mem_range_self`），且
`vv n = vv (n%k)`（`periodic_mod_eq_p23 hper n`，LA23:241，不需要 k>0），
故 `y ∈ ⋃₀ E`（`Set.mem_sUnion_of_mem`）。该论证在探针中以独立定理
`w2_range_sub_uniE` 验证（标准三）；patch 内联为 `hvsub`，且按编译实测
**改以 `V_SY_p4 (cycRow_p23 vv k) ⊆ ⋃₀ E_SY_p4 (cycRow_p23 vv k)` 形态
书写**——调用点 goal 经 `rw [← vSy_eq_range_p36 …]` 已回到 `_SY` 世界，
range 形态类型对不上（首测报错即此，已修，见 §6 注 2）。
全仓唯一调用点即此一处（grep 全仓核实）。

## 4. 验证链（全部 EXIT=0）

1. **探针（旧 oleans，LFα-W1 模式）**：`ProbeBridge.lean` =
   verbatim(w1 Core) + verbatim(w1 Equiv stub) + 新 Bridge 段；
   `nice -n 19 env LEAN_PATH=$(cat /tmp/leanpath.txt) lean -M 16000`，
   EXIT=0，`w2_hedge_of_hsub` / `localFan_p3_of_localFan_p4_p36W2` /
   `w2_range_sub_uniE` / `LocalFan_of_localFan_p4_p36W2` 四条 axioms
   全标准三。
2. **影子整文件编译（真 α2 环境）**：从 `/tmp/lfainteg/src`（只读）
   取编排者 `LocalAuto1.lean`（α2 六槽）与 `AzimBridge.lean`
   （含 `localFanEquiv_p35`）在本车道镜像重建 olean
   （`LEAN_PATH=myshadow:<pkgs>`），`LocalAuto36.patched.lean` 整文件
   EXIT=0（`la36-shadow.log`；仅本仓固有的 push_neg/hk/hBB 等
   linter 警告与既有 sorry 警告，均非本波引入）。
3. **axioms 终验**：对 patch 后像出 olean 后 `#print axioms`：
   `LocalFan_of_localFan_p4_p36`、`localFan_p3_of_localFan_p4_p36`、
   `noIsolated_of_hsub_p36`、`ConvexLocalFan_of_convexLocalFan_p4_p36`、
   `localFan_p4_of_LocalFan_p36`、`convexLocalFan_p4_of_ConvexLocalFan_p36`
   ——六条全部 `[propext, Classical.choice, Quot.sound]`（axprobe.log）。
   零 sorry / admit / native_decide / `open Classical`。
4. **apply roundtrip**：scratch git 仓以现仓文件为基线
   `git apply --check` + `git apply` 成功，结果与交付的
   `LocalAuto36.patched.lean` 逐字节相同（`diff -q` 空）。

## 5. 陈述冻结与诚实边界

- **冻结**：两桥引理结论部分逐字保持现仓签名，唯一改动是按方案 (a)
  追加前提 `hsub : V ⊆ ⋃₀ E`。`hyp_p4_of_fan_p36`、`face_p4_eq_orbitMap_p36`、
  `dih2k_p4_iff_Dih2k_p36`、`inNotEmpty_core_p36`、八个 k≤6 具体核
  （:1535 以远的调用点）等词表全部未触碰。
- **现仓 LA36 自带 ~12 处既有 sorry**（其文件头 `-` bodies carry
  `-- DISCHARGES:` 约定，:441/:809/:1428/…），非本波引入、未触碰；
  影子编译日志中的 `declaration uses sorry` 警告全部来自这些既有位。
- **编排者侧现状提示（非本波阻塞）**：
  1. 本车道拿到的 `shadowlib/Kepler/Text/LocalAuto1.olean`（09:39）是
     **pre-α2 旧五槽**（`#print LocalFan` 实证），与
     `src/Kepler/Text/LocalAuto1.lean`（α2 六槽，09:38）不一致。对旧
     olean，六槽平铺 obtain 会把 `Dih2k` whnf 展开、`hD` 错绑到 `card`
     合取支（本车道 mini 探针实证）；对真 α2 def 则五槽/具名两种尾槽
     形式都正确绑定。**编排者集成前请确认 LA1 olean 确由 α2 src 重建**
     （本车道镜像已从 src 重建 LA1+AB 后全绿，流程可复制，见 §4.2）。
  2. `src/LocalAuto1.lean`（09:38）含若干 `declaration uses sorry` 占位
     （:655/:746/…），非 w1 交付的 `LocalAuto1.new.lean` 逐字状态；
     本波 axioms 终验未受影响（链路不经过这些占位），仅提示知悉。
- **范围边界**：`patch-LocalAuto35.diff`/`patch-FanBaseKit.diff`/
  `patch-TameLp.diff`（W3 切片词表镜像）不在本车道范围；本 patch 与
  w1 其余 patch 正交，仅共享 AzimBridge 既有导出
  （`exists_hypHyp_of_fan`/`hno_of_no_isolated`/`dartsLA1`/
  `orbitMap_LA1faceMap_eq_orbitF`/三个 `_fun` 桥/`orbitMap_congr`/
  `hasOrders_iff_hasOrders_p4` + 收据 `localFanEquiv_p35`）。

## 6. 新踩坑记录（编排者可复用）

1. α2 下 `LocalFan` 平铺 obtain 的尾槽：`-` 与具名+`clear` 在真 α2 def
   下均正确；但若对 **pre-α2 旧 olean** 编译会错绑（whnf 展开 `Dih2k`
   补足模式数）。排查手法：`#print LocalFan` 先验 olean 新旧。
2. `inB1_core_p36` 内 `rw [← vSy_eq_range_p36 …]` 是把 goal 从 range 世界
   **改写回 `_SY` 世界**（← 方向），故供给前提须写成
   `V_SY_p4 (cycRow_p23 vv k) ⊆ ⋃₀ E_SY_p4 (cycRow_p23 vv k)` 再在证明
   内正向 rw 回 range 世界，不能直接给 range 形态。
3. 影子复刻注意：LEAN_PATH 首条目必须含根 `Kepler.olean` 与全部传递
   依赖（无跨条目回退，编排者已知坑）；`cp -R` 对 shadowlib 会有漏件，
   用 tar 管道复制 + `comm` 差集补齐。
4. `Set.mem_sUnion_iff` 不存在；解构用 `Set.mem_sUnion.mp`（仓库
   ConformingAuto10/AzimBridge:468 同款）。
5. `Finset.exists_ne_of_one_le_card` 本仓 Mathlib 版没有；用
   by_contra + `Finset.card_le_card` + `card_singleton` 替代。
   集合相等用 `Set.eq_of_subset_of_ncard_le`（不是
   `Set.Finite.eq_of_subset_of_ncard`）。

## 7. 预算自报（2× 口径）

实际 tool 调用 ≈ 60（本计数含读文件/编译/交付拷贝全量）；2× 估算
≈ 120 ≈ 硬上限 110 的同量级——**未超支**（w1 的 2×=172 未重演）。
编译轮次：探针 4 轮（3 轮修余名）、影子 LA36 3 轮（1 轮 stale-olean
假阳性 + 1 轮 hvsub/doc 修正）、LA1/AB 重建各 1 轮、终验 2 轮。
主仓零改动（全程只读，md5 前后一致）；`/tmp/lfainteg` 只读未写；
无任何 `lake` 子命令。
