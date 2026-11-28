# lppin — LP id-binding DEF-FIX 发射模板

> 章程：`docs/def-fix-charters/lp-id-binding/charter.md`（用户 2026-11-28 明批方向 A）。
> 来源车道：`lp-pin-1c-w1`（2026-11-28 PASS；快照
> `~/c17_backup/lane_snapshots/lp-pin-1c-w1/`）。
> 本目录是**生成器规范/模板**，不是可编译 Lean、不被 import。

## 文件

- `pin_emit.lean.tmpl` — 四发件模板：
  1. 骨架叶目标 `LpTerminalCertified "<ID>"` → `LpTerminalCertifiedPinned "<ID>"`
     （闭合 `⟨MOD.pin⟩`；未到的保留 `sorry`）。
  2. 片装配升级：`lpAll<Chunk>Pinned`（末条 `rcases hid with rfl | hnil`）
     + 冻结桥 `AllLpTerminalCertifiedPinned.toCertified`。
  3. 产物模块第 6 件 `def pin : LpTerminalPin "<ID>"`（9 行）。
  4. infeasible 支（189 条）形状：`LPSchemaFarkas.LpTerminalInfeasiblePin`。

## 关键 ERRATA（pilot 实测，勿重犯）

- **E1**：174 个骨架文件每个都自带真实片装配；只改叶签名会断掉 `LPAll`。
  旧末条 `exact lpT<last>` 依赖旧谓词不含 id 的 defeq，pinned 下必须显式
  `rcases hid with rfl | hnil`。
- **E2**：infeasible pin 已存在（`Kepler/Text/LP/LPSchemaFarkas.lean:179`），
  形状 = `LpInfeasCert { case : LpTerminalCase, core : LpFarkasCore }` +
  `LpInfeasCheck`；189 叶缺的是 `case` 全量字面量，不是 pin 形状。
- **E3**：pinned 叶闭合是 `⟨pin⟩`；`LpTerminalPin.toCertified` 只用于片装配层
  的冻结转发。
- **E4**：pin 只钉 id↔(graphId,ti)，不钉 payload 归属；`LPCert` NEEDS ②
  仍另案。
- **E5**：copy 式开池会继承主仓 `.lake-432/.../shadow/` 的 4 条符号链接；
  开池后删 `pool/shadow`，核查 `find -type l` = 0。

## 已验证样板

`lean/Kepler/LP/PilotCM204880136538/PilotPin.lean`（id `"204880136538_t0000"`）：
`pilotPin`/`pilotPinned`/`pilotCertified` 全 `[propext, Classical.choice,
Quot.sound]`；4.88 s / 5.64 GB / 19,720 B olean。阶段 4 前须单槽编一次
`LPIds`（118.15 s / 18.44 GB / 71.4 MB olean）。
