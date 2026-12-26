-- Modified for relative-consistency: ported to the Lean module system.
module

public import YesMetaZFC.Tactic.Balance
public import YesMetaZFC.Tactic.Forward
public import YesMetaZFC.Tactic.Slots
public import YesMetaZFC.Tactic.LocalAlias

@[expose] public section

/-!
# 不依赖数学模块的证明语法

定义和定理的参数复用、局部结论、存在消去与配平随根节点导入。
依赖模型构造定理的记号由上层入口提供。
-/
