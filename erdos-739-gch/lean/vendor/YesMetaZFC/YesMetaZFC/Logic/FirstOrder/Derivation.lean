-- Modified for relative-consistency: ported to the Lean module system.
module

public import YesMetaZFC.Logic.FirstOrder.Derivation.Core
public import YesMetaZFC.Logic.FirstOrder.Derivation.Quantifier
public import YesMetaZFC.Model.FirstOrder.Soundness
public import YesMetaZFC.Logic.FirstOrder.Derivation.Structural
public import YesMetaZFC.Logic.FirstOrder.Derivation.Classical
public import YesMetaZFC.Logic.FirstOrder.Derivation.Propositional
public import YesMetaZFC.Logic.FirstOrder.Derivation.Consistency
public import YesMetaZFC.Logic.FirstOrder.Derivation.Equality

@[expose] public section

/-!
# 一阶 Derives 证明核入口
这里统一导出新语义核的一阶推导对象、替换语义、结构接口、经典接口、一致性、
等词接口和 soundness 定理。完备性与自动化后端保持在更高层模块。
-/
