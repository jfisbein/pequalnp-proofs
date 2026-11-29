import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72294

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 9]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [3, 17]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [14, 19]⟩,
    ⟨.and, [18, 20]⟩,
    ⟨.or, [21, 22]⟩], 23⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst g <;> simp

theorem reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  decide

end PEqualNP.Outside.L_meta_72294

theorem PEqualNP.Outside.L_meta_72294 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658530 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_72294.witness, PEqualNP.Outside.L_meta_72294.fan, PEqualNP.Outside.L_meta_72294.reads, by decide, by decide⟩
