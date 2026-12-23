import DoublingRules.Operations.Add.Basic

/-!
# DoublingRules Add lemmas

леммы о сложении.
-/

namespace DoublingRules.Add.Lemmas

theorem add_comm (rules : Rules) (Hcomm : CommRules rules)
  (n : ℕ) (α β : Number rules.α n) : add rules α β = add rules β α := by
    induction n with
    | zero =>
      cases α with | ofBase a
      cases β with | ofBase b
      simp only [add, Hcomm.add_comm a b]
    | succ n' IHn' =>
      cases α with | btree lα rα
      cases β with | btree lβ rβ
      simp only [add, IHn' lα lβ, IHn' rα rβ]

end DoublingRules.Add.Lemmas

