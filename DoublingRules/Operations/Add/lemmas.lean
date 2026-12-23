import DoublingRules.Operations.Add.Basic

/-!
# DoublingRules Add lemmas

леммы о сложении.
-/

namespace DoublingRules.Add.Lemmas

theorem add_comm (rules : Rules) (Hcomm : BaseComm rules)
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

theorem add_zero (rules : Rules) (Hzero : BaseZero rules)
  (n : ℕ) (α : Number rules.α n) : add rules α (zero rules n) = α := by
  induction n with
  | zero =>
    cases α with | ofBase a
    simp only [add, zero, Hzero.add_zero]
  | succ n' IHn' =>
    cases α with | btree lα rα
    simp only [add, zero, IHn']

theorem zero_add (rules : Rules) (Hzero : BaseZero rules)
    (n : ℕ) (α : Number rules.α n) : add rules (zero rules n) α = α := by
  induction n with
  | zero =>
    cases α with | ofBase a
    simp only [add, zero, Hzero.zero_add]
  | succ n' IHn' =>
    cases α with | btree lα rα
    simp only [add, zero, IHn']

theorem add_neg_cancel (rules : Rules) (Hzero : BaseZero rules)
    (n : ℕ) (α : Number rules.α n) : add rules α (neg rules α) = zero rules n := by
  induction n with
  | zero =>
    cases α with | ofBase a
    simp only [add, zero, neg, Hzero.add_neg_cancel]
  | succ n' IHn' =>
    cases α with | btree lα rα
    simp only [add, zero, neg, IHn']

theorem neg_add_cancel (rules : Rules) (Hzero : BaseZero rules)
    (n : ℕ) (α : Number rules.α n) : add rules (neg rules α) α = zero rules n := by
  induction n with
  | zero =>
    cases α with | ofBase a
    simp only [add, zero, neg, Hzero.neg_add_cancel]
  | succ n' IHn' =>
    cases α with | btree lα rα
    simp only [add, zero, neg, IHn']

theorem add_assoc (rules : Rules) (Hassoc : BaseAssoc rules)
    (n : ℕ) (α β γ : Number rules.α n) :
      add rules (add rules α β) γ = add rules α (add rules β γ) := by
  induction n with
  | zero =>
    cases α with | ofBase a
    cases β with | ofBase b
    cases γ with | ofBase y
    simp only [add, Hassoc.add_assoc]
  | succ n' IHn' =>
    cases α with | btree lα rα
    cases β with | btree lβ rβ
    cases γ with | btree lγ rγ
    simp only [add, IHn']

end DoublingRules.Add.Lemmas

