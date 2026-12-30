/-
Copyright (c) 2026 Александр. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Александр
-/

import DoublingRules.Basic

/-!
# Нотация для правил умножения

В `rule_lr<-yn_r` буквы `lr` выбирают левую ветвь первого числа и правую второго.
`<` меняет множители местами, `>` сохраняет порядок. Затем идёт знак результата.
Буквы `yn` задают сопряжение для исходных множителей до перестановки
(`y` — применить, `n` — пропустить). Последняя буква выбирает ветвь результата.
-/

namespace DoublingRules.Notation

open Lean

-- Только эти четыре имени могут начинать правило. Вне нотации они остаются идентификаторами.
declare_syntax_cat ruleHead (behavior := symbol)
syntax &"rule_ll" : ruleHead
syntax &"rule_lr" : ruleHead
syntax &"rule_rl" : ruleHead
syntax &"rule_rr" : ruleHead

declare_syntax_cat ruleOp
syntax ">" "+" : ruleOp
syntax ">" "-" : ruleOp
syntax "<" "+" : ruleOp
syntax "<" "-" : ruleOp
syntax "<-" : ruleOp  -- Без пробела Lean читает `<-` как один токен.

declare_syntax_cat ruleTail (behavior := symbol)
syntax &"nn_l" : ruleTail
syntax &"nn_r" : ruleTail
syntax &"ny_l" : ruleTail
syntax &"ny_r" : ruleTail
syntax &"yn_l" : ruleTail
syntax &"yn_r" : ruleTail
syntax &"yy_l" : ruleTail
syntax &"yy_r" : ruleTail

-- При неполном совпадении (например, `rule_ll < -x`) Lean разбирает обычное выражение.
syntax:max atomic(ruleHead ruleOp ruleTail) : term

macro_rules
  | `($head:ruleHead $op:ruleOp $tail:ruleTail) => do
      let (left, right) ← match head with
        | `(ruleHead| rule_ll) => pure (← `(.left), ← `(.left))
        | `(ruleHead| rule_lr) => pure (← `(.left), ← `(.right))
        | `(ruleHead| rule_rl) => pure (← `(.right), ← `(.left))
        | `(ruleHead| rule_rr) => pure (← `(.right), ← `(.right))
        | _ => Macro.throwUnsupported
      let (swap, sign) ← match op with
        | `(ruleOp| > +) => pure (← `(.normal), ← `(.positive))
        | `(ruleOp| > -) => pure (← `(.normal), ← `(.negative))
        | `(ruleOp| < +) => pure (← `(.swapped), ← `(.positive))
        | `(ruleOp| < -) | `(ruleOp| <-) => pure (← `(.swapped), ← `(.negative))
        | _ => Macro.throwUnsupported
      let (lc, rc, placement) ← match tail with
        | `(ruleTail| nn_l) => pure (← `(.normal), ← `(.normal), ← `(.left))
        | `(ruleTail| nn_r) => pure (← `(.normal), ← `(.normal), ← `(.right))
        | `(ruleTail| ny_l) => pure (← `(.normal), ← `(.conjugated), ← `(.left))
        | `(ruleTail| ny_r) => pure (← `(.normal), ← `(.conjugated), ← `(.right))
        | `(ruleTail| yn_l) => pure (← `(.conjugated), ← `(.normal), ← `(.left))
        | `(ruleTail| yn_r) => pure (← `(.conjugated), ← `(.normal), ← `(.right))
        | `(ruleTail| yy_l) => pure (← `(.conjugated), ← `(.conjugated), ← `(.left))
        | `(ruleTail| yy_r) => pure (← `(.conjugated), ← `(.conjugated), ← `(.right))
        | _ => Macro.throwUnsupported
      `(({
        leftHandBranch := $left
        rightHandBranch := $right
        swap := $swap
        sign := $sign
        leftHandConjugation := $lc
        rightHandConjugation := $rc
        placement := $placement
      } : Rule))

end DoublingRules.Notation
