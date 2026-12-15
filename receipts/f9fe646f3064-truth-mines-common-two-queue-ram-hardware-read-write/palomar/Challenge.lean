module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt f9fe646f3064; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   CommonTwoQueue.RAM.Memory
--   CommonTwoQueue.RAM.hardware.action
--   CommonTwoQueue.RAM.Op.write
--   CommonTwoQueue.RAM.Op.read
--   CommonTwoQueue.RAM.hardware.init
--   CommonTwoQueue.RAM.Op.test
--   CommonTwoQueue.Bits
--   CommonTwoQueue.FIFO
--   CommonTwoQueue.Request.enqueue
--   CommonTwoQueue.Answer.ack
--   CommonTwoQueue.Request.dequeue
--   CommonTwoQueue.Answer.item
--   CommonTwoQueue.Answer.empty
--   CommonTwoQueue.Answer
--   CommonTwoQueue.Effective.ActionRule
--   CommonTwoQueue.Correct
--   CommonTwoQueue.RAM.hardware

theorem CommonTwoQueue.ram_hardware_read_write :
    ∀ {L K V : Type} [inst : DecidableEq L] [inst_1 : DecidableEq K]
      [inst_2 : Inhabited V] (m : CommonTwoQueue.RAM.Memory L K V) (r r' : L) (k : K) (v : V),
      r' ≠ r →
        have m₁ := (CommonTwoQueue.RAM.hardware.action m (CommonTwoQueue.RAM.Op.write r v)).1;
        have res := CommonTwoQueue.RAM.hardware.action m₁ (CommonTwoQueue.RAM.Op.read r);
        res.1 = m₁ ∧ res.2.1 = v ∧ m₁.reg r' = m.reg r' ∧ m₁.bit k = m.bit k := by
  sorry

theorem CommonTwoQueue.ram_hardware_test_and_set :
    ∀ {L K V : Type} [inst : DecidableEq L] [inst_1 : DecidableEq K]
      [inst_2 : Inhabited V] (k k' : K) (r : L),
      k' ≠ k →
        have init := CommonTwoQueue.RAM.hardware.init;
        have step₁ := CommonTwoQueue.RAM.hardware.action init (CommonTwoQueue.RAM.Op.test k);
        have step₂ := CommonTwoQueue.RAM.hardware.action step₁.1 (CommonTwoQueue.RAM.Op.test k);
        step₁.2.2 = false ∧
          step₁.1.bit k = true ∧ step₂.2.2 = true ∧ step₂.1.bit k = true ∧ step₁.1.bit k' = false ∧ step₁.1.reg r = default := by
  sorry

theorem CommonTwoQueue.fifo_sequential_example :
    ∀ (x y : CommonTwoQueue.Bits),
      CommonTwoQueue.FIFO [] (CommonTwoQueue.Request.enqueue x) CommonTwoQueue.Answer.ack [x] ∧
        CommonTwoQueue.FIFO [x] (CommonTwoQueue.Request.enqueue y) CommonTwoQueue.Answer.ack [x, y] ∧
          CommonTwoQueue.FIFO [x, y] CommonTwoQueue.Request.dequeue (CommonTwoQueue.Answer.item x) [y] ∧
            CommonTwoQueue.FIFO [y] CommonTwoQueue.Request.dequeue (CommonTwoQueue.Answer.item y) [] ∧
              CommonTwoQueue.FIFO [] CommonTwoQueue.Request.dequeue CommonTwoQueue.Answer.empty [] ∧
                (∀ (a : CommonTwoQueue.Answer) (q : List CommonTwoQueue.Bits),
                    CommonTwoQueue.FIFO [x, y] CommonTwoQueue.Request.dequeue a q →
                      a = CommonTwoQueue.Answer.item x ∧ q = [y]) ∧
                  ∀ (a : CommonTwoQueue.Answer) (q : List CommonTwoQueue.Bits),
                    CommonTwoQueue.FIFO [] CommonTwoQueue.Request.dequeue a q → a = CommonTwoQueue.Answer.empty ∧ q = [] := by
  sorry

theorem CommonTwoQueue.waitFreeExactFIFO :
    ∀ (n : ℕ),
      2 ≤ n → ∃ d, CommonTwoQueue.Effective.ActionRule d ∧ CommonTwoQueue.Correct CommonTwoQueue.RAM.hardware d := by
  sorry

end