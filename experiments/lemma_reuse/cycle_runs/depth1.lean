import Lean

set_option maxHeartbeats 16000000

set_option maxRecDepth 100000
def twice (x : Fin 31) : Fin 31 := ⟨(2*x.val)%31, Nat.mod_lt _ (by decide)⟩
def shift (x : Fin 31) : Fin 31 := ⟨(x.val+1)%31, Nat.mod_lt _ (by decide)⟩
def steps (f : Fin 31 → Fin 31) : Nat → Fin 31 → Fin 31
  | 0, x => x
  | n+1, x => f (steps f n x)
def F := steps twice 5
def G := steps shift 31

theorem certFGGF : ∀ x : Fin 31, F (G (G (F (x)))) = x := by decide
#print axioms certFGGF

theorem certGFGF : ∀ x : Fin 31, G (F (G (F (x)))) = x := by decide
#print axioms certGFGF

theorem certFFGG : ∀ x : Fin 31, F (F (G (G (x)))) = x := by decide
#print axioms certFFGG

theorem certGFFG : ∀ x : Fin 31, G (F (F (G (x)))) = x := by decide
#print axioms certGFFG

theorem certFGFG : ∀ x : Fin 31, F (G (F (G (x)))) = x := by decide
#print axioms certFGFG

theorem certGGFF : ∀ x : Fin 31, G (G (F (F (x)))) = x := by decide
#print axioms certGGFF
