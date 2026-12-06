import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L14 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x y))
def L204 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op x x)) y)
def L1276 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op (op x x) x) y))
def L1296 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op x z) x) y))
def L1536 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op z (op x y)))
def L2109 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) z) (op x z))
def L2135 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) y) (op x y))
def L2196 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) z) (op x y))
def L2477 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op y z) x)) y)
def L2552 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op y z) x)) z)
def L3825 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z z) (op y z))
def L4350 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op z (op y x))
def m0 (a b : Bool) := if a then (if b then false else false) else (if b then false else false)
def m1 (a b : Bool) := if a then (if b then false else false) else (if b then false else true)
def m2 (a b : Bool) := if a then (if b then false else false) else (if b then true else false)
def m3 (a b : Bool) := if a then (if b then false else false) else (if b then true else true)
def m4 (a b : Bool) := if a then (if b then false else true) else (if b then false else false)
def m5 (a b : Bool) := if a then (if b then false else true) else (if b then false else true)
def m6 (a b : Bool) := if a then (if b then false else true) else (if b then true else false)
def m7 (a b : Bool) := if a then (if b then false else true) else (if b then true else true)
def m8 (a b : Bool) := if a then (if b then true else false) else (if b then false else false)
def m9 (a b : Bool) := if a then (if b then true else false) else (if b then false else true)
def m10 (a b : Bool) := if a then (if b then true else false) else (if b then true else false)
def m11 (a b : Bool) := if a then (if b then true else false) else (if b then true else true)
def m12 (a b : Bool) := if a then (if b then true else true) else (if b then false else false)
def m13 (a b : Bool) := if a then (if b then true else true) else (if b then false else true)
def m14 (a b : Bool) := if a then (if b then true else true) else (if b then true else false)
def m15 (a b : Bool) := if a then (if b then true else true) else (if b then true else true)

theorem c2196_204_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2196 A op → L204 A op) := by
  intro claim
  exact (by unfold L204; decide : ¬ L204 Bool m6) (claim Bool m6 (by unfold L2196; decide))
#print axioms c2196_204_disprove

theorem c2196_1276_prove : (∀ (A : Type) (op : A → A → A), L2196 A op → L1276 A op) := by
  intro A op h x y
  have step0 : x = (op (op (op y (op y x)) (op y x)) (op x y)) := h x y (op y x)
  have step1 : y = (op (op (op x x) x) (op y x)) := h y x x
  have step2 : x = (op (op (op x x) x) (op x x)) := h x x x
  have step3 : (op (op (op (op x x) x) x) (op (op (op x x) x) (op x x))) = (op (op (op (op x x) x) x) x) := congr (congrArg op rfl) (Eq.symm step2)
  have step4 : (op (op x x) x) = (op (op (op (op x x) x) x) (op (op (op x x) x) (op x x))) := h (op (op x x) x) (op x x) x
  have step5 : (op x x) = (op (op (op x x) x) (op (op x x) x)) := h (op x x) x x
  have step6 : (op (op (op (op (op x x) x) x) x) (op (op (op x x) x) (op (op x x) x))) = (op (op (op x x) x) (op x x)) := congr (congrArg op (Eq.trans (Eq.symm step3) (Eq.symm step4))) (Eq.symm step5)
  have step7 : (op (op x x) x) = (op (op (op (op (op x x) x) x) x) (op (op (op x x) x) (op (op x x) x))) := h (op (op x x) x) (op (op x x) x) x
  have step8 : (op x (op y x)) = (op (op (op x x) x) (op y x)) := congr (congrArg op (Eq.trans (Eq.trans step2 (Eq.symm step6)) (Eq.symm step7))) rfl
  have step9 : (op y (op y x)) = (op (op x (op y x)) (op y x)) := congr (congrArg op (Eq.trans step1 (Eq.symm step8))) rfl
  have step10 : (op (op (op x (op y x)) (op y x)) (op y x)) = (op (op y (op y x)) (op y x)) := congr (congrArg op (Eq.symm step9)) rfl
  have step11 : y = (op (op (op x (op y x)) (op y x)) (op y x)) := h y x (op y x)
  have step12 : (op x y) = (op (op (op x x) x) y) := congr (congrArg op (Eq.trans (Eq.trans step2 (Eq.symm step6)) (Eq.symm step7))) rfl
  have step13 : (op (op (op y (op y x)) (op y x)) (op x y)) = (op y (op (op (op x x) x) y)) := congr (congrArg op (Eq.trans (Eq.symm step10) (Eq.symm step11))) step12
  exact (Eq.trans step0 step13)
#print axioms c2196_1276_prove

theorem c2196_2135_prove : (∀ (A : Type) (op : A → A → A), L2196 A op → L2135 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c2196_2135_prove

theorem c2196_1536_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2196 A op → L1536 A op) := by
  intro claim
  exact (by unfold L1536; decide : ¬ L1536 Bool m6) (claim Bool m6 (by unfold L2196; decide))
#print axioms c2196_1536_disprove

theorem c2196_2109_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2196 A op → L2109 A op) := by
  intro claim
  exact (by unfold L2109; decide : ¬ L2109 Bool m6) (claim Bool m6 (by unfold L2196; decide))
#print axioms c2196_2109_disprove

theorem c2196_1296_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2196 A op → L1296 A op) := by
  intro claim
  exact (by unfold L1296; decide : ¬ L1296 Bool m6) (claim Bool m6 (by unfold L2196; decide))
#print axioms c2196_1296_disprove

theorem c2196_3825_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2196 A op → L3825 A op) := by
  intro claim
  exact (by unfold L3825; decide : ¬ L3825 Bool m6) (claim Bool m6 (by unfold L2196; decide))
#print axioms c2196_3825_disprove

theorem c2196_2477_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2196 A op → L2477 A op) := by
  intro claim
  exact (by unfold L2477; decide : ¬ L2477 Bool m6) (claim Bool m6 (by unfold L2196; decide))
#print axioms c2196_2477_disprove

theorem c2196_4350_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2196 A op → L4350 A op) := by
  intro claim
  exact (by unfold L4350; decide : ¬ L4350 Bool m6) (claim Bool m6 (by unfold L2196; decide))
#print axioms c2196_4350_disprove
