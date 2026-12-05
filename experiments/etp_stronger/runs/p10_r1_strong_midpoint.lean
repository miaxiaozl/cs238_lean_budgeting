import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L2314 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x (op z y))) x)
def L2855 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x (op x y)) y) x)
def L4115 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op (op y z) w) w)
def L4120 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op (op x x) y) x)
def L4242 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z w) x) x)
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

theorem c4242_2855_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4242 A op → L2855 A op) := by
  intro claim
  exact (by unfold L2855; decide : ¬ L2855 Bool m0) (claim Bool m0 (by unfold L4242; decide))
#print axioms c4242_2855_disprove

theorem c5_2314_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2314 A op) := by
  intro A op h x y z
  exact (h x (op y (op x (op z y))))
#print axioms c5_2314_prove

theorem c4242_4115_prove : (∀ (A : Type) (op : A → A → A), L4242 A op → L4115 A op) := by
  intro A op h w x y z
  have step0 : (op x x) = (op (op (op w w) x) x) := h w x x w
  have step1 : (op x w) = (op (op (op w w) x) x) := h w x w w
  have step2 : (op x w) = (op (op (op (op w w) w) x) x) := h w x w (op w w)
  have step3 : (op w w) = (op (op (op w w) w) w) := h w w w w
  have step4 : (op (op (op (op w w) w) w) w) = (op (op w w) w) := congr (congrArg op (Eq.symm step3)) rfl
  have step5 : (op w w) = (op (op (op (op w w) w) w) w) := h w w w (op w w)
  have step6 : (op (op (op w w) w) x) = (op (op w w) x) := congr (congrArg op (Eq.trans (Eq.symm step4) (Eq.symm step5))) rfl
  have step7 : (op (op w w) x) = (op (op (op w w) (op w w)) (op w w)) := h w (op w w) x w
  have step8 : (op (op w w) w) = (op (op (op w w) (op w w)) (op w w)) := h w (op w w) w w
  have step9 : (op (op (op (op w w) w) x) x) = (op (op w w) x) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans step6 step7) (Eq.symm step8)) (Eq.symm step4)) (Eq.symm step5))) rfl
  have step10 : (op w w) = (op (op (op y z) w) w) := h z w w y
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step1)) step2) step9) step7) (Eq.symm step8)) (Eq.symm step4)) (Eq.symm step5)) step10)
#print axioms c4242_4115_prove

theorem c4120_4115_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4120 A op → L4115 A op) := by
  intro claim
  exact (by unfold L4115; decide : ¬ L4115 Bool m3) (claim Bool m3 (by unfold L4120; decide))
#print axioms c4120_4115_disprove

theorem c4_2855_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L2855 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op hole y) x)) (Eq.symm (h x (op x y))))) (congrArg (fun hole => (op hole x)) (Eq.symm (h x y)))) (Eq.symm (h x x)))))
#print axioms c4_2855_prove

theorem c4242_2314_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4242 A op → L2314 A op) := by
  intro claim
  exact (by unfold L2314; decide : ¬ L2314 Bool m0) (claim Bool m0 (by unfold L4242; decide))
#print axioms c4242_2314_disprove

theorem c5_2855_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2855 A op) := by
  intro A op h x y
  exact (h x (op (op x (op x y)) y))
#print axioms c5_2855_prove

theorem c4120_2314_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4120 A op → L2314 A op) := by
  intro claim
  exact (by unfold L2314; decide : ¬ L2314 Bool m0) (claim Bool m0 (by unfold L4120; decide))
#print axioms c4120_2314_disprove

theorem c4120_2855_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4120 A op → L2855 A op) := by
  intro claim
  exact (by unfold L2855; decide : ¬ L2855 Bool m0) (claim Bool m0 (by unfold L4120; decide))
#print axioms c4120_2855_disprove
