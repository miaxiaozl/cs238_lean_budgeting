import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L27 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) z)
def L97 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w w)))
def L158 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op x z))
def L162 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op z x))
def L927 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y z) (op x y)))
def L1649 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op (op x y) z))
def L1843 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op x y)) (op z x))
def L2530 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op (op y x) x)) x)
def L3162 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y y) z) x) w)
def L3205 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) y) w) x)
def L4280 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x x)) = (op y (op z z))
def L4432 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op y x)) = (op (op x x) x)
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

theorem c158_1843_prove : (∀ (A : Type) (op : A → A → A), L158 A op → L1843 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op (op v0 v1) v2)) = (op v0 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op (op v0 v1) v2))) (Eq.symm (h v0 v1 v0)))) (Eq.symm (h (op v0 v1) (op v0 v0) v2)))
  have derived3 : ∀ v0 v1 : A, (op v0 v0) = (op v0 v1) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v0)))) (derived1 v0 v1 (op v0 v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole (op z x))) (Eq.symm (derived3 x (op x y))))) (Eq.symm (derived3 (op x x) (op z x)))) (Eq.symm (h x x x)))))
#print axioms c158_1843_prove

theorem c1649_2530_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1649 A op → L2530 A op) := by
  intro claim
  exact (by unfold L2530; decide : ¬ L2530 Bool m3) (claim Bool m3 (by unfold L1649; decide))
#print axioms c1649_2530_disprove

theorem c1649_4280_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1649 A op → L4280 A op) := by
  intro claim
  exact (by unfold L4280; decide : ¬ L4280 Bool m3) (claim Bool m3 (by unfold L1649; decide))
#print axioms c1649_4280_disprove

theorem c1649_97_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1649 A op → L97 A op) := by
  intro claim
  exact (by unfold L97; decide : ¬ L97 Bool m3) (claim Bool m3 (by unfold L1649; decide))
#print axioms c1649_97_disprove

theorem c1649_3205_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1649 A op → L3205 A op) := by
  intro claim
  exact (by unfold L3205; decide : ¬ L3205 Bool m3) (claim Bool m3 (by unfold L1649; decide))
#print axioms c1649_3205_disprove

theorem c1649_3162_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1649 A op → L3162 A op) := by
  intro claim
  exact (by unfold L3162; decide : ¬ L3162 Bool m3) (claim Bool m3 (by unfold L1649; decide))
#print axioms c1649_3162_disprove

theorem c1649_4432_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1649 A op → L4432 A op) := by
  intro claim
  exact (by unfold L4432; decide : ¬ L4432 Bool m3) (claim Bool m3 (by unfold L1649; decide))
#print axioms c1649_4432_disprove

theorem c162_1843_prove : (∀ (A : Type) (op : A → A → A), L162 A op → L1843 A op) := by
  intro A op h x y z
  exact (h x (op x y) z)
#print axioms c162_1843_prove

theorem c1649_927_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1649 A op → L927 A op) := by
  intro claim
  exact (by unfold L927; decide : ¬ L927 Bool m3) (claim Bool m3 (by unfold L1649; decide))
#print axioms c1649_927_disprove

theorem c27_1843_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L1843 A op) := by
  intro A op h x y z
  exact (h x (op x y) (op z x))
#print axioms c27_1843_prove
