import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L10 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y x))
def L11 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y y))
def L820 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op x x) (op y y)))
def L840 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y x) (op z z)))
def L1285 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op (op x y) x) x))
def L1848 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y x)) (op x y))
def L2455 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op (op x y) z)) w)
def L2897 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x (op y z)) w) w)
def L3337 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op z (op w x)))
def L3933 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op x (op y z)) w)
def L4189 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op y z) w) w)
def L4285 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op x (op y z))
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

theorem c840_2897_disprove : ¬ (∀ (A : Type) (op : A → A → A), L840 A op → L2897 A op) := by
  intro claim
  exact (by unfold L2897; decide : ¬ L2897 Bool m4) (claim Bool m4 (by unfold L840; decide))
#print axioms c840_2897_disprove

theorem c840_1848_disprove : ¬ (∀ (A : Type) (op : A → A → A), L840 A op → L1848 A op) := by
  intro claim
  exact (by unfold L1848; decide : ¬ L1848 Bool m4) (claim Bool m4 (by unfold L840; decide))
#print axioms c840_1848_disprove

theorem c840_4189_disprove : ¬ (∀ (A : Type) (op : A → A → A), L840 A op → L4189 A op) := by
  intro claim
  exact (by unfold L4189; decide : ¬ L4189 Bool m4) (claim Bool m4 (by unfold L840; decide))
#print axioms c840_4189_disprove

theorem c840_3933_disprove : ¬ (∀ (A : Type) (op : A → A → A), L840 A op → L3933 A op) := by
  intro claim
  exact (by unfold L3933; decide : ¬ L3933 Bool m4) (claim Bool m4 (by unfold L840; decide))
#print axioms c840_3933_disprove

theorem c840_3337_disprove : ¬ (∀ (A : Type) (op : A → A → A), L840 A op → L3337 A op) := by
  intro claim
  exact (by unfold L3337; decide : ¬ L3337 Bool m4) (claim Bool m4 (by unfold L840; decide))
#print axioms c840_3337_disprove

theorem c840_10_prove : (∀ (A : Type) (op : A → A → A), L840 A op → L10 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 (op v1 v0)) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h (op v1 v0) (op v1 v0) (op v1 v0))))) (Eq.symm (h v0 v1 (op (op v1 v0) (op v1 v0)))))
  exact (Eq.symm (derived1 x y))
#print axioms c840_10_prove

theorem c840_820_prove : (∀ (A : Type) (op : A → A → A), L840 A op → L820 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c840_820_prove

theorem c840_1285_disprove : ¬ (∀ (A : Type) (op : A → A → A), L840 A op → L1285 A op) := by
  intro claim
  exact (by unfold L1285; decide : ¬ L1285 Bool m4) (claim Bool m4 (by unfold L840; decide))
#print axioms c840_1285_disprove

theorem c840_2455_disprove : ¬ (∀ (A : Type) (op : A → A → A), L840 A op → L2455 A op) := by
  intro claim
  exact (by unfold L2455; decide : ¬ L2455 Bool m4) (claim Bool m4 (by unfold L840; decide))
#print axioms c840_2455_disprove

theorem c840_4285_disprove : ¬ (∀ (A : Type) (op : A → A → A), L840 A op → L4285 A op) := by
  intro claim
  exact (by unfold L4285; decide : ¬ L4285 Bool m4) (claim Bool m4 (by unfold L840; decide))
#print axioms c840_4285_disprove
