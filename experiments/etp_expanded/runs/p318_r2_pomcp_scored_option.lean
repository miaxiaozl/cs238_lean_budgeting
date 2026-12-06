import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L865 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op y z) (op w y)))
def L1023 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op x (op x y)) y))
def L1056 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y (op z x)) y))
def L1119 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y (op y x)) x))
def L2752 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y y) (op y z)) w)
def L3092 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op x y) z) y) w)
def L3817 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z y) (op w w))
def L4109 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op y z) z) y)
def L4450 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op (op y z) z)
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

theorem c2752_4_prove : (∀ (A : Type) (op : A → A → A), L2752 A op → L4 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) (op p p)) p) := h p p p p
    have step1 : q = (op (op (op p p) (op p p)) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2752_4_prove

theorem c4_865_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L865 A op) := by
  intro A op h w x y z
  exact (h x (op (op y z) (op w y)))
#print axioms c4_865_prove

theorem c2752_865_prove : (∀ (A : Type) (op : A → A → A), L2752 A op → L865 A op) := fun A op h => c4_865_prove A op (c2752_4_prove A op h)
#print axioms c2752_865_prove

theorem c4_3092_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L3092 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op hole y) w)) (Eq.symm (h (op x y) z)))) (congrArg (fun hole => (op hole w)) (Eq.symm (h (op x y) y)))) (congrArg (fun hole => (op hole w)) (Eq.symm (h x y)))) (Eq.symm (h x w)))))
#print axioms c4_3092_prove

theorem c2752_3092_prove : (∀ (A : Type) (op : A → A → A), L2752 A op → L3092 A op) := fun A op h => c4_3092_prove A op (c2752_4_prove A op h)
#print axioms c2752_3092_prove

theorem c4_1023_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1023 A op) := by
  intro A op h x y
  exact (h x (op (op x (op x y)) y))
#print axioms c4_1023_prove

theorem c2752_1023_prove : (∀ (A : Type) (op : A → A → A), L2752 A op → L1023 A op) := fun A op h => c4_1023_prove A op (c2752_4_prove A op h)
#print axioms c2752_1023_prove

theorem c4_1056_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1056 A op) := by
  intro A op h x y z
  exact (h x (op (op y (op z x)) y))
#print axioms c4_1056_prove

theorem c2752_1056_prove : (∀ (A : Type) (op : A → A → A), L2752 A op → L1056 A op) := fun A op h => c4_1056_prove A op (c2752_4_prove A op h)
#print axioms c2752_1056_prove

theorem c2752_1119_prove : (∀ (A : Type) (op : A → A → A), L2752 A op → L1119 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) (op p p)) p) := h p p p p
    have step1 : q = (op (op (op p p) (op p p)) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2752_1119_prove

theorem c2752_2_prove : (∀ (A : Type) (op : A → A → A), L2752 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) (op p p)) p) := h p p p p
    have step1 : q = (op (op (op p p) (op p p)) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2752_2_prove

theorem c2_3817_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3817 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3817_prove

theorem c2752_3817_prove : (∀ (A : Type) (op : A → A → A), L2752 A op → L3817 A op) := fun A op h => c2_3817_prove A op (c2752_2_prove A op h)
#print axioms c2752_3817_prove

theorem c2_4450_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4450 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4450_prove

theorem c2752_4450_prove : (∀ (A : Type) (op : A → A → A), L2752 A op → L4450 A op) := fun A op h => c2_4450_prove A op (c2752_2_prove A op h)
#print axioms c2752_4450_prove

theorem c2_4109_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4109 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4109_prove

theorem c2752_4109_prove : (∀ (A : Type) (op : A → A → A), L2752 A op → L4109 A op) := fun A op h => c2_4109_prove A op (c2752_2_prove A op h)
#print axioms c2752_4109_prove
