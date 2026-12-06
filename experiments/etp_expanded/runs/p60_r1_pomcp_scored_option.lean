import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L15 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x z))
def L475 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op y (op x z))))
def L814 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op (op w u) w)))
def L1088 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x (op y z)) x))
def L2099 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) y) (op x z))
def L2289 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op x (op y (op z w))) u)
def L2335 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y (op x z))) z)
def L2985 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z x)) w) x)
def L3504 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op y (op (op z w) y))
def L4519 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op x w) y)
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

theorem c814_5_prove : (∀ (A : Type) (op : A → A → A), L814 A op → L5 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op (op p p) p))) := h p p p p p
    have step1 : q = (op p (op p (op (op p p) p))) := h p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c814_5_prove

theorem c5_1088_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1088 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y hole)) (Eq.symm (h x (op x (op y z)))))) (Eq.symm (h x y)))))
#print axioms c5_1088_prove

theorem c814_1088_prove : (∀ (A : Type) (op : A → A → A), L814 A op → L1088 A op) := fun A op h => c5_1088_prove A op (c814_5_prove A op h)
#print axioms c814_1088_prove

theorem c5_2985_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2985 A op) := by
  intro A op h w x y z
  exact (h x (op (op y (op z x)) w))
#print axioms c5_2985_prove

theorem c814_2985_prove : (∀ (A : Type) (op : A → A → A), L814 A op → L2985 A op) := fun A op h => c5_2985_prove A op (c814_5_prove A op h)
#print axioms c814_2985_prove

theorem c814_475_prove : (∀ (A : Type) (op : A → A → A), L814 A op → L475 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op (op p p) p))) := h p p p p p
    have step1 : q = (op p (op p (op (op p p) p))) := h p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c814_475_prove

theorem c814_2_prove : (∀ (A : Type) (op : A → A → A), L814 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op (op p p) p))) := h p p p p p
    have step1 : q = (op p (op p (op (op p p) p))) := h p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c814_2_prove

theorem c2_3504_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3504 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3504_prove

theorem c814_3504_prove : (∀ (A : Type) (op : A → A → A), L814 A op → L3504 A op) := fun A op h => c2_3504_prove A op (c814_2_prove A op h)
#print axioms c814_3504_prove

theorem c2_2335_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2335 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2335_prove

theorem c814_2335_prove : (∀ (A : Type) (op : A → A → A), L814 A op → L2335 A op) := fun A op h => c2_2335_prove A op (c814_2_prove A op h)
#print axioms c814_2335_prove

theorem c2_2099_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2099 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2099_prove

theorem c814_2099_prove : (∀ (A : Type) (op : A → A → A), L814 A op → L2099 A op) := fun A op h => c2_2099_prove A op (c814_2_prove A op h)
#print axioms c814_2099_prove

theorem c2_2289_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2289 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2289_prove

theorem c814_2289_prove : (∀ (A : Type) (op : A → A → A), L814 A op → L2289 A op) := fun A op h => c2_2289_prove A op (c814_2_prove A op h)
#print axioms c814_2289_prove

theorem c2_4519_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4519 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4519_prove

theorem c814_4519_prove : (∀ (A : Type) (op : A → A → A), L814 A op → L4519 A op) := fun A op h => c2_4519_prove A op (c814_2_prove A op h)
#print axioms c814_4519_prove
