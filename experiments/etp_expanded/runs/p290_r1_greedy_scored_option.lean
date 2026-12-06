import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L15 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x z))
def L684 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op (op y z) z)))
def L788 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op z w) z)))
def L947 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z x) (op y x)))
def L1283 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op x x) z) z))
def L1692 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) (op (op y x) y))
def L1912 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x z)) (op z x))
def L2277 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y (op z y))) x)
def L3382 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op x (op x w)))
def L4664 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) y) = (op (op z x) w)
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

theorem c1283_2_prove : (∀ (A : Type) (op : A → A → A), L1283 A op → L2 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op (op v2 v2) (op (op (op v1 v1) v0) v0)) v0)))) (Eq.symm (h v2 v0 (op (op (op v1 v1) v0) v0))))
  have derived4 : ∀ v0 v1 : A, v0 = v1 := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0))) (derived1 v0 (op (op (op v0 v0) v0) v0) v1))
  exact (derived4 x y)
#print axioms c1283_2_prove

theorem c2_4664_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4664 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4664_prove

theorem c1283_4664_prove : (∀ (A : Type) (op : A → A → A), L1283 A op → L4664 A op) := fun A op h => c2_4664_prove A op (c1283_2_prove A op h)
#print axioms c1283_4664_prove

theorem c2_3382_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3382 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3382_prove

theorem c1283_3382_prove : (∀ (A : Type) (op : A → A → A), L1283 A op → L3382 A op) := fun A op h => c2_3382_prove A op (c1283_2_prove A op h)
#print axioms c1283_3382_prove

theorem c2_2277_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2277 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2277_prove

theorem c1283_2277_prove : (∀ (A : Type) (op : A → A → A), L1283 A op → L2277 A op) := fun A op h => c2_2277_prove A op (c1283_2_prove A op h)
#print axioms c1283_2277_prove

theorem c2_947_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L947 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_947_prove

theorem c1283_947_prove : (∀ (A : Type) (op : A → A → A), L1283 A op → L947 A op) := fun A op h => c2_947_prove A op (c1283_2_prove A op h)
#print axioms c1283_947_prove

theorem c2_788_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L788 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_788_prove

theorem c1283_788_prove : (∀ (A : Type) (op : A → A → A), L1283 A op → L788 A op) := fun A op h => c2_788_prove A op (c1283_2_prove A op h)
#print axioms c1283_788_prove

theorem c2_684_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L684 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_684_prove

theorem c1283_684_prove : (∀ (A : Type) (op : A → A → A), L1283 A op → L684 A op) := fun A op h => c2_684_prove A op (c1283_2_prove A op h)
#print axioms c1283_684_prove

theorem c2_1912_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1912 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1912_prove

theorem c1283_1912_prove : (∀ (A : Type) (op : A → A → A), L1283 A op → L1912 A op) := fun A op h => c2_1912_prove A op (c1283_2_prove A op h)
#print axioms c1283_1912_prove

theorem c2_1692_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1692 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1692_prove

theorem c1283_1692_prove : (∀ (A : Type) (op : A → A → A), L1283 A op → L1692 A op) := fun A op h => c2_1692_prove A op (c1283_2_prove A op h)
#print axioms c1283_1692_prove
