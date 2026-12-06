import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L1352 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z x) x) w))
def L1396 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z z) w) y))
def L1624 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op w (op u y)))
def L2436 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z (op w u))) y)
def L2501 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op x x) z)) z)
def L2882 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op y z)) x) x)
def L2908 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op x x)) z) w)
def L3207 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) y) w) z)
def L3619 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op z x) w))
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

theorem c2908_2_prove : (∀ (A : Type) (op : A → A → A), L2908 A op → L2 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0 (op v2 v2))))) (Eq.symm (h v1 v2 (op v0 (op v0 v0)) v0)))
  have derived4 : ∀ v0 v1 : A, v0 = v1 := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v0))) (derived1 (op (op v0 (op v0 v0)) v0) v0 v1))
  exact (derived4 x y)
#print axioms c2908_2_prove

theorem c2_3207_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3207 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3207_prove

theorem c2908_3207_prove : (∀ (A : Type) (op : A → A → A), L2908 A op → L3207 A op) := fun A op h => c2_3207_prove A op (c2908_2_prove A op h)
#print axioms c2908_3207_prove

theorem c2_1624_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1624 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1624_prove

theorem c2908_1624_prove : (∀ (A : Type) (op : A → A → A), L2908 A op → L1624 A op) := fun A op h => c2_1624_prove A op (c2908_2_prove A op h)
#print axioms c2908_1624_prove

theorem c2_3619_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3619 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3619_prove

theorem c2908_3619_prove : (∀ (A : Type) (op : A → A → A), L2908 A op → L3619 A op) := fun A op h => c2_3619_prove A op (c2908_2_prove A op h)
#print axioms c2908_3619_prove

theorem c2_2501_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2501 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2501_prove

theorem c2908_2501_prove : (∀ (A : Type) (op : A → A → A), L2908 A op → L2501 A op) := fun A op h => c2_2501_prove A op (c2908_2_prove A op h)
#print axioms c2908_2501_prove

theorem c2_1352_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1352 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1352_prove

theorem c2908_1352_prove : (∀ (A : Type) (op : A → A → A), L2908 A op → L1352 A op) := fun A op h => c2_1352_prove A op (c2908_2_prove A op h)
#print axioms c2908_1352_prove

theorem c2_2882_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2882 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2882_prove

theorem c2908_2882_prove : (∀ (A : Type) (op : A → A → A), L2908 A op → L2882 A op) := fun A op h => c2_2882_prove A op (c2908_2_prove A op h)
#print axioms c2908_2882_prove

theorem c2_2436_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2436 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2436_prove

theorem c2908_2436_prove : (∀ (A : Type) (op : A → A → A), L2908 A op → L2436 A op) := fun A op h => c2_2436_prove A op (c2908_2_prove A op h)
#print axioms c2908_2436_prove

theorem c2_1396_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1396 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1396_prove

theorem c2908_1396_prove : (∀ (A : Type) (op : A → A → A), L2908 A op → L1396 A op) := fun A op h => c2_1396_prove A op (c2908_2_prove A op h)
#print axioms c2908_1396_prove
