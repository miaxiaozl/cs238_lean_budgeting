import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L1149 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op x x)) w))
def L2450 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op (op x y) y)) y)
def L2853 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x (op x y)) x) y)
def L3172 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y y) z) w) y)
def L3490 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op y (op (op y z) w))
def L3594 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op x w) x))
def L3602 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op y x) w))
def L3799 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z x) (op w z))
def L3964 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y (op y y)) x)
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

theorem c1149_44_prove : (∀ (A : Type) (op : A → A → A), L1149 A op → L44 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 (op v0 (op v2 v2)) v0)))) (Eq.symm (h (op (op v0 (op v1 v1)) v0) v2 v0 v0)))
  exact (derived1 x y (op y z))
#print axioms c1149_44_prove

theorem c44_3602_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3602 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y z (op (op y x) w))
#print axioms c44_3602_prove

theorem c1149_3602_prove : (∀ (A : Type) (op : A → A → A), L1149 A op → L3602 A op) := fun A op h => c44_3602_prove A op (c1149_44_prove A op h)
#print axioms c1149_3602_prove

theorem c44_3799_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3799 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y (op z x) (op w z))
#print axioms c44_3799_prove

theorem c1149_3799_prove : (∀ (A : Type) (op : A → A → A), L1149 A op → L3799 A op) := fun A op h => c44_3799_prove A op (c1149_44_prove A op h)
#print axioms c1149_3799_prove

theorem c44_3594_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3594 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y z (op (op x w) x))
#print axioms c44_3594_prove

theorem c1149_3594_prove : (∀ (A : Type) (op : A → A → A), L1149 A op → L3594 A op) := fun A op h => c44_3594_prove A op (c1149_44_prove A op h)
#print axioms c1149_3594_prove

theorem c44_3490_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3490 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x x y (op (op y z) w))
#print axioms c44_3490_prove

theorem c1149_3490_prove : (∀ (A : Type) (op : A → A → A), L1149 A op → L3490 A op) := fun A op h => c44_3490_prove A op (c1149_44_prove A op h)
#print axioms c1149_3490_prove

theorem c44_3964_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3964 A op) := by
  intro A op h x y
  exact (Eq.symm (h (op y (op y y)) x y))
#print axioms c44_3964_prove

theorem c1149_3964_prove : (∀ (A : Type) (op : A → A → A), L1149 A op → L3964 A op) := fun A op h => c44_3964_prove A op (c1149_44_prove A op h)
#print axioms c1149_3964_prove

theorem c1149_2_prove : (∀ (A : Type) (op : A → A → A), L1149 A op → L2 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 (op v0 (op v2 v2)) v0)))) (Eq.symm (h (op (op v0 (op v1 v1)) v0) v2 v0 v0)))
  have derived4 : ∀ v0 v1 : A, v0 = v1 := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v0))) (derived1 v0 (op (op v0 (op v0 v0)) v0) v1))
  exact (derived4 x y)
#print axioms c1149_2_prove

theorem c2_3172_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3172 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3172_prove

theorem c1149_3172_prove : (∀ (A : Type) (op : A → A → A), L1149 A op → L3172 A op) := fun A op h => c2_3172_prove A op (c1149_2_prove A op h)
#print axioms c1149_3172_prove

theorem c2_2450_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2450 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2450_prove

theorem c1149_2450_prove : (∀ (A : Type) (op : A → A → A), L1149 A op → L2450 A op) := fun A op h => c2_2450_prove A op (c1149_2_prove A op h)
#print axioms c1149_2450_prove

theorem c2_2853_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2853 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2853_prove

theorem c1149_2853_prove : (∀ (A : Type) (op : A → A → A), L1149 A op → L2853 A op) := fun A op h => c2_2853_prove A op (c1149_2_prove A op h)
#print axioms c1149_2853_prove
