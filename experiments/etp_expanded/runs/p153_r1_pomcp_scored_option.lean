import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L233 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y y)) z)
def L884 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x y) (op y z)))
def L1220 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z (op w u)) w))
def L1268 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op y z) z) z))
def L1980 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z y)) (op y y))
def L2269 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y (op y z))) x)
def L3137 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y x) z) w) w)
def L3727 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x y) (op z x))
def L3969 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y (op y z)) z)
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

theorem c1220_2_prove : (∀ (A : Type) (op : A → A → A), L1220 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op p (op p p)) p)) := h p p p p p
    have step1 : q = (op p (op (op p (op p p)) p)) := h p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1220_2_prove

theorem c2_1980_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1980 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1980_prove

theorem c1220_1980_prove : (∀ (A : Type) (op : A → A → A), L1220 A op → L1980 A op) := fun A op h => c2_1980_prove A op (c1220_2_prove A op h)
#print axioms c1220_1980_prove

theorem c2_3727_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3727 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3727_prove

theorem c1220_3727_prove : (∀ (A : Type) (op : A → A → A), L1220 A op → L3727 A op) := fun A op h => c2_3727_prove A op (c1220_2_prove A op h)
#print axioms c1220_3727_prove

theorem c2_3969_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3969 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3969_prove

theorem c1220_3969_prove : (∀ (A : Type) (op : A → A → A), L1220 A op → L3969 A op) := fun A op h => c2_3969_prove A op (c1220_2_prove A op h)
#print axioms c1220_3969_prove

theorem c2_2269_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2269 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2269_prove

theorem c1220_2269_prove : (∀ (A : Type) (op : A → A → A), L1220 A op → L2269 A op) := fun A op h => c2_2269_prove A op (c1220_2_prove A op h)
#print axioms c1220_2269_prove

theorem c2_3137_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3137 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3137_prove

theorem c1220_3137_prove : (∀ (A : Type) (op : A → A → A), L1220 A op → L3137 A op) := fun A op h => c2_3137_prove A op (c1220_2_prove A op h)
#print axioms c1220_3137_prove

theorem c2_1268_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1268 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1268_prove

theorem c1220_1268_prove : (∀ (A : Type) (op : A → A → A), L1220 A op → L1268 A op) := fun A op h => c2_1268_prove A op (c1220_2_prove A op h)
#print axioms c1220_1268_prove

theorem c2_233_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L233 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_233_prove

theorem c1220_233_prove : (∀ (A : Type) (op : A → A → A), L1220 A op → L233 A op) := fun A op h => c2_233_prove A op (c1220_2_prove A op h)
#print axioms c1220_233_prove

theorem c2_884_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L884 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_884_prove

theorem c1220_884_prove : (∀ (A : Type) (op : A → A → A), L1220 A op → L884 A op) := fun A op h => c2_884_prove A op (c1220_2_prove A op h)
#print axioms c1220_884_prove
