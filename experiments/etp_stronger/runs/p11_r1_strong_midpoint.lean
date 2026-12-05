import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L3060 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x x) y) y) z)
def L3108 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y x) x) z) x)
def L3142 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op y y) x) y) x)
def L3168 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y y) z) z) y)
def L3230 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) w) x) w)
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

theorem c5_3108_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L3108 A op) := by
  intro A op h x y z
  exact (h x (op (op (op y x) x) z))
#print axioms c5_3108_prove

theorem c3060_3142_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3060 A op → L3142 A op) := by
  intro claim
  exact (by unfold L3142; decide : ¬ L3142 Bool m3) (claim Bool m3 (by unfold L3060; decide))
#print axioms c3060_3142_disprove

theorem c3168_2_prove : (∀ (A : Type) (op : A → A → A), L3168 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op p p) p) p) p) := h p p p
    have step1 : q = (op (op (op (op p p) p) p) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c3168_2_prove

theorem c3168_3230_prove : (∀ (A : Type) (op : A → A → A), L3168 A op → L3230 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op p p) p) p) p) := h p p p
    have step1 : q = (op (op (op (op p p) p) p) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c3168_3230_prove

theorem c3060_3108_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3060 A op → L3108 A op) := by
  intro claim
  exact (by unfold L3108; decide : ¬ L3108 Bool m3) (claim Bool m3 (by unfold L3060; decide))
#print axioms c3060_3108_disprove

theorem c2_3108_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3108 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3108_prove

theorem c3168_3108_prove : (∀ (A : Type) (op : A → A → A), L3168 A op → L3108 A op) := fun A op h => c2_3108_prove A op (c3168_2_prove A op h)
#print axioms c3168_3108_prove

theorem c3168_5_prove : (∀ (A : Type) (op : A → A → A), L3168 A op → L5 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op p p) p) p) p) := h p p p
    have step1 : q = (op (op (op (op p p) p) p) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c3168_5_prove

theorem c5_3142_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L3142 A op) := by
  intro A op h x y
  exact (h x (op (op (op y y) x) y))
#print axioms c5_3142_prove

theorem c3168_3142_prove : (∀ (A : Type) (op : A → A → A), L3168 A op → L3142 A op) := fun A op h => c5_3142_prove A op (c3168_5_prove A op h)
#print axioms c3168_3142_prove

theorem c2_3230_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3230 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3230_prove

theorem c3060_3230_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3060 A op → L3230 A op) := by
  intro claim
  exact (by unfold L3230; decide : ¬ L3230 Bool m3) (claim Bool m3 (by unfold L3060; decide))
#print axioms c3060_3230_disprove
