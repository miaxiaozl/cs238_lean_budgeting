import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L183 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op z y))
def L272 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) x) z)
def L480 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op y (op z y))))
def L1809 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op w x) w))
def L2082 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x y) z) (op w x))
def L2209 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) z) (op w z))
def L2698 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) (op x x)) z)
def L2757 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) (op z y)) x)
def L3040 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z w)) w) y)
def L4166 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op y y) x) z)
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

theorem c2698_272_prove : (∀ (A : Type) (op : A → A → A), L2698 A op → L272 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 : A, (op (op v0 (op v1 v1)) v2) = v1 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op hole (op v1 v1)) v2)) (Eq.symm (h v0 v0 v1)))) (Eq.symm (h v1 (op (op v0 v0) (op v0 v0)) v2)))
  have derived3 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op v2 v2))))) (derived2 (op (op v0 v0) (op v0 v0)) v2 v1))
  exact (Eq.symm (derived3 (op (op y x) x) z x))
#print axioms c2698_272_prove

theorem c2698_2082_prove : (∀ (A : Type) (op : A → A → A), L2698 A op → L2082 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 : A, (op (op v0 (op v1 v1)) v2) = v1 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op hole (op v1 v1)) v2)) (Eq.symm (h v0 v0 v1)))) (Eq.symm (h v1 (op (op v0 v0) (op v0 v0)) v2)))
  have derived3 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op v2 v2))))) (derived2 (op (op v0 v0) (op v0 v0)) v2 v1))
  exact (Eq.symm (derived3 (op (op x y) z) (op w x) x))
#print axioms c2698_2082_prove

theorem c2698_183_prove : (∀ (A : Type) (op : A → A → A), L2698 A op → L183 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 : A, (op (op v0 (op v1 v1)) v2) = v1 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op hole (op v1 v1)) v2)) (Eq.symm (h v0 v0 v1)))) (Eq.symm (h v1 (op (op v0 v0) (op v0 v0)) v2)))
  have derived3 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op v2 v2))))) (derived2 (op (op v0 v0) (op v0 v0)) v2 v1))
  exact (Eq.symm (derived3 (op y y) (op z y) x))
#print axioms c2698_183_prove

theorem c183_480_prove : (∀ (A : Type) (op : A → A → A), L183 A op → L480 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) (op p p)) := h p p p
    have step1 : q = (op (op p p) (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c183_480_prove

theorem c2698_480_prove : (∀ (A : Type) (op : A → A → A), L2698 A op → L480 A op) := fun A op h => c183_480_prove A op (c2698_183_prove A op h)
#print axioms c2698_480_prove

theorem c183_2757_prove : (∀ (A : Type) (op : A → A → A), L183 A op → L2757 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) (op p p)) := h p p p
    have step1 : q = (op (op p p) (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c183_2757_prove

theorem c2698_2757_prove : (∀ (A : Type) (op : A → A → A), L2698 A op → L2757 A op) := fun A op h => c183_2757_prove A op (c2698_183_prove A op h)
#print axioms c2698_2757_prove

theorem c183_3040_prove : (∀ (A : Type) (op : A → A → A), L183 A op → L3040 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) (op p p)) := h p p p
    have step1 : q = (op (op p p) (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c183_3040_prove

theorem c2698_3040_prove : (∀ (A : Type) (op : A → A → A), L2698 A op → L3040 A op) := fun A op h => c183_3040_prove A op (c2698_183_prove A op h)
#print axioms c2698_3040_prove

theorem c183_1809_prove : (∀ (A : Type) (op : A → A → A), L183 A op → L1809 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) (op p p)) := h p p p
    have step1 : q = (op (op p p) (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c183_1809_prove

theorem c2698_1809_prove : (∀ (A : Type) (op : A → A → A), L2698 A op → L1809 A op) := fun A op h => c183_1809_prove A op (c2698_183_prove A op h)
#print axioms c2698_1809_prove

theorem c183_2209_prove : (∀ (A : Type) (op : A → A → A), L183 A op → L2209 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) (op p p)) := h p p p
    have step1 : q = (op (op p p) (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c183_2209_prove

theorem c2698_2209_prove : (∀ (A : Type) (op : A → A → A), L2698 A op → L2209 A op) := fun A op h => c183_2209_prove A op (c2698_183_prove A op h)
#print axioms c2698_2209_prove

theorem c183_4166_prove : (∀ (A : Type) (op : A → A → A), L183 A op → L4166 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) (op p p)) := h p p p
    have step1 : q = (op (op p p) (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c183_4166_prove

theorem c2698_4166_prove : (∀ (A : Type) (op : A → A → A), L2698 A op → L4166 A op) := fun A op h => c183_4166_prove A op (c2698_183_prove A op h)
#print axioms c2698_4166_prove
