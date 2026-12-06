import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L20 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z y))
def L590 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w (op x z))))
def L961 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z y) (op x y)))
def L1148 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op x x)) z))
def L1256 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op y y) z) z))
def L1581 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op y (op w x)))
def L2162 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) x) (op x y))
def L2724 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) (op z z)) x)
def L3548 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op (op x y) x))
def L4167 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op (op y y) y) x)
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

theorem c1148_20_prove : (∀ (A : Type) (op : A → A → A), L1148 A op → L20 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op (op (op v0 (op v1 v1)) v0) (op v2 v2)) v0)))) (Eq.symm (h v2 v0 (op (op v0 (op v1 v1)) v0))))
  exact (Eq.symm (derived1 y (op z y) x))
#print axioms c1148_20_prove

theorem c20_2162_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L2162 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_2162_prove

theorem c1148_2162_prove : (∀ (A : Type) (op : A → A → A), L1148 A op → L2162 A op) := fun A op h => c20_2162_prove A op (c1148_20_prove A op h)
#print axioms c1148_2162_prove

theorem c20_1256_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L1256 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_1256_prove

theorem c1148_1256_prove : (∀ (A : Type) (op : A → A → A), L1148 A op → L1256 A op) := fun A op h => c20_1256_prove A op (c1148_20_prove A op h)
#print axioms c1148_1256_prove

theorem c20_590_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L590 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_590_prove

theorem c1148_590_prove : (∀ (A : Type) (op : A → A → A), L1148 A op → L590 A op) := fun A op h => c20_590_prove A op (c1148_20_prove A op h)
#print axioms c1148_590_prove

theorem c20_2724_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L2724 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_2724_prove

theorem c1148_2724_prove : (∀ (A : Type) (op : A → A → A), L1148 A op → L2724 A op) := fun A op h => c20_2724_prove A op (c1148_20_prove A op h)
#print axioms c1148_2724_prove

theorem c20_3548_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L3548 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_3548_prove

theorem c1148_3548_prove : (∀ (A : Type) (op : A → A → A), L1148 A op → L3548 A op) := fun A op h => c20_3548_prove A op (c1148_20_prove A op h)
#print axioms c1148_3548_prove

theorem c20_961_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L961 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_961_prove

theorem c1148_961_prove : (∀ (A : Type) (op : A → A → A), L1148 A op → L961 A op) := fun A op h => c20_961_prove A op (c1148_20_prove A op h)
#print axioms c1148_961_prove

theorem c20_1581_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L1581 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_1581_prove

theorem c1148_1581_prove : (∀ (A : Type) (op : A → A → A), L1148 A op → L1581 A op) := fun A op h => c20_1581_prove A op (c1148_20_prove A op h)
#print axioms c1148_1581_prove

theorem c20_4167_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L4167 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_4167_prove

theorem c1148_4167_prove : (∀ (A : Type) (op : A → A → A), L1148 A op → L4167 A op) := fun A op h => c20_4167_prove A op (c1148_20_prove A op h)
#print axioms c1148_4167_prove
