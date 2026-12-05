import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L19 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z x))
def L124 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y x) x))
def L166 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) (op x x))
def L169 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) (op y x))
def L1167 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op y y)) x))
def L1266 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op y z) z) x))
def L1340 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op y z) z) x))
def L1644 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) (op (op x x) x))
def L1681 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) (op (op x x) x))
def L1684 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) (op (op x y) x))
def L1691 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) (op (op y x) x))
def L4221 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z y) w) y)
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

theorem c169_1691_prove : (∀ (A : Type) (op : A → A → A), L169 A op → L1691 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 (op (op v1 v0) (op v1 v0))) = (op v1 v0) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op (op v1 v0) (op v1 v0)))) (Eq.symm (h v0 v1)))) (Eq.symm (h (op v1 v0) (op v1 v0))))
  have derived3 : ∀ v0 v1 : A, (op v0 v0) = (op v1 v0) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1)))) (derived1 v0 v1))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op y x) hole)) (Eq.symm (derived3 x (op y x))))) (Eq.symm (derived3 (op x x) (op y x)))) (Eq.symm (h x x)))))
#print axioms c169_1691_prove

theorem c169_1167_prove : (∀ (A : Type) (op : A → A → A), L169 A op → L1167 A op) := by
  intro A op h x y z
  have step0 : x = (op (op (op z (op y y)) x) (op (op z (op y y)) x)) := h x (op z (op y y))
  have step1 : (op (op z (op y y)) x) = (op (op y (op (op z (op y y)) x)) (op y (op (op z (op y y)) x))) := h (op (op z (op y y)) x) y
  have step2 : (op (op (op z (op y y)) x) (op (op z (op y y)) x)) = (op (op (op y (op (op z (op y y)) x)) (op y (op (op z (op y y)) x))) (op (op y (op (op z (op y y)) x)) (op y (op (op z (op y y)) x)))) := congr (congrArg op step1) step1
  have step3 : (op y (op (op z (op y y)) x)) = (op (op (op y (op (op z (op y y)) x)) (op y (op (op z (op y y)) x))) (op (op y (op (op z (op y y)) x)) (op y (op (op z (op y y)) x)))) := h (op y (op (op z (op y y)) x)) (op y (op (op z (op y y)) x))
  exact (Eq.trans (Eq.trans step0 step2) (Eq.symm step3))
#print axioms c169_1167_prove

theorem c19_1340_prove : (∀ (A : Type) (op : A → A → A), L19 A op → L1340 A op) := by
  intro A op h x y z
  exact (h x y (op (op y z) z))
#print axioms c19_1340_prove

theorem c19_1167_prove : (∀ (A : Type) (op : A → A → A), L19 A op → L1167 A op) := by
  intro A op h x y z
  exact (h x y (op z (op y y)))
#print axioms c19_1167_prove

theorem c169_4221_prove : (∀ (A : Type) (op : A → A → A), L169 A op → L4221 A op) := by
  intro A op h w x y z
  have step0 : (op x y) = (op (op (op x y) (op x y)) (op (op x y) (op x y))) := h (op x y) (op x y)
  have step1 : y = (op (op x y) (op x y)) := h y x
  have step2 : (op (op (op x y) (op x y)) (op (op x y) (op x y))) = (op y y) := congr (congrArg op (Eq.symm step1)) (Eq.symm step1)
  have step3 : y = (op (op (op (op z y) w) y) (op (op (op z y) w) y)) := h y (op (op z y) w)
  have step4 : (op (op (op (op (op z y) w) y) (op (op (op z y) w) y)) (op (op (op (op z y) w) y) (op (op (op z y) w) y))) = (op y y) := congr (congrArg op (Eq.symm step3)) (Eq.symm step3)
  have step5 : (op (op (op z y) w) y) = (op (op (op (op (op z y) w) y) (op (op (op z y) w) y)) (op (op (op (op z y) w) y) (op (op (op z y) w) y))) := h (op (op (op z y) w) y) (op (op (op z y) w) y)
  exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step4)) (Eq.symm step5))
#print axioms c169_4221_prove

theorem c169_1340_prove : (∀ (A : Type) (op : A → A → A), L169 A op → L1340 A op) := by
  intro A op h x y z
  have step0 : x = (op (op (op (op y z) z) x) (op (op (op y z) z) x)) := h x (op (op y z) z)
  have step1 : (op (op (op y z) z) x) = (op (op y (op (op (op y z) z) x)) (op y (op (op (op y z) z) x))) := h (op (op (op y z) z) x) y
  have step2 : (op (op (op (op y z) z) x) (op (op (op y z) z) x)) = (op (op (op y (op (op (op y z) z) x)) (op y (op (op (op y z) z) x))) (op (op y (op (op (op y z) z) x)) (op y (op (op (op y z) z) x)))) := congr (congrArg op step1) step1
  have step3 : (op y (op (op (op y z) z) x)) = (op (op (op y (op (op (op y z) z) x)) (op y (op (op (op y z) z) x))) (op (op y (op (op (op y z) z) x)) (op y (op (op (op y z) z) x)))) := h (op y (op (op (op y z) z) x)) (op y (op (op (op y z) z) x))
  exact (Eq.trans (Eq.trans step0 step2) (Eq.symm step3))
#print axioms c169_1340_prove

theorem c19_1644_prove : (∀ (A : Type) (op : A → A → A), L19 A op → L1644 A op) := by
  intro A op h x y
  exact (h x (op x y) (op x x))
#print axioms c19_1644_prove

theorem c19_1684_prove : (∀ (A : Type) (op : A → A → A), L19 A op → L1684 A op) := by
  intro A op h x y
  exact (h x (op y x) (op x y))
#print axioms c19_1684_prove

theorem c169_1684_prove : (∀ (A : Type) (op : A → A → A), L169 A op → L1684 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 (op (op v1 v0) (op v1 v0))) = (op v1 v0) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op (op v1 v0) (op v1 v0)))) (Eq.symm (h v0 v1)))) (Eq.symm (h (op v1 v0) (op v1 v0))))
  have derived3 : ∀ v0 v1 : A, (op v0 v0) = (op v1 v0) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1)))) (derived1 v0 v1))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op y x) hole)) (Eq.symm (derived3 x (op x y))))) (Eq.symm (derived3 (op x x) (op y x)))) (Eq.symm (h x x)))))
#print axioms c169_1684_prove

theorem c19_124_prove : (∀ (A : Type) (op : A → A → A), L19 A op → L124 A op) := by
  intro A op h x y
  exact (h x y (op y x))
#print axioms c19_124_prove

theorem c19_1691_prove : (∀ (A : Type) (op : A → A → A), L19 A op → L1691 A op) := by
  intro A op h x y
  exact (h x (op y x) (op y x))
#print axioms c19_1691_prove

theorem c169_124_prove : (∀ (A : Type) (op : A → A → A), L169 A op → L124 A op) := by
  intro A op h x y
  have step0 : x = (op (op (op y x) x) (op (op y x) x)) := h x (op y x)
  have step1 : (op (op y x) x) = (op (op y (op (op y x) x)) (op y (op (op y x) x))) := h (op (op y x) x) y
  have step2 : (op (op (op y (op (op y x) x)) (op y (op (op y x) x))) (op (op y (op (op y x) x)) (op y (op (op y x) x)))) = (op (op (op y x) x) (op (op y x) x)) := congr (congrArg op (Eq.symm step1)) (Eq.symm step1)
  have step3 : (op y (op (op y x) x)) = (op (op (op y (op (op y x) x)) (op y (op (op y x) x))) (op (op y (op (op y x) x)) (op y (op (op y x) x)))) := h (op y (op (op y x) x)) (op y (op (op y x) x))
  exact (Eq.trans (Eq.trans step0 (Eq.symm step2)) (Eq.symm step3))
#print axioms c169_124_prove

theorem c19_1266_prove : (∀ (A : Type) (op : A → A → A), L19 A op → L1266 A op) := by
  intro A op h x y z
  exact (h x x (op (op y z) z))
#print axioms c19_1266_prove

theorem c169_1266_prove : (∀ (A : Type) (op : A → A → A), L169 A op → L1266 A op) := by
  intro A op h x y z
  have step0 : x = (op (op (op (op y z) z) x) (op (op (op y z) z) x)) := h x (op (op y z) z)
  have step1 : (op (op (op y z) z) x) = (op (op x (op (op (op y z) z) x)) (op x (op (op (op y z) z) x))) := h (op (op (op y z) z) x) x
  have step2 : (op (op (op (op y z) z) x) (op (op (op y z) z) x)) = (op (op (op x (op (op (op y z) z) x)) (op x (op (op (op y z) z) x))) (op (op x (op (op (op y z) z) x)) (op x (op (op (op y z) z) x)))) := congr (congrArg op step1) step1
  have step3 : (op x (op (op (op y z) z) x)) = (op (op (op x (op (op (op y z) z) x)) (op x (op (op (op y z) z) x))) (op (op x (op (op (op y z) z) x)) (op x (op (op (op y z) z) x)))) := h (op x (op (op (op y z) z) x)) (op x (op (op (op y z) z) x))
  exact (Eq.trans (Eq.trans step0 step2) (Eq.symm step3))
#print axioms c169_1266_prove

theorem c19_4221_prove : (∀ (A : Type) (op : A → A → A), L19 A op → L4221 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 v2)))) (Eq.symm (h (op v2 v1) v0 v0)))
  exact (derived1 x y (op (op z y) w))
#print axioms c19_4221_prove

theorem c169_1644_prove : (∀ (A : Type) (op : A → A → A), L169 A op → L1644 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 (op (op v1 v0) (op v1 v0))) = (op v1 v0) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op (op v1 v0) (op v1 v0)))) (Eq.symm (h v0 v1)))) (Eq.symm (h (op v1 v0) (op v1 v0))))
  have derived3 : ∀ v0 v1 : A, (op v0 v0) = (op v1 v0) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1)))) (derived1 v0 v1))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op x y) hole)) (Eq.symm (derived3 x (op x x))))) (Eq.symm (derived3 (op x x) (op x y)))) (Eq.symm (h x x)))))
#print axioms c169_1644_prove
