import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L25 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) x)
def L205 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op x y)) x)
def L302 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) x)
def L706 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op (op x y) x)))
def L1211 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z (op w z)) u))
def L1280 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op x x) y) z))
def L1292 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op x y) z) y))
def L2934 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op x z)) w) w)
def L3066 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op x y) x) x) y)
def L4127 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op (op x y) x) x)
def L4150 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op x z) w) y)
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

theorem c5_205_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L205 A op) := by
  intro A op h x y
  exact (h x (op x (op x y)))
#print axioms c5_205_prove

theorem c706_3066_disprove : ¬ (∀ (A : Type) (op : A → A → A), L706 A op → L3066 A op) := by
  intro claim
  exact (by unfold L3066; decide : ¬ L3066 Bool m10) (claim Bool m10 (by unfold L706; decide))
#print axioms c706_3066_disprove

theorem c706_2934_disprove : ¬ (∀ (A : Type) (op : A → A → A), L706 A op → L2934 A op) := by
  intro claim
  exact (by unfold L2934; decide : ¬ L2934 Bool m10) (claim Bool m10 (by unfold L706; decide))
#print axioms c706_2934_disprove

theorem c706_1292_disprove : ¬ (∀ (A : Type) (op : A → A → A), L706 A op → L1292 A op) := by
  intro claim
  exact (by unfold L1292; decide : ¬ L1292 Bool m10) (claim Bool m10 (by unfold L706; decide))
#print axioms c706_1292_disprove

theorem c706_1211_disprove : ¬ (∀ (A : Type) (op : A → A → A), L706 A op → L1211 A op) := by
  intro claim
  exact (by unfold L1211; decide : ¬ L1211 Bool m10) (claim Bool m10 (by unfold L706; decide))
#print axioms c706_1211_disprove

theorem c5_4150_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L4150 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h y x))) (Eq.symm (Eq.trans rfl (Eq.symm (h y (op (op x z) w))))))
#print axioms c5_4150_prove

theorem c302_4150_prove : (∀ (A : Type) (op : A → A → A), L302 A op → L4150 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0 v0)))) (Eq.symm (h v0 v1 (op v0 v0) v0)))
  exact (Eq.trans (Eq.trans rfl (derived1 x y)) (Eq.symm (Eq.trans rfl (Eq.symm (h w y x z)))))
#print axioms c302_4150_prove

theorem c706_1280_disprove : ¬ (∀ (A : Type) (op : A → A → A), L706 A op → L1280 A op) := by
  intro claim
  exact (by unfold L1280; decide : ¬ L1280 Bool m10) (claim Bool m10 (by unfold L706; decide))
#print axioms c706_1280_disprove

theorem c706_4127_disprove : ¬ (∀ (A : Type) (op : A → A → A), L706 A op → L4127 A op) := by
  intro claim
  exact (by unfold L4127; decide : ¬ L4127 Bool m10) (claim Bool m10 (by unfold L706; decide))
#print axioms c706_4127_disprove

theorem c302_205_prove : (∀ (A : Type) (op : A → A → A), L302 A op → L205 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0 v0)))) (Eq.symm (h v0 v1 (op v0 v0) v0)))
  exact (Eq.symm (derived1 (op x (op x y)) x))
#print axioms c302_205_prove

theorem c25_205_prove : (∀ (A : Type) (op : A → A → A), L25 A op → L205 A op) := by
  intro A op h x y
  exact (h x (op x y))
#print axioms c25_205_prove
