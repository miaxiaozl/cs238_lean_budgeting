import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L39 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y x)
def L306 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) w) u)
def L335 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op y x))
def L336 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op y y))
def L1326 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op (op y y) y) y))
def L1572 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op y (op x w)))
def L3128 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y x) z) y) z)
def L3287 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op y (op y (op z w)))
def L3355 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op y (op y x)))
def L3955 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y (op x y)) y)
def L4266 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op (op z w) u) u)
def L4269 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x x)) = (op x (op y x))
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

theorem c4266_4269_prove : (∀ (A : Type) (op : A → A → A), L4266 A op → L4269 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x (op x x) x (op y x))
#print axioms c4266_4269_prove

theorem c4266_39_prove : (∀ (A : Type) (op : A → A → A), L4266 A op → L39 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x x y x)
#print axioms c4266_39_prove

theorem c39_3955_prove : (∀ (A : Type) (op : A → A → A), L39 A op → L3955 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (h v1 v0)) (h v1 v2))
  exact (derived1 x y (op y (op x y)))
#print axioms c39_3955_prove

theorem c4266_3955_prove : (∀ (A : Type) (op : A → A → A), L4266 A op → L3955 A op) := fun A op h => c39_3955_prove A op (c4266_39_prove A op h)
#print axioms c4266_3955_prove

theorem c4266_335_prove : (∀ (A : Type) (op : A → A → A), L4266 A op → L335 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y y (op y x))
#print axioms c4266_335_prove

theorem c4266_336_prove : (∀ (A : Type) (op : A → A → A), L4266 A op → L336 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y y (op y y))
#print axioms c4266_336_prove

theorem c336_3955_prove : (∀ (A : Type) (op : A → A → A), L336 A op → L3955 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1))) (Eq.symm (h v2 v1)))
  exact (derived1 x y (op y (op x y)))
#print axioms c336_3955_prove

theorem c39_4269_prove : (∀ (A : Type) (op : A → A → A), L39 A op → L4269 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (congrArg (fun hole => (op x hole)) (Eq.symm (h x y))))))
#print axioms c39_4269_prove

theorem c4266_3287_prove : (∀ (A : Type) (op : A → A → A), L4266 A op → L3287 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x x y (op y (op z w)))
#print axioms c4266_3287_prove

theorem c4266_3355_prove : (∀ (A : Type) (op : A → A → A), L4266 A op → L3355 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y y (op y (op y x)))
#print axioms c4266_3355_prove

theorem c336_4269_prove : (∀ (A : Type) (op : A → A → A), L336 A op → L4269 A op) := by
  intro A op h x y
  have step0 : (op y x) = (op x (op x x)) := h y x
  have step1 : (op x x) = (op x (op x x)) := h x x
  have step2 : (op x (op y x)) = (op x (op x x)) := congr (congrArg op rfl) (Eq.trans step0 (Eq.symm step1))
  exact (Eq.symm step2)
#print axioms c336_4269_prove

theorem c4266_1326_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4266 A op → L1326 A op) := by
  intro claim
  exact (by unfold L1326; decide : ¬ L1326 Bool m0) (claim Bool m0 (by unfold L4266; decide))
#print axioms c4266_1326_disprove

theorem c4266_3128_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4266 A op → L3128 A op) := by
  intro claim
  exact (by unfold L3128; decide : ¬ L3128 Bool m0) (claim Bool m0 (by unfold L4266; decide))
#print axioms c4266_3128_disprove

theorem c4266_306_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4266 A op → L306 A op) := by
  intro claim
  exact (by unfold L306; decide : ¬ L306 Bool m0) (claim Bool m0 (by unfold L4266; decide))
#print axioms c4266_306_disprove

theorem c4266_1572_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4266 A op → L1572 A op) := by
  intro claim
  exact (by unfold L1572; decide : ¬ L1572 Bool m0) (claim Bool m0 (by unfold L4266; decide))
#print axioms c4266_1572_disprove
