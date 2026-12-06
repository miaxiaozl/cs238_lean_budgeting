import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L42 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x z)
def L1003 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z w) (op y u)))
def L2665 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) (op x z)) x)
def L3057 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x x) y) x) z)
def L3339 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op z (op w z)))
def L3517 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op (op x z) w))
def L3531 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op (op z x) w))
def L3544 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op x (op (op z w) u))
def L3733 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x z) (op x z))
def L3770 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y z) (op x z))
def L4023 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op z x)) y)
def L4602 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) y) = (op (op x z) y)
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

theorem c3339_1003_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3339 A op → L1003 A op) := by
  intro claim
  exact (by unfold L1003; decide : ¬ L1003 Bool m0) (claim Bool m0 (by unfold L3339; decide))
#print axioms c3339_1003_disprove

theorem c3339_4602_prove : (∀ (A : Type) (op : A → A → A), L3339 A op → L4602 A op) := by
  intro A op h x y z
  have step0 : (op x z) = (op x (op x (op x x))) := h x x z x
  have step1 : (op x x) = (op x (op x (op x x))) := h x x x x
  have step2 : (op (op x z) y) = (op (op x x) y) := congr (congrArg op (Eq.trans step0 (Eq.symm step1))) rfl
  exact (Eq.symm step2)
#print axioms c3339_4602_prove

theorem c3339_3531_prove : (∀ (A : Type) (op : A → A → A), L3339 A op → L3531 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  exact (derived1 x y (op (op z x) w))
#print axioms c3339_3531_prove

theorem c3339_3517_prove : (∀ (A : Type) (op : A → A → A), L3339 A op → L3517 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  exact (derived1 x y (op (op x z) w))
#print axioms c3339_3517_prove

theorem c3339_3544_prove : (∀ (A : Type) (op : A → A → A), L3339 A op → L3544 A op) := by
  intro A op h u w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  exact (derived1 x y (op (op z w) u))
#print axioms c3339_3544_prove

theorem c3339_42_prove : (∀ (A : Type) (op : A → A → A), L3339 A op → L42 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  exact (derived1 x y z)
#print axioms c3339_42_prove

theorem c3531_3544_prove : (∀ (A : Type) (op : A → A → A), L3531 A op → L3544 A op) := by
  intro A op h u w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  exact (derived1 x y (op (op z w) u))
#print axioms c3531_3544_prove

theorem c3339_2665_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3339 A op → L2665 A op) := by
  intro claim
  exact (by unfold L2665; decide : ¬ L2665 Bool m0) (claim Bool m0 (by unfold L3339; decide))
#print axioms c3339_2665_disprove

theorem c42_3544_prove : (∀ (A : Type) (op : A → A → A), L42 A op → L3544 A op) := by
  intro A op h u w x y z
  exact (h x y (op (op z w) u))
#print axioms c42_3544_prove

theorem c3339_4023_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3339 A op → L4023 A op) := by
  intro claim
  exact (by unfold L4023; decide : ¬ L4023 Bool m3) (claim Bool m3 (by unfold L3339; decide))
#print axioms c3339_4023_disprove

theorem c3339_3733_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3339 A op → L3733 A op) := by
  intro claim
  exact (by unfold L3733; decide : ¬ L3733 Bool m3) (claim Bool m3 (by unfold L3339; decide))
#print axioms c3339_3733_disprove

theorem c3517_4602_prove : (∀ (A : Type) (op : A → A → A), L3517 A op → L4602 A op) := by
  intro A op h x y z
  have step0 : (op x z) = (op x (op (op x x) x)) := h x x z x
  have step1 : (op x x) = (op x (op (op x x) x)) := h x x x x
  have step2 : (op (op x z) y) = (op (op x x) y) := congr (congrArg op (Eq.trans step0 (Eq.symm step1))) rfl
  exact (Eq.symm step2)
#print axioms c3517_4602_prove

theorem c3517_3544_prove : (∀ (A : Type) (op : A → A → A), L3517 A op → L3544 A op) := by
  intro A op h u w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  exact (derived1 x y (op (op z w) u))
#print axioms c3517_3544_prove

theorem c42_4602_prove : (∀ (A : Type) (op : A → A → A), L42 A op → L4602 A op) := by
  intro A op h x y z
  have step0 : (op x x) = (op x z) := h x x z
  have step1 : (op (op x z) y) = (op (op x x) y) := congr (congrArg op (Eq.symm step0)) rfl
  exact (Eq.symm step1)
#print axioms c42_4602_prove

theorem c3339_3770_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3339 A op → L3770 A op) := by
  intro claim
  exact (by unfold L3770; decide : ¬ L3770 Bool m3) (claim Bool m3 (by unfold L3339; decide))
#print axioms c3339_3770_disprove

theorem c3531_4602_prove : (∀ (A : Type) (op : A → A → A), L3531 A op → L4602 A op) := by
  intro A op h x y z
  have step0 : (op x z) = (op x (op (op x x) x)) := h x x z x
  have step1 : (op x x) = (op x (op (op x x) x)) := h x x x x
  have step2 : (op (op x z) y) = (op (op x x) y) := congr (congrArg op (Eq.trans step0 (Eq.symm step1))) rfl
  exact (Eq.symm step2)
#print axioms c3531_4602_prove

theorem c3339_3057_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3339 A op → L3057 A op) := by
  intro claim
  exact (by unfold L3057; decide : ¬ L3057 Bool m0) (claim Bool m0 (by unfold L3339; decide))
#print axioms c3339_3057_disprove
