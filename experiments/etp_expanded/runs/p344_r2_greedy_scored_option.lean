import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L38 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x y)
def L42 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x z)
def L360 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x x) y)
def L477 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x (op y (op y y))))
def L701 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op (op z w) w)))
def L756 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op (op x w) u)))
def L1995 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z z)) (op x w))
def L3114 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y x) y) x) z)
def L3689 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y y) (op y z))
def L3863 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x (op x x)) y)
def L3922 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op x z)) z)
def L4673 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) z) = (op (op x z) y)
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

theorem c3863_3114_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3863 A op → L3114 A op) := by
  intro claim
  exact (by unfold L3114; decide : ¬ L3114 Bool m0) (claim Bool m0 (by unfold L3863; decide))
#print axioms c3863_3114_disprove

theorem c3863_1995_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3863 A op → L1995 A op) := by
  intro claim
  exact (by unfold L1995; decide : ¬ L1995 Bool m0) (claim Bool m0 (by unfold L3863; decide))
#print axioms c3863_1995_disprove

theorem c3863_477_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3863 A op → L477 A op) := by
  intro claim
  exact (by unfold L477; decide : ¬ L477 Bool m0) (claim Bool m0 (by unfold L3863; decide))
#print axioms c3863_477_disprove

theorem c3863_3689_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3863 A op → L3689 A op) := by
  intro claim
  exact (by unfold L3689; decide : ¬ L3689 Bool m12) (claim Bool m12 (by unfold L3863; decide))
#print axioms c3863_3689_disprove

theorem c3863_701_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3863 A op → L701 A op) := by
  intro claim
  exact (by unfold L701; decide : ¬ L701 Bool m0) (claim Bool m0 (by unfold L3863; decide))
#print axioms c3863_701_disprove

theorem c3863_756_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3863 A op → L756 A op) := by
  intro claim
  exact (by unfold L756; decide : ¬ L756 Bool m0) (claim Bool m0 (by unfold L3863; decide))
#print axioms c3863_756_disprove

theorem c3863_360_prove : (∀ (A : Type) (op : A → A → A), L3863 A op → L360 A op) := by
  intro A op h x y
  have derived3 : ∀ v0 v1 : A, (op (op v0 v0) v1) = (op (op v0 (op v0 v0)) (op v0 (op v0 v0))) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 (op (op v0 (op v0 v0)) (op v0 (op v0 v0))))))) (Eq.symm (h (op v0 (op v0 v0)) v1)))
  have derived4 : ∀ v0 v1 : A, (op v0 v0) = (op (op v0 v0) v1) := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 (op v0 (op v0 v0))))) (Eq.symm (derived3 v0 v1)))
  exact (derived4 x y)
#print axioms c3863_360_prove

theorem c38_4673_prove : (∀ (A : Type) (op : A → A → A), L38 A op → L4673 A op) := by
  intro A op h x y z
  have step0 : (op (op x y) (op x y)) = (op (op x y) z) := h (op x y) z
  have step1 : (op x x) = (op x z) := h x z
  have step2 : (op x x) = (op x y) := h x y
  have step3 : (op (op x z) (op x z)) = (op (op x y) (op x y)) := congr (congrArg op (Eq.trans (Eq.symm step1) step2)) (Eq.trans (Eq.symm step1) step2)
  have step4 : (op (op x z) (op x z)) = (op (op x z) y) := h (op x z) y
  exact (Eq.trans (Eq.trans (Eq.symm step0) (Eq.symm step3)) step4)
#print axioms c38_4673_prove

theorem c42_4673_prove : (∀ (A : Type) (op : A → A → A), L42 A op → L4673 A op) := by
  intro A op h x y z
  have step0 : (op (op x y) z) = (op (op x y) y) := h (op x y) z y
  have step1 : (op x y) = (op x z) := h x y z
  have step2 : (op (op x y) y) = (op (op x z) y) := congr (congrArg op step1) rfl
  exact (Eq.trans step0 step2)
#print axioms c42_4673_prove
