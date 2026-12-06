import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L45 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z y)
def L391 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y z) y)
def L399 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z y) y)
def L1169 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op y y)) z))
def L1711 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op (op z z) z))
def L1828 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op (op w u) z))
def L2986 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z x)) w) y)
def L3967 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y (op y z)) x)
def L4086 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op y x) z) x)
def L4217 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z y) z) y)
def L4339 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op x (op y z))
def L4485 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op (op y z) x)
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

theorem c4086_1169_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4086 A op → L1169 A op) := by
  intro claim
  exact (by unfold L1169; decide : ¬ L1169 Bool m0) (claim Bool m0 (by unfold L4086; decide))
#print axioms c4086_1169_disprove

theorem c4086_1828_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4086 A op → L1828 A op) := by
  intro claim
  exact (by unfold L1828; decide : ¬ L1828 Bool m0) (claim Bool m0 (by unfold L4086; decide))
#print axioms c4086_1828_disprove

theorem c4086_2986_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4086 A op → L2986 A op) := by
  intro claim
  exact (by unfold L2986; decide : ¬ L2986 Bool m0) (claim Bool m0 (by unfold L4086; decide))
#print axioms c4086_2986_disprove

theorem c4086_1711_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4086 A op → L1711 A op) := by
  intro claim
  exact (by unfold L1711; decide : ¬ L1711 Bool m0) (claim Bool m0 (by unfold L4086; decide))
#print axioms c4086_1711_disprove

theorem c4086_4485_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4086 A op → L4485 A op) := by
  intro claim
  exact (by unfold L4485; decide : ¬ L4485 Bool m5) (claim Bool m5 (by unfold L4086; decide))
#print axioms c4086_4485_disprove

theorem c4086_4339_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4086 A op → L4339 A op) := by
  intro claim
  exact (by unfold L4339; decide : ¬ L4339 Bool m5) (claim Bool m5 (by unfold L4086; decide))
#print axioms c4086_4339_disprove

theorem c4086_3967_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4086 A op → L3967 A op) := by
  intro claim
  exact (by unfold L3967; decide : ¬ L3967 Bool m5) (claim Bool m5 (by unfold L4086; decide))
#print axioms c4086_3967_disprove

theorem c399_4217_prove : (∀ (A : Type) (op : A → A → A), L399 A op → L4217 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  exact (derived1 x y (op (op z y) z))
#print axioms c399_4217_prove

theorem c391_4217_prove : (∀ (A : Type) (op : A → A → A), L391 A op → L4217 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  exact (derived1 x y (op (op z y) z))
#print axioms c391_4217_prove

theorem c45_4217_prove : (∀ (A : Type) (op : A → A → A), L45 A op → L4217 A op) := by
  intro A op h x y z
  exact (h x y (op (op z y) z))
#print axioms c45_4217_prove
