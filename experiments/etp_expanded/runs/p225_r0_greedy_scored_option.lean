import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L338 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op z x))
def L344 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op x z))
def L856 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y z) (op y x)))
def L1166 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op y x)) w))
def L2294 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x (op x y))) y)
def L2844 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) (op w u)) w)
def L3223 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) z) w) y)
def L3569 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op (op z y) x))
def L3573 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op (op z z) x))
def L3618 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op z x) z))
def L4445 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op y x)) = (op (op y y) x)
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

theorem c3569_2844_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3569 A op → L2844 A op) := by
  intro claim
  exact (by unfold L2844; decide : ¬ L2844 Bool m0) (claim Bool m0 (by unfold L3569; decide))
#print axioms c3569_2844_disprove

theorem c3569_856_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3569 A op → L856 A op) := by
  intro claim
  exact (by unfold L856; decide : ¬ L856 Bool m0) (claim Bool m0 (by unfold L3569; decide))
#print axioms c3569_856_disprove

theorem c3569_1166_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3569 A op → L1166 A op) := by
  intro claim
  exact (by unfold L1166; decide : ¬ L1166 Bool m0) (claim Bool m0 (by unfold L3569; decide))
#print axioms c3569_1166_disprove

theorem c3569_2294_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3569 A op → L2294 A op) := by
  intro claim
  exact (by unfold L2294; decide : ¬ L2294 Bool m0) (claim Bool m0 (by unfold L3569; decide))
#print axioms c3569_2294_disprove

theorem c3569_3223_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3569 A op → L3223 A op) := by
  intro claim
  exact (by unfold L3223; decide : ¬ L3223 Bool m0) (claim Bool m0 (by unfold L3569; decide))
#print axioms c3569_3223_disprove

theorem c344_3573_prove : (∀ (A : Type) (op : A → A → A), L344 A op → L3573 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 v2 (op v0 v2) v3))
  exact (derived6 x y y (op (op z z) x))
#print axioms c344_3573_prove

theorem c344_3618_prove : (∀ (A : Type) (op : A → A → A), L344 A op → L3618 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 (op v3 v2)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (h v3 (op v0 v3) v2))
  exact (derived2 x y z (op z x))
#print axioms c344_3618_prove

theorem c338_3618_prove : (∀ (A : Type) (op : A → A → A), L338 A op → L3618 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op y (op x x)) := h x y x
  have step1 : (op x x) = (op x (op x x)) := h x x x
  have step2 : (op y (op x (op x x))) = (op y (op x x)) := congr (congrArg op rfl) (Eq.symm step1)
  have step3 : (op (op x x) y) = (op y (op x (op x x))) := h (op x x) y x
  have step4 : (op (op x x) y) = (op y (op y (op x x))) := h (op x x) y y
  have step5 : (op y (op y (op x x))) = (op y (op x y)) := congr (congrArg op rfl) (Eq.symm step0)
  have step6 : (op y (op x y)) = (op (op x y) (op x y)) := h y (op x y) x
  have step7 : (op z z) = (op z (op (op z x) z)) := h z z (op z x)
  have step8 : (op z z) = (op z (op x z)) := h z z x
  have step9 : (op x z) = (op z (op z x)) := h x z z
  have step10 : (op z (op x z)) = (op z (op z (op z x))) := congr (congrArg op rfl) step9
  have step11 : (op (op z x) z) = (op z (op z (op z x))) := h (op z x) z z
  have step12 : (op (op z x) z) = (op z (op x (op z x))) := h (op z x) z x
  have step13 : (op x x) = (op x (op z x)) := h x x z
  have step14 : (op z (op x x)) = (op z (op x (op z x))) := congr (congrArg op rfl) step13
  have step15 : (op x z) = (op z (op x x)) := h x z x
  have step16 : (op y (op z (op (op z x) z))) = (op y (op x z)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step7) step8) step10) (Eq.symm step11)) step12) (Eq.symm step14)) (Eq.symm step15))
  have step17 : (op (op z (op (op z x) z)) (op z (op (op z x) z))) = (op (op (op z x) z) (op x z)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.symm step7) step8) step10) (Eq.symm step11))) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step7) step8) step10) (Eq.symm step11)) step12) (Eq.symm step14)) (Eq.symm step15))
  have step18 : (op z (op (op z x) z)) = (op (op (op z x) z) (op x z)) := h z (op (op z x) z) x
  have step19 : (op y (op (op z (op (op z x) z)) (op z (op (op z x) z)))) = (op y (op x z)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step17 (Eq.symm step18)) (Eq.symm step7)) step8) step10) (Eq.symm step11)) step12) (Eq.symm step14)) (Eq.symm step15))
  have step20 : (op (op z (op (op z x) z)) y) = (op y (op (op z (op (op z x) z)) (op z (op (op z x) z)))) := h (op z (op (op z x) z)) y (op z (op (op z x) z))
  have step21 : (op (op z (op (op z x) z)) y) = (op y (op x (op z (op (op z x) z)))) := h (op z (op (op z x) z)) y x
  have step22 : (op x (op z (op (op z x) z))) = (op x (op x z)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step7) step8) step10) (Eq.symm step11)) step12) (Eq.symm step14)) (Eq.symm step15))
  have step23 : (op x (op (op z (op (op z x) z)) (op z (op (op z x) z)))) = (op x (op x z)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step17 (Eq.symm step18)) (Eq.symm step7)) step8) step10) (Eq.symm step11)) step12) (Eq.symm step14)) (Eq.symm step15))
  have step24 : (op (op z (op (op z x) z)) x) = (op x (op (op z (op (op z x) z)) (op z (op (op z x) z)))) := h (op z (op (op z x) z)) x (op z (op (op z x) z))
  have step25 : (op (op z (op (op z x) z)) x) = (op x (op y (op z (op (op z x) z)))) := h (op z (op (op z x) z)) x y
  have step26 : (op z y) = (op y (op x z)) := h z y x
  have step27 : (op x (op y (op z (op (op z x) z)))) = (op x (op z y)) := congr (congrArg op rfl) (Eq.trans step16 (Eq.symm step26))
  have step28 : (op y x) = (op x (op z y)) := h y x z
  have step29 : (op y x) = (op x (op x y)) := h y x x
  have step30 : (op x (op y (op x x))) = (op x (op x y)) := congr (congrArg op rfl) (Eq.symm step0)
  have step31 : (op (op x x) x) = (op x (op y (op x x))) := h (op x x) x y
  have step32 : (op (op x x) x) = (op x (op x (op x x))) := h (op x x) x x
  have step33 : (op x (op x (op x x))) = (op x (op x x)) := congr (congrArg op rfl) (Eq.symm step1)
  have step34 : (op y (op x (op z (op (op z x) z)))) = (op y (op x x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step22 (Eq.symm step23)) (Eq.symm step24)) step25) step27) (Eq.symm step28)) step29) (Eq.symm step30)) (Eq.symm step31)) step32) step33) (Eq.symm step1))
  have step35 : (op (op x y) (op y (op z (op (op z x) z)))) = (op (op x y) (op x y)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step16 (Eq.symm step19)) (Eq.symm step20)) step21) step34) (Eq.symm step0))
  have step36 : (op (op z (op (op z x) z)) (op x y)) = (op (op x y) (op y (op z (op (op z x) z)))) := h (op z (op (op z x) z)) (op x y) y
  have step37 : (op (op z (op (op z x) z)) (op x y)) = (op (op z (op (op z x) z)) (op y (op z (op (op z x) z)))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step34)) (Eq.symm step21)) step20) step19) (Eq.symm step16))
  have step38 : (op (op z (op (op z x) z)) (op z (op (op z x) z))) = (op (op z (op (op z x) z)) (op y (op z (op (op z x) z)))) := h (op z (op (op z x) z)) (op z (op (op z x) z)) y
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step2)) (Eq.symm step3)) step4) step5) step6) (Eq.symm step35)) (Eq.symm step36)) step37) (Eq.symm step38)) step17) (Eq.symm step18))
#print axioms c338_3618_prove

theorem c338_4445_prove : (∀ (A : Type) (op : A → A → A), L338 A op → L4445 A op) := by
  intro A op h x y
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 v2)) = (op (op v3 v1) v0) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v2 v3)))) (Eq.symm (h (op v3 v1) v0 v2)))
  exact (derived3 x y x y)
#print axioms c338_4445_prove

theorem c41_4445_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4445 A op) := by
  intro A op h x y
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x (op y x) (op y y) x)
#print axioms c41_4445_prove

theorem c344_4445_prove : (∀ (A : Type) (op : A → A → A), L344 A op → L4445 A op) := by
  intro A op h x y
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 (op v3 v2)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (h v3 (op v0 v3) v2))
  exact (Eq.symm (derived2 (op y y) x x y))
#print axioms c344_4445_prove

theorem c41_3618_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3618 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y z (op (op z x) z))
#print axioms c41_3618_prove

theorem c338_3573_prove : (∀ (A : Type) (op : A → A → A), L338 A op → L3573 A op) := by
  intro A op h x y z
  exact (h x y (op z z))
#print axioms c338_3573_prove

theorem c41_3573_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3573 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y y (op (op z z) x))
#print axioms c41_3573_prove
