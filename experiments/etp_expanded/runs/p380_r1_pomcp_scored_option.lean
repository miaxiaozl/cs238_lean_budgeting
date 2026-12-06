import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L314 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op x z))
def L334 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op x z))
def L1982 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z y)) (op y w))
def L2279 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y (op z y))) z)
def L4138 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op x z) x) y)
def L4206 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z x) w) w)
def L4274 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x x)) = (op y (op x z))
def L4322 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op y (op x z))
def L4327 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op z (op x x))
def L4431 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op x y)) = (op (op z w) u)
def L4515 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op x z) y)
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

theorem c314_4322_prove : (∀ (A : Type) (op : A → A → A), L314 A op → L4322 A op) := by
  intro A op h x y z
  have step0 : (op y y) = (op x (op y x)) := h y x x
  have step1 : (op y y) = (op x (op y y)) := h y x y
  have step2 : (op x (op x (op y x))) = (op x (op y y)) := congr (congrArg op rfl) (Eq.symm step0)
  have step3 : (op x x) = (op x (op x (op y x))) := h x x (op y x)
  have step4 : (op x x) = (op y (op x z)) := h x y z
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step0) step1) (Eq.symm step2)) (Eq.symm step3)) step4)
#print axioms c314_4322_prove

theorem c4431_1982_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4431 A op → L1982 A op) := by
  intro claim
  exact (by unfold L1982; decide : ¬ L1982 Bool m0) (claim Bool m0 (by unfold L4431; decide))
#print axioms c4431_1982_disprove

theorem c334_4274_prove : (∀ (A : Type) (op : A → A → A), L334 A op → L4274 A op) := by
  intro A op h x y z
  have step0 : (op x (op x x)) = (op (op x x) (op x x)) := h x (op x x) x
  have step1 : (op y x) = (op x (op y x)) := h y x x
  have step2 : (op x (op x (op y x))) = (op x (op y x)) := congr (congrArg op rfl) (Eq.symm step1)
  have step3 : (op x x) = (op x (op x (op y x))) := h x x (op y x)
  have step4 : (op (op x x) (op y x)) = (op (op x x) (op x x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step1 (Eq.symm step2)) (Eq.symm step3))
  have step5 : (op y (op x x)) = (op (op x x) (op y x)) := h y (op x x) x
  have step6 : (op x y) = (op y (op x x)) := h x y x
  have step7 : (op x y) = (op y (op x z)) := h x y z
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step4)) (Eq.symm step5)) (Eq.symm step6)) step7)
#print axioms c334_4274_prove

theorem c41_4322_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4322 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x (op y x) y (op x z))
#print axioms c41_4322_prove

theorem c4431_2279_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4431 A op → L2279 A op) := by
  intro claim
  exact (by unfold L2279; decide : ¬ L2279 Bool m0) (claim Bool m0 (by unfold L4431; decide))
#print axioms c4431_2279_disprove

theorem c334_4206_prove : (∀ (A : Type) (op : A → A → A), L334 A op → L4206 A op) := by
  intro A op h w x y z
  have step0 : (op x y) = (op y (op x w)) := h x y w
  have step1 : (op (op (op z x) w) (op (op (op z x) w) w)) = (op (op (op (op z x) w) w) (op (op (op z x) w) w)) := h (op (op z x) w) (op (op (op z x) w) w) w
  have step2 : (op (op (op z x) w) (op (op (op z x) w) w)) = (op (op (op (op z x) w) w) (op (op (op z x) w) (op x y))) := h (op (op z x) w) (op (op (op z x) w) w) (op x y)
  have step3 : (op (op (op z x) w) (op x y)) = (op (op x y) (op (op (op z x) w) w)) := h (op (op z x) w) (op x y) w
  have step4 : (op (op (op (op z x) w) w) (op (op x y) (op (op (op z x) w) w))) = (op (op (op (op z x) w) w) (op (op (op z x) w) (op x y))) := congr (congrArg op rfl) (Eq.symm step3)
  have step5 : (op (op x y) (op (op (op z x) w) w)) = (op (op (op (op z x) w) w) (op (op x y) (op (op (op z x) w) w))) := h (op x y) (op (op (op z x) w) w) (op (op (op z x) w) w)
  have step6 : (op (op (op z x) w) (op x y)) = (op (op x y) (op (op (op z x) w) (op (op (op z x) w) w))) := h (op (op z x) w) (op x y) (op (op (op z x) w) w)
  have step7 : (op (op x y) (op (op (op z x) w) (op (op (op z x) w) w))) = (op (op x y) (op (op (op (op z x) w) w) (op (op (op z x) w) w))) := congr (congrArg op rfl) step1
  have step8 : (op (op x y) (op (op x y) (op (op (op z x) w) w))) = (op (op x y) (op (op (op (op z x) w) w) (op (op (op z x) w) w))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans step5 step4) (Eq.symm step2)) step1)
  have step9 : (op (op x y) (op x y)) = (op (op x y) (op (op x y) (op (op (op z x) w) w))) := h (op x y) (op x y) (op (op (op z x) w) w)
  have step10 : (op x (op x y)) = (op (op x y) (op x y)) := h x (op x y) y
  have step11 : (op x x) = (op x (op x y)) := h x x y
  have step12 : (op x x) = (op x (op x w)) := h x x w
  have step13 : (op x (op x w)) = (op (op x w) (op x w)) := h x (op x w) w
  have step14 : (op x w) = (op w (op x w)) := h x w w
  have step15 : (op w (op w (op x w))) = (op w (op x w)) := congr (congrArg op rfl) (Eq.symm step14)
  have step16 : (op w w) = (op w (op w (op x w))) := h w w (op x w)
  have step17 : (op (op x w) (op x w)) = (op (op w w) (op w w)) := congr (congrArg op (Eq.trans (Eq.trans step14 (Eq.symm step15)) (Eq.symm step16))) (Eq.trans (Eq.trans step14 (Eq.symm step15)) (Eq.symm step16))
  have step18 : (op w (op w w)) = (op (op w w) (op w w)) := h w (op w w) w
  have step19 : (op w w) = (op w (op w w)) := h w w w
  have step20 : (op y (op (op (op (op z x) w) w) (op (op (op z x) w) w))) = (op y (op x w)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step1) step2) (Eq.symm step4)) (Eq.symm step5)) (Eq.symm step3)) step6) step7) (Eq.symm step8)) (Eq.symm step9)) (Eq.symm step10)) (Eq.symm step11)) step12) step13) step17) (Eq.symm step18)) (Eq.symm step19)) step16) step15) (Eq.symm step14))
  have step21 : (op y (op (op (op z x) w) (op (op (op z x) w) w))) = (op y (op (op (op (op z x) w) w) (op (op (op z x) w) w))) := congr (congrArg op rfl) step1
  have step22 : (op (op (op z x) w) y) = (op y (op (op (op z x) w) (op (op (op z x) w) w))) := h (op (op z x) w) y (op (op (op z x) w) w)
  have step23 : (op (op (op z x) w) y) = (op y (op (op (op z x) w) w)) := h (op (op z x) w) y w
  have step24 : (op y (op (op (op z x) w) w)) = (op (op (op (op z x) w) w) (op y (op (op (op z x) w) w))) := h y (op (op (op z x) w) w) (op (op (op z x) w) w)
  have step25 : (op (op (op (op z x) w) w) y) = (op y (op (op (op (op z x) w) w) (op (op (op z x) w) w))) := h (op (op (op z x) w) w) y (op (op (op z x) w) w)
  have step26 : (op (op (op (op z x) w) w) (op y (op (op (op z x) w) w))) = (op (op (op (op z x) w) w) (op (op (op (op z x) w) w) y)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.symm step23) step22) step21) (Eq.symm step25))
  have step27 : (op (op (op (op z x) w) w) (op (op (op z x) w) w)) = (op (op (op (op z x) w) w) (op (op (op (op z x) w) w) y)) := h (op (op (op z x) w) w) (op (op (op z x) w) w) y
  have step28 : (op (op (op (op z x) w) w) (op x y)) = (op (op x y) (op (op (op (op z x) w) w) (op (op (op z x) w) w))) := h (op (op (op z x) w) w) (op x y) (op (op (op z x) w) w)
  have step29 : (op x (op (op (op z x) w) w)) = (op (op (op (op z x) w) w) (op x y)) := h x (op (op (op z x) w) w) y
  have step30 : (op (op (op z x) w) x) = (op x (op (op (op z x) w) w)) := h (op (op z x) w) x w
  have step31 : (op w (op w w)) = (op w (op (op (op z x) w) x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step19 step18) (Eq.symm step17)) (Eq.symm step13)) (Eq.symm step12)) step11) step10) step9) step8) (Eq.symm step28)) (Eq.symm step29)) (Eq.symm step30))
  have step32 : (op (op (op z x) w) w) = (op w (op (op (op z x) w) x)) := h (op (op z x) w) w x
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step20)) (Eq.symm step21)) (Eq.symm step22)) step23) step24) step26) (Eq.symm step27)) (Eq.symm step1)) step2) (Eq.symm step4)) (Eq.symm step5)) (Eq.symm step3)) step6) step7) (Eq.symm step8)) (Eq.symm step9)) (Eq.symm step10)) (Eq.symm step11)) step12) step13) step17) (Eq.symm step18)) step31) (Eq.symm step32))
#print axioms c334_4206_prove

theorem c334_4515_prove : (∀ (A : Type) (op : A → A → A), L334 A op → L4515 A op) := by
  intro A op h x y z
  have step0 : (op y x) = (op x (op y z)) := h y x z
  have step1 : (op y x) = (op x (op y x)) := h y x x
  have step2 : (op x (op x (op y x))) = (op x (op y x)) := congr (congrArg op rfl) (Eq.symm step1)
  have step3 : (op x x) = (op x (op x (op y x))) := h x x (op y x)
  have step4 : (op x x) = (op x (op x x)) := h x x x
  have step5 : (op x (op x x)) = (op (op x x) (op x x)) := h x (op x x) x
  have step6 : (op (op x x) (op y x)) = (op (op x x) (op x x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step1 (Eq.symm step2)) (Eq.symm step3))
  have step7 : (op y (op x x)) = (op (op x x) (op y x)) := h y (op x x) x
  have step8 : (op (op x z) (op x (op y z))) = (op (op x (op y z)) (op (op x z) y)) := h (op x z) (op x (op y z)) y
  have step9 : (op (op x (op y z)) (op (op x z) y)) = (op (op (op x z) y) (op (op x (op y z)) (op x (op y z)))) := h (op x (op y z)) (op (op x z) y) (op x (op y z))
  have step10 : (op (op x (op y z)) (op x (op y z))) = (op (op x x) (op x x)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.symm step0) step1) (Eq.symm step2)) (Eq.symm step3))) (Eq.trans (Eq.trans (Eq.trans (Eq.symm step0) step1) (Eq.symm step2)) (Eq.symm step3))
  have step11 : (op (op (op x z) y) (op x (op y z))) = (op (op (op x z) y) (op (op x (op y z)) (op x (op y z)))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step0) step1) (Eq.symm step2)) (Eq.symm step3)) step4) step5) (Eq.symm step10))
  have step12 : (op (op (op x z) y) (op x (op y z))) = (op (op x (op y z)) (op (op (op x z) y) (op x (op y z)))) := h (op (op x z) y) (op x (op y z)) (op x (op y z))
  have step13 : (op (op x (op y z)) (op (op (op x z) y) (op x (op y z)))) = (op (op x (op y z)) (op (op x (op y z)) (op (op x z) y))) := congr (congrArg op rfl) (Eq.trans step11 (Eq.symm step9))
  have step14 : (op (op x (op y z)) (op x (op y z))) = (op (op x (op y z)) (op (op x (op y z)) (op (op x z) y))) := h (op x (op y z)) (op x (op y z)) (op (op x z) y)
  have step15 : (op y (op (op x z) (op x (op y z)))) = (op y (op x x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step8 step9) (Eq.symm step11)) step12) step13) (Eq.symm step14)) step10) (Eq.symm step5)) (Eq.symm step4))
  have step16 : (op (op x z) y) = (op y (op (op x z) (op x (op y z)))) := h (op x z) y (op x (op y z))
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step0) step1) (Eq.symm step2)) (Eq.symm step3)) step4) step5) (Eq.symm step6)) (Eq.symm step7)) (Eq.symm step15)) (Eq.symm step16))
#print axioms c334_4515_prove

theorem c41_4515_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4515 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x (op y z) (op x z) y)
#print axioms c41_4515_prove

theorem c334_4138_prove : (∀ (A : Type) (op : A → A → A), L334 A op → L4138 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = (op v2 v0) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v2 v0)))) (Eq.symm (h v2 v0 (op v1 v0))))
  have derived5 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 v1 v0 v2))
  exact (derived5 x y (op (op x z) x))
#print axioms c334_4138_prove

theorem c41_4206_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4206 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y (op (op z x) w) w)
#print axioms c41_4206_prove

theorem c41_4327_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4327 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x (op y x) z (op x x))
#print axioms c41_4327_prove

theorem c41_4274_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4274 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x (op x x) y (op x z))
#print axioms c41_4274_prove

theorem c41_4138_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4138 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y (op (op x z) x) y)
#print axioms c41_4138_prove

theorem c314_4274_prove : (∀ (A : Type) (op : A → A → A), L314 A op → L4274 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x x x))) (Eq.symm (Eq.trans rfl (Eq.symm (h x y z)))))
#print axioms c314_4274_prove

theorem c334_4322_prove : (∀ (A : Type) (op : A → A → A), L334 A op → L4322 A op) := by
  intro A op h x y z
  have step0 : (op y x) = (op x (op y x)) := h y x x
  have step1 : (op x (op x (op y x))) = (op x (op y x)) := congr (congrArg op rfl) (Eq.symm step0)
  have step2 : (op x x) = (op x (op x (op y x))) := h x x (op y x)
  have step3 : (op x x) = (op x (op x x)) := h x x x
  have step4 : (op x (op x x)) = (op (op x x) (op x x)) := h x (op x x) x
  have step5 : (op (op x x) (op y x)) = (op (op x x) (op x x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step0 (Eq.symm step1)) (Eq.symm step2))
  have step6 : (op y (op x x)) = (op (op x x) (op y x)) := h y (op x x) x
  have step7 : (op x y) = (op y (op x x)) := h x y x
  have step8 : (op x y) = (op y (op x z)) := h x y z
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step1) (Eq.symm step2)) step3) step4) (Eq.symm step5)) (Eq.symm step6)) (Eq.symm step7)) step8)
#print axioms c334_4322_prove

theorem c334_4327_prove : (∀ (A : Type) (op : A → A → A), L334 A op → L4327 A op) := by
  intro A op h x y z
  have step0 : (op x (op y x)) = (op (op y x) (op x z)) := h x (op y x) z
  have step1 : (op y x) = (op x (op y x)) := h y x x
  have step2 : (op x z) = (op z (op x x)) := h x z x
  have step3 : (op (op x (op y x)) (op z (op x x))) = (op (op y x) (op x z)) := congr (congrArg op (Eq.symm step1)) (Eq.symm step2)
  have step4 : (op z (op x (op y x))) = (op (op x (op y x)) (op z (op x x))) := h z (op x (op y x)) (op x x)
  have step5 : (op x z) = (op z (op x (op y x))) := h x z (op y x)
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step3)) (Eq.symm step4)) (Eq.symm step5)) step2)
#print axioms c334_4327_prove

theorem c314_4327_prove : (∀ (A : Type) (op : A → A → A), L314 A op → L4327 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v1)) = (op v2 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v2 v0)))) (Eq.symm (h v2 v0 (op v1 v0))))
  have derived10 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 (op v4 v4)) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (h v1 v0 v2)) (Eq.symm (derived1 v3 v4 v1)))
  exact (derived10 x y x z x)
#print axioms c314_4327_prove
