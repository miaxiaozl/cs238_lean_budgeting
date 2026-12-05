import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L337 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op y z))
def L401 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z y) w)
def L3354 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op y (op x z)))
def L3358 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op y (op z x)))
def L3361 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op y (op z w)))
def L3369 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op z (op y w)))
def L3913 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x x) = (op (op y (op z w)) u)
def L3968 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y (op y z)) y)
def L4169 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op y y) y) z)
def L4547 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op z y) w)
def L4692 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op (op x y) z) = (op (op w z) u)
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

theorem c3361_3354_prove : (∀ (A : Type) (op : A → A → A), L3361 A op → L3354 A op) := by
  intro A op h x y z
  exact (h z x y x)
#print axioms c3361_3354_prove

theorem c3361_44_prove : (∀ (A : Type) (op : A → A → A), L3361 A op → L44 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op y (op y (op (op x x) x))) := h x x y (op x x)
  have step1 : (op (op x x) x) = (op x (op x (op x x))) := h x (op x x) x x
  have step2 : (op x x) = (op x (op x (op x x))) := h x x x x
  have step3 : (op y (op (op x x) x)) = (op y (op x x)) := congr (congrArg op rfl) (Eq.trans step1 (Eq.symm step2))
  have step4 : (op y (op x x)) = (op (op x x) (op (op x x) (op x x))) := h x y (op x x) x
  have step5 : (op x (op x x)) = (op (op x x) (op (op x x) (op x x))) := h x x (op x x) x
  have step6 : (op x (op x (op x (op x x)))) = (op x (op x x)) := congr (congrArg op rfl) (Eq.symm step2)
  have step7 : (op x x) = (op x (op x (op x (op x x)))) := h (op x x) x x x
  have step8 : (op y (op y (op (op x x) x))) = (op y (op x x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans step3 step4) (Eq.symm step5)) (Eq.symm step6)) (Eq.symm step7))
  have step9 : (op x (op x y)) = (op (op x y) (op (op x y) (op x x))) := h x x (op x y) x
  have step10 : (op y (op x y)) = (op (op x y) (op (op x y) (op x x))) := h x y (op x y) x
  have step11 : (op y (op x y)) = (op y (op x x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step8) step4) (Eq.symm step5)) (Eq.symm step6)) (Eq.symm step7))
  have step12 : (op (op x y) (op x (op x y))) = (op (op x x) (op x x)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step8) step4) (Eq.symm step5)) (Eq.symm step6)) (Eq.symm step7))) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step9 (Eq.symm step10)) step11) step4) (Eq.symm step5)) (Eq.symm step6)) (Eq.symm step7))
  have step13 : (op (op x y) (op (op x y) (op x (op x y)))) = (op (op x x) (op (op x x) (op x x))) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step8) step4) (Eq.symm step5)) (Eq.symm step6)) (Eq.symm step7))) step12
  have step14 : (op (op x y) (op x y)) = (op (op x y) (op (op x y) (op x (op x y)))) := h (op x y) (op x y) (op x y) x
  have step15 : (op (op x y) (op x y)) = (op (op x y) (op (op x y) (op (op x y) (op x y)))) := h (op x y) (op x y) (op x y) (op x y)
  have step16 : (op (op y z) (op x y)) = (op (op x y) (op (op x y) (op (op x y) (op x y)))) := h (op x y) (op y z) (op x y) (op x y)
  have step17 : (op (op y z) (op (op x y) (op x y))) = (op (op y z) (op x y)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans step14 step13) (Eq.symm step4)) (Eq.symm step8)) (Eq.symm step0))
  have step18 : (op (op y z) (op (op y z) (op (op x y) (op x y)))) = (op (op y z) (op x y)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step17 step16) (Eq.symm step15)) step14) step13) (Eq.symm step4)) (Eq.symm step8)) (Eq.symm step0))
  have step19 : (op z (op y z)) = (op (op y z) (op (op y z) (op (op x y) (op x y)))) := h (op x y) z (op y z) (op x y)
  have step20 : (op y z) = (op z (op z (op x x))) := h x y z x
  have step21 : (op x z) = (op z (op z (op x x))) := h x x z x
  have step22 : (op z (op y z)) = (op z (op x z)) := congr (congrArg op rfl) (Eq.trans step20 (Eq.symm step21))
  have step23 : (op y z) = (op z (op z (op x y))) := h y y z x
  have step24 : (op z (op z (op z (op x y)))) = (op z (op x z)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.symm step23) step20) (Eq.symm step21))
  have step25 : (op (op x y) z) = (op z (op z (op z (op x y)))) := h (op x y) (op x y) z z
  have step26 : (op (op x y) z) = (op z (op z (op (op x y) (op x y)))) := h (op x y) (op x y) z (op x y)
  have step27 : (op z (op (op x y) (op x y))) = (op z (op x x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans step14 step13) (Eq.symm step5)) (Eq.symm step6)) (Eq.symm step7))
  have step28 : (op z (op z (op (op x y) (op x y)))) = (op z (op z (op x x))) := congr (congrArg op rfl) step27
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step8) step4) (Eq.symm step13)) (Eq.symm step14)) step15) (Eq.symm step16)) (Eq.symm step18)) (Eq.symm step19)) step22) (Eq.symm step24)) (Eq.symm step25)) step26) step28) (Eq.symm step20))
#print axioms c3361_44_prove

theorem c44_3369_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3369 A op) := by
  intro A op h w x y z
  exact (h x y (op z (op y w)))
#print axioms c44_3369_prove

theorem c3361_3369_prove : (∀ (A : Type) (op : A → A → A), L3361 A op → L3369 A op) := fun A op h => c44_3369_prove A op (c3361_44_prove A op h)
#print axioms c3361_3369_prove

theorem c44_3358_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3358 A op) := by
  intro A op h x y z
  exact (h x y (op y (op z x)))
#print axioms c44_3358_prove

theorem c3361_3358_prove : (∀ (A : Type) (op : A → A → A), L3361 A op → L3358 A op) := fun A op h => c44_3358_prove A op (c3361_44_prove A op h)
#print axioms c3361_3358_prove

theorem c44_3968_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3968 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  exact (derived2 x y (op y (op y z)))
#print axioms c44_3968_prove

theorem c3361_3968_prove : (∀ (A : Type) (op : A → A → A), L3361 A op → L3968 A op) := fun A op h => c44_3968_prove A op (c3361_44_prove A op h)
#print axioms c3361_3968_prove

theorem c44_4169_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4169 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y (op (op y y) y) z)
#print axioms c44_4169_prove

theorem c3361_4169_prove : (∀ (A : Type) (op : A → A → A), L3361 A op → L4169 A op) := fun A op h => c44_4169_prove A op (c3361_44_prove A op h)
#print axioms c3361_4169_prove

theorem c44_3913_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3913 A op) := by
  intro A op h u w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x x (op y (op z w)) u)
#print axioms c44_3913_prove

theorem c3361_3913_prove : (∀ (A : Type) (op : A → A → A), L3361 A op → L3913 A op) := fun A op h => c44_3913_prove A op (c3361_44_prove A op h)
#print axioms c3361_3913_prove

theorem c44_4692_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4692 A op) := by
  intro A op h u w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 (op x y) z (op w z) u)
#print axioms c44_4692_prove

theorem c3361_4692_prove : (∀ (A : Type) (op : A → A → A), L3361 A op → L4692 A op) := fun A op h => c44_4692_prove A op (c3361_44_prove A op h)
#print axioms c3361_4692_prove

theorem c44_4547_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4547 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x (op y z) (op z y) w)
#print axioms c44_4547_prove

theorem c3361_4547_prove : (∀ (A : Type) (op : A → A → A), L3361 A op → L4547 A op) := fun A op h => c44_4547_prove A op (c3361_44_prove A op h)
#print axioms c3361_4547_prove
