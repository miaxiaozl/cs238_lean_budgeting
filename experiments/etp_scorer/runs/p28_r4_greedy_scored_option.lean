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

theorem c3361_3358_prove : (∀ (A : Type) (op : A → A → A), L3361 A op → L3358 A op) := by
  intro A op h x y z
  exact (h x x y z)
#print axioms c3361_3358_prove

theorem c3361_337_prove : (∀ (A : Type) (op : A → A → A), L3361 A op → L337 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op y (op y (op x x))) := h x x y x
  have step1 : (op y (op x x)) = (op (op x x) (op (op x x) (op x x))) := h x y (op x x) x
  have step2 : (op x (op x x)) = (op (op x x) (op (op x x) (op x x))) := h x x (op x x) x
  have step3 : (op x x) = (op x (op x (op x x))) := h x x x x
  have step4 : (op x (op x (op x (op x x)))) = (op x (op x x)) := congr (congrArg op rfl) (Eq.symm step3)
  have step5 : (op x x) = (op x (op x (op x (op x x)))) := h (op x x) x x x
  have step6 : (op y (op y (op x x))) = (op y (op x x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans step1 (Eq.symm step2)) (Eq.symm step4)) (Eq.symm step5))
  have step7 : (op y (op x y)) = (op y (op x x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step6) step1) (Eq.symm step2)) (Eq.symm step4)) (Eq.symm step5))
  have step8 : (op y (op x y)) = (op (op x y) (op (op x y) (op x x))) := h x y (op x y) x
  have step9 : (op x y) = (op y (op y (op y z))) := h z x y y
  have step10 : (op (op x y) (op y (op y (op y z)))) = (op (op x x) (op x x)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step6) step1) (Eq.symm step2)) (Eq.symm step4)) (Eq.symm step5))) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step9) step0) step6) step1) (Eq.symm step2)) (Eq.symm step4)) (Eq.symm step5))
  have step11 : (op (op x y) (op x x)) = (op (op x x) (op x x)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step6) step1) (Eq.symm step2)) (Eq.symm step4)) (Eq.symm step5))) rfl
  have step12 : (op (op x y) (op (op x y) (op y (op y (op y z))))) = (op (op x y) (op (op x y) (op x x))) := congr (congrArg op rfl) (Eq.trans step10 (Eq.symm step11))
  have step13 : (op (op y (op y z)) (op x y)) = (op (op x y) (op (op x y) (op y (op y (op y z))))) := h (op y (op y z)) (op y (op y z)) (op x y) y
  have step14 : (op (op y (op y z)) (op x y)) = (op (op x y) (op (op x y) (op (op y (op y z)) (op y (op y z))))) := h (op y (op y z)) (op y (op y z)) (op x y) (op y (op y z))
  have step15 : (op (op y z) (op x y)) = (op (op x y) (op (op x y) (op (op y (op y z)) (op y (op y z))))) := h (op y (op y z)) (op y z) (op x y) (op y (op y z))
  have step16 : (op (op y z) (op x y)) = (op (op y z) (op x x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step6) step1) (Eq.symm step2)) (Eq.symm step4)) (Eq.symm step5))
  have step17 : (op (op y z) (op (op y z) (op x x))) = (op (op y z) (op x x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step16) step15) (Eq.symm step14)) step13) step12) (Eq.symm step8)) step7) step1) (Eq.symm step2)) (Eq.symm step4)) (Eq.symm step5))
  have step18 : (op y (op y z)) = (op (op y z) (op (op y z) (op x x))) := h x y (op y z) x
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step6) (Eq.symm step7)) step8) (Eq.symm step12)) (Eq.symm step13)) step14) (Eq.symm step15)) step16) (Eq.symm step17)) (Eq.symm step18))
#print axioms c3361_337_prove

theorem c337_3369_prove : (∀ (A : Type) (op : A → A → A), L337 A op → L3369 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 v2)) = (op v3 v0) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (derived1 v0 v2 v1))) (Eq.symm (h v3 v0 v2)))
  exact (Eq.symm (derived7 y z (op y w) x))
#print axioms c337_3369_prove

theorem c3361_3369_prove : (∀ (A : Type) (op : A → A → A), L3361 A op → L3369 A op) := fun A op h => c337_3369_prove A op (c3361_337_prove A op h)
#print axioms c3361_3369_prove

theorem c337_3968_prove : (∀ (A : Type) (op : A → A → A), L337 A op → L3968 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  exact (derived1 x y (op y (op y z)))
#print axioms c337_3968_prove

theorem c3361_3968_prove : (∀ (A : Type) (op : A → A → A), L3361 A op → L3968 A op) := fun A op h => c337_3968_prove A op (c3361_337_prove A op h)
#print axioms c3361_3968_prove

theorem c337_4169_prove : (∀ (A : Type) (op : A → A → A), L337 A op → L4169 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op y (op y x)) := h x y x
  have step1 : (op y (op y x)) = (op (op y x) (op (op y x) x)) := h y (op y x) x
  have step2 : (op x (op y x)) = (op (op y x) (op (op y x) x)) := h x (op y x) x
  have step3 : (op y x) = (op x (op x x)) := h y x x
  have step4 : (op x x) = (op x (op x x)) := h x x x
  have step5 : (op x (op y x)) = (op x (op x x)) := congr (congrArg op rfl) (Eq.trans step3 (Eq.symm step4))
  have step6 : (op x x) = (op x (op x y)) := h x x y
  have step7 : (op x (op x y)) = (op (op x y) (op (op x y) x)) := h x (op x y) x
  have step8 : (op (op (op (op y y) y) z) (op x y)) = (op (op x y) (op (op x y) x)) := h (op (op (op y y) y) z) (op x y) x
  have step9 : (op (op y y) y) = (op y (op y x)) := h (op y y) y x
  have step10 : (op (op (op (op y y) y) z) (op x y)) = (op (op (op (op y y) y) z) (op (op y y) y)) := congr (congrArg op rfl) (Eq.trans step0 (Eq.symm step9))
  have step11 : (op (op (op (op y y) y) z) (op (op (op (op y y) y) z) (op x y))) = (op (op (op (op y y) y) z) (op (op y y) y)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step8 (Eq.symm step7)) (Eq.symm step6)) step4) (Eq.symm step5)) step2) (Eq.symm step1)) (Eq.symm step9))
  have step12 : (op (op (op (op y y) y) z) (op (op (op y y) y) z)) = (op (op (op (op y y) y) z) (op (op (op (op y y) y) z) (op x y))) := h (op (op (op y y) y) z) (op (op (op y y) y) z) (op x y)
  have step13 : (op (op (op (op y y) y) z) (op (op (op y y) y) z)) = (op (op (op (op y y) y) z) (op (op (op (op y y) y) z) (op (op (op y y) y) z))) := h (op (op (op y y) y) z) (op (op (op y y) y) z) (op (op (op y y) y) z)
  have step14 : (op z (op (op (op y y) y) z)) = (op (op (op (op y y) y) z) (op (op (op (op y y) y) z) (op (op (op y y) y) z))) := h z (op (op (op y y) y) z) (op (op (op y y) y) z)
  have step15 : (op (op (op y y) y) z) = (op z (op z x)) := h (op (op y y) y) z x
  have step16 : (op z z) = (op z (op z x)) := h z z x
  have step17 : (op z (op (op (op y y) y) z)) = (op z (op z z)) := congr (congrArg op rfl) (Eq.trans step15 (Eq.symm step16))
  have step18 : (op (op (op y y) y) z) = (op z (op z z)) := h (op (op y y) y) z z
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step1) (Eq.symm step2)) step5) (Eq.symm step4)) step6) step7) (Eq.symm step8)) step10) (Eq.symm step11)) (Eq.symm step12)) step13) (Eq.symm step14)) step17) (Eq.symm step18))
#print axioms c337_4169_prove

theorem c3361_4169_prove : (∀ (A : Type) (op : A → A → A), L3361 A op → L4169 A op) := fun A op h => c337_4169_prove A op (c3361_337_prove A op h)
#print axioms c3361_4169_prove

theorem c337_3913_prove : (∀ (A : Type) (op : A → A → A), L337 A op → L3913 A op) := by
  intro A op h u w x y z
  have step0 : (op x x) = (op x (op x u)) := h x x u
  have step1 : (op (op y (op z w)) u) = (op u (op u u)) := h (op y (op z w)) u u
  have step2 : (op x u) = (op u (op u u)) := h x u u
  have step3 : (op x (op (op y (op z w)) u)) = (op x (op x u)) := congr (congrArg op rfl) (Eq.trans step1 (Eq.symm step2))
  have step4 : (op x (op (op y (op z w)) u)) = (op (op (op y (op z w)) u) (op (op (op y (op z w)) u) (op (op y (op z w)) u))) := h x (op (op y (op z w)) u) (op (op y (op z w)) u)
  have step5 : (op (op (op y (op z w)) u) (op (op y (op z w)) u)) = (op (op (op y (op z w)) u) (op (op (op y (op z w)) u) (op (op y (op z w)) u))) := h (op (op y (op z w)) u) (op (op y (op z w)) u) (op (op y (op z w)) u)
  have step6 : (op u u) = (op u (op u u)) := h u u u
  have step7 : (op (op u u) u) = (op u (op u u)) := h (op u u) u u
  have step8 : (op (op (op y (op z w)) u) (op (op y (op z w)) u)) = (op (op u u) (op (op u u) u)) := congr (congrArg op (Eq.trans step1 (Eq.symm step6))) (Eq.trans step1 (Eq.symm step7))
  have step9 : (op u (op u u)) = (op (op u u) (op (op u u) u)) := h u (op u u) u
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step3)) step4) (Eq.symm step5)) step8) (Eq.symm step9)) (Eq.symm step1))
#print axioms c337_3913_prove

theorem c3361_3913_prove : (∀ (A : Type) (op : A → A → A), L3361 A op → L3913 A op) := fun A op h => c337_3913_prove A op (c3361_337_prove A op h)
#print axioms c3361_3913_prove

theorem c337_4547_prove : (∀ (A : Type) (op : A → A → A), L337 A op → L4547 A op) := by
  intro A op h w x y z
  have step0 : (op x z) = (op z (op z w)) := h x z w
  have step1 : (op y z) = (op z (op z w)) := h y z w
  have step2 : (op x (op x z)) = (op x (op y z)) := congr (congrArg op rfl) (Eq.trans step0 (Eq.symm step1))
  have step3 : (op w x) = (op x (op x z)) := h w x z
  have step4 : (op w x) = (op x (op x w)) := h w x w
  have step5 : (op x (op x w)) = (op (op x w) (op (op x w) w)) := h x (op x w) w
  have step6 : (op w (op x w)) = (op (op x w) (op (op x w) w)) := h w (op x w) w
  have step7 : (op x w) = (op w (op w w)) := h x w w
  have step8 : (op w w) = (op w (op w w)) := h w w w
  have step9 : (op w (op x w)) = (op w (op w w)) := congr (congrArg op rfl) (Eq.trans step7 (Eq.symm step8))
  have step10 : (op (op z y) w) = (op w (op w w)) := h (op z y) w w
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step2) (Eq.symm step3)) step4) step5) (Eq.symm step6)) step9) (Eq.symm step10))
#print axioms c337_4547_prove

theorem c3361_4547_prove : (∀ (A : Type) (op : A → A → A), L3361 A op → L4547 A op) := fun A op h => c337_4547_prove A op (c3361_337_prove A op h)
#print axioms c3361_4547_prove

theorem c44_3358_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3358 A op) := by
  intro A op h x y z
  exact (h x y (op y (op z x)))
#print axioms c44_3358_prove

theorem c401_4692_prove : (∀ (A : Type) (op : A → A → A), L401 A op → L4692 A op) := by
  intro A op h u w x y z
  exact (h u (op x y) z w)
#print axioms c401_4692_prove

theorem c401_3369_prove : (∀ (A : Type) (op : A → A → A), L401 A op → L3369 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v1 v0)))
  have derived5 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v3 v0 v1 v0))) (derived1 (op v0 v1) v3 v2))
  exact (derived5 x y y (op z (op y w)))
#print axioms c401_3369_prove

theorem c44_3968_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3968 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  exact (derived2 x y (op y (op y z)))
#print axioms c44_3968_prove

theorem c44_4547_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4547 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x (op y z) (op z y) w)
#print axioms c44_4547_prove

theorem c44_3354_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3354 A op) := by
  intro A op h x y z
  exact (h x y (op y (op x z)))
#print axioms c44_3354_prove

theorem c401_4169_prove : (∀ (A : Type) (op : A → A → A), L401 A op → L4169 A op) := by
  intro A op h x y z
  exact (h z x y (op y y))
#print axioms c401_4169_prove

theorem c337_3358_prove : (∀ (A : Type) (op : A → A → A), L337 A op → L3358 A op) := by
  intro A op h x y z
  exact (h x y (op z x))
#print axioms c337_3358_prove

theorem c401_3968_prove : (∀ (A : Type) (op : A → A → A), L401 A op → L3968 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v1 v0)))
  exact (derived1 x y (op y (op y z)))
#print axioms c401_3968_prove

theorem c401_3358_prove : (∀ (A : Type) (op : A → A → A), L401 A op → L3358 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v1 v0)))
  have derived5 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v3 v0 v1 v0))) (derived1 (op v0 v1) v3 v2))
  exact (derived5 x y y (op y (op z x)))
#print axioms c401_3358_prove

theorem c44_4692_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4692 A op) := by
  intro A op h u w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 (op x y) z (op w z) u)
#print axioms c44_4692_prove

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

theorem c3361_4692_prove : (∀ (A : Type) (op : A → A → A), L3361 A op → L4692 A op) := fun A op h => c44_4692_prove A op (c3361_44_prove A op h)
#print axioms c3361_4692_prove
