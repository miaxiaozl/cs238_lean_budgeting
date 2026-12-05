import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L82 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op x x)))
def L86 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op y x)))
def L94 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w x)))
def L545 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op x (op z x))))
def L635 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op (op x z) x)))
def L752 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op x w) x)))
def L757 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op y x) x)))
def L769 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op y w) x)))
def L774 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op z x) x)))
def L791 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op w x) x)))
def L3587 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op x y) y))
def L3728 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x y) (op z y))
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

theorem c791_752_prove : (∀ (A : Type) (op : A → A → A), L791 A op → L752 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op (op v2 v1) v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v2 v1 v0 (op v0 (op (op v2 v1) v1)))))) (Eq.symm (h v0 (op (op v2 v1) v1) v0 v0)))
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 (op v2 v3))) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op v1 hole))) (Eq.symm (derived1 v2 v3 v0)))) (Eq.symm (h v0 v3 v0 v1)))
  exact (Eq.symm (derived3 y z (op x w) x))
#print axioms c791_752_prove

theorem c791_635_prove : (∀ (A : Type) (op : A → A → A), L791 A op → L635 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op (op v2 v1) v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v2 v1 v0 (op v0 (op (op v2 v1) v1)))))) (Eq.symm (h v0 (op (op v2 v1) v1) v0 v0)))
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 (op v2 v3))) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op v1 hole))) (Eq.symm (derived1 v2 v3 v0)))) (Eq.symm (h v0 v3 v0 v1)))
  exact (Eq.symm (derived3 x y (op x z) x))
#print axioms c791_635_prove

theorem c791_769_prove : (∀ (A : Type) (op : A → A → A), L791 A op → L769 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op (op v2 v1) v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v2 v1 v0 (op v0 (op (op v2 v1) v1)))))) (Eq.symm (h v0 (op (op v2 v1) v1) v0 v0)))
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 (op v2 v3))) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op v1 hole))) (Eq.symm (derived1 v2 v3 v0)))) (Eq.symm (h v0 v3 v0 v1)))
  exact (Eq.symm (derived3 y z (op y w) x))
#print axioms c791_769_prove

theorem c791_757_prove : (∀ (A : Type) (op : A → A → A), L791 A op → L757 A op) := by
  intro A op h x y z
  exact (h y x y z)
#print axioms c791_757_prove

theorem c791_774_prove : (∀ (A : Type) (op : A → A → A), L791 A op → L774 A op) := by
  intro A op h x y z
  exact (h z x y z)
#print axioms c791_774_prove

theorem c791_82_prove : (∀ (A : Type) (op : A → A → A), L791 A op → L82 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op (op v2 v1) v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v2 v1 v0 (op v0 (op (op v2 v1) v1)))))) (Eq.symm (h v0 (op (op v2 v1) v1) v0 v0)))
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 (op v2 v3))) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op v1 hole))) (Eq.symm (derived1 v2 v3 v0)))) (Eq.symm (h v0 v3 v0 v1)))
  exact (Eq.symm (derived3 y z x x))
#print axioms c791_82_prove

theorem c791_94_prove : (∀ (A : Type) (op : A → A → A), L791 A op → L94 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op (op v2 v1) v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v2 v1 v0 (op v0 (op (op v2 v1) v1)))))) (Eq.symm (h v0 (op (op v2 v1) v1) v0 v0)))
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 (op v2 v3))) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op v1 hole))) (Eq.symm (derived1 v2 v3 v0)))) (Eq.symm (h v0 v3 v0 v1)))
  exact (Eq.symm (derived3 y z w x))
#print axioms c791_94_prove

theorem c791_86_prove : (∀ (A : Type) (op : A → A → A), L791 A op → L86 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op (op v2 v1) v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v2 v1 v0 (op v0 (op (op v2 v1) v1)))))) (Eq.symm (h v0 (op (op v2 v1) v1) v0 v0)))
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 (op v2 v3))) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op v1 hole))) (Eq.symm (derived1 v2 v3 v0)))) (Eq.symm (h v0 v3 v0 v1)))
  exact (Eq.symm (derived3 y z y x))
#print axioms c791_86_prove

theorem c94_757_prove : (∀ (A : Type) (op : A → A → A), L94 A op → L757 A op) := by
  intro A op h x y z
  exact (h (op y x) x y z)
#print axioms c94_757_prove

theorem c82_769_prove : (∀ (A : Type) (op : A → A → A), L82 A op → L769 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = (op v1 v1) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 (op v1 v1))))) (Eq.symm (h (op v1 v1) v0 v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y (op z hole))) (derived1 (op y w) x))) (Eq.symm (h x y z)))))
#print axioms c82_769_prove

theorem c86_635_prove : (∀ (A : Type) (op : A → A → A), L86 A op → L635 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v2 v0)))) (Eq.symm (h (op v2 v1) v0 v2)))
  have derived5 : ∀ v0 v1 v2 v3 : A, v0 = (op v1 (op v2 (op v3 v0))) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v3 v2))) (derived1 v3 (op v2 (op v3 v0)) v1))
  exact (derived5 x x y (op x z))
#print axioms c86_635_prove

theorem c86_769_prove : (∀ (A : Type) (op : A → A → A), L86 A op → L769 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v2 v0)))) (Eq.symm (h (op v2 v1) v0 v2)))
  have derived5 : ∀ v0 v1 v2 v3 : A, v0 = (op v1 (op v2 (op v3 v0))) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v3 v2))) (derived1 v3 (op v2 (op v3 v0)) v1))
  exact (derived5 x y z (op y w))
#print axioms c86_769_prove

theorem c86_752_prove : (∀ (A : Type) (op : A → A → A), L86 A op → L752 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v2 v0)))) (Eq.symm (h (op v2 v1) v0 v2)))
  have derived5 : ∀ v0 v1 v2 v3 : A, v0 = (op v1 (op v2 (op v3 v0))) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v3 v2))) (derived1 v3 (op v2 (op v3 v0)) v1))
  exact (derived5 x y z (op x w))
#print axioms c86_752_prove

theorem c82_774_prove : (∀ (A : Type) (op : A → A → A), L82 A op → L774 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = (op v1 v1) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 (op v1 v1))))) (Eq.symm (h (op v1 v1) v0 v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y (op z hole))) (derived1 (op z x) x))) (Eq.symm (h x y z)))))
#print axioms c82_774_prove

theorem c82_757_prove : (∀ (A : Type) (op : A → A → A), L82 A op → L757 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = (op v1 v1) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 (op v1 v1))))) (Eq.symm (h (op v1 v1) v0 v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y (op z hole))) (derived1 (op y x) x))) (Eq.symm (h x y z)))))
#print axioms c82_757_prove

theorem c94_769_prove : (∀ (A : Type) (op : A → A → A), L94 A op → L769 A op) := by
  intro A op h w x y z
  exact (h (op y w) x y z)
#print axioms c94_769_prove

theorem c82_752_prove : (∀ (A : Type) (op : A → A → A), L82 A op → L752 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = (op v1 v1) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 (op v1 v1))))) (Eq.symm (h (op v1 v1) v0 v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y (op z hole))) (derived1 (op x w) x))) (Eq.symm (h x y z)))))
#print axioms c82_752_prove

theorem c94_752_prove : (∀ (A : Type) (op : A → A → A), L94 A op → L752 A op) := by
  intro A op h w x y z
  exact (h (op x w) x y z)
#print axioms c94_752_prove

theorem c94_774_prove : (∀ (A : Type) (op : A → A → A), L94 A op → L774 A op) := by
  intro A op h x y z
  exact (h (op z x) x y z)
#print axioms c94_774_prove

theorem c86_774_prove : (∀ (A : Type) (op : A → A → A), L86 A op → L774 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v2 v0)))) (Eq.symm (h (op v2 v1) v0 v2)))
  have derived5 : ∀ v0 v1 v2 v3 : A, v0 = (op v1 (op v2 (op v3 v0))) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v3 v2))) (derived1 v3 (op v2 (op v3 v0)) v1))
  exact (derived5 x y z (op z x))
#print axioms c86_774_prove

theorem c86_757_prove : (∀ (A : Type) (op : A → A → A), L86 A op → L757 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v2 v0)))) (Eq.symm (h (op v2 v1) v0 v2)))
  have derived5 : ∀ v0 v1 v2 v3 : A, v0 = (op v1 (op v2 (op v3 v0))) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v3 v2))) (derived1 v3 (op v2 (op v3 v0)) v1))
  exact (derived5 x y z (op y x))
#print axioms c86_757_prove

theorem c82_635_prove : (∀ (A : Type) (op : A → A → A), L82 A op → L635 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = (op v1 v1) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 (op v1 v1))))) (Eq.symm (h (op v1 v1) v0 v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x (op y hole))) (derived1 (op x z) x))) (Eq.symm (h x x y)))))
#print axioms c82_635_prove

theorem c94_635_prove : (∀ (A : Type) (op : A → A → A), L94 A op → L635 A op) := by
  intro A op h x y z
  exact (h (op x z) x x y)
#print axioms c94_635_prove
