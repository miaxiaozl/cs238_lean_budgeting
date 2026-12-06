import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L28 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) x)
def L478 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op y (op y z))))
def L1512 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op z (op w z)))
def L2120 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y x) z) (op w y))
def L2358 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op y (op z z))) w)
def L2494 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op (op x x) x)) y)
def L2567 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z x) x)) x)
def L2669 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) (op y x)) x)
def L4020 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op y w)) w)
def L4268 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x x)) = (op x (op x y))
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

theorem c2120_2669_prove : (∀ (A : Type) (op : A → A → A), L2120 A op → L2669 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 (op v2 v0))) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 (op v2 v0)))) (Eq.symm (h v0 v0 v2 v3)))) (Eq.symm (h v1 v3 (op v2 v0) (op v0 v2))))
  have derived4 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v0 v0)))) (derived1 v0 (op (op v0 v1) v0) v0 v2))
  exact (Eq.symm (derived4 (op (op x y) (op y x)) x x))
#print axioms c2120_2669_prove

theorem c2120_1512_prove : (∀ (A : Type) (op : A → A → A), L2120 A op → L1512 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 (op v2 v0))) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 (op v2 v0)))) (Eq.symm (h v0 v0 v2 v3)))) (Eq.symm (h v1 v3 (op v2 v0) (op v0 v2))))
  have derived4 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v0 v0)))) (derived1 v0 (op (op v0 v1) v0) v0 v2))
  exact (Eq.symm (derived4 (op y x) (op z (op w z)) x))
#print axioms c2120_1512_prove

theorem c2120_28_prove : (∀ (A : Type) (op : A → A → A), L2120 A op → L28 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 (op v2 v0))) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 (op v2 v0)))) (Eq.symm (h v0 v0 v2 v3)))) (Eq.symm (h v1 v3 (op v2 v0) (op v0 v2))))
  have derived4 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v0 v0)))) (derived1 v0 (op (op v0 v1) v0) v0 v2))
  exact (Eq.symm (derived4 (op y x) x x))
#print axioms c2120_28_prove

theorem c28_2567_prove : (∀ (A : Type) (op : A → A → A), L28 A op → L2567 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op y hole) x)) (Eq.symm (h x z)))) (Eq.symm (h x y)))))
#print axioms c28_2567_prove

theorem c2120_2567_prove : (∀ (A : Type) (op : A → A → A), L2120 A op → L2567 A op) := fun A op h => c28_2567_prove A op (c2120_28_prove A op h)
#print axioms c2120_2567_prove

theorem c2120_7_prove : (∀ (A : Type) (op : A → A → A), L2120 A op → L7 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 (op v2 v0))) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 (op v2 v0)))) (Eq.symm (h v0 v0 v2 v3)))) (Eq.symm (h v1 v3 (op v2 v0) (op v0 v2))))
  have derived4 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v0 v0)))) (derived1 v0 (op (op v0 v1) v0) v0 v2))
  exact (Eq.symm (derived4 y z x))
#print axioms c2120_7_prove

theorem c7_2358_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2358 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2358_prove

theorem c2120_2358_prove : (∀ (A : Type) (op : A → A → A), L2120 A op → L2358 A op) := fun A op h => c7_2358_prove A op (c2120_7_prove A op h)
#print axioms c2120_2358_prove

theorem c7_4020_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4020 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4020_prove

theorem c2120_4020_prove : (∀ (A : Type) (op : A → A → A), L2120 A op → L4020 A op) := fun A op h => c7_4020_prove A op (c2120_7_prove A op h)
#print axioms c2120_4020_prove

theorem c7_4268_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4268 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4268_prove

theorem c2120_4268_prove : (∀ (A : Type) (op : A → A → A), L2120 A op → L4268 A op) := fun A op h => c7_4268_prove A op (c2120_7_prove A op h)
#print axioms c2120_4268_prove

theorem c7_2494_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2494 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2494_prove

theorem c2120_2494_prove : (∀ (A : Type) (op : A → A → A), L2120 A op → L2494 A op) := fun A op h => c7_2494_prove A op (c2120_7_prove A op h)
#print axioms c2120_2494_prove

theorem c7_478_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L478 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_478_prove

theorem c2120_478_prove : (∀ (A : Type) (op : A → A → A), L2120 A op → L478 A op) := fun A op h => c7_478_prove A op (c2120_7_prove A op h)
#print axioms c2120_478_prove
