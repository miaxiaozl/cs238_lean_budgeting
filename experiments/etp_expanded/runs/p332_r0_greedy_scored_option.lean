import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L30 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) z)
def L292 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) x) z)
def L678 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op (op y x) z)))
def L1522 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op x (op z y)))
def L2110 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y x) z) (op x w))
def L2321 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op x (op z z))) w)
def L2497 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op (op x x) y)) y)
def L3591 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op x z) y))
def L4129 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op x y) x) z)
def L4332 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op z (op y z))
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

theorem c2110_678_prove : (∀ (A : Type) (op : A → A → A), L2110 A op → L678 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v1 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v2))) (Eq.symm (h v0 v0 v0 v1)))) (Eq.symm (h v2 v1 (op v0 v0) (op v0 v0))))
  exact (Eq.symm (derived1 y x (op (op y x) z)))
#print axioms c2110_678_prove

theorem c2110_1522_prove : (∀ (A : Type) (op : A → A → A), L2110 A op → L1522 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v1 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v2))) (Eq.symm (h v0 v0 v0 v1)))) (Eq.symm (h v2 v1 (op v0 v0) (op v0 v0))))
  exact (Eq.symm (derived1 (op y y) x (op z y)))
#print axioms c2110_1522_prove

theorem c2110_4332_prove : (∀ (A : Type) (op : A → A → A), L2110 A op → L4332 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v1 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v2))) (Eq.symm (h v0 v0 v0 v1)))) (Eq.symm (h v2 v1 (op v0 v0) (op v0 v0))))
  exact (Eq.trans (Eq.trans rfl (derived1 x y x)) (Eq.symm (Eq.trans rfl (derived1 z y z))))
#print axioms c2110_4332_prove

theorem c30_2497_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L2497 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) p) := h p (op p p) p
    have step1 : p = (op (op p p) p) := h p p p
    have step2 : (op (op (op p p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op (op p p) p) q) = (op p q) := congr (congrArg op (Eq.symm step1)) rfl
    have step4 : p = (op (op (op p p) p) q) := h p (op p p) q
    have step5 : (op (op p q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step3) (Eq.symm step4))) rfl
    have step6 : q = (op (op p q) p) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c30_2497_prove

theorem c7_292_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L292 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_292_prove

theorem c2_4332_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4332 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4332_prove

theorem c30_3591_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L3591 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) p) := h p (op p p) p
    have step1 : p = (op (op p p) p) := h p p p
    have step2 : (op (op (op p p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op (op p p) p) q) = (op p q) := congr (congrArg op (Eq.symm step1)) rfl
    have step4 : p = (op (op (op p p) p) q) := h p (op p p) q
    have step5 : (op (op p q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step3) (Eq.symm step4))) rfl
    have step6 : q = (op (op p q) p) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c30_3591_prove

theorem c30_4332_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L4332 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) p) := h p (op p p) p
    have step1 : p = (op (op p p) p) := h p p p
    have step2 : (op (op (op p p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op (op p p) p) q) = (op p q) := congr (congrArg op (Eq.symm step1)) rfl
    have step4 : p = (op (op (op p p) p) q) := h p (op p p) q
    have step5 : (op (op p q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step3) (Eq.symm step4))) rfl
    have step6 : q = (op (op p q) p) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c30_4332_prove

theorem c7_678_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L678 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_678_prove

theorem c30_4129_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L4129 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) p) := h p (op p p) p
    have step1 : p = (op (op p p) p) := h p p p
    have step2 : (op (op (op p p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op (op p p) p) q) = (op p q) := congr (congrArg op (Eq.symm step1)) rfl
    have step4 : p = (op (op (op p p) p) q) := h p (op p p) q
    have step5 : (op (op p q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step3) (Eq.symm step4))) rfl
    have step6 : q = (op (op p q) p) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c30_4129_prove

theorem c2_678_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L678 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_678_prove

theorem c2_4129_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4129 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4129_prove

theorem c30_2321_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L2321 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) p) := h p (op p p) p
    have step1 : p = (op (op p p) p) := h p p p
    have step2 : (op (op (op p p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op (op p p) p) q) = (op p q) := congr (congrArg op (Eq.symm step1)) rfl
    have step4 : p = (op (op (op p p) p) q) := h p (op p p) q
    have step5 : (op (op p q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step3) (Eq.symm step4))) rfl
    have step6 : q = (op (op p q) p) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c30_2321_prove

theorem c2_1522_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1522 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1522_prove

theorem c2_292_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L292 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_292_prove

theorem c7_4332_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4332 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4332_prove

theorem c2_2321_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2321 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2321_prove

theorem c7_2321_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2321 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2321_prove

theorem c2_2497_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2497 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2497_prove

theorem c7_1522_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1522 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1522_prove

theorem c30_678_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L678 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) p) := h p (op p p) p
    have step1 : p = (op (op p p) p) := h p p p
    have step2 : (op (op (op p p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op (op p p) p) q) = (op p q) := congr (congrArg op (Eq.symm step1)) rfl
    have step4 : p = (op (op (op p p) p) q) := h p (op p p) q
    have step5 : (op (op p q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step3) (Eq.symm step4))) rfl
    have step6 : q = (op (op p q) p) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c30_678_prove

theorem c30_1522_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L1522 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) p) := h p (op p p) p
    have step1 : p = (op (op p p) p) := h p p p
    have step2 : (op (op (op p p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op (op p p) p) q) = (op p q) := congr (congrArg op (Eq.symm step1)) rfl
    have step4 : p = (op (op (op p p) p) q) := h p (op p p) q
    have step5 : (op (op p q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step3) (Eq.symm step4))) rfl
    have step6 : q = (op (op p q) p) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c30_1522_prove

theorem c7_4129_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4129 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4129_prove

theorem c30_292_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L292 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) p) := h p (op p p) p
    have step1 : p = (op (op p p) p) := h p p p
    have step2 : (op (op (op p p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op (op p p) p) q) = (op p q) := congr (congrArg op (Eq.symm step1)) rfl
    have step4 : p = (op (op (op p p) p) q) := h p (op p p) q
    have step5 : (op (op p q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step3) (Eq.symm step4))) rfl
    have step6 : q = (op (op p q) p) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c30_292_prove

theorem c2_3591_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3591 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3591_prove

theorem c7_2497_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2497 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2497_prove

theorem c7_3591_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3591 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3591_prove
