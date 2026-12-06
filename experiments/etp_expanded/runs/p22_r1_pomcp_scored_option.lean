import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L71 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op z w)))
def L378 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x y) y)
def L989 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z z) (op w x)))
def L1061 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y (op z y)) z))
def L1421 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op (op z w) u) y))
def L1559 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op x (op y w)))
def L2013 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z w)) (op x u))
def L2325 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op x (op z w))) w)
def L3468 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op x (op (op y z) y))
def L4640 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) x) = (op (op y z) z)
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

theorem c2_1559_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1559 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1559_prove

theorem c2013_1061_prove : (∀ (A : Type) (op : A → A → A), L2013 A op → L1061 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 v4 v5 v6 : A, (op (op v0 (op v1 v2)) v3) = (op v4 (op v5 v6)) := fun v0 v1 v2 v3 v4 v5 v6 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 (op v1 v2)) hole)) (Eq.symm (h v0 v6 v3 v4 v5)))) (Eq.symm (h (op v3 v0) v2 (op v4 (op v5 v6)) v0 v1)))
  have derived4 : ∀ v0 v1 v2 v3 : A, v0 = (op v1 (op v2 v3)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v0 v0))) (derived3 v0 v0 v0 (op v0 v0) v1 v2 v3))
  exact (derived4 x x (op y (op z y)) z)
#print axioms c2013_1061_prove

theorem c2_1421_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1421 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1421_prove

theorem c2_378_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L378 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_378_prove

theorem c71_4640_prove : (∀ (A : Type) (op : A → A → A), L71 A op → L4640 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p p)))) := h (op p p) p p p
    have step1 : p = (op p (op p (op p p))) := h p p p p
    have step2 : (op p (op p (op p (op p p)))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op q (op p p)) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op p (op p p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step5 : (op q (op p (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step4 (Eq.symm step2)) (Eq.symm step0))
    have step6 : p = (op q (op p (op p p))) := h p p q p
    have step7 : (op p (op q (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step5)) (Eq.symm step6))
    have step8 : q = (op p (op q (op p p))) := h p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step7)) (Eq.symm step8))
  exact collapse _ _
#print axioms c71_4640_prove

theorem c7_1559_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1559 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1559_prove

theorem c2013_71_prove : (∀ (A : Type) (op : A → A → A), L2013 A op → L71 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v1 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v2))) (Eq.symm (h v0 v0 v0 v0 v0)))) (Eq.symm (h v2 v0 v1 (op v0 (op v0 v0)) v0)))
  exact (Eq.symm (derived1 y x (op z w)))
#print axioms c2013_71_prove

theorem c2013_4640_prove : (∀ (A : Type) (op : A → A → A), L2013 A op → L4640 A op) := fun A op h => c71_4640_prove A op (c2013_71_prove A op h)
#print axioms c2013_4640_prove

theorem c71_2325_prove : (∀ (A : Type) (op : A → A → A), L71 A op → L2325 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p p)))) := h (op p p) p p p
    have step1 : p = (op p (op p (op p p))) := h p p p p
    have step2 : (op p (op p (op p (op p p)))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op q (op p p)) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op p (op p p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step5 : (op q (op p (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step4 (Eq.symm step2)) (Eq.symm step0))
    have step6 : p = (op q (op p (op p p))) := h p p q p
    have step7 : (op p (op q (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step5)) (Eq.symm step6))
    have step8 : q = (op p (op q (op p p))) := h p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step7)) (Eq.symm step8))
  exact collapse _ _
#print axioms c71_2325_prove

theorem c2013_2325_prove : (∀ (A : Type) (op : A → A → A), L2013 A op → L2325 A op) := fun A op h => c71_2325_prove A op (c2013_71_prove A op h)
#print axioms c2013_2325_prove

theorem c71_3468_prove : (∀ (A : Type) (op : A → A → A), L71 A op → L3468 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p p)))) := h (op p p) p p p
    have step1 : p = (op p (op p (op p p))) := h p p p p
    have step2 : (op p (op p (op p (op p p)))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op q (op p p)) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op p (op p p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step5 : (op q (op p (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step4 (Eq.symm step2)) (Eq.symm step0))
    have step6 : p = (op q (op p (op p p))) := h p p q p
    have step7 : (op p (op q (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step5)) (Eq.symm step6))
    have step8 : q = (op p (op q (op p p))) := h p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step7)) (Eq.symm step8))
  exact collapse _ _
#print axioms c71_3468_prove

theorem c2013_3468_prove : (∀ (A : Type) (op : A → A → A), L2013 A op → L3468 A op) := fun A op h => c71_3468_prove A op (c2013_71_prove A op h)
#print axioms c2013_3468_prove

theorem c71_1421_prove : (∀ (A : Type) (op : A → A → A), L71 A op → L1421 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p p)))) := h (op p p) p p p
    have step1 : p = (op p (op p (op p p))) := h p p p p
    have step2 : (op p (op p (op p (op p p)))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op q (op p p)) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op p (op p p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step5 : (op q (op p (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step4 (Eq.symm step2)) (Eq.symm step0))
    have step6 : p = (op q (op p (op p p))) := h p p q p
    have step7 : (op p (op q (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step5)) (Eq.symm step6))
    have step8 : q = (op p (op q (op p p))) := h p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step7)) (Eq.symm step8))
  exact collapse _ _
#print axioms c71_1421_prove

theorem c2013_1421_prove : (∀ (A : Type) (op : A → A → A), L2013 A op → L1421 A op) := fun A op h => c71_1421_prove A op (c2013_71_prove A op h)
#print axioms c2013_1421_prove

theorem c71_378_prove : (∀ (A : Type) (op : A → A → A), L71 A op → L378 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p p)))) := h (op p p) p p p
    have step1 : p = (op p (op p (op p p))) := h p p p p
    have step2 : (op p (op p (op p (op p p)))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op q (op p p)) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op p (op p p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step5 : (op q (op p (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step4 (Eq.symm step2)) (Eq.symm step0))
    have step6 : p = (op q (op p (op p p))) := h p p q p
    have step7 : (op p (op q (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step5)) (Eq.symm step6))
    have step8 : q = (op p (op q (op p p))) := h p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step7)) (Eq.symm step8))
  exact collapse _ _
#print axioms c71_378_prove

theorem c2013_378_prove : (∀ (A : Type) (op : A → A → A), L2013 A op → L378 A op) := fun A op h => c71_378_prove A op (c2013_71_prove A op h)
#print axioms c2013_378_prove

theorem c71_1559_prove : (∀ (A : Type) (op : A → A → A), L71 A op → L1559 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p p)))) := h (op p p) p p p
    have step1 : p = (op p (op p (op p p))) := h p p p p
    have step2 : (op p (op p (op p (op p p)))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op q (op p p)) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op p (op p p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step5 : (op q (op p (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step4 (Eq.symm step2)) (Eq.symm step0))
    have step6 : p = (op q (op p (op p p))) := h p p q p
    have step7 : (op p (op q (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step5)) (Eq.symm step6))
    have step8 : q = (op p (op q (op p p))) := h p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step7)) (Eq.symm step8))
  exact collapse _ _
#print axioms c71_1559_prove

theorem c2013_1559_prove : (∀ (A : Type) (op : A → A → A), L2013 A op → L1559 A op) := fun A op h => c71_1559_prove A op (c2013_71_prove A op h)
#print axioms c2013_1559_prove

theorem c71_989_prove : (∀ (A : Type) (op : A → A → A), L71 A op → L989 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p p)))) := h (op p p) p p p
    have step1 : p = (op p (op p (op p p))) := h p p p p
    have step2 : (op p (op p (op p (op p p)))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op q (op p p)) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op p (op p p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step5 : (op q (op p (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step4 (Eq.symm step2)) (Eq.symm step0))
    have step6 : p = (op q (op p (op p p))) := h p p q p
    have step7 : (op p (op q (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step5)) (Eq.symm step6))
    have step8 : q = (op p (op q (op p p))) := h p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step7)) (Eq.symm step8))
  exact collapse _ _
#print axioms c71_989_prove

theorem c2013_989_prove : (∀ (A : Type) (op : A → A → A), L2013 A op → L989 A op) := fun A op h => c71_989_prove A op (c2013_71_prove A op h)
#print axioms c2013_989_prove
