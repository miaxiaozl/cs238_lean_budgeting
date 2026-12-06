import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L9 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x y))
def L30 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) z)
def L115 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op x x) y))
def L417 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x (op y (op x y))))
def L745 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op x y) y)))
def L1024 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op x (op x y)) z))
def L2699 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y x) (op x y)) x)
def L2921 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op x z)) x) z)
def L3228 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) w) x) y)
def L3866 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op x (op x y)) z)
def L4291 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x y)) = (op y (op x y))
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

theorem c30_1024_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L1024 A op) := by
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
#print axioms c30_1024_prove

theorem c2_4291_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4291 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4291_prove

theorem c30_2699_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L2699 A op) := by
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
#print axioms c30_2699_prove

theorem c2_2699_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2699 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2699_prove

theorem c2_2921_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2921 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2921_prove

theorem c9_417_prove : (∀ (A : Type) (op : A → A → A), L9 A op → L417 A op) := by
  intro A op h x y
  exact (h x (op y (op x y)))
#print axioms c9_417_prove

theorem c2_3228_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3228 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3228_prove

theorem c2_1024_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1024 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1024_prove

theorem c30_4291_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L4291 A op) := by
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
#print axioms c30_4291_prove

theorem c2_417_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L417 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_417_prove

theorem c30_417_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L417 A op) := by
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
#print axioms c30_417_prove

theorem c2_3866_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3866 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3866_prove

theorem c30_3228_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L3228 A op) := by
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
#print axioms c30_3228_prove

theorem c30_2921_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L2921 A op) := by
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
#print axioms c30_2921_prove

theorem c9_1024_prove : (∀ (A : Type) (op : A → A → A), L9 A op → L1024 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x (op hole z))) (Eq.symm (h x y)))) (Eq.symm (h x z)))))
#print axioms c9_1024_prove

theorem c2_745_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L745 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_745_prove

theorem c30_3866_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L3866 A op) := by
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
#print axioms c30_3866_prove

theorem c30_745_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L745 A op) := by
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
#print axioms c30_745_prove
