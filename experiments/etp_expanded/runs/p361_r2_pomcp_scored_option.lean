import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L39 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y x)
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L373 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y z) w)
def L457 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op z (op z w))))
def L941 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op y z) (op w w)))
def L1207 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op w z)) x))
def L1729 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op (op y x) y))
def L2685 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) (op z y)) z)
def L2878 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op y y)) z) x)
def L3896 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y (op y z)) w)
def L4024 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op z x)) z)
def L4142 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op x z) y) y)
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

theorem c4024_941_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4024 A op → L941 A op) := by
  intro claim
  exact (by unfold L941; decide : ¬ L941 Bool m0) (claim Bool m0 (by unfold L4024; decide))
#print axioms c4024_941_disprove

theorem c4024_4142_prove : (∀ (A : Type) (op : A → A → A), L4024 A op → L4142 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op (op x (op x x)) x) := h x y x
  have step1 : (op x x) = (op (op x (op x x)) x) := h x x x
  have step2 : (op x z) = (op (op x (op x x)) x) := h x z x
  have step3 : (op x (op x x)) = (op x (op x z)) := congr (congrArg op rfl) (Eq.trans step1 (Eq.symm step2))
  have step4 : (op x (op x x)) = (op (op x (op x x)) x) := h x (op x x) x
  have step5 : (op x (op x (op x z))) = (op x (op x z)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.symm step3) step4) (Eq.symm step2))
  have step6 : (op (op x (op x x)) x) = (op (op x (op x (op x z))) x) := congr (congrArg op (Eq.trans step3 (Eq.symm step5))) rfl
  have step7 : (op (op x z) y) = (op (op x (op x (op x z))) x) := h (op x z) y x
  have step8 : (op (op (op x z) y) y) = (op (op x z) y) := congr (congrArg op (Eq.trans (Eq.trans step7 (Eq.symm step6)) (Eq.symm step2))) rfl
  exact (Eq.trans (Eq.trans (Eq.trans step0 step6) (Eq.symm step7)) (Eq.symm step8))
#print axioms c4024_4142_prove

theorem c4024_3896_prove : (∀ (A : Type) (op : A → A → A), L4024 A op → L3896 A op) := by
  intro A op h w x y z
  have step0 : (op x x) = (op (op w (op w x)) w) := h x x w
  have step1 : (op w x) = (op (op w (op w w)) w) := h w x w
  have step2 : (op w y) = (op (op w (op w w)) w) := h w y w
  have step3 : (op w (op w x)) = (op w (op w y)) := congr (congrArg op rfl) (Eq.trans step1 (Eq.symm step2))
  have step4 : (op (op w (op w x)) w) = (op (op w (op w y)) w) := congr (congrArg op step3) rfl
  have step5 : (op y (op y z)) = (op (op w (op w y)) w) := h y (op y z) w
  have step6 : (op y (op y z)) = (op (op y (op y y)) y) := h y (op y z) y
  have step7 : (op y y) = (op (op w (op w y)) w) := h y y w
  have step8 : (op y z) = (op (op w (op w y)) w) := h y z w
  have step9 : (op y (op y y)) = (op y (op y z)) := congr (congrArg op rfl) (Eq.trans step7 (Eq.symm step8))
  have step10 : (op y (op y (op y z))) = (op y (op y z)) := congr (congrArg op rfl) (Eq.trans step5 (Eq.symm step8))
  have step11 : (op y (op y (op y (op y z)))) = (op y (op y z)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step10 step5) (Eq.symm step8))
  have step12 : (op (op y (op y y)) y) = (op (op y (op y (op y (op y z)))) y) := congr (congrArg op (Eq.trans step9 (Eq.symm step11))) rfl
  have step13 : (op (op y (op y z)) w) = (op (op y (op y (op y (op y z)))) y) := h (op y (op y z)) w y
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step4) (Eq.symm step5)) step6) step12) (Eq.symm step13))
#print axioms c4024_3896_prove

theorem c4024_373_prove : (∀ (A : Type) (op : A → A → A), L4024 A op → L373 A op) := by
  intro A op h w x y z
  have step0 : (op x x) = (op (op w (op w x)) w) := h x x w
  have step1 : (op w w) = (op (op w (op w w)) w) := h w w w
  have step2 : (op w x) = (op (op w (op w w)) w) := h w x w
  have step3 : (op w (op w w)) = (op w (op w x)) := congr (congrArg op rfl) (Eq.trans step1 (Eq.symm step2))
  have step4 : (op w (op w w)) = (op (op w (op w w)) w) := h w (op w w) w
  have step5 : (op w y) = (op (op w (op w w)) w) := h w y w
  have step6 : (op w (op w y)) = (op w (op w x)) := congr (congrArg op rfl) (Eq.trans step5 (Eq.symm step2))
  have step7 : (op (op w (op w w)) w) = (op (op w (op w y)) w) := congr (congrArg op (Eq.trans step3 (Eq.symm step6))) rfl
  have step8 : (op y z) = (op (op w (op w y)) w) := h y z w
  have step9 : (op (op w (op w x)) w) = (op (op y z) w) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.symm step3) step4) step7) (Eq.symm step8))) rfl
  exact (Eq.trans step0 step9)
#print axioms c4024_373_prove

theorem c39_4142_prove : (∀ (A : Type) (op : A → A → A), L39 A op → L4142 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (h v1 v0)) (h v1 v2))
  exact (derived1 x y (op (op x z) y))
#print axioms c39_4142_prove

theorem c4024_39_prove : (∀ (A : Type) (op : A → A → A), L4024 A op → L39 A op) := by
  intro A op h x y
  have step0 : (op x x) = (op (op x (op x x)) x) := h x x x
  have step1 : (op x y) = (op (op x (op x x)) x) := h x y x
  have step2 : (op x (op x y)) = (op x (op x x)) := congr (congrArg op rfl) (Eq.trans step1 (Eq.symm step0))
  have step3 : (op (op x (op x y)) x) = (op (op x (op x x)) x) := congr (congrArg op step2) rfl
  have step4 : (op y x) = (op (op x (op x y)) x) := h y x x
  exact (Eq.trans (Eq.trans step0 (Eq.symm step3)) (Eq.symm step4))
#print axioms c4024_39_prove

theorem c4024_41_prove : (∀ (A : Type) (op : A → A → A), L4024 A op → L41 A op) := by
  intro A op h x y z
  have step0 : (op x x) = (op (op x (op x x)) x) := h x x x
  have step1 : (op x y) = (op (op x (op x x)) x) := h x y x
  have step2 : (op x (op x y)) = (op x (op x x)) := congr (congrArg op rfl) (Eq.trans step1 (Eq.symm step0))
  have step3 : (op (op x (op x y)) x) = (op (op x (op x x)) x) := congr (congrArg op step2) rfl
  have step4 : (op y z) = (op (op x (op x y)) x) := h y z x
  exact (Eq.trans (Eq.trans step0 (Eq.symm step3)) (Eq.symm step4))
#print axioms c4024_41_prove

theorem c4024_1207_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4024 A op → L1207 A op) := by
  intro claim
  exact (by unfold L1207; decide : ¬ L1207 Bool m0) (claim Bool m0 (by unfold L4024; decide))
#print axioms c4024_1207_disprove

theorem c41_3896_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3896 A op) := by
  intro A op h w x y z
  exact (h x (op y (op y z)) w)
#print axioms c41_3896_prove

theorem c4024_2685_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4024 A op → L2685 A op) := by
  intro claim
  exact (by unfold L2685; decide : ¬ L2685 Bool m0) (claim Bool m0 (by unfold L4024; decide))
#print axioms c4024_2685_disprove

theorem c4024_2878_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4024 A op → L2878 A op) := by
  intro claim
  exact (by unfold L2878; decide : ¬ L2878 Bool m0) (claim Bool m0 (by unfold L4024; decide))
#print axioms c4024_2878_disprove

theorem c373_3896_prove : (∀ (A : Type) (op : A → A → A), L373 A op → L3896 A op) := by
  intro A op h w x y z
  exact (h w x y (op y z))
#print axioms c373_3896_prove

theorem c4024_1729_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4024 A op → L1729 A op) := by
  intro claim
  exact (by unfold L1729; decide : ¬ L1729 Bool m0) (claim Bool m0 (by unfold L4024; decide))
#print axioms c4024_1729_disprove

theorem c41_4142_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4142 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y (op (op x z) y) y)
#print axioms c41_4142_prove

theorem c4024_457_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4024 A op → L457 A op) := by
  intro claim
  exact (by unfold L457; decide : ¬ L457 Bool m0) (claim Bool m0 (by unfold L4024; decide))
#print axioms c4024_457_disprove
