import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def Law2 {A : Type} (op : A → A → A) := ∀ x y : A, (op x (op x y)) = y
def Law3 {A : Type} (op : A → A → A) := ∀ x y : A, (op x (op x (op x y))) = y
def Law6 {A : Type} (op : A → A → A) := ∀ x y : A, (op x (op x (op x (op x (op x (op x y)))))) = y
def Law30 {A : Type} (op : A → A → A) := ∀ x y : A, (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x y)))))))))))))))))))))))))))))) = y
def Law42 {A : Type} (op : A → A → A) := ∀ x y : A, (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x y)))))))))))))))))))))))))))))))))))))))))) = y
def Law66 {A : Type} (op : A → A → A) := ∀ x y : A, (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x y)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = y
def Law78 {A : Type} (op : A → A → A) := ∀ x y : A, (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x y)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = y
def Law102 {A : Type} (op : A → A → A) := ∀ x y : A, (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x y)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = y
def Law114 {A : Type} (op : A → A → A) := ∀ x y : A, (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x (op x y)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = y

theorem period3to30 {A : Type} (op : A → A → A) : Law3 op → Law30 op :=
  by
  intro h x y
  unfold Law3 at h
  simp only [h]
#print axioms period3to30

theorem period3to42 {A : Type} (op : A → A → A) : Law3 op → Law42 op :=
  by
  intro h x y
  unfold Law3 at h
  simp only [h]
#print axioms period3to42

theorem period2to30 {A : Type} (op : A → A → A) : Law2 op → Law30 op :=
  by
  intro h x y
  unfold Law2 at h
  simp only [h]
#print axioms period2to30

theorem period2to42 {A : Type} (op : A → A → A) : Law2 op → Law42 op :=
  by
  intro h x y
  unfold Law2 at h
  simp only [h]
#print axioms period2to42

theorem period3to66 {A : Type} (op : A → A → A) : Law3 op → Law66 op :=
  by
  intro h x y
  unfold Law3 at h
  simp only [h]
#print axioms period3to66

theorem period3to78 {A : Type} (op : A → A → A) : Law3 op → Law78 op :=
  by
  intro h x y
  unfold Law3 at h
  simp only [h]
#print axioms period3to78

theorem period2to66 {A : Type} (op : A → A → A) : Law2 op → Law66 op :=
  by
  intro h x y
  unfold Law2 at h
  simp only [h]
#print axioms period2to66

theorem period3to102 {A : Type} (op : A → A → A) : Law3 op → Law102 op :=
  by
  intro h x y
  unfold Law3 at h
  simp only [h]
#print axioms period3to102

theorem period3to114 {A : Type} (op : A → A → A) : Law3 op → Law114 op :=
  by
  intro h x y
  unfold Law3 at h
  simp only [h]
#print axioms period3to114

theorem period2to78 {A : Type} (op : A → A → A) : Law2 op → Law78 op :=
  by
  intro h x y
  unfold Law2 at h
  simp only [h]
#print axioms period2to78

theorem period2to102 {A : Type} (op : A → A → A) : Law2 op → Law102 op :=
  by
  intro h x y
  unfold Law2 at h
  simp only [h]
#print axioms period2to102

theorem period2to114 {A : Type} (op : A → A → A) : Law2 op → Law114 op :=
  by
  intro h x y
  unfold Law2 at h
  simp only [h]
#print axioms period2to114
