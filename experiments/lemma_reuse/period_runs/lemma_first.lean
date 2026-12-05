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

theorem period2to6 {A : Type} (op : A → A → A) : Law2 op → Law6 op :=
  by
  intro h x y
  unfold Law2 at h
  simp only [h]
#print axioms period2to6

theorem period3to6 {A : Type} (op : A → A → A) : Law3 op → Law6 op :=
  by
  intro h x y
  unfold Law3 at h
  simp only [h]
#print axioms period3to6

theorem period6to30 {A : Type} (op : A → A → A) : Law6 op → Law30 op :=
  by
  intro h x y
  unfold Law6 at h
  simp only [h]
#print axioms period6to30

theorem period2to30 {A : Type} (op : A → A → A) : Law2 op → Law30 op :=
  fun h => period6to30 op (period2to6 op h)
#print axioms period2to30

theorem period3to30 {A : Type} (op : A → A → A) : Law3 op → Law30 op :=
  fun h => period6to30 op (period3to6 op h)
#print axioms period3to30

theorem period6to42 {A : Type} (op : A → A → A) : Law6 op → Law42 op :=
  by
  intro h x y
  unfold Law6 at h
  simp only [h]
#print axioms period6to42

theorem period2to42 {A : Type} (op : A → A → A) : Law2 op → Law42 op :=
  fun h => period6to42 op (period2to6 op h)
#print axioms period2to42

theorem period3to42 {A : Type} (op : A → A → A) : Law3 op → Law42 op :=
  fun h => period6to42 op (period3to6 op h)
#print axioms period3to42

theorem period6to66 {A : Type} (op : A → A → A) : Law6 op → Law66 op :=
  by
  intro h x y
  unfold Law6 at h
  simp only [h]
#print axioms period6to66

theorem period2to66 {A : Type} (op : A → A → A) : Law2 op → Law66 op :=
  fun h => period6to66 op (period2to6 op h)
#print axioms period2to66

theorem period3to66 {A : Type} (op : A → A → A) : Law3 op → Law66 op :=
  fun h => period6to66 op (period3to6 op h)
#print axioms period3to66

theorem period6to78 {A : Type} (op : A → A → A) : Law6 op → Law78 op :=
  by
  intro h x y
  unfold Law6 at h
  simp only [h]
#print axioms period6to78

theorem period2to78 {A : Type} (op : A → A → A) : Law2 op → Law78 op :=
  fun h => period6to78 op (period2to6 op h)
#print axioms period2to78

theorem period3to78 {A : Type} (op : A → A → A) : Law3 op → Law78 op :=
  fun h => period6to78 op (period3to6 op h)
#print axioms period3to78

theorem period6to102 {A : Type} (op : A → A → A) : Law6 op → Law102 op :=
  by
  intro h x y
  unfold Law6 at h
  simp only [h]
#print axioms period6to102

theorem period2to102 {A : Type} (op : A → A → A) : Law2 op → Law102 op :=
  fun h => period6to102 op (period2to6 op h)
#print axioms period2to102

theorem period3to102 {A : Type} (op : A → A → A) : Law3 op → Law102 op :=
  fun h => period6to102 op (period3to6 op h)
#print axioms period3to102

theorem period6to114 {A : Type} (op : A → A → A) : Law6 op → Law114 op :=
  by
  intro h x y
  unfold Law6 at h
  simp only [h]
#print axioms period6to114

theorem period2to114 {A : Type} (op : A → A → A) : Law2 op → Law114 op :=
  fun h => period6to114 op (period2to6 op h)
#print axioms period2to114

theorem period3to114 {A : Type} (op : A → A → A) : Law3 op → Law114 op :=
  fun h => period6to114 op (period3to6 op h)
#print axioms period3to114
