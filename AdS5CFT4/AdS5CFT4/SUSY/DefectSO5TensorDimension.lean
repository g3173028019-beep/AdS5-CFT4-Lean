import AdS5CFT4.SUSY.DefectSO5TensorProjectors
/-! Independent coordinates on the actual three SO(5) projection spaces.
An antisymmetric tensor has exactly one free coordinate for each strict
upper index pair, and a symmetric traceless one has these plus four
independent diagonal entries. No assumed SO(5) multiplicity formula. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DefectLine.SO5Tensor
abbrev I5:=Fin 5
abbrev Up:={p:I5×I5 // p.1<p.2}
def Antisym:Submodule ℂ V where
 carrier:={X | Xᵀ= -X}
 zero_mem':=by simp
 add_mem':=by
  intro X Z hx hz
  change Xᵀ= -X at hx
  change Zᵀ= -Z at hz
  change (X+Z)ᵀ= -(X+Z)
  simp [hx,hz,add_comm]
 smul_mem':=by
  intro c X h
  change Xᵀ= -X at h
  change (c • X)ᵀ= -(c • X)
  simp [h]
def TracelessSym:Submodule ℂ V where
 carrier:={X | Xᵀ=X ∧ X.trace=0}
 zero_mem':=by simp
 add_mem':=by
  intro X Z hx hz
  change Xᵀ=X ∧ X.trace=0 at hx
  change Zᵀ=Z ∧ Z.trace=0 at hz
  simp [hx.1,hx.2,hz.1,hz.2,Matrix.trace_add]
 smul_mem':=by
  intro c X h
  change Xᵀ=X ∧ X.trace=0 at h
  simp [h.1,h.2,Matrix.trace_smul]

lemma skew_entry(X:Antisym)(i j:I5):X.val j i= -X.val i j:=by
 have h:X.valᵀ= -X.val:=X.property
 exact congr_fun (congr_fun h i) j
lemma skew_diag(X:Antisym)(i:I5):X.val i i=0:=by
 have H:=skew_entry X i i
 linear_combination H/2
lemma sym_entry(X:TracelessSym)(i j:I5):X.val j i=X.val i j:=by
 have h:X.valᵀ=X.val:=X.property.1
 exact congr_fun (congr_fun h i) j

def antiPack(a:Up→ℂ):V:=fun i j=>
 if h : i < j then a ⟨(i,j),h⟩ else if h : j < i then -a ⟨(j,i),h⟩ else 0
lemma antiPack_fixed(a:Up→ℂ):(antiPack a)ᵀ= -antiPack a:=by
 ext i j
 change antiPack a j i= -antiPack a i j
 rcases lt_trichotomy i j with h|h|h
 · simp [antiPack,h,not_lt_of_gt h]
 · subst j;simp [antiPack]
 · simp [antiPack,h,not_lt_of_gt h]
def antiCoords:Antisym ≃ₗ[ℂ] (Up→ℂ) where
 toFun X p:=X.val p.val.1 p.val.2
 invFun a:=⟨antiPack a,antiPack_fixed a⟩
 left_inv X:=by
  apply Subtype.ext
  ext i j
  change antiPack (fun p=>X.val p.val.1 p.val.2) i j=X.val i j
  rcases lt_trichotomy i j with h|h|h
  · simp [antiPack,h]
  · subst j;simp [antiPack,skew_diag]
  · simp [antiPack,h,not_lt_of_gt h,skew_entry X i j]
 right_inv a:=by
  funext p
  exact dif_pos p.property
 map_add' X Z:=rfl
 map_smul' c X:=rfl

abbrev SymCoord:=Fin 4 ⊕ Up
def diagRead(a:SymCoord→ℂ)(i:I5):ℂ:=
 if h : i.val < 4 then a (.inl ⟨i.val,h⟩) else -∑d:Fin 4,a (.inl d)
def symPack(a:SymCoord→ℂ):V:=fun i j=>
 if h : i < j then a (.inr ⟨(i,j),h⟩) else if h : j < i then a (.inr ⟨(j,i),h⟩) else diagRead a i
lemma symPack_fixed(a:SymCoord→ℂ):(symPack a)ᵀ=symPack a:=by
 ext i j
 change symPack a j i=symPack a i j
 rcases lt_trichotomy i j with h|h|h
 · simp [symPack,h,not_lt_of_gt h]
 · subst j;rfl
 · simp [symPack,h,not_lt_of_gt h]
lemma diag_cast(a:SymCoord→ℂ)(i:Fin 4):symPack a i.castSucc i.castSucc=a (.inl i):=by
 simp [symPack,diagRead,i.isLt]
lemma diag_last(a:SymCoord→ℂ):symPack a 4 4= -∑d:Fin 4,a (.inl d):=by
 simp [symPack,diagRead]
lemma symPack_traceless(a:SymCoord→ℂ):(symPack a).trace=0:=by
 rw [Matrix.trace,Fin.sum_univ_castSucc]
 change (∑ i:Fin 4,symPack a i.castSucc i.castSucc)+symPack a 4 4=0
 simp only [diag_cast]
 change (∑d:Fin 4,a (.inl d))+symPack a 4 4=0
 rw [diag_last,add_neg_cancel]
def symRead(X:TracelessSym):SymCoord→ℂ
 | .inl d=>X.val d.castSucc d.castSucc
 | .inr p=>X.val p.val.1 p.val.2
lemma sym_last(X:TracelessSym):X.val 4 4= -∑d:Fin 4,X.val d.castSucc d.castSucc:=by
 have h:=X.property.2
 change (∑i:I5,X.val i i)=0 at h
 rw [Fin.sum_univ_castSucc] at h
 change (∑ i:Fin 4,X.val i.castSucc i.castSucc)+X.val 4 4=0 at h
 linear_combination h
def symCoords:TracelessSym ≃ₗ[ℂ] (SymCoord→ℂ) where
 toFun:=symRead
 invFun a:=⟨symPack a,⟨symPack_fixed a,symPack_traceless a⟩⟩
 left_inv X:=by
  apply Subtype.ext
  ext i j
  change symPack (symRead X) i j=X.val i j
  rcases lt_trichotomy i j with h|h|h
  · simp [symPack,symRead,h]
  · subst j
    fin_cases i <;> simp [symPack,diagRead,symRead,sym_last]
  · simp [symPack,symRead,h,not_lt_of_gt h,sym_entry X i j]
 right_inv a:=by
  funext p
  cases p with
  | inl d=>exact diag_cast a d
  | inr p=>exact dif_pos p.property
 map_add' X Z:=by funext p;cases p <;> rfl
 map_smul' c X:=by funext p;cases p <;> rfl

theorem anti_dimension:Module.finrank ℂ Antisym=10:=by
 rw [antiCoords.finrank_eq,Module.finrank_fintype_fun_eq_card]
 decide
theorem sym_dimension:Module.finrank ℂ TracelessSym=14:=by
 rw [symCoords.finrank_eq,Module.finrank_fintype_fun_eq_card]
 decide
/-- A nonzero SO(5) scalar is uniquely its trace coefficient. -/
theorem sing_unique(c d:ℂ):c • (1:V)=d • (1:V) ↔ c=d:=by
 constructor
 · intro h
   have H:=congr_fun (congr_fun h (0:I5)) (0:I5)
   simpa using H
 · rintro rfl;rfl

theorem anti_image(X:V):anti X∈Antisym:=anti_transpose X
theorem sym_image(X:V):sym X∈TracelessSym:=⟨sym_transpose X,trace_sym X⟩
theorem anti_full(X:Antisym):anti X.val=X.val:=by
 rw [anti,X.property];module
theorem sym_full(X:TracelessSym):sym X.val=X.val:=by
 rw [sym,X.property.1,show sing X.val=0 by simp [sing,X.property.2]]
 module
#print axioms anti_dimension
#print axioms sym_dimension
#print axioms sing_unique
#print axioms anti_full
#print axioms sym_full
end AdS5CFT4.SUSY.DefectLine.SO5Tensor
