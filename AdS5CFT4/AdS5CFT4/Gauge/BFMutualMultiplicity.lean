import AdS5CFT4.Protected.S5SpectralHarmonicRank
/-! Real physical count of the 20′ scalar modes of the
SL(6)/SO(6) linearized sector. The upper-pair/diagonal coordinate
method is common mathematics (cf. SUSY.DefectSO5TensorDimension),
here for a real 6×6 symmetric traceless fluctuation. It agrees
with the independently measured complex degree-2 S⁵ harmonic
eigenspace rank; we do not count conjugate components twice. -/
noncomputable section
namespace AdS5CFT4.Gauge.BFMutual
open Matrix BigOperators
abbrev I6:=Fin 6
abbrev M:=Matrix I6 I6 ℝ
abbrev Up:={p:I6×I6 // p.1<p.2}
abbrev Coord:=Fin 5 ⊕ Up
def TracelessSym:Submodule ℝ M where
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
lemma sym_entry(X:TracelessSym)(i j:I6):X.val j i=X.val i j:=by
 have h:X.valᵀ=X.val:=X.property.1
 exact congr_fun (congr_fun h i) j
def diagRead(a:Coord→ℝ)(i:I6):ℝ:=
 if h : i.val < 5 then a (.inl ⟨i.val,h⟩) else -∑d:Fin 5,a (.inl d)
def pack(a:Coord→ℝ):M:=fun i j=>
 if h : i < j then a (.inr ⟨(i,j),h⟩) else if h : j < i then a (.inr ⟨(j,i),h⟩) else diagRead a i
lemma pack_fixed(a:Coord→ℝ):(pack a)ᵀ=pack a:=by
 ext i j
 change pack a j i=pack a i j
 rcases lt_trichotomy i j with h|h|h
 · simp [pack,h,not_lt_of_gt h]
 · subst j;rfl
 · simp [pack,h,not_lt_of_gt h]
lemma diag_cast(a:Coord→ℝ)(i:Fin 5):pack a i.castSucc i.castSucc=a (.inl i):=by
 simp [pack,diagRead,i.isLt]
lemma diag_last(a:Coord→ℝ):pack a 5 5= -∑d:Fin 5,a (.inl d):=by simp [pack,diagRead]
lemma pack_traceless(a:Coord→ℝ):(pack a).trace=0:=by
 rw [Matrix.trace,Fin.sum_univ_castSucc]
 change (∑ i:Fin 5,pack a i.castSucc i.castSucc)+pack a 5 5=0
 simp only [diag_cast]
 change (∑d:Fin 5,a (.inl d))+pack a 5 5=0
 rw [diag_last,add_neg_cancel]
def read(X:TracelessSym):Coord→ℝ
 | .inl d=>X.val d.castSucc d.castSucc
 | .inr p=>X.val p.val.1 p.val.2
lemma sym_last(X:TracelessSym):X.val 5 5= -∑d:Fin 5,X.val d.castSucc d.castSucc:=by
 have h:=X.property.2
 change (∑i:I6,X.val i i)=0 at h
 rw [Fin.sum_univ_castSucc] at h
 change (∑ i:Fin 5,X.val i.castSucc i.castSucc)+X.val 5 5=0 at h
 linear_combination h
def realCoords:TracelessSym ≃ₗ[ℝ] (Coord→ℝ) where
 toFun:=read
 invFun a:=⟨pack a,⟨pack_fixed a,pack_traceless a⟩⟩
 left_inv X:=by
  apply Subtype.ext
  ext i j
  change pack (read X) i j=X.val i j
  rcases lt_trichotomy i j with h|h|h
  · simp [pack,read,h]
  · subst j
    fin_cases i <;>simp [pack,diagRead,read,sym_last]
  · simp [pack,read,h,not_lt_of_gt h,sym_entry X i j]
 right_inv a:=by
  funext p
  cases p with
  | inl d=>exact diag_cast a d
  | inr p=>exact dif_pos p.property
 map_add' X Z:=by funext p;cases p <;>rfl
 map_smul' c X:=by funext p;cases p <;>rfl

theorem actual_real_multiplicity:Module.finrank ℝ TracelessSym=20:=by
 rw [realCoords.finrank_eq,Module.finrank_fintype_fun_eq_card]
 decide
theorem matching_angular_count:
    Module.finrank ℝ TracelessSym=Module.finrank ℂ (AdS5CFT4.Protected.S5Spectral.Harmonic 0):=by
  rw [actual_real_multiplicity]
  have E:=AdS5CFT4.Protected.S5Spectral.actual_harmonic_rank 0
  norm_num [Nat.choose] at E
  omega
#print axioms actual_real_multiplicity
#print axioms matching_angular_count
end AdS5CFT4.Gauge.BFMutual
