import AdS5CFT4.Protected.UpliftSphereProjection
/-! # Actual 14 real polarizations of a symmetric-traceless SO(5) block
The coordinates are the ten strict pairs and any four diagonal entries.
The last diagonal is fixed by the trace, and both triangles are reconstructed.
This parametrizes field perturbations, not just a count of representation labels. -/
noncomputable section
namespace AdS5CFT4.Protected.Uplift
open Matrix BigOperators
abbrev Five:=Fin 5
abbrev SymMat5:=Matrix Five Five ℝ
abbrev Pair5:={p:Five×Five // p.1<p.2}
abbrev PolarCoord:=Fin 4⊕Pair5
abbrev TracelessFive:={X:SymMat5 // X.IsSymm ∧ X.trace=0}
def diagFive (d:Fin 4→ℝ) (i:Five):ℝ:=Fin.lastCases (-(∑ j,d j)) d i
def tensorFive (c:PolarCoord→ℝ) (i j:Five):ℝ:=
  if hij : i < j then c (.inr ⟨(i,j),hij⟩)
  else if hji : j < i then c (.inr ⟨(j,i),hji⟩)
  else diagFive (fun k=>c (.inl k)) i
lemma tensor_diag (c:PolarCoord→ℝ) (i:Five):tensorFive c i i=diagFive (fun k=>c (.inl k)) i:=by
  simp [tensorFive]
lemma tensor_symm (c:PolarCoord→ℝ):(Matrix.of (tensorFive c)).IsSymm:=by
  ext i j;change tensorFive c j i=tensorFive c i j
  rcases lt_trichotomy i j with h|h|h
  · simp [tensorFive,h,not_lt_of_ge (le_of_lt h)]
  · rw [h]
  · simp [tensorFive,h,not_lt_of_ge (le_of_lt h)]
lemma tensor_trace (c:PolarCoord→ℝ):(Matrix.of (tensorFive c)).trace=0:=by
  change (∑ i,tensorFive c i i)=0;simp_rw [tensor_diag]
  rw [Fin.sum_univ_castSucc];simp only [diagFive,Fin.lastCases_last,Fin.lastCases_castSucc,add_neg_cancel]
def readCoord (X:SymMat5):PolarCoord→ℝ:=Sum.elim
  (fun k=>X k.castSucc k.castSucc) (fun p=>X p.1.1 p.1.2)
theorem traceFix {X:SymMat5} (h:X.trace=0):
    X (Fin.last 4) (Fin.last 4)= -∑ i:Fin 4,X i.castSucc i.castSucc:=by
  change (∑ i,X i i)=0 at h;rw [Fin.sum_univ_castSucc] at h;linarith
def transverseChart:TracelessFive ≃ (PolarCoord→ℝ) where
  toFun X:=readCoord X.1
  invFun c:=⟨Matrix.of (tensorFive c),tensor_symm c,tensor_trace c⟩
  left_inv X:=by
    apply Subtype.ext;ext i j
    change tensorFive (readCoord X.1) i j=X.1 i j
    rcases lt_trichotomy i j with h|h|h
    · simp [tensorFive,h,readCoord]
    · subst j;rw [tensor_diag]
      refine Fin.lastCases ?_ (fun k=>?_) i
      · simpa only [diagFive,Fin.lastCases_last,readCoord,Sum.elim_inl] using (traceFix X.2.2).symm
      · simp [diagFive,readCoord]
    · simpa [tensorFive,h,not_lt_of_ge (le_of_lt h),readCoord] using (X.2.1.apply i j)
  right_inv c:=by
    funext a;cases a with
    | inl k=>simp [readCoord,Matrix.of_apply,tensor_diag,diagFive]
    | inr p=>rcases p with ⟨⟨i,j⟩,h⟩;simp [readCoord,Matrix.of_apply,tensorFive,h]
theorem number_transverse:Fintype.card PolarCoord=14:=by decide
end AdS5CFT4.Protected.Uplift
#print axioms AdS5CFT4.Protected.Uplift.transverseChart
#print axioms AdS5CFT4.Protected.Uplift.number_transverse
