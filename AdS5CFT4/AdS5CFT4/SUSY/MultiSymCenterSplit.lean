import AdS5CFT4.SUSY.MultiSymPolynomial

/-! Actual invertible polynomial coordinate change separating
the U(N+1) trace center from N independent traceless relative
diagonal eigenvalue rows, for all three complex scalar flavors.
The Weyl action fixes the center and permutes the actual
dependent traceless last row along with the others. This is the
reduced diagonal ring, not nonlinear noncommuting factorization. -/
noncomputable section
open BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.MultiSym
abbrev CenterVar(N:ℕ):Type:=Fin 3⊕Var N
abbrev SplitPoly(N:ℕ):Type:=MvPolynomial (CenterVar N) ℂ

def center{N:ℕ}(j:Fin 3):Poly (N+1):=((N+1:ℂ)⁻¹) • ∑i:Fin (N+1),X (i,j)
def centerX{N:ℕ}(j:Fin 3):SplitPoly N:=X (.inl j)
def relativeX{N:ℕ}(i:Fin N)(j:Fin 3):SplitPoly N:=X (.inr (i,j))
def relativeAll{N:ℕ}(i:Fin (N+1))(j:Fin 3):SplitPoly N:=
 Fin.lastCases (-∑k:Fin N,relativeX k j) (fun k=>relativeX k j) i
def toSplit(N:ℕ):Poly (N+1)→ₐ[ℂ]SplitPoly N:=
 aeval (fun p=>centerX p.2+relativeAll p.1 p.2)
def fromSplit(N:ℕ):SplitPoly N→ₐ[ℂ]Poly (N+1):=
 aeval (Sum.elim center (fun p=>X (p.1.castSucc,p.2)-center p.2))
lemma relative_sum(N:ℕ)(j:Fin 3):(∑i:Fin (N+1),relativeAll i j)=0:=by
 rw [Fin.sum_univ_castSucc]
 simp [relativeAll]
lemma relative_last{N:ℕ}(j:Fin 3):relativeAll (Fin.last N) j= -∑i:Fin N,relativeX i j:=Fin.lastCases_last
lemma relative_cast{N:ℕ}(i:Fin N)(j:Fin 3):relativeAll i.castSucc j=relativeX i j:=Fin.lastCases_castSucc i
lemma image_to(N:ℕ)(i:Fin (N+1))(j:Fin 3):
 toSplit N (X (i,j))=centerX j+relativeAll i j:=aeval_X _ _
lemma image_from_center(N:ℕ)(j:Fin 3):fromSplit N (centerX j)=center j:=aeval_X _ _
lemma image_from_relative(N:ℕ)(i:Fin N)(j:Fin 3):
 fromSplit N (relativeX i j)=X (i.castSucc,j)-center j:=aeval_X _ _
lemma colors_nonzero(N:ℕ):(N+1:ℂ)≠0:=by
 exact_mod_cast Nat.succ_ne_zero N
lemma to_center(N:ℕ)(j:Fin 3):toSplit N (center j)=centerX j:=by
 unfold center
 rw [map_smul,map_sum]
 simp_rw [image_to]
 rw [Finset.sum_add_distrib,relative_sum,add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
 rw [←Nat.cast_smul_eq_nsmul ℂ,smul_smul]
 push_cast
 rw [inv_mul_cancel₀ (colors_nonzero N),one_smul]
lemma center_times(N:ℕ)(j:Fin 3):
 (N+1:ℂ) • (center j:Poly (N+1))=∑i:Fin (N+1),X (i,j):=by
 rw [center,smul_smul,mul_inv_cancel₀ (colors_nonzero N),one_smul]
lemma to_from_X(N:ℕ)(i:CenterVar N):toSplit N (fromSplit N (X i))=X i:=by
 rcases i with j|⟨k,j⟩
 · change toSplit N (fromSplit N (centerX j))=centerX j
   rw [image_from_center,to_center]
 · change toSplit N (fromSplit N (relativeX k j))=relativeX k j
   rw [image_from_relative,map_sub,image_to,relative_cast,to_center,add_comm,add_sub_cancel_right]
lemma from_to_X(N:ℕ)(i:Var (N+1)):fromSplit N (toSplit N (X i))=X i:=by
 rcases i with ⟨i,j⟩
 rw [image_to,map_add,image_from_center]
 refine Fin.lastCases ?_ (fun k=>?_) i
 · rw [relative_last,map_neg,map_sum]
   simp_rw [image_from_relative]
   rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℂ]
   have H:=center_times N j
   rw [Fin.sum_univ_castSucc] at H
   calc
    _=(N+1:ℂ) • center j-∑k:Fin N,X (k.castSucc,j):=by module
    _=_:=by rw [H];abel
 · rw [relative_cast,image_from_relative];abel

theorem actual_center_iso(N:ℕ):
 (toSplit N).comp (fromSplit N)=AlgHom.id ℂ (SplitPoly N) ∧
 (fromSplit N).comp (toSplit N)=AlgHom.id ℂ (Poly (N+1)):=by
 constructor
 · apply MvPolynomial.algHom_ext
   intro i
   exact to_from_X N i
 · apply MvPolynomial.algHom_ext
   intro i
   exact from_to_X N i

theorem weyl_fixes_center(N:ℕ)(σ:Equiv.Perm (Fin (N+1)))(j:Fin 3):
 rename (varPerm σ) (center (N:=N) j)=center j:=by
 unfold center
 rw [map_smul,map_sum]
 simp only [rename_X]
 change ((N+1:ℂ)⁻¹) • (∑i:Fin (N+1),X (σ.symm i,j))=_
 rw [Equiv.sum_comp σ.symm (fun i=>X (i,j))]

/-- Actual conjugated action on one relative coordinate involves
only the traceless relative rows; no trace-center variable. -/
theorem weyl_relative(N:ℕ)(σ:Equiv.Perm (Fin (N+1)))(i:Fin N)(j:Fin 3):
 toSplit N (rename (varPerm σ) (fromSplit N (relativeX i j)))=relativeAll (σ.symm i.castSucc) j:=by
 rw [image_from_relative,map_sub,rename_X,weyl_fixes_center,map_sub,to_center]
 change toSplit N (X (σ.symm i.castSucc,j))-centerX j=_
 rw [image_to,add_comm,add_sub_cancel_right]

#print axioms actual_center_iso
#print axioms weyl_fixes_center
#print axioms weyl_relative
end AdS5CFT4.SUSY.MultiSym
