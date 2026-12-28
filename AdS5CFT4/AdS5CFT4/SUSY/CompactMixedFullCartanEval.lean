import AdS5CFT4.SUSY.CompactMixedCartanEval
/-! Evaluate genuine finite-color polynomial/exterior creators on an
arbitrary diagonal scalar and all N independent odd diagonal modes.
The map annihilates every F-term creation output, before taking any
gauge-invariant quotient. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

abbrev FullCartanOdd(N:ℕ):=ExteriorAlgebra ℂ (Fin N→ℂ)
def diagScalar{N:ℕ}(d:Fin N→ℂ)(p:Color N):ℂ:=if p.1=p.2 then d p.1 else 0
def readFullDiag(N:ℕ):DerivativeFermion.Vec 1 N→ₗ[ℂ](Fin N→ℂ) where
  toFun u i:=u (mode (i,i))
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def fullCartanMark{N:ℕ}(d:Fin N→ℂ):Mix N→ₗ[ℂ]FullCartanOdd N:=
  (ExteriorAlgebra.map (readFullDiag N)).toLinearMap.comp (evalColor (diagScalar d))
def χfull{N:ℕ}(i:Fin N):FullCartanOdd N:=ExteriorAlgebra.ι ℂ (Pi.single i 1)

lemma full_mark_BC{N:ℕ}(d:Fin N→ℂ)(p:Color N)(v:Mix N):
    fullCartanMark d (BC p v)=diagScalar d p • fullCartanMark d v:=by
  unfold fullCartanMark
  rw [LinearMap.comp_apply,LinearMap.comp_apply,evalColor_BC,map_smul]
lemma full_diag_basis{N:ℕ}(i j:Fin N):
    readFullDiag N (DerivativeFermion.basis (mode (i,j)))=if i=j then Pi.single i 1 else 0:=by
  funext k
  by_cases E:i=j
  · subst j;simp [readFullDiag,DerivativeFermion.basis,mode,Pi.single_apply,Prod.mk.injEq]
  · simp [readFullDiag,DerivativeFermion.basis,mode,Pi.single_apply,Prod.mk.injEq,E]
    intro a b;exact E (a.symm.trans b)
lemma full_mark_FC{N:ℕ}(d:Fin N→ℂ)(i j:Fin N)(v:Mix N):
    fullCartanMark d (FC (i,j) v)=(if i=j then χfull i else 0)*fullCartanMark d v:=by
  unfold fullCartanMark
  rw [LinearMap.comp_apply,LinearMap.comp_apply,evalColor_FC]
  change ExteriorAlgebra.map (readFullDiag N) (DerivativeFermion.χ (mode (i,j))*_)=_
  rw [map_mul]
  simp only [DerivativeFermion.χ,ExteriorAlgebra.map_apply_ι,full_diag_basis]
  by_cases E:i=j <;>simp [E,χfull]
lemma full_mark_vac{N:ℕ}(d:Fin N→ℂ):fullCartanMark d (noZ 1)=1:=by
  unfold fullCartanMark noZ
  rw [LinearMap.comp_apply,Finsupp.lsingle_apply,evalColor_single,evalOcc_zero,one_smul]
  exact map_one (ExteriorAlgebra.map (readFullDiag N))

lemma full_mark_Bplus{N:ℕ}(d:Fin N→ℂ)(i j:Fin N)(v:Mix N):
    fullCartanMark d (Bplus i j v)=0:=by
  simp only [Bplus,LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply,map_sum,map_sub,
    full_mark_BC,full_mark_FC,mul_smul_comm]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hi:i=k <;>by_cases hj:k=j
  · subst k;subst j;exact sub_self _
  · subst k;simp [diagScalar,hj]
  · subst j;simp [diagScalar,hi]
  · simp [diagScalar,hi,hj]
lemma full_mark_Fplus{N:ℕ}(d:Fin N→ℂ)(i j:Fin N)(v:Mix N):
    fullCartanMark d (Fplus i j v)=0:=by
  simp only [Fplus,LinearMap.sum_apply,Module.End.mul_apply,map_sum,full_mark_FC]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hi:i=k
  · subst k
    by_cases hj:i=j
    · subst j;simp only [ite_true,←mul_assoc,χfull,ExteriorAlgebra.ι_sq_zero,zero_mul]
    · simp [hj]
  · simp [hi]
theorem actual_full_Cartan_annihilates{N:ℕ}(d:Fin N→ℂ){v:Mix N}(hv:v∈relationSpan N):
    fullCartanMark d v=0:=by
  induction hv using Submodule.span_induction with
  | mem x hx=>
    rcases hx with ⟨i,j,w,hx|hx⟩
    · subst x;exact full_mark_Bplus d i j w
    · subst x;exact full_mark_Fplus d i j w
  | zero=>simp
  | add x y hx hy ih jh=>rw [map_add,ih,jh,add_zero]
  | smul z x hx ih=>rw [map_smul,ih,smul_zero]

#print axioms full_mark_FC
#print axioms actual_full_Cartan_annihilates
end AdS5CFT4.SUSY.CompactMixed
