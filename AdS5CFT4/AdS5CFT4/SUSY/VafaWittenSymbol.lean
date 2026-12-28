import AdS5CFT4.SUSY.VafaWittenScalarForms
/-! Genuine principal symbols of VW equation (3.1) in the
oriented orthonormal Euclidean chart. Per real adjoint component
all lower order brackets drop out of the principal part.
The four by four map is the usual ASD gauge+curvature symbol,
and its actual transpose is the C,B-divergence symbol after
the stated nonzero sqrt(2) rescaling. We compute composition
and gauge exactness without an assumed symbol eigenvalue. -/
noncomputable section
open scoped Matrix
namespace AdS5CFT4.SUSY.VafaWitten
open KapustinWitten
abbrev R4:=Ix→ℝ
abbrev R3:=Fin 3→ℝ
def norm2(x:R4):ℝ:=∑i:Ix,(x i)^2
def dot4(x a:R4):ℝ:=∑i:Ix,x i*a i
def wedgeSym(x a:R4):Two ℝ:=slots (fun i j=>x i*a j-x j*a i)
def twiceSD(x a:R4):Two ℝ:=wedgeSym x a+star2 (wedgeSym x a)
def asdSymbol(x a:R4):R4:=
 ![dot4 x a,twiceSD x a 0,twiceSD x a 1,twiceSD x a 2]
def actualMatSymbol(x:R4):Matrix Ix Ix ℝ:=
 !![x 0,x 1,x 2,x 3;-x 1,x 0,-x 3,x 2;-x 2,x 3,x 0,-x 1;-x 3,-x 2,x 1,x 0]
theorem asd_read(x a:R4):asdSymbol x a=(actualMatSymbol x).mulVec a:=by
 funext i;fin_cases i <;>
 simp [asdSymbol,dot4,twiceSD,wedgeSym,slots,row,col,star2,actualMatSymbol,
  Matrix.mulVec, dotProduct,Fin.sum_univ_four,Pi.add_apply] <;>ring
def firstSym(x:R4)(c:ℝ)(b:R3):R4:=
 fun j=>x j*c+Real.sqrt 2*∑i:Ix,x i*liftTwo (sdThree b) i j
def pack(c:ℝ)(b:R3):R4:=![c,Real.sqrt 2*b 0,Real.sqrt 2*b 1,Real.sqrt 2*b 2]
theorem first_read(x:R4)(c:ℝ)(b:R3):
 firstSym x c b=((actualMatSymbol x)ᵀ).mulVec (pack c b):=by
 funext i;fin_cases i <;>
 simp [firstSym,liftTwo,sdThree,row,col,actualMatSymbol,pack,
  Matrix.mulVec,dotProduct,Matrix.transpose_apply,Fin.sum_univ_four,Fin.sum_univ_succ] <;>ring
theorem actual_symbol_left(x:R4):
 (actualMatSymbol x)ᵀ*actualMatSymbol x=norm2 x • (1:Matrix Ix Ix ℝ):=by
 ext i j;fin_cases i <;>fin_cases j <;>
 simp [actualMatSymbol,norm2,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four,Matrix.one_apply] <;>ring
theorem actual_symbol_right(x:R4):
 actualMatSymbol x*(actualMatSymbol x)ᵀ=norm2 x • (1:Matrix Ix Ix ℝ):=by
 ext i j;fin_cases i <;>fin_cases j <;>
 simp [actualMatSymbol,norm2,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four,Matrix.one_apply] <;>ring
theorem norm2_pos{x:R4}(h:x≠0):0<norm2 x:=by
 have hnonneg:0≤norm2 x:=Finset.sum_nonneg fun i _=>sq_nonneg _
 by_contra! hn
 have H:norm2 x=0:=by linarith
 apply h
 funext i
 exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _=>sq_nonneg (x j)).mp H i (Finset.mem_univ i))
lemma actual_left_inverse(x a:R4):
 ((actualMatSymbol x)ᵀ).mulVec (asdSymbol x a)=norm2 x • a:=by
 rw [asd_read,Matrix.mulVec_mulVec,actual_symbol_left,Matrix.smul_mulVec,Matrix.one_mulVec]
lemma actual_right_inverse(x a:R4):
 asdSymbol x (((actualMatSymbol x)ᵀ).mulVec a)=norm2 x • a:=by
 rw [asd_read,Matrix.mulVec_mulVec,actual_symbol_right,Matrix.smul_mulVec,Matrix.one_mulVec]
theorem first_zero_iff{x:R4}(h:x≠0)(c:ℝ)(b:R3):
 firstSym x c b=0↔c=0∧b=0:=by
 constructor
 · intro E
   rw [first_read] at E
   have v:=actual_right_inverse x (pack c b)
   rw [E,asd_read,Matrix.mulVec_zero] at v
   have z:pack c b=0:=(smul_eq_zero.mp v.symm).resolve_left (norm2_pos h).ne'
   have C:=congrFun z 0
   have Q:Real.sqrt 2≠0:=by positivity
   refine ⟨C,?_⟩
   funext i
   fin_cases i
   · exact (mul_eq_zero.mp (congrFun z 1)).resolve_left Q
   · exact (mul_eq_zero.mp (congrFun z 2)).resolve_left Q
   · exact (mul_eq_zero.mp (congrFun z 3)).resolve_left Q
 · rintro ⟨rfl,rfl⟩
   rw [first_read,show pack 0 0=0 by funext i;fin_cases i <;>simp [pack],Matrix.mulVec_zero]
theorem actual_gauge_kernel{x:R4}(h:x≠0)(a:R4):
 (∀i:Fin 3,twiceSD x a (Fin.castLE (by decide : 3≤6) i)=0)
 ↔∃t:ℝ,a=t • x:=by
 constructor
 · intro H
   have E:asdSymbol x a=![dot4 x a,0,0,0]:=by
    funext i;fin_cases i
    · rfl
    · exact H 0
    · exact H 1
    · exact H 2
   have K:=actual_left_inverse x a
   rw [E] at K
   have M:((actualMatSymbol x)ᵀ).mulVec (![dot4 x a,0,0,0]:R4)=dot4 x a • x:=by
    funext i;fin_cases i <;>simp [actualMatSymbol,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;>ring
   rw [M] at K
   refine ⟨dot4 x a/norm2 x,?_⟩
   funext i
   have e:=congrFun K i
   change dot4 x a*x i=norm2 x*a i at e
   change a i=(dot4 x a/norm2 x)*x i
   rw [div_mul_eq_mul_div]
   apply (eq_div_iff (norm2_pos h).ne').2
   rw [mul_comm]
   exact e.symm
 · rintro ⟨t,rfl⟩ i
   fin_cases i <;>
     simp [twiceSD,wedgeSym,slots,row,col,star2,Pi.smul_apply,smul_eq_mul,Pi.add_apply] <;>ring
#print axioms asd_read
#print axioms first_read
#print axioms actual_symbol_left
#print axioms first_zero_iff
#print axioms actual_gauge_kernel
end AdS5CFT4.SUSY.VafaWitten
