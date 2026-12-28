import AdS5CFT4.Moduli.CoulombStaticScalarCharge
import Mathlib.LinearAlgebra.Vandermonde
noncomputable section
namespace AdS5CFT4.Moduli.OrientationTrace
open Matrix Finset StaticForce
open scoped BigOperators Matrix
abbrev M6:=Matrix (Fin 6) (Fin 6) ℝ

def moments {N:ℕ}(x:Positions N):M6:=fun I k=>∑a:Fin N,massSq (x a)^(k.val+1)*x a I
def orient {N:ℕ}(x:Positions N):ℝ:=(moments x).det

def radiusOp {N:ℕ}(X:Scalars N):Color N:=∑I:Fin 6,(X I)^2
theorem actual_trace {N:ℕ}(x:Positions N)(I k:Fin 6):
  (((radiusOp (diagonalScalars x))^(k.val+1)*diagonalScalars x I).trace).re=moments x I k:=by
  have E:radiusOp (diagonalScalars x)=diagonal (fun a:Fin N=>(massSq (x a):ℂ)):=by
    ext a b;by_cases h:a=b
    · subst b;simp [radiusOp,diagonalScalars,Matrix.diagonal_pow,Matrix.sum_apply,massSq,Complex.ofReal_sum,Complex.ofReal_pow]
    · simp [radiusOp,diagonalScalars,Matrix.diagonal_pow,Matrix.sum_apply,Matrix.diagonal_apply,h]
  rw [E,Matrix.diagonal_pow,diagonalScalars,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  simp [moments,←Complex.ofReal_mul,←Complex.ofReal_pow,←Complex.ofReal_sum]

def rotate {N:ℕ}(R:M6)(x:Positions N):Positions N:=fun a=>R *ᵥ x a
lemma orth_norm (R:M6)(h:Rᵀ*R=1)(v:RealSix):massSq (R *ᵥ v)=massSq v:=by
  have E(w:RealSix):w ⬝ᵥ w=massSq w:=by simp [dotProduct,massSq,pow_two]
  rw [←E,←E,←Matrix.dotProduct_transpose_mulVec R v (R *ᵥ v),Matrix.mulVec_mulVec,h,Matrix.one_mulVec]

theorem actual_rotation {N:ℕ}(R:M6)(h:Rᵀ*R=1)(x:Positions N):moments (rotate R x)=R*moments x:=by
  ext I k
  unfold moments rotate
  simp only [orth_norm R h,Matrix.mul_apply,Matrix.mulVec, dotProduct]
  calc
    _=∑a:Fin N,∑J:Fin 6,R I J*(massSq (x a)^(k.val+1)*x a J):=by
      apply sum_congr rfl;intro a _;rw [mul_sum];apply sum_congr rfl;intro J _;ring
    _=_:=by rw [sum_comm];simp only [←mul_sum];rfl

theorem rotation_orient {N:ℕ}(R:M6)(h:Rᵀ*R=1)(x:Positions N):orient (rotate R x)=R.det*orient x:=by
  rw [orient,actual_rotation R h,det_mul];rfl
lemma perm_orient {N:ℕ}(x:Positions N)(σ:Equiv.Perm (Fin N)):orient (fun a=>x (σ a))=orient x:=by
  unfold orient
  congr 1
  ext I k
  exact Equiv.sum_comp σ (fun a:Fin N=>massSq (x a)^(k.val+1)*x a I)

theorem same_labeled_W {N:ℕ}{g:ℝ}(gp:0<g)(R:M6)(h:Rᵀ*R=1)(x:Positions N)(a b:Fin N):
   physicalMass g (rotate R x) a b=physicalMass g x a b:=by
  have E:displacement (rotate R x) a b=R *ᵥ displacement x a b:=by
    ext I;simp [rotate,displacement,Matrix.mulVec,dotProduct,mul_sub,sum_sub_distrib]
  rw [physical_mass_exact gp,physical_mass_exact gp,E,orth_norm R h]

def reflSign(i:Fin 6):ℝ:=if i=0 then -1 else 1
def refl:M6:=diagonal reflSign
lemma refl_orth:reflᵀ*refl=1:=by
  unfold refl
  rw [diagonal_transpose,diagonal_mul_diagonal]
  ext i j;by_cases h:i=j
  · subst j;by_cases z:i=0 <;>simp [reflSign,z]
  · simp [Matrix.diagonal_apply,Matrix.one_apply,h]
lemma refl_det:refl.det= -1:=by norm_num [refl,reflSign,det_diagonal,Fin.prod_univ_succ]

def size(i:Fin 6):ℝ:=i.val+1
def tripleCoeff(j:Fin 3):ℝ:=![1,2,-3] j
def trip(p:Fin 6×Fin 3)(I:Fin 6):ℝ:=if p.1=I then size p.1*tripleCoeff p.2 else 0
def tripIndex:Fin 6×Fin 3≃Fin 18:=finProdFinEquiv
def exampleVac:Positions 18:=fun a=>trip (tripIndex.symm a)
lemma trip_norm(p:Fin 6×Fin 3):massSq (trip p)=(size p.1*tripleCoeff p.2)^2:=by
  simp [massSq,trip,Finset.sum_ite_eq',eq_comm]
lemma example_traceless(I:Fin 6):(∑a:Fin 18,exampleVac a I)=0:=by
  rw [←Equiv.sum_comp tripIndex (fun a:Fin 18=>exampleVac a I),Fintype.sum_prod_type]
  simp only [exampleVac,Equiv.symm_apply_apply]
  have E(i:Fin 6):(∑j:Fin 3,trip (i,j) I)=0:=by
    by_cases h:i=I <;>simp [trip,h,Fin.sum_univ_succ,tripleCoeff] <;>ring
  simp [E]

def columnWeight(k:Fin 6):ℝ:=∑j:Fin 3,(tripleCoeff j)^(2*(k.val+1)+1)
lemma columnWeight_ne(k:Fin 6):columnWeight k≠0:=by
  fin_cases k <;>norm_num [columnWeight,tripleCoeff,Fin.sum_univ_succ]
lemma size_pos(i:Fin 6):0<size i:=by unfold size;positivity
lemma moment_read(I k:Fin 6):moments exampleVac I k=size I^3*(size I^2)^k.val*columnWeight k:=by
  unfold moments
  rw [←Equiv.sum_comp tripIndex (fun a:Fin 18=>massSq (exampleVac a)^(k.val+1)*exampleVac a I),Fintype.sum_prod_type]
  simp only [exampleVac,Equiv.symm_apply_apply,trip_norm]
  have E(i:Fin 6):(∑j:Fin 3,((size (i,j).1*tripleCoeff (i,j).2)^2)^(k.val+1)*trip (i,j) I)=
       if i=I then size I^3*(size I^2)^k.val*columnWeight k else 0:=by
    by_cases h:i=I
    · subst i;rw [if_pos rfl]
      simp only [trip,if_pos rfl,Prod.fst,Prod.snd]
      calc
        _=∑j:Fin 3,size I^(2*(k.val+1)+1)*(tripleCoeff j)^(2*(k.val+1)+1):=by
          apply sum_congr rfl;intro j _
          simp only [ite_true]
          rw [←pow_mul, ←pow_succ, mul_pow]
        _=_:=by
          rw [←mul_sum]
          change size I^(2*(k.val+1)+1)*columnWeight k = _
          rw [show 2*(k.val+1)+1=2*k.val+3 by omega,pow_add,pow_mul]
          ring
    · simp [trip,h]
  simp_rw [E]
  simp

theorem oriented_example_nonzero:orient exampleVac≠0:=by
  have E:moments exampleVac=diagonal (fun i=>size i^3)*vandermonde (fun i:Fin 6=>size i^2)*diagonal columnWeight:=by
    ext I k;rw [moment_read,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.vandermonde_apply]
  have J:Function.Injective (fun i:Fin 6=>size i^2):=by
    intro i j h;fin_cases i <;>fin_cases j <;>norm_num [size] at h <;> rfl
  rw [orient,E,det_mul,det_mul,det_diagonal,det_diagonal]
  exact mul_ne_zero (mul_ne_zero (prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (size_pos i).ne'))
      (det_vandermonde_ne_zero_iff.mpr J)) (prod_ne_zero_iff.mpr (fun k _=>columnWeight_ne k))

theorem mirror_not_SO6_permutation:
   ¬∃ (R:M6)(σ:Equiv.Perm (Fin 18)),Rᵀ*R=1 ∧ R.det=1 ∧ rotate refl exampleVac=fun a=>rotate R exampleVac (σ a):=by
  rintro ⟨R,σ,h,d,E⟩
  have K:=congrArg orient E
  rw [rotation_orient refl refl_orth,refl_det,perm_orient,rotation_orient R h,d] at K
  exact oriented_example_nonzero (by linarith)
#print axioms actual_trace
#print axioms same_labeled_W
#print axioms oriented_example_nonzero
#print axioms mirror_not_SO6_permutation
end AdS5CFT4.Moduli.OrientationTrace
