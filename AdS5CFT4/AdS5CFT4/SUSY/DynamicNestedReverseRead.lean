import AdS5CFT4.SUSY.DynamicNestedReversePair
/-! Reverse readout on arbitrary original scalar polynomial.
The exact Hermitian adjoint on this selected Fock source maps
the physical two-spin pair back to precisely the original
three-distinct-flavor cubic, not merely its projection. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.DynamicNested
open AdS5CFT4.Localization.MixedColor
open AdS5CFT4.Protected.KonishiN1
open AdS5CFT4.Protected.Gaussian (inner inner_coeff multiplicity)
open AdS5CFT4.Perturbative.BargmannTransport
open DerivativeFermion
set_option backward.isDefEq.respectTransparency false
lemma suBra_sym{N:ℕ}(p q:UnitIndex N):
 suBra N (pair p q)=suBra N (pair q p):=by
 simp only [suBra,LinearMap.sub_apply,LinearMap.smul_apply,rawBra_pair,centerBra_pair]
 have E:q=dual p↔p=dual q:=by constructor <;>intro h <;>rw [h,dual_involutive]
 simp [E,and_comm]
lemma spin_flip{N:ℕ}(U V W:M N):
 suBra N (traceLeft (Ψ N 1) (nOdd U V W (Ψ N 0)))=
  -suBra N (traceLeft (Ψ N 0) (nOdd U V W (Ψ N 1))):=by
 rw [pair_expand,pair_expand]
 simp only [map_sum,map_smul]
 have E(p q:UnitIndex N):χ (1,p)*χ (0,q)= -pair q p:=letter_swap _ _
 simp_rw [E,map_neg,suBra_sym,smul_neg,Finset.sum_neg_distrib]
 rfl
lemma spin_contract{N:ℕ}(p q r:UnitIndex N)(hN:0<N):
 (∑α:Fin 2,∑β:Fin 2,eps2 α β • suBra N (traceLeft (Ψ N α)
 (nOdd (unit (dual p)) (unit (dual q)) (unit (dual r)) (Ψ N β))))=
 (-(2*(N:ℂ))*coeff p q r) • (1:Ferm N):=by
 norm_num [Fin.sum_univ_two,eps2,spin_flip,actual_reverse_pair hN p q r]
 module
lemma read_word{N:ℕ}(p q r:UnitIndex N)(P:Poly N):
 inner (word p q r) P=readCoef 0 1 2 p q r P:=by
 unfold word readCoef
 rw [actual_adjoint,actual_adjoint,actual_adjoint]
 simp [inner_coeff,AdS5CFT4.Protected.Gaussian.multiplicity]
 rfl
lemma color_coeff_read{N:ℕ}(p q r:UnitIndex N):
 coeff p q r= (if p.2=q.1∧q.2=r.1∧r.2=p.1 then 1 else 0)-
 (if p.2=r.1∧r.2=q.1∧q.2=p.1 then 1 else 0):=by
 unfold coeff br
 rw [mul_sub,Matrix.trace_sub]
 have H(a b c:UnitIndex N):trace (unit a*(unit b*unit c))=
   if a.2=b.1∧b.2=c.1∧c.2=a.1 then 1 else 0:=by
  rw [←mul_assoc,trace_unit]
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  rcases c with ⟨u,v⟩
  simp only [unit,E,Matrix.single,Matrix.mul_apply]
  by_cases E:j=k <;>by_cases F:l=u<;>by_cases G:v=i<;>
    simp [E,F,G,Ne.symm,ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq',eq_comm]
  all_goals exact Ne.symm G
 rw [H,H]
set_option backward.isDefEq.respectTransparency true in
lemma triangle_read{N:ℕ}(f:UnitIndex N→UnitIndex N→UnitIndex N→ℂ):
 (∑p:UnitIndex N,∑q:UnitIndex N,∑r:UnitIndex N,
 if p.2=q.1∧q.2=r.1∧r.2=p.1 then f p q r else 0)=
 ∑i:Fin N,∑j:Fin N,∑k:Fin N,f (i,j) (j,k) (k,i):=by
 have H(p q:UnitIndex N):
  (∑r:UnitIndex N,if p.2=q.1∧q.2=r.1∧r.2=p.1 then f p q r else 0)=
    if p.2=q.1 then f p q (q.2,p.1) else 0:=by
  by_cases E:p.2=q.1
  · simp [E,Fintype.sum_prod_type,ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq']
  · simp [E]
 simp_rw [H]
 have H2(p:UnitIndex N):
  (∑q:UnitIndex N,if p.2=q.1 then f p q (q.2,p.1) else 0)=
   ∑k:Fin N,f p (p.2,k) (k,p.1):=by
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_ite_irrel,Finset.sum_ite_eq,Finset.sum_ite_eq']
 simp_rw [H2]
 rw [Fintype.sum_prod_type]
set_option backward.isDefEq.respectTransparency true in
lemma triangle_reverse{N:ℕ}(f:UnitIndex N→UnitIndex N→UnitIndex N→ℂ):
 (∑p:UnitIndex N,∑q:UnitIndex N,∑r:UnitIndex N,
 if p.2=r.1∧r.2=q.1∧q.2=p.1 then f p q r else 0)=
 ∑i:Fin N,∑j:Fin N,∑k:Fin N,f (i,j) (k,i) (j,k):=by
 calc
  _=∑p:UnitIndex N,∑r:UnitIndex N,∑q:UnitIndex N,
     if p.2=r.1∧r.2=q.1∧q.2=p.1 then f p q r else 0:=by
     apply Finset.sum_congr rfl;intro p _;rw [Finset.sum_comm]
  _=_:=triangle_read (fun p r q=>f p q r)
set_option backward.isDefEq.respectTransparency true in
theorem cubic_bra_read{N:ℕ}(P:Poly N):
 inner (cubic N) P=∑p:UnitIndex N,∑q:UnitIndex N,∑r:UnitIndex N,
  coeff p q r*readCoef 0 1 2 p q r P:=by
 rw [cubic,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,Ftrace,Rtrace,inner_sum_left,inner_sum_left]
 simp_rw [forward,reverse,read_word]
 conv_rhs=>
  simp only [color_coeff_read,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul]
  rw [triangle_read,triangle_reverse]
 simp only [Fintype.sum_prod_type]
#print axioms spin_contract
#print axioms cubic_bra_read
end AdS5CFT4.SUSY.DynamicNested
