import AdS5CFT4.SUSY.MWFierzComplete

/-! Actual positive Majorana-Weyl chiral Clifford Fierz tensor,
(CΓ^M)_(ab (CΓ_M)_c)d summed over M, in mostly-plus Lorentz
signature. The ten-dimensional contraction is computed from
the independent 4-spinor completeness certificates, then
the three pairings cancel symbolically. Source for the physical
identity: hep-th/0610159 §2 and arXiv:2205.09509 §5 (the
normalization of spinor symmetrization is immaterial for zero).
No full interacting fermion closure is claimed here. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWFierz
open IIBSpin SchurKK ClassicalSYM

def contract(a b c d:S16):ℂ:=∑i:I10,sig10 i*read i a b*read i c d
lemma scalar_A (w x y z t:ℂ):w*((-Complex.I)*(x*y))*((-Complex.I)*(z*t))= -(x*z)*(w*y*t):=by
 rw [show w*((-Complex.I)*(x*y))*((-Complex.I)*(z*t))=
    (Complex.I*Complex.I)*(x*z)*(w*y*t) by ring,Complex.I_mul_I,neg_one_mul]
lemma scalar_S (x y z t:ℂ):(-(x*y))*(-(z*t))=(y*t)*(x*z):=by ring
lemma contract_expanded(a b c d:S16):contract a b c d=
 -(JS a.1 b.1*JS c.1 d.1)*antisymGram JA a.2 b.2 c.2 d.2+
 (JA a.2 b.2*JA c.2 d.2)*antisymGram JS a.1 b.1 c.1 d.1:=by
 have L:(∑i:Fin 5,sig10 (.inl i)*read (.inl i) a b*read (.inl i) c d)=
    -(JS a.1 b.1*JS c.1 d.1)*(∑i:Fin 5,sig10 (.inl i)*(JA*ga i) a.2 b.2*(JA*ga i) c.2 d.2):=by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [readA,readA]
  exact scalar_A _ _ _ _ _
 have R:(∑i:Fin 5,sig10 (.inr i)*read (.inr i) a b*read (.inr i) c d)=
    (JA a.2 b.2*JA c.2 d.2)*(∑i:Fin 5,(JS*τ i) a.1 b.1*(JS*τ i) c.1 d.1):=by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [readS,readS,show sig10 (.inr i)=1 from rfl,one_mul]
  exact scalar_S _ _ _ _
 unfold contract
 rw [Fintype.sum_sum_type,L,R,completeA,completeS]

/-- Exact Fierz cancellation of the three pairings on the true
positive-Weyl block of CΓ. This is all 16^4 entries, derived
symbolically from two four-index completeness identities. -/
theorem actual_MW_Fierz(a b c d:S16):
 contract a b c d+contract a c b d+contract a d b c=0:=by
 rw [contract_expanded,contract_expanded,contract_expanded]
 unfold antisymGram
 rw [JA_skew c.2 b.2,JA_skew d.2 b.2,JA_skew d.2 c.2,
     JS_skew c.1 b.1,JS_skew d.1 b.1,JS_skew d.1 c.1]
 ring

/-- Raw component statement in precisely the earlier CΓ
convention used for the classical finite-color SYM variation. -/
theorem actual_component_Fierz(a b c d:S16):
 ∑i:I10,sig10 i*((chargeC*g10 i) (.inl a) (.inl b)*(chargeC*g10 i) (.inl c) (.inl d)+
  (chargeC*g10 i) (.inl a) (.inl c)*(chargeC*g10 i) (.inl b) (.inl d)+
  (chargeC*g10 i) (.inl a) (.inl d)*(chargeC*g10 i) (.inl b) (.inl c))=0:=by
 change (∑i:I10,sig10 i*(read i a b*read i c d+read i a c*read i b d+read i a d*read i b c))=0
 simp only [mul_add,Finset.sum_add_distrib,←mul_assoc]
 change contract a b c d+contract a c b d+contract a d b c=0
 exact actual_MW_Fierz a b c d
#print axioms contract_expanded
#print axioms actual_MW_Fierz
#print axioms actual_component_Fierz
end AdS5CFT4.SUSY.MWFierz
