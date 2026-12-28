import AdS5CFT4.SUSY.BMNCohomologyDifferential
import Mathlib.Algebra.MvPolynomial.Eval
/-! A concrete nonexactness certificate in the full selected
SU(2) BMN polynomial complex, not just a closed operator. Evaluate
bosonic scalar coordinates on a commuting Cartan and probe the
single ψ_{1,2} exterior coefficient. Every exact expression is
annihilated, including f-dependent preimages. The off-diagonal
graviton-type φ^0·ψ₁ has unit readout, hence represents a nonzero
fermionic cohomology class at this finite rank. No claim about the
high-charge non-graviton O₀ or arbitrary quantum cohomology. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.BMNCohomology
def cartan(j:Label):ℂ:=if j=(0,2) then 1 else 0
def ev:R→+*ℂ:=MvPolynomial.eval cartan
def aug:E→ₐ[R]R:=ExteriorAlgebra.lift R ⟨0,by intro v;simp⟩
def dualProbe:Module.Dual R Odd:=LinearMap.proj (1,2)
def probe:E→ₗ[R]E:=CliffordAlgebra.contractLeft dualProbe
def read0(e:E):ℂ:=ev (aug e)
def read1(e:E):ℂ:=read0 (probe e)
lemma aug_ι(v:Odd):aug (ExteriorAlgebra.ι R v)=0:=by simp [aug]
lemma read0_smul(r:R)(e:E):read0 (r • e)=ev r*read0 e:=by
 simp [read0,smul_eq_mul]
lemma read0_add(e z:E):read0 (e+z)=read0 e+read0 z:=by simp [read0]
lemma read0_neg(e:E):read0 (-e)= -read0 e:=by simp [read0]
lemma read0_zero:read0 0=0:=by simp [read0]
lemma read0_wedge(v:Odd)(e:E):read0 (ExteriorAlgebra.ι R v*e)=0:=by
 rw [read0,map_mul,aug_ι,zero_mul,map_zero]
lemma ev_phi(m c:I):ev (phi m c)=cartan (m,c):=by simp [ev,phi]
lemma ev_qval(m c:I):ev (qval m c)=0:=by
 fin_cases m <;>fin_cases c <;>
 simp [qval,cross,eps,ev_phi,cartan,Fin.sum_univ_three]
lemma ev_cov(v:Odd):ev (qcov v)=0:=by
 change ev (∑j:Label,qval j.1 j.2*v j)=0
 simp [map_sum,map_mul,ev_qval]
theorem read0_Koszul(e:E):read0 (Koszul e)=0:=by
 induction e using CliffordAlgebra.left_induction with
 | algebraMap r=>rw [Koszul_coeff,read0_zero]
 | add e z he hz=>rw [map_add,read0_add,he,hz,add_zero]
 | ι_mul e v he=>
  change read0 (CliffordAlgebra.contractLeft qcov (ExteriorAlgebra.ι R v*e))=0
  rw [CliffordAlgebra.contractLeft_ι_mul,sub_eq_add_neg,read0_add,read0_neg,
   read0_smul,read0_wedge,ev_cov,zero_mul,neg_zero,add_zero]
lemma probe_wedge(c:I)(e:E):probe (wedge c e)=dualProbe (fvec c) • e-wedge c (probe e):=by
 exact CliffordAlgebra.contractLeft_ι_mul _ _ _
lemma ev_probe_fvec(c:I):ev (dualProbe (fvec c))=0:=by
 fin_cases c <;>simp [dualProbe,fvec,Fin.sum_univ_three,ev_phi,cartan,eps]
lemma read1_Koszul(e:E):read1 (Koszul e)=0:=by
 change read0 (CliffordAlgebra.contractLeft dualProbe (CliffordAlgebra.contractLeft qcov e))=0
 rw [CliffordAlgebra.contractLeft_comm,read0_neg]
 change -read0 (Koszul (probe e))=0
 rw [read0_Koszul,neg_zero]
lemma read1_wedge(c:I)(e:E):read1 (wedge c e)=0:=by
 rw [read1,probe_wedge,sub_eq_add_neg,read0_add,read0_neg,read0_smul,ev_probe_fvec,zero_mul]
 change 0+ -read0 (ExteriorAlgebra.ι R (fvec c)*probe e)=0
 rw [read0_wedge,neg_zero,add_zero]

def marker:A→+ℂ where
 toFun a:=read1 (a 0)
 map_zero':=by simp [read1,read0]
 map_add' a b:=by simp [read1,read0,Finsupp.add_apply,map_add]
lemma marker_smul(r:R)(a:A):marker (r • a)=ev r*marker a:=by
 change read0 (probe ((r • a) 0))=_
 rw [Finsupp.smul_apply,map_smul,read0_smul]
 rfl
lemma marker_single_K(m:Exp)(e:E):marker (Finsupp.single m (Koszul e))=0:=by
 by_cases h:m=0
 · subst m;change read1 ((Finsupp.single 0 (Koszul e)) 0)=0
   rw [Finsupp.single_eq_same,read1_Koszul]
 · change read1 ((Finsupp.single m (Koszul e)) 0)=0
   simp [Finsupp.single_eq_of_ne (Ne.symm h),read1,read0]
lemma marker_single_wedge(c:I)(m:Exp)(e:E):marker (Finsupp.single m (wedge c e))=0:=by
 by_cases h:m=0
 · subst m;change read1 ((Finsupp.single 0 (wedge c e)) 0)=0
   rw [Finsupp.single_eq_same,read1_wedge]
 · change read1 ((Finsupp.single m (wedge c e)) 0)=0
   simp [Finsupp.single_eq_of_ne (Ne.symm h),read1,read0]

/-- The witness annihilates every image vector of the full differential;
there is no restriction to a bounded fermion number or f-independent preimage. -/
theorem marker_exact(a:A):marker (Q a)=0:=by
 induction a using Finsupp.induction_linear with
 | zero=>simp
 | add a b ha hb=>rw [map_add,map_add,ha,hb,add_zero]
 | single m e=>
  rw [Q_single,map_add,marker_single_K,map_sum,zero_add]
  apply Finset.sum_eq_zero
  intro c hc
  rw [marker_smul,marker_single_wedge,mul_zero]

def v01:E:=∑c:I,phi 0 c • psi 1 c
def protected01:A:=Finsupp.single 0 v01
lemma v01_cycle:Koszul v01=0:=by
 unfold v01
 rw [map_sum]
 simp_rw [map_smul,Koszul_psi,Algebra.smul_def,←map_mul]
 rw [←map_sum]
 have H:(∑c:I,phi 0 c*qval 1 c)=0:=by
  norm_num [qval,cross,eps,Fin.sum_univ_three]
  ring
 rw [H,map_zero]
theorem protected01_closed:Q protected01=0:=by
 rw [protected01,Q_single,v01_cycle]
 simp
lemma probe_psi(m c:I):probe (psi m c)=algebraMap R E (if (m,c)=(1,2) then 1 else 0):=by
 rw [probe,psi,CliffordAlgebra.contractLeft_ι]
 simp [dualProbe,basis,Pi.single_apply,eq_comm]
theorem marker_protected01:marker protected01=1:=by
 change read0 (probe ((Finsupp.single 0 v01) 0))=1
 rw [Finsupp.single_eq_same,v01]
 rw [map_sum]
 simp_rw [map_smul,probe_psi]
 unfold read0
 simp only [map_sum,map_smul,AlgHom.commutes,smul_eq_mul,map_mul,ev_phi,cartan]
 norm_num [Fin.sum_univ_three]
/-- Nonzero Q-closed, but not Q-exact: a genuine selected finite-rank
BMN cohomology witness. -/
theorem protected01_not_exact:¬∃a:A,Q a=protected01:=by
 rintro ⟨a,h⟩
 have E:=marker_exact a
 rw [h,marker_protected01] at E
 norm_num at E

theorem physical_color_metric(i j:I):
 Matrix.trace (color i*color j)=if i=j then (-1/2:ℂ) else 0:=by
 fin_cases i <;>fin_cases j <;>
 norm_num [color,SchurKK.sig,pauli,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,
  Matrix.smul_apply,Complex.I_mul_I] <;>ring_nf <;>
  simp [show Complex.I^4=(Complex.I^2)^2 by ring,Complex.I_sq,div_eq_mul_inv]
#print axioms marker_exact
#print axioms protected01_closed
#print axioms protected01_not_exact
#print axioms physical_color_metric
end AdS5CFT4.SUSY.BMNCohomology
