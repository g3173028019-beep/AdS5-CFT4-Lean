import AdS5CFT4.SUSY.DerivativeFermionExterior
import Mathlib.Tactic.NoncommRing
/-! Actual length-changing Q²=0 at arbitrary finite adjoint
color and derivative cutoff. The triple convolution cancels by
formal power-series associativity over the literal noncommuting
exterior-valued matrices. Extend from the genuine letter products
to every exterior vector by linearity and Clifford left induction.
No planar approximation or assumed Q² axiom. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DerivativeFermion
def Qmat {K N:ℕ}(X:Mat K N):Mat K N:=fun i j=>Q K N (X i j)
lemma Qmat_dΦ_mul_left {K N a:ℕ}(h:a≤K)(i j:Fin N)(w:Fock K N):
 Q K N (Φ K N a i j*w)=dΦ K N a i j*w-Φ K N a i j*Q K N w:=by
 cases a with
 | zero=>simp [Φ,dΦ_zero]
 | succ n=>
   have H:n<K:=by omega
   rw [show Φ K N (n+1)=ψ K N n from rfl,ψ_read H]
   exact actual_Q_left (⟨n,H⟩,i,j) w
theorem Qmat_pair {K N a b:ℕ}(h:a≤K)(k:b≤K):
 Qmat (Φ K N a*Φ K N b)=dΦ K N a*Φ K N b-Φ K N a*dΦ K N b:=by
 apply Matrix.ext
 intro i j
 simp only [Qmat,Matrix.mul_apply,Matrix.sub_apply,map_sum,Qmat_dΦ_mul_left h,
   actual_Q_Φ k,Finset.sum_sub_distrib]
theorem Qmat_dΦ {K N m:ℕ}(h:m≤K):Qmat (dΦ K N m)=0:=by
 have E:Qmat (dΦ K N m)=(1/2:ℂ) • ∑p∈Finset.antidiagonal m,
   Qmat (Φ K N p.1*Φ K N p.2):=by
  apply Matrix.ext;intro i j
  simp [Qmat,dΦ,conv,Matrix.smul_apply,Matrix.sum_apply,map_smul,map_sum]
 rw [E]
 have P:(∑p∈Finset.antidiagonal m,Qmat (Φ K N p.1*Φ K N p.2))=
   ∑p∈Finset.antidiagonal m,(dΦ K N p.1*Φ K N p.2-Φ K N p.1*dΦ K N p.2):=by
  apply Finset.sum_congr rfl
  intro p hp
  have H:=Finset.mem_antidiagonal.mp hp
  exact Qmat_pair (by omega) (by omega)
 rw [P,Finset.sum_sub_distrib]
 have R:(∑p∈Finset.antidiagonal m,dΦ K N p.1*Φ K N p.2)=
  (1/2:ℂ) • conv (conv (Φ K N) (Φ K N)) (Φ K N) m:=by
  unfold dΦ conv
  conv_rhs => rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  exact smul_mul_assoc _ _ _
 have S:(∑p∈Finset.antidiagonal m,Φ K N p.1*dΦ K N p.2)=
  (1/2:ℂ) • conv (Φ K N) (conv (Φ K N) (Φ K N)) m:=by
  unfold dΦ conv
  conv_rhs => rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  exact mul_smul_comm _ _ _
 rw [R,S,conv_assoc,sub_self,smul_zero]
theorem Q_dgen {K N:ℕ}(p:Mode K N):Q K N (dgen p)=0:=by
 exact congrArg (fun A:Mat K N=>A p.2.1 p.2.2) (Qmat_dΦ (show p.1.val+1≤K by omega))

lemma two_letter_left {K N:ℕ}(p q:Mode K N)(w:Fock K N):
 Q K N ((χ p*χ q)*w)=Q K N (χ p*χ q)*w+(χ p*χ q)*Q K N w:=by
 rw [mul_assoc,actual_Q_left,actual_Q_left,actual_Q_left,actual_Q_letter]
 noncomm_ring
lemma Φ_pair_left {K N:ℕ}(a b:ℕ)(i j l:Fin N)(w:Fock K N):
 Q K N ((Φ K N a i j*Φ K N b j l)*w)=
  Q K N (Φ K N a i j*Φ K N b j l)*w+(Φ K N a i j*Φ K N b j l)*Q K N w:=by
 cases a with
 | zero=>simp [Φ]
 | succ a=>
   cases b with
   | zero=>simp [Φ]
   | succ b=>
     by_cases h:a<K <;>by_cases k:b<K <;>simp [Φ,ψ,h,k,two_letter_left]
theorem Q_dgen_left {K N:ℕ}(p:Mode K N)(w:Fock K N):
 Q K N (dgen p*w)=Q K N (dgen p)*w+dgen p*Q K N w:=by
 unfold dgen dΦ conv
 simp only [Matrix.smul_apply,Matrix.sum_apply,Matrix.mul_apply,
   smul_mul_assoc,Finset.sum_mul,map_smul,map_sum,Φ_pair_left,Finset.sum_add_distrib,smul_add]
lemma Q2_letter_left {K N:ℕ}(p:Mode K N)(w:Fock K N):
 Q K N (Q K N (χ p*w))=χ p*Q K N (Q K N w):=by
 rw [actual_Q_left,map_sub,Q_dgen_left,Q_dgen,zero_mul,zero_add,actual_Q_left]
 abel
lemma basis_span {K N:ℕ}(v:Vec K N):v=∑p:Mode K N,v p • basis p:=by
 funext q
 simp [basis,Pi.single_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,mul_ite,Finset.sum_ite_eq']
lemma Q2_iota_left {K N:ℕ}(v:Vec K N)(w:Fock K N):
 Q K N (Q K N (ExteriorAlgebra.ι ℂ v*w))=ExteriorAlgebra.ι ℂ v*Q K N (Q K N w):=by
 conv_lhs => rw [basis_span v]
 conv_rhs => rw [basis_span v]
 have E(p:Mode K N):ExteriorAlgebra.ι ℂ (basis p)=χ p:=rfl
 simp only [map_sum,map_smul,Finset.sum_mul,smul_mul_assoc,E,Q2_letter_left]
theorem actual_square_zero {K N:ℕ}(w:Fock K N):Q K N (Q K N w)=0:=by
 induction w using CliffordAlgebra.left_induction with
 | algebraMap r=>
    rw [Algebra.algebraMap_eq_smul_one,map_smul,Q_vac,smul_zero,map_zero]
 | add u v hu hv=>simp only [map_add,hu,hv,add_zero]
 | ι_mul w v hw=>
    change Q K N (Q K N (ExteriorAlgebra.ι ℂ v*w))=0
    rw [Q2_iota_left,hw,mul_zero]
theorem square_operator(K N:ℕ):Q K N*Q K N=0:=by
 ext w
 exact actual_square_zero w
#print axioms Qmat_pair
#print axioms Qmat_dΦ
#print axioms actual_square_zero
#print axioms square_operator
end AdS5CFT4.SUSY.DerivativeFermion
