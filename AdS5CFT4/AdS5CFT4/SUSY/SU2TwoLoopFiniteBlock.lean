import AdS5CFT4.SUSY.SU2TwoLoopDoubleSource
import AdS5CFT4.SUSY.SU2TwoLoopSpinBitDouble
import AdS5CFT4.SUSY.SU2TwoLoopWitness
/-! Full selected finite-color length-four, two-impurity
single and double trace block (remaining 3+1 or 2+1+1
traces vanish by actual tracelessness). The four original
physical polynomial inputs have the same two-loop action by
the independent spin-bit enumeration, including actual
nonplanar 1/N joining. The operator preserves every finite
rank trace relation, since all equalities are in the actual
MvPolynomial ring. No independent basis at small N. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
open AdS5CFT4.Perturbative.TwoLoopSpinBit (evalSum rawTerms)
set_option backward.isDefEq.respectTransparency false
theorem source_spinbit_C{N:ℕ}(hN:0<N):D4 (C4 N)=evalSum (readPhysical N) (N:Poly 2 N) (rawTerms wb dLinks):=by rw [D4_C,actual_spinbit_C hN]
theorem source_spinbit_E{N:ℕ}(hN:0<N):D4 (E4 N)=evalSum (readPhysical N) (N:Poly 2 N) (rawTerms wa dLinks):=by rw [D4_E,actual_spinbit_E hN]
lemma U2_add{K N:ℕ}(φ Z:Fin K)(F G:Poly K N):
 U2 φ Z (F+G)=U2 φ Z F+U2 φ Z G:=by
 simp only [U2,map_add,mul_add,Finset.sum_add_distrib]
lemma U3_add{K N:ℕ}(φ Z B:Fin K)(F G:Poly K N):
 U3 φ Z B (F+G)=U3 φ Z B F+U3 φ Z B G:=by
 simp only [U3,d3,map_add,mul_add,Finset.sum_add_distrib]
lemma U2_scale{K N:ℕ}(φ Z:Fin K)(a:ℂ)(F:Poly K N):
 U2 φ Z (a • F)=a • U2 φ Z F:=by
 simp only [U2,pd_smul,mul_smul_comm,←Finset.smul_sum]
lemma U3_scale{K N:ℕ}(φ Z B:Fin K)(a:ℂ)(F:Poly K N):
 U3 φ Z B (a • F)=a • U3 φ Z B F:=by
 simp only [U3,d3,pd_smul,mul_smul_comm,←Finset.smul_sum]
lemma D4_add{N:ℕ}(F G:Poly 2 N):D4 (F+G)=D4 F+D4 G:=by
 simp only [D4,Q4_read,D2,U2_add,U3_add,mul_add]
 ring
lemma D4_scale{N:ℕ}(a:ℂ)(F:Poly 2 N):D4 (a • F)=a • D4 F:=by
 simp only [D4,Q4_read,D2,U2_scale,U3_scale,mul_smul_comm,smul_sub,smul_add]
lemma D2_add{K N:ℕ}(φ Z:Fin K)(F G:Poly K N):D2 φ Z (F+G)=D2 φ Z F+D2 φ Z G:=by simp only [D2,U2_add,mul_add]
lemma D2_scale{K N:ℕ}(φ Z:Fin K)(a:ℂ)(F:Poly K N):D2 φ Z (a • F)=a • D2 φ Z F:=by simp only [D2,U2_scale,mul_smul_comm]
def block(N:ℕ)(a b c e:ℂ):Poly 2 N:=a • A4 N+b • B4 N+c • C4 N+e • E4 N
theorem D4_read{N:ℕ}(hN:0<N)(a b c e:ℂ):
 D4 (block N a b c e)=
 ((C a)*(-32)*(N:Poly 2 N)^2+(C b)*16*(N:Poly 2 N)^2+
  (C c)*64*(N:Poly 2 N)-(C e)*32*(N:Poly 2 N))*dif N:=by
 simp only [block,D4_add,D4_scale]
 simp only [D4_A hN,D4_B hN,D4_C,D4_E,MvPolynomial.smul_eq_C_mul]
 ring
theorem D2_read{N:ℕ}(hN:0<N)(a b c e:ℂ):
 D2 0 1 (block N a b c e)=
 ((C a)*8*(N:Poly 2 N)-(C b)*4*(N:Poly 2 N)-(C c)*16+(C e)*8)*dif N:=by
 simp only [block,D2_add,D2_scale]
 simp only [D2,U2_A,U2_B hN,U2_C,U2_E,MvPolynomial.smul_eq_C_mul]
 ring
theorem two_loop_multiple{N:ℕ}(hN:0<N)(a b c e:ℂ):
 D4 (block N a b c e)= -4*(N:Poly 2 N)*D2 0 1 (block N a b c e):=by
 rw [D4_read hN,D2_read hN]
 ring
theorem physical_kernel_same{N:ℕ}(hN:0<N)(a b c e:ℂ):
 D4 (block N a b c e)=0 ↔ D2 0 1 (block N a b c e)=0:=by
 rw [two_loop_multiple hN]
 have N0:(N:Poly 2 N)≠0:=by exact_mod_cast hN.ne'
 have E:(-4:Poly 2 N)*(N:Poly 2 N)≠0:=mul_ne_zero (by norm_num) N0
 simp only [mul_eq_zero,E,false_or]
theorem surviving_eigenstate{N:ℕ}(hN:2≤N):
 dif N≠0 ∧ D2 0 1 (dif N)=12*(N:Poly 2 N)*dif N ∧
 D4 (dif N)= -48*(N:Poly 2 N)^2*dif N:=
 ⟨actual_nonzero hN,physical_one_loop_eigen (by omega),physical_two_loop_eigen (by omega)⟩
#print axioms source_spinbit_C
#print axioms source_spinbit_E
#print axioms D4_read
#print axioms physical_kernel_same
#print axioms surviving_eigenstate
end AdS5CFT4.SUSY.SU2TwoLoop
