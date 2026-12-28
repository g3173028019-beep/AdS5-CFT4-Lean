import AdS5CFT4.SUSY.SU2TwoLoopHermitianPair
import AdS5CFT4.SUSY.SU2TwoLoopSourceRead
/-! On all actual finite-color polynomials the literal BKS
two-loop holomorphic SU(2) generator is symmetric in
the measured free Bargmann inner product. This uses true
CCR adjoints and the six-leg color tensor, not a Euclidean
trace-label Gram. No finite-length cutoff is imposed. -/
noncomputable section
open Matrix Finset BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
open AdS5CFT4.Protected.Gaussian (inner)
open AdS5CFT4.Perturbative.BargmannTransport
theorem mono3_adj {α:Type*}[Fintype α](a b c d e f:α)(P Q:MvPolynomial α ℂ):
    inner (mono3 a b c d e f P) Q=inner P (mono3 d e f a b c Q):=by
  unfold mono3
  rw [actual_adjoint,actual_adjoint,actual_adjoint,pd_bra,pd_bra,pd_bra]
theorem U3_Hermitian {K N:ℕ}(a b c:Fin K)(P Q:Poly K N):
    inner (U3 a b c P) Q=inner P (U3 a b c Q):=by
  rw [U3_entries,U3_entries]
  simp_rw [inner_sum_left,inner_sum_right,bra_smul,ket_smul,color3_real,mono3_adj]
  rw [Finset.sum_comm]
  simp only [color3_sym]
theorem U2_Hermitian {K N:ℕ}(a b:Fin K)(P Q:Poly K N):
    inner (U2 a b P) Q=inner P (U2 a b Q):=by
  rw [U2_entries,U2_entries]
  simp_rw [inner_sum_left,inner_sum_right,bra_smul,ket_smul,color2_real,mono_adjoint]
  rw [Finset.sum_comm]
  simp only [color2_sym]
theorem D4_Hermitian {N:ℕ}(P Q:Poly 2 N):
    inner (D4 P) Q=inner P (D4 Q):=by
  unfold D4
  simp only [Q4_read,D2]
  have E(F:Poly 2 N):-2*U3 0 1 1 F-2*U3 0 1 0 F+
      (-(2:Poly 2 N)*(N:Poly 2 N))*(-2*U2 0 1 F)=
      (-2:ℂ) • U3 0 1 1 F+(-2:ℂ) • U3 0 1 0 F+(4*(N:ℂ)) • U2 0 1 F:=by
    simp only [MvPolynomial.smul_eq_C_mul,map_natCast,map_mul,map_neg,map_ofNat,neg_neg]
    ring
  rw [E,E]
  simp only [AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,bra_smul,ket_smul,
    map_natCast,map_mul,map_neg,map_ofNat,neg_neg,U3_Hermitian,U2_Hermitian]
#print axioms mono3_adj
#print axioms U3_Hermitian
#print axioms U2_Hermitian
#print axioms D4_Hermitian
end AdS5CFT4.SUSY.SU2TwoLoop
