import AdS5CFT4.Protected.BKSRankTwoInvariantVertex
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4 trace_br_first)
open scoped Classical BigOperators
variable {N:ℕ}
def ncSeed : InvPoly:=(X (0:Fin 3))^2*X 2
def ncSource(N:ℕ):Poly 2 N:=invPull N ncSeed
def ncA(N:ℕ):Poly 2 N:=invCoord N 0
def ncSeedK(N:ℕ):Poly 2 N:=trace (invComm N*invComm N)
def ncSeedR(N:ℕ):Poly 2 N:=trace (invCubic N 0*invCubic N 0)
lemma ncSeed_lap:invLap ncSeed=8*X 0:=by simp [ncSeed,invLap,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply] <;>ring
lemma ncSeed_Q:invQ N ncSeed=8*ncA N:=by rw [invQ,ncSeed_lap,map_mul,map_ofNat,invPull_X];rfl
lemma ncSeed_Qd:invQd N ncSeed 0=8 ∧ invQd N ncSeed 1=0 ∧ invQd N ncSeed 2=0:=by
 constructor
 · rw [invQd,ncSeed_lap];simp [pderiv_mul,pderiv_X,Pi.single_apply, show (8:InvPoly)=C (8:ℂ) by exact (map_ofNat MvPolynomial.C 8).symm, show (MvPolynomial.C (8:ℂ):Poly 2 N)=(8:Poly 2 N) by exact map_ofNat MvPolynomial.C 8]
 constructor <;>rw [invQd,ncSeed_lap] <;>simp [pderiv_mul,pderiv_X,Pi.single_apply, show (8:InvPoly)=C (8:ℂ) by exact (map_ofNat MvPolynomial.C 8).symm, show (MvPolynomial.C (8:ℂ):Poly 2 N)=(8:Poly 2 N) by exact map_ofNat MvPolynomial.C 8]
lemma ncSeed_traceXY:trace (invCubic N 0*S 1)=ncSeedK N:=by
 unfold invCubic ncSeedK;rw [trace_br_first];rfl
lemma ncSeed_traceYX:trace (invCubic N 1*S 0)= -ncSeedK N:=by
 unfold invCubic ncSeedK;rw [trace_br_first]
 have T:br (S (N:=N) (1:Fin 2)) (S 0)= -invComm N:=by unfold invComm br;abel
 rw [T,Matrix.mul_neg,Matrix.trace_neg]
theorem actual_ncSeed_D2(hN:0<N):D2 0 1 (ncSource N)= -16*(ncA N*ncSeedK N):=by
 rw [ncSource,D2,actual_U2_lowRead,invQ_low hN,ncSeed_Q,mul_smul_comm,Matrix.trace_smul,smul_eq_mul]
 change -2*((8*ncA N)*ncSeedK N)=_;ring
theorem actual_ncSeed_D4(hN:0<N):D4 (ncSource N)=64*(N:Poly 2 N)*(ncA N*ncSeedK N)-32*ncSeedR N:=by
 rw [ncSource,actual_BKS_D4_gauss_direct _ (actual_inv_gauss ncSeed),actual_directMatrix_read,actual_directMatrix_read]
 change -2*(trace (invCubic N 0*directMatrix 0 1 0 (invPull N ncSeed))+trace (invCubic N 1*directMatrix 0 1 1 (invPull N ncSeed)))=_
 rw [actual_inv_directX hN,actual_inv_directY hN,ncSeed_Q,ncSeed_Qd.1,ncSeed_Qd.2.1,ncSeed_Qd.2.2]
 simp only [mul_zero,zero_smul,add_zero,zero_add,mul_add,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,ncSeed_traceXY,ncSeed_traceYX,ncSeedR]
 ring
#print axioms actual_ncSeed_D2
#print axioms actual_ncSeed_D4
end AdS5CFT4.Protected.TwoLoopBPS
