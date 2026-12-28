import AdS5CFT4.Protected.BKSRankTwoRadialAdjoint
import AdS5CFT4.Protected.BKSRankTwoNewtonSource
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Finset MvPolynomial
open AdS5CFT4.SUSY.SU2TraceSpectrum (pow_euler)
open scoped Classical BigOperators
local notation "A₀" => (X (0:Fin 3):InvPoly)
local notation "B₀" => (X (1:Fin 3):InvPoly)
local notation "C₀" => (X (2:Fin 3):InvPoly)
def rank2RadCoeff(n:ℕ):ℕ:=2*(n+1)*(2*n+3)
def rank2EvenCoeff(n:ℕ):ℕ:=2*(n+1)*(2*n+1)
lemma rank2_src_dA(p q:ℕ):pderiv 0 (rank2Source p q)=(p:InvPoly)*rank2Source (p-1) q:=by simp [rank2Source,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply,mul_assoc] <;> ring
lemma rank2_src_dB(p q:ℕ):pderiv 1 (rank2Source p q)=0:=by simp [rank2Source,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply]
lemma rank2_src_dC(p q:ℕ):pderiv 2 (rank2Source p q)=(q:InvPoly)*rank2Source p (q-1):=by simp [rank2Source,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply,mul_comm,mul_assoc,mul_left_comm]
lemma rank2_src_EulerA(p q:ℕ):A₀*((p:InvPoly)*rank2Source (p-1) q)=(p:InvPoly)*rank2Source p q:=by
 unfold rank2Source
 have E:=pow_euler A₀ p
 linear_combination C₀^q*E
lemma rank2_src_EulerC(p q:ℕ):C₀*((q:InvPoly)*rank2Source p (q-1))=(q:InvPoly)*rank2Source p q:=by
 unfold rank2Source
 have E:=pow_euler C₀ q
 linear_combination A₀^p*E
theorem actual_rank2_radX_source(p q:ℕ):invRadLapX (rank2Source (p+1) q)=C (rank2RadCoeff p:ℂ)*rank2Source p q:=by
 have J:pderiv 0 (pderiv 0 (rank2Source (p+1) q))=((p+1:ℕ):InvPoly)*((p:InvPoly)*rank2Source (p-1) q):=by
   rw [rank2_src_dA,Nat.add_sub_cancel,pderiv_mul,(pderiv (0:Fin 3)).map_natCast,zero_mul,zero_add,rank2_src_dA]
 calc
  _=6*((p+1:ℕ):InvPoly)*rank2Source p q+4*((p+1:ℕ):InvPoly)*(A₀*((p:InvPoly)*rank2Source (p-1) q)):=by
   rw [invRadLapX,J,rank2_src_dA,Nat.add_sub_cancel,rank2_src_dB,map_zero,map_zero];ring
  _=_:=by rw [rank2_src_EulerA];rw [show C (rank2RadCoeff p:ℂ)=(rank2RadCoeff p:InvPoly) by exact map_natCast C _];simp only [rank2RadCoeff,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
theorem actual_rank2_radY_source(p q:ℕ):invRadLapY (rank2Source p (q+1))=C (rank2RadCoeff q:ℂ)*rank2Source p q:=by
 have J:pderiv 2 (pderiv 2 (rank2Source p (q+1)))=((q+1:ℕ):InvPoly)*((q:InvPoly)*rank2Source p (q-1)):=by
   rw [rank2_src_dC,Nat.add_sub_cancel,pderiv_mul,(pderiv (2:Fin 3)).map_natCast,zero_mul,zero_add,rank2_src_dC]
 calc
  _=6*((q+1:ℕ):InvPoly)*rank2Source p q+4*((q+1:ℕ):InvPoly)*(C₀*((q:InvPoly)*rank2Source p (q-1))):=by
   rw [invRadLapY,J,pderiv_comm (1:Fin 3) 2 (rank2Source p (q+1)),rank2_src_dC,Nat.add_sub_cancel,rank2_src_dB,map_zero,map_zero];ring
  _=_:=by rw [rank2_src_EulerC];rw [show C (rank2RadCoeff q:ℂ)=(rank2RadCoeff q:InvPoly) by exact map_natCast C _];simp only [rank2RadCoeff,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
lemma rank2_mixed_dB(m b:ℕ):pderiv 1 (B₀^m*C₀^b)=(m:InvPoly)*(B₀^(m-1)*C₀^b):=by simp [pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply,mul_assoc] <;> ring
lemma rank2_mixed_dA(m b:ℕ):pderiv 0 (B₀^m*C₀^b)=0:=by simp [pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply]
theorem actual_rank2_radX_mixed(n b:ℕ):invRadLapX (B₀^(2*(n+1))*C₀^b)=C (rank2EvenCoeff n:ℂ)*(B₀^(2*n)*C₀^(b+1)):=by
 unfold invRadLapX
 rw [pderiv_comm (0:Fin 3) 1 (B₀^(2*(n+1))*C₀^b),rank2_mixed_dA,map_zero,map_zero,rank2_mixed_dB,pderiv_mul,(pderiv (1:Fin 3)).map_natCast,zero_mul,zero_add,rank2_mixed_dB]
 rw [show 2*(n+1)-1=2*n+1 by omega,Nat.add_sub_cancel]
 rw [show C (rank2EvenCoeff n:ℂ)=(rank2EvenCoeff n:InvPoly) by exact map_natCast C _]
 simp only [rank2EvenCoeff,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,pow_succ]
 ring
lemma rank2_odd_fact_succ(n:ℕ):Nat.factorial (2*(n+1)+1) =rank2RadCoeff n*Nat.factorial (2*n+1):=by
 rw [show 2*(n+1)+1=2*n+1+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
 unfold rank2RadCoeff;ring
lemma rank2_even_fact_succ(n:ℕ):Nat.factorial (2*(n+1)) =rank2EvenCoeff n*Nat.factorial (2*n):=by
 rw [show 2*(n+1)=2*n+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
 unfold rank2EvenCoeff;ring
#print axioms actual_rank2_radX_source
#print axioms actual_rank2_radY_source
#print axioms actual_rank2_radX_mixed
end AdS5CFT4.Protected.TwoLoopBPS
