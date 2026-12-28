import AdS5CFT4.Protected.BKSRankTwoJointTower
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2)
open AdS5CFT4.SUSY.SU2TraceSpectrum
open AdS5CFT4.Perturbative.SU2Trace (fmono discr)
open scoped Classical BigOperators
local notation "A₀" => (X (0:Fin 3):InvPoly)
local notation "B₀" => (X (1:Fin 3):InvPoly)
local notation "C₀" => (X (2:Fin 3):InvPoly)
def rank2Source(p q:ℕ):InvPoly:=A₀^p*C₀^q
def rank2Marked(t a b:ℕ):InvPoly:=A₀^a*B₀^(2*t)*C₀^b
lemma rank2_source_degree(p q:ℕ):degreeOp (rank2Source p q)=((p+q:ℕ):InvPoly)*rank2Source p q:=by
 simpa [rank2Source,fmono,AdS5CFT4.Perturbative.SU2Trace.A,AdS5CFT4.Perturbative.SU2Trace.B,AdS5CFT4.Perturbative.SU2Trace.C] using degree_mono p 0 q
lemma rank2_source_physical(p q:ℕ):physicalOp (rank2Source p q)=8*(p:InvPoly)*(q:InvPoly)*invDiscr*rank2Source (p-1) (q-1):=by
 have E:rank2Source p q=fmono p 0 q:=by simp [rank2Source,fmono,AdS5CFT4.Perturbative.SU2Trace.A,AdS5CFT4.Perturbative.SU2Trace.B,AdS5CFT4.Perturbative.SU2Trace.C]
 rw [E,physicalOp,lower_mono]
 simp [rank2Source,invDiscr,fmono,discr,AdS5CFT4.Perturbative.SU2Trace.A,AdS5CFT4.Perturbative.SU2Trace.B,AdS5CFT4.Perturbative.SU2Trace.C] <;>ring
lemma rank2_physical_peel(F:InvPoly)(d:ℕ)(h:degreeOp F=(d:InvPoly)*F):physicalOp (invDiscr*F)=invDiscr*physicalOp F+(12+8*(d:InvPoly))*(invDiscr*F):=by
 change physicalOp (discr*F)=discr*physicalOp F+(12+8*(d:InvPoly))*(discr*F)
 unfold physicalOp
 rw [lower_discriminant_comm,h];ring
lemma rank2_physical_pow(F:InvPoly)(d:ℕ)(h:degreeOp F=(d:InvPoly)*F)(m:ℕ):physicalOp (invDiscr^m*F)=invDiscr^m*physicalOp F+4*(m:InvPoly)*(2*(d:InvPoly)+2*(m:InvPoly)+1)*(invDiscr^m*F):=by
 induction m with
 |zero=>simp
 |succ m ih=>
   have T:degreeOp (invDiscr^m*F)=((d+2*m:ℕ):InvPoly)*(invDiscr^m*F):=by
     change degreeOp (discr^m*F)=_
     rw [degree_discr_times m F d h];change _ = ((d+2*m:ℕ):InvPoly)*(discr^m*F);push_cast;ring
   rw [show invDiscr^(m+1)*F=invDiscr*(invDiscr^m*F) by rw [pow_succ'];simp [mul_assoc],rank2_physical_peel _ _ T,ih]
   simp only [pow_succ,Nat.cast_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
   ring
def rank2DivState(p q m:ℕ):InvPoly:=invDiscr^m*rank2Source (p-m) (q-m)
def rank2Energy(p q m:ℕ):ℂ:=8*(m:ℂ)*(2*(p+q:ℂ)-2*(m:ℂ)+1)
def rank2StepCoeff(p q m:ℕ):ℂ:=16*((p-m:ℕ):ℂ)*((q-m:ℕ):ℂ)
theorem actual_rank2_Newton_row(p q m:ℕ)(hm:m≤min p q):
 D2 0 1 (invPull 2 (rank2DivState p q m))=C (rank2Energy p q m)*invPull 2 (rank2DivState p q m)+C (rank2StepCoeff p q m)*invPull 2 (rank2DivState p q (m+1)):=by
 have hp:m≤p:=hm.trans (min_le_left _ _)
 have hq:m≤q:=hm.trans (min_le_right _ _)
 rw [actual_rank2_coordinate_D2,inv_physicalOp_twice]
 unfold rank2DivState
 rw [rank2_physical_pow _ _ (rank2_source_degree (p-m) (q-m)),rank2_source_physical]
 simp only [map_mul,map_add,map_sub,map_natCast,map_ofNat,map_pow,rank2Energy,rank2StepCoeff,map_one,Nat.sub_sub,Nat.cast_add,Nat.cast_sub hp,Nat.cast_sub hq,pow_succ]
 ring
def rank2Newton(p q:ℕ):ℕ→Poly 2 2
 | 0 =>invPull 2 (rank2Source p q)
 | m+1 =>D2 0 1 (rank2Newton p q m)-C (rank2Energy p q m)*rank2Newton p q m
def rank2NewtonCoeff(p q m:ℕ):ℂ:=∏j∈range m,rank2StepCoeff p q j
lemma rank2NewtonCoeff_succ(p q m:ℕ):rank2NewtonCoeff p q (m+1)=rank2NewtonCoeff p q m*rank2StepCoeff p q m:=by simp [rank2NewtonCoeff,prod_range_succ]
lemma rank2_D2_scalar(c:ℂ)(F:Poly 2 2):D2 0 1 (C c*F)=C c*D2 0 1 F:=by
 rw [actual_BKS_D2_H,actual_BKS_D2_H]
 have T:=(AdS5CFT4.Perturbative.HolomorphicFterm.Hmap (F:=Fin 2) (ι:=Fin 2)).map_smul c F
 change AdS5CFT4.Perturbative.HolomorphicFterm.H (c•F)=c•AdS5CFT4.Perturbative.HolomorphicFterm.H F at T
 rw [MvPolynomial.smul_eq_C_mul,MvPolynomial.smul_eq_C_mul] at T
 rw [T];ring
theorem actual_rank2_Newton_state(p q m:ℕ)(hm:m≤min p q):rank2Newton p q m=C (rank2NewtonCoeff p q m)*invPull 2 (rank2DivState p q m):=by
 induction m with
 |zero=>simp [rank2Newton,rank2NewtonCoeff,rank2DivState]
 |succ m ih=>
   have h:m≤min p q:=by omega
   rw [rank2Newton,ih h,rank2_D2_scalar,actual_rank2_Newton_row p q m h,rank2NewtonCoeff_succ,map_mul]
   ring
#print axioms rank2_physical_pow
#print axioms actual_rank2_Newton_row
#print axioms actual_rank2_Newton_state
end AdS5CFT4.Protected.TwoLoopBPS
