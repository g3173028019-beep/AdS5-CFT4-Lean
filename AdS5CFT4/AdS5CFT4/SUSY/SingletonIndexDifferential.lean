import AdS5CFT4.SUSY.SingletonPhysicalGenerators
/-! Actual nilpotent selected free singleton Poincare Q and radial S,
in the algebraic Bargmann Fock. The physical C=0 submodule is
preserved; no assumption of the interacting cohomology. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset
set_option backward.isDefEq.respectTransparency false
def qOp:Op:=Q 1 0
def sOp:Op:=S 1 0
def hOp:Op:=bosNum (.inl 1)+fNum 0
theorem q_adjoint:Adj qOp sOp:=Q_adjoint 1 0
lemma fAnnih_sq(a:Fin 4):fAnnih a*fAnnih a=0:=by
 have H:(2:ℂ) • (fAnnih a*fAnnih a)=0:=by rw [two_smul,ferm_annih_anti]
 exact (smul_eq_zero.mp H).resolve_left (by norm_num)
lemma fCreate_sq(a:Fin 4):fCreate a*fCreate a=0:=by
 have H:(2:ℂ) • (fCreate a*fCreate a)=0:=by rw [two_smul,ferm_create_anti]
 exact (smul_eq_zero.mp H).resolve_left (by norm_num)
lemma commutingSquare{A:Type*}[Ring A](u v:A)(h:u*v=v*u):(u*v)*(u*v)=(u*u)*(v*v):=by
 calc _=u*(v*u)*v:=by noncomm_ring
      _=u*(u*v)*v:=by rw [h]
      _=_:=by noncomm_ring
theorem q_square:qOp*qOp=0:=by
 unfold qOp Q
 rw [commutingSquare (A:=Op) (bCreate (.inl 1)) (fAnnih 0) (bos_ferm_C_A _ _),fAnnih_sq,mul_zero]
theorem s_square:sOp*sOp=0:=by
 unfold sOp S
 rw [commutingSquare (A:=Op) (fCreate 0) (bAnnih (.inl 1)) (bos_ferm_A_C _ _).symm,fCreate_sq,zero_mul]
lemma actual_h_aux{A:Type*}[Ring A](a ac f fc:A)
 (ha:a*ac=ac*a+1)(hf:f*fc=1-fc*f)
 (C1:ac*f=f*ac)(C2:ac*fc=fc*ac)(A1:a*f=f*a)(A2:a*fc=fc*a):
 (ac*f)*(fc*a)+(fc*a)*(ac*f)=ac*a+fc*f:=by
 have H1:(ac*f)*(fc*a)=(ac*a)*(f*fc):=by
  calc _=ac*(f*(fc*a)):=by noncomm_ring
       _=ac*(f*(a*fc)):=by rw [A2]
       _=ac*((f*a)*fc):=by noncomm_ring
       _=ac*((a*f)*fc):=by rw [A1]
       _=_:=by noncomm_ring
 have H2:(fc*a)*(ac*f)=(a*ac)*(fc*f):=by
  calc _=(fc*a)*ac*f:=by noncomm_ring
       _=(a*fc)*ac*f:=by rw [A2]
       _=a*(fc*ac)*f:=by noncomm_ring
       _=a*(ac*fc)*f:=by rw [C2]
       _=_:=by noncomm_ring
 rw [H1,H2,ha,hf]
 noncomm_ring
theorem h_anticomm:qOp*sOp+sOp*qOp=hOp:=by
 unfold qOp sOp Q S hOp bosNum fNum
 refine actual_h_aux (A:=Op) (bAnnih (.inl 1)) (bCreate (.inl 1)) (fAnnih 0) (fCreate 0) ?_ ?_ ?_ ?_ ?_ ?_
 · have H:=bos_CCR (.inl (1:Fin 2)) (.inl 1)
   rw [if_pos rfl] at H
   rw [←H];abel
 · have H:=ferm_CAR 0 0
   rw [if_pos rfl] at H
   rw [←H];abel
 · exact bos_ferm_C_A _ _
 · exact bos_ferm_C_C _ _
 · exact bos_ferm_A_A _ _
 · exact bos_ferm_A_C _ _
theorem q_h_comm:qOp*hOp=hOp*qOp:=by
 rw [←h_anticomm]
 calc _=qOp*qOp*sOp+qOp*sOp*qOp:=by noncomm_ring
      _=qOp*sOp*qOp+(sOp*(qOp*qOp)):=by rw [q_square,zero_mul,mul_zero,zero_add,add_zero]
      _=_:=by noncomm_ring
theorem s_h_comm:sOp*hOp=hOp*sOp:=by
 rw [←h_anticomm]
 calc _=sOp*qOp*sOp+sOp*sOp*qOp:=by noncomm_ring
      _=qOp*(sOp*sOp)+sOp*qOp*sOp:=by rw [s_square,zero_mul,mul_zero,zero_add,add_zero]
      _=_:=by noncomm_ring
theorem q_preserves(v:Fock)(h:physical v):physical (qOp v):=by
 have E:qOp=E (aIdx 1) (cIdx 0):=(physical_generators 1 0 0).2.2.1.symm
 rw [E]
 exact E_preserves _ _ ⟨v,h⟩
theorem s_preserves(v:Fock)(h:physical v):physical (sOp v):=by
 have E:sOp=E (cIdx 0) (aIdx 1):=(physical_generators 1 0 0).2.2.2.1.symm
 rw [E]
 exact E_preserves _ _ ⟨v,h⟩
def hEig(t:Occupation):ℕ:=t.1 (.inl 1)+(if 0∈t.2 then 1 else 0)
theorem h_read(t:Occupation):hOp (basis t)=(hEig t:ℂ) • basis t:=by
 rcases t with ⟨m,s⟩
 unfold hOp hEig
 rw [LinearMap.add_apply,bosNum_read,fNum_read,←add_smul]
 by_cases H:0∈s <;>simp [H]
theorem hEig_zero(t:Occupation):hEig t=0 ↔ t.1 (.inl 1)=0 ∧ 0∉t.2:=by
 unfold hEig
 by_cases H:0∈t.2 <;>simp [H]
#print axioms q_adjoint
#print axioms q_square
#print axioms s_square
#print axioms h_anticomm
#print axioms q_h_comm
#print axioms s_h_comm
#print axioms q_preserves
#print axioms s_preserves
#print axioms h_read
end AdS5CFT4.SUSY.Singleton.IndexDifferential
