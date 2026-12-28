import AdS5CFT4.Protected.BKSRankTwoJointTower
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TraceSpectrum
open AdS5CFT4.Perturbative.SU2Trace (wABC evalRing no_trace_relation)
open scoped Classical BigOperators
def invMatEval(e:Coord 2 2→ℂ)(a:Fin 2):Mat 2 ℂ:=(S (N:=2) a).map (eval e)
lemma invMatEval_trace(e:Coord 2 2→ℂ)(a:Fin 2):trace (invMatEval e a)=0:=by rw [invMatEval,←AddMonoidHom.map_trace,S_trace (by decide),map_zero]
lemma invCoord_eval(e:Coord 2 2→ℂ)(r:Fin 3):eval e (invCoord 2 r)=evalRing (invMatEval e 0) (invMatEval e 1) (X r):=by
 fin_cases r <;> simp [invCoord,invMatEval,AdS5CFT4.Perturbative.SU2Trace.evalRing,AdS5CFT4.Perturbative.SU2Trace.a,AdS5CFT4.Perturbative.SU2Trace.b,AdS5CFT4.Perturbative.SU2Trace.c,pow_two,AddMonoidHom.map_trace]
theorem actual_inv_eval_general(e:Coord 2 2→ℂ)(F:InvPoly):eval e (invPull 2 F)=evalRing (invMatEval e 0) (invMatEval e 1) F:=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp [invPull_C,AdS5CFT4.Perturbative.SU2Trace.evalRing]
 | add f g hf hg=>simp only [map_add,hf,hg]
 | mul_X f r hf=>simp only [map_mul,hf,invPull_X,invCoord_eval]
def invRawPair(A B:Mat 2 ℂ):Coord 2 2→ℂ:=fun e=>if e.1=0 then A e.2.1 e.2.2 else B e.2.1 e.2.2
lemma invMatEval_raw0(A B:Mat 2 ℂ)(hA:trace A=0):invMatEval (invRawPair A B) 0=A:=by
 have H:eval (invRawPair A B) (trace (Z (N:=2) (0:Fin 2)))=0:=by simpa only [Matrix.trace,Matrix.diag,map_sum,Z,eval_X,invRawPair,if_pos rfl,if_true] using hA
 ext i j
 change eval (invRawPair A B) (S (N:=2) (0:Fin 2) i j)=A i j
 rw [S,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,map_mul,map_mul,H,mul_zero,zero_mul,sub_zero]
 simp [Z,invRawPair]
lemma invMatEval_raw1(A B:Mat 2 ℂ)(hB:trace B=0):invMatEval (invRawPair A B) 1=B:=by
 have H:eval (invRawPair A B) (trace (Z (N:=2) (1:Fin 2)))=0:=by simpa only [Matrix.trace,Matrix.diag,map_sum,Z,eval_X,invRawPair,if_neg (by decide:(1:Fin 2)≠0)] using hB
 ext i j
 change eval (invRawPair A B) (S (N:=2) (1:Fin 2) i j)=B i j
 rw [S,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,map_mul,map_mul,H,mul_zero,zero_mul,sub_zero]
 simp [Z,invRawPair]
theorem actual_invPull_injective:Function.Injective (invPull 2):=by
 intro F G E
 apply sub_eq_zero.mp
 apply no_trace_relation
 intro A B hA hB
 have T:=actual_inv_eval_general (invRawPair A B) (F-G)
 rw [invMatEval_raw0 A B hA,invMatEval_raw1 A B hB,map_sub,E,sub_self,map_zero] at T
 exact T.symm
theorem actual_rank2_physical_tower_independent(p q r:ℕ)(hr:r≤1):LinearIndependent ℂ (rank2Tower p q r):=by
 have H:LinearMap.ker (invPull 2).toLinearMap=⊥:=LinearMap.ker_eq_bot.mpr actual_invPull_injective
 exact (tower_independent p q r hr).map' (invPull 2).toLinearMap H
theorem actual_rank2_physical_tower_span(p q r:ℕ)(hr:r≤1)(F:InvPoly)(W:F.IsWeightedHomogeneous wABC (2*p+r,2*q+r)):
 ∃ c:Fin (min p q+1)→ℂ,invPull 2 F=∑i,c i•rank2Tower p q r i:=by
 have T:=actual_full_eigenbasis p q r hr
 have m:F∈Submodule.span ℂ (Set.range (towerFamily p q r)):=by rw [T.2.1];exact W
 obtain ⟨c,E⟩:=(Submodule.mem_span_range_iff_exists_fun ℂ).mp m
 refine ⟨c,?_⟩
 have H:=congrArg (invPull 2) E
 simpa only [map_sum,map_smul,rank2Tower] using H.symm
#print axioms actual_inv_eval_general
#print axioms actual_invPull_injective
#print axioms actual_rank2_physical_tower_independent
#print axioms actual_rank2_physical_tower_span
end AdS5CFT4.Protected.TwoLoopBPS
