import AdS5CFT4.Protected.BKSRankTwoTwoLoopDegree
import AdS5CFT4.SUSY.SU2TraceSpectrumComplete
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4)
open AdS5CFT4.SUSY.SU2TraceSpectrum
open AdS5CFT4.Perturbative.SU2Trace (wABC w_formula)
open scoped Classical BigOperators
lemma inv_weight_hom(F:InvPoly)(p q r:ℕ)(h:F.IsWeightedHomogeneous wABC (2*p+r,2*q+r)):F.IsHomogeneous (p+q+r):=by
 intro m hm
 have E:=h hm
 rw [w_formula] at E
 have A:=congrArg Prod.fst E
 have B:=congrArg Prod.snd E
 dsimp only at A B
 change Finsupp.weight (fun _:Fin 3=>1) m=p+q+r
 rw [←Finsupp.degree_eq_weight_one,Finsupp.degree_eq_sum,Fin.sum_univ_three]
 omega
lemma inv_physicalOp_twice(F:InvPoly):4*invDiscr*invLap F=2*physicalOp F:=by
 simp only [invDiscr,invLap,physicalOp,lowerOp,dA,dB,dC,AdS5CFT4.Perturbative.SU2Trace.discr,AdS5CFT4.Perturbative.SU2Trace.A,AdS5CFT4.Perturbative.SU2Trace.B,AdS5CFT4.Perturbative.SU2Trace.C]
 ring
def rank2Tower(p q r:ℕ)(i:Fin (min p q+1)):Poly 2 2:=invPull 2 (towerFamily p q r i)
theorem actual_rank2_tower_joint(p q r:ℕ)(hr:r≤1)(i:Fin (min p q+1)):
 D2 0 1 (rank2Tower p q r i)=C (2*levelValue (p+q+r) i)*rank2Tower p q r i ∧
 D4 (rank2Tower p q r i)=C (-4*(p+q+r:ℂ)*(2*levelValue (p+q+r) i))*rank2Tower p q r i:=by
 let F:=towerFamily p q r i
 have hi:i.val≤min p q:=by have:=i.isLt;omega
 have H:=actual_full_eigenbasis p q r hr
 have G:F.IsHomogeneous (p+q+r):=inv_weight_hom F p q r (tower_grade p q r i hi)
 have E:D2 0 1 (invPull 2 F)=C (2*levelValue (p+q+r) i)*invPull 2 F:=by
   rw [actual_rank2_coordinate_D2,inv_physicalOp_twice,H.2.2 i]
   simp only [map_mul,map_ofNat,invPull_C]
   ring
 refine ⟨E,?_⟩
 have J:=actual_rank2_joint_eig F (p+q+r) G (2*levelValue (p+q+r) i) E
 change D4 (invPull 2 F)=C (-4*(p+q+r:ℂ)*(2*levelValue (p+q+r) i))*invPull 2 F
 simpa only [Nat.cast_add] using J
#print axioms inv_weight_hom
#print axioms actual_rank2_tower_joint
end AdS5CFT4.Protected.TwoLoopBPS
