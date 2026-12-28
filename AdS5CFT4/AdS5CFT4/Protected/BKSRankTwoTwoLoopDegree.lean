import AdS5CFT4.Protected.BKSRankTwoInvariantVertex
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4)
open scoped Classical BigOperators
lemma invLap_homogeneous(F:InvPoly)(d:ℕ)(h:F.IsHomogeneous d):(invLap F).IsHomogeneous (d-2):=by
 have A:(pderiv (0:Fin 3) (pderiv 2 F)).IsHomogeneous (d-1-1):=(h.pderiv (i:=2)).pderiv
 have B:(pderiv (1:Fin 3) (pderiv 1 F)).IsHomogeneous (d-1-1):=(h.pderiv (i:=1)).pderiv
 have A4:(4*pderiv (0:Fin 3) (pderiv 2 F)).IsHomogeneous (d-1-1):=by simpa only [map_ofNat] using A.C_mul (4:ℂ)
 simpa only [invLap,Nat.sub_sub] using A4.sub B
lemma inv_deg_zero_deriv(F:InvPoly)(h:F.IsHomogeneous 0)(r:Fin 3):pderiv r F=0:=by
 rw [←totalDegree_zero_iff_isHomogeneous,totalDegree_eq_zero_iff_eq_C] at h
 rw [h,pderiv_C]
lemma invLap_small(F:InvPoly)(d:ℕ)(h:F.IsHomogeneous d)(hd:d<2):invLap F=0:=by
 have t:d-1=0:=by omega
 have A:(pderiv (2:Fin 3) F).IsHomogeneous 0:=by simpa only [t] using h.pderiv (i:=2)
 have B:(pderiv (1:Fin 3) F).IsHomogeneous 0:=by simpa only [t] using h.pderiv (i:=1)
 rw [invLap,inv_deg_zero_deriv _ A,inv_deg_zero_deriv _ B,mul_zero,sub_zero]
lemma actual_inv_QEuler(F:InvPoly)(d:ℕ)(h:F.IsHomogeneous d):
 invCoord 2 0*invQd 2 F 0+invCoord 2 1*invQd 2 F 1+invCoord 2 2*invQd 2 F 2=((d-2:ℕ):Poly 2 2)*invQ 2 F:=by
 have H:=congrArg (invPull 2) (invLap_homogeneous F d h).sum_X_mul_pderiv
 simp only [Fin.sum_univ_three,map_add,map_mul,invPull_X,map_nsmul,nsmul_eq_mul,map_natCast] at H
 exact H
theorem actual_rank2_coordinate_D2(F:InvPoly):D2 0 1 (invPull 2 F)=invPull 2 (4*invDiscr*invLap F):=by
 rw [actual_rank2_D2,map_mul,map_mul,map_ofNat];rfl
theorem actual_rank2_twoLoop_degree(F:InvPoly)(d:ℕ)(h:F.IsHomogeneous d):D4 (invPull 2 F)= -4*(d:Poly 2 2)*D2 0 1 (invPull 2 F):=by
 rw [actual_rank2_D4,actual_rank2_D2]
 by_cases hd:2≤d
 · have E:=actual_inv_QEuler F d h
   have R:2*invQ 2 F+invCoord 2 0*invQd 2 F 0+invCoord 2 1*invQd 2 F 1+invCoord 2 2*invQd 2 F 2=(d:Poly 2 2)*invQ 2 F:=by
     calc
      _=2*invQ 2 F+(invCoord 2 0*invQd 2 F 0+invCoord 2 1*invQd 2 F 1+invCoord 2 2*invQd 2 F 2):=by ring
      _=2*invQ 2 F+((d-2:ℕ):Poly 2 2)*invQ 2 F:=by rw [E]
      _=(d:Poly 2 2)*invQ 2 F:=by
        have C:(2:Poly 2 2)+((d-2:ℕ):Poly 2 2)=(d:Poly 2 2):=by exact_mod_cast (show 2+(d-2)=d by omega)
        rw [←add_mul,C]
   rw [R];ring
 · have Z:=invLap_small F d h (by omega)
   simp [invQ,invQd,Z]
theorem actual_rank2_joint_eig(F:InvPoly)(d:ℕ)(h:F.IsHomogeneous d)(μ:ℂ)(E:D2 0 1 (invPull 2 F)=C μ*invPull 2 F):
 D4 (invPull 2 F)=C (-4*(d:ℂ)*μ)*invPull 2 F:=by
 rw [actual_rank2_twoLoop_degree F d h,E]
 simp only [map_mul,map_natCast,map_ofNat,map_neg]
 ring
#print axioms invLap_homogeneous
#print axioms actual_rank2_coordinate_D2
#print axioms actual_rank2_twoLoop_degree
#print axioms actual_rank2_joint_eig
end AdS5CFT4.Protected.TwoLoopBPS
