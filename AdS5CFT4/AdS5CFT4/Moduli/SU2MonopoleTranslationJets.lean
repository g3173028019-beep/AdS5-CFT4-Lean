import AdS5CFT4.Moduli.SU2MonopolePhaseTheta
/-! Translational collective tangent of one BPS monopole.
For a spatially translating static profile X(t), compensating
A_0=−u^j A_j gives F_{0i}=−u^j F_{ji},
D_0Φ=−u^j D_jΦ in the actual reduced jet sector.
The phase and translational directions are orthogonal
pointwise in the original finite-color kinetic and θ terms. -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole.Phase
open Real Matrix
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot cross)
open scoped BigOperators

def transE(u:Vec)(B:Fin 3→Vec)(i a:Fin 3):ℝ:=
    cross u (fun j=>B j a) i
def transScalar(u:Vec)(D:Fin 3→Vec):Vec:=fun a=> -dot u (fun i=>D i a)

def spaceF(B:Fin 3→Vec):Fin 3→Fin 3→Vec:=fun i j=>
    (!![(0:Vec),B 2,-B 1;-B 2,0,B 0;B 1,-B 0,0] :
      Matrix (Fin 3) (Fin 3) Vec) i j

theorem trans_actual_curvature(u:Vec)(B:Fin 3→Vec)(i a:Fin 3):
    transE u B i a= -(∑j:Fin 3,u j*spaceF B j i a):=by
  fin_cases i <;>norm_num [transE,cross,spaceF,Fin.sum_univ_three] <;>ring

theorem trans_actual_D0(u:Vec)(D:Fin 3→Vec)(a:Fin 3):
    transScalar u D a= -(∑j:Fin 3,u j*D j a):=by
  norm_num [transScalar,dot,Fin.sum_univ_three]

def combinedE(u:Vec)(s:ℝ)(D B:Fin 3→Vec)(i a:Fin 3):ℝ:=
    transE u B i a+s*D i a

theorem actual_combined_norm(u:Vec)(s:ℝ)(D:Fin 3→Vec):
    frob (combinedE u s D (fun i a=> -D i a))+
      D3BornInfeld.sq (transScalar u D)=(D3BornInfeld.sq u+s^2)*frob D:=by
  norm_num [combinedE,transE,transScalar,frob,D3BornInfeld.sq,dot,cross,Fin.sum_univ_three]
  ring

theorem actual_combined_theta(u:Vec)(s:ℝ)(D:Fin 3→Vec):
    (TorusCenter.wedgeTop (EBGrid (combinedE u s D (fun i a=> -D i a))
      (fun i a=> -D i a))).trace.re= -s*frob D:=by
  rw [actual_EB_wedge]
  norm_num [combinedE,transE,dot,cross,frob,Fin.sum_univ_three]
  ring

#print axioms trans_actual_curvature
#print axioms actual_combined_norm
#print axioms actual_combined_theta
end AdS5CFT4.Moduli.SU2Monopole.Phase
