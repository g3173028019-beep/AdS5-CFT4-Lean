import AdS5CFT4.Gauge.GlobalGravitonTensorConnection
/-! Actual angular Riemann tensor of the global spherical frame
with the non-coordinate bracket term. The angular directional
derivatives of its connection coefficients vanish (all depend
only on r); this is the original R^p_{a c b} with Γ^p_{c k}Γ^k_{b a}
−Γ^p_{b k}Γ^k_{c a}−C^k_{c b}Γ^p_{k a}.
For M=0 the actual sectional curvature is −1/L², giving the
correct sign of the Einstein-shifted tidal term. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalGraviton
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global (roundConnection angular bracketCoeff)
open AdS4CFT3.OneLoop.Frame (eps)
open Finset
open scoped BigOperators

def kr(i j:Fin 3):ℝ:=if i=j then 1 else 0
def angRiemann(u f df:ℝ)(p a c b:Fin 3):ℝ:=
    sum5 (fun k=>C u f df (.x p) (.x c) k*C u f df k (.x b) (.x a)-
      C u f df (.x p) (.x b) k*C u f df k (.x c) (.x a)-
      bracketCoeff k (.x c) (.x b)*C u f df (.x p) k (.x a))

private theorem eps_curvature(p a c b:Fin 3):
    (∑k:Fin 3,(eps c k p*eps b a k-eps b k p*eps c a k-2*eps c b k*eps k a p))=
      kr p c*kr a b-kr p b*kr a c:=by
  fin_cases p <;>fin_cases a <;>fin_cases c <;>fin_cases b <;>
    norm_num [eps,kr,Fin.sum_univ_three]

theorem actual_angular_Riemann {u:ℝ}(hu:0<u)(f df:ℝ)(p a c b:Fin 3):
    angRiemann u f df p a c b=(1-f)*(kr p c*kr a b-kr p b*kr a c):=by
  unfold angRiemann sum5 C
  simp [symbols,angular,bracketCoeff,kr,ite_mul,mul_ite]
  have E:=eps_curvature p a c b
  unfold kr at E
  simp only [Finset.sum_sub_distrib] at E
  rw [E]
  clear E
  by_cases h1:p=c <;>by_cases h2:p=b <;>by_cases h3:a=b <;>by_cases h4:a=c <;>
    simp [h1,h2,h3,h4,eq_comm] <;>field_simp [hu.ne'] <;>ring
  all_goals split_ifs <;>simp <;>ring

theorem physical_angular_Riemann {L u:ℝ}(lp:0<L)(hu:0<u)(p a c b:Fin 3):
    sum5 (fun k=>roundConnection (AdS5CFT4.Moduli.Global.F L 0) u (.x p) (.x c) k*
      roundConnection (AdS5CFT4.Moduli.Global.F L 0) u k (.x b) (.x a)-
      roundConnection (AdS5CFT4.Moduli.Global.F L 0) u (.x p) (.x b) k*
      roundConnection (AdS5CFT4.Moduli.Global.F L 0) u k (.x c) (.x a)-
      bracketCoeff k (.x c) (.x b)*roundConnection (AdS5CFT4.Moduli.Global.F L 0) u (.x p) k (.x a))=
      -(u^2/L^2)*(kr p c*kr a b-kr p b*kr a c):=by
  simp_rw [actual_connection hu]
  change angRiemann u (AdS5CFT4.Moduli.Global.F L 0 u) (AdS5CFT4.Moduli.Global.FD L 0 u) p a c b=_
  rw [actual_angular_Riemann hu]
  unfold AdS5CFT4.Moduli.Global.F
  field_simp [hu.ne',lp.ne'];ring

/-- R_{ikjl} h^{kl} for the actual perturbation h_{ij}=r² H T,
where the two inverse angular metrics cancel the two r² powers. -/
def angularTidal(u f df H:ℝ)(T:Tensor)(i j:Fin 3):ℝ:=
    ∑k:Fin 3,∑l:Fin 3,u^2*angRiemann u f df i k j l*(H/u^2)*T k l

theorem actual_tidal {u:ℝ}(hu:0<u)(f df H:ℝ)(T:Tensor)(i j:Fin 3):
    angularTidal u f df H T i j=
      (1-f)*H*(kr i j*(∑k:Fin 3,T k k)-T j i):=by
  unfold angularTidal
  simp_rw [actual_angular_Riemann hu]
  have H1(k l:Fin 3):u^2*((1-f)*(kr i j*kr k l-kr i l*kr k j))*(H/u^2)*T k l=
       ((1-f)*H)*((kr i j*kr k l-kr i l*kr k j)*T k l):=by field_simp [hu.ne'] <;>ring
  simp_rw [H1,←Finset.mul_sum]
  congr 1
  have A(k:Fin 3):(∑l:Fin 3,(kr i j*kr k l)*T k l)=kr i j*T k k:=by
    simp_rw [mul_assoc,←Finset.mul_sum]
    simp [kr,ite_mul]
  have B(k:Fin 3):(∑l:Fin 3,(kr i l*kr k j)*T k l)=kr k j*T k i:=by
    calc
      _=∑l:Fin 3,kr k j*(kr i l*T k l):=by apply sum_congr rfl;intro l hl;ring
      _=_:=by rw [←Finset.mul_sum];simp [kr,ite_mul]
  simp_rw [sub_mul,Finset.sum_sub_distrib,A,B]
  rw [←Finset.mul_sum]
  simp [kr,ite_mul]

theorem masszero_tidal {L u:ℝ}(lp:0<L)(hu:0<u)(H:ℝ)(T:Tensor)
    (tr:∑k:Fin 3,T k k=0)(symm:∀i j,T i j=T j i)(i j:Fin 3):
    angularTidal u (AdS5CFT4.Moduli.Global.F L 0 u) (AdS5CFT4.Moduli.Global.FD L 0 u) H T i j=
      h u H T (.x i) (.x j)/L^2:=by
  rw [actual_tidal hu,tr,symm j i]
  unfold AdS5CFT4.Moduli.Global.F h
  field_simp [lp.ne',hu.ne'];ring
#print axioms actual_angular_Riemann
#print axioms physical_angular_Riemann
#print axioms actual_tidal
#print axioms masszero_tidal
end AdS5CFT4.Gauge.GlobalGraviton
