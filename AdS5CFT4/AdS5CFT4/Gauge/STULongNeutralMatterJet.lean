import AdS5CFT4.Gauge.STULongNeutralSoundJet
/-! The two BF-bound Cartan scalars and the three original
electric dual modes really decouple at zero charges. Their
positive weighted Sturm systems are exact consequences of
the same physical fifteen-state ODE, including the distinct
UV normalization of the BF and Maxwell fields. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set
open scoped ComplexConjugate
def nBFVal(i:Fin 2):Fin 15:=![5,7] i
def nBFVel(i:Fin 2):Fin 15:=![6,8] i
def nElVal(i:N):Fin 15:=![9,11,13] i
def nElVel(i:N):Fin 15:=![10,12,14] i
def nBFQ(t:ℂ)(a:State15)(i:Fin 2):ℂ:=
  -nBlack t*(2*a (nBFVal i)+a (nBFVel i))
def nElQ(t:ℂ)(a:State15)(i:N):ℂ:=-nBlack t*a (nElVel i)
def nWeight(t:ℂ):ℂ:=t*nBlack t
def nElPot(t:ℂ):ℂ:=t*(4/nBlack t+16)
def nBFPot(t:ℂ):ℂ:=4*t^3+nElPot t
theorem neutral_bf_vel_equation(t:ℂ)(tn:t≠0)(F:nBlack t≠0)(a:State15)(d:TripleC)(i:Fin 2):
    (nVel t a d (nBFVal i))=nBFQ t a i/nWeight t∧
    4*t^3*(2*a (nBFVal i)+a (nBFVel i))-
      nBlack t*(2*nVel t a d (nBFVal i)+nVel t a d (nBFVel i))=nBFPot t*a (nBFVal i):=by
  fin_cases i <;>constructor <;>norm_num [nBFVal,nBFVel,nBFQ,nWeight,nBFPot,nElPot,nVel,nAlpha] <;>
    unfold nBlack at F ⊢ <;>field_simp [tn,F] <;>ring
theorem neutral_el_vel_equation(t:ℂ)(tn:t≠0)(F:nBlack t≠0)(a:State15)(d:TripleC)(i:N):
    (nVel t a d (nElVal i))=nElQ t a i/nWeight t∧
    4*t^3*a (nElVel i)-nBlack t*nVel t a d (nElVel i)=nElPot t*a (nElVal i):=by
  fin_cases i <;>constructor <;>norm_num [nElVal,nElVel,nElQ,nWeight,nElPot,nVel,nAlpha] <;>
    unfold nBlack at F ⊢ <;>field_simp [tn,F] <;>ring
theorem actual_neutral_bf_sturm{y:ℝ→State15}{t:ℝ}(ht:t∈Ioo (0:ℝ) 1)
    (H:HasDerivAt y ((t⁻¹:ℝ) • nRHS (t:ℂ) (y t)) t)(i:Fin 2):
    HasDerivAt (fun t=>y t (nBFVal i)) (nBFQ (t:ℂ) (y t) i/nWeight (t:ℂ)) t∧
    HasDerivAt (fun t:ℝ=>nBFQ (t:ℂ) (y t) i) (nBFPot (t:ℂ)*y t (nBFVal i)) t:=by
  have V:=neutral_field_velocity ht.1 H
  have C:=neutral_bf_vel_equation (t:ℂ) (ofReal_ne_zero.mpr ht.1.ne') (neutral_notzero ht.1 ht.2).1 (y t) (nMetric (t:ℂ) (y t)) i
  refine ⟨(hasDerivAt_pi.mp V _).congr_deriv C.1,?_⟩
  have a:=hasDerivAt_pi.mp V (nBFVal i)
  have b:=hasDerivAt_pi.mp V (nBFVel i)
  have J:=((nBlack_jet t).neg).mul ((a.const_mul 2).add b)
  apply J.congr_deriv
  convert C.2 using 1 <;>simp <;>ring
theorem actual_neutral_el_sturm{y:ℝ→State15}{t:ℝ}(ht:t∈Ioo (0:ℝ) 1)
    (H:HasDerivAt y ((t⁻¹:ℝ) • nRHS (t:ℂ) (y t)) t)(i:N):
    HasDerivAt (fun t=>y t (nElVal i)) (nElQ (t:ℂ) (y t) i/nWeight (t:ℂ)) t∧
    HasDerivAt (fun t:ℝ=>nElQ (t:ℂ) (y t) i) (nElPot (t:ℂ)*y t (nElVal i)) t:=by
  have V:=neutral_field_velocity ht.1 H
  have C:=neutral_el_vel_equation (t:ℂ) (ofReal_ne_zero.mpr ht.1.ne') (neutral_notzero ht.1 ht.2).1 (y t) (nMetric (t:ℂ) (y t)) i
  refine ⟨(hasDerivAt_pi.mp V _).congr_deriv C.1,?_⟩
  have b:=hasDerivAt_pi.mp V (nElVel i)
  have J:=((nBlack_jet t).neg).mul b
  apply J.congr_deriv
  convert C.2 using 1 <;>simp <;>ring
#print axioms actual_neutral_bf_sturm
#print axioms actual_neutral_el_sturm
end AdS5CFT4.Gauge.STULongDual
