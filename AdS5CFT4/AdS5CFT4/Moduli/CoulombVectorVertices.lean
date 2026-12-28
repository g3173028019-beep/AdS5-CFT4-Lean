import AdS5CFT4.Moduli.CoulombVectorPolarizations
/-! Original spin-one W-photon vertices. Separate the physical
ungauge-fixed Proca kinetic, actual Pauli magnetic term, and
two-photon contact. For Fourier photon insertions, the real Cartan
variation is complex-linearly extended; this is explicitly related
to the true real-field polarized action before taking plane jets. -/
noncomputable section
namespace AdS5CFT4.Moduli.ScalarPhoton
open Gauge LandauW Complex Finset
open scoped BigOperators

abbrev SVec:=Space→Smooth
def plainCurl(f:SVec)(μ ν:Space):Smooth:=D μ (f ν)-D ν (f μ)
def aWedge(A f:SVec)(μ ν:Space):Smooth:=A μ*f ν-A ν*f μ
def linearCurl(e:ℝ)(A f:SVec)(μ ν:Space):Smooth:=fullCharge e*aWedge A f μ ν
def barred(f:SVec):SVec:=fun μ=>star (f μ)
def vectorCross(f g:SVec)(μ ν:Space):Smooth:=f ν*star (g μ)-f μ*star (g ν)
def halfSmooth:Smooth:=const ((1/2:ℝ):ℂ)

theorem actual_curl_split(e:ℝ)(A W:SVec)(μ ν:Space):
    chargedCurl e A W μ ν=plainCurl W μ ν+linearCurl e A W μ ν:=by
  unfold chargedCurl chargedD plainCurl linearCurl aWedge;ring

theorem barred_linearCurl(e:ℝ)(A g:SVec)(hA:∀μ,star (A μ)=A μ)(μ ν:Space):
    star (linearCurl e A g μ ν)= -fullCharge e*aWedge A (barred g) μ ν:=by
  unfold linearCurl aWedge barred
  simp only [star_mul,star_sub,star_full_charge,hA]
  ring

def vectorKinetic(e:ℝ)(A f g:SVec):Smooth:=
    -halfSmooth*tensorSum (fun μ ν=>chargedCurl e A f μ ν*star (chargedCurl e A g μ ν))
def plainKinetic(f g:SVec):Smooth:=
    -halfSmooth*tensorSum (fun μ ν=>plainCurl f μ ν*star (plainCurl g μ ν))
def minThree(e:ℝ)(A f g:SVec):Smooth:=
    -halfSmooth*tensorSum (fun μ ν=>linearCurl e A f μ ν*star (plainCurl g μ ν)+
      plainCurl f μ ν*star (linearCurl e A g μ ν))
def minFour(e:ℝ)(A f g:SVec):Smooth:=
    -halfSmooth*tensorSum (fun μ ν=>linearCurl e A f μ ν*star (linearCurl e A g μ ν))
def pauliThree(e:ℝ)(A f g:SVec):Smooth:=
    halfCharge e*tensorSum (fun μ ν=>photonF A μ ν*vectorCross f g μ ν)
def physicalVectorThree(e:ℝ)(A f g:SVec):Smooth:=minThree e A f g+pauliThree e A f g
def physicalVectorSeagull(e:ℝ)(A B f g:SVec):Smooth:=
    minFour e (fun μ=>A μ+B μ) f g-minFour e A f g-minFour e B f g

theorem actual_vector_kinetic_expansion(e:ℝ)(A f g:SVec):
    vectorKinetic e A f g=plainKinetic f g+minThree e A f g+minFour e A f g:=by
  unfold vectorKinetic plainKinetic minThree minFour
  simp_rw [actual_curl_split,star_add]
  have E:tensorSum (fun μ ν=>(plainCurl f μ ν+linearCurl e A f μ ν)*
       (star (plainCurl g μ ν)+star (linearCurl e A g μ ν)))=
      tensorSum (fun μ ν=>plainCurl f μ ν*star (plainCurl g μ ν))+
      tensorSum (fun μ ν=>linearCurl e A f μ ν*star (plainCurl g μ ν)+
        plainCurl f μ ν*star (linearCurl e A g μ ν))+
      tensorSum (fun μ ν=>linearCurl e A f μ ν*star (linearCurl e A g μ ν)):=by
    rw [←tensor_add,←tensor_add]
    congr 1
    funext μ ν;ring
  rw [E];ring

def analyticVectorThree(e:ℝ)(A f g:SVec):Smooth:=
    -halfSmooth*tensorSum (fun μ ν=>linearCurl e A f μ ν*star (plainCurl g μ ν)-
      plainCurl f μ ν*fullCharge e*aWedge A (barred g) μ ν)+pauliThree e A f g

theorem analytic_three_matches_real(e:ℝ)(A f g:SVec)(hA:∀μ,star (A μ)=A μ):
    analyticVectorThree e A f g=physicalVectorThree e A f g:=by
  unfold analyticVectorThree physicalVectorThree minThree
  simp_rw [barred_linearCurl e A g hA]
  have E:(fun μ ν:Space=>linearCurl e A f μ ν*star (plainCurl g μ ν)-
      plainCurl f μ ν*fullCharge e*aWedge A (barred g) μ ν)=
      (fun μ ν=>linearCurl e A f μ ν*star (plainCurl g μ ν)+
        plainCurl f μ ν*(-fullCharge e*aWedge A (barred g) μ ν)):=by funext μ ν;ring
  rw [E]

def analyticVectorFour(e:ℝ)(A B f g:SVec):Smooth:=
    -(const ((e:ℂ)^2/2))*tensorSum (fun μ ν=>
      aWedge A f μ ν*aWedge B (barred g) μ ν+aWedge B f μ ν*aWedge A (barred g) μ ν)

theorem analytic_four_matches_real(e:ℝ)(A B f g:SVec)(hA:∀μ,star (A μ)=A μ)(hB:∀μ,star (B μ)=B μ):
    analyticVectorFour e A B f g=physicalVectorSeagull e A B f g:=by
  have hAB:∀μ,star (A μ+B μ)=A μ+B μ:=by intro μ;rw [star_add,hA,hB]
  unfold analyticVectorFour physicalVectorSeagull minFour
  simp_rw [barred_linearCurl _ _ _ hAB,barred_linearCurl _ _ _ hA,barred_linearCurl _ _ _ hB,linearCurl,aWedge,barred]
  have E:tensorSum (fun μ ν=>fullCharge e*((A μ+B μ)*f ν-(A ν+B ν)*f μ)*
      (-fullCharge e*((A μ+B μ)*star (g ν)-(A ν+B ν)*star (g μ))))-
      tensorSum (fun μ ν=>fullCharge e*(A μ*f ν-A ν*f μ)*(-fullCharge e*(A μ*star (g ν)-A ν*star (g μ))))-
      tensorSum (fun μ ν=>fullCharge e*(B μ*f ν-B ν*f μ)*(-fullCharge e*(B μ*star (g ν)-B ν*star (g μ))))=
      -(fullCharge e)^2*tensorSum (fun μ ν=>
       (A μ*f ν-A ν*f μ)*(B μ*star (g ν)-B ν*star (g μ))+
       (B μ*f ν-B ν*f μ)*(A μ*star (g ν)-A ν*star (g μ))):=by
    rw [←tensor_sub,←tensor_sub,←tensor_smul]
    congr 1;funext μ ν;ring
  rw [show -(const ((e:ℂ)^2/2))=halfSmooth*fullCharge e^2 by
    rw [full_charge_squared]
    unfold halfSmooth
    ext p
    change ev p (-const ((e:ℂ)^2/2))=ev p (const ((1/2:ℝ):ℂ)* -const ((e:ℂ)^2))
    simp only [map_mul,map_neg,eval_const,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring]
  calc
    _= -halfSmooth*(-(fullCharge e)^2*
      tensorSum (fun μ ν=>(A μ*f ν-A ν*f μ)*(B μ*star (g ν)-B ν*star (g μ))+
       (B μ*f ν-B ν*f μ)*(A μ*star (g ν)-A ν*star (g μ)))):=by ring
    _=_:=by rw [←E];ring

def vectorMode(p u:V4):SVec:=fun μ=>const (lower u μ:ℂ)*scalarMode p

theorem mode_vector_value(p u:V4)(μ:Space):ev 0 (vectorMode p u μ)=(lower u μ:ℂ):=by
  rw [vectorMode,map_mul,eval_const,actual_mode_origin,mul_one]

theorem actual_vector_mode_deriv(p u:V4)(μ ν:Space):
    ev 0 (D μ (vectorMode p u ν))=Complex.I*(lower p μ*lower u ν:ℝ):=by
  unfold vectorMode D
  rw [continuum.leibniz,show continuum.partialD μ (const (lower u ν:ℂ))=0 from d_constant _ _]
  simp only [zero_mul,zero_add,map_mul,eval_const,show ev 0 (continuum.partialD μ (scalarMode p))=Complex.I*(lower p μ:ℂ) from actual_mode_jet_origin p μ]
  push_cast;ring

theorem actual_plain_mode_curl(p u:V4)(μ ν:Space):
    ev 0 (plainCurl (vectorMode p u) μ ν)=Complex.I*(waveTensor p u μ ν:ℂ):=by
  unfold plainCurl waveTensor
  rw [map_sub,actual_vector_mode_deriv,actual_vector_mode_deriv]
  push_cast;ring

theorem actual_free_vector_bilinear_from_modes(M:ℝ)(p u v:V4):
    ev 0 (plainKinetic (vectorMode p u) (vectorMode p v)-
      const ((M:ℂ)^2)*vectorSum (fun μ=>vectorMode p u μ*star (vectorMode p v μ)))=
      ((freeVectorBilinear M p u v:ℝ):ℂ):=by
  unfold plainKinetic halfSmooth tensorSum vectorSum freeVectorBilinear
  simp only [map_sub,map_neg,map_mul,map_sum,eval_const,actual_weight_eval,
    actual_plain_mode_curl,eval_star,mode_vector_value]
  simp only [star_mul,Complex.star_def,map_mul,Complex.conj_I,Complex.conj_ofReal]
  unfold mdot lower eta
  simp [Fin.sum_univ_four]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

#print axioms actual_vector_kinetic_expansion
#print axioms analytic_three_matches_real
#print axioms analytic_four_matches_real
#print axioms actual_free_vector_bilinear_from_modes
end AdS5CFT4.Moduli.ScalarPhoton
