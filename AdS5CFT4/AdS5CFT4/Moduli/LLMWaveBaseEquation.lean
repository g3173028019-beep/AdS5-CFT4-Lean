import AdS5CFT4.Moduli.LLMWaveFourier
/-! Actual separated base-divergence calculation using genuine
radial and height second derivative jets. The coefficients r y³
are differentiated, so the two first-derivative terms are not
inserted from a guessed Schrödinger form. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Wave
open Real Complex
open scoped Topology

def radialD(u:Radial)(r y:ℝ):ℂ:=deriv (fun s=>u s y) r
def heightD(u:Radial)(r y:ℝ):ℂ:=deriv (u r) y
def baseJet(A r y V ω m:ℝ)(u ur uy urr uyy:ℂ):ℂ:=
  urr+(r:ℂ)⁻¹*ur+uyy+(3:ℂ)/(y:ℂ)*uy+(frequencyPotential A r V ω m:ℝ)*u

theorem radial_weight_jet(r y:ℝ):HasDerivAt (fun s:ℝ=>(spaceCoeff s y:ℂ)) (y^3:ℝ) r:=by
  convert ((hasDerivAt_id r).ofReal_comp.mul_const ((y^3:ℝ):ℂ)) using 1
  · funext s;unfold spaceCoeff;push_cast;rfl
  · simp

theorem height_weight_jet(r y:ℝ):HasDerivAt (fun s:ℝ=>(spaceCoeff r s:ℂ)) (3*r*y^2:ℝ) y:=by
  convert (((hasDerivAt_pow 3 y).const_mul r).ofReal_comp) using 1
  · rfl
  · push_cast;ring

theorem separated_base_div(A V:Profile)(ω m:ℝ)(u:Radial)(t φ:ℝ){r y:ℝ}(rp:0<r)(yp:0<y)
    (An:∀r y,0<r→0<y→A r y≠0)
    (hR:∀s,DifferentiableAt ℝ (fun x=>u x y) s)(hY:∀s,DifferentiableAt ℝ (u r) s)
    {urr uyy:ℂ}(hrr:HasDerivAt (fun s=>radialD u s y) urr r)(hyy:HasDerivAt (heightD u r) uyy y):
    baseDiv A V (mode ω m u) t φ r y=
      (spaceCoeff r y:ℂ)*phase ω m t φ*baseJet (A r y) r y (V r y) ω m
      (u r y) (radialD u r y) (heightD u r y) urr uyy:=by
  rw [actual_divergence A V (mode ω m u) t φ r y An rp yp,explicitDiv]
  have T:(fun s=>(timeCoeff A V r y:ℂ)*dt (mode ω m u) s φ r y+
      (mixedCoeff V r y:ℂ)*dφ (mode ω m u) s φ r y)=fun s=>phase ω m s φ*
      (((timeCoeff A V r y:ℂ)*kt ω+(mixedCoeff V r y:ℂ)*kφ m)*u r y):=by
    funext s;rw [dt_mode,dφ_mode];unfold mode;ring
  have P:(fun s=>(mixedCoeff V r y:ℂ)*dt (mode ω m u) t s r y+
      (azimuthCoeff r y:ℂ)*dφ (mode ω m u) t s r y)=fun s=>phase ω m t s*
      (((mixedCoeff V r y:ℂ)*kt ω+(azimuthCoeff r y:ℂ)*kφ m)*u r y):=by
    funext s;rw [dt_mode,dφ_mode];unfold mode;ring
  have R:(fun s=>(spaceCoeff s y:ℂ)*dr (mode ω m u) t φ s y)=
      fun s=>phase ω m t φ*((spaceCoeff s y:ℂ)*radialD u s y):=by
    funext s;rw [dr_mode _ _ _ _ _ _ _ (hR s),radialD];ring
  have Y:(fun s=>(spaceCoeff r s:ℂ)*dy (mode ω m u) t φ r s)=
      fun s=>phase ω m t φ*((spaceCoeff r s:ℂ)*heightD u r s):=by
    funext s;rw [dy_mode _ _ _ _ _ _ _ (hY s),heightD];ring
  have DR:HasDerivAt (fun s=>phase ω m t φ*((spaceCoeff s y:ℂ)*radialD u s y))
      (phase ω m t φ*((y^3:ℝ)*radialD u r y+(spaceCoeff r y:ℂ)*urr)) r:=by
    simpa only [Pi.mul_apply] using ((radial_weight_jet r y).fun_mul hrr).const_mul (phase ω m t φ)
  have DY:HasDerivAt (fun s=>phase ω m t φ*((spaceCoeff r s:ℂ)*heightD u r s))
      (phase ω m t φ*((3*r*y^2:ℝ)*heightD u r y+(spaceCoeff r y:ℂ)*uyy)) y:=by
    simpa only [Pi.mul_apply] using ((height_weight_jet r y).fun_mul hyy).const_mul (phase ω m t φ)
  rw [T,P,R,Y,((phase_time ω m t φ).mul_const _).deriv,((phase_azimuth ω m t φ).mul_const _).deriv,
    DR.deriv,DY.deriv]
  calc
    _=phase ω m t φ*(( (timeCoeff A V r y:ℂ)*kt ω^2+2*(mixedCoeff V r y:ℂ)*(kt ω*kφ m)+
       (azimuthCoeff r y:ℂ)*kφ m^2)*u r y+
       (y^3:ℝ)*radialD u r y+(spaceCoeff r y:ℂ)*urr+
       (3*r*y^2:ℝ)*heightD u r y+(spaceCoeff r y:ℂ)*uyy):=by ring
    _=_:=by
      rw [actual_frequency_weight A V r y ω m (An r y rp yp) rp.ne']
      unfold baseJet spaceCoeff
      push_cast
      field_simp [show (r:ℂ)≠0 by exact_mod_cast rp.ne',show (y:ℂ)≠0 by exact_mod_cast yp.ne'] <;>ring

#print axioms radial_weight_jet
#print axioms height_weight_jet
#print axioms separated_base_div
end AdS5CFT4.Moduli.LLM.Wave
