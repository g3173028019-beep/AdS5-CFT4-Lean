import AdS5CFT4.Gauge.STUHydroLongWave
noncomputable section
namespace AdS5CFT4.Gauge.STUIncoherent
open Real Complex Matrix AdS5CFT4.Moduli.STU

def hydroSoundCoeff(Q:Charge)(G h:ℝ):ℝ:=4*hydroViscosity Q G h/(3*hydroEnthalpy Q G h)
def hydroSoundPoly(Q:Charge)(G h:ℝ)(s k:ℂ):ℂ:=s^2+(hydroSoundCoeff Q G h:ℂ)*k^2*s+k^2/3

theorem hydro_sound_damping{Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i):
    hydroSoundCoeff Q G h/2=entropy0 Q h/(6*horizonM Q h):=by
  have K:0<common 1 G:=by unfold common;positivity
  have M:=horizonM_pos hp qp
  unfold hydroSoundCoeff hydroViscosity hydroEnthalpy
  field_simp [K.ne',M.ne'] <;>ring

theorem actual_hydro_sound_polynomial{Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)(s k e v:ℂ)
    (E:hydroEnergyWard Q G h s k e v=0)(M:hydroMomentumWard Q G h s k e v=0):hydroSoundPoly Q G h s k*e=0:=by
  let w:ℂ:=hydroEnthalpy Q G h
  let g:ℂ:=4*hydroViscosity Q G h/3
  have w0:w≠0:=Complex.ofReal_ne_zero.mpr (hydro_enthalpy_pos gp hp qp).ne'
  have EE:s*e+Complex.I*k*w*v=0:=E
  have MM:w*s*v+Complex.I*k*e/3+g*k^2*v=0:=by simpa [g,w,hydroMomentumWard] using M
  have P:w*s^2*e+g*k^2*s*e+w*k^2*e/3=0:=by
    linear_combination (w*s+g*k^2)*EE-Complex.I*k*w*MM+(w*k^2*e/3)*Complex.I_sq
  have G0:(hydroSoundCoeff Q G h:ℂ)=g/w:=by unfold hydroSoundCoeff g w;push_cast;ring
  change (s^2+(hydroSoundCoeff Q G h:ℂ)*k^2*s+k^2/3)*e=0
  rw [G0]
  have F:w*((s^2+g/w*k^2*s+k^2/3)*e)=w*s^2*e+g*k^2*s*e+w*k^2*e/3:=by field_simp [w0] <;>ring
  exact (mul_eq_zero.mp (F.trans P)).resolve_left w0

def hydroSoundRoot(Q:Charge)(G h k sign:ℝ):ℂ:=
    (-(hydroSoundCoeff Q G h)*k^2/2:ℝ)+Complex.I*(sign*k*sqrt (1/3-(hydroSoundCoeff Q G h)^2*k^2/4):ℝ)
theorem hydro_sound_root(Q:Charge)(G h k sign:ℝ)(S:sign^2=1)(R:0≤1/3-(hydroSoundCoeff Q G h)^2*k^2/4):
    hydroSoundPoly Q G h (hydroSoundRoot Q G h k sign) (k:ℂ)=0:=by
  let g:=hydroSoundCoeff Q G h
  let x:=sqrt (1/3-g^2*k^2/4)
  have X:x^2=1/3-g^2*k^2/4:=sq_sqrt R
  have T:(sign*k*x)^2=k^2*(1/3-g^2*k^2/4):=by
    calc
      (sign*k*x)^2=sign^2*k^2*x^2:=by ring
      _=k^2*(1/3-g^2*k^2/4):=by rw [S,X,one_mul]
  let z:=hydroSoundRoot Q G h k sign
  have E:z.re= -g*k^2/2:=by simp [z,hydroSoundRoot,g,pow_two,Complex.mul_re,Complex.mul_im]
  have F:z.im=sign*k*x:=by simp [z,hydroSoundRoot,x,g,pow_two,Complex.mul_im,Complex.mul_re]
  change hydroSoundPoly Q G h z (k:ℂ)=0
  apply Complex.ext
  · change (hydroSoundPoly Q G h z (k:ℂ)).re=0
    have A:(hydroSoundPoly Q G h z (k:ℂ)).re=(-g*k^2/2)^2-(sign*k*x)^2+g*k^2*(-g*k^2/2)+k^2/3:=by
      unfold hydroSoundPoly
      change (z^2+(g:ℂ)*(k:ℂ)^2*z+(k:ℂ)^2/3).re=_
      norm_num [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.div_re,Complex.normSq_apply,E,F] <;>ring
    rw [A,T];ring
  · change (hydroSoundPoly Q G h z (k:ℂ)).im=0
    have A:(hydroSoundPoly Q G h z (k:ℂ)).im=2*(-g*k^2/2)*(sign*k*x)+g*k^2*(sign*k*x):=by
      unfold hydroSoundPoly
      change (z^2+(g:ℂ)*(k:ℂ)^2*z+(k:ℂ)^2/3).im=_
      norm_num [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_im,Complex.div_im,Complex.normSq_apply,E,F] <;>ring
    rw [A];ring
#print axioms hydro_sound_damping
#print axioms actual_hydro_sound_polynomial
#print axioms hydro_sound_root
end AdS5CFT4.Gauge.STUIncoherent
