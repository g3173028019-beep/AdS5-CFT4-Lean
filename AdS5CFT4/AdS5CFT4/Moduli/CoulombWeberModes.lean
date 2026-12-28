import AdS5CFT4.Moduli.CoulombMovingOscillator
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! Selected externally driven real W spectator oscillator.
The conventional parabolic-cylinder U(a,z) holomorphic jets
and Weber equation (NIST DLMF 12.2.2) are explicit input,
not Lean axioms. The real-time embedding, parameter, chain
rule and original oscillator equation are independently checked. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombWeber
open Real Complex
open scoped Topology ComplexConjugate

def kappa(v m2:ℝ):ℝ:=m2/(2*v)
def par(v m2:ℝ):ℂ:=Complex.I*(kappa v m2:ℂ)
def slopeZ(v:ℝ):ℂ:=(1+Complex.I)*(Real.sqrt v:ℂ)
def charZ(v t:ℝ):ℂ:=slopeZ v*(t:ℂ)
def normFactor(v m2:ℝ):ℝ:=Real.exp (-Real.pi*kappa v m2/4)/Real.sqrt (Real.sqrt (2*v))
def frequencySq(v m2 t:ℝ):ℝ:=m2+v^2*t^2

structure Weber(a:ℂ) where
  U:ℂ→ℂ
  D:ℂ→ℂ
  DD:ℂ→ℂ
  first:∀z,HasDerivAt U (D z) z
  second:∀z,HasDerivAt D (DD z) z
  ode:∀z,DD z=(z^2/4+a)*U z

structure Mode(v m2:ℝ) where
  Y:ℝ→ℂ
  D:ℝ→ℂ
  DD:ℝ→ℂ
  first:∀t,HasDerivAt Y (D t) t
  second:∀t,HasDerivAt D (DD t) t
  ode:∀t,DD t= -(frequencySq v m2 t:ℂ)*Y t

theorem slope_square {v:ℝ}(vp:0<v):
    slopeZ v^2=(2:ℂ)*Complex.I*(v:ℂ):=by
  unfold slopeZ
  rw [mul_pow,show ((Real.sqrt v:ℝ):ℂ)^2=(v:ℂ) by exact_mod_cast Real.sq_sqrt vp.le]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem char_conj(v t:ℝ):conj (charZ v t)= -Complex.I*charZ v t:=by
  unfold charZ slopeZ
  simp [map_mul,map_add,Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem neg_conj_char(v t:ℝ): -conj (charZ v t)=Complex.I*charZ v t:=by
  rw [char_conj,neg_mul,neg_neg]

theorem slope_ode_factor {v:ℝ}(vp:0<v)(m2 t:ℝ):
    slopeZ v^2*((charZ v t)^2/4+par v m2)= -(frequencySq v m2 t:ℂ):=by
  unfold charZ par kappa frequencySq
  rw [mul_pow,slope_square vp]
  push_cast
  have h:(v:ℂ)≠0:=by exact_mod_cast vp.ne'
  field_simp [h]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem affine_complex_weber_jet {a:ℂ}(F:Weber a)(σ c:ℂ)(t:ℝ):
    HasDerivAt (fun s:ℝ=>c*F.U (σ*(s:ℂ))) (c*F.D (σ*(t:ℂ))*σ) t:=by
  have J:HasDerivAt (fun z:ℂ=>σ*z) σ (t:ℂ):=by simpa using ((hasDerivAt_id' (t:ℂ)).const_mul σ)
  have H:=((F.first (σ*(t:ℂ))).comp (t:ℂ) J).comp_ofReal.const_mul c
  convert H using 1
  · rfl
  · ring

theorem affine_complex_weber_second {a:ℂ}(F:Weber a)(σ c:ℂ)(t:ℝ):
    HasDerivAt (fun s:ℝ=>c*F.D (σ*(s:ℂ))*σ) (c*F.DD (σ*(t:ℂ))*σ^2) t:=by
  have J:HasDerivAt (fun z:ℂ=>σ*z) σ (t:ℂ):=by simpa using ((hasDerivAt_id' (t:ℂ)).const_mul σ)
  have H:=(((F.second (σ*(t:ℂ))).comp (t:ℂ) J).comp_ofReal.const_mul c).mul_const σ
  convert H using 1
  · rfl
  · ring

def outMode {v:ℝ}(vp:0<v)(m2:ℝ)(F:Weber (par v m2)):Mode v m2 where
  Y:=fun t=>(normFactor v m2:ℂ)*F.U (charZ v t)
  D:=fun t=>(normFactor v m2:ℂ)*F.D (charZ v t)*slopeZ v
  DD:=fun t=>(normFactor v m2:ℂ)*F.DD (charZ v t)*(slopeZ v)^2
  first:=affine_complex_weber_jet F (slopeZ v) (normFactor v m2:ℂ)
  second:=affine_complex_weber_second F (slopeZ v) (normFactor v m2:ℂ)
  ode:=fun t=>by
    rw [F.ode]
    calc
      _=(slopeZ v)^2*((charZ v t)^2/4+par v m2)*((normFactor v m2:ℂ)*F.U (charZ v t)):=by ring
      _=_:=by rw [slope_ode_factor vp]

theorem actual_out_real_t_eq {v:ℝ}(vp:0<v)(b t:ℝ)(F:Weber (par v (b^2)))(g:ℝ):
    let M:=outMode vp (b^2) F
    2*(M.DD t).re/g^2= -2*(b^2+v^2*t^2)*(M.Y t).re/g^2:=by
  dsimp only
  rw [(outMode vp (b^2) F).ode t]
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
  unfold frequencySq
  ring

theorem true_old_spectator_EL {v g:ℝ}(vp:0<v)(gn:g≠0)(b t:ℝ)(F:Weber (par v (b^2))):
    let M:=outMode vp (b^2) F
    (M.DD t).re+(b^2+v^2*t^2)*(M.Y t).re=0:=
  (MovingSpectator.actual_EL_iff gn b v t _ _).mp (actual_out_real_t_eq vp b t F g)

#print axioms slope_ode_factor
#print axioms affine_complex_weber_second
#print axioms true_old_spectator_EL
end AdS5CFT4.Moduli.CoulombWeber
