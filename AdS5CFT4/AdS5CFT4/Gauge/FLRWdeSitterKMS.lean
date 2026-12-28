import AdS5CFT4.Gauge.FLRWdeSitter
import AdS5CFT4.Gauge.RindlerStripKMS
/-! Selected de Sitter conformal-vacuum primary response on a true
comoving observer. The physical chord is independently obtained
from the measured conformal-time map and the two Weyl factors,
then the genuine previously checked holomorphic strip theorem is
applied at dimensionless time HΔt and h=1. Standard conformal
primary Weyl transformation and vacuum source normalization are
physical inputs. No coincidence-distribution or arbitrary
interacting thermal-state KMS theorem is asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Real Complex Set
open scoped Topology
open AdS5CFT4.Gauge.Rindler (primary strip period actual_primary_holomorphic exact_KMS_reflection)

def deSitterChord(H t s:ℝ):ℝ:=
  -(dSscale H t*dSscale H s*(dSconformalTime H t-dSconformalTime H s)^2)

theorem actual_deSitter_chord {H:ℝ}(hn:H≠0)(t s:ℝ):
    deSitterChord H t s=2/H^2*(1-Real.cosh (H*(t-s))):=by
  unfold deSitterChord dSscale dSconformalTime
  rw [Real.cosh_eq]
  have A:Real.exp (H*t)*Real.exp (-H*t)=1:=by rw [←Real.exp_add];simp
  have B:Real.exp (H*s)*Real.exp (-H*s)=1:=by rw [←Real.exp_add];simp
  have C:Real.exp (H*(t-s))=Real.exp (H*t)*Real.exp (-H*s):=by
    rw [←Real.exp_add];congr 1;ring
  have D:Real.exp (-(H*(t-s)))=Real.exp (H*s)*Real.exp (-H*t):=by
    rw [←Real.exp_add];congr 1;ring
  rw [C,D]
  have Q:-(Real.exp (H*t)*Real.exp (H*s)*(Real.exp (-H*t)-Real.exp (-H*s))^2)=
      2-Real.exp (H*t)*Real.exp (-H*s)-Real.exp (H*s)*Real.exp (-H*t):=by
    calc _= -(Real.exp (H*t)*Real.exp (-H*t))*(Real.exp (H*s)*Real.exp (-H*t))+
        2*(Real.exp (H*t)*Real.exp (-H*t))*(Real.exp (H*s)*Real.exp (-H*s))-
          (Real.exp (H*t)*Real.exp (-H*s))*(Real.exp (H*s)*Real.exp (-H*s)):=by ring
         _=_:=by rw [A,B];ring
  field_simp [hn]
  rw [show -H*t= -(H*t) by ring,show -H*s= -(H*s) by ring] at Q
  linear_combination Q

def dSstrip(H:ℝ):Set ℂ:={z| -2*Real.pi/H<z.im∧z.im<0}
def dSanalytic(H Δ C:ℝ)(z:ℂ):ℂ:=
  ((C*(H^2/2)^Δ:ℝ):ℂ)*primary Δ 1 ((H:ℂ)*z)

theorem scaled_dS_strip {H:ℝ}(hp:0<H){z:ℂ}(hz:z∈dSstrip H):
    (H:ℂ)*z∈strip:=by
  have A:(-2*Real.pi/H)*H<z.im*H:=mul_lt_mul_of_pos_right hz.1 hp
  rw [div_mul_cancel₀ _ hp.ne'] at A
  change -2*Real.pi<((H:ℂ)*z).im∧((H:ℂ)*z).im<0
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  constructor
  · linarith
  · exact mul_neg_of_pos_of_neg hp hz.2

theorem actual_dS_primary_holomorphic {H:ℝ}(hp:0<H)(Δ C:ℝ):
    DifferentiableOn ℂ (dSanalytic H Δ C) (dSstrip H):=by
  have P:=actual_primary_holomorphic Δ (h:=1) le_rfl
  have X:DifferentiableOn ℂ (fun z:ℂ=>(H:ℂ)*z) (dSstrip H):=
    ((differentiable_id.const_mul (H:ℂ))).differentiableOn
  unfold dSanalytic
  exact (P.comp X (fun z hz=>scaled_dS_strip hp hz)).const_mul _

theorem actual_dS_scaled_period {H:ℝ}(hn:H≠0)(Δ C:ℝ)(z:ℂ):
    dSanalytic H Δ C (z-(2*Real.pi/H:ℝ)*Complex.I)=dSanalytic H Δ C (-z):=by
  unfold dSanalytic
  have A:(H:ℂ)*(z-(2*Real.pi/H:ℝ)*Complex.I)=(H:ℂ)*z-period:=by
    unfold period
    push_cast
    field_simp [show (H:ℂ)≠0 by exact_mod_cast hn] <;>ring
  rw [A,exact_KMS_reflection,show (H:ℂ)*(-z)= -((H:ℂ)*z) by ring]

#print axioms actual_deSitter_chord
#print axioms actual_dS_primary_holomorphic
#print axioms actual_dS_scaled_period
end AdS5CFT4.Gauge.FLRW
