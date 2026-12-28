import AdS5CFT4.Gauge.ChaosKruskal
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
/-! Actual physical neutral AdS5 black-brane Kruskal variables, using the
previously checked five-dimensional tortoise and local smooth chart.
Both exterior sheets are genuine sign choices of the same product UV.
Relate static Fourier wave factors to the actual horizon complex powers,
with the physical surface gravity κ=2H/L²=2πT. -/
noncomputable section
namespace AdS5CFT4.Gauge.SKShear
open Real Filter Set AdS5CFT4.Moduli.Black
open AdS5CFT4.Gauge.Chaos

def κ(L H:ℝ):ℝ:=2*H/L^2
def rstar(L H r:ℝ):ℝ:=L^2/H*tortoise (r/H)
def scale0:ℝ:=sqrt (2*exp (-Real.pi/2))
def UR(L H r t:ℝ):ℝ:= -scale0*exp (-κ L H*(t-rstar L H r))
def VR(L H r t:ℝ):ℝ:= scale0*exp (κ L H*(t+rstar L H r))
def UL(L H r t:ℝ):ℝ:= -UR L H r t
def VL(L H r t:ℝ):ℝ:= -VR L H r t

theorem scale_pos:0<scale0:=by unfold scale0;positivity

theorem κ_pos {L H:ℝ}(Lp:0<L)(Hp:0<H):0<κ L H:=by unfold κ;positivity

theorem κ_temperature {L H:ℝ}(Lp:0<L)(Hp:0<H):κ L H=2*π*hawkingT L H:=by
  unfold κ hawkingT;field_simp [Real.pi_ne_zero,Lp.ne'] <;> ring

theorem κ_rstar (L H r:ℝ)(Lp:0<L)(Hp:0<H):κ L H*rstar L H r=2*tortoise (r/H):=by
  unfold κ rstar;field_simp [Lp.ne',Hp.ne'] <;> ring

theorem actual_products {L H r:ℝ}(Lp:0<L)(Hp:0<H)(hr:H<r)(t:ℝ):
    UR L H r t*VR L H r t=rho (r/H) ∧ UL L H r t*VL L H r t=rho (r/H):=by
  have S:scale0^2=2*exp (-Real.pi/2):=Real.sq_sqrt (by positivity)
  have R:1<r/H:=(lt_div_iff₀ Hp).mpr (by simpa using hr)
  have E:UR L H r t*VR L H r t=rho (r/H):=by
    rw [(chart_from_tortoise R).1]
    unfold UR VR
    rw [show -scale0*exp (-κ L H*(t-rstar L H r))*(scale0*exp (κ L H*(t+rstar L H r)))=
      -(scale0^2)*(exp (-κ L H*(t-rstar L H r))*exp (κ L H*(t+rstar L H r))) by ring,←exp_add,S,
      show -κ L H*(t-rstar L H r)+κ L H*(t+rstar L H r)=2*(κ L H*rstar L H r) by ring,κ_rstar L H r Lp Hp]
    congr 1 <;> ring
  exact ⟨E,by unfold UL VL;rw [neg_mul_neg,E]⟩

theorem signs(L H r t:ℝ):UR L H r t<0 ∧ 0<VR L H r t ∧ 0<UL L H r t ∧ VL L H r t<0:=by
  unfold UL VL UR VR
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [mul_pos scale_pos (exp_pos (-κ L H*(t-rstar L H r))),mul_pos scale_pos (exp_pos (κ L H*(t+rstar L H r)))]

def logPower(c z:ℂ):ℂ:=Complex.exp (c*Complex.log z)
def incoming(α:ℝ)(z:ℂ):ℂ:=logPower (-Complex.I*(α:ℂ)) z
def outgoing(α:ℝ)(z:ℂ):ℂ:=logPower (Complex.I*(α:ℂ)) z

theorem incoming_actual {L H:ℝ}(Lp:0<L)(Hp:0<H)(r t ω:ℝ):
    incoming (ω/κ L H) ((VR L H r t/scale0:ℝ):ℂ)=Complex.exp (-Complex.I*(ω:ℂ)*((t+rstar L H r):ℂ)):=by
  unfold incoming logPower VR
  rw [show scale0*exp (κ L H*(t+rstar L H r))/scale0=exp (κ L H*(t+rstar L H r)) by field_simp [scale_pos.ne']]
  rw [←Complex.ofReal_log (exp_pos _).le,Real.log_exp]
  congr 1;push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (κ_pos Lp Hp).ne'] <;> ring

theorem outgoing_actual {L H:ℝ}(Lp:0<L)(Hp:0<H)(r t ω:ℝ):
    outgoing (ω/κ L H) ((-UR L H r t/scale0:ℝ):ℂ)=Complex.exp (-Complex.I*(ω:ℂ)*((t-rstar L H r):ℂ)):=by
  unfold outgoing logPower UR
  rw [show -(-scale0*exp (-κ L H*(t-rstar L H r)))/scale0=exp (-κ L H*(t-rstar L H r)) by field_simp [scale_pos.ne']]
  rw [←Complex.ofReal_log (exp_pos _).le,Real.log_exp]
  congr 1;push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (κ_pos Lp Hp).ne'] <;> ring
#print axioms actual_products
#print axioms incoming_actual
#print axioms outgoing_actual
end AdS5CFT4.Gauge.SKShear
