import AdS5CFT4.Gauge.FreeThermalPair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Exact thermal Euclidean time transform of an opposite-momentum
oscillator pair. Detailed balance is obtained from Gibbs weights.
The number-diagonal part is constant in imaginary time and contributes
to Matsubara n=0 only, whereas pair terms have the usual genuine
Lehmann denominator. This explains the order-of-limits issue without
assigning a spurious collision rate to an exactly free gas. -/
noncomputable section
namespace AdS5CFT4.Gauge.FreeThermal
open Real Complex MeasureTheory
open scoped Interval
def modeUpB (z:ℝ):ℝ:=(1+occB z)^2
def modeDownB (z:ℝ):ℝ:=occB z^2
def modeUpF (z:ℝ):ℝ:=(1-occF z)^2
def modeDownF (z:ℝ):ℝ:=occF z^2
theorem mode_balance_B {z:ℝ} (h:0<z) (p:z<1):
    modeDownB z=z^2*modeUpB z ∧ modeUpB z-modeDownB z=1+2*occB z:=by
  unfold modeDownB modeUpB occB;constructor
  · field_simp [(sub_pos.mpr p).ne'] <;>ring
  · ring
theorem mode_balance_F {z:ℝ} (h:0<z):
    modeDownF z=z^2*modeUpF z ∧ modeUpF z-modeDownF z=1-2*occF z:=by
  unfold modeDownF modeUpF occF;constructor
  · field_simp [show 1+z≠0 by positivity] <;>ring
  · ring
theorem upDown_thermal {β Ω:ℝ} (hb:0<β) (ho:0<Ω):
    let z:=Real.exp (-β*Ω/2)
    modeDownB z=Real.exp (-β*Ω)*modeUpB z ∧
    modeDownF z=Real.exp (-β*Ω)*modeUpF z:=by
  dsimp only []
  have p:0<Real.exp (-β*Ω/2):=Real.exp_pos _
  have q:Real.exp (-β*Ω/2)<1:=Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hb ho])
  have e:Real.exp (-β*Ω/2)^2=Real.exp (-β*Ω):=by rw [pow_two,←Real.exp_add];congr 1;ring
  exact ⟨((mode_balance_B p q).1.trans (by rw [e])),((mode_balance_F p).1.trans (by rw [e]))⟩
def matsFreq (β:ℝ) (n:ℤ):ℝ:=2*π*n/β
def matsPhase (β:ℝ) (n:ℤ) (t:ℝ):ℂ:=Complex.exp ((t:ℂ)*I*(matsFreq β n:ℂ))
theorem mats_period {β:ℝ} (h:0<β) (n:ℤ):matsPhase β n β=1:=by
  unfold matsPhase matsFreq
  have e:((β:ℂ)*I*((2*π*n/β:ℝ):ℂ))=(n:ℂ)*(2*π*I):=by
    push_cast;field_simp [ofReal_ne_zero.mpr h.ne'] <;>ring
  rw [e,Complex.exp_int_mul_two_pi_mul_I]
theorem exp_interval (z:ℂ) (h:z≠0) (β:ℝ):
    (∫t in (0:ℝ)..β,Complex.exp (z*t))=(Complex.exp (z*β)-1)/z:=by
  have D(t:ℝ):HasDerivAt (fun s:ℝ=>Complex.exp (z*s)/z) (Complex.exp (z*t)) t:=by
    have A:=(((hasDerivAt_id' t).ofReal_comp).const_mul z).cexp.div_const z
    apply A.congr_deriv;simp only [Complex.ofReal_one,mul_one];field_simp [h] <;>ring
  have C:Continuous (fun t:ℝ=>Complex.exp (z*t)):=Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>D t) (C.intervalIntegrable _ _)]
  simp;ring
def pairTime (β Ω w t:ℝ):ℂ:=(w:ℂ)*(Complex.exp (-(Ω:ℂ)*t)+(Real.exp (-β*Ω):ℂ)*Complex.exp ((Ω:ℂ)*t))
set_option maxHeartbeats 350000 in
theorem pair_matsubara {β Ω:ℝ} (hb:0<β) (ho:0<Ω) (n:ℤ) (w:ℝ):
    (∫t in (0:ℝ)..β,matsPhase β n t*pairTime β Ω w t)=
      ((w*(1-Real.exp (-β*Ω))*2*Ω/(Ω^2+(matsFreq β n)^2):ℝ):ℂ):=by
  let ν:=matsFreq β n
  let a:ℂ:=I*(ν:ℂ)-(Ω:ℂ)
  let b:ℂ:=I*(ν:ℂ)+(Ω:ℂ)
  have an:a≠0:=by intro h;have e:=congrArg Complex.re h;unfold a at e;simp at e;linarith
  have bn:b≠0:=by intro h;have e:=congrArg Complex.re h;unfold b at e;simp at e;linarith
  have e:Complex.exp (I*(ν:ℂ)*β)=1:=by
    have E:=mats_period hb n;unfold matsPhase at E
    convert E using 2;unfold ν;ring
  have A:Complex.exp (a*β)=(Real.exp (-β*Ω):ℂ):=by
    unfold a;rw [sub_mul,sub_eq_add_neg,Complex.exp_add,e,one_mul]
    rw [show -((Ω:ℂ)*β)=((-β*Ω:ℝ):ℂ) by push_cast;ring,Complex.ofReal_exp]
  have B:Complex.exp (b*β)=(Real.exp (β*Ω):ℂ):=by
    unfold b;rw [add_mul,Complex.exp_add,e,one_mul]
    rw [show (Ω:ℂ)*β=((β*Ω:ℝ):ℂ) by push_cast;ring,Complex.ofReal_exp]
  have W:Complex.ofReal (Real.exp (-β*Ω))*Complex.ofReal (Real.exp (β*Ω))=1:=by
    rw [←Complex.ofReal_mul,←Real.exp_add,show -β*Ω+β*Ω=0 by ring];simp
  have F:(fun t:ℝ=>matsPhase β n t*pairTime β Ω w t)=fun t:ℝ=>(w:ℂ)*(Complex.exp (a*t)+(Real.exp (-β*Ω):ℂ)*Complex.exp (b*t)):=by
    funext t
    have Pa:matsPhase β n t=Complex.exp (I*(ν:ℂ)*t):=by unfold matsPhase ν;congr 1;ring
    unfold pairTime a b;rw [Pa,sub_mul,sub_eq_add_neg,add_mul,Complex.exp_add,Complex.exp_add,neg_mul];ring
  rw [F,intervalIntegral.integral_const_mul,intervalIntegral.integral_add,intervalIntegral.integral_const_mul,exp_interval a an β,exp_interval b bn β,A,B]
  · have ab:a*b= -((Ω:ℂ)^2+(ν:ℂ)^2):=by unfold a b;ring_nf;simp [Complex.I_sq] <;>ring
    have c:1/b-1/a=(2*(Ω:ℂ))/((Ω:ℂ)^2+(ν:ℂ)^2):=by
      have nn:(Ω:ℂ)^2+(ν:ℂ)^2≠0:=by
        rw [←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_add];exact ofReal_ne_zero.mpr (show Ω^2+ν^2≠0 by positivity)
      field_simp [an,bn,nn,ab];unfold a b;ring_nf;simp [Complex.I_sq] <;>ring
    have h0:((Real.exp (-β*Ω):ℂ))*(((Real.exp (β*Ω):ℂ)-1)/b)=(1-(Real.exp (-β*Ω):ℂ))/b:=by
      rw [←mul_div_assoc,mul_sub,W,mul_one]
    rw [h0]
    have R:((w*(1-Real.exp (-β*Ω))*2*Ω/(Ω^2+(matsFreq β n)^2):ℝ):ℂ)=(w:ℂ)*(1-(Real.exp (-β*Ω):ℂ))*2*(Ω:ℂ)/((Ω:ℂ)^2+(ν:ℂ)^2):=by
      unfold ν;push_cast <;>ring
    rw [R]
    calc _=(w:ℂ)*(1-(Real.exp (-β*Ω):ℂ))*(1/b-1/a):=by ring
      _=_:=by rw [c];ring
  · exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
  · exact (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
theorem diagonal_matsubara {β:ℝ} (h:0<β) (n:ℤ) (v:ℝ):
    (∫t in (0:ℝ)..β,(v:ℂ)*matsPhase β n t)=if n=0 then ((β*v:ℝ):ℂ) else 0:=by
  by_cases z:n=0
  · subst n;simp [matsPhase,matsFreq] <;>ring
  · rw [if_neg z,intervalIntegral.integral_const_mul]
    have p:matsFreq β n≠0:=by unfold matsFreq;positivity
    have N:I*(matsFreq β n:ℂ)≠0:=mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr p)
    have E:(fun t:ℝ=>matsPhase β n t)=fun t:ℝ=>Complex.exp ((I*(matsFreq β n:ℂ))*t):=by funext t;unfold matsPhase;congr 1;ring
    rw [E,exp_interval _ N β]
    have B:=mats_period h n;unfold matsPhase at B
    rw [show I*(matsFreq β n:ℂ)*β=(β:ℂ)*I*(matsFreq β n:ℂ) by ring,B]
    simp
#print axioms pair_matsubara
#print axioms diagonal_matsubara
end AdS5CFT4.Gauge.FreeThermal

