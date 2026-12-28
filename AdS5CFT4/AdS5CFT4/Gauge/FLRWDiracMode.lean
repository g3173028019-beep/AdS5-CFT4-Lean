import AdS5CFT4.Gauge.FLRWDiracFrame
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
/-! Actual conformal weight three-halves of a massless Dirac mode
in four-dimensional FLRW. A real proper-time derivative of the
actual positive scale cancels the independently measured spin
connection. The remaining mode operator is exactly the flat one
in conformal time. Lorentzian gamma convention is (-+++). -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW.Dirac
open Matrix Complex
open scoped BigOperators
open AdS5CFT4.Gauge.FLRW
open AdS5CFT4.SUSY.SchurKK (Spin Mat)

def weight(a:ℝ):ℝ:=1/(a*Real.sqrt a)

theorem actual_weight_jet {a v:ℝ→ℝ}{t:ℝ}
    (ap:0<a t)(da:HasDerivAt a (v t) t):
    HasDerivAt (fun y=>weight (a y)) (-(3*v t/(2*a t))*weight (a t)) t:=by
  unfold weight
  have sn:0<Real.sqrt (a t):=Real.sqrt_pos.mpr ap
  have D:=da.fun_mul (da.sqrt ap.ne')
  apply ((hasDerivAt_const t (1:ℝ)).fun_div D (mul_ne_zero ap.ne' sn.ne')).congr_deriv
  field_simp [ap.ne',sn.ne']
  rw [Real.sq_sqrt ap.le]
  ring

def phase(ω k:ℝ)(η x:ℝ):ℂ:=Complex.exp (-Complex.I*(ω*η:ℝ)+Complex.I*(k*x:ℝ))
def amplitude(a η:ℝ→ℝ)(ω k:ℝ)(x:X4):ℂ:=
  (weight (a (x 0)):ℂ)*phase ω k (η (x 0)) (x 1)

def spinField(a η:ℝ→ℝ)(ω k:ℝ)(s:Spin→ℂ)(x:X4):Spin→ℂ:=amplitude a η ω k x•s
def coord(x:X4)(i:Ix4)(t:ℝ):X4:=fun j=>if j=i then t else x j
def gradient(P:X4→Spin→ℂ)(x:X4)(i:Ix4):Spin→ℂ:=
  fun b=>deriv (fun t=>P (coord x i t) b) (x i)

def modeCoeff(a v ω k:ℝ)(μ:Ix4):ℂ:=
  if μ=0 then -(3*(v:ℂ)/(2*(a:ℂ)))-Complex.I*(ω:ℂ)/(a:ℂ)
  else if μ=1 then Complex.I*(k:ℂ) else 0

theorem actual_phase_time {a η:ℝ→ℝ}{t:ℝ}(dη:HasDerivAt η (1/a t) t)(ω k x:ℝ):
    HasDerivAt (fun y=>phase ω k (η y) x)
      ((-Complex.I*(ω:ℂ)/(a t:ℂ))*phase ω k (η t) x) t:=by
  unfold phase
  have D:=((dη.const_mul ω).ofReal_comp.const_mul (-Complex.I)).add_const (Complex.I*(k*x:ℝ))
  apply D.cexp.congr_deriv
  push_cast
  ring

theorem actual_phase_space(ω k y x:ℝ):
    HasDerivAt (phase ω k y) (Complex.I*(k:ℂ)*phase ω k y x) x:=by
  unfold phase
  have D:=(((hasDerivAt_id' x).const_mul k).ofReal_comp.const_mul Complex.I).const_add
    (-Complex.I*(ω*y:ℝ))
  apply D.cexp.congr_deriv 
  push_cast
  ring

theorem actual_field_gradient {a v η:ℝ→ℝ}{x:X4}
    (ap:0<a (x 0))(da:HasDerivAt a (v (x 0)) (x 0))(dη:HasDerivAt η (1/a (x 0)) (x 0))
    (ω k:ℝ)(s:Spin→ℂ)(μ:Ix4):
    gradient (spinField a η ω k s) x μ=modeCoeff (a (x 0)) (v (x 0)) ω k μ•spinField a η ω k s x:=by
  ext b
  unfold gradient
  fin_cases μ
  · change deriv (fun t=>spinField a η ω k s (coord x 0 t) b) (x 0)=_
    have P:=((actual_weight_jet ap da).ofReal_comp.fun_mul (actual_phase_time dη ω k (x 1))).mul_const (s b)
    have E:(fun t=>spinField a η ω k s (coord x 0 t) b)=
        (fun t=>(weight (a t):ℂ)*phase ω k (η t) (x 1)*s b):=by
      funext t;simp [spinField,amplitude,coord]
    rw [E,P.deriv]
    simp [modeCoeff,spinField,amplitude]
    push_cast
    ring
  · change deriv (fun t=>spinField a η ω k s (coord x 1 t) b) (x 1)=_
    have P:=((actual_phase_space ω k (η (x 0)) (x 1)).const_mul (weight (a (x 0)):ℂ)).mul_const (s b)
    have E:(fun t=>spinField a η ω k s (coord x 1 t) b)=
        (fun t=>(weight (a (x 0)):ℂ)*phase ω k (η (x 0)) t*s b):=by
      funext t;simp [spinField,amplitude,coord]
    rw [E,P.deriv]
    simp [modeCoeff,spinField,amplitude]
    ring
  · change deriv (fun t=>spinField a η ω k s (coord x 2 t) b) (x 2)=_
    have E:(fun t=>spinField a η ω k s (coord x 2 t) b)=(fun _=>spinField a η ω k s x b):=by
      funext t;simp [spinField,amplitude,coord]
    rw [E,deriv_const];simp [modeCoeff]
  · change deriv (fun t=>spinField a η ω k s (coord x 3 t) b) (x 3)=_
    have E:(fun t=>spinField a η ω k s (coord x 3 t) b)=(fun _=>spinField a η ω k s x b):=by
      funext t;simp [spinField,amplitude,coord]
    rw [E,deriv_const];simp [modeCoeff]

def originalDirac(a v:ℝ→ℝ)(P:X4→Spin→ℂ)(x:X4):Spin→ℂ:=
  (∑μ:Ix4,(invFrame (a (x 0)) μ μ:ℂ)•(gamma μ*ᵥgradient P x μ))+
    contractedConnection (a (x 0)) (v (x 0))*ᵥP x

theorem true_conformal_mode {a v η:ℝ→ℝ}{x:X4}
    (ap:0<a (x 0))(da:HasDerivAt a (v (x 0)) (x 0))(dη:HasDerivAt η (1/a (x 0)) (x 0))
    (ω k:ℝ)(s:Spin→ℂ):
    originalDirac a v (spinField a η ω k s) x=
      ((-(Complex.I*(ω:ℂ))/(a (x 0):ℂ))•gamma 0+
        (Complex.I*(k:ℂ)/(a (x 0):ℂ))•gamma 1)*ᵥspinField a η ω k s x:=by
  unfold originalDirac
  rw [actual_contracted_connection ap.ne']
  simp_rw [actual_field_gradient ap da dη]
  norm_num [Fin.sum_univ_succ,modeCoeff,invFrame,scale,Matrix.mulVec_smul,Matrix.smul_mulVec,smul_smul]
  have N:(a (x 0):ℂ)≠0:=Complex.ofReal_ne_zero.mpr ap.ne'
  have E:((a (x 0):ℂ)⁻¹)*(Complex.I*(k:ℂ))=Complex.I*(k:ℂ)/(a (x 0):ℂ):=by
    field_simp [N]
  rw [E]
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec,sub_eq_add_neg]
  module

#print axioms actual_weight_jet
#print axioms actual_field_gradient
#print axioms true_conformal_mode
end AdS5CFT4.Gauge.FLRW.Dirac
