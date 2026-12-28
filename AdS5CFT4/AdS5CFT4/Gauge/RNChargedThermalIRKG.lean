import AdS5CFT4.Gauge.RNChargedThermalIRGeometry
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Actual charged Klein–Gordon operator of the selected homogeneous
scalar on the finite-temperature AdS₂×R³ inner chart.
The EF AdS₂ determinant is −1, frozen R³ factor is H³/L³ and
cancels in the homogeneous wave equation. We keep the real gauge
A_v=E(y−b) before covariant differentiation. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNChargedThermalIR
open Real Complex Matrix Filter Set
open AdS5CFT4.Gauge.RNVector.IR (radius2)
open scoped Topology BigOperators
abbrev X:=Fin 2→ℝ
def gram(f:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![-f,1;1,0]
def inv(f:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![0,1;1,f]
theorem actual_metric(f:ℝ):(gram f)*(inv f)=1 ∧ (gram f).det= -1:=by
  constructor
  · ext i j;fin_cases i <;>fin_cases j <;>
      norm_num [gram,inv,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ]
  · rw [Matrix.det_fin_two];simp [gram]
def metric(L b:ℝ)(x:X):Matrix (Fin 2) (Fin 2) ℝ:=gram (fIR L b (x 1))
def gauge(E b:ℝ)(x:X)(i:Fin 2):ℝ:=if i=0 then E*(x 1-b) else 0
def shift(x:X)(i:Fin 2)(t:ℝ):X:=fun j=>if j=i then x j+t else x j
def part(F:X→ℂ)(x:X)(i:Fin 2):ℂ:=deriv (fun t=>F (shift x i t)) 0
def Dc(E b q:ℝ)(F:X→ℂ)(x:X)(i:Fin 2):ℂ:=part F x i-I*(q*gauge E b x i:ℝ)*F x
def phase(s:ℂ)(v:ℝ):ℂ:=Complex.exp (s*(v:ℂ))
def wave(s:ℂ)(Q:ℝ→ℂ)(x:X):ℂ:=phase s (x 0)*Q (x 1)
def covFreq(E b q:ℝ)(s:ℂ)(y:ℝ):ℂ:=s-I*(q*E*(y-b):ℝ)

theorem phase_jet(s:ℂ)(v:ℝ):HasDerivAt (phase s) (s*phase s v) v:=by
  unfold phase
  apply (((hasDerivAt_id' v).ofReal_comp.const_mul s).cexp).congr_deriv
  simp
  ring
theorem actual_cov {Q:ℝ→ℂ}{P:ℂ}{x:X}(d:HasDerivAt Q P (x 1))
    (E b q:ℝ)(s:ℂ)(i:Fin 2):
    Dc E b q (wave s Q) x i=
      if i=0 then phase s (x 0)*covFreq E b q s (x 1)*Q (x 1)
      else phase s (x 0)*P:=by
  have A:HasDerivAt (phase s) (s*phase s (x 0)) (x 0+0):=by simpa using phase_jet s (x 0)
  have B:HasDerivAt Q P (x 1+0):=by simpa using d
  have J:deriv (fun t=>phase s (x 0+t)*Q (x 1)) 0=s*phase s (x 0)*Q (x 1):=
    ((A.comp_const_add (x 0) 0).mul_const _).deriv
  have K:deriv (fun t=>phase s (x 0)*Q (x 1+t)) 0=phase s (x 0)*P:=
    ((B.comp_const_add (x 1) 0).const_mul _).deriv
  fin_cases i <;>simp [Dc,part,wave,shift,gauge,J,K,covFreq] <;>push_cast <;>ring

def raised(L b E q:ℝ)(F:X→ℂ)(x:X)(i:Fin 2):ℂ:=
  ∑j:Fin 2,((metric L b x)⁻¹ i j:ℝ)*Dc E b q F x j

theorem actual_raised(L b E q:ℝ)(s:ℂ){Q:ℝ→ℂ}{P:ℂ}{x:X}
    (d:HasDerivAt Q P (x 1))(i:Fin 2):
    raised L b E q (wave s Q) x i=if i=0 then phase s (x 0)*P else
        phase s (x 0)*(covFreq E b q s (x 1)*Q (x 1)+(fIR L b (x 1):ℝ)*P):=by
  have IV:(metric L b x)⁻¹=inv (fIR L b (x 1)):=by
    apply Matrix.inv_eq_right_inv
    exact (actual_metric _).1
  unfold raised
  rw [IV]
  simp_rw [actual_cov d]
  fin_cases i <;>norm_num [Fin.sum_univ_succ,inv] <;>ring

def originalKG(L b E q m2:ℝ)(F:X→ℂ)(x:X):ℂ:=
  (∑i:Fin 2,Dc E b q (fun y=>raised L b E q F y i) x i)-(m2:ℂ)*F x

def radialOp(L b E q m2 y:ℝ)(s Q P PP:ℂ):ℂ:=
  (fIR L b y:ℝ)*PP+((2*y/radius2 L:ℝ)+2*covFreq E b q s y)*P-
    ((m2:ℂ)+I*(q*E:ℝ))*Q

/-- True local original covariant derivative operator. A local derivative
hypothesis is enough, so no fake extension of the physical horizon-to-UV
solution beyond its validity interval is needed. -/
theorem actual_radial(L b E q m2:ℝ)(s:ℂ){Q P:ℝ→ℂ}{x:X}{PP:ℂ}
    (dQ:∀ᶠ y in 𝓝 (x 1),HasDerivAt Q (P y) y)(dP:HasDerivAt P PP (x 1)):
    originalKG L b E q m2 (wave s Q) x=
      phase s (x 0)*radialOp L b E q m2 (x 1) s (Q (x 1)) (P (x 1)) PP:=by
  have dy:HasDerivAt Q (P (x 1)) (x 1):=dQ.self_of_nhds
  have T:HasDerivAt (phase s) (s*phase s (x 0)) (x 0+0):=by simpa using phase_jet s (x 0)
  have A:deriv (fun t=>raised L b E q (wave s Q) (shift x 0 t) 0) 0=
      s*phase s (x 0)*P (x 1):=by
    have J:=((T.comp_const_add (x 0) 0).mul_const (P (x 1))).deriv
    rw [←J]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [] with t
    have HH:HasDerivAt Q (P (x 1)) ((shift x 0 t) 1):=by simpa [shift] using dy
    have Jt:=actual_raised L b E q s HH 0
    simpa [shift] using Jt
  have covD:HasDerivAt (covFreq E b q s) (-I*(q*E:ℝ)) (x 1):=by
    unfold covFreq
    apply (((((hasDerivAt_id' (x 1)).sub_const b).const_mul (q*E)).ofReal_comp.const_mul I).const_sub s).congr_deriv
    push_cast;ring
  have fD:HasDerivAt (fun y=>((fIR L b y:ℝ):ℂ)) (2*x 1/radius2 L:ℝ) (x 1):=by
    unfold fIR
    apply ((((hasDerivAt_id' (x 1)).pow 2).sub_const (b^2)).div_const (radius2 L)).ofReal_comp.congr_deriv
    norm_num
  let R:=fun y=>covFreq E b q s y*Q y+(fIR L b y:ℝ)*P y
  let dr:=(-I*(q*E:ℝ))*Q (x 1)+covFreq E b q s (x 1)*P (x 1)+
      ((2*x 1/radius2 L:ℝ))*P (x 1)+(fIR L b (x 1):ℝ)*PP
  have RD:HasDerivAt R dr (x 1+0):=by
    simpa [R,dr,add_assoc] using (covD.fun_mul dy).fun_add (fD.fun_mul dP)
  have B:deriv (fun t=>raised L b E q (wave s Q) (shift x 1 t) 1) 0=phase s (x 0)*dr:=by
    rw [←((RD.comp_const_add (x 1) 0).const_mul (phase s (x 0))).deriv]
    apply Filter.EventuallyEq.deriv_eq
    have C:ContinuousAt (fun t:ℝ=>x 1+t) 0:=by fun_prop
    have E2:∀ᶠ t:ℝ in 𝓝 0, HasDerivAt Q (P (x 1+t)) (x 1+t):=
      C.tendsto.eventually (by simpa using dQ)
    filter_upwards [E2] with t ht
    simpa [shift,R] using actual_raised L b E q s (x:=shift x 1 t) (by simpa [shift] using ht) 1
  unfold originalKG
  rw [Fin.sum_univ_two]
  simp only [Dc,part,A,B,wave]
  rw [actual_raised L b E q s dy 0]
  simp [gauge,radialOp,covFreq,dr]
  push_cast
  ring

#print axioms actual_metric
#print axioms actual_cov
#print axioms actual_raised
#print axioms actual_radial
end AdS5CFT4.Gauge.RNChargedThermalIR
