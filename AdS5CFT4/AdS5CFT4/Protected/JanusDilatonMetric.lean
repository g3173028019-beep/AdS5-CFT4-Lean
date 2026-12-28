import AdS5CFT4.Moduli.RGWallGeometry

/-! Pure Einstein-dilaton Janus, with fixed S⁵ and zero three-forms.
The five-dimensional slice is actual unit-radius Lorentzian AdS4
in its Poincare chart, not flat Minkowski and not the half-BPS
S²×S² interface geometry. We use the same finite index type
and sign convention as the earlier flat RG wall but keep the
independent slice-height jets and all original Christoffel terms. -/
noncomputable section
namespace AdS5CFT4.Protected.DilatonJanus
open AdS5CFT4.Moduli.RGWall Real
open scoped BigOperators Topology
open Ix
abbrev I:=Ix
def q:Fin 4:=3
def dlt(i j:Fin 4):ℝ:=if i=j then 1 else 0
def metric(A z:ℝ):I→I→ℝ
 | r,r=>1
 | b i,b j=>if i=j then eta i*exp (2*A)/z^2 else 0
 | _,_=>0
def inverse(A z:ℝ):I→I→ℝ
 | r,r=>1
 | b i,b j=>if i=j then eta i*z^2/exp (2*A) else 0
 | _,_=>0
def jetU(A z d:ℝ):I→I→ℝ
 | b i,b j=>if i=j then 2*d*eta i*exp (2*A)/z^2 else 0
 | _,_=>0
def jetZ(A z:ℝ):I→I→ℝ
 | b i,b j=>if i=j then -2*eta i*exp (2*A)/z^3 else 0
 | _,_=>0
def coord(i:I)(f:ℝ→ℝ→ℝ)(u z:ℝ):ℝ:=
 match i with
 | r=>deriv (fun t=>f t z) u
 | b j=>if j=q then deriv (fun t=>f u t) z else 0
theorem actual_inverse(A z:ℝ)(hz:0<z)(a c:I):
  sum5 (fun k=>inverse A z a k*metric A z k c)=delta a c:=by
  cases a <;>cases c <;>simp [sum5,inverse,metric,delta,ite_mul,mul_ite]
  split_ifs with h
  · subst_vars
    rename_i i
    field_simp [(exp_pos (2*A)).ne',hz.ne']
    ring_nf
    rw [show eta i^2=1 by rw [pow_two,eta_sq]]
  · simp [h]
lemma actual_u {A:ℝ→ℝ}{u d:ℝ}(z:ℝ)(h:HasDerivAt A d u)(a c:I):
    HasDerivAt (fun t=>metric (A t) z a c) (jetU (A u) z d a c) u:=by
  cases a <;>cases c <;>simp only [metric,jetU]
  all_goals try split_ifs
  all_goals try exact hasDerivAt_const _ _
  apply ((((h.const_mul 2).exp).const_mul _).div_const (z^2)).congr_deriv
  ring
lemma actual_z (A:ℝ){z:ℝ}(hz:0<z)(a c:I):
    HasDerivAt (fun t=>metric A t a c) (jetZ A z a c) z:=by
  cases a <;>cases c <;>simp only [metric,jetZ]
  all_goals try split_ifs
  all_goals try exact hasDerivAt_const _ _
  have H:=hasDerivAt_pow 2 z
  apply ((hasDerivAt_const z _).fun_div H (pow_ne_zero _ hz.ne')).congr_deriv
  push_cast
  simp only [Nat.reduceSub,pow_one,zero_mul,zero_sub]
  field_simp [hz.ne'] <;>ring
def metricJet(A z d:ℝ)(i a c:I):ℝ:=
 match i with
 | r=>jetU A z d a c
 | b j=>if j=q then jetZ A z a c else 0
theorem actual_metric_jets {A:ℝ→ℝ}{u d z:ℝ}(h:HasDerivAt A d u)(hz:0<z)(i a c:I):
 coord i (fun t s=>metric (A t) s a c) u z=metricJet (A u) z d i a c:=by
  cases i <;>simp [coord,metricJet,(actual_u z h a c).deriv,(actual_z (A u) hz a c).deriv]
def christoffel(A:ℝ→ℝ)(u z:ℝ)(k a c:I):ℝ:=
  sum5 (fun p=>inverse (A u) z k p/2*
    (coord a (fun t s=>metric (A t) s p c) u z+
     coord c (fun t s=>metric (A t) s p a) u z-
     coord p (fun t s=>metric (A t) s a c) u z))
def sliceNum(k i j:Fin 4):ℝ:=
  -dlt k j*dlt i q-dlt k i*dlt j q+eta k*eta i*dlt i j*dlt k q
def symbol(A z d:ℝ):I→I→I→ℝ
 | r,b i,b j=>if i=j then -d*eta i*exp (2*A)/z^2 else 0
 | b i,r,b j | b i,b j,r=>if i=j then d else 0
 | b k,b i,b j=>sliceNum k i j/z
 | _,_,_=>0
theorem actual_symbols {A:ℝ→ℝ}{u d z:ℝ}(h:HasDerivAt A d u)(hz:0<z)(k a c:I):
  christoffel A u z k a c=symbol (A u) z d k a c:=by
  unfold christoffel
  simp only [actual_metric_jets h hz]
  cases k <;>cases a <;>cases c <;>
    simp [sum5,inverse,metricJet,jetU,jetZ,symbol,sliceNum,dlt,ite_mul,mul_ite,ite_div]
  all_goals repeat' split_ifs at *
  all_goals try subst_vars
  all_goals try simp_all [eta_sq]
  all_goals try field_simp [(exp_pos (2*A u)).ne',hz.ne']
  all_goals try ring
  all_goals try simp_all [eta_sq]
  all_goals try ring
  all_goals unfold eta
  all_goals split_ifs <;>simp
#print axioms actual_inverse
#print axioms actual_symbols
end AdS5CFT4.Protected.DilatonJanus
