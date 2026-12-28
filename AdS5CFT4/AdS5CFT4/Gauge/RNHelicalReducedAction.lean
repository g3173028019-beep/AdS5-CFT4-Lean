import AdS5CFT4.Gauge.RNHelicalCrossWork
import AdS5CFT4.Gauge.RNHelicalCS
/-! True independent check of the reduced two-dimensional action
and its Euler rows. The Einstein KK kinetic term is the explicit
physical reduction input (NOP arXiv:0911.0679 eqs.3.7–3.8); actual
original Maxwell mixing and exterior-CS coefficient are derived
in the preceding leaves. The transverse mode is a real helical
quadrature, so the mass term uses the same signed k. Poincare
AdS2 volume w=ell²/z²; w*g^{tt}=−1,w*g^{zz}=1. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNHelical
open Real Complex
def stueck(h2 ht:ℂ)(k:ℝ):ℂ:=h2-I*(k:ℂ)*ht
theorem stueck_gauge(h2 ht dpar:ℂ)(k:ℝ):
    stueck (h2+I*(k:ℂ)*dpar) (ht+dpar) k=stueck h2 ht k:=by unfold stueck;ring
theorem stueck_mass(h:ℂ)(k:ℝ):‖stueck 0 h k‖^2=k^2*‖h‖^2:=by
  unfold stueck
  simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]
def reducedAction(w k s E a av ar ht hr dtHR drHT:ℝ):ℝ:=
  (av^2-ar^2)/2-w*(k^2+s)*a^2/2+E*a*(dtHR-drHT)+
    (dtHR-drHT)^2/(2*w)+k^2*(ht^2-hr^2)/2
def localK(w dtHR drHT:ℝ):ℝ:=(dtHR-drHT)/w
def reducedVariation(w k s E a av ar ht hr dtHR drHT f fv fr t r tr rt:ℝ):ℝ:=
  av*fv-ar*fr+(-w*(k^2+s)*a+E*(dtHR-drHT))*f+
    k^2*ht*t-k^2*hr*r+(E*a+localK w dtHR drHT)*(tr-rt)
theorem first_variation {w:ℝ}(wp:0<w)(k s E a av ar ht hr dtHR drHT f fv fr t r tr rt:ℝ):
    HasDerivAt (fun ε=>reducedAction w k s E (a+ε*f) (av+ε*fv) (ar+ε*fr)
      (ht+ε*t) (hr+ε*r) (dtHR+ε*tr) (drHT+ε*rt))
      (reducedVariation w k s E a av ar ht hr dtHR drHT f fv fr t r tr rt) 0:=by
  let C0:=reducedAction w k s E a av ar ht hr dtHR drHT
  let C1:=reducedVariation w k s E a av ar ht hr dtHR drHT f fv fr t r tr rt
  let C2:=reducedAction w k s E f fv fr t r tr rt
  have P(ε:ℝ):reducedAction w k s E (a+ε*f) (av+ε*fv) (ar+ε*fr)
      (ht+ε*t) (hr+ε*r) (dtHR+ε*tr) (drHT+ε*rt)=C0+ε*C1+ε^2*C2:=by
    unfold C0 C1 C2 reducedAction reducedVariation localK
    ring
  simp_rw [P]
  apply ((((hasDerivAt_id' (0:ℝ)).mul_const C1).const_add C0).fun_add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const C2)).congr_deriv
  norm_num
  rfl
theorem scalar_EL {w k s E a avv arr dtHR drHT:ℝ}(wp:0<w):
    (-w*(k^2+s)*a+E*(dtHR-drHT))-avv+arr=0 ↔
      (-avv+arr)/w-(k^2+s)*a+E*localK w dtHR drHT=0:=by
  unfold localK
  constructor <;>intro H
  · field_simp [wp.ne']
    linarith
  · field_simp [wp.ne'] at H
    linarith
/-- Exact derivative of the two vector EL rows. We keep actual
derivatives of the original amplitudes, not independent arbitrary
second-derivative symbols. The dual K forms the same coupled curl
equation as NOP (3.9); no inverse at zero spatial momentum. -/
theorem dualized_vector_EL {k E w:ℝ}(wp:0<w)
    (a K hT hR:ℝ→ℝ→ℝ)(t r av ar att arr Kt Kr Ktt Krr htR hrT:ℝ)
    (A:HasDerivAt (fun s=>a s r) av t)(B:HasDerivAt (a t) ar r)
    (C:HasDerivAt (fun s=>K s r) Kt t)(D:HasDerivAt (K t) Kr r)
    (A2:HasDerivAt (deriv (fun s=>a s r)) att t)(B2:HasDerivAt (deriv (a t)) arr r)
    (C2:HasDerivAt (deriv (fun s=>K s r)) Ktt t)(D2:HasDerivAt (deriv (K t)) Krr r)
    (T:HasDerivAt (hT t) hrT r)(R:HasDerivAt (fun s=>hR s r) htR t)
    (Korig:K t r=localK w htR hrT)
    (ELt:∀s:ℝ,k^2*hT t s+deriv (fun u=>K t u+E*a t u) s=0)
    (ELr:∀s:ℝ,-k^2*hR s r-deriv (fun u=>K u r+E*a u r) s=0)
    (REGt:∀s:ℝ,DifferentiableAt ℝ (K t) s ∧ DifferentiableAt ℝ (a t) s)
    (REGr:∀s:ℝ,DifferentiableAt ℝ (fun u=>K u r) s ∧ DifferentiableAt ℝ (fun u=>a u r) s):
    E*((-att+arr)/w)+(-Ktt+Krr)/w-k^2*K t r=0:=by
  have Ft:(fun s=>k^2*hT t s+(deriv (K t) s+E*deriv (a t) s))=(fun _=>0):=by
    funext s
    have G:=ELt s
    have H:=(((REGt s).1.hasDerivAt).fun_add (((REGt s).2.hasDerivAt).const_mul E)).deriv
    rw [H] at G
    exact G
  have Fr:(fun s=> -k^2*hR s r-(deriv (fun u=>K u r) s+E*deriv (fun u=>a u r) s))=(fun _=>0):=by
    funext s
    have G:=ELr s
    have H:=(((REGr s).1.hasDerivAt).fun_add (((REGr s).2.hasDerivAt).const_mul E)).deriv
    rw [H] at G
    exact G
  have P:=(((T.const_mul (k^2)).fun_add (D2.fun_add (B2.const_mul E))).deriv)
  rw [Ft,deriv_const] at P
  have Q:=(((R.const_mul (-k^2)).fun_sub (C2.fun_add (A2.const_mul E))).deriv)
  rw [Fr,deriv_const] at Q
  rw [Korig]
  unfold localK
  field_simp [wp.ne']
  linear_combination -P-Q
#print axioms first_variation
#print axioms scalar_EL
#print axioms dualized_vector_EL
end AdS5CFT4.Gauge.RNHelical
