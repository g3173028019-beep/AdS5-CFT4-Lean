import AdS5CFT4.Gauge.KerrHopfAction
import AdS5CFT4.Gauge.KerrExtremeClock
import AdS5CFT4.Gauge.KerrExtremeFixedJ
/-! Physical fixed-Hopf-charge Routhian of the reduced electric
sector. The sign flips because the canonical angular momentum,
rather than the potential, is held fixed. Actual near-horizon
electric coefficient is independently derived from original Kerr.
-/
noncomputable section
namespace AdS5CFT4.Gauge.KerrHopf
open Real
def electricDensity(T φ y b:ℝ):ℝ:=φ*y*b^2/(2*T)
def canonicalQ(T φ y b:ℝ):ℝ:=φ*y*b/T
theorem electric_jet {T φ y b:ℝ}(ht:0<T):
    HasDerivAt (electricDensity T φ y) (canonicalQ T φ y b) b:=by
  unfold electricDensity canonicalQ
  apply (((hasDerivAt_pow 2 b).const_mul (φ*y)).div_const (2*T)).congr_deriv
  norm_num
  ring
theorem actual_electric_density(A U V b:ℝ):
    volume A U V*(exp (V-A)*b)^2/2=electricDensity (exp A) (dilaton U V) (exp (2*V)) b:=by
  unfold volume electricDensity dilaton
  have E:exp (2*V)=(exp V)^2:=by rw [←Real.exp_natCast_mul];norm_num
  rw [show A+2*U+V=A+(2*U+V) by ring,Real.exp_sub,Real.exp_add,E]
  field_simp [(exp_pos A).ne'] <;>ring
theorem fixed_Q_exact {T φ y Q:ℝ}(ht:0<T)(hφ:0<φ)(hy:0<y):
    let b:=T*Q/(φ*y)
    canonicalQ T φ y b=Q ∧
    electricDensity T φ y b-Q*b= -T*Q^2/(2*φ*y):=by
  dsimp
  unfold canonicalQ electricDensity
  constructor <;> field_simp [ht.ne',hφ.ne',hy.ne'] <;>ring
def throatX(L u:ℝ):ℝ:=L^2*u
def throatY(L u:ℝ):ℝ:=L^2*KerrExtreme.fiberSq u
def throatR2Sq(L u:ℝ):ℝ:=L^2*KerrExtreme.radiusSq u
def throatPhi(L u:ℝ):ℝ:=throatX L u*sqrt (throatY L u)
def throatQ(L u w:ℝ):ℝ:=throatPhi L u*throatY L u*KerrExtreme.electric u w/throatR2Sq L u
theorem throatQsq {L u w:ℝ}(hl:0<L)(hu:0<u)(he:AdS5CFT4.Moduli.EqualSpin.nonext u w=0):
    throatQ L u w^2=16*L^6*KerrExtreme.jSq u:=by
  have Y:0<throatY L u:=by unfold throatY KerrExtreme.fiberSq;positivity
  unfold throatQ throatPhi
  simp only [div_pow,mul_pow]
  rw [sq_sqrt Y.le,KerrExtreme.actual_electric_sq hu he]
  unfold throatX throatY throatR2Sq KerrExtreme.fiberSq KerrExtreme.radiusSq KerrExtreme.jSq
  field_simp [hl.ne',hu.ne',show u+1≠0 by positivity,show 3*u+1≠0 by positivity] <;>ring
theorem throatQ_positive {L u w:ℝ}(hl:0<L)(hu:0<u)(hw:0<w):
    0<throatQ L u w:=by
  have E:0<KerrExtreme.electric u w:=by unfold KerrExtreme.electric KerrExtreme.shiftCoef;positivity [KerrExtreme.clock_pos hu]
  unfold throatQ throatPhi throatX throatY throatR2Sq KerrExtreme.fiberSq
  positivity [KerrExtreme.radius_pos hu]
theorem physical_Hopf_charge {L G u w:ℝ}(hl:0<L)(hg:0<G)(hu:0<u)(hw:0<w)
    (he:AdS5CFT4.Moduli.EqualSpin.nonext u w=0):
    π/(8*G)*throatQ L u w=π*L^3/(2*G)*sqrt (KerrExtreme.jSq u):=by
  have E:=throatQsq hl hu he
  have Q:throatQ L u w=4*L^3*sqrt (KerrExtreme.jSq u):=by
    have S:(4*L^3*sqrt (KerrExtreme.jSq u))^2=throatQ L u w^2:=by
      rw [E,mul_pow,mul_pow,sq_sqrt (KerrExtreme.jSq_pos hu).le]
      ring
    have P:=throatQ_positive hl hu hw
    have R:0<4*L^3*sqrt (KerrExtreme.jSq u):=by positivity [KerrExtreme.jSq_pos hu]
    exact (sq_eq_sq₀ R.le P.le).mp S |>.symm
  rw [Q]
  ring
#print axioms fixed_Q_exact
#print axioms throatQsq
#print axioms physical_Hopf_charge
end AdS5CFT4.Gauge.KerrHopf
