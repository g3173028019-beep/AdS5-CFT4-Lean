import AdS5CFT4.SUSY.DISRieszLimit
import AdS5CFT4.SUSY.MarginalDescendantIterate
/-! Actual selected trace-free Fourier OPE directional jets. The
complex bilinear null polarization removes P² in the quadratic
momentum chart; the original scalar Riesz Fourier kernel already has
a genuine cutoff construction. No identification of a complex null
polarization with a timelike scattering target is made. -/
noncomputable section
namespace AdS5CFT4.SUSY.DIS
open Real Complex Filter Set MarginalDescendant
open scoped Topology BigOperators

def quadraticBilinear(q P:Fin 4→ℂ):ℂ:=∑i,q i*P i

theorem actual_null_momentum_chart(q P:Fin 4→ℂ)(Q d t:ℝ)
    (A:quadraticBilinear q q=(Q:ℂ))(B:quadraticBilinear q P=(d:ℂ))
    (N:quadraticBilinear P P=0):
    quadraticBilinear (fun i=>q i+(t:ℂ)*P i) (fun i=>q i+(t:ℂ)*P i)=(Q+2*d*t:ℝ):=by
  unfold quadraticBilinear at *
  calc
    _=∑i:Fin 4,(q i*q i+2*(t:ℂ)*(q i*P i)+(t:ℂ)^2*(P i*P i)):=by
      apply Finset.sum_congr rfl;intro i _;ring
    _=(∑i:Fin 4,q i*q i)+2*(t:ℂ)*(∑i:Fin 4,q i*P i)+(t:ℂ)^2*(∑i:Fin 4,P i*P i):=by
      simp only [Finset.sum_add_distrib,Finset.mul_sum]
    _=_:=by rw [A,B,N];push_cast;ring

def tensorOPECoeff(a:ℝ)(n:ℕ):ℝ:=
  Real.pi^2*Real.Gamma (2-a)/Real.Gamma a*(1/4:ℝ)^(a-2)*rise (2-a) n

def nullOPEJet(a Q d:ℝ)(n:ℕ)(t:ℝ):ℝ:=
  tensorOPECoeff a n*(-2*d)^n*(Q+2*d*t)^(a-2-(n:ℝ))

lemma actual_tensorOPECoeff_step(a:ℝ)(n:ℕ):
    tensorOPECoeff a (n+1)=tensorOPECoeff a n*(2-a+(n:ℝ)):=by
  unfold tensorOPECoeff
  rw [rise_succ]
  ring

theorem actual_nullOPEJet_zero(a Q d t:ℝ)(P:0<Q+2*d*t):
    nullOPEJet a Q d 0 t=scalarOPEFourier a (Q+2*d*t):=by
  unfold nullOPEJet tensorOPECoeff scalarOPEFourier
  rw [rise]
  simp only [pow_zero,Nat.cast_zero,sub_zero,mul_one]
  rw [div_rpow (by positivity :0≤Q+2*d*t) (by norm_num :0≤(4:ℝ))]
  rw [Real.div_rpow (by norm_num :0≤(1:ℝ)) (by norm_num :0≤(4:ℝ)),Real.one_rpow]
  ring

theorem actual_nullOPEJet_step(a Q d t:ℝ)(n:ℕ)(P:0<Q+2*d*t):
    HasDerivAt (nullOPEJet a Q d n) (nullOPEJet a Q d (n+1) t) t:=by
  have U:HasDerivAt (fun z:ℝ=>Q+2*d*z) (2*d) t:=by
    simpa using ((hasDerivAt_id t).const_mul (2*d)).const_add Q
  have J:=(U.rpow_const (p:=a-2-(n:ℝ)) (Or.inl P.ne')).const_mul
    (tensorOPECoeff a n*(-2*d)^n)
  convert J using 1
  · rfl
  · unfold nullOPEJet
    rw [actual_tensorOPECoeff_step]
    push_cast
    rw [pow_succ,show a-2-((n:ℝ)+1)=a-2-(n:ℝ)-1 by ring]
    ring

theorem actual_tensor_gamma_rise(a:ℝ)(A:a<2)(n:ℕ):
    Real.Gamma (2-a)*rise (2-a) n=Real.Gamma (2-a+n):=by
  induction n with
  | zero=>simp [rise]
  | succ n ih=>
    rw [rise_succ,←mul_assoc,ih]
    have N:2-a+(n:ℝ)≠0:=by positivity
    rw [show (2-a+((n+1:ℕ):ℝ))=2-a+n+1 by push_cast;ring,Real.Gamma_add_one N]
    ring

theorem actual_tensorOPECoeff_gamma(a:ℝ)(A:a<2)(n:ℕ):
    tensorOPECoeff a n=Real.pi^2*Real.Gamma (2-a+n)/Real.Gamma a*(1/4:ℝ)^(a-2):=by
  unfold tensorOPECoeff
  rw [←actual_tensor_gamma_rise a A n]
  ring

theorem actual_tensorOPECoeff_positive(a:ℝ)(A:0<a)(B:a<2)(n:ℕ):0<tensorOPECoeff a n:=by
  unfold tensorOPECoeff
  positivity [Gamma_pos_of_pos A,Gamma_pos_of_pos (show 0<2-a by linarith),rise_pos (show 0<2-a by linarith) n]

/-- At the even-spin null-polarized highest coefficient, d=P·q=Q/(2x)
reads the literal Bjorken x^{-s} factor and the actual scalar Fourier
virtuality power Q^{a−2}. The common physical forward matrix element
and Lorentzian dispersion/continuation are not supplied here. -/
theorem actual_Bjorken_nullJet(a Q x:ℝ)(n:ℕ)(N:Even n)(Q0:0<Q)(X:0<x):
    nullOPEJet a Q (Q/(2*x)) n 0=tensorOPECoeff a n*x⁻¹^n*Q^(a-2):=by
  unfold nullOPEJet
  rw [mul_zero,add_zero,show -2*(Q/(2*x))= -(Q/x) by ring]
  rw [N.neg_pow,div_pow,div_eq_mul_inv,←inv_pow]
  calc
    _=tensorOPECoeff a n*x⁻¹^n*(Q^n*Q^(a-2-(n:ℝ))):=by ring
    _=_:=by
      rw [←rpow_natCast Q n,←rpow_add Q0]
      congr 2
      ring

theorem actual_Bjorken_twist_two_external(tau Q x:ℝ)(n:ℕ)(N:Even n)(Q0:0<Q)(X:0<x):
    nullOPEJet (2-tau/2) Q (Q/(2*x)) n 0=
      tensorOPECoeff (2-tau/2) n*x⁻¹^n*Q^(-tau/2):=by
  rw [actual_Bjorken_nullJet _ _ _ _ N Q0 X,show (2-tau/2)-2= -tau/2 by ring]

#print axioms actual_null_momentum_chart
#print axioms actual_nullOPEJet_step
#print axioms actual_tensorOPECoeff_gamma
#print axioms actual_Bjorken_twist_two_external
end AdS5CFT4.SUSY.DIS
