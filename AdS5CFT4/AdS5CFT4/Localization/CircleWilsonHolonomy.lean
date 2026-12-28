import AdS5CFT4.Localization.CircleReduction
/-! # Genuine compact holonomy coordinate and dual-period test
The Abelian field has unit electric charge. A smooth winding gauge
function g_n(t)=exp(i·2πnt/L) is literally L-periodic and its
logarithmic derivative shifts A3 by 2πn/L. The actual Wilson
integral identifies precisely these shifts. For the dual photon,
Dirac flux quantization ∫F=2πn in the same charge convention is
the independent global physical input: the actual topological
phase under σ→σ+δ is exp(i n δ), invariant for all integer fluxes
iff δ∈2πℤ. No non-Abelian global line-lattice completion is inferred.
-/
noncomputable section
open Complex MeasureTheory
open scoped Interval
namespace AdS5CFT4.Localization.CircleWilsonHolonomy

def phase(x:ℝ):ℂ:=Complex.exp (Complex.I*(x:ℂ))
def shift(L:ℝ)(n:ℤ):ℝ:=2*Real.pi*n/L
def gauge(L:ℝ)(n:ℤ)(t:ℝ):ℂ:=phase (shift L n*t)
theorem phase_add(a b:ℝ):phase (a+b)=phase a*phase b:=by
  unfold phase
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]
theorem phase_neg(a:ℝ):phase (-a)=(phase a)⁻¹:=by
  unfold phase
  rw [Complex.ofReal_neg,mul_neg,Complex.exp_neg]
theorem phase_period(n:ℤ):phase (2*Real.pi*n)=1:=by
  unfold phase
  have H:Complex.I*((2*Real.pi*n:ℝ):ℂ)=(n:ℂ)*(2*Real.pi*Complex.I):=by push_cast;ring
  rw [H,Complex.exp_int_mul_two_pi_mul_I]
theorem phase_nonzero(a:ℝ):phase a≠0:=Complex.exp_ne_zero _
theorem actual_periodic{L:ℝ}(L0:0<L)(n:ℤ):Function.Periodic (gauge L n) L:=by
  intro t
  unfold gauge
  rw [mul_add,phase_add,shift,div_mul_cancel₀ _ L0.ne',phase_period,mul_one]
theorem actual_gauge_derivative(L:ℝ)(n:ℤ)(t:ℝ):
    HasDerivAt (gauge L n) (Complex.I*(shift L n:ℂ)*gauge L n t) t:=by
  unfold gauge phase
  have H:=(((((hasDerivAt_id' t).const_mul (shift L n)).ofReal_comp).const_mul Complex.I)).cexp
  simpa [Complex.ofReal_mul,mul_assoc,mul_comm,mul_left_comm] using H
def logarithmicShift(L:ℝ)(n:ℤ)(t:ℝ):ℂ:=
  -Complex.I*deriv (gauge L n) t/(gauge L n t)
theorem gauge_shift(L:ℝ)(n:ℤ)(t:ℝ):logarithmicShift L n t=(shift L n:ℂ):=by
  unfold logarithmicShift
  rw [(actual_gauge_derivative L n t).deriv,←mul_assoc,←mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul,
    mul_div_cancel_right₀ _ (show gauge L n t≠0 from phase_nonzero _)]
def holonomy(L a:ℝ):ℂ:=phase (∫_ in (0:ℝ)..L,a)
theorem actual_holonomy(L a:ℝ):holonomy L a=phase (L*a):=by
  simp [holonomy,intervalIntegral.integral_const,smul_eq_mul]

theorem phase_equal(a b:ℝ):phase a=phase b↔∃n:ℤ,a=b+2*Real.pi*n:=by
  unfold phase
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n,H⟩
    refine ⟨n,?_⟩
    have E:=congrArg Complex.im H
    simp [Complex.mul_im,Complex.add_im] at E
    linarith
  · rintro ⟨n,rfl⟩
    refine ⟨n,?_⟩
    push_cast;ring

theorem exact_wilson_period{L:ℝ}(L0:0<L)(a b:ℝ):
    holonomy L a=holonomy L b↔∃n:ℤ,a=b+shift L n:=by
  rw [actual_holonomy,actual_holonomy,phase_equal]
  constructor
  · rintro ⟨n,E⟩
    refine ⟨n,?_⟩
    unfold shift
    have T:(a-b)*L=2*Real.pi*n:=by linarith [E]
    have Q: a-b=2*Real.pi*n/L:=(eq_div_iff L0.ne').2 T
    linarith
  · rintro ⟨n,rfl⟩
    refine ⟨n,?_⟩
    unfold shift
    field_simp [L0.ne']
    <;>ring

def flux(n:ℤ):ℝ:=2*Real.pi*n
def dualShiftPhase(n:ℤ)(δ:ℝ):ℂ:=phase (δ*flux n/(2*Real.pi))
theorem flux_phase(n:ℤ)(δ:ℝ):dualShiftPhase n δ=phase (δ*n):=by
  unfold dualShiftPhase flux
  congr 1
  field_simp [Real.pi_ne_zero]
theorem exact_dual_period(δ:ℝ):
    (∀n:ℤ,dualShiftPhase n δ=1)↔∃k:ℤ,δ=2*Real.pi*k:=by
  constructor
  · intro H
    have E:=H 1
    rw [flux_phase,Int.cast_one,mul_one,←phase_period 0,phase_equal] at E
    simpa using E
  · rintro ⟨k,rfl⟩ n
    rw [flux_phase,show (2*Real.pi*(k:ℝ))*(n:ℝ)=2*Real.pi*((k*n:ℤ):ℝ) by push_cast;ring,phase_period]

#print axioms actual_periodic
#print axioms gauge_shift
#print axioms exact_wilson_period
#print axioms exact_dual_period
end AdS5CFT4.Localization.CircleWilsonHolonomy
