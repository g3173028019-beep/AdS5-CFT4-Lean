import AdS5CFT4.Moduli.D3ThermalGas
import AdS5CFT4.Gauge.FreeThermalNumberVariance
/-! Genuine radial hard-loop thermal measure at energy |p|. This is the
first, not third, momentum moment of actual massless occupation numbers.
Use exponential modes and ζ(2), and derive the fermionic factor one-half
from true Bose denominator subtraction. No thermal mass is input. -/
noncomputable section
namespace AdS5CFT4.Gauge.HTL
open Real Set MeasureTheory Filter AdS5CFT4.Gauge.FreeThermal

def bMom(k p:ℝ):ℝ:=p*nB k p
def fMom(k p:ℝ):ℝ:=p*nF k p
def mode(k:ℝ)(n:ℕ)(p:ℝ):ℝ:=p*exp (-(((n:ℝ)+1)*k*p))
theorem mode_integral {k:ℝ}(h:0<k)(n:ℕ):
    (∫p in Ioi (0:ℝ),mode k n p)=1/k^2*(1/((n:ℝ)+1)^2):=by
  have E:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=((n:ℝ)+1)*k) (by norm_num) (by positivity)
  norm_num [Real.Gamma_nat_eq_factorial] at E
  unfold mode
  rw [E]
  field_simp [h.ne',show (n:ℝ)+1≠0 by positivity] <;>ring

theorem mode_sum {k p:ℝ}(h:0<k)(hp:0<p):HasSum (fun n=>mode k n p) (bMom k p):=by
  let q:=exp (-(k*p))
  have q0:0<q:=exp_pos _
  have q1:q<1:=Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos h hp))
  have E(n:ℕ):p*q*q^n=mode k n p:=by
    unfold mode q
    rw [←Real.exp_natCast_mul,mul_assoc,←exp_add]
    congr 2;ring
  have A:=(hasSum_geometric_of_lt_one q0.le q1).mul_left (p*q)
  simp_rw [E] at A
  convert A using 1
  unfold bMom nB q
  rw [exp_neg]
  have x1:1<exp (k*p):=one_lt_exp_iff.mpr (mul_pos h hp)
  field_simp [(sub_pos.mpr x1).ne',show exp (k*p)≠0 from (exp_pos _).ne'] <;>ring

theorem bose_moment {k:ℝ}(h:0<k):
    (∫p in Ioi (0:ℝ),bMom k p)=Real.pi^2/(6*k^2):=by
  have S:HasSum (fun n:ℕ=>1/((n:ℝ)+1)^2) (Real.pi^2/6):=by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have I(n:ℕ):IntegrableOn (mode k n) (Ioi 0):=by
    apply Integrable.of_integral_ne_zero
    rw [mode_integral h];positivity
  have E(n:ℕ):(∫p in Ioi (0:ℝ),‖mode k n p‖)=1/k^2*(1/((n:ℝ)+1)^2):=by
    rw [←mode_integral h]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro p hp;change ‖mode k n p‖=mode k n p
    rw [Real.norm_of_nonneg];unfold mode;exact mul_nonneg hp.le (exp_pos _).le
  have A:=hasSum_integral_of_summable_integral_norm I (by simpa only [E] using (S.mul_left (1/k^2)).summable)
  have B:(∫p in Ioi (0:ℝ),(∑' n:ℕ,mode k n p))=∫p in Ioi (0:ℝ),bMom k p:=
    setIntegral_congr_fun measurableSet_Ioi (fun p hp=>(mode_sum h hp).tsum_eq)
  rw [B] at A
  simp only [mode_integral h] at A
  rw [A.unique (S.mul_left (1/k^2))];ring

theorem bose_integrable {k:ℝ}(h:0<k):IntegrableOn (bMom k) (Ioi 0):=by
  apply Integrable.of_integral_ne_zero;rw [bose_moment h];positivity

theorem fermi_decompose {k p:ℝ}(h:0<k)(hp:0<p):fMom k p=bMom k p-2*bMom (2*k) p:=by
  unfold fMom bMom nF nB
  rw [show exp (2*k*p)=exp (k*p)^2 by rw [sq,←exp_add];congr 1;ring]
  have A:1<exp (k*p):=one_lt_exp_iff.mpr (mul_pos h hp)
  rw [show exp (k*p)^2-1=(exp (k*p)-1)*(exp (k*p)+1) by ring]
  generalize exp (k*p)=X at A ⊢
  field_simp [(sub_pos.mpr A).ne',show X+1≠0 by linarith] <;>ring

theorem fermi_moment {k:ℝ}(h:0<k):
    (∫p in Ioi (0:ℝ),fMom k p)=Real.pi^2/(12*k^2):=by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun p hp=>fermi_decompose h hp),
      integral_sub (bose_integrable h) ((bose_integrable (by positivity :0<2*k)).const_mul 2),
      integral_const_mul,bose_moment h,bose_moment (by positivity :0<2*k)]
  ring

theorem fermi_integrable {k:ℝ}(h:0<k):IntegrableOn (fMom k) (Ioi 0):=by
  apply Integrable.of_integral_ne_zero;rw [fermi_moment h];positivity
/-- Genuine HTL on-shell measure d³p/[(2π)³ |p|] after angular integration.
The 2 gauge, 6 real scalar, and 4×2 Weyl degrees are explicit input from
actual N=4 field content, not the thermal mass. -/
def hardMeasure(T:ℝ):ℝ:=4*π/(2*π)^3*(∫p in Ioi (0:ℝ),(2+6)*bMom T⁻¹ p+(4*2)*fMom T⁻¹ p)
theorem hard_measure {T:ℝ}(Tp:0<T):hardMeasure T=T^2:=by
  have h:=inv_pos.mpr Tp
  rw [hardMeasure,integral_add ((bose_integrable h).const_mul _) ((fermi_integrable h).const_mul _),
    integral_const_mul,integral_const_mul,bose_moment h,fermi_moment h]
  field_simp [Real.pi_ne_zero,Tp.ne'];ring
#print axioms bose_moment
#print axioms fermi_moment
#print axioms hard_measure
end AdS5CFT4.Gauge.HTL
