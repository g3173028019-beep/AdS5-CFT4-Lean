import AdS5CFT4.Moduli.WeakThermalMoments
import AdS5CFT4.Moduli.D3ThermalProbeWeakGas

/-! Actual one-loop massive N=4 W multiplet thermal determinant,
differentiated with respect to mass squared z. The right derivative
at z=0 is controlled by an integrable first Bose/Fermi moment.
The massive short-multiplet thermal counting is an explicit
perturbative physical input, not a nonperturbative thermal potential. -/
noncomputable section
namespace AdS5CFT4.Moduli.WeakThermal
open Real MeasureTheory Set Filter
open scoped Topology

def E(z p:ℝ):ℝ:=sqrt (z+p^2)
def q(k z p:ℝ):ℝ:=exp (-k*E z p)
def occB(q:ℝ):ℝ:=q/(1-q)
def occF(q:ℝ):ℝ:=q/(1+q)
def pressureIntegrand(k z p:ℝ):ℝ:=
    p^2*(8*(-log (1-q k z p))+8*log (1+q k z p))
def pressure(k z:ℝ):ℝ:=1/(2*π^2*k)*∫p in Ioi (0:ℝ),pressureIntegrand k z p
def slope(k z p:ℝ):ℝ:= -4*k*(p^2/E z p)*(occB (q k z p)+occF (q k z p))

theorem matches_literal_pressure(k m:ℝ):
    pressure k (m^2)=ThermalProbe.Weak.freePressure k m:=rfl

theorem E_pos {z p:ℝ}(zp:0≤z)(pp:0<p):0<E z p:=by unfold E;positivity
theorem E_ge {z p:ℝ}(zp:0≤z)(pp:0≤p):p≤E z p:=by
  unfold E
  exact (sqrt_sq pp).symm.le.trans (sqrt_le_sqrt (by linarith))

theorem q_bounds {k z p:ℝ}(kp:0<k)(zp:0≤z)(pp:0<p):
    0<q k z p ∧ q k z p<1 ∧ q k z p≤exp (-k*p):=by
  unfold q
  refine ⟨exp_pos _,exp_lt_one_iff.mpr (by nlinarith only [mul_pos kp (E_pos zp pp)]),?_⟩
  exact exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left (E_ge zp pp.le) kp.le])

theorem actual_integrand_jet {k z p:ℝ}(kp:0<k)(zp:0≤z)(pp:0<p):
    HasDerivAt (fun t=>pressureIntegrand k t p) (slope k z p) z:=by
  have Ez:E z p>0:=E_pos zp pp
  have R:0<z+p^2:=by positivity
  have J:HasDerivAt (fun t:ℝ=>E t p) (1/(2*E z p)) z:=by
    simpa [E] using (((hasDerivAt_id z).add_const (p^2)).sqrt R.ne')
  have Q:HasDerivAt (fun t:ℝ=>q k t p) ((-k/(2*E z p))*q k z p) z:=by
    convert (J.const_mul (-k)).exp using 1 <;>simp [q] <;>ring
  obtain ⟨qp,qlt,_⟩:=q_bounds kp zp pp
  have B:=((Q.const_sub 1).log (sub_pos.mpr qlt).ne').fun_neg.const_mul 8
  have F:=((Q.const_add 1).log (by positivity : 1+q k z p≠0)).const_mul 8
  unfold pressureIntegrand
  apply ((B.fun_add F).const_mul (p^2)).congr_deriv
  unfold slope occB occF
  field_simp [Ez.ne',(sub_pos.mpr qlt).ne',show 1+q k z p≠0 by positivity] <;>ring

theorem occupation_identity {k p:ℝ}(kp:0<k)(pp:0<p):
    p*occB (exp (-k*p))=bose1 k p ∧ p*occF (exp (-k*p))=fermi1 k p:=by
  unfold occB occF bose1 fermi1
  rw [show -k*p= -(k*p) by ring,exp_neg]
  have H:1<exp (k*p):=one_lt_exp_iff.mpr (mul_pos kp pp)
  constructor <;> field_simp [show exp (k*p)≠0 from (exp_pos _).ne',
    (sub_pos.mpr H).ne',show exp (k*p)+1≠0 by positivity] <;>ring

theorem occB_mono {u v:ℝ}(up:0≤u)(h:u≤v)(vl:v<1):occB u≤occB v:=by
  unfold occB
  exact (div_le_div_iff₀ (by linarith) (sub_pos.mpr vl)).mpr (by nlinarith only [h])
theorem occF_mono {u v:ℝ}(up:0≤u)(h:u≤v):occF u≤occF v:=by
  unfold occF
  exact (div_le_div_iff₀ (by positivity) (by linarith)).mpr (by nlinarith only [h])

theorem slope_zero {k p:ℝ}(kp:0<k)(pp:0<p):
    slope k 0 p= -4*k*(bose1 k p+fermi1 k p):=by
  have R:E 0 p=p:=by unfold E;simp [sqrt_sq pp.le]
  have Q:q k 0 p=exp (-k*p):=by unfold q;rw [R]
  obtain ⟨B,F⟩:=occupation_identity kp pp
  unfold slope
  rw [R,Q,show p^2/p=p by field_simp [pp.ne'],mul_assoc,mul_add,B,F]

theorem slope_dominates {k z p:ℝ}(kp:0<k)(zp:0≤z)(pp:0<p):
    0≤ -slope k z p ∧ |slope k z p|≤4*k*(bose1 k p+fermi1 k p):=by
  obtain ⟨qp,qlt,Q⟩:=q_bounds kp zp pp
  let w:=exp (-k*p)
  have wp:0<w:=exp_pos _
  have wl:w<1:=exp_lt_one_iff.mpr (by nlinarith only [mul_pos kp pp])
  have E0:=E_pos zp pp
  have P:p^2/E z p≤p:=(div_le_iff₀ E0).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left (E_ge zp pp.le) pp.le])
  have B:=occB_mono qp.le Q wl
  have F:=occF_mono qp.le Q
  have b0:0≤occB (q k z p):=div_nonneg qp.le (sub_pos.mpr qlt).le
  have f0:0≤occF (q k z p):=div_nonneg qp.le (by positivity)
  have W:0≤occB w+occF w:=(add_nonneg b0 f0).trans (add_le_add B F)
  have L:0≤ -slope k z p:=by
    unfold slope
    have H:0≤4*k*(p^2/E z p)*(occB (q k z p)+occF (q k z p)):=by positivity
    linarith
  refine ⟨L,?_⟩
  rw [abs_of_nonpos (neg_nonneg.mp L)]
  unfold slope
  obtain ⟨B0,F0⟩:=occupation_identity kp pp
  have U:p^2/E z p*(occB (q k z p)+occF (q k z p))≤p*(occB w+occF w):=
    (mul_le_mul_of_nonneg_left (add_le_add B F) (by positivity)).trans
    (mul_le_mul_of_nonneg_right P W)
  change -(-4*k*(p^2/E z p)*(occB (q k z p)+occF (q k z p)))≤_
  have T:=mul_le_mul_of_nonneg_left U (show 0≤4*k by positivity)
  unfold w at T
  rw [mul_add p,B0,F0] at T
  linarith

#print axioms actual_integrand_jet
#print axioms slope_zero
#print axioms slope_dominates
end AdS5CFT4.Moduli.WeakThermal
