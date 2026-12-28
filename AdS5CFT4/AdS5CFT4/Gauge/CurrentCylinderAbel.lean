import AdS5CFT4.Gauge.CurrentCylinderMixedDictionary
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Actual Abel continuation of the selected charge projection.
Use dimensionless periodic time t of period one (physical
global τ=2π t). At ε>0 the geometric Wightman branch is absolutely
summable; integration against true Fourier waves is permissible.
This establishes Fourier-distribution tests, not a pointwise
limit at singular light-crossing times or all retarded channels. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentCylinder.Abel
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
def E(l n:ℕ):ℕ:=l+2+2*n
def char(k:ℤ)(t:ℝ):ℂ:=Complex.exp ((k:ℂ)*(2*(Real.pi:ℂ)*I)*t)
def z(sign:ℤ)(e t:ℝ):ℂ:=(Real.exp (-e):ℂ)*char sign t
def kernel(A e:ℝ)(l:ℕ)(sign:ℤ)(t:ℝ):ℂ:=(A:ℂ)*z sign e t^(l+2)/(1-z sign e t^2)
def term(A e:ℝ)(l n:ℕ)(sign:ℤ)(t:ℝ):ℂ:=
    (A*Real.exp (-e)^E l n:ℝ)*char (sign*(E l n:ℤ)) t
lemma char_add(k j:ℤ)(t:ℝ):char k t*char j t=char (k+j) t:=by
  unfold char;rw [←Complex.exp_add];push_cast;congr 1;ring
lemma char_pow(k:ℤ)(n:ℕ)(t:ℝ):char k t^n=char (k*n) t:=by
  induction n with
  | zero=>simp [char]
  | succ n ih=>
    rw [pow_succ,ih,char_add]
    push_cast
    congr 1
    ring
lemma char_norm(k:ℤ)(t:ℝ):‖char k t‖=1:=by
  unfold char;rw [Complex.norm_exp];simp [Complex.mul_re,Complex.mul_im]
lemma char_mean(k:ℤ):(∫t in (0:ℝ)..1,char k t)=if k=0 then 1 else 0:=by
  by_cases hk:k=0
  · subst k;simp [char]
  · rw [if_neg hk]
    have h:(k:ℂ)*(2*(Real.pi:ℂ)*I)≠0:=by
      exact mul_ne_zero (Int.cast_ne_zero.mpr hk)
        (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
    unfold char
    rw [integral_exp_mul_complex h]
    simp only [Complex.ofReal_one,mul_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
      exp_int_mul_two_pi_mul_I,sub_self,zero_div]
lemma term_norm(A e:ℝ)(l n:ℕ)(sign:ℤ)(t:ℝ):
    ‖term A e l n sign t‖=|A| *Real.exp (-e)^E l n:=by
  unfold term
  rw [norm_mul,char_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos (Real.exp_pos _) _)]
lemma actual_geometric {e:ℝ}(ep:0<e)(A:ℝ)(l:ℕ)(sign:ℤ)(t:ℝ):
    HasSum (fun n=>term A e l n sign t) (kernel A e l sign t):=by
  have Z:‖z sign e t‖<1:=by
    unfold z
    rw [norm_mul,char_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have Z2:‖z sign e t^2‖<1:=by rw [norm_pow];nlinarith [norm_nonneg (z sign e t)]
  have H:=(hasSum_geometric_of_norm_lt_one Z2).mul_left ((A:ℂ)*z sign e t^(l+2))
  convert H using 1
  · funext n
    unfold term E z
    push_cast
    rw [←pow_mul]
    calc
      _=(A:ℂ)*(Complex.exp (-(e:ℂ))*char sign t)^(l+2+2*n):=by
        rw [mul_pow,char_pow]
        push_cast
        ring
      _=_:=by rw [pow_add];ring
  · unfold kernel;rw [div_eq_mul_inv]

def moment(A e:ℝ)(l:ℕ)(sign k:ℤ):ℂ:=
    ∫t in (0:ℝ)..1,kernel A e l sign t*char (-k) t
lemma actual_term_moment(A e:ℝ)(l n:ℕ)(sign k:ℤ):
    (∫t in (0:ℝ)..1,term A e l n sign t*char (-k) t)=
      if sign*(E l n:ℤ)=k then (A*Real.exp (-e)^E l n:ℝ) else 0:=by
  unfold term
  simp_rw [mul_assoc,char_add]
  rw [intervalIntegral.integral_const_mul,char_mean]
  by_cases h:sign*(E l n:ℤ)=k
  · simp [h]
  · have hz:sign*(E l n:ℤ)+ -k≠0:=by intro H;apply h;omega
    simp [h,hz]

theorem literal_Abel_moment {e:ℝ}(ep:0<e)(A:ℝ)(l:ℕ)(sign k:ℤ):
    moment A e l sign k=∑'n:ℕ,if sign*(E l n:ℤ)=k then ((A*Real.exp (-e)^E l n:ℝ):ℂ) else 0:=by
  let μ:=volume.restrict (Ioc (0:ℝ) 1)
  let f:=fun (n:ℕ) (t:ℝ)=>term A e l n sign t*char (-k) t
  have N(n:ℕ)(t:ℝ):‖f n t‖=|A| *Real.exp (-e)^E l n:=by
    unfold f;rw [norm_mul,char_norm,mul_one,term_norm]
  have I(n:ℕ):Integrable (f n) μ:=by
    have M:Measurable (f n):=by unfold f term char;fun_prop
    apply (integrable_const (|A| *Real.exp (-e)^E l n)).mono' M.aestronglyMeasurable
    exact Eventually.of_forall fun t=>(N n t).le
  have B(n:ℕ):(∫t,‖f n t‖ ∂μ)=|A| *Real.exp (-e)^E l n:=by
    simp_rw [N];simp [μ]
  have Sum:Summable (fun n:ℕ=>|A| *Real.exp (-e)^E l n):=
    (AdS5CFT4.Gauge.CurrentCylinder.weight_geometric (Real.exp_pos (-e))
      (Real.exp_lt_one_iff.mpr (by linarith : -e<0)) |A| l).summable
  have T:Summable (fun n:ℕ=>∫t,‖f n t‖ ∂μ):=by simpa only [B] using Sum
  have S(t:ℝ):kernel A e l sign t*char (-k) t=∑'n,f n t:=
    ((actual_geometric ep A l sign t).mul_right (char (-k) t)).tsum_eq.symm
  unfold moment
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫t,kernel A e l sign t*char (-k) t ∂μ)=_
  rw [funext S,←integral_tsum_of_summable_integral_norm I T]
  congr 1;funext n
  rw [←intervalIntegral.integral_of_le zero_le_one]
  by_cases h:sign*(E l n:ℤ)=k <;> simpa [f,h] using actual_term_moment A e l n sign k

#print axioms actual_geometric
#print axioms literal_Abel_moment
end AdS5CFT4.Gauge.CurrentCylinder.Abel
