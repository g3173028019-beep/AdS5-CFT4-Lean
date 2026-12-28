import Mathlib
/-! Correa–Maldacena–Sever 1203.1913 App.C:
actual complete elliptic integrals on the turning-point chart.
Use delta = complementary elliptic parameter, not modulus.
The diverging K integral is split into one elementary
singular primitive plus two uniformly bounded measured densities. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.WilsonFiniteLength

def q(d t:ℝ):ℝ:=Real.sin t^2+d*Real.cos t^2
def r(d t:ℝ):ℝ:=Real.sin t^2+d
def K(d:ℝ):ℝ:=∫t in (0:ℝ)..π/2,(Real.sqrt (q d t))⁻¹
def E(d:ℝ):ℝ:=∫t in (0:ℝ)..π/2,Real.sqrt (q d t)
def base(d t:ℝ):ℝ:=Real.cos t/Real.sqrt (r d t)
def A(d t:ℝ):ℝ:=(1-Real.cos t)/Real.sqrt (q d t)
def B(d t:ℝ):ℝ:=Real.cos t*((Real.sqrt (q d t))⁻¹-(Real.sqrt (r d t))⁻¹)
def A0(t:ℝ):ℝ:=Real.sin t/(1+Real.cos t)

lemma q_lower {d:ℝ}(D:0<d)(D1:d≤1)(t:ℝ):d≤q d t:=by
  unfold q
  nlinarith [Real.sin_sq_add_cos_sq t,mul_nonneg (sub_nonneg.mpr D1) (sq_nonneg (Real.sin t))]
lemma q_pos{d:ℝ}(D:0<d)(t:ℝ):0<q d t:=by
  by_cases hd:d≤1
  · exact D.trans_le (q_lower D hd t)
  · unfold q
    nlinarith [Real.sin_sq_add_cos_sq t,mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hd))) (sq_nonneg (Real.cos t))]
lemma r_pos{d:ℝ}(D:0<d)(t:ℝ):0<r d t:=by unfold r;positivity
lemma q_le_r {d:ℝ}(D:0≤d)(t:ℝ):q d t≤r d t:=by
  unfold q r
  nlinarith [Real.sin_sq_add_cos_sq t,mul_nonneg D (sq_nonneg (Real.sin t))]
lemma q_sin_lower{d:ℝ}(D:0≤d)(t:ℝ):Real.sin t^2≤q d t:=by unfold q;exact le_add_of_nonneg_right (mul_nonneg D (sq_nonneg _))
lemma r_lower{d:ℝ}(t:ℝ):d≤r d t:=by unfold r;nlinarith [sq_nonneg (Real.sin t)]

lemma split{d:ℝ}(D:0<d)(t:ℝ):
    (Real.sqrt (q d t))⁻¹=base d t+A d t+B d t:=by
  unfold base A B
  ring

lemma A_bound {d t:ℝ}(D:0<d)(T: t∈Ioc 0 (π/2)):
    0≤A d t ∧ A d t≤A0 t:=by
  have S:0<Real.sin t:=Real.sin_pos_of_pos_of_lt_pi T.1 (T.2.trans_lt (by linarith [Real.pi_pos]))
  have C:0≤Real.cos t:=Real.cos_nonneg_of_mem_Icc ⟨by linarith [T.1,Real.pi_pos],T.2⟩
  have Q:Real.sin t≤Real.sqrt (q d t):=by
    rw [←Real.sqrt_sq S.le]
    exact Real.sqrt_le_sqrt (q_sin_lower D.le t)
  have H:0≤1-Real.cos t:=by linarith [Real.cos_le_one t]
  unfold A A0
  constructor
  · positivity
  calc
    _≤(1-Real.cos t)/Real.sin t:=div_le_div_of_nonneg_left H S Q
    _=_:=by
      field_simp [S.ne',show 1+Real.cos t≠0 by positivity]
      nlinarith [Real.sin_sq_add_cos_sq t]

lemma B_bound {d t:ℝ}(D:0<d)(D1:d≤1)(T:t∈Ioc 0 (π/2)):
    0≤B d t ∧ B d t≤Real.sin t:=by
  have S:0<Real.sin t:=Real.sin_pos_of_pos_of_lt_pi T.1 (T.2.trans_lt (by linarith [Real.pi_pos]))
  have C:0≤Real.cos t:=Real.cos_nonneg_of_mem_Icc ⟨by linarith [T.1,Real.pi_pos],T.2⟩
  have Q:0<Real.sqrt (q d t):=Real.sqrt_pos.2 (q_pos D t)
  have R:0<Real.sqrt (r d t):=Real.sqrt_pos.2 (r_pos D t)
  have D2:0<Real.sqrt d:=Real.sqrt_pos.2 D
  have U:Real.sqrt d≤Real.sqrt (r d t):=Real.sqrt_le_sqrt (r_lower t)
  have V:Real.sin t≤Real.sqrt (q d t):=by
    rw [←Real.sqrt_sq S.le]
    exact Real.sqrt_le_sqrt (q_sin_lower D.le t)
  have W:Real.sqrt d≤Real.sqrt (q d t)+Real.sqrt (r d t):=U.trans (le_add_of_nonneg_left Q.le)
  have J:Real.sin t*(Real.sqrt d*Real.sqrt d)≤
      Real.sqrt (q d t)*(Real.sqrt (r d t)*(Real.sqrt (q d t)+Real.sqrt (r d t))):=by gcongr
  rw [←sq,Real.sq_sqrt D.le] at J
  have H:((Real.sqrt (q d t))⁻¹-(Real.sqrt (r d t))⁻¹)=
    d*Real.sin t^2/(Real.sqrt (q d t)*(Real.sqrt (r d t)*(Real.sqrt (q d t)+Real.sqrt (r d t)))):=by
    have Z:Real.sqrt (r d t)^2-Real.sqrt (q d t)^2=d*Real.sin t^2:=by
      rw [Real.sq_sqrt (r_pos D t).le,Real.sq_sqrt (q_pos D t).le]
      unfold q r
      linear_combination d*(Real.sin_sq_add_cos_sq t).symm
    field_simp [Q.ne',R.ne',show Real.sqrt (q d t)+Real.sqrt (r d t)≠0 by positivity]
    linear_combination Z
  have J':d*Real.sin t^2≤Real.sin t*(Real.sqrt (q d t)*(Real.sqrt (r d t)*(Real.sqrt (q d t)+Real.sqrt (r d t)))):=by
    calc _=Real.sin t*(Real.sin t*d):=by ring
         _≤_:=mul_le_mul_of_nonneg_left J S.le
  have L:0≤((Real.sqrt (q d t))⁻¹-(Real.sqrt (r d t))⁻¹):=by rw [H];positivity
  have M:((Real.sqrt (q d t))⁻¹-(Real.sqrt (r d t))⁻¹)≤Real.sin t:=by
    rw [H,div_le_iff₀ (by positivity)];exact J'
  unfold B
  constructor
  · positivity
  calc _≤1*((Real.sqrt (q d t))⁻¹-(Real.sqrt (r d t))⁻¹):=mul_le_mul_of_nonneg_right (Real.cos_le_one t) L
       _≤_:=by rw [one_mul];exact M

set_option maxHeartbeats 400000 in
lemma base_integral{d:ℝ}(D:0<d):
    (∫t in (0:ℝ)..π/2,base d t)=Real.arsinh ((Real.sqrt d)⁻¹):=by
  have P:0<Real.sqrt d:=Real.sqrt_pos.2 D
  have H(t:ℝ):HasDerivAt (fun x:ℝ=>Real.arsinh (Real.sin x/Real.sqrt d)) (base d t) t:=by
    have W:Real.sqrt (1+(Real.sin t/Real.sqrt d)^2)=Real.sqrt (r d t)/Real.sqrt d:=by
      rw [←Real.sqrt_div (r_pos D t).le]
      congr 1
      unfold r
      rw [div_pow,Real.sq_sqrt D.le]
      field_simp [D.ne']
      <;> ring
    have U:HasDerivAt (fun x:ℝ=>Real.sin x/Real.sqrt d) (Real.cos t/Real.sqrt d) t:=(Real.hasDerivAt_sin t).div_const (Real.sqrt d)
    have J:HasDerivAt (Real.arsinh ∘ (fun x:ℝ=>Real.sin x/Real.sqrt d))
        ((Real.sqrt (1+(Real.sin t/Real.sqrt d)^2))⁻¹*(Real.cos t/Real.sqrt d)) t:=
      (Real.hasDerivAt_arsinh (Real.sin t/Real.sqrt d)).comp t U
    change HasDerivAt (fun x:ℝ=>Real.arsinh (Real.sin x/Real.sqrt d)) _ t at J
    have V:((Real.sqrt (1+(Real.sin t/Real.sqrt d)^2))⁻¹*(Real.cos t/Real.sqrt d))=base d t:=by
      rw [W]
      unfold base
      field_simp [P.ne',(Real.sqrt_pos.2 (r_pos D t)).ne']
    rw [V] at J
    exact J
  have C:Continuous (base d):=by
    unfold base r
    exact Real.continuous_cos.div (Real.continuous_sqrt.comp ((Real.continuous_sin.pow 2).add continuous_const)) (fun t=>(Real.sqrt_pos.2 (r_pos D t)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>H t) (C.intervalIntegrable _ _)]
  simp [Real.sin_pi_div_two]

#print axioms A_bound
#print axioms B_bound
#print axioms base_integral
end AdS5CFT4.Localization.WilsonFiniteLength
