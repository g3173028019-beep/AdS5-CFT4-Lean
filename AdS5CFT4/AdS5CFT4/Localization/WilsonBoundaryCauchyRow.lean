import AdS5CFT4.Localization.WilsonBoundaryStrongLimit
/-! Independent real Cauchy log average needed to evaluate the
boundary-layer constant, rather than assuming Binet's formula.
Integrate its nonnegative derivative with respect to the source
scale and use the elementary full rational half-line integral. -/
noncomputable section
open Real Complex Set MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryDressing

def cauchyWeight(a q:ℝ):ℝ:=2*a/(π*(q^2+a^2))
def row(q t:ℝ):ℝ:=2*q^2/(t*(t^2+q^2))
def rowMarg(a t:ℝ):ℝ:=2*a/(t*(a+t))

lemma cauchyWeight_nonneg{a:ℝ}(A:0<a)(q:ℝ):0≤cauchyWeight a q:=by unfold cauchyWeight;positivity
lemma quad_D{a:ℝ}(A:0<a)(q:ℝ):HasDerivAt (fun q:ℝ=>Real.arctan (q/a)/a) (q^2+a^2)⁻¹ q:=by
  convert (((hasDerivAt_id q).div_const a).arctan).div_const a using 1
  · funext x;simp only [Function.comp_apply,id_eq]
  · simp only [id_eq]
    have E:0<q^2+a^2:=by positivity
    field_simp [A.ne',E.ne'] <;> ring

lemma quad_top{a:ℝ}(A:0<a):Tendsto (fun q:ℝ=>Real.arctan (q/a)/a) atTop (𝓝 ((π/2)/a)):=
    ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp (tendsto_id.atTop_div_const A)).div_const a

lemma inv_quad_int{a:ℝ}(A:0<a):IntegrableOn (fun q:ℝ=>(q^2+a^2)⁻¹) (Ioi 0):=
  integrableOn_Ioi_deriv_of_nonneg' (fun q _=>quad_D A q) (fun q _=>by positivity) (quad_top A)
lemma inv_quad_integral{a:ℝ}(A:0<a):
    (∫q in Ioi (0:ℝ),(q^2+a^2)⁻¹)=π/(2*a):=by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun q _=>quad_D A q) (inv_quad_int A) (quad_top A)]
  simp
  ring
lemma cauchyWeight_int{a:ℝ}(A:0<a):IntegrableOn (cauchyWeight a) (Ioi 0):=by
  rw [show cauchyWeight a=(fun q:ℝ=>2*a/π*(q^2+a^2)⁻¹) by funext q;unfold cauchyWeight;rw [div_eq_mul_inv,mul_inv_rev,div_eq_mul_inv];ring]
  exact (inv_quad_int A).const_mul _

lemma row_nonneg(q:ℝ){t:ℝ}(T:0<t):0≤row q t:=by unfold row;positivity
lemma row_bound(q:ℝ){t:ℝ}(T:0<t):row q t≤2/t:=by
  unfold row
  have D:0<t^2+q^2:=by positivity
  rw [mul_comm t,div_mul_eq_div_div]
  refine (div_le_div_of_nonneg_right (show 2*q^2/(t^2+q^2)≤2 by
      rw [div_le_iff₀ D];nlinarith) T.le)
lemma row_q_int{a t:ℝ}(A:0<a)(T:0<t):
    IntegrableOn (fun q:ℝ=>row q t*cauchyWeight a q) (Ioi 0):=by
  apply ((cauchyWeight_int A).const_mul (2/t)).mono'
  · unfold row cauchyWeight
    exact (by fun_prop : Measurable (fun q:ℝ=>2*q^2/(t*(t^2+q^2))*(2*a/(π*(q^2+a^2))))).aestronglyMeasurable
  · apply ae_of_all
    intro q
    change ‖row q t*cauchyWeight a q‖≤2/t*cauchyWeight a q
    rw [Real.norm_of_nonneg (mul_nonneg (row_nonneg q T) (cauchyWeight_nonneg A q))]
    exact mul_le_mul_of_nonneg_right (row_bound q T) (cauchyWeight_nonneg A q)

lemma rational_split{a t q:ℝ}(A:0<a)(T:0<t)(N:t≠a):
    row q t*cauchyWeight a q=
    4*a/(π*t)/(t^2-a^2)*(t^2/(q^2+t^2)-a^2/(q^2+a^2)):=by
  have D:t^2-a^2≠0:=by
    intro E
    have W:t^2=a^2:=sub_eq_zero.mp E
    apply N
    simpa only [abs_of_pos T,abs_of_pos A] using (sq_eq_sq_iff_abs_eq_abs t a).mp W
  unfold row cauchyWeight
  field_simp [A.ne',T.ne',D,Real.pi_ne_zero,(show 0<q^2+t^2 by positivity).ne',(show 0<q^2+a^2 by positivity).ne']
  <;> ring

theorem row_q_marg{a t:ℝ}(A:0<a)(T:0<t)(N:t≠a):
    (∫q in Ioi (0:ℝ),row q t*cauchyWeight a q)=rowMarg a t:=by
  simp_rw [rational_split A T N,integral_const_mul]
  rw [integral_sub]
  · simp_rw [div_eq_mul_inv,integral_const_mul,inv_quad_integral T,inv_quad_integral A]
    unfold rowMarg
    have E:t^2-a^2≠0:=sub_ne_zero.mpr (by
      intro H
      have J: t=a:=by simpa only [abs_of_pos T,abs_of_pos A] using (sq_eq_sq_iff_abs_eq_abs t a).mp H
      exact N J)
    field_simp [Real.pi_ne_zero,T.ne',A.ne',E,(show 0<a+t by positivity).ne']
    ring
  · simpa [div_eq_mul_inv] using (inv_quad_int T).const_mul (t^2)
  · simpa [div_eq_mul_inv] using (inv_quad_int A).const_mul (a^2)

lemma poleLog_deriv(q:ℝ){t:ℝ}(T:0<t):HasDerivAt (fun t=> -poleLog q t) (row q t) t:=by
  have K:0<t^2+q^2:=by positivity
  have H:HasDerivAt (fun x:ℝ=>x^2) (2*t) t:=by
    convert ((hasDerivAt_id t).pow 2) using 1
    · funext x;rfl
    · norm_num [id_eq]
  have E:HasDerivAt (fun x:ℝ=>1+q^2/x^2) (-(2*q^2)/t^3) t:=by
    convert ((hasDerivAt_const t (q^2)).div H (pow_ne_zero _ T.ne')).const_add 1 using 1
    field_simp [T.ne']
    ring
  unfold poleLog row
  convert (E.log (by positivity)).neg using 1
  field_simp [T.ne',K.ne']
  <;> ring

lemma poleLog_top(q:ℝ):Tendsto (poleLog q) atTop (𝓝 0):=by
  have T:Tendsto (fun t:ℝ=>t⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have H:=(T.pow 2).const_mul (q^2) |>.const_add 1
  have H':Tendsto (fun x:ℝ=>1+q^2*x⁻¹^2) atTop (𝓝 1):=by simpa using H
  have E:=Real.continuousAt_log (by norm_num:(1:ℝ)≠0)
  unfold poleLog
  simpa only [Function.comp_def,div_eq_mul_inv,inv_pow,Real.log_one] using E.tendsto.comp H'

lemma row_t_int(q:ℝ){x:ℝ}(X:0<x):IntegrableOn (row q) (Ioi x):=
  integrableOn_Ioi_deriv_of_nonneg' (fun t T=>poleLog_deriv q (X.trans_le T))
    (fun t T=>row_nonneg q (X.trans T)) (by simpa using (poleLog_top q).neg)
lemma row_t_marg(q:ℝ){x:ℝ}(X:0<x):(∫t in Ioi x,row q t)=poleLog q x:=by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t T=>poleLog_deriv q (X.trans_le T))
    (row_t_int q X) (by simpa using (poleLog_top q).neg),zero_sub,neg_neg]

#print axioms row_q_marg
#print axioms row_t_marg
end AdS5CFT4.Localization.BoundaryDressing
