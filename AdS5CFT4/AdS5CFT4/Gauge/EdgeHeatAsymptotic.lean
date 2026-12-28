import AdS5CFT4.Gauge.EdgeHeatTrace
/-! Sum the uniform telescoping error to prove
  Σ_{l≥0}(2l+1)e^{-t l(l+1)} - 1/t → 1/3.
The omitted l=0 mode thus gives −2/3 before the global flux measure.
No Euler--Maclaurin remainder is taken on trust. -/
noncomputable section
namespace AdS5CFT4.Gauge.EdgeHeat
open Real Filter Set Finset
open scoped Topology BigOperators

def boundConst:ℝ:=231*exp 5

theorem actual_error_term {t:ℝ}(ht:0<t)(ht1:t≤1)(n:ℕ):
    |diff t n-t*term t n|≤boundConst*t^3*term (t/2) n:=by
  let x:=half n
  let z:=t*x
  have X:0<x:=half_pos n
  have Z:0<z:=mul_pos ht X
  have Q:0≤t*x^2/4:=by positivity
  have P:=pow_div_factorial_le_exp (t*x^2/4) Q 2
  norm_num at P
  have P':z^4≤32*t^2*exp (t*x^2/4):=by
    change (t*x)^4≤_
    have J:=mul_le_mul_of_nonneg_right P (show 32*t^2≥0 by positivity)
    nlinarith only [J]
  have EP:1≤exp (t*x^2/4):=by rw [←exp_zero];exact exp_le_exp.mpr Q
  have B:t^2+z^4≤33*t^2*exp (t*x^2/4):=by
    have J:=mul_le_mul_of_nonneg_left EP (sq_nonneg t)
    nlinarith only [P',J]
  have C:exp (2*z)≤exp (t*x^2/4+4*t):=by
    apply exp_le_exp.mpr
    change 2*(t*x)≤_
    have J:=mul_nonneg ht.le (sq_nonneg (x-4))
    nlinarith only [J]
  have Hx:x^2=eig n+1/4:=half_sq n
  have EE:exp (-t*eig n)*exp (t*x^2/4)*exp (t*x^2/4+4*t)≤
      exp 5*exp (-(t/2)*eig n):=by
    rw [←exp_add,←exp_add,←exp_add]
    apply exp_le_exp.mpr
    rw [Hx]
    linarith
  rw [actual_diff_identity ht]
  have E:t*term t n*exp (-t/2)*bracket t z-t*term t n=
      t*term t n*(exp (-t/2)*bracket t z-1):=by ring
  change |t*term t n*exp (-t/2)*bracket t z-t*term t n|≤_
  rw [E,abs_mul,abs_of_nonneg (mul_nonneg ht.le (term_positive _ _).le)]
  calc
    _≤t*term t n*(7*(t^2+z^4)*exp (2*z)):=
       mul_le_mul_of_nonneg_left (actual_bracket_bound ht ht1 Z) (mul_nonneg ht.le (term_positive _ _).le)
    _≤ t*term t n*(7*(33*t^2*exp (t*x^2/4))*exp (t*x^2/4+4*t)):=by
       have J:=mul_le_mul (mul_le_mul_of_nonneg_left B (by norm_num:0≤(7:ℝ))) C
         (exp_pos _).le (by positivity)
       exact mul_le_mul_of_nonneg_left J (mul_nonneg ht.le (term_positive _ _).le)
    _=231*(t^3)*(2*x)*(exp (-t*eig n)*exp (t*x^2/4)*exp (t*x^2/4+4*t)):=by
       unfold term x;ring
    _≤231*(t^3)*(2*x)*(exp 5*exp (-(t/2)*eig n)):=
       mul_le_mul_of_nonneg_left EE (by positivity)
    _=_:=by unfold boundConst term x;ring

theorem actual_G_limit {t:ℝ}(ht:0<t):Tendsto (G t) atTop (𝓝 0):=by
  have L: Tendsto (fun n=> (1+2*t/3)*g0 (t/2) n) atTop (𝓝 0):=by
    simpa using (g0_limit (by positivity:t/2>0)).const_mul (1+2*t/3)
  apply squeeze_zero_norm' _ L
  exact Eventually.of_forall fun n=>by
    have Q:0≤t*(n:ℝ)^2/2:=by positivity
    have E:1≤exp (t*(n:ℝ)^2/2):=by rw [←exp_zero];exact exp_le_exp.mpr Q
    have P:=pow_div_factorial_le_exp (t*(n:ℝ)^2/2) Q 1
    norm_num at P
    have H:|1+t/3-t^2*(n:ℝ)^2/6|≤(1+2*t/3)*exp (t*(n:ℝ)^2/2):=by
      have M:=mul_le_mul_of_nonneg_left P (show 0≤t/3 by positivity)
      have N:=mul_le_mul_of_nonneg_left E (show 0≤1+t/3 by positivity)
      have V:0≤1+t/3:=by positivity
      have W:0≤t^2*(n:ℝ)^2/6:=by positivity
      rw [abs_le]
      constructor <;>nlinarith only [M,N,V,W]
    have Gpos:0<g0 t n:=exp_pos _
    rw [Real.norm_eq_abs,G,abs_mul,abs_of_pos Gpos]
    calc
      _≤g0 t n*((1+2*t/3)*exp (t*(n:ℝ)^2/2)):=mul_le_mul_of_nonneg_left H Gpos.le
      _=(1+2*t/3)*g0 (t/2) n:=by
        unfold g0
        rw [show exp (-t*(n:ℝ)^2)*((1+2*t/3)*exp (t*(n:ℝ)^2/2))=
          (1+2*t/3)*(exp (-t*(n:ℝ)^2)*exp (t*(n:ℝ)^2/2)) by ring,←exp_add]
        congr 2;ring

theorem actual_trace_error {t:ℝ}(ht:0<t)(ht1:t≤1):
    |trace t-1/t-1/3|≤2*boundConst*t*exp (t/4):=by
  let e:=fun n:ℕ=>diff t n-t*term t n
  have H:=trace_summable_bound ht
  have H2:=trace_summable_bound (by positivity:t/2>0)
  have cP:0≤boundConst*t^3:=by unfold boundConst;positivity
  have U:Summable (fun n=>boundConst*t^3*term (t/2) n):=H2.1.mul_left _
  have Se:Summable (fun n=>‖e n‖):=
    Summable.of_nonneg_of_le (fun n=>norm_nonneg _) (fun n=>by
      rw [Real.norm_eq_abs];exact actual_error_term ht ht1 n) U
  have Se':Summable e:=Se.of_norm
  have Sd:Summable (diff t):=by
    have J:=Se'.add (H.1.mul_left t)
    apply J.congr
    intro n
    simp only [e,Pi.add_apply];ring
  have SL:HasSum (diff t) (1+t/3):=by
    apply Sd.hasSum_iff_tendsto_nat.mpr
    have P: Tendsto (fun N=>G t 0-G t N) atTop (𝓝 (1+t/3)):=by
      simpa [G,g0] using (tendsto_const_nhds (x:=G t 0)).sub (actual_G_limit ht)
    apply P.congr
    intro N
    change G t 0-G t N=∑ n∈range N,(G t n-G t (n+1))
    induction N with
    | zero=>simp
    | succ k ih=>rw [sum_range_succ,←ih];ring
  have E:(∑' n:ℕ,e n)=1+t/3-t*trace t:=by
    unfold e trace
    rw [Sd.tsum_sub (H.1.mul_left t),SL.tsum_eq,tsum_mul_left]
  have A:|1+t/3-t*trace t|≤boundConst*t^3*trace (t/2):=by
    rw [←E,←Real.norm_eq_abs]
    calc
      _≤∑' n,‖e n‖:=norm_tsum_le_tsum_norm Se
      _≤∑' n,boundConst*t^3*term (t/2) n:=Se.tsum_le_tsum
        (fun n=>by rw [Real.norm_eq_abs];exact actual_error_term ht ht1 n) U
      _=_:=by unfold trace;rw [tsum_mul_left]
  have B:=A.trans (mul_le_mul_of_nonneg_left H2.2 cP)
  have E':1+t/3-t*trace t=-(t*(trace t-1/t-1/3)):=by field_simp [ht.ne'];ring
  rw [E',abs_neg,abs_mul,abs_of_pos ht] at B
  have Q:boundConst*t^3*(exp (t/2/2)/(t/2))=(2*boundConst*t*exp (t/4))*t:=by
    rw [show t/2/2=t/4 by ring]
    field_simp [ht.ne']
  rw [Q] at B
  apply le_of_mul_le_mul_left _ ht
  simpa only [mul_comm] using B

theorem actual_scalar_heat_constant:
    Tendsto (fun t=>trace t-1/t) (𝓝[>] 0) (𝓝 (1/3:ℝ)):=by
  have I:ContinuousAt (fun t:ℝ=>2*boundConst*t*exp (t/4)) 0:=by fun_prop
  have J:Tendsto (fun t:ℝ=>2*boundConst*t*exp (t/4)) (𝓝[>] 0) (𝓝 0):=by
    simpa using I.continuousWithinAt (s:=Ioi 0) |>.tendsto
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ J
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t h0 h1
  rw [Real.norm_eq_abs];exact actual_trace_error h0 h1.le

def nonzeroTrace(t:ℝ):ℝ:=∑' n:ℕ,term t (n+1)
theorem actual_zero_mode_removed:
    Tendsto (fun t=>nonzeroTrace t-1/t) (𝓝[>] 0) (𝓝 (-2/3:ℝ)):=by
  have Z:=actual_scalar_heat_constant.sub_const (1:ℝ)
  have J:Tendsto (fun t=>trace t-1/t-1) (𝓝[>] 0) (𝓝 (-2/3:ℝ)):=by convert Z using 1 <;>norm_num
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have T:=(trace_summable_bound ht).1.sum_add_tsum_nat_add 1
  have E:1+nonzeroTrace t=trace t:=by
    simpa [trace,nonzeroTrace,Finset.sum_range_succ,term,eig,half] using T
  rw [←E];ring

#print axioms actual_error_term
#print axioms actual_scalar_heat_constant
#print axioms actual_zero_mode_removed
end AdS5CFT4.Gauge.EdgeHeat
