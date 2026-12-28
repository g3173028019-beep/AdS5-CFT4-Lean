import AdS5CFT4.Gauge.KKThermalMoments
/-! Actual unsigned 21-row IIB single-particle trace, leading
nine-dimensional ordinary thermal density. The signed trace
is kept as a separate cancellation diagnostic, never used as
ordinary positive state count. β=4t. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKThermal
open Real Filter Set AdS5CFT4.Moduli.KKWeyl
open AdS5CFT4.Gauge.RP5KK (mom cutoff actual_cutoff_limit actual_cutoff_range)
open scoped Topology
theorem first_continuous(even:Bool)(s:ℝ):
    Continuous (fun y:ℝ=>first even y (s*y)):=by
  have A:∀y:ℝ,primaryChar 2 y= -4*(y-1)^4*(y^2-5):=fun y=>(primary_two y).1
  have B:∀y:ℝ,primaryChar 3 y=2*(y-5)*(y-1)^4*(3*y-5):=fun y=>(primary_three y).1
  cases even <;>simp [first,A,B] <;>fun_prop
theorem coefficient_continuous(even:Bool)(s:ℝ)(j:Fin 5):
    Continuous (fun y:ℝ=>Acoef even (s*y) j):=by
  fin_cases j <;>simp [Acoef,A0,A1,A2,A3,A4] <;>fun_prop
theorem leading_term(even:Bool)(s:ℝ)(j:Fin 5):
    Tendsto (fun t:ℝ=>Acoef even (s*cutoff t) j*((1-cutoff t)^5*mom j.val (tPow even (cutoff t))))
      (𝓝[>] 0) (𝓝 (Acoef even s j*(if j=4 then 24/((2*step even:ℝ)^5) else 0))):=by
  have H: Tendsto (fun t:ℝ=>Acoef even (s*cutoff t) j) (𝓝[>] 0) (𝓝 (Acoef even s j)):=by
    simpa [Function.comp_def] using ((coefficient_continuous even s j).continuousAt (x:=1)).tendsto.comp actual_cutoff_limit
  exact H.mul (scaled_moment_limit even j)
theorem leading_tail(even:Bool)(s:ℝ):
    Tendsto (fun t:ℝ=>(1-cutoff t)^5*tailMoment even (cutoff t) (s*cutoff t))
      (𝓝[>] 0) (𝓝 ((step even:ℝ)^4*A4 s*24/((2*step even:ℝ)^5))):=by
  have H:=((((leading_term even s 0).add (leading_term even s 1)).add
      (leading_term even s 2)).add (leading_term even s 3)).add (leading_term even s 4)
  convert H using 1
  · funext t
    simp [tailMoment,Fin.sum_univ_succ]
    ring
  · norm_num [Acoef]
    ring
theorem leading_primary(even:Bool)(s:ℝ):
    Tendsto (fun t:ℝ=>(1-cutoff t)^5*primarySum even (cutoff t) (s*cutoff t))
      (𝓝[>] 0) (𝓝 ((step even:ℝ)^4*A4 s*24/((2*step even:ℝ)^5))):=by
  have E:=((first_continuous even s).continuousAt (x:=1)).tendsto.comp actual_cutoff_limit
  have A:=((actual_cutoff_limit.const_sub 1).pow 5).mul E
  have B:= (actual_cutoff_limit.pow 8).mul (leading_tail even s)
  convert A.add B using 1
  · funext t
    simp [primarySum]
    ring
  · norm_num
theorem leading_trace_y(even:Bool)(s:ℝ):
    Tendsto (fun t:ℝ=>(1-cutoff t)^9*trace even (cutoff t) (s*cutoff t))
      (𝓝[>] 0) (𝓝 ((step even:ℝ)^4*A4 s*24/((2*step even:ℝ)^5)/16)):=by
  have B:=((actual_cutoff_limit.const_add 1).pow 4)
  have A:= (leading_primary even s).div B (by norm_num)
  have C:(1+(1:ℝ))^4=16:=by norm_num
  rw [C] at A
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
  have R:=actual_cutoff_range ht
  rw [actual_trace even R.1 R.2]
  have N:1-cutoff t≠0:=(sub_pos.mpr R.2).ne'
  have P:1+cutoff t≠0:=by linarith [R.1]
  have M:1-cutoff t^2=(1-cutoff t)*(1+cutoff t):=by ring
  rw [M]
  change (1-cutoff t)^5*primarySum even (cutoff t) (s*cutoff t)/(1+cutoff t)^4=
    (1-cutoff t)^9*(primarySum even (cutoff t) (s*cutoff t)/((1-cutoff t)*(1+cutoff t))^4)
  field_simp [N,P]
theorem actual_leading_trace(even:Bool)(s:ℝ):
    Tendsto (fun t:ℝ=>(4*t)^9*trace even (cutoff t) (s*cutoff t))
      (𝓝[>] 0) (𝓝 (24*A4 s/(step even:ℝ))):=by
  have A:=(scaled_temperature.pow 9).mul (leading_trace_y even s)
  have B:(2:ℝ)^9*((step even:ℝ)^4*A4 s*24/((2*step even:ℝ)^5)/16)=24*A4 s/(step even:ℝ):=by
    cases even <;>norm_num [step] <;>ring
  rw [B] at A
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
  have N:1-cutoff t≠0:=(sub_pos.mpr (actual_cutoff_range ht).2).ne'
  field_simp [N]
theorem actual_bose_fermi_leading(even:Bool):
    Tendsto (fun t:ℝ=>(4*t)^9*ZB even (cutoff t)) (𝓝[>] 0) (𝓝 (256/(step even:ℝ))) ∧
    Tendsto (fun t:ℝ=>(4*t)^9*ZF even (cutoff t)) (𝓝[>] 0) (𝓝 (256/(step even:ℝ))):=by
  have A:=actual_leading_trace even (-1)
  have B:=actual_leading_trace even 1
  have AB1:24*A4 (-1)/(step even:ℝ)=512/(step even:ℝ):=by norm_num [A4]
  have AB2:24*A4 1/(step even:ℝ)=0:=by norm_num [A4]
  rw [AB1] at A;rw [AB2] at B
  constructor
  · have E:=(A.add B).div_const 2
    have C:(512/(step even:ℝ)+0)/2=256/(step even:ℝ):=by ring
    rw [C] at E
    apply E.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
    rw [(actual_BF even (actual_cutoff_range ht).1 (actual_cutoff_range ht).2).1]
    simp
    ring
  · have E:=(A.sub B).div_const 2
    have C:(512/(step even:ℝ)-0)/2=256/(step even:ℝ):=by ring
    rw [C] at E
    apply E.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
    rw [(actual_BF even (actual_cutoff_range ht).1 (actual_cutoff_range ht).2).2]
    simp
    ring
#print axioms actual_leading_trace
#print axioms actual_bose_fermi_leading
end AdS5CFT4.Gauge.KKThermal
