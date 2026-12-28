import AdS5CFT4.Moduli.CoulombThresholdPhase
/-! Exact first two inverse-invariant-mass coefficients of the actual
selected Gaussian pair spectrum. Positive s tends to infinity via
v=1/s→0+, with all thresholds eventually active. The remainder is
rationalized directly; no heuristic asymptotic matching. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open Real Filter Set
open scoped Topology
def normCoefficient:ℝ:=16*π^2
lemma coefficient_pos:0<normCoefficient:=by unfold normCoefficient;positivity
lemma root_deficit{z:ℝ}(P:0≤1-z):
 sqrt (1-z)-1= -z/(1+sqrt (1-z)):=by
 have N:1+sqrt (1-z)≠0:=by positivity
 apply (eq_div_iff N).mpr
 have Q:=Real.sq_sqrt P
 nlinarith
lemma root_second_deficit{z:ℝ}(P:0≤1-z):
 sqrt (1-z)-1+z/2= -z^2/(2*(1+sqrt (1-z))^2):=by
 let r:=sqrt (1-z)
 have N:1+r≠0:=by dsimp [r];positivity
 have E:r-1= -z/(1+r):=root_deficit P
 change r-1+z/2=_
 rw [E]
 change -z/(1+r)+z/2= -z^2/(2*(1+r)^2)
 field_simp [N]
 have H:r^2=1-z:=Real.sq_sqrt P
 linear_combination z*H
lemma uv_eventual(m:ℝ):∀ᶠ v in 𝓝[>] (0:ℝ),0<v ∧ 4*m^2*v<1:=by
 have C:ContinuousAt (fun v:ℝ=>4*m^2*v) 0:=by fun_prop
 have D:Tendsto (fun v:ℝ=>4*m^2*v) (𝓝[>]0) (𝓝 0):=by
  simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
 filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),D (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with v hv h
 exact ⟨hv,h⟩
lemma exact_uv_threshold(m:ℝ){v:ℝ}(hv:0<v)(H:4*m^2*v<1):
 threshold m v⁻¹=sqrt (1-4*m^2*v)/normCoefficient:=by
 unfold threshold normCoefficient
 have E:4*m^2<v⁻¹:=by rw [←one_div];exact (lt_div_iff₀ hv).mpr H
 rw [if_pos E,div_inv_eq_mul]
def flu(m v:ℝ):ℝ:=sqrt (1-4*m^2*v)
lemma flu_cont(m:ℝ):Continuous (flu m):=by unfold flu;fun_prop
lemma flu_zero(m:ℝ):flu m 0=1:=by simp [flu]
lemma flu_limit(m:ℝ):Tendsto (flu m) (𝓝[>]0) (𝓝 1):=by
 simpa [flu_zero] using (flu_cont m).continuousAt (x:=(0:ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem actual_uv_constant(m:ℝ):
 Tendsto (fun v=>threshold m v⁻¹) (𝓝[>]0) (𝓝 (1/normCoefficient)):=by
 apply ((flu_limit m).div_const normCoefficient).congr'
 filter_upwards [uv_eventual m] with v hv
 exact (exact_uv_threshold m hv.1 hv.2).symm
def coef1(m:ℝ):ℝ:= -m^2/(8*π^2)
def coef2(m:ℝ):ℝ:= -m^4/(8*π^2)
theorem actual_uv_first(m:ℝ):
 Tendsto (fun v=>(threshold m v⁻¹-1/normCoefficient)/v) (𝓝[>]0) (𝓝 (coef1 m)):=by
 have A:=((tendsto_const_nhds (x:=1)).add (flu_limit m)).const_mul normCoefficient
 have B:Tendsto (fun v:ℝ=>normCoefficient*(1+flu m v)) (𝓝[>]0) (𝓝 (normCoefficient*2)):=by simpa only [one_add_one_eq_two] using A
 have T:Tendsto (fun v:ℝ=> -4*m^2/(normCoefficient*(1+flu m v))) (𝓝[>]0) (𝓝 (coef1 m)):=by
  have E:=tendsto_const_nhds (x:= -4*m^2) |>.div B (mul_ne_zero coefficient_pos.ne' (by norm_num))
  convert E using 1
  unfold coef1 normCoefficient
  ring
 apply T.congr'
 filter_upwards [uv_eventual m] with v hv
 rw [exact_uv_threshold m hv.1 hv.2]
 have E:(sqrt (1-4*m^2*v)/normCoefficient-1/normCoefficient)/v=
   (sqrt (1-4*m^2*v)-1)/(normCoefficient*v):=by ring
 rw [E,root_deficit (sub_nonneg.mpr hv.2.le)]
 unfold flu
 field_simp [coefficient_pos.ne',hv.1.ne',show 1+sqrt (1-4*m^2*v)≠0 by positivity]
 <;>ring
theorem actual_uv_second(m:ℝ):
 Tendsto (fun v=>(threshold m v⁻¹-1/normCoefficient-coef1 m*v)/v^2) (𝓝[>]0) (𝓝 (coef2 m)):=by
 have A: Tendsto (fun v:ℝ=>1+flu m v) (𝓝[>]0) (𝓝 2):=by simpa only [one_add_one_eq_two] using (flu_limit m).const_add 1
 have B:Tendsto (fun v:ℝ=>2*normCoefficient*(1+flu m v)^2) (𝓝[>]0) (𝓝 (2*normCoefficient*2^2)):=
   (A.pow 2).const_mul _
 have T:Tendsto (fun v:ℝ=> -(4*m^2)^2/(2*normCoefficient*(1+flu m v)^2)) (𝓝[>]0) (𝓝 (coef2 m)):=by
  have E:=tendsto_const_nhds (x:= -(4*m^2)^2) |>.div B
    (mul_ne_zero (mul_ne_zero (by norm_num) coefficient_pos.ne') (by norm_num))
  convert E using 1
  unfold coef2 normCoefficient
  ring
 apply T.congr'
 filter_upwards [uv_eventual m] with v hv
 rw [exact_uv_threshold m hv.1 hv.2]
 have E:(sqrt (1-4*m^2*v)/normCoefficient-1/normCoefficient-coef1 m*v)/v^2=
   (sqrt (1-4*m^2*v)-1+(4*m^2*v)/2)/(normCoefficient*v^2):=by
  unfold coef1 normCoefficient
  ring
 rw [E,root_second_deficit (sub_nonneg.mpr hv.2.le)]
 unfold flu
 field_simp [coefficient_pos.ne',hv.1.ne',show 1+sqrt (1-4*m^2*v)≠0 by positivity]
 <;>ring
#print axioms actual_uv_first
#print axioms actual_uv_second
end AdS5CFT4.Moduli.CoulombThreshold
