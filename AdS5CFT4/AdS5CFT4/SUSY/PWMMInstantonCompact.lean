import AdS5CFT4.SUSY.PWMMInstantonToda
/-! Compact coordinate s=r/(1+r) makes both endpoints explicit.
The trajectory is regular for every positive r, and its genuine
ladder and Cartan coefficients extend continuously to s=0,1. -/
noncomputable section
namespace AdS5CFT4.SUSY.PWMM.Instanton
open Filter
open scoped Topology

def compact (r:ℝ):ℝ:=r/(1+r)
def f (s:ℝ):ℝ:=1-s/2
def g (s:ℝ):ℝ:=1-s+s^2/2
def A (s:ℝ):ℝ:=Real.sqrt (g s/f s^2)
def B (s:ℝ):ℝ:=Real.sqrt (s^3*f s/g s^2)
def D₁ (s:ℝ):ℝ:=1/(2*f s)
def D₃ (s:ℝ):ℝ:=-s/(2*g s)
def D₂ (s:ℝ):ℝ:=-D₁ s-D₃ s

lemma f_compact {r:ℝ} (H:0<r):f (compact r)=(1+r/2)/(1+r):=by
  unfold f compact;field_simp [show 1+r≠0 by positivity];ring
lemma g_compact {r:ℝ} (H:0<r):g (compact r)=v r/(1+r)^2:=by
  unfold g compact v u;field_simp [show 1+r≠0 by positivity];ring

theorem compact_profile {r:ℝ} (H:0<r):
    a r=A (compact r) ∧ b r=B (compact r) ∧ d₁ r=D₁ (compact r) ∧
      d₂ r=D₂ (compact r) ∧ d₃ r=D₃ (compact r) := by
  have U:=up H
  have V:=vp H
  have F:0<f (compact r):=by rw [f_compact H];positivity
  have G:0<g (compact r):=by rw [g_compact H];positivity
  have A2:a r^2=g (compact r)/f (compact r)^2:=by
    rw [a,div_pow,mul_pow,Real.sq_sqrt V.le,f_compact H,g_compact H]
    unfold u
    field_simp [H.ne',show 1+r≠0 by positivity,show 1+r/2≠0 by positivity,show r^2/2+r≠0 by positivity]
    ring
  have B2:b r^2=compact r^3*f (compact r)/g (compact r)^2:=by
    rw [b,div_pow,mul_pow,Real.sq_sqrt U.le,f_compact H,g_compact H]
    unfold compact u v
    field_simp [H.ne',show 1+r≠0 by positivity,show r^2/2+r+1≠0 by positivity]
    ring
  have D1:d₁ r=D₁ (compact r):=by
    rw [D₁,f_compact H];unfold d₁ p u
    field_simp [H.ne',show 1+r≠0 by positivity,show 1+r/2≠0 by positivity,show r^2/2+r≠0 by positivity]
    ring
  have D3:d₃ r=D₃ (compact r):=by
    rw [D₃,g_compact H];unfold d₃ compact p v u
    field_simp [H.ne',show 1+r≠0 by positivity,show r^2/2+r+1≠0 by positivity]
    ring
  refine ⟨?_,?_,D1,?_,D3⟩
  · rw [A,←A2,Real.sqrt_sq_eq_abs,abs_of_nonneg (by unfold a;positivity)]
  · rw [B,←B2,Real.sqrt_sq_eq_abs,abs_of_nonneg (by unfold b;positivity)]
  · unfold d₂ D₂;rw [D1,D3]

lemma compact_low : Tendsto compact (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have C:ContinuousAt compact 0:=by unfold compact;fun_prop (disch:=norm_num)
  simpa [compact] using C.tendsto.mono_left nhdsWithin_le_nhds

lemma compact_high : Tendsto compact atTop (𝓝 1) := by
  have H:Tendsto (fun r:ℝ=>(1+r)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id)
  have J: Tendsto (fun r:ℝ=>1-(1+r)⁻¹) atTop (𝓝 (1-0)):=tendsto_const_nhds.sub H
  rw [sub_zero] at J
  apply J.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r H
  unfold compact
  field_simp [show 1+r≠0 by positivity]
  ring

theorem compact_endpoint_values :
    A 0=1 ∧ B 0=0 ∧ D₁ 0=1/2 ∧ D₂ 0= -1/2 ∧ D₃ 0=0 ∧
      A 1=Real.sqrt 2 ∧ B 1=Real.sqrt 2 ∧ D₁ 1=1 ∧ D₂ 1=0 ∧ D₃ 1= -1 := by
  norm_num [A,B,D₁,D₂,D₃,f,g]

#print axioms compact_profile
#print axioms compact_low
#print axioms compact_high
#print axioms compact_endpoint_values
end AdS5CFT4.SUSY.PWMM.Instanton
