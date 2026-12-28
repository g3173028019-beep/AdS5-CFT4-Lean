import AdS5CFT4.Localization.DefectSU2AllGram
import AdS5CFT4.Localization.DefectTopGramLimit
/-! Genuine finite-rank SU(2) fixed-charge weak and strong limits
in unit Gaussian coordinates. The weak measure is η² dγ, not
the planar semicircle; the strong measure is dγ. We never take
derivatives of an asymptotic approximation. -/
noncomputable section
open Real Filter Polynomial MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.DefectSU2Measure
open DefectTopFunctional

/-- Exact odd/even tower from the Gaussian Stein recurrence. -/
def wick:ℕ→ℝ
  | 0=>1
  | n+1=>(2*(n:ℝ)+1)*wick n
theorem even_wick(n:ℕ):tiltedMoment (2*n) 0=wick n:=by
  induction n with
  | zero => norm_num [wick]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,tiltedMoment_recurrence,zero_mul,zero_add,ih,wick]
    push_cast;ring
theorem odd_wick(n:ℕ):tiltedMoment (2*n+1) 0=0:=by
  induction n with
  | zero => simp [tiltedMoment_one]
  | succ n ih =>
    rw [show 2*(n+1)+1=(2*n+1)+2 by omega,tiltedMoment_recurrence,zero_mul,zero_add,ih,mul_zero]
theorem even_moment(z:ℝ)(n:ℕ):
    F z (X^(2*n))=(scale z)^(2*n)*wick n*(z/2+2*n+1)/(1+z/2):=by
  rw [physical_read]
  have E:=jet_actual z (2*n) 0
  simp only [eval_pow,eval_X,zero_mul,exp_zero,mul_one] at E ⊢
  rw [←E]
  unfold jet
  rw [mul_zero,even_wick,show 2*n+2=2*(n+1) by omega,even_wick,wick]
  ring
theorem odd_moment(z:ℝ)(n:ℕ):F z (X^(2*n+1))=0:=by
  rw [physical_read]
  have E:=jet_actual z (2*n+1) 0
  simp only [eval_pow,eval_X,zero_mul,exp_zero,mul_one] at E ⊢
  rw [←E]
  unfold jet
  rw [mul_zero,odd_wick,show 2*n+1+2=2*(n+1)+1 by omega,odd_wick]
  ring

/-- Standardized coordinate η: x=scale(z)*η. -/
def G(z:ℝ):Functional where
  toFun:=fun p↦((z/2)*gaussian p+gaussian (X^2*p))/(1+z/2)
  map_add':=fun p q↦by rw [show X^2*(p+q)=X^2*p+X^2*q by ring,map_add,map_add];ring
  map_smul':=fun r p↦by rw [mul_smul_comm,map_smul,map_smul];simp [smul_eq_mul];ring
def low:Functional where
  toFun:=fun p↦gaussian (X^2*p)
  map_add':=fun p q↦by rw [mul_add,map_add]
  map_smul':=fun r p↦by
    rw [mul_smul_comm,map_smul]
    rfl
theorem low_pos:Positive low:=by
  intro p P
  change 0<gaussian (X^2*p^2)
  rw [←mul_pow]
  exact gaussian_positive (mul_ne_zero X_ne_zero P)
theorem G_equiv(z:ℝ)(p:ℝ[X]):F z p=G z (scaled z p):=rfl
theorem G_measured{z:ℝ}(Z:0<z)(p:ℝ[X]):
    G z p=∫x:ℝ,p.eval x*weight z x ∂stdGaussian:=by
  have S:0<scale z:=by unfold scale;positivity
  have E:scaled z (p.comp (C (scale z)⁻¹*X))=p:=by
    unfold scaled
    rw [comp_assoc,mul_comp,C_comp,X_comp,←mul_assoc,←C_mul,inv_mul_cancel₀ S.ne',C_1,one_mul,comp_X]
  rw [←show F z (p.comp (C (scale z)⁻¹*X))=G z p by rw [G_equiv,E],physical_read]
  apply integral_congr_ae
  filter_upwards with x
  simp [eval_comp]
  rw [←mul_assoc,inv_mul_cancel₀ S.ne',one_mul]
  tauto
theorem G_weak(p:ℝ[X]):Tendsto (fun z↦G z p) (𝓝[>] 0) (𝓝 (low p)):=by
  have H:ContinuousAt (fun z:ℝ↦((z/2)*gaussian p+gaussian (X^2*p))/(1+z/2)) 0:=by fun_prop (disch := norm_num)
  simpa [G,low] using H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
theorem G_strong(p:ℝ[X]):Tendsto (fun z↦G z p) atTop (𝓝 (gaussian p)):=by
  have A:Tendsto (fun z:ℝ↦2/z) atTop (𝓝 0):=by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul 2
  have T:=((A.const_mul (gaussian (X^2*p))).const_add (gaussian p)).div (A.const_add 1) (by norm_num)
  simp only [mul_zero,add_zero,div_one] at T
  apply T.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with z Z
  change (gaussian p+gaussian (X^2*p)*(2/z))/(1+2/z)=((z/2)*gaussian p+gaussian (X^2*p))/(1+z/2)
  field_simp [Z.ne',show 1+z/2≠0 by positivity];ring

theorem all_fixed_norm_weak(n:ℕ):
    Tendsto (fun z↦norm (G z) n) (𝓝[>] 0) (𝓝 (norm low n)):=norm_limit G low low_pos G_weak n
theorem all_fixed_three_weak(p q r:ℕ):
    Tendsto (fun z↦three (G z) p q r) (𝓝[>] 0) (𝓝 (three low p q r)):=three_limit G low low_pos G_weak p q r
theorem all_fixed_norm_strong(n:ℕ):
    Tendsto (fun z↦norm (G z) n) atTop (𝓝 (norm gaussian n)):=norm_limit G gaussian (fun _↦gaussian_positive) G_strong n
theorem all_fixed_three_strong(p q r:ℕ):
    Tendsto (fun z↦three (G z) p q r) atTop (𝓝 (three gaussian p q r)):=three_limit G gaussian (fun _↦gaussian_positive) G_strong p q r
#print axioms even_moment
#print axioms all_fixed_three_weak
#print axioms all_fixed_three_strong
end AdS5CFT4.Localization.DefectSU2Measure
