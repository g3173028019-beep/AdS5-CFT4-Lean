import Mathlib
/-! # The actual longitudinal point-split heat-like mode sum
In the given conformal H³×S¹ quadratic scalar problem, with α=0,
ν_n=√(n²+m²). The Green radial exponent is e^{-ν_n ℓ}.
Index each nonzero integer pair ±n by n+1. For every ℓ>0 the real
sum is absolutely convergent, and ℓ times the sum tends to 2,
independently of m≥0. No divergent Fourier expansion at coincidence. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SurfaceSplitSpectrum
def ν(m:ℝ)(n:ℕ):ℝ:=sqrt ((n:ℝ)^2+m^2)
theorem νlow(m:ℝ)(n:ℕ):(n:ℝ)≤ν m n:=by
  unfold ν;apply (le_sqrt (by positivity) (by positivity)).mpr;nlinarith
theorem νhigh {m:ℝ}(M:0≤ m)(n:ℕ):ν m n≤(n:ℝ)+m:=by
  unfold ν;apply sqrt_le_iff.mpr;constructor
  · positivity
  · nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) M]
def e(m t:ℝ)(n:ℕ):=exp (-(ν m n)*t)
def q(t:ℝ):=exp (-t)
theorem qpos(t:ℝ):0<q t:=exp_pos _
theorem qlt {t:ℝ}(T:0<t):q t<1:=exp_lt_one_iff.mpr (neg_lt_zero.mpr T)
theorem enonneg(m t:ℝ)(n:ℕ):0≤e m t n:=(exp_pos _).le
theorem upper {m t:ℝ}(T:0<t)(n:ℕ):e m t n≤(q t)^n:=by
  unfold e q;rw [←exp_natCast_mul];apply exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right (νlow m n) T.le]
theorem lower {m t:ℝ}(M:0≤ m)(T:0<t)(n:ℕ):exp (-m*t)*(q t)^n≤e m t n:=by
  unfold e q;rw [←exp_natCast_mul,←exp_add];apply exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right (νhigh M n) T.le]
theorem summable_q {t:ℝ}(T:0<t):Summable (fun n:ℕ ↦(q t)^(n+1)):=by
  simp_rw [pow_succ]
  exact (summable_geometric_of_lt_one (qpos t).le (qlt T)).mul_right _
theorem summable_e (m:ℝ){t:ℝ}(T:0<t):Summable (fun n:ℕ ↦e m t (n+1)):=
  Summable.of_nonneg_of_le (fun _ ↦enonneg _ _ _) (fun n ↦upper T (n+1)) (summable_q T)
def S(m t:ℝ):=e m t 0+2*∑'n:ℕ,e m t (n+1)
def S0(t:ℝ):=1+2*q t/(1-q t)
theorem refsum {t:ℝ}(T:0<t):(∑'n:ℕ,(q t)^(n+1))=q t/(1-q t):=by
  simp_rw [pow_succ,(summable_geometric_of_lt_one (qpos t).le (qlt T)).tsum_mul_right,tsum_geometric_of_lt_one (qpos t).le (qlt T)];ring
theorem squeeze {m t:ℝ}(M:0≤ m)(T:0<t):exp (-m*t)*S0 t≤S m t ∧ S m t≤S0 t:=by
  have H:=Summable.tsum_le_tsum (fun n ↦upper (m:=m) T (n+1)) (summable_e m T) (summable_q T)
  have K:=Summable.tsum_le_tsum (fun n ↦lower (m:=m) M T (n+1)) ((summable_q T).mul_left _) (summable_e m T)
  rw [(summable_q T).tsum_mul_left,refsum T] at K
  rw [refsum T] at H
  have A:=upper (m:=m) T 0
  have B:=lower (m:=m) M T 0
  simp only [pow_zero,mul_one] at A B
  unfold S S0
  constructor
  · calc _=exp (-m*t)+2*(exp (-m*t)*(q t/(1-q t))):=by ring
         _≤_:=add_le_add B (mul_le_mul_of_nonneg_left K (by norm_num))
  · calc _≤1+2*(q t/(1-q t)):=add_le_add A (mul_le_mul_of_nonneg_left H (by norm_num))
         _=_:=by ring
theorem invDen:Tendsto (fun t:ℝ ↦t/(1-q t)) (𝓝[>] 0) (𝓝 1):=by
  have D:HasDerivAt (fun t:ℝ ↦1-exp (-t)) 1 0:=by
    have E:=((hasDerivAt_id (0:ℝ)).neg).exp
    convert (hasDerivAt_const (𝕜:=ℝ) (0:ℝ) (1:ℝ)).sub E using 1 <;>try simp
    rfl
  have H:=D.tendsto_slope_zero_right
  have X:Tendsto (fun t:ℝ ↦t⁻¹*(1-q t)) (𝓝[>] 0) (𝓝 1):=by simpa [q,smul_eq_mul] using H
  have R:=X.inv₀ (by norm_num: (1:ℝ)≠0)
  simpa [div_eq_mul_inv,mul_inv_rev,mul_comm] using R
theorem S0limit:Tendsto (fun t:ℝ ↦t*S0 t) (𝓝[>] 0) (𝓝 2):=by
  have L:Tendsto (fun t:ℝ ↦q t) (𝓝[>] 0) (𝓝 1):=by
    have H:Continuous q:=by unfold q;fun_prop
    have V:Tendsto q (𝓝[>] (0:ℝ)) (𝓝 (q 0)):=(H.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    rw [show q 0=1 by simp [q]] at V;exact V
  have Z:Tendsto (fun t:ℝ ↦t) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  convert Z.add ((L.mul invDen).const_mul 2) using 1
  · funext t;unfold S0;ring
  · norm_num
theorem limit {m:ℝ}(M:0≤ m):Tendsto (fun t:ℝ ↦t*S m t) (𝓝[>] 0) (𝓝 2):=by
  have H: Tendsto (fun t:ℝ ↦exp (-m*t)) (𝓝[>] 0) (𝓝 1):=by
    have C:Continuous (fun t:ℝ ↦exp (-m*t)):=by fun_prop
    simpa using (C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have L:=H.mul S0limit;norm_num at L
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L S0limit
  · filter_upwards [self_mem_nhdsWithin] with t T
    have K:=mul_le_mul_of_nonneg_left (squeeze M T).1 T.le
    simpa only [mul_left_comm t,neg_mul] using K
  · filter_upwards [self_mem_nhdsWithin] with t T
    exact mul_le_mul_of_nonneg_left (squeeze M T).2 T.le
#print axioms summable_e
#print axioms limit
end AdS5CFT4.Localization.SurfaceSplitSpectrum
