import AdS5CFT4.Moduli.CoulombThresholdMomentTower
import AdS5CFT4.Moduli.CoulombThresholdDispersion
/-! Successive actual Euclidean response coefficients at positive mass. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open Real Filter Set MeasureTheory
open scoped Topology

def momentClosed (m : ℝ) (n : ℕ) : ℝ := towerCoeff n/(16*π^2*(4*m^2)^(n+2))
def towerKernel (m : ℝ) (n : ℕ) (q s : ℝ) : ℝ := towerSpectral m n s*(s/(s+q))
def towerResponse (m : ℝ) (n : ℕ) (q : ℝ) : ℝ := ∫s:ℝ,towerKernel m n q s
lemma spectral_tower_succ (m : ℝ) (n : ℕ) (s : ℝ) : towerSpectral m (n+1) s=towerSpectral m n s/s := by
 unfold towerSpectral
 rw [show n+1+3=n+3+1 by omega,pow_succ,div_div]
lemma tower_kernel_bounds {m q:ℝ}(mp:0<m)(hq:0≤q)(n:ℕ)(s:ℝ):
 0≤towerKernel m n q s ∧ towerKernel m n q s≤towerSpectral m n s ∧
 (4*m^2/(4*m^2+q))*towerSpectral m n s≤towerKernel m n q s:=by
 by_cases H:4*m^2<s
 · have a:0<4*m^2:=by positivity
   have sp:0<s:=a.trans H
   have sq:0<s+q:=add_pos_of_pos_of_nonneg sp hq
   have aq:0<4*m^2+q:=add_pos_of_pos_of_nonneg a hq
   have I:0≤towerSpectral m n s:=by
    unfold towerSpectral threshold
    rw [if_pos H]
    positivity
   have F:0≤s/(s+q):=div_nonneg sp.le sq.le
   have G:s/(s+q)≤1:=(div_le_one₀ sq).mpr (by linarith)
   have J:4*m^2/(4*m^2+q)≤s/(s+q):=by
    apply (div_le_div_iff₀ aq sq).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr H.le) hq]
   unfold towerKernel
   exact ⟨mul_nonneg I F,by simpa using mul_le_mul_of_nonneg_left G I,
      by simpa [mul_comm] using mul_le_mul_of_nonneg_left J I⟩
 · unfold towerKernel towerSpectral threshold
   simp [H]
lemma tower_kernel_integrable{m q:ℝ}(mp:0<m)(hq:0≤q)(n:ℕ):Integrable (towerKernel m n q):=by
 have I:Integrable (towerSpectral m n):=(actual_spectral_moment_tower mp n).1
 have A:Measurable (fun s:ℝ=>s/(s+q)):=by fun_prop
 apply I.mono' (I.aestronglyMeasurable.mul A.aestronglyMeasurable)
 filter_upwards with s
 obtain ⟨P,Q,_⟩:=tower_kernel_bounds mp hq n s
 change ‖towerKernel m n q s‖ ≤ towerSpectral m n s
 rw [Real.norm_eq_abs,abs_of_nonneg P]
 exact Q
lemma tower_response_bounds{m q:ℝ}(mp:0<m)(hq:0≤q)(n:ℕ):
 (4*m^2/(4*m^2+q))*momentClosed m n≤towerResponse m n q ∧ towerResponse m n q≤momentClosed m n:=by
 obtain ⟨I,E⟩:=actual_spectral_moment_tower mp n
 have J:=tower_kernel_integrable mp hq n
 have A:=integral_mono (I.const_mul (4*m^2/(4*m^2+q))) J (fun s=>(tower_kernel_bounds mp hq n s).2.2)
 have B:=integral_mono J I (fun s=>(tower_kernel_bounds mp hq n s).2.1)
 rw [integral_const_mul,E] at A
 rw [E] at B
 exact ⟨A,B⟩
theorem tower_response_limit{m:ℝ}(mp:0<m)(n:ℕ):
 Tendsto (towerResponse m n) (𝓝[>]0) (𝓝 (momentClosed m n)):=by
 have a:0<4*m^2:=by positivity
 have C:ContinuousAt (fun q:ℝ=>(4*m^2/(4*m^2+q))*momentClosed m n) 0:=by
  apply ContinuousAt.mul _ continuousAt_const
  exact continuousAt_const.div (continuousAt_const.add continuousAt_id) (show 4*m^2+0≠0 by rw [add_zero];exact a.ne')
 have Lo:Tendsto (fun q:ℝ=>(4*m^2/(4*m^2+q))*momentClosed m n) (𝓝[>]0) (𝓝 (momentClosed m n)):=by
  simpa [a.ne'] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' Lo tendsto_const_nhds
 · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with q hq
   exact (tower_response_bounds mp (show 0<q from hq).le n).1
 · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with q hq
   exact (tower_response_bounds mp (show 0<q from hq).le n).2
lemma tower_kernel_difference{m q:ℝ}(mp:0<m)(hq:0≤q)(n:ℕ)(s:ℝ):
 towerKernel m n q s-towerSpectral m n s=(-q)*towerKernel m (n+1) q s:=by
 unfold towerKernel
 rw [spectral_tower_succ]
 by_cases H:4*m^2<s
 · have sp:0<s:=(show 0<4*m^2 by positivity).trans H
   have sq:0<s+q:=add_pos_of_pos_of_nonneg sp hq
   field_simp [sp.ne',sq.ne'] <;>ring
 · simp [towerSpectral,threshold,H]
theorem tower_response_recurrence{m q:ℝ}(mp:0<m)(hq:0≤q)(n:ℕ):
 towerResponse m n q-momentClosed m n=(-q)*towerResponse m (n+1) q:=by
 obtain ⟨I,E⟩:=actual_spectral_moment_tower mp n
 have J:=tower_kernel_integrable mp hq n
 have D:(fun s:ℝ=>towerKernel m n q s-towerSpectral m n s)=fun s:ℝ=>(-q)*towerKernel m (n+1) q s:=funext (tower_kernel_difference mp hq n)
 have F:=congrArg (fun f:ℝ→ℝ=>∫s:ℝ,f s) D
 rw [integral_sub J I,E,integral_const_mul] at F
 exact F
lemma tower_response_zero_order{m q:ℝ}(mp:0<m)(hq:0<q):
 (∫s:ℝ,doubleSubtracted m q s)/q^2=towerResponse m 0 q:=by
 have E:doubleSubtracted m q=fun s=>q^2*towerKernel m 0 q s:=funext (actual_dispersion_factor mp hq.le)
 unfold towerResponse
 rw [E,integral_const_mul,mul_div_cancel_left₀ _ (pow_ne_zero _ hq.ne')]
def measuredResidual (m q:ℝ) : ℕ→ℝ
 | 0 => (∫s:ℝ,doubleSubtracted m q s)/q^2
 | n+1 => (measuredResidual m q n-momentClosed m n)/(-q)
theorem actual_residual_tower{m q:ℝ}(mp:0<m)(hq:0<q)(n:ℕ):
 measuredResidual m q n=towerResponse m n q:=by
 induction n with
 | zero=>exact tower_response_zero_order mp hq
 | succ n ih=>
   rw [measuredResidual,ih,tower_response_recurrence mp hq.le]
   exact mul_div_cancel_left₀ _ (neg_ne_zero.mpr hq.ne')
theorem actual_Euclidean_coefficients{m:ℝ}(mp:0<m)(n:ℕ):
 Tendsto (fun q:ℝ=>measuredResidual m q n) (𝓝[>]0) (𝓝 (momentClosed m n)):=by
 apply (tower_response_limit mp n).congr'
 filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with q hq
 exact (actual_residual_tower mp hq n).symm
#print axioms actual_residual_tower
#print axioms actual_Euclidean_coefficients
end AdS5CFT4.Moduli.CoulombThreshold
