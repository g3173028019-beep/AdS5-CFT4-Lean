import AdS5CFT4.Perturbative.CuspLadderCompare
import AdS5CFT4.Perturbative.CuspLadderGroundForm

/-! Exact exponential growth of the actual scalar ladder
sum at φ=0, via the positive Volterra comparison theorem.
The ground eigenwave supplies a uniformly comparable
boundary datum. No spectral expansion/completeness or
ground-state dominance of a hyperbolic PDE is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspLadder
open Real MeasureTheory Set intervalIntegral Filter
open scoped Topology

def G(κ:ℝ)(z:ℝ×ℝ):ℝ:=separate (nu κ) (ground (nu κ)) z.1 z.2
def boundaryConstant(κ:ℝ):ℝ:=2*exp (nu κ*log 2)-1

theorem G_cont(κ:ℝ):Continuous (G κ):=by
  unfold G separate
  have L:Continuous (fun z:ℝ×ℝ=>(nu κ)*(z.1+z.2)/2):=
    ((continuous_fst.add continuous_snd).const_mul _).div_const 2
  exact (continuous_exp.comp L).mul ((ground_cont _).comp (continuous_fst.sub continuous_snd))

theorem G_first_cont(κ S:ℝ):Continuous (fun t:ℝ=>deriv (fun u=>G κ (u,S)) t):=by
  have E:(fun t:ℝ=>deriv (fun u=>G κ (u,S)) t)=
      (fun t=>exp (nu κ*(t+S)/2)*((nu κ/2)*ground (nu κ) (t-S)+ground1 (nu κ) (t-S))):=by
    funext t
    exact (separate_first (nu κ) t S (ground (nu κ)) (ground1 (nu κ)) (ground_deriv (nu κ))).deriv
  rw [E]
  have C:Continuous (ground1 (nu κ)):=continuous_iff_continuousAt.mpr
    (fun x=>(ground_second_jet (nu κ) x).continuousAt)
  exact (continuous_exp.comp (((continuous_id.add continuous_const).const_mul _).div_const 2)).mul
    ((((ground_cont _).const_mul (nu κ/2)).add C).comp (continuous_id.sub continuous_const))

theorem G_mixed(κ T S:ℝ)(K:0≤κ):
    HasDerivAt (fun s=>deriv (fun t=>G κ (t,s)) T)
      (kernel κ 0 (T,S)*G κ (T,S)) S:=by
  have J:=separate_mixed (nu κ) T S (ground (nu κ)) (ground1 (nu κ)) (ground2 (nu κ))
    (ground_deriv (nu κ)) (ground_second_jet (nu κ))
  rw [←J.deriv,actual_growing_mode κ T S K] at J
  exact J

theorem G_volterra(κ T S:ℝ)(K:0≤κ):
    G κ (T,S)=G κ (T,0)+G κ (0,S)-G κ (0,0)+step (kernel κ 0) (G κ) (T,S):=by
  have A:Continuous (kernel κ 0):=kernel_cont _ _ (by norm_num)
  have E:∀u:ℝ,(∫v in (0:ℝ)..S,kernel κ 0 (u,v)*G κ (u,v))=
      deriv (fun t=>G κ (t,S)) u-deriv (fun t=>G κ (t,0)) u:=by
    intro u
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _=>G_mixed κ u v K)
      (((A.mul (G_cont _)).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  unfold step
  simp_rw [E]
  rw [intervalIntegral.integral_sub ((G_first_cont κ S).intervalIntegrable _ _)
    ((G_first_cont κ 0).intervalIntegrable _ _)]
  have F(v:ℝ):∫u in (0:ℝ)..T,deriv (fun t=>G κ (t,v)) u=
      G κ (T,v)-G κ (0,v):=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro u _
      have J:=separate_first (nu κ) u v (ground (nu κ)) (ground1 (nu κ)) (ground_deriv (nu κ))
      rw [←J.deriv] at J
      exact J
    · exact (G_first_cont κ v).intervalIntegrable _ _
  rw [F S,F 0]
  ring

theorem G_pos(κ:ℝ)(z:ℝ×ℝ):0<G κ z:=by
  unfold G separate;exact mul_pos (exp_pos _) (ground_positive _ _)

theorem G_diagonal(κ T:ℝ):G κ (T,T)=exp (nu κ*T):=by
  unfold G separate ground
  rw [sub_self,zero_div,Real.cosh_zero,Real.log_one,mul_zero,Real.exp_zero,mul_one,
    show nu κ*(T+T)/2=nu κ*T by ring]

theorem G_axis(κ T:ℝ):G κ (T,0)=exp (nu κ*(T/2-log (cosh (T/2)))):=by
  unfold G separate ground
  simp only [add_zero,sub_zero,←Real.exp_add]
  congr 1;ring

theorem G_axis_even(κ T:ℝ):G κ (0,T)=G κ (T,0):=by
  unfold G separate
  rw [zero_add,add_zero,zero_sub,sub_zero,ground_even]

theorem axis_bound(κ T:ℝ)(K:0<κ)(H:0≤T):
    1≤G κ (T,0) ∧ G κ (T,0)≤exp (nu κ*log 2):=by
  rw [G_axis]
  have V:=nu_pos κ K
  have A:log (cosh (T/2))≤T/2:=by
    rw [←Real.log_exp (T/2)]
    apply Real.log_le_log (cosh_pos _)
    rw [Real.log_exp,Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -(T/2)≤T/2 by linarith)]
  have B:=cosh_log_bound T
  constructor
  · rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg V.le (sub_nonneg.mpr A))
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) V.le)

theorem G_rectangle_bound(κ T S u v:ℝ)(K:0<κ)
    (U:u∈Icc 0 T)(V:v∈Icc 0 S):
    G κ (u,v)≤exp (nu κ*(T+S)/2):=by
  unfold G separate ground
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have N:=nu_pos κ K
  have H:0≤log (cosh ((u-v)/2)):=Real.log_nonneg (Real.one_le_cosh _)
  nlinarith [mul_nonneg N.le H,mul_nonneg N.le (sub_nonneg.mpr U.2),
    mul_nonneg N.le (sub_nonneg.mpr V.2)]

theorem actual_ladder_growth_bound(κ T S:ℝ)(K:0<κ)(t:0≤T)(s:0≤S):
    (∑' n,ladder (kernel κ 0) n (T,S))≤G κ (T,S) ∧
      G κ (T,S)≤boundaryConstant κ*(∑' n,ladder (kernel κ 0) n (T,S)):=by
  apply positive_compare (kernel_cont _ _ (by norm_num)) (G_cont κ)
    (M:=κ/16) (D:=exp (nu κ*(T+S)/2)) (by positivity)
    (fun z=>by have H:=rung_bound κ 0 K.le (by norm_num) z;norm_num [Real.cos_zero] at H; exact H) t s
  intro u U v V
  have L:=axis_bound κ u K U.1
  have R:=axis_bound κ v K V.1
  rw [←G_axis_even κ v] at R
  have Z:G κ (0,0)=1:=by rw [G_diagonal];simp
  have E:=G_volterra κ u v K.le
  rw [Z] at E
  refine ⟨(G_pos κ _).le,G_rectangle_bound κ T S u v K U V,?_,?_⟩
  · linarith
  · unfold boundaryConstant;linarith

def ladderDiagonal(κ T:ℝ):ℝ:=∑' n,ladder (kernel κ 0) n (T,T)

theorem actual_cusp_rate(κ:ℝ)(K:0<κ):
    Tendsto (fun T:ℝ=>log (ladderDiagonal κ T)/T) atTop (𝓝 (nu κ)):=by
  have C:0<boundaryConstant κ:=by
    unfold boundaryConstant
    have V:=nu_pos κ K
    have E:1≤exp (nu κ*log 2):=by rw [←exp_zero];apply exp_le_exp.mpr;positivity
    linarith
  have B:∀ᶠ T:ℝ in atTop,nu κ-log (boundaryConstant κ)/T ≤ log (ladderDiagonal κ T)/T ∧
      log (ladderDiagonal κ T)/T≤nu κ:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T H
    have E:=actual_ladder_growth_bound κ T T K H.le H.le
    rw [G_diagonal] at E
    change ladderDiagonal κ T≤exp (nu κ*T) ∧ exp (nu κ*T)≤boundaryConstant κ*ladderDiagonal κ T at E
    have P:0<ladderDiagonal κ T:=by
      by_contra! N
      have J:=mul_nonpos_of_nonneg_of_nonpos C.le N
      linarith [exp_pos (nu κ*T),E.2]
    have L:=Real.log_le_log P E.1
    have R:=Real.log_le_log (exp_pos (nu κ*T)) E.2
    rw [Real.log_exp] at L R
    rw [Real.log_mul C.ne' P.ne'] at R
    constructor
    · apply (le_div_iff₀ H).2
      field_simp [H.ne']
      nlinarith
    · apply (div_le_iff₀ H).2
      exact L
  have L:Tendsto (fun T:ℝ=>nu κ-log (boundaryConstant κ)/T) atTop (𝓝 (nu κ)):=by
    have I:Tendsto (fun T:ℝ=>(T:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
    simpa only [div_eq_mul_inv,mul_zero,sub_zero] using tendsto_const_nhds.sub (I.const_mul (log (boundaryConstant κ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' L tendsto_const_nhds
    (B.mono (fun _ h=>h.1)) (B.mono (fun _ h=>h.2))

#print axioms G_volterra
#print axioms actual_ladder_growth_bound
#print axioms actual_cusp_rate
end AdS5CFT4.Perturbative.CuspLadder
