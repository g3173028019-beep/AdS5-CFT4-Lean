import AdS5CFT4.Localization.JointHermiteGapContinuousLimit
/-! The actual positive two-eigenvalue Hermite measure controls
moving interactions at arbitrarily strong 't Hooft scales. The
limit does not silently exchange rank and strong-coupling limits.
Use continuous shrinking collision windows, their independently
proved fixed-window limit and the no-atom semicircle convolution. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.JointHermite

def smallGap(k:ℕ)(z:ℝ):ℝ:=max 0 (min 1 (2-(k+1:ℝ)*|z|))
lemma small_cont(k:ℕ):Continuous (smallGap k):=by unfold smallGap;fun_prop
lemma small_bounds(k:ℕ)(z:ℝ):0≤smallGap k z ∧ smallGap k z≤1:=by
  unfold smallGap
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
lemma small_one(k:ℕ)(z:ℝ)(H:(k+1:ℝ)*|z|≤1):smallGap k z=1:=by
  unfold smallGap
  rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
lemma small_zero(k:ℕ)(z:ℝ)(H:2≤(k+1:ℝ)*|z|):smallGap k z=0:=by
  unfold smallGap
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith)
lemma small_quad(k:ℕ)(z:ℝ):|smallGap k z|≤1*(1+z^2):=by
  have H:=small_bounds k z
  rw [abs_of_nonneg H.1]
  nlinarith [H.2,sq_nonneg z]
theorem gap_atomless:∀ᵐp:ℝ×ℝ ∂PlanarGap.plane,p.1-p.2≠0:=by
  haveI:NullSingletonClass PlanarGap.sphereMeasure:=by unfold PlanarGap.sphereMeasure;infer_instance
  have E:MeasurableSet {p:ℝ×ℝ|p.1-p.2≠0}:=
    (measurableSet_singleton (0:ℝ)).preimage (measurable_fst.sub measurable_snd) |>.compl
  apply (Measure.ae_prod_iff_ae_ae E).2
  filter_upwards with x
  filter_upwards [PlanarGap.sphereMeasure.ae_ne x] with y hy
  exact sub_ne_zero.mpr hy.symm
theorem small_pointwise{z:ℝ}(H:z≠0):Tendsto (fun k:ℕ↦smallGap k z) atTop (𝓝 0):=by
  have A:Tendsto (fun k:ℕ↦((k:ℝ)+1)*|z|) atTop atTop:=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const (abs_pos.mpr H)
  apply tendsto_const_nhds.congr'
  filter_upwards [A.eventually (eventually_ge_atTop (2:ℝ))] with k K
  exact (small_zero k z K).symm
theorem small_planar:Tendsto (fun k:ℕ↦PlanarGap.average (smallGap k)) atTop (𝓝 0):=by
  have A:=tendsto_integral_filter_of_dominated_convergence (μ:=PlanarGap.plane) (l:=(atTop:Filter ℕ))
    (F:=fun (k:ℕ) (p:ℝ×ℝ)↦smallGap k (p.1-p.2)) (f:=fun _↦(0:ℝ))
    (fun _↦1)
    (Eventually.of_forall (fun k↦((small_cont k).comp (by fun_prop)).aestronglyMeasurable))
    ?_ (integrable_const _) ?_
  · simpa [PlanarGap.average] using A
  · exact Eventually.of_forall (fun k↦Eventually.of_forall (fun p↦by
      rw [Real.norm_eq_abs,abs_of_nonneg (small_bounds k _).1]
      exact (small_bounds k _).2))
  · exact gap_atomless.mono (fun p H↦small_pointwise H)

theorem fixed_window(k:ℕ):Tendsto (fun n:ℕ↦gapAverage (n+2) (smallGap k)) atTop
    (𝓝 (PlanarGap.average (smallGap k))):=
  gap_continuous_limit _ (small_cont k) (by norm_num) (small_quad k)

theorem gap_actual_mass(n:ℕ):gapAverage (n+2) (fun _↦1)=(n+1:ℝ)/(n+2):=by
  unfold gapAverage
  simp only [one_mul]
  rw [pairKernel_mass]
  push_cast
  field_simp
  <;>ring

theorem gap_add_const_bump(n k:ℕ)(a b:ℝ):
    gapAverage (n+2) (fun z↦a+b*smallGap k z)=a*gapAverage (n+2) (fun _↦1)+b*gapAverage (n+2) (smallGap k):=by
  have C:=gap_quad_L1 (n+2) (fun _↦(1:ℝ)) measurable_const (by norm_num:0≤(1:ℝ))
    (fun z↦by simp;positivity)
  have D:=gap_quad_L1 (n+2) (smallGap k) (small_cont k).measurable (by norm_num) (small_quad k)
  unfold gapAverage
  simp only [one_mul] at C ⊢
  simp_rw [add_mul,mul_assoc]
  rw [integral_add (C.const_mul _) (D.const_mul _),integral_const_mul,integral_const_mul]
  ring

theorem gap_error_control(n:ℕ)(g:ℝ→ℝ)(c C:ℝ)(G:Measurable g)(C0:0≤C)(B:∀x,|g x|≤C):
    |gapAverage (n+2) g-gapAverage (n+2) (fun _↦c)|≤gapAverage (n+2) (fun z↦|g z-c|):=by
  have I:=gap_quad_L1 (n+2) g G C0 (fun z↦(B z).trans (by nlinarith [mul_nonneg C0 (sq_nonneg z)]))
  have H:=gap_quad_L1 (n+2) (fun _↦c) measurable_const (abs_nonneg c)
    (fun z↦by nlinarith [mul_nonneg (abs_nonneg c) (sq_nonneg z)])
  unfold gapAverage
  rw [←sub_div,abs_div,abs_of_nonneg (sq_nonneg ((n+2:ℕ):ℝ))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [←integral_sub I H]
  refine (abs_integral_le_integral_abs).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with p
  change |g (scaledGap (n+2) p)*pairKernel (n+2) p.1 p.2-c*pairKernel (n+2) p.1 p.2|=
    |g (scaledGap (n+2) p)-c| * pairKernel (n+2) p.1 p.2
  rw [←sub_mul,abs_mul,abs_of_nonneg (pair_nonnegative _ _ _)]
lemma gap_const_limit(c:ℝ):Tendsto (fun n:ℕ↦gapAverage (n+2) (fun _↦c)) atTop (𝓝 c):=by
  have A:=gap_continuous_limit (fun _↦c) continuous_const (abs_nonneg c)
    (fun z↦by nlinarith [mul_nonneg (abs_nonneg c) (sq_nonneg z)])
  simpa [PlanarGap.average] using A

/-- A genuinely moving test, on the original positive finite-color
measure. No finite-rank support restriction or uniform eigenvalue
separation is used. -/
theorem moving_strong(f:ℝ→ℝ)(F:Measurable f)(c C:ℝ)(C0:0≤C)(B:∀x,|f x|≤C)
    (limitAbs:∀ε>0,∃R>0,∀x,R≤|x|→|f x-c|<ε)
    (u:ℕ→ℝ)(U:Tendsto u atTop atTop):
    Tendsto (fun n:ℕ↦gapAverage (n+2) (fun z↦f (u n*z))) atTop (𝓝 c):=by
  rw [Metric.tendsto_nhds]
  intro ε E
  let D:=C+|c|+1
  have D0:0<D:=by unfold D;positivity
  obtain ⟨R,R0,RB⟩:=limitAbs (ε/4) (by positivity)
  obtain ⟨k,K⟩:∃k:ℕ,|PlanarGap.average (smallGap k)|<ε/(8*D):=by
    have A:=Metric.tendsto_nhds.mp small_planar (ε/(8*D)) (by positivity)
    exact A.exists.imp (fun k K↦by simpa [Real.dist_eq] using K)
  have P:=Metric.tendsto_nhds.mp (fixed_window k) (ε/(8*D)) (by positivity)
  have Q:=Metric.tendsto_nhds.mp (gap_const_limit c) (ε/4) (by positivity)
  filter_upwards [U.eventually (eventually_ge_atTop ((k+1:ℝ)*R)),P,Q] with n un Pn Qn
  have u0:0≤u n:=le_trans (by positivity) un
  have H(z:ℝ):|f (u n*z)-c|≤ε/4+D*smallGap k z:=by
    by_cases T:(k+1:ℝ)*|z|≤1
    · rw [small_one k z T,mul_one]
      have A:=abs_sub (f (u n*z)) c
      unfold D
      linarith [B (u n*z)]
    · have A:(k+1:ℝ)*R*|z|≤u n*|z|:=mul_le_mul_of_nonneg_right un (abs_nonneg z)
      have B': R≤|u n*z|:=by
        rw [abs_mul,abs_of_nonneg u0]
        nlinarith [mul_nonneg R0.le (sub_nonneg.mpr (le_of_not_ge T))]
      exact (RB _ B').le.trans (by nlinarith [mul_nonneg D0.le (small_bounds k z).1])
  let g:=fun z:ℝ↦f (u n*z)
  have gm:Measurable g:=F.comp (measurable_const.mul measurable_id)
  have errL1:=gap_quad_L1 (n+2) (fun z↦|g z-c|) (by simpa only [Function.comp_def,Pi.sub_apply,Real.norm_eq_abs] using measurable_norm.comp (gm.sub (measurable_const (a:=c))))
    (show 0≤C+|c| by positivity) (fun z↦by
      rw [abs_abs]
      have V:=abs_sub (g z) c
      nlinarith [B (u n*z),mul_nonneg (show 0≤C+|c| by positivity) (sq_nonneg z)])
  have envL1:=gap_quad_L1 (n+2) (fun z↦ε/4+D*smallGap k z)
    (by apply Continuous.measurable; exact continuous_const.add ((small_cont k).const_mul D))
    (show 0≤ε/4+D by positivity) (fun z↦by
      have A:=small_bounds k z
      rw [abs_of_nonneg (add_nonneg (by positivity) (mul_nonneg D0.le A.1))]
      nlinarith [mul_le_mul_of_nonneg_left A.2 D0.le,
        mul_nonneg (show 0≤ε/4+D by positivity) (sq_nonneg z)])
  have M:=gap_average_mono (n+2) _ _ errL1 envL1 H
  rw [gap_add_const_bump,gap_actual_mass] at M
  rw [Real.dist_eq] at Pn Qn ⊢
  have W:gapAverage (n+2) (smallGap k)<ε/(4*D):=by
    have L:=abs_lt.mp Pn
    have T:=abs_lt.mp K
    have A:ε/(8*D)+ε/(8*D)=ε/(4*D):=by field_simp <;> ring
    linarith
  have normBound:(n+1:ℝ)/(n+2)≤1:=by apply (div_le_one (by positivity)).2;linarith
  have M':gapAverage (n+2) (fun z↦|g z-c|)<ε/2:=by
    have A:=mul_le_mul_of_nonneg_left normBound (show 0≤ε/4 by positivity)
    have T:=mul_lt_mul_of_pos_left W D0
    have E':D*(ε/(4*D))=ε/4:=by field_simp
    rw [E'] at T
    linarith
  have X:=gap_error_control n g c C gm C0 (fun z↦B _)
  have Y:=abs_sub_le (gapAverage (n+2) g) (gapAverage (n+2) (fun _↦c)) c
  change |gapAverage (n+2) g-c|<ε
  linarith
#print axioms small_planar
#print axioms moving_strong
end AdS5CFT4.Localization.JointHermite
