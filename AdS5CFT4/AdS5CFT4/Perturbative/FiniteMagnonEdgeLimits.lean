import AdS5CFT4.Perturbative.FiniteMagnonExcessJet

/-! Actual regular integral and small angle-change remainder of the
travelling finite magnon. The singular mass is calculated independently
by FiniteMagnonEdgeMassLimit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FiniteMagnonEdge
open Real Set Filter MeasureTheory
open scoped Topology Interval


abbrev ν:Measure ℝ:=volume.restrict (Ioc 0 (Real.pi/2))
def regular(a x:ℝ):ℝ:=x^2/(Z a x+x)
def angleError(v a x:ℝ):ℝ:=v*sqrt a*x/(Z a x*(Z a x+x))
def smallTerm(c a x:ℝ):ℝ:=c*(sqrt (1-a)-1)/((1+sqrt (1-a))*(Z a x+x))

theorem local_w_bound {c θ:ℝ}(C:0<c)(D:c<1)(H:θ∈Icc (0:ℝ) (Real.pi/2)):
    0  ≤  w c θ ∧ w c θ<1:=by
  have R:=w_range C D H
  have M:sqrt c<1:=by
    have E:sqrt c<sqrt 1:=sqrt_lt_sqrt C.le D
    simpa using E
  refine ⟨R.1,?_⟩
  exact (mul_le_of_le_one_right (sqrt_nonneg c) (sin_le_one θ)).trans_lt M

theorem Z_limit(x:ℝ)(X:0  ≤  x):
    Tendsto (fun a=>Z a x) rightZero (𝓝 x):=by
  have C:Continuous (fun a=>Z a x):=by unfold Z;fun_prop
  have E:Tendsto (fun a=>Z a x) rightZero (𝓝 (Z 0 x)):=
    C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa [Z,Real.sqrt_sq_eq_abs,abs_of_nonneg X] using E

theorem regular_point(x:ℝ)(X:0  ≤  x):
    Tendsto (fun a=>regular a x) rightZero (𝓝 (x/2)):=by
  by_cases H:x=0
  · subst x
    simp [regular]
  · have T:=(tendsto_const_nhds (x:=x^2)).div ((Z_limit x X).add_const x)
      (show x+x≠0 by intro E;apply H;linarith)
    have E:x^2/(x+x)=x/2:=by field_simp [H] <;>ring
    rw [E] at T
    exact T.congr (fun a=>rfl)

theorem regular_integral_limit {c:ℝ}(C:0<c)(D:c<1):
    Tendsto (fun a=>∫ θ in (0:ℝ)..(Real.pi/2),regular a (w c θ)) rightZero
      (𝓝 (sqrt c/2)):=by
  have H:=tendsto_integral_filter_of_dominated_convergence (μ:=ν)
    (F:=fun a θ=>regular a (w c θ)) (f:=fun θ=>w c θ/2) (fun _=>1)
    (Eventually.of_forall (fun a=>(show Measurable (fun θ=>regular a (w c θ)) by
      unfold regular w Z;fun_prop).aestronglyMeasurable))
    (by
      filter_upwards [right_small] with a A
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ Θ
      obtain ⟨X,Y⟩:=local_w_bound C D ⟨Θ.1.le,Θ.2⟩
      have Z0:0<Z a (w c θ)+w c θ:=by linarith [Z_pos A.1 A.2 (w c θ)]
      unfold regular
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact (div_le_iff₀ Z0).mpr (by nlinarith [Z_pos A.1 A.2 (w c θ)]))
    (integrable_const 1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ Θ
      exact regular_point _ (local_w_bound C D ⟨Θ.1.le,Θ.2⟩).1)
  have E:(∫ θ in (0:ℝ)..(Real.pi/2),w c θ/2)=sqrt c/2:=by
    unfold w
    simp_rw [show ∀ θ:ℝ,sqrt c*sin θ/2=(sqrt c/2)*sin θ by intro θ;ring]
    rw [intervalIntegral.integral_const_mul,integral_sin]
    simp
  have P:0  ≤  Real.pi/2:=by positivity
  rw [intervalIntegral.integral_of_le P] at E
  rw [E] at H
  simpa only [intervalIntegral.integral_of_le P] using H

theorem smallTerm_bound{a c x:ℝ}(A:0<a)(B:a<1)(C:0<c)(X:0  ≤  x):
    |smallTerm c a x|  ≤  c*sqrt a:=by
  have Z0:0<Z a x:=Z_pos A B x
  have Q:sqrt a  ≤  Z a x:=sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr B.le) (sq_nonneg x)])
  have S:1  ≤  1+sqrt (1-a):=by linarith [sqrt_nonneg (1-a)]
  have T:0<sqrt a:=sqrt_pos.mpr A
  unfold smallTerm
  rw [sqrt_sub A B,abs_div,abs_mul,abs_of_pos C,abs_div,abs_neg,abs_of_pos A,abs_of_nonneg
    (show 0  ≤  1+sqrt (1-a) by positivity),abs_of_pos (by positivity)]
  apply (div_le_iff₀ (by positivity)).mpr
  have E:a/(1+sqrt (1-a))  ≤  a:=div_le_self A.le S
  have W:sqrt a*(1+sqrt (1-a))*(Z a x+x) ≥ a:=by
    have F:sqrt a*(Z a x+x) ≥ a:=by
      have H:=mul_le_mul_of_nonneg_left (show sqrt a  ≤  Z a x+x by linarith) T.le
      rwa [←pow_two,sq_sqrt A.le] at H
    have H:=mul_le_mul_of_nonneg_left S (show 0  ≤  sqrt a*(Z a x+x) by positivity)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left E C.le,mul_le_mul_of_nonneg_left W C.le]

theorem angleError_point(v x:ℝ)(X:0  ≤  x):
    Tendsto (fun a=>angleError v a x) rightZero (𝓝 0):=by
  by_cases H:x=0
  · subst x; simp [angleError]
  · have J:Tendsto (fun a:ℝ=>sqrt a) rightZero (𝓝 0):=by
      simpa using continuous_sqrt.continuousAt (x:=0).tendsto.mono_left
        (show rightZero  ≤  𝓝 (0:ℝ) from nhdsWithin_le_nhds)
    have N:x*(x+x)≠0:=by intro E;apply H;nlinarith
    have E:=((J.const_mul v).mul_const x).div ((Z_limit x X).mul ((Z_limit x X).add_const x)) N
    simp only [mul_zero,zero_mul,zero_div] at E
    exact E.congr (fun a=>rfl)

theorem angleError_bound{a v x:ℝ}(A:0<a)(B:a<1)(V:0<v)(X:0  ≤  x):
    |angleError v a x|  ≤  v:=by
  have Z0:0<Z a x:=Z_pos A B x
  have Q:sqrt a  ≤  Z a x:=sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr B.le) (sq_nonneg x)])
  unfold angleError
  rw [abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by positivity)).mpr
  have E:=mul_le_mul_of_nonneg_right Q X
  have H:=mul_nonneg Z0.le Z0.le
  nlinarith [mul_le_mul_of_nonneg_left E V.le,mul_nonneg V.le H]

theorem angle_error_integral_limit{v c:ℝ}(V:0<v)(C:0<c)(D:c<1):
    Tendsto (fun a=>∫ θ in (0:ℝ)..(Real.pi/2),angleError v a (w c θ))
      rightZero (𝓝 0):=by
  have H:=tendsto_integral_filter_of_dominated_convergence (μ:=ν)
    (F:=fun a θ=>angleError v a (w c θ)) (f:=fun _=>0) (fun _=>v)
    (Eventually.of_forall (fun a=>(show Measurable (fun θ=>angleError v a (w c θ)) by
      unfold angleError w Z;fun_prop).aestronglyMeasurable))
    (by
      filter_upwards [right_small] with a A
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ Θ
      exact (show ‖angleError v a (w c θ)‖  ≤  v from
        angleError_bound A.1 A.2 V (local_w_bound C D ⟨Θ.1.le,Θ.2⟩).1))
    (integrable_const v)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ Θ
      exact angleError_point v _ (local_w_bound C D ⟨Θ.1.le,Θ.2⟩).1)
  have P:0  ≤  Real.pi/2:=by positivity
  simpa only [integral_zero,intervalIntegral.integral_of_le P] using H

#print axioms regular_integral_limit
#print axioms angle_error_integral_limit
end AdS5CFT4.Perturbative.FiniteMagnonEdge
