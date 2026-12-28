import AdS5CFT4.Perturbative.FiniteMagnonEdgeKernel

/-! The actual curved turning-point denominator has the same singular
mass as the independent ideal boundary layer. The estimate is uniform
at the turning point and excludes the nonphysical a=0 substitution. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FiniteMagnonEdge
open Real Set Filter MeasureTheory
open scoped Topology Interval


theorem ratio_limit{c:ℝ}(C:0<c):
    Tendsto (fun a=>ratio a (sqrt c)) rightZero (𝓝 0):=by
  have H:ContinuousAt (fun a:ℝ=>ratio a (sqrt c)) 0:=by
    have D:Continuous (fun a:ℝ=>(z a (sqrt c)+sqrt c)^2):=by unfold z;fun_prop
    unfold ratio
    apply continuousAt_id.div D.continuousAt
    change (z 0 (sqrt c)+sqrt c)^2≠0
    unfold z
    simp only [zero_add,sqrt_sq_eq_abs,abs_of_nonneg (sqrt_nonneg c)]
    positivity
  have E:=H.tendsto.mono_left (show rightZero ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  simpa [ratio] using E

theorem weighted_mass_limit{c:ℝ}(C:0<c):
    Tendsto (fun a=>weightedMass a c) rightZero (𝓝 (1/(2*sqrt c))):=by
  have S:sqrt c≠0:=sqrt_ne_zero'.mpr C
  have H:=(( (tendsto_const_nhds (x:=(1:ℝ))).sub (ratio_limit C)).div_const (2:ℝ)).div_const (sqrt c)
  have J:((1-0:ℝ)/2)/sqrt c=1/(2*sqrt c):=by ring
  rw [J] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with a A
  have E:=exact_weighted_mass (show 0<a from A) C
  have F:sqrt c*weightedMass a c=(1-ratio a (sqrt c))/2:=by
    unfold weightedMass
    rw [←intervalIntegral.integral_const_mul]
    convert E using 1
    apply intervalIntegral.integral_congr
    intro t _
    ring
  symm
  apply (eq_div_iff S).mpr
  simpa [mul_comm] using F

theorem mass_limit{c:ℝ}(C:0<c):
    Tendsto (fun a=>mass a c) rightZero (𝓝 (1/(2*sqrt c))):=by
  have W:=weighted_mass_limit C
  have E:Tendsto (fun a:ℝ=>Real.pi/2*sqrt a/c) rightZero (𝓝 0):=by
    have H:ContinuousAt (fun a:ℝ=>Real.pi/2*sqrt a/c) 0:=by fun_prop
    simpa using H.tendsto.mono_left (show rightZero ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' W (by simpa using W.add E) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with a A
    linarith [(mass_compare (show 0<a from A) C).1]
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with a A
    linarith [(mass_compare (show 0<a from A) C).2]

def Z(a x:ℝ):ℝ:=sqrt (a+(1-a)*x^2)
def curved(a x:ℝ):ℝ:=a*(1-x^2)/(Z a x*(Z a x+x)^2)
def curvedMass(a c:ℝ):ℝ:=∫ θ in (0:ℝ)..(Real.pi/2),curved a (w c θ)

theorem Z_pos{a:ℝ}(A:0<a)(B:a<1)(x:ℝ):0<Z a x:=sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg A (mul_nonneg (by linarith) (sq_nonneg _)))
theorem Z_sq{a:ℝ}(A:0<a)(B:a<1)(x:ℝ):(Z a x)^2=a+(1-a)*x^2:=sq_sqrt
    (add_nonneg A.le (mul_nonneg (by linarith) (sq_nonneg _)))

theorem curved_compare{a x:ℝ}(A:0<a)(B:a<1)(X:0 ≤ x)(Y:x ≤ 1):
    (1-x^2)*ideal a x ≤ curved a x ∧
      curved a x ≤ ideal a x/(sqrt (1-a))^3:=by
  have h:0<sqrt (1-a):=sqrt_pos.mpr (by linarith)
  have h1:sqrt (1-a) ≤ 1:=by
    have W:sqrt (1-a) ≤ sqrt 1:=sqrt_le_sqrt (by linarith)
    simpa using W
  have K:Z a x ≤ z a x:=sqrt_le_sqrt (by nlinarith [mul_nonneg A.le (sq_nonneg x)])
  have D:sqrt (1-a)*z a x ≤ Z a x:=by
    unfold z Z
    rw [←sqrt_mul (by linarith : 0 ≤ 1-a)]
    apply sqrt_le_sqrt
    nlinarith [sq_nonneg a]
  have E:sqrt (1-a)*(z a x+x) ≤ Z a x+x:=by
    have F:=mul_le_of_le_one_left X h1
    linarith [show sqrt (1-a)*(z a x+x)=sqrt (1-a)*z a x+sqrt (1-a)*x by ring]
  have z0:=z_pos A x
  have Z0:=Z_pos A B x
  have z1:0<z a x+x:=by linarith
  have Z1:0<Z a x+x:=by linarith
  have L:0 ≤ 1-x^2:=by nlinarith
  have W:Z a x*(Z a x+x)^2 ≤ z a x*(z a x+x)^2:=
    mul_le_mul K (pow_le_pow_left₀ Z1.le (by linarith) 2) (sq_nonneg _) z0.le
  have V:(sqrt (1-a))^3*(z a x*(z a x+x)^2) ≤ Z a x*(Z a x+x)^2:=by
    calc
      _=(sqrt (1-a)*z a x)*(sqrt (1-a)*(z a x+x))^2:=by ring
      _ ≤ _:=mul_le_mul D (pow_le_pow_left₀ (by positivity) E 2) (sq_nonneg _) Z0.le
  unfold ideal curved
  constructor
  · rw [←mul_div_assoc]
    rw [mul_comm (1-x^2) a]
    exact div_le_div_of_nonneg_left (mul_nonneg A.le L) (by positivity) W
  · rw [div_div]
    have G:a*(1-x^2) ≤ a:=by nlinarith [mul_nonneg A.le (sq_nonneg x)]
    exact (div_le_div_of_nonneg_right G (by positivity)).trans
      (div_le_div_of_nonneg_left A.le (by positivity) (by simpa [mul_comm] using V))

theorem w_range{c θ:ℝ}(C:0<c)(D:c<1)(H:θ∈Icc (0:ℝ) (Real.pi/2)):
    0 ≤ w c θ ∧ w c θ ≤ 1:=by
  have S:0 ≤ sin θ:=sin_nonneg_of_nonneg_of_le_pi H.1 (by linarith [H.2,Real.pi_pos])
  have V:sqrt c ≤ 1:=by rw [←sqrt_one];exact sqrt_le_sqrt D.le
  unfold w
  exact ⟨by positivity,(mul_le_of_le_one_right (sqrt_nonneg c) (sin_le_one θ)).trans V⟩

theorem curved_mass_bounds{a c:ℝ}(A:0<a)(B:a<1)(C:0<c)(D:c<1):
    mass a c-Real.pi/2*sqrt a ≤ curvedMass a c ∧
      curvedMass a c ≤ mass a c/(sqrt (1-a))^3:=by
  have I:Continuous (fun θ=>ideal a (w c θ)):=(ideal_cont A).comp (by unfold w;fun_prop)
  have W:Continuous (w c):=by unfold w;fun_prop
  have ZC:Continuous (fun θ:ℝ=>Z a (w c θ)):= (show Continuous (Z a) by unfold Z;fun_prop).comp W
  have NC:Continuous (fun θ:ℝ=>a*(1-(w c θ)^2)):=continuous_const.mul (continuous_const.sub (W.pow 2))
  have DC:Continuous (fun θ:ℝ=>Z a (w c θ)*(Z a (w c θ)+w c θ)^2):=ZC.mul ((ZC.add W).pow 2)
  have K:ContinuousOn (fun θ=>curved a (w c θ)) (Icc (0:ℝ) (Real.pi/2)):=by
    unfold curved
    refine NC.continuousOn.div DC.continuousOn ?_
    intro θ Θ
    obtain ⟨X,Y⟩:=w_range C D Θ
    exact mul_ne_zero (Z_pos A B _).ne' (pow_ne_zero 2 (by linarith [Z_pos A B (w c θ)]))
  have P:0 ≤ Real.pi/2:=by positivity
  have KC:IntervalIntegrable (fun θ=>curved a (w c θ)) volume 0 (Real.pi/2):=
    K.intervalIntegrable_of_Icc P
  constructor
  · have F0:Continuous (fun _ : ℝ=>sqrt a):=continuous_const
    have T:=intervalIntegral.integral_mono_on P
      ((I.sub F0).intervalIntegrable ..) KC
      (fun θ Θ=>by
        obtain ⟨X,Y⟩:=w_range C D Θ
        have E:=(curved_compare A B X Y).1
        have F:=weighted_ideal_bound A X
        change ideal a (w c θ)-sqrt a ≤ curved a (w c θ)
        nlinarith)
    change (∫ θ in (0:ℝ)..(Real.pi/2),ideal a (w c θ)-sqrt a) ≤ curvedMass a c at T
    rw [intervalIntegral.integral_sub (I.intervalIntegrable ..) (continuous_const.intervalIntegrable ..)]
      at T
    simpa [mass,curvedMass,smul_eq_mul] using T
  · have T:=intervalIntegral.integral_mono_on P KC
      ((I.div_const ((sqrt (1-a))^3)).intervalIntegrable ..)
      (fun θ Θ=>by
        obtain ⟨X,Y⟩:=w_range C D Θ
        exact (curved_compare A B X Y).2)
    rw [intervalIntegral.integral_div] at T
    exact T

theorem right_small:∀ᶠ a:ℝ in rightZero,0<a ∧ a<1:=by
  have H:∀ᶠ a:ℝ in 𝓝 (0:ℝ),a<1:=Iio_mem_nhds (by norm_num)
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),
    H.filter_mono (show rightZero ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)] with a A B
  exact ⟨A,B⟩

theorem curved_mass_limit{c:ℝ}(C:0<c)(D:c<1):
    Tendsto (fun a=>curvedMass a c) rightZero (𝓝 (1/(2*sqrt c))):=by
  have M:=mass_limit C
  have H:Tendsto (fun a:ℝ=>Real.pi/2*sqrt a) rightZero (𝓝 0):=by
    have E:ContinuousAt (fun a:ℝ=>Real.pi/2*sqrt a) 0:=by fun_prop
    simpa using E.tendsto.mono_left (show rightZero ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  have J:Tendsto (fun a:ℝ=>(sqrt (1-a))^3) rightZero (𝓝 1):=by
    have E:ContinuousAt (fun a:ℝ=>(sqrt (1-a))^3) 0:=by fun_prop
    simpa using E.tendsto.mono_left (show rightZero ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  have L:=M.sub H
  have U:=M.div J one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using L) (by simpa using U) ?_ ?_
  · filter_upwards [right_small] with a H
    exact (curved_mass_bounds H.1 H.2 C D).1
  · filter_upwards [right_small] with a H
    exact (curved_mass_bounds H.1 H.2 C D).2

#print axioms mass_limit
#print axioms curved_mass_limit
end AdS5CFT4.Perturbative.FiniteMagnonEdge
