import AdS5CFT4.Localization.SurfaceBubbleStringLength
/-! Actual finite-cutoff distance and renormalized ray length
for each source of the fully backreacted surface bubbling.
The source height sign can be changed for the unfolded
reflected path; no stability claim is made. -/
noncomputable section
open Real Finset Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.SurfaceBubbleString

def ray(v p:Fin 3 → ℝ)(t:ℝ):Fin 3 → ℝ:=fun i=>v i/t-p i
def renorm(v p:Fin 3 → ℝ)(t:ℝ):ℝ:=speed (ray v p t)-1/t
def normalizedRadical(v p:Fin 3 → ℝ)(t:ℝ):ℝ:=sqrt (1-2*dot v p*t+sqLength p*t^2)

theorem ray_sq(v p:Fin 3 → ℝ)(t:ℝ)(T:t ≠ 0)(U:sqLength v=1):
    t^2*sqLength (ray v p t)=1-2*dot v p*t+sqLength p*t^2:=by
  unfold sqLength ray dot
  rw [mul_sum]
  have E(i:Fin 3):t^2*(v i/t-p i)^2=v i^2-2*v i*p i*t+(p i)^2*t^2:=by
    field_simp [T];ring
  simp_rw [E,sum_add_distrib,sum_sub_distrib,←sum_mul]
  have H:(∑i:Fin 3,2*v i*p i) = 2*∑i,v i*p i:=by
    rw [mul_sum];apply sum_congr rfl;intro i _;ring
  unfold sqLength at U
  rw [H,U]

theorem actual_scaled_speed(v p:Fin 3 → ℝ)(t:ℝ)(T:0 < t)(U:sqLength v=1):
    t*speed (ray v p t)=normalizedRadical v p t:=by
  unfold speed normalizedRadical
  rw [←ray_sq v p t T.ne' U,sqrt_mul (sq_nonneg _),sqrt_sq T.le]

theorem radius_cont(v p:Fin 3 → ℝ):Continuous (normalizedRadical v p):=by unfold normalizedRadical;fun_prop

theorem radius_zero(v p:Fin 3 → ℝ):normalizedRadical v p 0=1:=by norm_num [normalizedRadical]

theorem renorm_actual(v p:Fin 3 → ℝ)(t:ℝ)(T:0 < t)(U:sqLength v=1):
    renorm v p t=(-2*dot v p+sqLength p*t)/(normalizedRadical v p t+1):=by
  have E:=actual_scaled_speed v p t T U
  have H:0 ≤  1-2*dot v p*t+sqLength p*t^2:=by rw [←ray_sq v p t T.ne' U];unfold sqLength;positivity
  have P:(normalizedRadical v p t)^2=1-2*dot v p*t+sqLength p*t^2:=sq_sqrt H
  have K:normalizedRadical v p t+1 ≠ 0:=by unfold normalizedRadical;positivity
  have G:speed (ray v p t)=normalizedRadical v p t/t:=(eq_div_iff T.ne').2 (by simpa [mul_comm] using E)
  unfold renorm
  rw [G]
  field_simp [T.ne',K]
  linear_combination P

theorem renorm_limit(v p:Fin 3 → ℝ)(U:sqLength v=1):
    Tendsto (renorm v p) (𝓝[>] (0:ℝ)) (𝓝 (-dot v p)):=by
  have X:ContinuousAt (fun t:ℝ=>(-2*dot v p+sqLength p*t)/(normalizedRadical v p t+1)) 0:=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
      ((radius_cont v p).continuousAt.add continuousAt_const) (by change normalizedRadical v p 0+1 ≠ 0;rw [radius_zero];norm_num)
  have Y:=X.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have E:(-2*dot v p+sqLength p*0)/(normalizedRadical v p 0+1)= -dot v p:=by rw [radius_zero];ring
  rw [E] at Y
  apply Y.congr'
  filter_upwards [self_mem_nhdsWithin] with t T
  exact (renorm_actual v p t T U).symm

def mirror(p:Fin 3 → ℝ):Fin 3 → ℝ:=![p 0,p 1,-p 2]

theorem mirror_dot(v p:Fin 3 → ℝ):dot v (mirror p)=v 0*p 0+v 1*p 1-v 2*p 2:=by
  unfold dot mirror
  simp [Fin.sum_univ_three]
  ring

theorem mirror_sq(p:Fin 3 → ℝ):sqLength (mirror p)=sqLength p:=by
  unfold mirror sqLength
  simp [Fin.sum_univ_three]

theorem physical_signed_area(v p:Fin 3 → ℝ)(U:sqLength v=1)(lam:ℝ):
    Tendsto (fun t=>sqrt lam*renorm v p t) (𝓝[>] (0:ℝ)) (𝓝 (-sqrt lam*dot v p))∧
    Tendsto (fun t=>sqrt lam*renorm v (mirror p) t) (𝓝[>] (0:ℝ))
      (𝓝 (-sqrt lam*(v 0*p 0+v 1*p 1-v 2*p 2))) :=by
  constructor
  · simpa [mul_neg,neg_mul] using (renorm_limit v p U).const_mul (sqrt lam)
  · rw [←mirror_dot]
    simpa [mul_neg,neg_mul] using (renorm_limit v (mirror p) U).const_mul (sqrt lam)

#print axioms renorm_actual
#print axioms renorm_limit
#print axioms physical_signed_area
end AdS5CFT4.Localization.SurfaceBubbleString
