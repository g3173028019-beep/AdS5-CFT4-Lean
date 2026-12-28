import AdS5CFT4.Gauge.ChemicalProbeGeometry
/-! True UV grand-Hamiltonian asymptotics of the selected D3
initial states, with angular momentum legitimately varying with
r on each trial configuration. The order-r⁴ DBI/WZ pieces
cancel; remaining centrifugal term is unbounded below for every
nonzero real chemical potential. Fixed neutral background only.
-/
noncomputable section
namespace AdS5CFT4.Gauge.ChemicalProbe
open Real Filter Set
open scoped Topology
def gap(h μ r:ℝ):ℝ:=1-μ^2/r^2-h^4/r^4
theorem actual_gap{h μ r:ℝ}(hr:0<r):lapse h r-μ^2=r^2*gap h μ r:=by
  unfold lapse gap
  field_simp [hr.ne'] <;>ring
theorem gap_limit(h μ:ℝ):Tendsto (gap h μ) atTop (𝓝 1):=by
  have A:=tendsto_inv_atTop_zero (𝕜:=ℝ)
  have V: Tendsto (fun r:ℝ=>h^4/r^4) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,inv_pow] using ((A.pow 4).const_mul (h^4))
  have W:Tendsto (fun r:ℝ=>μ^2/r^2) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,inv_pow] using ((A.pow 2).const_mul (μ^2))
  have H:=((W.const_sub 1).sub V)
  change Tendsto (fun r:ℝ=>1-μ^2/r^2-h^4/r^4) atTop (𝓝 1)
  simpa only [sub_zero] using H
theorem actual_large_radius_valid(h μ:ℝ):
    ∀ᶠ r:ℝ in atTop,0<r ∧ 0<lapse h r-μ^2:=by
  have G:∀ᶠr:ℝ in atTop,0<gap h μ r:=(gap_limit h μ) (Ioi_mem_nhds (by norm_num:0<(1:ℝ)))
  filter_upwards [G,eventually_gt_atTop (0:ℝ)] with r hr hp
  refine ⟨hp,?_⟩
  rw [actual_gap hp]
  positivity

theorem actual_rationalized_trial {T h r μ:ℝ}(hr:0<r)(hg:0<gap h μ r):
    grand T h r μ μ/r^2=
      T*(-(μ^2+h^4/r^2)/(1+sqrt (gap h μ r))+h^4/r^2):=by
  have C:sqrt (lapse h r-μ^2)=r*sqrt (gap h μ r):=by
    rw [actual_gap hr,sqrt_mul (sq_nonneg r),sqrt_sq hr.le]
  rw [actual_grand_trial,C]
  have S:(sqrt (gap h μ r)-1)*(1+sqrt (gap h μ r))=gap h μ r-1:=by
    nlinarith [sq_sqrt hg.le]
  have E:r^2*(sqrt (gap h μ r)-1)*(1+sqrt (gap h μ r))= -(μ^2+h^4/r^2):=by
    rw [mul_assoc,S]
    unfold gap
    field_simp [hr.ne'] <;>ring
  have J:r^2*(sqrt (gap h μ r)-1)= -(μ^2+h^4/r^2)/(1+sqrt (gap h μ r)):=
    (eq_div_iff (show 1+sqrt (gap h μ r)≠0 by positivity)).2 E
  calc
    _=T*(r^2*(sqrt (gap h μ r)-1)+h^4/r^2):=by field_simp [hr.ne'] <;>ring
    _=_:=by rw [J]

theorem actual_grand_limit(T h μ:ℝ):
    Tendsto (fun r=>grand T h r μ μ/r^2) atTop (𝓝 (-T*μ^2/2)):=by
  have A:=continuous_sqrt.continuousAt.tendsto.comp (gap_limit h μ)
  simp only [sqrt_one] at A
  have D:Tendsto (fun r:ℝ=>h^4/r^2) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,inv_pow] using (((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2).const_mul (h^4))
  have H:=((D.const_add (μ^2)).neg.div (A.const_add 1) (by norm_num)).add D
  have L:=H.const_mul T
  have E:T*((-(μ^2+0))/(1+1)+0)= -T*μ^2/2:=by ring
  rw [E] at L
  apply L.congr'
  filter_upwards [actual_large_radius_valid h μ] with r hr
  have P:0<gap h μ r:=by
    rw [actual_gap hr.1] at hr
    exact (mul_pos_iff.mp hr.2).resolve_right (fun H=> (sq_nonneg r).not_gt H.1) |>.2
  exact (actual_rationalized_trial hr.1 P).symm

theorem actual_grand_unbounded {T μ:ℝ}(hT:0<T)(hμ:μ≠0)(h:ℝ):
    Tendsto (fun r=>grand T h r μ μ) atTop atBot:=by
  let K:=T*μ^2/4
  have Kp:0<K:=by unfold K;positivity
  have C: -T*μ^2/2< -K:=by
    have Q:0<T*μ^2:=mul_pos hT (sq_pos_of_ne_zero hμ)
    dsimp [K]
    linarith
  have L:∀ᶠr:ℝ in atTop,grand T h r μ μ/r^2< -K:=
    (actual_grand_limit T h μ) (Iio_mem_nhds C)
  apply tendsto_atBot.mpr
  intro B
  let R:=1+sqrt ((max (-B) 0+1)/K)
  have R0:0<R:=by unfold R;positivity
  filter_upwards [L,eventually_gt_atTop R] with r hr H
  have rp:0<r:=R0.trans H
  have S:(max (-B) 0+1)/K<r^2:=by
    have P:0≤(max (-B) 0+1)/K:=by positivity
    have Q:=sq_sqrt P
    unfold R at H
    nlinarith [sqrt_nonneg ((max (-B) 0+1)/K)]
  have A:grand T h r μ μ< -K*r^2:=(div_lt_iff₀ (sq_pos_of_pos rp)).mp hr
  have M:(max (-B) 0+1)<r^2*K:=(div_lt_iff₀ Kp).mp S
  linarith [le_max_left (-B) 0]
#print axioms actual_large_radius_valid
#print axioms actual_rationalized_trial
#print axioms actual_grand_limit
#print axioms actual_grand_unbounded
end AdS5CFT4.Gauge.ChemicalProbe
