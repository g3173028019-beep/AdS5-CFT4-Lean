import AdS5CFT4.Perturbative.GKPLameEuclideanFloquet

/-! True high-frequency coefficient of the selected Euclidean Lamé
period action. Set h=(-e)⁻¹ and multiply the action by √h. The
actual integral difference quotient is a uniformly regular inverse
factor, not a formal asymptotic expansion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Filter Set MeasureTheory
open scoped Topology Interval

def uvR(p:Modulus)(x:ℝ):ℝ:=euProduct p 0 x
def uvRad(p:Modulus)(h:ℝ):ℝ:=sqrt ((1+p.k^2*max h 0)*(1+max h 0)*(1+(1+p.k^2)*max h 0))
def uvInv(p:Modulus)(h x:ℝ):ℝ:=(1+max h 0*uvR p x)⁻¹
def uvIntegral(p:Modulus)(h:ℝ):ℝ:=∫x in (0:ℝ)..euFullPeriod p,uvInv p h x
def uvAction(p:Modulus)(h:ℝ):ℝ:=uvRad p h*uvIntegral p h

theorem uvR_pos(p:Modulus)(x:ℝ):0<uvR p x:=euProduct_pos p le_rfl x
theorem uvR_cont(p:Modulus):Continuous (uvR p):=euProduct_cont p 0
theorem uvInv_cont(p:Modulus):Continuous (fun q:ℝ×ℝ=>uvInv p q.1 q.2):=by
  unfold uvInv
  exact (continuous_const.add ((continuous_fst.max continuous_const).mul ((uvR_cont p).comp continuous_snd))).inv₀
    (fun q=>by change 1+max q.1 0*uvR p q.2≠0;exact ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (le_max_right _ _) (uvR_pos p q.2).le)))
theorem uvRad_cont(p:Modulus):Continuous (uvRad p):=by unfold uvRad;fun_prop

theorem uvIntegral_cont(p:Modulus):Continuous (uvIntegral p):=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (uvInv_cont p) _ _

theorem uvIntegral_zero(p:Modulus):uvIntegral p 0=euFullPeriod p:=by
  simp [uvIntegral,uvInv,intervalIntegral.integral_const]
theorem uvRad_zero(p:Modulus):uvRad p 0=1:=by simp [uvRad]
theorem uvAction_zero(p:Modulus):uvAction p 0=euFullPeriod p:=by simp [uvAction,uvRad_zero,uvIntegral_zero]

theorem uvRad_difference(p:Modulus){h:ℝ}(H:0<h):
    (uvRad p h-1)/h=
      (2*(1+p.k^2)+(p.k^2+(1+p.k^2)^2)*h+p.k^2*(1+p.k^2)*h^2)/(uvRad p h+1):=by
  have A:uvRad p h^2=(1+p.k^2*h)*(1+h)*(1+(1+p.k^2)*h):=by
    unfold uvRad
    rw [max_eq_left H.le,Real.sq_sqrt (by positivity)]
  have D:uvRad p h+1≠0:=by unfold uvRad;positivity
  field_simp [H.ne',D]
  linear_combination A

theorem uvRad_slope(p:Modulus):Tendsto (fun h:ℝ=>(uvRad p h-1)/h) (𝓝[>] 0) (𝓝 (1+p.k^2)):=by
  let f:=fun h:ℝ=>(2*(1+p.k^2)+(p.k^2+(1+p.k^2)^2)*h+p.k^2*(1+p.k^2)*h^2)/(uvRad p h+1)
  have N:Continuous (fun h:ℝ=>2*(1+p.k^2)+(p.k^2+(1+p.k^2)^2)*h+p.k^2*(1+p.k^2)*h^2):=by fun_prop
  have D:Continuous (fun h:ℝ=>uvRad p h+1):=(uvRad_cont p).add continuous_const
  have B:Continuous f:=N.div D (fun h=>by change uvRad p h+1≠0;unfold uvRad;positivity)
  have A:ContinuousAt f 0:=B.continuousAt
  have V:f 0=1+p.k^2:=by unfold f;rw [uvRad_zero];ring
  have T:=A.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0)
  rw [V] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with h H
  exact (uvRad_difference p H).symm

theorem uvIntegral_difference(p:Modulus){h:ℝ}(H:0<h):
    (uvIntegral p h-euFullPeriod p)/h=
      ∫x in (0:ℝ)..euFullPeriod p,-uvR p x*uvInv p h x:=by
  have C:Continuous (uvInv p h):=by
    unfold uvInv
    exact (continuous_const.add (continuous_const.mul (uvR_cont p))).inv₀
      (fun x=>ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (le_max_right _ _) (uvR_pos p x).le)))
  have E0:uvIntegral p h-euFullPeriod p=uvIntegral p h-uvIntegral p 0:=by rw [uvIntegral_zero]
  rw [E0]
  unfold uvIntegral
  have E:uvInv p 0=fun _=>1:=by funext x;simp [uvInv]
  rw [E,←intervalIntegral.integral_sub (C.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),←intervalIntegral.integral_div]
  congr 1
  funext x
  unfold uvInv
  rw [max_eq_left H.le]
  have N:1+h*uvR p x≠0:=by have A:=uvR_pos p x;positivity
  field_simp [N,H.ne'] <;>ring

theorem uvIntegral_slope(p:Modulus):
    Tendsto (fun h:ℝ=>(uvIntegral p h-euFullPeriod p)/h) (𝓝[>] 0)
      (𝓝 (∫x in (0:ℝ)..euFullPeriod p,-uvR p x)):=by
  let f:=fun h:ℝ=>∫x in (0:ℝ)..euFullPeriod p,-uvR p x*uvInv p h x
  have A:Continuous (fun z:ℝ×ℝ=>-uvR p z.2*uvInv p z.1 z.2):=
    (((uvR_cont p).comp continuous_snd).neg).mul (uvInv_cont p)
  have B:Continuous f:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' A _ _
  have V:f 0=(∫x in (0:ℝ)..euFullPeriod p,-uvR p x):=by simp [f,uvInv]
  have T:=((B.tendsto 0).mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0))
  rw [V] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with h H
  exact (uvIntegral_difference p H).symm

theorem uvAction_slope(p:Modulus):
    Tendsto (fun h:ℝ=>(uvAction p h-euFullPeriod p)/h) (𝓝[>] 0)
      (𝓝 (∫x in (0:ℝ)..euFullPeriod p,potential p x/2)):=by
  have I:=((uvIntegral_cont p).tendsto 0).mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0)
  rw [uvIntegral_zero] at I
  have T:=((uvRad_slope p).mul I).add (uvIntegral_slope p)
  have V:(1+p.k^2)*euFullPeriod p+(∫x in (0:ℝ)..euFullPeriod p,-uvR p x)=
      ∫x in (0:ℝ)..euFullPeriod p,potential p x/2:=by
    have C:Continuous (fun x=>-uvR p x):=(uvR_cont p).neg
    rw [show (1+p.k^2)*euFullPeriod p=∫x in (0:ℝ)..euFullPeriod p,1+p.k^2 by simp [intervalIntegral.integral_const,mul_comm] <;>ring,
      ←intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (C.intervalIntegrable _ _)]
    congr 1
    funext x
    unfold uvR euProduct potential
    ring
  rw [V] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with h H
  unfold uvAction
  field_simp [(show 0<h from H).ne'] <;>ring

#print axioms uvAction_slope
end AdS5CFT4.Perturbative.GKP.Lame
