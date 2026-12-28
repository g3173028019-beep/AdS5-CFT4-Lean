import AdS5CFT4.Gauge.ChaosStarMaster
/-! # Directions of approach in frequency–momentum space
z=1+iw and U=3(w/q)²−2 are independent coordinates at w=i,q²=−3/2;
q²=−3(1−z)²/(2+U). The actual ingoing horizon equation is transformed
without dividing by a master-field coefficient at the exceptional point.
A limiting family continuous in its horizon value and slope must obey the
displayed directional condition; existence of a holomorphic family is a
strictly separate question. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Star
open Complex Filter Set
open AdS5CFT4.Gauge.BulkSound
open scoped Topology
def hzRow (z U K Y D:ℂ):=(K*U^2/2-4*z)*Y+2*(z-2)*U*D
def ksquare (z U:ℂ):= -3*(1-z)^2/(2+U)
theorem genuine_horizon (c q Y D DD:ℂ):
    regular c q 1 Y D DD = hzRow (1+I*c*q) (3*c^2-2) (q^2) Y D:=by
  unfold regular f g n r hzRow;ring
theorem coordinates (c q:ℂ) (n:c≠0):ksquare (1+I*c*q) (3*c^2-2)=q^2:=by
  have t:2+(3*c^2-2)≠0:=by rw [show 2+(3*c^2-2)=3*c^2 by ring];exact mul_ne_zero (by norm_num) (pow_ne_zero _ n)
  unfold ksquare;field_simp [t];ring_nf;simp [I_sq] <;> ring
theorem divide_row {t:ℂ} (nz:t≠0) (a b K Y D:ℂ):hzRow (t*a) (t*b) K Y D=0 ↔
   (K*t*b^2/2-4*a)*Y+2*(t*a-2)*b*D=0:=by
  have E:hzRow (t*a) (t*b) K Y D=t*((K*t*b^2/2-4*a)*Y+2*(t*a-2)*b*D):=by unfold hzRow;ring
  rw [E,mul_eq_zero];simp [nz]
theorem limiting_constraint (a b Y D:ℂ) (F G:ℂ→ℂ)
    (hF:Tendsto F (𝓝[≠] 0) (𝓝 Y)) (hG:Tendsto G (𝓝[≠] 0) (𝓝 D))
    (on: ∀ᶠ t:ℂ in 𝓝[≠] 0, hzRow (t*a) (t*b) (ksquare (t*a) (t*b)) (F t) (G t)=0):
    a*Y+b*D=0:=by
  have d:Tendsto (fun t:ℂ=>ksquare (t*a) (t*b)) (𝓝[≠] 0) (𝓝 (ksquare 0 0)):=by
    have h:ContinuousAt (fun t:ℂ=>ksquare (t*a) (t*b)) 0:=by unfold ksquare;fun_prop (disch:=norm_num)
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have t:Tendsto (fun t:ℂ=>t) (𝓝[≠] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have h:=((((d.mul t).mul_const (b^2)).div_const 2).sub_const (4*a)).mul hF
  have j:=((((t.mul_const a).sub_const 2).const_mul 2).mul_const b).mul hG
  have Z:=tendsto_nhds_unique (h.add j) (tendsto_const_nhds (x:=(0:ℂ)) |>.congr' (by
    filter_upwards [on,self_mem_nhdsWithin] with x H n
    exact ((divide_row (show x≠0 from n) a b _ _ _).mp H).symm))
  simp at Z;linear_combination -Z/4
#print axioms limiting_constraint
end AdS5CFT4.Gauge.Chaos.Star
