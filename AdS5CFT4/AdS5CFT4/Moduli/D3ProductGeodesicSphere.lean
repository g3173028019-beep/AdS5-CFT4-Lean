import AdS5CFT4.Moduli.D3ProductGeodesicAction

/-! Actual sphere part of the product-metric null geodesic. Treat S5
as genuine unit vectors in six-dimensional Euclidean space. The
constrained angular Euler equation is the tangent projection of the
velocity momentum derivative; derive its normal acceleration and
conserved speed from actual real derivatives. No assignment of an
arbitrary scalar angular momentum to a made-up orbit. -/
noncomputable section
namespace AdS5CFT4.Moduli.Causal
open Real Set Filter
open scoped Topology

theorem angular_velocity_lag_exact(L z:ℝ)(v:FourTangent)(dz:ℝ)(u w:D3Transverse)(s:ℝ):
    geoLag L z v dz (u+s • w)=geoLag L z v dz u+
      s*L^2*inner ℝ u w+s^2*L^2*‖w‖^2/2:=by
  unfold geoLag productThroatMetric
  rw [inner_add_left,inner_add_right,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_right,real_inner_comm w u,real_inner_self_eq_norm_sq]
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
  ring

theorem actual_angular_momentum(L z:ℝ)(v:FourTangent)(dz:ℝ)(u w:D3Transverse):
    HasDerivAt (fun s:ℝ=>geoLag L z v dz (u+s • w)) (L^2*inner ℝ u w) 0:=by
  have E:(fun s:ℝ=>geoLag L z v dz (u+s • w))=
      fun s:ℝ=>geoLag L z v dz u+s*L^2*inner ℝ u w+s^2*L^2*‖w‖^2/2:=
    funext (angular_velocity_lag_exact L z v dz u w)
  rw [E]
  have H:=((hasDerivAt_id (0:ℝ)).const_mul (L^2*inner ℝ u w)).const_add (geoLag L z v dz u)
  have J:=((((hasDerivAt_id (0:ℝ)).fun_pow 2).const_mul (L^2)).mul_const (‖w‖^2)).div_const 2
  convert H.fun_add J using 1
  · funext s;simp only [id_eq];ring
  · norm_num

/-- Tangential stationarity of the actual original L² angular velocity
momentum. For L>0 this is exactly the vanishing of the tangent
projection of the ambient acceleration, not vanishing of the whole
six-dimensional acceleration. -/
def angularEL(L:ℝ)(ω:FiveSphere)(a:D3Transverse):Prop:=
    ∀q:D3Transverse,sphereTangent ω q→L^2*inner ℝ a q=0

theorem normal_acceleration {L:ℝ}(Lp:0<L)(ω:FiveSphere)(a:D3Transverse)(E:angularEL L ω a):
    a=inner ℝ ω.val a • ω.val:=by
  let c:=inner ℝ ω.val a
  let q:=a-c • ω.val
  have self:inner ℝ ω.val ω.val=1:=by
    rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp ω.property,one_pow]
  have qt:sphereTangent ω q:=by
    unfold sphereTangent q c
    rw [inner_sub_right,real_inner_smul_right,self]
    ring
  have aq:inner ℝ a q=0:=mul_left_cancel₀ (pow_ne_zero 2 Lp.ne') (by simpa using E q qt)
  have Q:inner ℝ q q=0:=by
    change inner ℝ (a-c • ω.val) q=0
    rw [inner_sub_left,real_inner_smul_left,aq,show inner ℝ ω.val q=0 from qt]
    ring
  have Q0:q=0:=by
    rw [real_inner_self_eq_norm_sq] at Q
    have N:‖q‖=0:=by
      by_contra hn
      exact (sq_pos_of_ne_zero hn).ne' Q
    exact norm_eq_zero.mp N
  exact sub_eq_zero.mp Q0

theorem true_sphere_acceleration {S:Set ℝ}(O:IsOpen S){L:ℝ}(Lp:0<L)
    (γ:ℝ→FiveSphere)(u a:ℝ→D3Transverse)
    (jγ:∀t∈S,HasDerivAt (fun s=>(γ s).val) (u t) t)
    (ju:∀t∈S,HasDerivAt u (a t) t)
    (EL:∀t∈S,angularEL L (γ t) (a t)){t:ℝ}(ht:t∈S):
    a t=-(‖u t‖^2) • (γ t).val:=by
  have V:(∀s∈S,sphereTangent (γ s) (u s)):=fun s hs=>actual_sphere_velocity (jγ s hs)
  have c:= (jγ t ht).inner ℝ (ju t ht)
  have z:HasDerivAt (fun s:ℝ=>inner ℝ (γ s).val (u s)) 0 t:=by
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [O.mem_nhds ht] with s hs using V s hs
  have E:=c.unique z
  rw [real_inner_self_eq_norm_sq] at E
  have J:inner ℝ (γ t).val (a t)= -(‖u t‖^2):=by linarith
  rw [normal_acceleration Lp (γ t) (a t) (EL t ht),J]

theorem angular_speed_conserved {S:Set ℝ}(O:IsOpen S)(C:IsPreconnected S){L:ℝ}(Lp:0<L)
    (γ:ℝ→FiveSphere)(u a:ℝ→D3Transverse)
    (jγ:∀t∈S,HasDerivAt (fun s=>(γ s).val) (u t) t)
    (ju:∀t∈S,HasDerivAt u (a t) t)
    (EL:∀t∈S,angularEL L (γ t) (a t)){t₀:ℝ}(h₀:t₀∈S):
    ∀t∈S,‖u t‖=‖u t₀‖:=by
  have H(t:ℝ)(ht:t∈S):HasDerivAt (fun s=>‖u s‖^2) 0 t:=by
    have E:=true_sphere_acceleration O Lp γ u a jγ ju EL ht
    have T:sphereTangent (γ t) (u t):=actual_sphere_velocity (jγ t ht)
    have d:=(ju t ht).norm_sq
    apply d.congr_deriv
    have J:inner ℝ (u t) (γ t).val=0:=by rw [real_inner_comm];exact T
    rw [E,real_inner_smul_right,J]
    ring
  have K:=deriv_zero_constant O C (fun s=>‖u s‖^2) H h₀
  intro t ht
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (K ht)

#print axioms actual_angular_momentum
#print axioms normal_acceleration
#print axioms true_sphere_acceleration
#print axioms angular_speed_conserved
end AdS5CFT4.Moduli.Causal
