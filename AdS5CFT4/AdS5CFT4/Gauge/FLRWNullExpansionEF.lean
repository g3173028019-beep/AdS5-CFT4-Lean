import AdS5CFT4.Gauge.FLRWBlackMetric
import AdS5CFT4.Moduli.D3BlackConnection
/-! Actual normalized radial null expansions of the regular EF
planar black-brane metric, including its interior. For the
symmetry three-plane area density the expansions are the actual
derivatives of its positive Gram volume along the two null normals.
Cross normalization g(k,l)=−2 fixes the product. This product
is independent of the choice of normalized pair, not the
coordinate-speed derivative in a degenerate (N=0) FG chart. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Matrix Real Filter
open scoped BigOperators Topology
open AdS5CFT4.Moduli.Black (metric inverse genuine_inverse)
open AdS5CFT4.Moduli.Black.Ix (v r x)

def efSpatialGram(L R F:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  fun i j=>L^2*metric 1 R F (x i) (x j)

theorem actual_orbit_gram(L R F:ℝ):
    efSpatialGram L R F=((L^2*R^2):ℝ)•(1:Matrix (Fin 3) (Fin 3) ℝ):=by
  ext i j
  by_cases h:i=j <;>simp [efSpatialGram,metric,h,Matrix.one_apply,Matrix.smul_apply]

def orbitArea(L R F:ℝ):ℝ:=sqrt |(efSpatialGram L R F).det|
theorem actual_orbit_area {L R:ℝ}(lp:0<L)(rp:0<R)(F:ℝ):
    orbitArea L R F=L^3*R^3:=by
  unfold orbitArea
  rw [actual_orbit_gram,Matrix.det_smul,Matrix.det_one,mul_one]
  norm_num
  have K:(L^2*R^2)^3=(L^3*R^3)^2:=by ring
  rw [K,Real.sqrt_sq_eq_abs,abs_of_pos (by positivity)]

def normalizedExpansion(L F R radialVelocity:ℝ):ℝ:=
  deriv (fun s=>orbitArea L (R+s*radialVelocity) F) 0/orbitArea L R F

theorem actual_area_expansion {L R:ℝ}(lp:0<L)(rp:0<R)(F V:ℝ):
    normalizedExpansion L F R V=3*V/R:=by
  have P:ContinuousAt (fun s:ℝ=>R+s*V) 0:=by fun_prop
  have H:∀ᶠ s:ℝ in 𝓝 0,0<R+s*V:=continuousAt_const.eventually_lt P (by simpa using rp)
  have E:(fun s=>orbitArea L (R+s*V) F)=ᶠ[𝓝 0] (fun s:ℝ=>L^3*(R+s*V)^3):=by
    filter_upwards [H] with s hs
    exact actual_orbit_area lp hs F
  have D:HasDerivAt (fun s:ℝ=>L^3*(R+s*V)^3) (L^3*3*R^2*V) 0:=by
    have Q:=(((hasDerivAt_id' (0:ℝ)).mul_const V).const_add R).pow 3
    simpa [mul_assoc] using Q.const_mul (L^3)
  unfold normalizedExpansion
  rw [E.deriv_eq,D.deriv,actual_orbit_area lp rp F]
  field_simp [lp.ne',rp.ne'] <;> ring

def efRadialDot(L R F kv kr lv lr:ℝ):ℝ:=
    L^2*(metric 1 R F v v*kv*lv+metric 1 R F v r*kv*lr+
      metric 1 R F r v*kr*lv+metric 1 R F r r*kr*lr)

theorem true_ef_radial_dot(L R F kv kr lv lr:ℝ):
    efRadialDot L R F kv kr lv lr=L^2*(-F*kv*lv+kv*lr+kr*lv):=by
  simp [efRadialDot,metric]

theorem genuine_ef_extension {R:ℝ}(rp:0<R)(F:ℝ)(i j:AdS5CFT4.Moduli.Black.Ix):
    AdS5CFT4.Moduli.Black.sum5 (fun k=>inverse 1 R F i k*metric 1 R F k j)=
      AdS5CFT4.Moduli.Black.delta i j:=
  genuine_inverse (by norm_num) rp F i j

theorem measured_normalized_pair {L R:ℝ}(lp:0<L)(F:ℝ):
    efRadialDot L R F (2/L) (F/L) (2/L) (F/L)=0 ∧
    efRadialDot L R F 0 (-1/L) 0 (-1/L)=0 ∧
    efRadialDot L R F (2/L) (F/L) 0 (-1/L)= -2:=by
  simp only [true_ef_radial_dot]
  constructor
  · field_simp [lp.ne'];ring
  constructor
  · ring
  · field_simp [lp.ne'];ring

theorem arbitrary_normalized_null_pair {L R F kv kr lv lr:ℝ}(lp:0<L)
    (kk:efRadialDot L R F kv kr kv kr=0)(ll:efRadialDot L R F lv lr lv lr=0)
    (kl:efRadialDot L R F kv kr lv lr= -2):
    kr*lr= -F/L^2:=by
  rw [true_ef_radial_dot] at kk ll kl
  have K:kv*(-F*kv+2*kr)=0:=by
    apply (mul_left_cancel₀ (pow_ne_zero 2 lp.ne'))
    rw [mul_zero]
    linear_combination kk
  have B:lv*(-F*lv+2*lr)=0:=by
    apply (mul_left_cancel₀ (pow_ne_zero 2 lp.ne'))
    rw [mul_zero]
    linear_combination ll
  by_cases z:kv=0
  · rw [z] at kl
    have ln:lv≠0:=by intro a;rw [a] at kl;norm_num at kl
    have q:= (mul_eq_zero.mp B).resolve_left ln
    have Y:L^2*kr*lv= -2:=by linear_combination kl
    field_simp [lp.ne']
    linear_combination (L^2*kr/2)*q+(F/2)*Y
  · have q: -F*kv+2*kr=0:=(mul_eq_zero.mp K).resolve_left z
    have lz:lv=0:=by
      by_contra n
      have p:= (mul_eq_zero.mp B).resolve_left n
      have E:L^2*(-F*kv*lv+kv*lr+kr*lv)=0:=by
        linear_combination (L^2*lv/2)*q+(L^2*kv/2)*p
      rw [E] at kl
      norm_num at kl
    rw [lz] at kl
    have Y:L^2*kv*lr= -2:=by linear_combination kl
    field_simp [lp.ne']
    linear_combination (L^2*lr/2)*q+(F/2)*Y

theorem actual_normalized_expansion_product {L R F kv kr lv lr:ℝ}(lp:0<L)(rp:0<R)
    (kk:efRadialDot L R F kv kr kv kr=0)(ll:efRadialDot L R F lv lr lv lr=0)
    (kl:efRadialDot L R F kv kr lv lr= -2):
    normalizedExpansion L F R kr*normalizedExpansion L F R lr= -9*F/(L^2*R^2):=by
  rw [actual_area_expansion lp rp F kr,actual_area_expansion lp rp F lr]
  have E:=arbitrary_normalized_null_pair lp kk ll kl
  calc _=9*(kr*lr)/R^2:=by ring
       _=_:=by rw [E];ring

#print axioms actual_orbit_area
#print axioms actual_area_expansion
#print axioms genuine_ef_extension
#print axioms measured_normalized_pair
#print axioms actual_normalized_expansion_product
end AdS5CFT4.Gauge.FLRW
