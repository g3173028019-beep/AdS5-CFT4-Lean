import AdS5CFT4.Moduli.D3BIOpticalCone
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Precisely two independent physical electric polarizations on the
derived single DBI optical cone. The magnetic partner is fixed by the
true Bianchi equation. The ray/group velocity is the actual first
derivative of the optical frequency, and its norm is at most one in
the original local Minkowski units. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BornInfeld.Optics
open Real Matrix
open scoped BigOperators

def gaussMap(r:ℝ)(k:Vec):Vec →ₗ[ℝ] ℝ where
  toFun p:=dot k (electricTensor r p)
  map_add' p q:=by simp [dot,electricTensor,Pi.add_apply];ring
  map_smul' s p:=by simp [dot,electricTensor,Pi.smul_apply,smul_eq_mul];ring

theorem gaussMap_surjective {r:ℝ}(rn:r≠0){k:Vec}(kn:k≠0):
    Function.Surjective (gaussMap r k):=by
  let p:Vec:=![k 0,k 1,k 2/r]
  have E:gaussMap r k p=sq k:=by
    simp [gaussMap,dot,electricTensor,p,sq]
    field_simp [rn] <;>simp <;>ring
  have kp:0<sq k:=sq_positive kn
  intro v
  refine ⟨(v/sq k) • p,?_⟩
  rw [map_smul,E,smul_eq_mul]
  field_simp [kp.ne']

theorem two_physical_polarizations {e b:ℝ}(ep:0<A e){k:Vec}(kn:k≠0):
    Module.finrank ℝ (LinearMap.ker (gaussMap (alpha e b) k))=2:=by
  have G:=gaussMap_surjective (alpha_pos ep (b:=b)).ne' kn
  have H:=(gaussMap (alpha e b) k).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr G,finrank_top,Module.finrank_self] at H
  have rank:Module.finrank ℝ Vec=3:=by simp [Vec,Module.finrank_pi]
  rw [rank] at H
  omega

theorem unique_magnetic_partner {e b:ℝ}{k:Vec}{w:ℝ}(wn:w≠0){p q:Vec}
    (M:PlaneMode e b k w p q):
    q=w⁻¹ • cross k p:=by
  rw [M.faraday,smul_smul,inv_mul_cancel₀ wn,one_smul]

theorem cone_positive {r:ℝ}(rp:0<r){k:Vec}(kn:k≠0):0<cone r k:=by
  unfold cone
  have P:0≤(k 0)^2+(k 1)^2:=by positivity
  have Q:0≤((k 0)^2+(k 1)^2)/r:=div_nonneg P rp.le
  by_contra h
  have H:(k 2)^2+((k 0)^2+(k 1)^2)/r=0:=
    le_antisymm (le_of_not_gt h) (add_nonneg (sq_nonneg _) Q)
  have Z:(k 2)^2=0:=by linarith [sq_nonneg (k 2)]
  have Z':((k 0)^2+(k 1)^2)/r=0:=by linarith
  have V:(k 0)^2+(k 1)^2=0:=by field_simp [rp.ne'] at Z';simpa using Z'
  have S:sq k=0:=by unfold sq dot;nlinarith
  exact (sq_positive kn).ne' S

def rayVelocity(r:ℝ)(k:Vec):Vec:=
    ![k 0/(r*Real.sqrt (cone r k)),k 1/(r*Real.sqrt (cone r k)),k 2/Real.sqrt (cone r k)]

theorem cone_line_jet(r:ℝ)(k v:Vec):
    HasDerivAt (fun s:ℝ=>cone r (path k v s))
      (2*(k 2*v 2+(k 0*v 0+k 1*v 1)/r)) 0:=by
  have E:(fun s:ℝ=>cone r (path k v s))=
    fun s:ℝ=>cone r k+2*(k 2*v 2+(k 0*v 0+k 1*v 1)/r)*s+cone r v*s^2:=by
    funext s;unfold cone path;ring
  rw [E]
  have L:=((hasDerivAt_id (0:ℝ)).const_mul (2*(k 2*v 2+(k 0*v 0+k 1*v 1)/r))).const_add (cone r k)
  have Q:=(hasDerivAt_pow 2 (0:ℝ)).const_mul (cone r v)
  convert L.fun_add Q using 1
  · funext s;simp only [id_eq]
  · norm_num [id_eq]

theorem actual_ray_velocity {r:ℝ}(rp:0<r){k:Vec}(kn:k≠0)(v:Vec):
    HasDerivAt (fun s:ℝ=>Real.sqrt (cone r (path k v s))) (dot (rayVelocity r k) v) 0:=by
  have C:=cone_positive rp kn
  have H:cone r (path k v 0)=cone r k:=by simp [cone,path]
  have P:=(cone_line_jet r k v).sqrt (show cone r (path k v 0)≠0 by rw [H];exact C.ne')
  have D : (2*(k 2*v 2+(k 0*v 0+k 1*v 1)/r))/(2*Real.sqrt (cone r k)) =
    dot (rayVelocity r k) v := by
    simp [rayVelocity,dot]
    generalize ht:Real.sqrt (cone r k)=t
    have hn:t≠0:=by rw [←ht];exact (Real.sqrt_pos.2 C).ne'
    field_simp [rp.ne',hn] <;>ring
  rw [←D]
  simpa only [H] using P

theorem ray_speed_identity {r:ℝ}(rp:0<r){k:Vec}(kn:k≠0):
    sq (rayVelocity r k)=((k 2)^2+((k 0)^2+(k 1)^2)/r^2)/cone r k:=by
  have C:=cone_positive rp kn
  have S:=Real.sq_sqrt C.le
  have sn:(Real.sqrt (cone r k))≠0:=(Real.sqrt_pos.2 C).ne'
  simp [sq,dot,rayVelocity]
  generalize hx:Real.sqrt (cone r k)=x at S sn ⊢
  rw [←S]
  field_simp [rp.ne',sn] <;>ring

theorem ray_speed_causal {e b:ℝ}(ep:0<A e){k:Vec}(kn:k≠0):
    sq (rayVelocity (alpha e b) k)≤1:=by
  have rp:=alpha_pos ep (b:=b)
  have rl:=alpha_ge_one ep (b:=b)
  have C:=cone_positive rp kn
  rw [ray_speed_identity rp kn]
  apply (div_le_one C).mpr
  have T:((k 0)^2+(k 1)^2)/(alpha e b)^2≤((k 0)^2+(k 1)^2)/alpha e b:=
    div_le_div_of_nonneg_left (by positivity) rp (by nlinarith [mul_nonneg rp.le (sub_nonneg.mpr rl)])
  unfold cone;linarith

#print axioms two_physical_polarizations
#print axioms unique_magnetic_partner
#print axioms actual_ray_velocity
#print axioms ray_speed_causal
end AdS5CFT4.Moduli.D3BornInfeld.Optics
