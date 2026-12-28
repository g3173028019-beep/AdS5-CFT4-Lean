import AdS5CFT4.Gauge.SphericalOffshellAction
import AdS5CFT4.Gauge.SphericalOffshellSmooth
/-! An actual negative direction in the smooth constrained fixed-β
Euclidean metric family of small spherical Schwarzschild–AdS5.
The action is now the original renormalized bulk+boundary action,
not merely the thermodynamic conical-family proposal. A finite
nearby deformation lowers it. This is not a claim that the full
gauge-fixed TT Hessian has exactly one negative eigenmode. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphericalOffshell
open Real Set Filter
open AdS5CFT4.Gauge.SphericalBolt
open AdS5CFT4.Moduli.Global (excess_energy_eq horizon_entropy mass)
open scoped Topology
theorem actual_new_cart_positive {L h K:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(x y U V:ℝ)(N:0<U^2+V^2):
    0<newCart L h K x y U V:=by
  let s:=x^2+y^2
  by_cases z:s=0
  · have X:x=0:=by dsimp [s] at z;nlinarith [sq_nonneg y]
    have Y:y=0:=by dsimp [s] at z;nlinarith [sq_nonneg x]
    rw [X,Y,actual_bolt_no_cone lp hp kp]
    exact mul_pos (A_pos lp (by norm_num:0≤(0:ℝ))) N
  · have S:0<s:=lt_of_le_of_ne (by dsimp [s];positivity) (Ne.symm z)
    have E:(x*U+y*V)^2+(x*V-y*U)^2=s*(U^2+V^2):=by dsimp [s];ring
    have P:s*newCart L h K x y U V=
      A L h s*(x*U+y*V)^2+newB L h K s*(x*V-y*U)^2:=by
      unfold newCart
      change s*(newB L h K s*(U^2+V^2)+newC L h K s*(x*U+y*V)^2)=_
      linear_combination ((x*U+y*V)^2)*(actual_new_disk_balance lp hp kp S.le)-newB L h K s*E
    have Q:0<A L h s*(x*U+y*V)^2+newB L h K s*(x*V-y*U)^2:=by
      have Z:0<(x*U+y*V)^2+(x*V-y*U)^2:=by rw [E];positivity
      have a:=A_pos lp S.le (h:=h)
      have b:=actual_Bnew_pos lp hp kp S.le
      rcases lt_or_eq_of_le (sq_nonneg (x*U+y*V)) with q|q
      · exact add_pos_of_pos_of_nonneg (mul_pos a q) (mul_nonneg b.le (sq_nonneg _))
      · have w:0<(x*V-y*U)^2:=by linarith
        exact add_pos_of_nonneg_of_pos (mul_nonneg a.le (sq_nonneg _)) (mul_pos b w)
    rw [←P] at Q
    exact (mul_pos_iff_of_pos_left S).mp Q
def actionPoly(L h e:ℝ):ℝ:=3*h*(2*h^2-L^2)+2*(4*h^2-L^2)*e+3*h*e^2
theorem actual_offshell_difference {L G h e:ℝ}(lp:0<L)(gp:0<G)(hp:0<h)(he:0<h+e):
    fixedAction L G (beta L h) (h+e)-fixedAction L G (beta L h) h=
      Real.pi^2/(4*G*(D L h))*e^2*actionPoly L h e:=by
  unfold fixedAction
  rw [excess_energy_eq lp gp he,horizon_entropy he,excess_energy_eq lp gp hp,horizon_entropy hp]
  unfold beta actionPoly mass
  rw [actual_kappa lp hp]
  unfold D
  field_simp [lp.ne',gp.ne',hp.ne',show L^2+2*h^2≠0 by positivity]
  ring
theorem actual_nearby_lower_action {L G h:ℝ}(lp:0<L)(gp:0<G)(hp:0<h)(small:2*h^2<L^2):
    ∀ᶠ e:ℝ in 𝓝 0,e≠0→
      0<h+e∧fixedAction L G (beta L h) (h+e)<fixedAction L G (beta L h) h:=by
  have A:ContinuousAt (fun e:ℝ=>h+e) 0:=by fun_prop
  have F:ContinuousAt (actionPoly L h) 0:=by unfold actionPoly;fun_prop
  have M:actionPoly L h 0<0:=by
    unfold actionPoly
    simp only [mul_zero,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,add_zero]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr small)
  have P:∀ᶠ e in 𝓝 (0:ℝ),actionPoly L h e<0:=F (Iio_mem_nhds M)
  have Q:∀ᶠ e in 𝓝 (0:ℝ),0<h+e:=by
    change Ioi (0:ℝ) ∈ Filter.map (fun e:ℝ=>h+e) (𝓝 0)
    exact A (Ioi_mem_nhds (by simpa using hp))
  filter_upwards [P,Q] with e E H en
  refine ⟨H,?_⟩
  apply sub_neg.mp
  rw [actual_offshell_difference lp gp hp H]
  exact mul_neg_of_pos_of_neg (mul_pos (div_pos (sq_pos_of_pos Real.pi_pos) (by unfold D;positivity)) (sq_pos_of_ne_zero en)) E
theorem actual_smooth_negative_family {L G h:ℝ}(lp:0<L)(gp:0<G)(hp:0<h)(small:2*h^2<L^2):
    (∀ᶠ e:ℝ in 𝓝 0,e≠0→
      0<h+e∧
      Tendsto (relativeAction L G (beta L h) (h+e) (kappa L h)) atTop
        (𝓝 (fixedAction L G (beta L h) (h+e)))∧
      fixedAction L G (beta L h) (h+e)<fixedAction L G (beta L h) h)∧
    Tendsto (relativeAction L G (beta L h) h (kappa L h)) atTop
      (𝓝 (fixedAction L G (beta L h) h))∧
    (∀u,lapse L h (kappa L h) u=Real.sqrt (AdS5CFT4.Moduli.Global.F L (mass L h) u)):=by
  refine ⟨?_,actual_smooth_offshell_limit lp gp hp (kappa_pos lp hp),exact_saddle_member lp hp⟩
  filter_upwards [actual_nearby_lower_action lp gp hp small] with e E en
  exact ⟨(E en).1,actual_smooth_offshell_limit lp gp (E en).1 (kappa_pos lp hp),(E en).2⟩
#print axioms actual_new_cart_positive
#print axioms actual_nearby_lower_action
#print axioms actual_smooth_negative_family
end AdS5CFT4.Gauge.SphericalOffshell
