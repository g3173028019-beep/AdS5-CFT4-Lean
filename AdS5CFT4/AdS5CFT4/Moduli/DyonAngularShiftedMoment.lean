import AdS5CFT4.Moduli.DyonAngularRadialMoment
/-! Exact positive Feynman-parameter kernel with the true
transverse moment numerator of separated Maxwell angular momentum.
The shift is along the charge-separation axis, so the transverse
quadratic weight is literally unchanged by the translation. -/
noncomputable section
namespace AdS5CFT4.Moduli.DyonAngular
open Real MeasureTheory Set Filter Finset
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact
open scoped BigOperators

def axis(d:ℝ):V:=WithLp.toLp 2 ![0,0,d]
theorem axis_norm {d:ℝ}(dp:0≤d):‖axis d‖=d:=by
  apply (sq_eq_sq₀ (norm_nonneg _) dp).mp
  simp [axis,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
theorem axial_distance {d:ℝ}(dp:0≤d):dist (0:V) (axis d)=d:=by
  rw [dist_zero_left,axis_norm dp]

theorem center_transverse(t d:ℝ)(x:V):
    rho (x-Contact.center t (0:V) (axis d))=rho x:=by
  simp [rho,Contact.center,axis,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply]

theorem shifted_rho_moment {M:ℝ}(Mp:0<M)(t d:ℝ):
    (∫x:V,rho x*(dist x (Contact.center t (0:V) (axis d))^2+M)^(-(3:ℝ)))=
      π^2/(2*sqrt M):=by
  let c:=Contact.center t (0:V) (axis d)
  calc
    _=∫x:V,rho (x-c)*rad 3 M (x-c):=by
      apply integral_congr_ae
      filter_upwards with x
      rw [show rho (x-c)=rho x from center_transverse t d x]
      unfold rad
      rw [dist_eq_norm]
    _=∫x:V,rho x*rad 3 M x:=integral_sub_right_eq_self (μ:=(volume:Measure V)) (fun y:V=>rho y*rad 3 M y) c
    _=_:=measured_rho_moment Mp

#print axioms shifted_rho_moment

end AdS5CFT4.Moduli.DyonAngular
