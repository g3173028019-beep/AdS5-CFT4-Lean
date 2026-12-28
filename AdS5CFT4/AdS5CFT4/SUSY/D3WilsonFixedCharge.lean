import AdS5CFT4.SUSY.D3WilsonKappa
import AdS5CFT4.Localization.D3Electric
/-! The source's radial hyperbolic KSE and the independent fixed
electric displacement condition on the symmetric Wilson D3
are joined without another DBI or variational calculation. -/
noncomputable section
open Real Set
namespace AdS5CFT4.SUSY.D5Wilson
open AdS5CFT4.Localization.WilsonD3

theorem D3_radial_jet(u:ℝ)(v:V):
 HasDerivAt (fun s:ℝ=>hrot s v) ((1/2:ℂ) • C3 (hrot u v)) u:=by
 have H:HasDerivAt (fun s:ℝ=>s/2) (1/2:ℝ) u:=by simpa using (hasDerivAt_id u).div_const 2
 have E:=H.cosh.ofReal_comp
 have F:=H.sinh.ofReal_comp
 convert (E.smul_const v).add (F.smul_const (C3 v)) using 1
 · rfl
 · unfold hrot ch sh
   rw [map_add,map_smul,map_smul,C32]
   push_cast
   module

theorem field_symmetric_iff{u k:ℝ}(hu:0<u)(hk:0<k):
 field u k*cosh u=1↔sinh u=k:=by
 have hs:=sinh_pos_iff.mpr hu
 have ha:=amplitude_pos u hk
 constructor
 · intro E
   unfold field at E
   have D:k*cosh u=amplitude u k:=by
    field_simp [ha.ne'] at E
    linarith
   have H:=amplitude_sq u k
   rw [←D,mul_pow,cosh_sq'] at H
   have F:(k^2-sinh u^2)*sinh u^2=0:=by nlinarith only [H]
   have G:= (mul_eq_zero.mp F).resolve_right (pow_ne_zero _ hs.ne')
   nlinarith [sq_nonneg (k-sinh u)]
 · intro E
   rw [←E,field,saddle_amplitude hu.le]
   field_simp [hs.ne',(cosh_pos u).ne']

theorem symmetric_fixed_charge{u k:ℝ}(hu:0<u)(hk:0<k)(v:V)(hv:v≠0)(H:admissible v):
 kappaD3 (field u k) (hrot u v)= -(hrot u v)↔sinh u=k∧Q v=v:=by
 have hf:0<field u k:=div_pos hk (amplitude_pos u hk)
 have hf1:field u k<1:=(electric_on_shell hu hk).1.2
 rw [symmetric_D3_projection u (field u k) hu hf hf1 v hv H,field_symmetric_iff hu hk]

/-- The classical stationary worldvolume equation and source F1 gate
are independent necessary and sufficient conditions for this selected
D3 κ law. This statement is not a global energy-minimum assertion. -/
theorem symmetric_stationary{u k:ℝ}(hu:0<u)(hk:0<k)(v:V)(hv:v≠0)(H:admissible v):
 kappaD3 (field u k) (hrot u v)= -(hrot u v)↔
 deriv (fun s:ℝ=>energy s k) u=0∧gamma01 (tau3 v)= -v:=by
 rw [symmetric_fixed_charge hu hk v hv H,stationary_iff hu hk,F1_seed]

/-- Independently calibrated nondegenerate D3 and D5 branches
have exactly the same physical F1 seed gate. -/
theorem common_D3_D5{u k θ β:ℝ}(hu:0<u)(hk:0<k)(hθ:0<θ)(hπ:θ<π)
 (hβ:|β|<1)(hsk:sinh u=k)(hbc:β=cos θ)(v:V)(hv:v≠0)(H:admissible v):
 kappaD3 (field u k) (hrot u v)= -(hrot u v)↔kappa β (rot θ v)= -(rot θ v):=by
 rw [symmetric_fixed_charge hu hk v hv H,actual_D5_projection θ β hθ hπ hβ v hv H]
 simp [hsk,hbc]

#print axioms D3_radial_jet
#print axioms field_symmetric_iff
#print axioms symmetric_stationary
#print axioms common_D3_D5
end AdS5CFT4.SUSY.D5Wilson
