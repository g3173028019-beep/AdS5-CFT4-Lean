import AdS5CFT4.Gauge.R4TauFlux
/-! Actual Eq3.21 weighted Riccati relation and complete six
coefficients through γ¹ z². Real z is the formal iω parameter;
the complex physical frequency is restored only in the selected
Taylor coefficient. A genuine derivative remainder is exhibited,
not mere substitution of a reported relaxation value. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Tau
open Real Set Filter
open AdS5CFT4.Gauge.R4Current (f interior_f actual_f_jet)
open AdS5CFT4.Gauge.R4Kappa (PA PB0 bD bDD b_jet op src0 original_lower_rows actual_flux_jet)
open scoped Topology
def equation(γ z u A V W:ℝ):ℝ:=
  op u V W-z^2/(u*(f u)^2)*A+
    γ/4*(u*PA u*V+u/(f u)^2*(PB0 u-z^2*PBw u)*A)
def weightedResidual(γ z:ℝ)(L:ℝ→ℝ)(u:ℝ):ℝ:=
  deriv (fun t=>wt t*L t) u+
  wt u*((L u)^2-z^2/(u*(f u)^2)+
    γ/4*(u*PA u*L u+u/(f u)^2*(PB0 u-z^2*PBw u)))
theorem actual_Riccati_from_original {u W:ℝ}(hu:u∈Ioo (0:ℝ) 1)
    {φ V:ℝ→ℝ}(D:HasDerivAt φ (V u) u)(E:HasDerivAt V W u)(N:φ u≠0)(γ z:ℝ):
    weightedResidual γ z (fun t=>V t/φ t) u=wt u/φ u*equation γ z u (φ u) (V u) W:=by
  have J:=actual_flux_jet hu (E.fun_div D N)
  unfold weightedResidual equation
  rw [J.deriv]
  unfold op
  field_simp [N];ring
def L(γ z u:ℝ):ℝ:=γ*bD u+z*l1 u+γ*z*l11 u+z^2*l2 u+γ*z^2*l21 u
def Qrow(z u:ℝ):ℝ:=bD u+z*l11 u+z^2*l21 u
theorem actual_γ_flux {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (fun t=>wt t*bD t) (wt u*src0 u) u:=by
  rw [←(original_lower_rows hu).2]
  exact actual_flux_jet hu (b_jet u).2
theorem actual_w_flux {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (fun t=>wt t*l1 t) 0 u:=by
  have E:(fun t=>wt t*l1 t)=ᶠ[𝓝 u](fun _=>1):=by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    exact actual_l1_flux ht
  exact (hasDerivAt_const u (1:ℝ)).congr_of_eventuallyEq E
theorem actual_γw_flux {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (fun t=>wt t*l11 t) (-(wt u)*drag u*l1 u) u:=by
  have E:(fun t=>wt t*l11 t)=ᶠ[𝓝 u] flux11:=by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    exact actual_l11_flux ht
  apply ((actual_flux11_jet u).congr_of_eventuallyEq E).congr_deriv
  rw [actual_flux11_equation]
  have F:=actual_l1_flux hu
  unfold flux1 at F
  linear_combination drag u*F
theorem actual_w2_flux {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (fun t=>wt t*l2 t) (wt u*(1/(u*(f u)^2)-(l1 u)^2)) u:=by
  have E:(fun t=>wt t*l2 t)=ᶠ[𝓝 u] flux2:=by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    exact actual_l2_flux ht
  rw [←actual_flux2_equation hu]
  exact (actual_flux2_jet hu.1).congr_of_eventuallyEq E
theorem actual_γw2_flux {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (fun t=>wt t*l21 t)
      (wt u*(u*PBw u/(4*(f u)^2)-drag u*l2 u-2*l1 u*l11 u)) u:=by
  have E:(fun t=>wt t*l21 t)=ᶠ[𝓝 u] flux21:=by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    exact actual_l21_flux ht
  apply ((actual_flux21_jet (by linarith [hu.1]: -1<u)).congr_of_eventuallyEq E).congr_deriv
  rw [actual_flux21_equation hu]
  have X:=actual_l2_flux hu
  have Y:=actual_l1_flux hu
  unfold flux1 at Y
  have Z:PBw u/(4*f u)=wt u*(u*PBw u/(4*(f u)^2)):=by
    unfold wt AdS5CFT4.Gauge.R4Kappa.weight
    field_simp [hu.1.ne',(interior_f hu).ne']
  rw [Z,←X,show (2:ℝ)*l11 u=2*(wt u*l1 u)*l11 u by rw [Y];ring]
  ring
theorem actual_weighted_derivative {u:ℝ}(hu:u∈Ioo (0:ℝ) 1)(γ z:ℝ):
    HasDerivAt (fun t=>wt t*L γ z t)
      (γ*(wt u*src0 u)+γ*z*(-(wt u)*drag u*l1 u)+
        z^2*(wt u*(1/(u*(f u)^2)-(l1 u)^2))+
        γ*z^2*(wt u*(u*PBw u/(4*(f u)^2)-drag u*l2 u-2*l1 u*l11 u))) u:=by
  have E:=((((actual_γ_flux hu).const_mul γ).add ((actual_w_flux hu).const_mul z)).add
    ((actual_γw_flux hu).const_mul (γ*z))).add
      ((actual_w2_flux hu).const_mul (z^2)) |>.add ((actual_γw2_flux hu).const_mul (γ*z^2))
  convert E using 1
  · funext t;unfold L;simp only [Pi.add_apply];ring
  · ring
def remainder(γ z u:ℝ):ℝ:=
  (γ^2)*wt u*((Qrow z u)^2+u*PA u/4*Qrow z u)+
  z^3*wt u*(2*l1 u*l2 u+z*(l2 u)^2+
    2*γ*(l1 u*l21 u+l2 u*l11 u+z*l2 u*l21 u))
theorem actual_Riccati_remainder {u:ℝ}(hu:u∈Ioo (0:ℝ) 1)(γ z:ℝ):
    weightedResidual γ z (L γ z) u=remainder γ z u:=by
  unfold weightedResidual
  rw [(actual_weighted_derivative hu γ z).deriv]
  unfold L remainder Qrow drag src0
  ring
#print axioms actual_Riccati_from_original
#print axioms actual_weighted_derivative
#print axioms actual_Riccati_remainder
end AdS5CFT4.Gauge.R4Tau
