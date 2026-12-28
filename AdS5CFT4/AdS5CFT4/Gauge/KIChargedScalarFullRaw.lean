import AdS5CFT4.Gauge.KIChargedScalarFullPhysical
/-! Direct source-free original factor Φ=√u R, with no assumption
that R already satisfies the new positive canonical equation.
Its two genuine radial derivatives are identified on the open
exterior to bind the old physical ODE directly. -/
noncomputable section
namespace AdS5CFT4.Gauge.KICharged.Full
open KICharged Real Complex Filter Set
open scoped Topology
def raw(P:Parameters)(j:Branch)(q:ℂ)(u:ℝ)(R DR DDR:ℂ):ℂ:=
  (black P u^2:ℝ)*DDR+
    (black P u*blackD P u+black P u^2/u:ℝ)*DR-
    (q^2+pot P j u+(black P u^2/(4*u^2)-black P u*blackD P u/(2*u):ℝ))*R
theorem raw_factor(P:Parameters)(j:Branch)(q:ℂ){u:ℝ}(hu:0<u)(R DR DDR:ℂ):
    originalRow P j q u ((Real.sqrt u:ℂ)*R)
      ((Real.sqrt u:ℂ)*(DR+R/(2*(u:ℂ))))
      ((Real.sqrt u:ℂ)*(DDR+DR/(u:ℂ)-R/(4*(u:ℂ)^2)))
      = (Real.sqrt u:ℂ)*raw P j q u R DR DDR:=by
  unfold originalRow raw
  push_cast
  field_simp [ofReal_ne_zero.mpr hu.ne']
  ring
def rootField(R:ℝ→ℂ)(u:ℝ):ℂ:=(Real.sqrt u:ℂ)*R u
def rootDeriv(R DR:ℝ→ℂ)(u:ℝ):ℂ:=(Real.sqrt u:ℂ)*(DR u+R u/(2*(u:ℂ)))
theorem root_jet {R DR:ℝ→ℂ}{u:ℝ}(hu:0<u)(D:HasDerivAt R (DR u) u):
    HasDerivAt (rootField R) (rootDeriv R DR u) u:=by
  apply (((Real.hasDerivAt_sqrt hu.ne').ofReal_comp).fun_mul D).congr_deriv
  unfold rootDeriv
  push_cast
  have N:(Real.sqrt u:ℂ)≠0:=ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu).ne'
  have E:(Real.sqrt u:ℂ)^2=u:=by exact_mod_cast Real.sq_sqrt hu.le
  rw [←E]
  field_simp [N] <;>ring
theorem root_second {R DR:ℝ→ℂ}{DDR:ℂ}{u:ℝ}(hu:0<u)(D:HasDerivAt R (DR u) u)
    (F:HasDerivAt DR DDR u):
    HasDerivAt (rootDeriv R DR) ((Real.sqrt u:ℂ)*(DDR+DR u/(u:ℂ)-R u/(4*(u:ℂ)^2))) u:=by
  have U:=((hasDerivAt_id' u).ofReal_comp).const_mul (2:ℂ)
  have N:2*(u:ℂ)≠0:=by exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hu.ne')
  have J:=F.add (D.div U N)
  apply (((Real.hasDerivAt_sqrt hu.ne').ofReal_comp).fun_mul J).congr_deriv
  simp only [rootDeriv,Pi.add_apply,Function.comp_def,Pi.div_apply]
  push_cast
  have N0:(Real.sqrt u:ℂ)≠0:=ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu).ne'
  have E:(Real.sqrt u:ℂ)^2=u:=by exact_mod_cast Real.sq_sqrt hu.le
  rw [←E]
  field_simp [N0] <;>ring
theorem ratioD_diff(P:Parameters)(hA:A P<2)(j:Branch){u:ℝ}(hu:u∈exterior):
    DifferentiableAt ℝ (ratioD P j) u:=by
  have N:multiplier P j u≠0:=(multiplier_pos P j u).ne'
  have F:DifferentiableAt ℝ (KICharged.ratioD P j) u:=by
    have A0: DifferentiableAt ℝ (fun s:ℝ=>12*e P j*s) u:=
      ((hasDerivAt_id' u).const_mul (12*e P j)).differentiableAt
    have B0:DifferentiableAt ℝ (factor P j) u:=(v_jet (c P j) u).differentiableAt
    have C0:DifferentiableAt ℝ (shape P j) u:=(H_jet (a P j) (e P j) u).differentiableAt
    have D0:DifferentiableAt ℝ (dv (c P j)) u:=(dv_jet (c P j) u).differentiableAt
    exact ((A0.mul B0).sub (C0.mul D0)).div (B0.pow 2)
      (pow_ne_zero _ (v_pos (c_nn P j) u).ne')
  exact (F.div (mult_jet P hA j hu.1.le hu.2.le).differentiableAt N).sub
    (((ratio_jet P hA j hu.1.le hu.2.le).differentiableAt).mul
      (corr_jet P hA j hu).differentiableAt)
theorem raw_to_original(P:Parameters)(hA:A P<2)(j:Branch)(q:ℂ)
    {R DR:ℝ→ℂ}
    (D:∀u∈exterior,HasDerivAt R (DR u) u)
    (F:∀u∈exterior,DifferentiableAt ℝ DR u)
    (E:∀u∈exterior,raw P j q u (R u) (DR u) (deriv DR u)=0):
    Original P j q (Ufield P j R) (Uderiv P j R DR):=by
  let U:=Ufield P j R
  let DU:=Uderiv P j R DR
  have J:∀u∈exterior,HasDerivAt U (DU u) u:=fun u hu=>U_jet P hA j hu (D u hu)
  have JD:∀u∈exterior,DifferentiableAt ℝ DU u:=by
    intro u hu
    unfold DU Uderiv
    exact (((ratioD_diff P hA j hu).hasDerivAt.ofReal_comp.differentiableAt).mul (D u hu).differentiableAt).add
      (((ratio_jet P hA j hu.1.le hu.2.le).ofReal_comp.differentiableAt).mul (F u hu))
  have row:∀u∈exterior,
      (lift P j u:ℂ)*(DU u+(logD P j u:ℝ)*U u)=rootDeriv R DR u:=by
    intro u hu
    have K:=((actual_jets P hA j hu (J u hu) (JD u hu).hasDerivAt).1)
    have G:(fun t=>(lift P j t:ℂ)*U t)=ᶠ[𝓝 u]rootField R:=by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
      exact original_shape P hA j R hv
    exact K.unique ((root_jet hu.1 (D u hu)).congr_of_eventuallyEq G)
  intro u hu
  refine ⟨J u hu,JD u hu,?_⟩
  change originalRow P j q u ((lift P j u:ℂ)*U u) _ _=0
  have K:=((actual_jets P hA j hu (J u hu) (JD u hu).hasDerivAt).2)
  have G:(fun t=>(lift P j t:ℂ)*(DU t+(logD P j t:ℝ)*U t))=ᶠ[𝓝 u]rootDeriv R DR:=by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact row v hv
  have second:=K.unique ((root_second hu.1 (D u hu) (F u hu).hasDerivAt).congr_of_eventuallyEq G)
  rw [show (lift P j u:ℂ)*U u=(Real.sqrt u:ℂ)*R u from original_shape P hA j R hu,
    row u hu,second]
  unfold rootDeriv
  rw [raw_factor P j q hu.1,E u hu,mul_zero]
theorem raw_RN_no_growth(P:Parameters)(hA:A P<2)(j:Branch){q:ℂ}(hq:0<q.re)
    {R DR:ℝ→ℂ}{V0 Qh Dh:ℂ}
    (D:∀u∈exterior,HasDerivAt R (DR u) u)
    (F:∀u∈exterior,DifferentiableAt ℝ DR u)
    (E:∀u∈exterior,raw P j q u (R u) (DR u) (deriv DR u)=0)
    (UV:Tendsto R (𝓝[>] 0) (𝓝 V0))
    (UVd:Tendsto (fun u:ℝ=>(u:ℂ)*DR u) (𝓝[>] 0) (𝓝 0))
    (IR:Tendsto (EFfield P q R) (𝓝[<] 1) (𝓝 Qh))
    (IRd:Tendsto (EFderiv P q R DR) (𝓝[<] 1) (𝓝 Dh)):
    ∀u∈exterior,(Real.sqrt u:ℂ)*R u=0:=
  physical_RN_no_growth P hA j hq (raw_to_original P hA j q D F E) UV UVd IR IRd
#print axioms raw_to_original
#print axioms raw_RN_no_growth
end AdS5CFT4.Gauge.KICharged.Full
