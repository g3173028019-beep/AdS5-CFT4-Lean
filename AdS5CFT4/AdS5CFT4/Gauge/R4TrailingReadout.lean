import AdS5CFT4.Gauge.R4TrailingNG
/-! Fixed boundary temperature drag coefficient from the true
worldsheet horizon location, original string-frame spatial factor,
and original NG momentum. Two coefficients distinguished: with
actual dilaton profile and with explicit dilaton neglect as in
arXiv:0906.4099 Eq.(5). This is the classical background correction
only, not the worldsheet quantum correction/order-complete finite
λ Wilson probe observable. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Trailing
open Real Filter Set
open scoped Topology
def worldR(L T γ Y:ℝ):ℝ:=horizonAtT L T γ/sqrt (sqrt Y)
def force(TF L T γ v Y:ℝ):ℝ:=-TF*v*spatial L (horizonAtT L T γ) γ (worldR L T γ Y)
def leading(TF L T v:ℝ):ℝ:=-TF*v*(π*L*T)^2/sqrt (d v)
def relative(v γ Y:ℝ):ℝ:=exp (-2*γ*tempCoeff)*(sqrt (d v)/sqrt Y)*exp (γ*dil Y/2)
def coefficient(v:ℝ):ℝ:= -2*tempCoeff-v^2*k (d v)/(d v)+dil (d v)/2

theorem actual_radius {L T Y:ℝ}(hl:0<L)(hT:0<T)(hY:0<Y)(γ:ℝ):
    0<worldR L T γ Y ∧
      y (horizonAtT L T γ) (worldR L T γ Y)=Y ∧
      (worldR L T γ Y)^2=(horizonAtT L T γ)^2/sqrt Y:=by
  have H:=Hpos hl hT γ
  have s:=sqrt_pos.mpr hY
  have ss:=sqrt_pos.mpr s
  have E:(sqrt (sqrt Y))^4=Y:=by
    rw [show (sqrt (sqrt Y))^4=((sqrt (sqrt Y))^2)^2 by ring,sq_sqrt s.le,sq_sqrt hY.le]
  refine ⟨div_pos H ss,?_,?_⟩
  · unfold y worldR
    rw [div_pow,E]
    field_simp [H.ne',hY.ne']
  · unfold worldR
    rw [div_pow,sq_sqrt s.le]

theorem original_relative_force {TF L T v Y:ℝ}(hl:0<L)(hT:0<T)(hY:0<Y)
    (hv0:0<v)(hv1:v<1)(γ:ℝ):
    force TF L T γ v Y=leading TF L T v*relative v γ Y:=by
  have hvd:0<d v:=by unfold d;nlinarith [mul_pos hv0 (sub_pos.mpr hv1)]
  have sy:=sqrt_pos.mpr hY
  have sd:=sqrt_pos.mpr hvd
  obtain ⟨_,E,R⟩:=actual_radius hl hT hY γ
  unfold force leading relative spatial spatialEin dilFactor
  rw [E,R,horizonAtT,mul_pow,mul_pow]
  have H:(exp (-γ*tempCoeff))^2=exp (-2*γ*tempCoeff):=by rw [pow_two,←exp_add];congr 1;ring
  rw [H]
  field_simp [hl.ne',sy.ne',sd.ne'] <;>ring

theorem physical_force_from_flux {TF L T v γ Y s J:ℝ}
    (hl:0<L)(hT:0<T)(hv:0<v)(hY:0<Y)(hs:0<s)
    (root:horizonRatio γ Y=v^2)
    (reg:J=momentum (temporal L (horizonAtT L T γ) γ (worldR L T γ Y))
      (spatial L (horizonAtT L T γ) γ (worldR L T γ Y))
      (radial L (horizonAtT L T γ) γ (worldR L T γ Y)) v s):
    -TF*J=force TF L T γ v Y:=by
  obtain ⟨P,E,_⟩:=actual_radius hl hT hY γ
  have H: horizonRatio γ (y (horizonAtT L T γ) (worldR L T γ Y))=v^2:=by rw [E,root]
  have J0:=(original_flux_at_horizon hl P hv hs H reg).2
  rw [J0,force];ring

theorem true_relative_jet {v:ℝ}(hp:0<v)(hv:v<1){Y:ℝ→ℝ}
    (Y0:Y 0=d v)(YJ:HasDerivAt Y (2*v^2*k (d v)) 0):
    HasDerivAt (fun γ=>relative v γ (Y γ)) (coefficient v) 0:=by
  have hd:0<d v:=by unfold d;nlinarith [mul_pos hp (sub_pos.mpr hv)]
  have rs:=sqrt_pos.mpr hd
  have J1:HasDerivAt (fun γ:ℝ=>exp (-2*γ*tempCoeff)) (-2*tempCoeff) 0:=by
    convert (((hasDerivAt_id' (0:ℝ)).const_mul (-2*tempCoeff)).exp) using 1 <;>
      first | funext t;ring | simp <;>ring
  have J2:HasDerivAt (fun γ=>sqrt (d v)/sqrt (Y γ)) (-(v^2*k (d v))/(d v)) 0:=by
    have YP:0<Y 0:=Y0 ▸ hd
    have E:=((hasDerivAt_const (0:ℝ) (sqrt (d v))).fun_div (YJ.sqrt YP.ne') (sqrt_pos.mpr YP).ne')
    apply E.congr_deriv
    rw [Y0,sq_sqrt hd.le]
    field_simp [hd.ne',rs.ne'] <;>ring
  have DD:DifferentiableAt ℝ dil (Y 0):=by unfold dil;fun_prop
  have D:=DD.hasDerivAt.comp 0 YJ
  have J3:HasDerivAt (fun γ=>exp (γ*dil (Y γ)/2)) (dil (d v)/2) 0:=by
    convert (((hasDerivAt_id' (0:ℝ)).mul D).div_const 2).exp using 1 <;>simp [Y0,Function.comp_apply]
  have E:=(J1.fun_mul J2).fun_mul J3
  apply E.congr_deriv
  unfold coefficient
  rw [Y0]
  simp only [mul_zero,zero_mul,zero_div,exp_zero,one_mul,mul_one]
  field_simp [hd.ne',rs.ne'] <;>ring

theorem actual_drag_coefficient {v:ℝ}(hp:0<v)(hv:v<1):
    coefficient v=15/2-45*(d v)/16-2015*(d v)^2/32+20*(d v)^3:=by
  have hd:0<d v:=by unfold d;nlinarith [mul_pos hp (sub_pos.mpr hv)]
  unfold coefficient
  rw [temp_actual,k_actual]
  unfold dil
  have E:v^2=1-d v:=by unfold d;ring
  rw [E]
  field_simp [hd.ne'] <;>ring
theorem exact_no_dilaton_comparison {v:ℝ}(hp:0<v)(hv:v<1):
    coefficient v-dil (d v)/2=15/2-985*(d v)^2/16+335*(d v)^3/16:=by
  rw [actual_drag_coefficient hp hv]
  unfold dil;ring

theorem actual_fixedT_force_jet {TF L T v:ℝ}(hl:0<L)(hT:0<T)(hp:0<v)(hv:v<1):
    ∃Y:ℝ→ℝ,Y 0=d v∧HasDerivAt (fun γ=>force TF L T γ v (Y γ))
      (leading TF L T v*coefficient v) 0∧
      ∀ᶠ γ in 𝓝 (0:ℝ),Y γ∈Ioo (0:ℝ) 1∧
        horizonRatio γ (Y γ)=v^2∧temperature L (horizonAtT L T γ) γ=T:=by
  obtain ⟨Y,Y0,YJ,E,_⟩:=actual_horizon_branch hp hv
  have eq:(fun γ=>force TF L T γ v (Y γ))=ᶠ[𝓝 0]
      (fun γ=>leading TF L T v*relative v γ (Y γ)):=
    E.mono (fun γ h=>original_relative_force hl hT h.1.1 hp hv γ)
  refine ⟨Y,Y0,((true_relative_jet hp hv Y0 YJ).const_mul _).congr_of_eventuallyEq eq,?_⟩
  exact E.mono (fun γ h=>⟨h.1,h.2,true_fixed_T hl hT γ⟩)

#print axioms original_relative_force
#print axioms physical_force_from_flux
#print axioms true_relative_jet
#print axioms actual_drag_coefficient
#print axioms exact_no_dilaton_comparison
#print axioms actual_fixedT_force_jet
end AdS5CFT4.Gauge.R4Trailing
