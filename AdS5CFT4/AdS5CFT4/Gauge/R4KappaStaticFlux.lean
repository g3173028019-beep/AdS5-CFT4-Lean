import AdS5CFT4.Gauge.R4KappaStaticODE
/-! Actual integrating factor, true mixed derivative of the
logarithmic response, and horizon-regular uniqueness of the
static selected coefficients. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Kappa
open Real Filter Set
open scoped Topology
open AdS5CFT4.Gauge.R4Current (f interior_f actual_f_jet)
def weight(u:ℝ):ℝ:=f u/u
def fluxSource(u:ℝ):ℝ:= -774*u^5+1625*u^4-564*u^3-225*u^2+150*u-75
def primitive(u:ℝ):ℝ:= -129*u^6+325*u^5-141*u^4-75*u^3+75*u^2-75*u
theorem actual_flux_source {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    weight u*srcLog u (aD u) (bD u)=fluxSource u:=by
  have P:1+u≠0:=by linarith [hu.1]
  have F:=(interior_f hu).ne'
  unfold weight srcLog aD bD PA PBq fluxSource
  field_simp [P,F,hu.1.ne'] <;>unfold f <;>ring

theorem primitive_jet (u:ℝ):HasDerivAt primitive (fluxSource u) u:=by
  have J:=((((((hasDerivAt_pow 6 u).const_mul (-129)).add
    ((hasDerivAt_pow 5 u).const_mul 325)).sub
    ((hasDerivAt_pow 4 u).const_mul 141)).sub
    ((hasDerivAt_pow 3 u).const_mul 75)).add
    ((hasDerivAt_pow 2 u).const_mul 75)).sub
    ((hasDerivAt_id' u).const_mul 75)
  convert J using 1
  · rfl
  · unfold fluxSource;norm_num;ring

theorem actual_flux_jet {u:ℝ}(hu:u∈Ioo (0:ℝ) 1){p:ℝ→ℝ}{v:ℝ}
    (H:HasDerivAt p v u):
    HasDerivAt (fun t=>weight t*p t) (weight u*op u (p u) v) u:=by
  have J:=(((actual_f_jet u).div (hasDerivAt_id' u) hu.1.ne').fun_mul H)
  convert J using 1
  · rfl
  · unfold weight op
    simp only [Pi.div_apply];field_simp [hu.1.ne',(interior_f hu).ne'];unfold f;ring

theorem actual_primitive_value {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    weight u*zD u=primitive u-primitive 1:=by
  have P:1+u≠0:=by linarith [hu.1]
  unfold weight zD primitive f;norm_num
  field_simp [hu.1.ne',P] <;>ring
theorem actual_z_slope_unique {p v:ℝ→ℝ}
    (C:ContinuousOn p (Icc (0:ℝ) 1))
    (J:∀u∈Ioo (0:ℝ) 1,HasDerivAt p (v u) u)
    (E:∀u∈Ioo (0:ℝ) 1,op u (p u) (v u)=srcLog u (aD u) (bD u)):
    ∀u∈Ioo (0:ℝ) 1,p u=zD u:=by
  intro u hu
  let W:=fun t=>weight t*p t-primitive t
  have cw:ContinuousOn W (Icc u 1):=by
    have cf:Continuous f:=by unfold f;fun_prop
    have cp:Continuous primitive:=by unfold primitive;fun_prop
    have wC:ContinuousOn weight (Icc u 1):=by
      unfold weight
      apply cf.continuousOn.div continuous_id.continuousOn
      intro t ht;exact (hu.1.trans_le ht.1).ne'
    exact (wC.mul (C.mono (Icc_subset_Icc_left hu.1.le))).sub cp.continuousOn
  have dz:∀t∈Ioo u 1,HasDerivAt W 0 t:=by
    intro t ht
    have h:t∈Ioo (0:ℝ) 1:=⟨hu.1.trans ht.1,ht.2⟩
    have D:=(actual_flux_jet h (J t h)).sub (primitive_jet t)
    rw [E t h,actual_flux_source h,sub_self] at D
    exact D
  have M:MonotoneOn W (Icc u 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cw
    · intro t ht;rw [interior_Icc] at ht;exact (dz t ht).differentiableAt.differentiableWithinAt
    · intro t ht;rw [interior_Icc] at ht;rw [(dz t ht).deriv]
  have N:AntitoneOn W (Icc u 1):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) cw
    · intro t ht;rw [interior_Icc] at ht;exact (dz t ht).differentiableAt.differentiableWithinAt
    · intro t ht;rw [interior_Icc] at ht;rw [(dz t ht).deriv]
  have E':W u=W 1:=le_antisymm (M (left_mem_Icc.mpr hu.2.le) (right_mem_Icc.mpr hu.2.le) hu.2.le)
        (N (left_mem_Icc.mpr hu.2.le) (right_mem_Icc.mpr hu.2.le) hu.2.le)
  dsimp [W] at E'
  have W1:weight 1=0:=by norm_num [weight,f]
  rw [W1,zero_mul,zero_sub] at E'
  have q:weight u*(p u-zD u)=0:=by rw [mul_sub,actual_primitive_value hu];linarith
  have pw:0<weight u:=div_pos (interior_f hu) hu.1
  exact sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left pw.ne')

def profile(p γ u:ℝ):ℝ:=1+p*a u+γ*b u+γ*p*c u
def slope(p γ u:ℝ):ℝ:=p*aD u+γ*bD u+γ*p*cD u
def logSlope(p γ u:ℝ):ℝ:=slope p γ u/profile p γ u
def qJet(γ u:ℝ):ℝ:=
   ((aD u+γ*cD u)*(1+γ*b u)-γ*bD u*(a u+γ*c u))/(1+γ*b u)^2
theorem true_profile_radial {p γ u:ℝ}(hu: -1<u):
    HasDerivAt (profile p γ) (slope p γ u) u:=by
  have A:=((hasDerivAt_const u (1:ℝ)).add ((a_jet hu).1.const_mul p)).add
      ((b_jet u).1.const_mul γ)
  have C:=((actual_c_jet hu).1.const_mul (γ*p))
  convert A.add C using 1
  · rfl
  · unfold slope;ring
theorem actual_p_derivative {γ u:ℝ}(hn:1+γ*b u≠0):
    HasDerivAt (fun p=>logSlope p γ u) (qJet γ u) 0:=by
  have P:=((hasDerivAt_const (0:ℝ) (1:ℝ)).add
      ((hasDerivAt_id' (0:ℝ)).mul_const (a u))).add
      (hasDerivAt_const _ (γ*b u)) |>.add
      (((hasDerivAt_id' (0:ℝ)).const_mul γ).mul_const (c u))
  have S:=(((hasDerivAt_id' (0:ℝ)).mul_const (aD u)).add
      (hasDerivAt_const _ (γ*bD u))).add
      (((hasDerivAt_id' (0:ℝ)).const_mul γ).mul_const (cD u))
  have Q:=S.div P (by norm_num [hn])
  convert Q using 1
  · rfl
  · unfold qJet;simp [Pi.add_apply]
theorem actual_log_mixed_jet (u:ℝ):
    qJet 0 u=aD u∧HasDerivAt (fun γ=>qJet γ u) (zD u) 0:=by
  constructor
  · norm_num [qJet]
  · let x:=hasDerivAt_id' (0:ℝ)
    have X:HasDerivAt (fun t:ℝ=>1+t*b u) (b u) 0:=by
      convert (x.mul_const (b u)).const_add 1 using 1 <;>ring
    have U:HasDerivAt (fun t:ℝ=>aD u+t*cD u) (cD u) 0:=by
      convert (x.mul_const (cD u)).const_add (aD u) using 1 <;>ring
    have V:HasDerivAt (fun t:ℝ=>a u+t*c u) (c u) 0:=by
      convert (x.mul_const (c u)).const_add (a u) using 1 <;>ring
    have J:=((U.fun_mul X).sub ((x.mul_const (bD u)).fun_mul V)).div
        (X.pow 2) (by norm_num)
    convert J using 1
    · rfl
    · unfold cD;norm_num;ring
#print axioms actual_flux_source
#print axioms actual_z_slope_unique
#print axioms true_profile_radial
#print axioms actual_p_derivative
#print axioms actual_log_mixed_jet
end AdS5CFT4.Gauge.R4Kappa
