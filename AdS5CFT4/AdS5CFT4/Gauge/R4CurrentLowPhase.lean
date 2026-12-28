import AdS5CFT4.Gauge.R4CurrentLowUnique
/-! Actual unit source and ingoing low-frequency radial phase in the
fixed-T frequency coordinate, and analytic low-frequency reduction
(4.18). This is the coefficient of iωhat, not a theorem about the
existence of the whole corrected QNM family. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Current
open Real Set Filter
open scoped Topology

def phase0(u:ℝ):ℝ:=(log (1+u)-log (1-u))/2
theorem phase0_jet {u:ℝ}(hu:u∈Ioo (-1:ℝ) 1):
    HasDerivAt phase0 (1/f u) u:=by
  have A:1+u≠0:=by linarith [hu.1]
  have B:1-u≠0:=by linarith [hu.2]
  have J:=((((hasDerivAt_const u (1:ℝ)).add (hasDerivAt_id' u)).log A).sub
    (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id' u)).log B)).div_const 2
  convert J using 1
  · rfl
  · unfold f;simp only [Pi.add_apply,Pi.sub_apply];field_simp [A,B,show 1-u^2≠0 by
      rw [show 1-u^2=(1+u)*(1-u) by ring];exact mul_ne_zero A B]
    <;>ring

theorem original_leading_ode {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (fun t=>f t*deriv phase0 t) 0 u:=by
  have e:(fun _ :ℝ=>1)=ᶠ[𝓝 u] (fun t=>f t*deriv phase0 t):=by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    rw [(phase0_jet ⟨by linarith [ht.1],ht.2⟩).deriv]
    field_simp [(interior_f ht).ne']
  exact (hasDerivAt_const u (1:ℝ)).congr_of_eventuallyEq e.symm

/-- Exponent (1-u)^(-iωhat/2), after taking its frequency derivative,
is exactly removed by +log(1-u)/2. The residual is smooth at u=1,
while the γ correction phase is itself polynomial. -/
theorem incoming_reduced_phase (u:ℝ):
    phase0 u+log (1-u)/2=log (1+u)/2:=by unfold phase0;ring
theorem unit_source_and_uv_slope:
    phase0 0=0 ∧ phase1 0=0 ∧ rrSol 0=0 ∧
    deriv phase0 0=1 ∧ deriv phase1 0=1265/8:=by
  rw [(phase0_jet (by norm_num:(0:ℝ)∈Ioo (-1:ℝ) 1)).deriv,(actual_phase1_jet 0).1.deriv]
  norm_num [phase0,phase1,rrSol,f,phase1D]
def smallW(u:ℝ):ℝ:=920-7970*u^2+7275*u^4-225*u^6
def integratingD(u:ℝ):ℝ:=115*u-3525*u^3/4+225*u^5/8
def integrated(u:ℝ):ℝ:=115*u^2/2-3525*u^4/16+75*u^6/16
theorem actual_factor (u:ℝ):u*smallW u=8*f u*integratingD u:=by
  unfold smallW f integratingD;ring
theorem actual_reduced {u:ℝ}(hu:u∈Ioo (0:ℝ) 1)
    (h j:ℝ):
    row72 u (1/f u) h j (rrSol u)=0 ↔
    f u*j-2*u*h=integratingD u:=by
  have U:u≠0:=hu.1.ne'
  have F:f u≠0:=(interior_f hu).ne'
  have E:row72 u (1/f u) h j (rrSol u)=
      -24*u^2*(f u*j-2*u*h-integratingD u):=by
    have D:d u= -(f u):=by unfold d f;ring
    unfold row72;rw [D,show -(f u)=-1*f u by ring]
    field_simp [F]
    unfold P rrSol integratingD;ring
  rw [E,mul_eq_zero]
  have p: -24*u^2≠0:=by
    apply mul_ne_zero (by norm_num) (pow_ne_zero _ U)
  simp only [p,false_or,sub_eq_zero]
/-- Integration of the published rational equation, with horizon
constant fixed from the true incoming regular remainder. -/
theorem actual_integral_jet (u:ℝ):
    HasDerivAt integrated (integratingD u) u:=by
  have J:=((((hasDerivAt_pow 2 u).const_mul 115).div_const 2).sub
      (((hasDerivAt_pow 4 u).const_mul 3525).div_const 16)).add
      (((hasDerivAt_pow 6 u).const_mul 75).div_const 16)
  convert J using 1
  · rfl
  · unfold integratingD;norm_num;ring
theorem actual_conserved_primitive (u:ℝ):
    f u*phase1D u=integrated u-integrated 1:=by
  unfold f phase1D integrated;norm_num;ring

theorem actual_phase1_unique {p v:ℝ→ℝ}(C:ContinuousOn p (Icc (0:ℝ) 1))
    (J:∀u∈Ioo (0:ℝ) 1,HasDerivAt p (v u) u)
    (E:∀u∈Ioo (0:ℝ) 1,row72 u (1/f u) (p u) (v u) (rrSol u)=0):
    ∀u∈Ioo (0:ℝ) 1,p u=phase1D u:=by
  let work:=fun u=>f u*p u-integrated u
  have F:Continuous f:=by unfold f;fun_prop
  have I:Continuous integrated:=by unfold integrated;fun_prop
  have cw:ContinuousOn work (Icc (0:ℝ) 1):=(F.continuousOn.mul C).sub I.continuousOn
  have dz:∀u∈Ioo (0:ℝ) 1,HasDerivAt work 0 u:=by
    intro u hu
    have D:=(((actual_f_jet u).fun_mul (J u hu)).sub (actual_integral_jet u))
    have h: -2*u*p u+f u*v u-integratingD u=0:=by
      have R:=(actual_reduced hu _ _).mp (E u hu)
      linarith
    rw [show (-2*u)*p u+f u*v u-integratingD u=0 from h] at D
    exact D
  have M:MonotoneOn work (Icc (0:ℝ) 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cw
    · intro u hu;rw [interior_Icc] at hu;exact (dz u hu).differentiableAt.differentiableWithinAt
    · intro u hu;rw [interior_Icc] at hu;rw [(dz u hu).deriv]
  have A:AntitoneOn work (Icc (0:ℝ) 1):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) cw
    · intro u hu;rw [interior_Icc] at hu;exact (dz u hu).differentiableAt.differentiableWithinAt
    · intro u hu;rw [interior_Icc] at hu;rw [(dz u hu).deriv]
  intro u hu
  have h:=M (Ioo_subset_Icc_self hu) (right_mem_Icc.mpr zero_le_one) hu.2.le
  have k:=A (Ioo_subset_Icc_self hu) (right_mem_Icc.mpr zero_le_one) hu.2.le
  have Z:work u=work 1:=le_antisymm h k
  have F1:f 1=0:=by norm_num [f]
  dsimp [work] at Z;rw [F1,zero_mul,zero_sub] at Z
  have D: f u*(p u-phase1D u)=0:=by
    rw [mul_sub,actual_conserved_primitive];linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp D).resolve_left (interior_f hu).ne')
#print axioms phase0_jet
#print axioms original_leading_ode
#print axioms unit_source_and_uv_slope
#print axioms actual_reduced
#print axioms actual_phase1_unique
end AdS5CFT4.Gauge.R4Current
