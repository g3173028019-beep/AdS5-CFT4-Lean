import AdS5CFT4.Moduli.ThermalSchwingerShortLimit
/-! At the critical field the first short-distance slope cancels.
Its next nonzero term follows from exact rationalization BEFORE
passing the true worldsheet integral through the limit. For s↓0,
the selected critical tilt is negative at cubic order, so the
local threshold also includes equality. No claim of absence
of a barrier on unrelated long connected saddles or tunneling rate. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalSchwinger
open Real Set Filter MeasureTheory
open scoped Topology Interval
variable (P:Params)

def sum3(x y:ℝ):ℝ:=x^3+x^2*y+x*y^2+y^3
def critDensity(s u:ℝ):ℝ:=
  ((u^2-1)*sum3 (r P s u) P.R+
    A P P.R*sum3 P.R (z P s)/(A P P.R+A P (z P s)))/
    (A P (r P s u)*J P s u)

theorem radicand_square{q:ℝ}(H:P.H<q):A P q^2=q^4-P.H^4:=by
  unfold A
  rw [sq_sqrt (sub_nonneg.mpr (pow_lt_pow_left₀ H P.Hp.le (by decide:4≠0)).le)]

theorem rational_A{s:ℝ}(H:branchValid P s):
    A P P.R-A P (z P s)=s^2*sum3 P.R (z P s)/(A P P.R+A P (z P s)):=by
  have D:0<A P P.R+A P (z P s):=add_pos (Apos P P.HR) (Apos P H)
  apply (eq_div_iff D.ne').mpr
  have E:=radicand_square P P.HR
  have F:=radicand_square P H
  have K:(P.R)^4-(z P s)^4=s^2*sum3 P.R (z P s):=by unfold z sum3;ring
  nlinarith only [E,F,K]

theorem numerator_exact{s:ℝ}(H:branchValid P s)(u:ℝ):
    A P (r P s u)^2-A P P.R*A P (z P s)=
     s^2*((u^2-1)*sum3 (r P s u) P.R+
       A P P.R*sum3 P.R (z P s)/(A P P.R+A P (z P s))):=by
  calc
    _=A P (r P s u)^2-A P P.R^2+A P P.R*(A P P.R-A P (z P s)):=by ring
    _=_:=by
      rw [radicand_square P (rpos P H u),radicand_square P P.HR,rational_A P H]
      have E:(r P s u)^4-P.R^4=s^2*(u^2-1)*sum3 (r P s u) P.R:=by unfold r z sum3;ring
      linear_combination E

theorem critical_density_eq{s:ℝ}(H:branchValid P s)(u:ℝ):
    A P (r P s u)/J P s u-
      A P P.R*A P (z P s)/(A P (r P s u)*J P s u)=s^2*critDensity P s u:=by
  have Ar:=Apos P (rpos P H u)
  have Jp:=Jpos P H u
  calc
    _=(A P (r P s u)^2-A P P.R*A P (z P s))/(A P (r P s u)*J P s u):=by
      field_simp [Ar.ne',Jp.ne']
      <;>ring
    _=_:=by rw [numerator_exact P H u];unfold critDensity;ring

theorem criticalDensity_cont(s u:ℝ)(H:branchValid P s):
    ContinuousAt (fun p:ℝ×ℝ=>critDensity P p.1 p.2) (s,u):=by
  have D:A P (r P s u)*J P s u≠0:=mul_ne_zero (Apos P (rpos P H u)).ne' (Jpos P H u).ne'
  have E:A P P.R+A P (z P s)≠0:=(add_pos (Apos P P.HR) (Apos P H)).ne'
  have Rc:=r_cont P
  have Zc:Continuous (fun p:ℝ×ℝ=>z P p.1):=(z_cont P).comp continuous_fst
  have S1:Continuous (fun p:ℝ×ℝ=>sum3 (r P p.1 p.2) P.R):=by unfold sum3;fun_prop
  have S2:Continuous (fun p:ℝ×ℝ=>sum3 P.R (z P p.1)):=by unfold sum3;fun_prop
  have Az:Continuous (fun p:ℝ×ℝ=>A P (z P p.1)):=(A_cont P).comp Zc
  have Ar:Continuous (fun p:ℝ×ℝ=>A P (r P p.1 p.2)):=(A_cont P).comp Rc
  have B1:Continuous (fun p:ℝ×ℝ=>(p.2^2-1)*sum3 (r P p.1 p.2) P.R):=
    ((continuous_snd.pow 2).sub continuous_const).mul S1
  have B2:ContinuousAt (fun p:ℝ×ℝ=>A P P.R*sum3 P.R (z P p.1)/(A P P.R+A P (z P p.1))) (s,u):=
    (S2.continuousAt.const_mul _).div (Az.continuousAt.const_add _) E
  exact (B1.continuousAt.add B2).div (Ar.mul (J_cont P)).continuousAt D

def critBar(s:ℝ):ℝ:=4*P.T*(∫u:ℝ in (0:ℝ)..1,critDensity P s u)
theorem criticalBar_cont:ContinuousAt (critBar P) 0:=by
  unfold critBar
  exact (parameter_integral P _ (criticalDensity_cont P)).const_mul _

set_option maxHeartbeats 500000 in
theorem actual_critical_tilt{s:ℝ}(S:0<s)(H:branchValid P s):
    tilt P (critical P) s=s^3*critBar P s:=by
  let f1:=fun u:ℝ=>A P (r P s u)/J P s u
  let f2:=fun u:ℝ=>A P P.R*A P (z P s)/(A P (r P s u)*J P s u)
  have Ct:Continuous (fun u:ℝ=>(s,u)):=continuous_const.prodMk continuous_id
  have Jc0:Continuous ((fun p:ℝ×ℝ=>J P p.1 p.2) ∘ (fun u:ℝ=>(s,u))):=(J_cont P).comp Ct
  have Jc:Continuous (fun u:ℝ=>J P s u):=by simpa only [Function.comp_def] using Jc0
  have Ac:Continuous (fun u:ℝ=>A P (r P s u)):=(A_cont P).comp ((r_cont P).comp Ct)
  have C1:Continuous f1:=Ac.div Jc (fun u=>(Jpos P H u).ne')
  have C2:Continuous f2:=continuous_const.div (Ac.mul Jc) (fun u=>mul_ne_zero (Apos P (rpos P H u)).ne' (Jpos P H u).ne')
  have E:(∫u:ℝ in (0:ℝ)..1,f1 u-f2 u)=s^2*(∫u:ℝ in (0:ℝ)..1,critDensity P s u):=by
    change (∫u:ℝ in (0:ℝ)..1,A P (r P s u)/J P s u-A P P.R*A P (z P s)/(A P (r P s u)*J P s u))=_
    simp_rw [critical_density_eq P H,intervalIntegral.integral_const_mul]
  have I1:IntervalIntegrable f1 volume 0 1:=C1.intervalIntegrable _ _
  have I2:IntervalIntegrable f2 volume 0 1:=C2.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub I1 I2] at E
  dsimp only [f1,f2] at E
  have W:widthBar P s=(4*P.L^2/A P P.R)*(∫u:ℝ in (0:ℝ)..1,A P P.R*A P (z P s)/(A P (r P s u)*J P s u)):=by
    unfold widthBar xNorm
    simp_rw [show ∀u:ℝ,2*P.L^2*A P (z P s)/(A P (r P s u)*J P s u)=
      (2*P.L^2/A P P.R)*(A P P.R*A P (z P s)/(A P (r P s u)*J P s u)) by intro u;field_simp [(Apos P P.HR).ne'] <;>ring]
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [tilt,endpoint_width P H,endpoint_energy P S H,W]
  unfold energyBar critical opt critBar
  calc
    _=4*P.T*s*((∫u:ℝ in (0:ℝ)..1,A P (r P s u)/J P s u)-
       (∫u:ℝ in (0:ℝ)..1,A P P.R*A P (z P s)/(A P (r P s u)*J P s u))):=by
      field_simp [P.Lp.ne',(Apos P P.HR).ne']
      <;>ring
    _=_:=by rw [E];ring

theorem critBar_zero:
    critBar P 0= -(8*P.T*P.R^3)/(3*A P P.R*J0 P):=by
  have A0:=Apos P P.HR
  have E(u:ℝ):critDensity P 0 u=((4*u^2-2)*P.R^3)/(A P P.R*J0 P):=by
    unfold critDensity sum3
    simp only [z,r,zero_pow (by decide:2≠0),zero_mul,sub_zero,add_zero,J_at_zero]
    field_simp [A0.ne',(add_pos A0 A0).ne',(J0pos P).ne']
    <;>ring
  unfold critBar
  simp_rw [E,show ∀u:ℝ,(4*u^2-2)*P.R^3/(A P P.R*J0 P)=
      (P.R^3/(A P P.R*J0 P))*(4*u^2-2) by intro u;ring,intervalIntegral.integral_const_mul]
  have Q:IntervalIntegrable (fun u:ℝ=>4*u^2) volume 0 1:=(by fun_prop : Continuous (fun u:ℝ=>4*u^2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub Q intervalIntegrable_const,intervalIntegral.integral_const_mul,
     integral_pow,intervalIntegral.integral_const]
  norm_num
  ring

theorem cubic_critical_limit:
    Tendsto (fun s:ℝ=>tilt P (critical P) s/s^3) (𝓝[>] (0:ℝ))
      (𝓝 (-(8*P.T*P.R^3)/(3*A P P.R*J0 P))):=by
  have H:∀ᶠ s:ℝ in 𝓝 (0:ℝ),s∈Icc (-window P) (window P):=Icc_mem_nhds (by linarith [winpos P]) (winpos P)
  have V:∀ᶠ s in 𝓝[>] (0:ℝ),branchValid P s:=(H.filter_mono nhdsWithin_le_nhds).mono (fun _ h=>valid_small P h)
  have T:=(criticalBar_cont P).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  rw [critBar_zero P] at T
  apply T.congr'
  filter_upwards [V,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with s V S
  change 0<s at S
  rw [actual_critical_tilt P S V]
  field_simp [S.ne']

theorem critical_negative:
    ∀ᶠ s in 𝓝[>] (0:ℝ),tilt P (critical P) s<0:=by
  have D:-(8*P.T*P.R^3)/(3*A P P.R*J0 P)<0:=by rw [neg_div];exact neg_lt_zero.mpr (by positivity [P.Tp,radius_pos P P.HR,Apos P P.HR,J0pos P])
  have E:∀ᶠ s in 𝓝[>] (0:ℝ),tilt P (critical P) s/s^3<0:=(cubic_critical_limit P).eventually (Iio_mem_nhds D)
  filter_upwards [E,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with s E S
  change 0<s at S
  by_contra! K
  exact (not_lt_of_ge (div_nonneg K (pow_nonneg S.le _))) E

#print axioms critical_density_eq
#print axioms actual_critical_tilt
#print axioms cubic_critical_limit
#print axioms critical_negative
end AdS5CFT4.Moduli.ThermalSchwinger
