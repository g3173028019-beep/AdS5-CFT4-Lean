import AdS5CFT4.Moduli.ThermalSchwingerGeometry
/-! A real smooth connected static string turning at z=R−s²,
s>0, z>H. Use a smooth parameter u across the neck, not a
singular radial graph. x(u) is the actual integral of the
conserved-momentum first integral and r=z+s²u². The selected
finite-radius connected endpoints lie at u=±1. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalSchwinger
open Real Set Filter MeasureTheory
open scoped Interval Topology
variable (P:Params)

def z(s:ℝ):ℝ:=P.R-s^2
def r(s u:ℝ):ℝ:=z P s+s^2*u^2
def G(s u:ℝ):ℝ:=4*(z P s)^3+6*(z P s)^2*s^2*u^2+4*z P s*s^4*u^4+s^6*u^6
def J(s u:ℝ):ℝ:=sqrt (G P s u)
def branchValid(s:ℝ):Prop:=P.H<z P s
theorem zpos{s:ℝ}(H:branchValid P s):0<z P s:=lt_trans P.Hp H
theorem rpos{s:ℝ}(H:branchValid P s)(u:ℝ):P.H<r P s u:=by unfold r;have H':P.H<z P s:=H;nlinarith only [H',mul_nonneg (sq_nonneg s) (sq_nonneg u)]
theorem Gpos{s:ℝ}(H:branchValid P s)(u:ℝ):0<G P s u:=by unfold G;positivity [zpos P H]
theorem Jpos{s:ℝ}(H:branchValid P s)(u:ℝ):0<J P s u:=sqrt_pos.mpr (Gpos P H u)

theorem exact_neck(s u:ℝ):
    (r P s u)^4-(z P s)^4=s^2*u^2*G P s u:=by unfold r G;ring

def xNorm(s u:ℝ):ℝ:=2*P.L^2*A P (z P s)/(A P (r P s u)*J P s u)
def dx(s u:ℝ):ℝ:=s*xNorm P s u
def dr(s u:ℝ):ℝ:=2*s^2*u
def branch(s u:ℝ):ℝ:=∫t in (0:ℝ)..u,dx P s t

theorem branch_slope_cont{s:ℝ}(H:branchValid P s):Continuous (dx P s):=by
  unfold dx xNorm A J G r
  have A0(u:ℝ):sqrt ((z P s+s^2*u^2)^4-P.H^4)≠0:=(Apos P (rpos P H u)).ne'
  have J0(u:ℝ):sqrt (4*z P s^3+6*z P s^2*s^2*u^2+4*z P s*s^4*u^4+s^6*u^6)≠0:=(Jpos P H u).ne'
  have D(u:ℝ):sqrt ((z P s+s^2*u^2)^4-P.H^4)*
     sqrt (4*z P s^3+6*z P s^2*s^2*u^2+4*z P s*s^4*u^4+s^6*u^6)≠0:=mul_ne_zero (A0 u) (J0 u)
  fun_prop (disch:=first | exact D | exact A0 | exact J0)

theorem actual_branches{s:ℝ}(H:branchValid P s)(u:ℝ):
    HasDerivAt (branch P s) (dx P s u) u ∧ HasDerivAt (r P s) (dr s u) u:=by
  have C:=branch_slope_cont P H
  refine ⟨?_,?_⟩
  · exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable 0 u) C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt
  · unfold r
    apply (((hasDerivAt_pow 2 u).const_mul (s^2)).const_add (z P s)).congr_deriv
    unfold dr
    norm_num
    <;>ring

theorem even_dx(s u:ℝ):dx P s (-u)=dx P s u:=by
  unfold dx xNorm r J G
  rw [show (-u)^2=u^2 by ring,show (-u)^4=u^4 by ring,show (-u)^6=u^6 by ring]

theorem opposite_endpoint{s:ℝ}(H:branchValid P s):branch P s (-1)= -branch P s 1:=by
  unfold branch
  have E:=intervalIntegral.integral_comp_neg (f:=dx P s) (a:=0) (b:=(1:ℝ))
  simp only [neg_zero] at E
  rw [intervalIntegral.integral_symm,←E]
  simp_rw [even_dx]

theorem actual_speed_branch{s:ℝ}(S:0<s)(H:branchValid P s)(u:ℝ):
    speed P (r P s u) (dx P s u) (dr s u)=2*s*A P (r P s u)/J P s u:=by
  have Z:=Apos P H
  have Ap:=Apos P (rpos P H u)
  have Jp:=Jpos P H u
  have Js:J P s u^2=G P s u:=sq_sqrt (Gpos P H u).le
  have Az:A P (z P s)^2=(z P s)^4-P.H^4:=sq_sqrt (by exact sub_nonneg.mpr (pow_lt_pow_left₀ H P.Hp.le (by decide:4≠0)).le)
  have Ar:A P (r P s u)^2=(r P s u)^4-P.H^4:=sq_sqrt (by exact sub_nonneg.mpr (pow_lt_pow_left₀ (rpos P H u) P.Hp.le (by decide:4≠0)).le)
  rw [actual_speed P (rpos P H u)]
  apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  unfold opt dx xNorm dr
  field_simp [Ap.ne',Jp.ne',P.Lp.ne']
  ring_nf
  rw [Js,Az,Ar]
  linear_combination -(exact_neck P s u)

/-- Actual conserved x translation first integral of the induced
Nambu--Goto length (per F-string tension). It is valid at the
smooth neck as well as on either open radial branch. -/
theorem momentum_read{s:ℝ}(S:0<s)(H:branchValid P s)(u:ℝ):
    opt P (r P s u)^2*dx P s u/speed P (r P s u) (dx P s u) (dr s u)=opt P (z P s):=by
  rw [actual_speed_branch P S H]
  unfold opt dx xNorm
  field_simp [S.ne',(Apos P (rpos P H u)).ne',(Jpos P H u).ne',P.Lp.ne']
  <;>ring

def width(s:ℝ):ℝ:=branch P s 1-branch P s (-1)
def energy(s:ℝ):ℝ:=
  P.T*((∫u in (0:ℝ)..1,speed P (r P s u) (dx P s u) (dr s u))+
    (∫u in (0:ℝ)..1,speed P (r P s u) (-dx P s u) (dr s u)))
def widthBar(s:ℝ):ℝ:=2*(∫u in (0:ℝ)..1,xNorm P s u)
def energyBar(s:ℝ):ℝ:=4*P.T*(∫u in (0:ℝ)..1,A P (r P s u)/J P s u)

theorem endpoint_width{s:ℝ}(H:branchValid P s):width P s=s*widthBar P s:=by
  unfold width widthBar
  rw [opposite_endpoint P H]
  unfold branch dx
  rw [intervalIntegral.integral_const_mul]
  ring

theorem endpoint_energy{s:ℝ}(S:0<s)(H:branchValid P s):energy P s=s*energyBar P s:=by
  have sym(u:ℝ):speed P (r P s u) (-dx P s u) (dr s u)=speed P (r P s u) (dx P s u) (dr s u):=by
    rw [actual_speed P (rpos P H u),actual_speed P (rpos P H u),neg_sq]
  unfold energy energyBar
  simp_rw [sym,actual_speed_branch P S H]
  simp_rw [show ∀u:ℝ,2*s*A P (r P s u)/J P s u=(2*s)*(A P (r P s u)/J P s u) by intro u;ring]
  rw [intervalIntegral.integral_const_mul]
  ring

#print axioms actual_branches
#print axioms actual_speed_branch
#print axioms momentum_read
#print axioms endpoint_width
#print axioms endpoint_energy
end AdS5CFT4.Moduli.ThermalSchwinger
