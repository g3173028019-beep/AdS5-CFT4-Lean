import AdS5CFT4.Moduli.SphereSTUEVHThermo
/-! The time pullback also mixes the two charged Cartan generators.
The IR excitation is the physical UV energy subtraction relative
to the critical state in that corotating frame. The leading BTZ
mass follows from actual charges sqrt(q_i(q_i+m)), NOT metric q_i.
The 5d energy and physical charge formula for this STU branch are
given inputs from CEJM, and the 3d ADM normalization is the standard
BTZ input, including the actual pinching period. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUEVH
open Real Filter Set
open scoped Topology
variable (P:Params)

def κ(G5:ℝ):ℝ:=Real.pi/(4*G5)
def aq(e:ℝ):ℝ:=A P.q (mass P e)
def ap(e:ℝ):ℝ:=A P.p (mass P e)
def excitationUV(G5 e:ℝ):ℝ:=κ G5*(3/2*mass P e+P.q+P.p)
def chargeUVq(G5 e:ℝ):ℝ:=κ G5*aq P e
def chargeUVp(G5 e:ℝ):ℝ:=κ G5*ap P e
def rotatingGap(G5 e:ℝ):ℝ:=
  excitationUV P G5 e-excitationUV P G5 0-
  aq P 0/P.q*(chargeUVq P G5 e-chargeUVq P G5 0)-
  ap P 0/P.p*(chargeUVp P G5 e-chargeUVp P G5 0)
def btzMass(G3 e:ℝ):ℝ:=e*Rcoord P P.h^2/(8*G3*ellSq P)
def gapFactor(e:ℝ):ℝ:=3/2-aq P 0/(aq P e+aq P 0)-ap P 0/(ap P e+ap P 0)

theorem mass_pos(e:ℝ):0<mass P e:=by unfold mass crit;positivity [P.qpos,P.ppos,P.Lpos,cpos P]
theorem aq_pos(e:ℝ):0<aq P e:=by unfold aq A;positivity [P.qpos,mass_pos P e]
theorem ap_pos(e:ℝ):0<ap P e:=by unfold ap A;positivity [P.ppos,mass_pos P e]

theorem charge_difference{q:ℝ}(Qp:0<q)(e:ℝ):
    A q (mass P e)-A q (mass P 0)=q*(mass P e-mass P 0)/(A q (mass P e)+A q (mass P 0)):=by
  have S:∀z,0<A q (mass P z):=by intro z;unfold A;positivity [mass_pos P z]
  have T:∀z,A q (mass P z)^2=q*(mass P z+q):=by intro z;unfold A;rw [sq_sqrt (by positivity [mass_pos P z])]
  field_simp [(add_pos (S e) (S 0)).ne']
  nlinarith only [T e,T 0]

theorem true_gap_exact(G5 e:ℝ):
    rotatingGap P G5 e=κ G5*(mass P e-mass P 0)*gapFactor P e:=by
  have E:=charge_difference P P.qpos e
  have F:=charge_difference P P.ppos e
  unfold rotatingGap excitationUV chargeUVq chargeUVp gapFactor
  simp only [←mul_sub]
  unfold aq ap
  rw [E,F]
  field_simp [P.qpos.ne',P.ppos.ne',(add_pos (aq_pos P e) (aq_pos P 0)).ne',
    (add_pos (ap_pos P e) (ap_pos P 0)).ne']
  <;>ring

theorem physical_gap_limit(G5:ℝ):
    Tendsto (fun e=>rotatingGap P G5 e/e^2) (𝓝[>] (0:ℝ))
      (𝓝 (κ G5*P.h^2*c P/2)):=by
  have C:ContinuousAt (fun e=>κ G5*P.h^2*(c P+(e*P.h)^2/P.L^2)*gapFactor P e) 0:=by
    have U:0<aq P 0+aq P 0:=add_pos (aq_pos P 0) (aq_pos P 0)
    have V:0<ap P 0+ap P 0:=add_pos (ap_pos P 0) (ap_pos P 0)
    unfold gapFactor
    have aqc:Continuous (aq P):=by unfold aq A mass;fun_prop
    have apc:Continuous (ap P):=by unfold ap A mass;fun_prop
    fun_prop (disch:=first | exact U.ne' | exact V.ne')
  have f0:gapFactor P 0=1/2:=by
    unfold gapFactor
    field_simp [(aq_pos P 0).ne',(ap_pos P 0).ne',(add_pos (aq_pos P 0) (aq_pos P 0)).ne',(add_pos (ap_pos P 0) (ap_pos P 0)).ne']
    <;>ring
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have E:κ G5*P.h^2*(c P+((0:ℝ)*P.h)^2/P.L^2)*gapFactor P 0=κ G5*P.h^2*c P/2:=by rw [f0];ring
  rw [E] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e E
  change 0<e at E
  rw [true_gap_exact P G5]
  unfold mass
  field_simp [ne_of_gt E]
  <;>ring

theorem btz_mass_matches_coeff{G10 G5 G3:ℝ}(A0:0<G10)(B:0<G3)
    (red5:G10=Real.pi^3*P.L^5*G5)(red3:EHMatches P G10 G3)(e:ℝ):
    timeScale P*btzMass P G3 e=e*(κ G5*P.h^2*c P/2):=by
  have N:=(newton_iff P A0 B).mp red3
  have Gp:0<G5:=by
    by_contra! H
    have K:Real.pi^3*P.L^5>0:=by positivity [P.Lpos]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos K.le H,red5,A0]
  unfold btzMass timeScale Rcoord ellSq κ
  rw [N,red5,div_pow,sq_sqrt (Qpos P).le]
  field_simp [Gp.ne',P.Lpos.ne',(Qpos P).ne',(sqrt_pos.mpr (Qpos P)).ne',(cpos P).ne',pi_ne_zero]
  <;>ring_nf
  rw [sq_sqrt (Qpos P).le]
  ring

theorem actual_IR_mass_match{G10 G5 G3:ℝ}(A0:0<G10)(B:0<G3)
    (red5:G10=Real.pi^3*P.L^5*G5)(red3:EHMatches P G10 G3):
    Tendsto (fun e=>(rotatingGap P G5 e/(e*timeScale P)-btzMass P G3 e)/e)
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have tp:0<timeScale P:=by unfold timeScale;positivity [Qpos P,P.Lpos]
  have T:=(physical_gap_limit P G5).div_const (timeScale P)
  have S:=T.sub_const (κ G5*P.h^2*c P/2/timeScale P)
  simp only [sub_self] at S
  apply S.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e E
  change 0<e at E
  have M:btzMass P G3 e=e*(κ G5*P.h^2*c P/2)/timeScale P:=
    (eq_div_iff tp.ne').mpr (by rw [mul_comm];exact btz_mass_matches_coeff P A0 B red5 red3 e)
  rw [M]
  field_simp [ne_of_gt E,tp.ne'] <;>ring

#print axioms true_gap_exact
#print axioms physical_gap_limit
#print axioms actual_IR_mass_match
end AdS5CFT4.Moduli.SphereSTUEVH
