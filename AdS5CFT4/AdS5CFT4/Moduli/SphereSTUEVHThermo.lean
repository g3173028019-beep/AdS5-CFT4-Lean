import AdS5CFT4.Moduli.SphereSTUEVHVolume
/-! Actual original horizon and the pinching BTZ entropy/temperature
with independently integrated Newton coefficient. Both quantities
vanish linearly in ε in original variables; rescaled time and the
pinching spatial period must not be confused. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUEVH
open Real Filter Set Matrix
open scoped Topology Matrix
variable (P:Params)

def originalArea(e:ℝ):ℝ:=2*Real.pi^2*(e*P.h)^3*sqrt (Hq P (e*P.h)*Hp P (e*P.h))
def originalEntropy(G5 e:ℝ):ℝ:=originalArea P e/(4*G5)
def btzEntropy(G3 e:ℝ):ℝ:=pinchedPeriod e*Rcoord P P.h/(4*G3)
def actualTemp(e:ℝ):ℝ:=deriv (f P e) (e*P.h)/(4*Real.pi*sqrt (Hq P (e*P.h)*Hp P (e*P.h)))
def btzTemp:ℝ:=Rcoord P P.h/(2*Real.pi*ellSq P)

theorem original_entropy_formula{e:ℝ}(E:0<e)(G5:ℝ):
    originalEntropy P G5 e=Real.pi^2*e*P.h*D P e P.h/(2*G5):=by
  unfold originalEntropy originalArea
  rw [sqrt_product P E P.hpos]
  field_simp [E.ne',P.hpos.ne']
  <;>ring

theorem f_original_rational(e:ℝ){r:ℝ}(R:0<r):
    f P e r=c P+r^2/P.L^2-(mass P e-crit P)/r^2:=by
  unfold f Hq Hp crit c
  field_simp [R.ne',P.Lpos.ne'] <;>ring

theorem original_f_jet(e:ℝ){r:ℝ}(R:0<r):
    HasDerivAt (f P e) (2*r/P.L^2+2*(mass P e-crit P)/r^3) r:=by
  have A:=(((hasDerivAt_pow 2 r).div_const (P.L^2)).const_add (c P))
  have B:=((hasDerivAt_pow 2 r).inv (pow_ne_zero _ R.ne')).const_mul (mass P e-crit P)
  have T:=A.sub B
  have C:HasDerivAt (fun z=>c P+z^2/P.L^2-(mass P e-crit P)/z^2)
     (2*r/P.L^2+2*(mass P e-crit P)/r^3) r:=by
    convert T using 1
    · funext z
      simp only [Pi.sub_apply,Pi.inv_apply,div_eq_mul_inv]
    · norm_num
      field_simp [R.ne'] <;>ring
  have E:f P e =ᶠ[𝓝 r] (fun z=>c P+z^2/P.L^2-(mass P e-crit P)/z^2):=by
    filter_upwards [Ioi_mem_nhds R] with z Z
    exact f_original_rational P e Z
  exact C.congr_of_eventuallyEq E

theorem original_temp_formula{e:ℝ}(E:0<e):
    actualTemp P e=e*P.h*(c P+2*(e*P.h)^2/P.L^2)/(2*Real.pi*D P e P.h):=by
  unfold actualTemp
  rw [(original_f_jet P e (mul_pos E P.hpos)).deriv,sqrt_product P E P.hpos]
  unfold mass
  field_simp [P.Lpos.ne',E.ne',P.hpos.ne',pi_ne_zero,(Dpos P e P.h).ne']
  <;>ring

theorem entropy_scaled_limit(G5:ℝ):
    Tendsto (fun e=>originalEntropy P G5 e/e) (𝓝[>] (0:ℝ))
      (𝓝 (Real.pi^2*P.h*Q P/(2*G5))):=by
  have C:Continuous (fun e=>Real.pi^2*P.h*D P e P.h/(2*G5)):=by unfold D;fun_prop
  have T:=(C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  rw [Dzero] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e E
  rw [original_entropy_formula P E]
  field_simp [(show e≠0 from ne_of_gt E)] <;>ring

theorem temperature_scaled_limit:
    Tendsto (fun e=>actualTemp P e/e) (𝓝[>] (0:ℝ))
      (𝓝 (P.h*c P/(2*Real.pi*Q P))):=by
  have C:ContinuousAt (fun e=>P.h*(c P+2*(e*P.h)^2/P.L^2)/(2*Real.pi*D P e P.h)) 0:=by
    have C':Continuous (fun e=>D P e P.h):=by unfold D;fun_prop
    have D:2*Real.pi*D P 0 P.h≠0:=by positivity [Dpos P 0 P.h]
    fun_prop (disch:=first | exact D | exact (pow_ne_zero 2 P.Lpos.ne'))
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simp only [zero_mul,zero_pow (by decide:2≠0),mul_zero,zero_div,add_zero,Dzero] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e E
  change 0<e at E
  rw [original_temp_formula P E]
  field_simp [ne_of_gt E] <;>ring

theorem newton_area_match{G10 G5 G3:ℝ}(A:0<G10)(B:0<G3)
    (red5:G10=Real.pi^3*P.L^5*G5)(red3:EHMatches P G10 G3):
    ∀e:ℝ,btzEntropy P G3 e=e*(Real.pi^2*P.h*Q P/(2*G5)):=by
  have N:=(newton_iff P A B).mp red3
  intro e
  unfold btzEntropy pinchedPeriod Rcoord
  rw [N,red5]
  have Gp:0<G5:=by
    by_contra! H
    have K:Real.pi^3*P.L^5>0:=by positivity [P.Lpos]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos K.le H,red5,A]
  field_simp [Gp.ne',P.Lpos.ne',(Qpos P).ne',(sqrt_pos.mpr (Qpos P)).ne',pi_ne_zero]
  ring

theorem measured_temperature_time:
    btzTemp P*timeScale P=P.h*c P/(2*Real.pi*Q P):=by
  unfold btzTemp timeScale Rcoord ellSq
  field_simp [(Qpos P).ne',(sqrt_pos.mpr (Qpos P)).ne',P.Lpos.ne',(cpos P).ne',pi_ne_zero]
  <;>ring

theorem matched_entropy_temp{G10 G5 G3:ℝ}(A:0<G10)(B:0<G3)
    (red5:G10=Real.pi^3*P.L^5*G5)(red3:EHMatches P G10 G3):
    Tendsto (fun e=>(originalEntropy P G5 e-btzEntropy P G3 e)/e) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun e=>actualTemp P e/e-timeScale P*btzTemp P) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have S:=entropy_scaled_limit P G5
  have T:=temperature_scaled_limit P
  have C:=S.sub_const (Real.pi^2*P.h*Q P/(2*G5))
  have D:=T.sub_const (P.h*c P/(2*Real.pi*Q P))
  simp only [sub_self] at C D
  constructor
  · apply C.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e E
    change 0<e at E
    rw [newton_area_match P A B red5 red3]
    field_simp [ne_of_gt E] <;>ring
  · rw [mul_comm (timeScale P),measured_temperature_time P]
    exact D

#print axioms original_f_jet
#print axioms original_entropy_formula
#print axioms original_temp_formula
#print axioms newton_area_match
#print axioms matched_entropy_temp
end AdS5CFT4.Moduli.SphereSTUEVH
