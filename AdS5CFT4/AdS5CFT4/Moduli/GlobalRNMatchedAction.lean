import AdS5CFT4.Moduli.GlobalRNAction
/-! Grand-canonical comparison to true thermal AdS at matched finite
cutoff circumference and electric holonomy. Relative counterterms
cancel for the identical induced cylinder and tangential gauge data.
Taking the exact matched cutoff limit independently recovers βΩ. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN
open Real Filter Set
open scoped Topology

def chargedRedshift(L H a c:ℝ):ℝ:=sqrt (lapse L (mass L H a) a c/Global.F L 0 c)
def refBeta(L H a β c:ℝ):ℝ:=β*chargedRedshift L H a c
def refPotential(L H a c:ℝ):ℝ:=Charge.phi H a c/chargedRedshift L H a c

theorem exact_matched_circumference {L H a c:ℝ}(Lp:0<L)(Hp:0<H)(hc:H<c)
    (h:0≤horizonBracket L H a)(β:ℝ):
    refBeta L H a β c*sqrt (Global.F L 0 c)=β*sqrt (lapse L (mass L H a) a c):=by
  have fp:=exterior_positive Lp Hp hc h
  have F0:=Global.thermal_pos L (Hp.trans hc)
  unfold refBeta chargedRedshift
  rw [sqrt_div fp.le]
  field_simp [(sqrt_pos.mpr F0).ne'] <;>ring

theorem exact_matched_holonomy {L H a c:ℝ}(Lp:0<L)(Hp:0<H)(hc:H<c)
    (h:0≤horizonBracket L H a)(β:ℝ):
    refBeta L H a β c*refPotential L H a c=β*Charge.phi H a c:=by
  have fp:=exterior_positive Lp Hp hc h
  have F0:=Global.thermal_pos L (Hp.trans hc)
  have p:0<chargedRedshift L H a c:=sqrt_pos.mpr (div_pos fp F0)
  unfold refBeta refPotential
  field_simp [p.ne'] <;>ring

/-- Standard common local gravitational counterterm from actual
boundary cylinder scalar R=6/c². The real intrinsic field strength
of both constant-time-boundary electric potentials vanishes. -/
def localCT(L G β c f:ℝ):ℝ:=
    β*(2*Real.pi^2)/(8*Real.pi*G)*sqrt f*c^3*(3/L+L/4*(6/c^2))

theorem identical_counterterms {L G H a c:ℝ}(Lp:0<L)(Hp:0<H)(hc:H<c)
    (h:0≤horizonBracket L H a)(β:ℝ):
    localCT L G (refBeta L H a β c) c (Global.F L 0 c)=
      localCT L G β c (lapse L (mass L H a) a c):=by
  unfold localCT
  have E:=exact_matched_circumference Lp Hp hc h β
  linear_combination ((2*Real.pi^2)/(8*Real.pi*G)*c^3*(3/L+L/4*(6/c^2)))*E

theorem cutoff_rationalization {L H a c:ℝ}(Lp:0<L)(Hp:0<H)(hc:H<c)
    (h:0≤horizonBracket L H a):
    c^2*Global.F L 0 c*(1-chargedRedshift L H a c)=
      (mass L H a-qSq a/c^2)/(1+chargedRedshift L H a c):=by
  have rp:=Hp.trans hc
  have fp:=exterior_positive Lp Hp hc h
  have F0:=Global.thermal_pos L rp
  let w:=chargedRedshift L H a c
  have wp:0<w:=sqrt_pos.mpr (div_pos fp F0)
  have W:w^2=lapse L (mass L H a) a c/Global.F L 0 c:=sq_sqrt (div_pos fp F0).le
  have e:c^2*Global.F L 0 c*(1-w^2)=mass L H a-qSq a/c^2:=by
    rw [W]
    unfold lapse Charge.blackF Global.F qSq
    field_simp [rp.ne',Lp.ne',show Global.F L 0 c≠0 from F0.ne'] <;>ring
  change c^2*Global.F L 0 c*(1-w)=(mass L H a-qSq a/c^2)/(1+w)
  apply (eq_div_iff (add_pos zero_lt_one wp).ne').mpr
  linear_combination e

def actionDifference(L G H a β c:ℝ):ℝ:=
    originalEuclideanAction L G β H a c-
    Global.EUaction L G (refBeta L H a β c) 0 0 c (Global.euclideanScalar L 0)

theorem actual_relative_cutoff {L G H a c:ℝ}(Lp:0<L)(Gp:0<G)(Hp:0<H)(hc:H<c)
    (h:0≤horizonBracket L H a)(β:ℝ):
    actionDifference L G H a β c=β*(2*Real.pi^2)/(8*Real.pi*G)*
      (2*mass L H a-H^4/L^2-qSq a/H^2-3*(mass L H a-qSq a/c^2)/(1+chargedRedshift L H a c)):=by
  have rp:=Hp.trans hc
  have th:=fun (u:ℝ)(up:0<u)=>Global.thermal_pos L up
  unfold actionDifference
  rw [exact_finite_euclidean Lp Gp Hp hc h,
      Global.finite_EU_action Lp Gp le_rfl rp th _ (fun u up=>Global.Euclidean_scalar_on_shell Lp up (th u up))]
  have E:=cutoff_rationalization Lp Hp hc h
  rw [mul_div_assoc 3 (mass L H a-qSq a/c^2),←E]
  unfold refBeta Global.F Global.FD
  field_simp [Lp.ne',Gp.ne',rp.ne',pi_ne_zero] <;>ring

private def reversed(L H a t:ℝ):ℝ:=
    sqrt (1-(mass L H a-qSq a*t^2)*t^4/(t^2+1/L^2))

theorem charged_redshift_limit {L:ℝ}(Lp:0<L)(H a:ℝ):
    Tendsto (chargedRedshift L H a) atTop (𝓝 1):=by
  have C:ContinuousAt (reversed L H a) 0:=by
    unfold reversed
    fun_prop (disch:=positivity)
  have z:reversed L H a 0=1:=by simp [reversed]
  have Lim: Tendsto (fun r=>reversed L H a r⁻¹) atTop (𝓝 1):=by
    change Tendsto (reversed L H a ∘ fun r:ℝ=>r⁻¹) atTop (𝓝 1)
    simpa [z] using C.tendsto.comp (tendsto_inv_atTop_zero:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0))
  apply Lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  unfold reversed chargedRedshift
  congr 1
  have F:=Global.thermal_pos L rp
  unfold Global.F lapse Charge.blackF qSq at *
  field_simp [rp.ne',Lp.ne',F.ne',show r⁻¹^2+1/L^2≠0 by positivity] <;>ring

theorem actual_grand_action_limit {L G H a:ℝ}(Lp:0<L)(Gp:0<G)(Hp:0<H)
    (h:0≤horizonBracket L H a)(β:ℝ):
    Tendsto (actionDifference L G H a β) atTop (𝓝 (β*grandFree L G H a)):=by
  have R:=charged_redshift_limit Lp H a
  have q:Tendsto (fun r:ℝ=>qSq a/r^2) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,inv_pow] using ((tendsto_inv_atTop_zero:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0)).pow 2).const_mul (qSq a)
  have S:=(q.const_sub (mass L H a)).div (R.const_add 1) (by norm_num)
  have J:=((S.const_mul 3).const_sub (2*mass L H a-H^4/L^2-qSq a/H^2)).const_mul (β*(2*Real.pi^2)/(8*Real.pi*G))
  have E:β*(2*Real.pi^2)/(8*Real.pi*G)*(2*mass L H a-H^4/L^2-qSq a/H^2-3*((mass L H a-0)/(1+1)))=
      β*grandFree L G H a:=by
    rw [grand_free_actual Lp Gp Hp]
    unfold mass qSq
    field_simp [Gp.ne',Lp.ne',Hp.ne',pi_ne_zero] <;>ring
  rw [E] at J
  apply J.congr'
  filter_upwards [eventually_gt_atTop H] with c hc
  simpa only [Pi.div_apply,mul_div_assoc] using (actual_relative_cutoff Lp Gp Hp hc h β).symm

#print axioms exact_matched_circumference
#print axioms exact_matched_holonomy
#print axioms identical_counterterms
#print axioms actual_grand_action_limit
end AdS5CFT4.Moduli.Global.RN
