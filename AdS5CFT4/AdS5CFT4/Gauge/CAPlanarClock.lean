import AdS5CFT4.Gauge.CAPlanarGeometry
import Mathlib.Analysis.Calculus.MeanValue
/-! Exact interior tortoise of the actual planar D3 lapse.
The WDW late branch has tδ/2+r_*(m)-r_*(0)=0.
Time label is t_L+t_R and equal-time cuts have t_L=t_R=t/2. -/
noncomputable section
namespace AdS5CFT4.Gauge.CAPlanar
open Real Set Filter
open scoped Topology

def tort (L H r:ℝ):ℝ:=L^2/(4*H)*(log (H-r)-log (H+r)+2*arctan (r/H))
def clock (L H r:ℝ):ℝ:= -2*tort L H r

theorem tort_zero (L H:ℝ):tort L H 0=0:=by simp [tort]
theorem actual_tortoise {L H r:ℝ}(Lp:0<L)(Hp:0<H)(rp:0<r)(hr:r<H):
    HasDerivAt (tort L H) (1/F L H r) r:=by
  have A:=((hasDerivAt_id' r).const_sub H).log (sub_pos.mpr hr).ne'
  have B:=((hasDerivAt_id' r).const_add H).log (by positivity:H+r≠0)
  have C:=((hasDerivAt_arctan (r/H)).comp r ((hasDerivAt_id' r).div_const H)).const_mul 2
  apply (((A.sub B).add C).const_mul (L^2/(4*H))).congr_deriv
  simp only [F,AdS5CFT4.Moduli.Black.lapse]
  field_simp [Lp.ne',Hp.ne',rp.ne',show H-r≠0 by linarith,show H+r≠0 by positivity,
    show H^2+r^2≠0 by positivity,show r^4-H^4≠0 by nlinarith [pow_lt_pow_left₀ hr rp.le (by decide:4≠0)]]
  <;>ring

theorem tort_cont (L:ℝ){H r:ℝ}(Hp:0<H)(h:r∈Ico 0 H):
    ContinuousAt (tort L H) r:=by
  unfold tort
  have A:ContinuousAt (fun s:ℝ=>log (H-s)) r:= (continuousAt_id.const_sub H).log (sub_pos.mpr h.2).ne'
  have B:= (continuousAt_id.const_add H).log ((add_pos_of_pos_of_nonneg Hp h.1).ne')
  have C:ContinuousAt (fun s:ℝ=>2*arctan (s/H)) r:=
    (continuous_arctan.continuousAt.comp ((continuousAt_id (x:=r)).div_const H)).const_mul 2
  exact ((A.sub B).add C).const_mul _

theorem clock_jet {L H r:ℝ}(Lp:0<L)(Hp:0<H)(rp:0<r)(hr:r<H):
    HasDerivAt (clock L H) (-2/F L H r) r:=by
  exact (((actual_tortoise Lp Hp rp hr).const_mul (-2))).congr_deriv (by ring)

theorem clock_monotone {L H:ℝ}(Lp:0<L)(Hp:0<H):StrictMonoOn (clock L H) (Ioo 0 H):=by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun r h=>(clock_jet Lp Hp h.1 h.2).continuousAt.continuousWithinAt)
  intro r h
  rw [interior_Ioo] at h
  rw [(clock_jet Lp Hp h.1 h.2).deriv]
  exact div_pos_of_neg_of_neg (by norm_num) (f_inside Lp h.1 h.2)

theorem actual_joint_speed {L H r t:ℝ}(Lp:0<L)(Hp:0<H)(rp:0<r)(hr:r<H)
    {M:ℝ→ℝ}{v:ℝ}(h:HasDerivAt M v t)(M0:M t=r)
    (eq:(fun s=>clock L H (M s))=ᶠ[𝓝 t] id): v= -F L H r/2:=by
  have C:= (clock_jet Lp Hp rp hr)
  rw [←M0] at C
  have E:deriv (fun s=>clock L H (M s)) t=1:=by rw [eq.deriv_eq,(hasDerivAt_id t).deriv]
  change deriv (clock L H ∘ M) t=1 at E
  rw [(C.comp t h).deriv,M0] at E
  field_simp [(f_inside Lp rp hr).ne] at E
  linarith

theorem chosen_branch_late {L H:ℝ}(Lp:0<L)(Hp:0<H){m:ℝ→ℝ}
    (inter:∀ᶠ t in atTop,m t∈Ioo 0 H)
    (eq:∀ᶠ t in atTop,clock L H (m t)=t):
    Tendsto m atTop (𝓝[<] H):=by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · apply tendsto_order.2
    constructor
    · intro a ha
      let b:=max a (H/2)
      have bh:b∈Ioo 0 H:=⟨lt_of_lt_of_le (by positivity:H/2>0) (le_max_right _ _),
        max_lt ha (by linarith)⟩
      filter_upwards [inter,eq,eventually_gt_atTop (clock L H b)] with t mt te gt
      have bm:b<m t:=by
        by_contra! h
        have D:clock L H (m t)≤clock L H b:=(clock_monotone Lp Hp).monotoneOn mt bh h
        rw [te] at D; linarith
      exact (le_max_left _ _).trans_lt bm
    · intro a ha
      filter_upwards [inter] with t mt
      exact mt.2.trans ha
  · exact inter.mono fun t ht=>ht.2

#print axioms actual_tortoise
#print axioms actual_joint_speed
#print axioms chosen_branch_late
end AdS5CFT4.Gauge.CAPlanar
