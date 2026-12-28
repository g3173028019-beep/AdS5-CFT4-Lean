import AdS5CFT4.Gauge.MagneticWallShooting
/-! # Both asymptotic ends of the *same* shooting solution
The UV limit follows from a differential floor, the IR limit from
monotonicity plus an exclusion of uniformly subcritical magnetic flux.
An assumed domain wall connecting the endpoints is not an input. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticWall.Flow
open Real Set Filter
open scoped Topology
theorem vUV {x:E} (h:x∈box) (lt:x.1<12):Tendsto (v x) atTop (𝓝 1):=by
  apply tendsto_order.2;constructor
  · intro b hb;have M0:=mass_UV h lt
    obtain ⟨a,ha,ma⟩:=((eventually_ge_atTop (0:ℝ)).and (M0.eventually (Iio_mem_nhds (show 0<3*(1-b) by linarith)))).exists
    let c:=1-m x a/6
    have cb:b<c:=by dsimp [c];change m x a<3*(1-b) at ma;linarith
    have G:Tendsto (fun t:ℝ=>exp (-2*(t-a))*(v x a-c)+c) atTop (𝓝 c):=by
      simpa using ((decay_kernel (a:=a) (k:=-2) (by norm_num)).mul_const (v x a-c)).add_const c
    filter_upwards [eventually_ge_atTop a,G.eventually (Ioi_mem_nhds cb)] with t ht lo
    change b<exp (-2*(t-a))*(v x a-c)+c at lo
    have e:=compare_lower (y:=v x) (c:=c) (k:=-2) ht (fun s hs=>(real_jets h (ha.trans hs.1)).2)
      (by intro s hs;have d:=physical h (ha.trans hs.1)
          have q:=(face (m x s) (v x s) d.1.1 d.2.1 d.1.2 d.2.2).2.2.2
          change _≤vEq _ _ _ at q;dsimp [c];linarith [m_antitone (box_region h) hs.1])
    linarith
  · intro b hb;filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht;exact lt_of_le_of_lt (physical h ht).2.2 hb
theorem continuous_U:Continuous (fun x:E=>U x.1 x.2):=by unfold U rad;fun_prop
theorem upper_slopes {x:E} (h:x∈box) (lt:x.1<12):
    Tendsto (fun t=>U (m x t) (v x t)) atTop (𝓝 1):=by
  have q:=continuous_U.continuousAt.tendsto.comp ((mass_UV h lt).prodMk_nhds (vUV h lt))
  change Tendsto (fun t=>U (m x t) (v x t)) atTop (𝓝 (U 0 1)) at q;rw [show U 0 1=1 by norm_num [U,rad]] at q;exact q

theorem mIR {x:E} (h:x∈box) (half:x.1=6) (all:∀t,flow.atTime x t∈wedgeSet):
    Tendsto (m x) atBot (𝓝 12):=by
  have mh:m x 0=6:=by change (flow.atTime x 0).1=_;rw [flow.start x (box_region h),half]
  apply tendsto_order.2;constructor
  · intro b hb
    have exist:∃t:ℝ,b<m x t:=by
      by_contra! every
      let δ:=(12-b)/18*(1-exp (-6))
      have dpos:0<δ:=mul_pos (by linarith) (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num)))
      have low (s:ℝ):δ≤v x s:=by
        let a:=s-1;let y:=flow.atTime x a;have yh:y∈box:=(all a).1
        have tr:flow.atTime y 1=flow.atTime x s:=by rw [translates (box_region h) a (box_region yh),show a+1=s by dsimp [a];ring]
        have q:=slope_floor yh (a:=0) (b:=1) le_rfl (by norm_num)
        have y0:m y 0=m x a:=congrArg Prod.fst (flow.start y (box_region yh))
        have y1:v y 1=v x s:=congrArg Prod.snd tr
        rw [y0,y1] at q;norm_num only [sub_zero,mul_one] at q
        exact le_trans (mul_le_mul_of_nonneg_right (by linarith [every a]) (sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num)))) q
      have bound (T:ℝ) (p:0≤T):6≤exp (-4*δ*T)*12:=by
        let y:=flow.atTime x (-T);have yh:y∈box:=(all _).1
        have tr (s:ℝ):flow.atTime y s=flow.atTime x (-T+s):=translates (box_region h) _ (box_region yh) s
        have q:=mass_decay yh (a:=0) (b:=T) le_rfl p (fun s _=>by change δ≤(flow.atTime y s).2;rw [tr];exact low _)
        have et:m y T=m x 0:=by change (flow.atTime y T).1=_;rw [tr,neg_add_cancel];rfl
        have ey:m y 0≤12:=(physical yh le_rfl).2.1
        rw [et,mh,sub_zero] at q
        exact q.trans (mul_le_mul_of_nonneg_left ey (exp_pos _).le)
      have tend:Tendsto (fun T:ℝ=>exp (-4*δ*T)*12) atTop (𝓝 0):=by
        simpa using (decay_kernel (a:=0) (k:=-4*δ) (by linarith)).mul_const 12
      obtain ⟨T,p,z⟩:=((eventually_ge_atTop (0:ℝ)).and (tend.eventually (Iio_mem_nhds (by norm_num:(0:ℝ)<6)))).exists
      exact (not_lt_of_ge (bound T p)) z
    obtain ⟨t,ht⟩:=exist;filter_upwards [eventually_le_atBot t] with s ls;exact ht.trans_le (m_antitone (box_region h) ls)
  · intro a pa;exact Eventually.of_forall (fun t=>lt_of_le_of_lt (all t).1.2.1 pa)
theorem vIR {x:E} (h:x∈box) (half:x.1=6) (all:∀t,flow.atTime x t∈wedgeSet):
    Tendsto (v x) atBot (𝓝 0):=by
  apply squeeze_zero' (Eventually.of_forall (fun t=>(all t).1.1.2)) (Eventually.of_forall (fun t=>?h))
  case h => have q: v x t+m x t≤12:=(all t).2;exact (le_sub_iff_add_le).2 q
  simpa using (mIR h half all).const_sub 12
theorem lower_slopes {x:E} (h:x∈box) (half:x.1=6) (all:∀t,flow.atTime x t∈wedgeSet):
    Tendsto (fun t=>U (m x t) (v x t)) atBot (𝓝 (sqrt 3)):=by
  have q:=continuous_U.continuousAt.tendsto.comp ((mIR h half all).prodMk_nhds (vIR h half all))
  change Tendsto (fun t=>U (m x t) (v x t)) atBot (𝓝 (U 12 0)) at q;rw [show U 12 0=sqrt 3 by norm_num [U,rad]] at q;exact q
#print axioms vUV
#print axioms mIR
#print axioms lower_slopes
end AdS5CFT4.Gauge.MagneticWall.Flow
