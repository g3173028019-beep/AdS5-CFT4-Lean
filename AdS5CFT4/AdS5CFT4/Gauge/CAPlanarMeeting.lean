import AdS5CFT4.Gauge.CAPlanarClock
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity
/-! Actual interior clock diverges at the Killing horizon;
its strictly increasing positive branch reaches every positive
elapsed time. No guessed meeting-radius trajectory. -/
noncomputable section
namespace AdS5CFT4.Gauge.CAPlanar
open Real Filter Set
open scoped Topology

theorem clock_horizon {L H:ℝ}(Lp:0<L)(Hp:0<H):
    Tendsto (clock L H) (𝓝[<] H) atTop:=by
  have B:Tendsto (fun r:ℝ=>H-r) (𝓝[<] H) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have C:Continuous (fun r:ℝ=>H-r):=continuous_const.sub continuous_id
      simpa using C.continuousAt (x:=H).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr:r<H)
      exact sub_pos.mpr hr
  have J:=tendsto_log_nhdsGT_zero.comp B
  have A:ContinuousAt (fun r:ℝ=>L^2/(2*H)*log (H+r)-L^2/H*arctan (r/H)) H:=by
    have C:ContinuousAt (fun r:ℝ=>log (H+r)) H:=
      (continuousAt_id.const_add H).log (by change H+H≠0;positivity)
    have D:ContinuousAt (fun r:ℝ=>arctan (r/H)) H:=
      continuous_arctan.continuousAt.comp ((continuousAt_id (x:=H)).div_const H)
    exact (C.const_mul (L^2/(2*H))).sub (D.const_mul (L^2/H))
  have Z:=(J.const_mul_atBot_of_neg (show -(L^2/(2*H))<0 by exact neg_neg_of_pos (by positivity))).atTop_add
    (A.tendsto.mono_left (show 𝓝[<] H≤𝓝 H from nhdsWithin_le_nhds))
  apply Z.congr
  intro r
  unfold clock tort
  simp only [Function.comp_apply]
  ring

theorem unique_meeting {L H t:ℝ}(Lp:0<L)(Hp:0<H)(tp:0<t):
    ∃!m:ℝ,m∈Ioo 0 H ∧ clock L H m=t:=by
  have E:∀ᶠ r in 𝓝[<] H,t<clock L H r:=(clock_horizon Lp Hp).eventually_gt_atTop t
  have F:∀ᶠ r in 𝓝[<] H,r>0∧r<H:=by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds Hp)] with r rh rp
    exact ⟨rp,rh⟩
  obtain ⟨b,hb,bp,bh⟩:∃r:ℝ,t<clock L H r ∧ 0<r∧r<H:=(E.and F).exists
  have C:ContinuousOn (clock L H) (Icc 0 b):=by
    intro r hr
    exact ((tort_cont L Hp ⟨hr.1,hr.2.trans_lt bh⟩).const_mul (-2)).continuousWithinAt
  have Z:clock L H 0=0:=by simp [clock,tort_zero]
  obtain ⟨m,hm,me⟩:=intermediate_value_Icc bp.le C (show t∈Icc (clock L H 0) (clock L H b) from ⟨by simpa [Z] using tp.le,hb.le⟩)
  have mp:0<m:=by
    rcases hm.1.eq_or_lt with h|h
    · rw [←h,Z] at me; linarith
    · exact h
  have mh:m<H:=hm.2.trans_lt bh
  refine ⟨m,⟨⟨mp,mh⟩,me⟩,?_⟩
  intro x hx
  exact (clock_monotone Lp Hp).injOn hx.1 ⟨mp,mh⟩ (hx.2.trans me.symm)

theorem clock_pos {L H r:ℝ}(Lp:0<L)(Hp:0<H)(h:r∈Ioo 0 H):0<clock L H r:=by
  have C:StrictMonoOn (clock L H) (Ico 0 H):=by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (fun x hx=>((tort_cont L Hp hx).const_mul (-2)).continuousWithinAt)
    intro x hx
    rw [interior_Ico] at hx
    change 0<deriv (clock L H) x
    rw [(clock_jet Lp Hp hx.1 hx.2).deriv]
    exact div_pos_of_neg_of_neg (by norm_num) (f_inside Lp hx.1 hx.2)
  have E:=C (show (0:ℝ)∈Ico 0 H from ⟨le_rfl,Hp⟩) ⟨h.1.le,h.2⟩ h.1
  simpa [clock,tort_zero] using E

def meeting {L H:ℝ}(Lp:0<L)(Hp:0<H)(t:ℝ):ℝ:=
  if h:0<t then Classical.choose (ExistsUnique.exists (unique_meeting Lp Hp h)) else 0

theorem meeting_spec {L H t:ℝ}(Lp:0<L)(Hp:0<H)(tp:0<t):
    meeting Lp Hp t∈Ioo 0 H ∧ clock L H (meeting Lp Hp t)=t:=by
  unfold meeting
  rw [dif_pos tp]
  exact Classical.choose_spec (ExistsUnique.exists (unique_meeting Lp Hp tp))

theorem meeting_inverse_clock {L H r:ℝ}(Lp:0<L)(Hp:0<H)(hr:r∈Ioo 0 H):
    meeting Lp Hp (clock L H r)=r:=by
  have S:=meeting_spec Lp Hp (clock_pos Lp Hp hr)
  exact (clock_monotone Lp Hp).injOn S.1 hr S.2

theorem meeting_strict {L H:ℝ}(Lp:0<L)(Hp:0<H):
    StrictMonoOn (meeting Lp Hp) (Ioi 0):=by
  intro a ha b hb ab
  have x:=meeting_spec Lp Hp ha
  have y:=meeting_spec Lp Hp hb
  apply ((clock_monotone Lp Hp).lt_iff_lt x.1 y.1).mp
  simpa only [x.2,y.2] using ab

theorem meeting_image {L H:ℝ}(Lp:0<L)(Hp:0<H):
    meeting Lp Hp '' Ioi 0=Ioo 0 H:=by
  ext r
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact (meeting_spec Lp Hp ht).1
  · intro hr
    exact ⟨clock L H r,clock_pos Lp Hp hr,meeting_inverse_clock Lp Hp hr⟩

theorem actual_meeting_jet {L H t:ℝ}(Lp:0<L)(Hp:0<H)(tp:0<t):
    HasDerivAt (meeting Lp Hp) (-F L H (meeting Lp Hp t)/2) t:=by
  have s:=meeting_spec Lp Hp tp
  have C:ContinuousAt (meeting Lp Hp) t:=
    (meeting_strict Lp Hp).continuousAt_of_image_mem_nhds (Ioi_mem_nhds tp)
      (by rw [meeting_image Lp Hp];exact isOpen_Ioo.mem_nhds s.1)
  have D:=HasDerivAt.of_local_left_inverse C (clock_jet Lp Hp s.1.1 s.1.2)
    (div_ne_zero (by norm_num) (f_inside Lp s.1.1 s.1.2).ne)
    (by filter_upwards [Ioi_mem_nhds tp] with y hy;exact (meeting_spec Lp Hp hy).2)
  apply D.congr_deriv
  field_simp [(f_inside Lp s.1.1 s.1.2).ne]

#print axioms clock_horizon
#print axioms unique_meeting
#print axioms actual_meeting_jet
end AdS5CFT4.Gauge.CAPlanar
