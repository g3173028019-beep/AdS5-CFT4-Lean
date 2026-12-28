import AdS5CFT4.Gauge.VaidyaCutoffIntrinsic
import AdS5CFT4.Moduli.D3BoundaryFluid
/-! Actual time-dependent renormalized Brown–York tensor. Compare to
the *same* areal cutoff of the static D3 solution at mass m(t)=H⁴,
without assuming the dynamic tensor stationary. The ∂_v F term
cancels exactly in energy but leaves a real finite-cutoff spatial
pressure correction. The independently checked intrinsic curvature
vanishes for the cutoff and the spatial correction tends to zero at UV. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya
open Real Filter Set AdS5CFT4.Moduli.Black
open Ix Bx
open scoped Topology
def cutTrace (L:ℝ) (m:ℝ→ℝ) (t r:ℝ):ℝ:=
  sum4 (fun a=>cutK L m t r a a/cutoffMetric L m t r a a)
def cutoffStress (L G:ℝ) (m:ℝ→ℝ) (t r:ℝ) (a b:Bx):ℝ:=
  (r/L)^2*(-cutK L m t r a b+(cutTrace L m t r-3/L)*cutoffMetric L m t r a b)/(8*Real.pi*G)
theorem lapse_at_mass (L H r:ℝ) {m:ℝ→ℝ} {t:ℝ} (M:m t=H^4):
    f L (m t) r=lapse L H r ∧ fr L (m t) r=lapseD L H r:=by rw [M];exact ⟨rfl,rfl⟩
theorem cutK_compare {L H t r:ℝ} (hl:0<L) (hr:0<r) {m:ℝ→ℝ} {d:ℝ}
    (D:HasDerivAt m d t) (M:m t=H^4) (a b:Bx):
    cutK L m t r a b=Bcurv L H r a b+
      if a=.t ∧ b=.t then fv L d r/(2*Real.sqrt (f L (m t) r)) else 0:=by
  have A:=lapse_at_mass L H r M
  rw [cutK_actual,actual_connection (d:=fun _=>d) hl hr D,Bcurv_components hl hr]
  unfold connection
  rw [A.1,A.2]
  cases a <;>cases b <;>simp [injectB,coeff]
  all_goals try split_ifs
  all_goals ring
theorem cut_metric_compare {L H t r:ℝ} {m:ℝ→ℝ} (M:m t=H^4) (a b:Bx):
    cutoffMetric L m t r a b=inducedB L H r a b:=by
  unfold cutoffMetric dynamicMetric inducedB
  rw [(lapse_at_mass L H r M).1]
theorem cutTrace_compare {L H t r:ℝ} (hl:0<L) (hr:0<r) {m:ℝ→ℝ} {d:ℝ}
    (D:HasDerivAt m d t) (M:m t=H^4):
    cutTrace L m t r=Btrace L H r-fv L d r/(2*f L (m t) r*Real.sqrt (f L (m t) r)):=by
  unfold cutTrace Btrace
  simp_rw [cutK_compare hl hr D M,cut_metric_compare M]
  simp [sum4,inducedB_components,(lapse_at_mass L H r M).1]
  ring
theorem cutoff_stress_compare {L H G t r:ℝ} (hl:0<L) (hh:0<H) (hr:H<r) {m:ℝ→ℝ} {d:ℝ}
    (D:HasDerivAt m d t) (M:m t=H^4):
    cutoffStress L G m t r .t .t=stressB L H G r .t .t ∧
      ∀i:Fin 3,cutoffStress L G m t r (.y i) (.y i)=stressB L H G r (.y i) (.y i)-
        fv L d r*r^4/(16*Real.pi*G*L^4*f L (m t) r*Real.sqrt (f L (m t) r)):=by
  have rp:=hh.trans hr
  have A:=lapse_at_mass L H r M
  obtain ⟨h4,hf,hs,hd⟩:=black_cutoff_jet hl hh hr
  have p:0<f L (m t) r:=by rw [A.1,hf];positivity [wcut_pos hh hr]
  unfold cutoffStress stressB
  simp_rw [cutK_compare hl rp D M,cutTrace_compare hl rp D M,cut_metric_compare M,inducedB_components]
  simp only [ite_true,and_self]
  constructor
  · rw [←A.1]
    field_simp [p.ne',(sqrt_pos.mpr p).ne'] <;>ring
  · intro i
    simp only [ite_false,zero_add,reduceCtorEq,false_and]
    field_simp [hl.ne',p.ne',(sqrt_pos.mpr p).ne'] <;>ring
def pressureCorrection (L H G d r:ℝ):ℝ:=d/(16*Real.pi*G*L^3*r*(wcut H r)^3)
theorem actual_pressureCorrection {L H G t r:ℝ} (hl:0<L) (hh:0<H) (hg:0<G) (hr:H<r)
    {m:ℝ→ℝ} {d:ℝ} (M:m t=H^4):
    -(fv L d r*r^4/(16*Real.pi*G*L^4*f L (m t) r*Real.sqrt (f L (m t) r)))=pressureCorrection L H G d r:=by
  obtain ⟨h4,hf,hs,hd⟩:=black_cutoff_jet hl hh hr
  rw [(lapse_at_mass L H r M).1,hs,hf]
  unfold fv pressureCorrection
  field_simp [hl.ne',hg.ne',(hh.trans hr).ne',(wcut_pos hh hr).ne',Real.pi_ne_zero] <;>ring
theorem pressureCorrection_zero {L H G d:ℝ} (hl:0<L) (hg:0<G):
    Tendsto (pressureCorrection L H G d) atTop (𝓝 0):=by
  have hs:Tendsto (fun r:ℝ=>H/r) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have hw:Tendsto (wcut H) atTop (𝓝 1):=by
    change Tendsto (fun r:ℝ=>sqrt (1-(H/r)^4)) _ _
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (hs.pow 4)).sqrt
  have A:Tendsto (fun r:ℝ=>d/(16*Real.pi*G*L^3*(wcut H r)^3)) atTop (𝓝 (d/(16*Real.pi*G*L^3))) :=by
    simpa only [one_pow,mul_one,Pi.div_def] using (tendsto_const_nhds (x:=d)).div ((hw.pow 3).const_mul (16*Real.pi*G*L^3))
      (show 16*Real.pi*G*L^3*1^3≠0 by positivity [Real.pi_pos])
  have E:=A.div_atTop tendsto_id
  apply E.congr'
  apply Filter.Eventually.of_forall
  intro r
  unfold pressureCorrection
  simp only [id_eq]
  ring
theorem actual_stress_uv {L H G t:ℝ} (hl:0<L) (hh:0<H) (hg:0<G) {m:ℝ→ℝ} {d:ℝ}
    (D:HasDerivAt m d t) (M:m t=H^4):
    Tendsto (fun r=>cutoffStress L G m t r .t .t) atTop (𝓝 (3*m t/(16*Real.pi*G*L^5))) ∧
      ∀i:Fin 3,Tendsto (fun r=>cutoffStress L G m t r (.y i) (.y i)) atTop (𝓝 (m t/(16*Real.pi*G*L^5))) :=by
  rw [M]
  obtain ⟨A,B⟩:=stress_uv hl hh hg
  constructor
  · apply A.congr'
    filter_upwards [eventually_gt_atTop H] with r hr
    exact (cutoff_stress_compare (G:=G) hl hh hr D M).1.symm
  · intro i
    have C:=(B i).add (pressureCorrection_zero (H:=H) (d:=d) hl hg)
    rw [add_zero] at C
    apply C.congr'
    filter_upwards [eventually_gt_atTop H] with r hr
    rw [(cutoff_stress_compare (G:=G) hl hh hr D M).2 i,←actual_pressureCorrection hl hh hg hr M]
    ring
#print axioms cutoff_stress_compare
#print axioms actual_stress_uv
end AdS5CFT4.Gauge.Vaidya
