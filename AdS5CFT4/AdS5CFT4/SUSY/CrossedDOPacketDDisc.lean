import AdS5CFT4.SUSY.CrossedDOAnalyticPacket
/-! Actual normally convergent crossed-packet dDisc is the sum of the
individual long-wave dDiscs. All three endpoint sums have already
been controlled by common open-chart normal convergence. This is a
positive Lorentzian interior spectral measure, not an endpoint
distribution or a claim of a full Lorentzian inversion contour. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossedDO
open Real Complex Set Filter MarginalSpin PositiveLightcone
open scoped Topology

def LongPacket.dDisc{ι:Type*}(D:LongPacket ι)(δ a r:ℝ):ℂ:=
  D.wave δ a r 0-(D.wave δ a r (2*π)+D.wave δ a r (-2*π))/2

def LongPacket.phaseRead{ι:Type*}(D:LongPacket ι)(δ a r:ℝ)(i:ι):ℝ:=
  D.weight i*(2*(Real.sin (π*(D.h i-δ)))^2)*crossedReal δ (D.h i) (D.spin i) a r

lemma actual_cell_dDisc_read{ι:Type*}(D:LongPacket ι)(δ a r:ℝ)(P:r∈UnitOpen)(A:a∈UnitOpen)(RA:r<a)(i:ι):
    D.cellWave δ a r 0 i-(D.cellWave δ a r (2*π) i+D.cellWave δ a r (-2*π) i)/2=(D.phaseRead δ a r i:ℂ):=by
  have E:D.cellWave δ a r 0 i-(D.cellWave δ a r (2*π) i+D.cellWave δ a r (-2*π) i)/2=
      (D.weight i:ℂ)*crossedDDisc δ (D.g i) (D.h i) a r:=by
    unfold LongPacket.cellWave crossedDDisc
    ring
  rw [E]
  unfold LongPacket.g
  rw [actual_crossed_DO_dDisc,actual_crossed_initial_real _ _ _ _ _ (D.h_pos i) P A RA]
  unfold LongPacket.phaseRead
  simp only [Complex.ofReal_mul]
  ring

theorem actual_packet_dDisc_measured{ι:Type*}(D:LongPacket ι)(δ a r m b:ℝ)
    (S:Summable (D.base a b))(d:0≤δ)(P:r∈UnitOpen)(M:0<m)(B:b∈UnitOpen)(A:a∈UnitOpen)(BA:b<a)
    (MR:m<r)(RB:r<b):
    Summable (D.phaseRead δ a r) ∧ D.dDisc δ a r=((∑'i,D.phaseRead δ a r i):ℝ):=by
  have RA:r<a:=RB.trans BA
  have S0:=actual_LongPacket_wave_summable D δ a r 0 m b S d P.1 M B A BA MR RB
  have Sp:=actual_LongPacket_wave_summable D δ a r (2*π) m b S d P.1 M B A BA MR RB
  have Sm:=actual_LongPacket_wave_summable D δ a r (-2*π) m b S d P.1 M B A BA MR RB
  have J:=S0.sub ((Sp.add Sm).div_const 2)
  have E:(fun i=>D.cellWave δ a r 0 i-(D.cellWave δ a r (2*π) i+D.cellWave δ a r (-2*π) i)/2)=
      fun i=>(D.phaseRead δ a r i:ℂ):=by
    funext i
    exact actual_cell_dDisc_read D δ a r P A RA i
  have F:Summable (fun i=>(D.phaseRead δ a r i:ℂ)):=J.congr fun i=>congrFun E i
  refine ⟨?_,?_⟩
  · have Q:=Complex.reCLM.hasSum F.hasSum
    simpa only [Complex.reCLM_apply,Complex.ofReal_re] using Q.summable
  · unfold LongPacket.dDisc LongPacket.wave
    rw [←Sp.tsum_add Sm,←tsum_div_const,←S0.tsum_sub ((Sp.add Sm).div_const 2),E,←Complex.ofReal_tsum]

theorem actual_packet_dDisc_positive{ι:Type*}(D:LongPacket ι)(δ a r m b:ℝ)
    (S:Summable (D.base a b))(d:0≤δ)(P:r∈UnitOpen)(M:0<m)(B:b∈UnitOpen)(A:a∈UnitOpen)(BA:b<a)
    (MR:m<r)(RB:r<b):
    0≤(D.dDisc δ a r).re ∧ (D.dDisc δ a r).im=0:=by
  rw [(actual_packet_dDisc_measured D δ a r m b S d P M B A BA MR RB).2]
  constructor
  · rw [Complex.ofReal_re]
    apply tsum_nonneg
    intro i
    unfold LongPacket.phaseRead
    exact mul_nonneg (mul_nonneg (D.weight_nonneg i) (by positivity))
      (actual_crossed_real_pos δ _ _ a r (D.h_pos i) P A (RB.trans BA)).le
  · exact Complex.ofReal_im _

#print axioms actual_packet_dDisc_measured
#print axioms actual_packet_dDisc_positive
end AdS5CFT4.SUSY.CrossedDO
