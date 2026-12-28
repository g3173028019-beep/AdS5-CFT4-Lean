import AdS5CFT4.Perturbative.QSCSpinFourBaxter
import AdS5CFT4.Perturbative.TwistTwoEulerRows
/-! The selected QSC weak spectral value agrees with the independently
computed twist-two gauge harmonic-sum coefficient, at S=4. Gauge
diagrammatic coefficient 8 H_S is the physical input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC
open Complex Finset

theorem gauge_H4:TwistTwo.H 4=25/12:=by
  norm_num [TwistTwo.H,TwistTwo.pos,sum_range_succ]

theorem QSC_spin4_gauge (g:ℝ):
    2*I*(g:ℂ)^2*(Q4prime (I/2)/Q4 (I/2)-Q4prime (-I/2)/Q4 (-I/2))=
      ((8*g^2*TwistTwo.H 4:ℝ):ℂ):=by
  rw [one_loop_readout,gauge_H4]
  push_cast
  ring

end AdS5CFT4.Perturbative.QSC
#print axioms AdS5CFT4.Perturbative.QSC.QSC_spin4_gauge
