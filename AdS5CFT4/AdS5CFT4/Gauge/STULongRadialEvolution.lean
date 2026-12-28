import AdS5CFT4.Gauge.STULongStaticJets
/-! Original static-chart linear Ricci radial evolution entries.
These are direct exact contractions of the coordinate connection
jets, including all background first and second derivatives. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset
open scoped BigOperators
def baseRic(M:Base)(B:BgJet)(a c:N):ℝ:=
  ric3 (staticJ M) (bgFirst B) (bgSecond B) a c
def baseRtt(M:Base)(B:BgJet):ℝ:=
  -B.A1*B.D1/(4*M.D^2)+B.A1*B.C1/(4*M.C*M.D)+B.A2/(2*M.D)-B.A1^2/(4*M.A*M.D)
def baseRzz(M:Base)(B:BgJet):ℝ:=
  B.C1*B.D1/(4*M.D^2)-B.C2/(2*M.D)+B.C1^2/(4*M.C*M.D)-B.A1*B.C1/(4*M.A*M.D)
theorem actual_base_Rtt(M:Base)(B:BgJet):baseRic M B 0 0=baseRtt M B:=by
  simp only [baseRic,baseRtt,ric3,secondChristoffel,christoffel,bgFirst,bgSecond,er,diag3,staticJ,Fin.sum_univ_three]
  norm_num
  field_simp [M.Apos.ne',M.Cpos.ne',M.Dpos.ne'] <;>ring
theorem actual_base_Rzz(M:Base)(B:BgJet):baseRic M B 2 2=baseRzz M B:=by
  simp only [baseRic,baseRzz,ric3,secondChristoffel,christoffel,bgFirst,bgSecond,er,diag3,staticJ,Fin.sum_univ_three]
  norm_num
  field_simp [M.Apos.ne',M.Cpos.ne',M.Dpos.ne'] <;>ring
theorem actual_base_Rtz(M:Base)(B:BgJet):baseRic M B 0 2=0∧baseRic M B 2 0=0:=by
  constructor <;>
    simp [baseRic,ric3,secondChristoffel,christoffel,bgFirst,bgSecond,er,diag3,staticJ,Fin.sum_univ_three]
set_option maxHeartbeats 600000 in
theorem true_Rrr(M:Base)(P:Pert)(B:BgJet)(J:PertJet):
    locRic M P B J 1 1 =
      -(J.T2 1 1+J.W2 1 1)/2+B.D1/(4*M.D)*(J.T1 1+J.W1 1)-
        B.C1/(2*M.C)*J.W1 1-B.A1/(2*M.A)*J.T1 1:=by
  simp only [locRic,coordLinRic,linSecond,linCross,linearΓ,christoffel,linInvD,invD,
    bgFirst,bgSecond,pertFirst,pertSecond,staticJ,staticInvVar,er,diag3,pert3,
    Fin.sum_univ_three]
  norm_num
  field_simp [M.Apos.ne',M.Cpos.ne',M.Dpos.ne'] <;>ring
set_option maxHeartbeats 600000 in
theorem true_Rtz(M:Base)(P:Pert)(B:BgJet)(J:PertJet):
    locRic M P B J 0 2 =
      -J.V2 1 1/(2*M.D)+
      (B.D1/M.D+B.C1/M.C+B.A1/M.A)*J.V1 1/(4*M.D)-
      B.A1*B.C1*P.tz/(2*M.A*M.C*M.D):=by
  simp only [locRic,coordLinRic,linSecond,linCross,linearΓ,christoffel,linInvD,invD,
    bgFirst,bgSecond,pertFirst,pertSecond,staticJ,staticInvVar,er,diag3,pert3,
    Fin.sum_univ_three]
  norm_num
  simp only [J.symT 2 0,J.symV 2 0,J.symW 2 0]
  field_simp [M.Apos.ne',M.Cpos.ne',M.Dpos.ne'] <;>ring
#print axioms actual_base_Rtt
#print axioms actual_base_Rzz
#print axioms actual_base_Rtz
#print axioms true_Rrr
#print axioms true_Rtz
end AdS5CFT4.Gauge.STULongDual
