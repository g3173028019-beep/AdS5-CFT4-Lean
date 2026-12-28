import AdS5CFT4.Gauge.STULongRadialEvolution
/-! Original diagonal tangential Einstein Ricci linearization.
Terms proportional to the *background Ricci* are retained; those
cancel the corresponding on-shell potential only when the true
background equations are used. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset
open scoped BigOperators
set_option maxHeartbeats 600000 in
theorem true_Rtt(M:Base)(P:Pert)(B:BgJet)(J:PertJet):
    locRic M P B J 0 0 =
      baseRtt M B*P.tt+M.A*J.T2 1 1/(2*M.D)+
      (-B.D1/M.D+B.C1/M.C+2*B.A1/M.A)*M.A*J.T1 1/(4*M.D)+
      B.A1*J.W1 1/(4*M.D)+M.A*J.T2 2 2/(2*M.C)-J.W2 0 0/2+J.V2 0 2/M.C:=by
  simp only [locRic,baseRtt,coordLinRic,linSecond,linCross,linearΓ,christoffel,linInvD,invD,
    bgFirst,bgSecond,pertFirst,pertSecond,staticJ,staticInvVar,er,diag3,pert3,
    Fin.sum_univ_three]
  norm_num
  simp only [J.symV 2 0]
  field_simp [M.Apos.ne',M.Cpos.ne',M.Dpos.ne'] <;>ring
set_option maxHeartbeats 600000 in
theorem true_Rzz(M:Base)(P:Pert)(B:BgJet)(J:PertJet):
    locRic M P B J 2 2 =
      baseRzz M B*P.zz-M.C*J.W2 1 1/(2*M.D)+
      (B.D1/M.D-2*B.C1/M.C-B.A1/M.A)*M.C*J.W1 1/(4*M.D)-
      B.C1*J.T1 1/(4*M.D)-J.T2 2 2/2+M.C*J.W2 0 0/(2*M.A)-J.V2 0 2/M.A:=by
  simp only [locRic,baseRzz,coordLinRic,linSecond,linCross,linearΓ,christoffel,linInvD,invD,
    bgFirst,bgSecond,pertFirst,pertSecond,staticJ,staticInvVar,er,diag3,pert3,
    Fin.sum_univ_three]
  norm_num
  try simp only [J.symV 2 0]
  field_simp [M.Apos.ne',M.Cpos.ne',M.Dpos.ne'] <;>ring
#print axioms true_Rtt
#print axioms true_Rzz
end AdS5CFT4.Gauge.STULongDual
