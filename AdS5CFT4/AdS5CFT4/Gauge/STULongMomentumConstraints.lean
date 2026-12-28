import AdS5CFT4.Gauge.STULongStaticJets
/-! Actual two radial–slice Einstein momentum constraints.
Their structure follows from direct coordinate Ricci contraction,
not an imposed hydrodynamic equation of state. No second radial
derivatives or frequency denominators occur. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset
open scoped BigOperators
set_option maxHeartbeats 600000 in
theorem true_Rrt(M:Base)(P:Pert)(B:BgJet)(J:PertJet):
    locRic M P B J 1 0 =
      (J.V2 1 2-B.A1/M.A*J.V1 2)/(2*M.C)-J.W2 1 0/2+
        (B.A1/M.A-B.C1/M.C)*J.W1 0/4:=by
  simp only [locRic,coordLinRic,linSecond,linCross,linearΓ,christoffel,linInvD,invD,
    bgFirst,bgSecond,pertFirst,pertSecond,staticJ,staticInvVar,er,diag3,pert3,
    Fin.sum_univ_three]
  norm_num
  rw [J.symW 0 1,J.symV 2 1]
  field_simp [M.Apos.ne',M.Cpos.ne',M.Dpos.ne'] <;>ring
set_option maxHeartbeats 600000 in
theorem true_Rrz(M:Base)(P:Pert)(B:BgJet)(J:PertJet):
    locRic M P B J 1 2 =
      -(J.V2 1 0-B.C1/M.C*J.V1 0)/(2*M.A)-J.T2 1 2/2+
        (B.C1/M.C-B.A1/M.A)*J.T1 2/4:=by
  simp only [locRic,coordLinRic,linSecond,linCross,linearΓ,christoffel,linInvD,invD,
    bgFirst,bgSecond,pertFirst,pertSecond,staticJ,staticInvVar,er,diag3,pert3,
    Fin.sum_univ_three]
  norm_num
  rw [J.symT 2 1,J.symV 0 1]
  field_simp [M.Apos.ne',M.Cpos.ne',M.Dpos.ne'] <;>ring
#print axioms true_Rrt
#print axioms true_Rrz
end AdS5CFT4.Gauge.STULongDual
