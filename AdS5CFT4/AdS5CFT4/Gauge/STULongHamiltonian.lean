import AdS5CFT4.Gauge.STULongSliceEvolution
/-! True radial Hamiltonian constraint. Variation of the scalar
trace includes the variation of the inverse metric; retaining only
the variation of Ricci would incorrectly retain second radial jets. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset
open scoped BigOperators
def pathRic(M:Base)(P:Pert)(B:BgJet)(J:PertJet)(ε:ℝ)(a c:N):ℝ:=
  ric3 (staticInv M P ε) (firstPath (bgFirst B) (pertFirst M P B J) ε)
    (secondPath (bgSecond B) (pertSecond M P B J) ε) a c
def δScalarCurv(M:Base)(P:Pert)(B:BgJet)(J:PertJet):ℝ:=
  ∑a:N,∑c:N,(staticInvVar M P a c*baseRic M B a c+staticJ M a c*locRic M P B J a c)
def pathEinsteinRR(M:Base)(P:Pert)(B:BgJet)(J:PertJet)(ε:ℝ):ℝ:=
  pathRic M P B J ε 1 1-M.D/2*(∑a:N,∑c:N,staticInv M P ε a c*pathRic M P B J ε a c)
def δEinsteinRR(M:Base)(P:Pert)(B:BgJet)(J:PertJet):ℝ:=
  locRic M P B J 1 1-M.D/2*δScalarCurv M P B J
theorem pathRic_jet(M:Base)(P:Pert)(B:BgJet)(J:PertJet)(a c:N):
    HasDerivAt (fun ε=>pathRic M P B J ε a c) (locRic M P B J a c) 0:=
  actual_coord_Ricci (staticInv M P) (staticJ M) (staticInvVar M P)
    (bgFirst B) (pertFirst M P B J) (bgSecond B) (pertSecond M P B J) a c
      (static_inverse_value M P) (static_inverse_jet M P)
theorem pathRic0(M:Base)(P:Pert)(B:BgJet)(J:PertJet)(a c:N):
    pathRic M P B J 0 a c=baseRic M B a c:=by
  unfold pathRic baseRic
  rw [show staticInv M P 0=staticJ M by funext i j;exact static_inverse_value M P i j,
      show firstPath (bgFirst B) (pertFirst M P B J) 0=bgFirst B by funext i j k;simp [firstPath],
      show secondPath (bgSecond B) (pertSecond M P B J) 0=bgSecond B by funext i j k l;simp [secondPath]]
theorem actual_EinsteinRR_jet(M:Base)(P:Pert)(B:BgJet)(J:PertJet):
    HasDerivAt (pathEinsteinRR M P B J) (δEinsteinRR M P B J) 0:=by
  have E (a c:N):HasDerivAt (fun ε=>staticInv M P ε a c*pathRic M P B J ε a c)
      (staticInvVar M P a c*baseRic M B a c+staticJ M a c*locRic M P B J a c) 0:=by
    apply ((static_inverse_jet M P a c).mul (pathRic_jet M P B J a c)).congr_deriv
    rw [static_inverse_value,pathRic0] <;> ring
  have F (a:N):HasDerivAt (fun ε=>∑c:N,staticInv M P ε a c*pathRic M P B J ε a c)
      (∑c:N,(staticInvVar M P a c*baseRic M B a c+staticJ M a c*locRic M P B J a c)) 0:=
    HasDerivAt.fun_sum (fun c _=>E a c)
  exact (pathRic_jet M P B J 1 1).sub ((HasDerivAt.fun_sum (u:=Finset.univ) (fun a _=>F a)).const_mul (M.D/2))
theorem true_Hamiltonian(M:Base)(P:Pert)(B:BgJet)(J:PertJet):
    δEinsteinRR M P B J =
      B.C1/M.C*J.T1 1/4+B.A1/M.A*J.W1 1/4-
      M.D/2*(J.W2 0 0/M.A-J.T2 2 2/M.C-2*J.V2 0 2/(M.A*M.C)):=by
  have tz:=actual_base_Rtz M B
  unfold δEinsteinRR δScalarCurv
  norm_num [staticJ,staticInvVar,Fin.sum_univ_three]
  rw [actual_base_Rtt,actual_base_Rzz,tz.1,tz.2,true_Rtt,true_Rzz,true_Rrr]
  field_simp [M.Apos.ne',M.Cpos.ne',M.Dpos.ne'] <;>ring
#print axioms actual_EinsteinRR_jet
#print axioms true_Hamiltonian
end AdS5CFT4.Gauge.STULongDual
