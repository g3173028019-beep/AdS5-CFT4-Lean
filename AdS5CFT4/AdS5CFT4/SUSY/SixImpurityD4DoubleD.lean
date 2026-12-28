import AdS5CFT4.SUSY.SixImpurityD4DoubleData
namespace AdS5CFT4.SUSY.SixImpurity
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.TwoLoopSpinBit
set_option maxRecDepth 32768 in
set_option maxHeartbeats 900000 in
theorem certD:(measuredTerms wa doubleTrace).Perm td:=by decide
variable {ι R S:Type*}[Fintype ι][DecidableEq ι][CommRing R][CommRing S]
theorem actionD (φ:Pol ι R→+*S)(H:∀f,φ (obs [f])=0)(n:S):
    evalSum φ n (rawTerms wa doubleTrace)= -40*n*evU φ+56*n*evV φ+(-32-16*n^2)*evW φ:=by
  rw [raw_to_measured φ H,show evalSum φ n (measuredTerms wa doubleTrace)=evalSum φ n td by exact (certD.map (evalTerm φ n)).sum_eq]
  simp [td,evalSum,evalTerm,evalKey,atom,evU,evV,evW]
  ring
#print axioms actionD
end AdS5CFT4.SUSY.SixImpurity
