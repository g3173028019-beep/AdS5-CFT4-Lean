import AdS5CFT4.SUSY.SixImpurityD4DoubleData
namespace AdS5CFT4.SUSY.SixImpurity
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.TwoLoopSpinBit
set_option maxRecDepth 32768 in
set_option maxHeartbeats 900000 in
theorem certE:(measuredTerms wb doubleTrace).Perm te:=by decide
variable {ι R S:Type*}[Fintype ι][DecidableEq ι][CommRing R][CommRing S]
theorem actionE (φ:Pol ι R→+*S)(H:∀f,φ (obs [f])=0)(n:S):
    evalSum φ n (rawTerms wb doubleTrace)=32*n*evU φ-96*n*evV φ+(32+32*n^2)*evW φ:=by
  rw [raw_to_measured φ H,show evalSum φ n (measuredTerms wb doubleTrace)=evalSum φ n te by exact (certE.map (evalTerm φ n)).sum_eq]
  simp [te,evalSum,evalTerm,evalKey,atom,evU,evV,evW]
  ring

#print axioms actionE
end AdS5CFT4.SUSY.SixImpurity
