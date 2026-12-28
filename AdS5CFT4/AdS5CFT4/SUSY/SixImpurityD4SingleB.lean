import AdS5CFT4.SUSY.SixImpurityD4Single
namespace AdS5CFT4.SUSY.SixImpurity
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.TwoLoopSpinBit
set_option maxRecDepth 32768 in
set_option maxHeartbeats 900000 in
theorem certB:(measuredTerms wb singleTrace).Perm tb:=by decide
variable {ι R S:Type*}[Fintype ι][DecidableEq ι][CommRing R][CommRing S]
theorem actionB (φ:Pol ι R→+*S)(H:∀f,φ (obs [f])=0)(n:S):
    evalSum φ n (rawTerms wb singleTrace)=(8+16*n^2)*evU φ+(-24-16*n^2)*evV φ+32*n*evW φ:=by
  rw [raw_to_measured φ H,show evalSum φ n (measuredTerms wb singleTrace)=evalSum φ n tb by exact (certB.map (evalTerm φ n)).sum_eq]
  simp [tb,evalSum,evalTerm,evalKey,atom,evU,evV,evW]
  ring
#print axioms actionB
end AdS5CFT4.SUSY.SixImpurity
