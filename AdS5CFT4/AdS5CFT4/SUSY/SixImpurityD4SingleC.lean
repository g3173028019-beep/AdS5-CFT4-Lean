import AdS5CFT4.SUSY.SixImpurityD4Single
namespace AdS5CFT4.SUSY.SixImpurity
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.TwoLoopSpinBit
set_option maxRecDepth 32768 in
set_option maxHeartbeats 900000 in
theorem certC:(measuredTerms wc singleTrace).Perm tc:=by decide
variable {ι R S:Type*}[Fintype ι][DecidableEq ι][CommRing R][CommRing S]
theorem actionC (φ:Pol ι R→+*S)(H:∀f,φ (obs [f])=0)(n:S):
    evalSum φ n (rawTerms wc singleTrace)=(-8*n^2)*evU φ+24*n^2*evV φ-16*n*evW φ:=by
  rw [raw_to_measured φ H,show evalSum φ n (measuredTerms wc singleTrace)=evalSum φ n tc by exact (certC.map (evalTerm φ n)).sum_eq]
  simp [tc,evalSum,evalTerm,evalKey,atom,evU,evV,evW]
  ring
#print axioms actionC
end AdS5CFT4.SUSY.SixImpurity
