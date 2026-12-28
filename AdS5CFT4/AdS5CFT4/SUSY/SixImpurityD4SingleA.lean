import AdS5CFT4.SUSY.SixImpurityD4Single
namespace AdS5CFT4.SUSY.SixImpurity
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.TwoLoopSpinBit
set_option maxRecDepth 32768 in
set_option maxHeartbeats 900000 in
theorem certA:(measuredTerms wa singleTrace).Perm ta:=by decide
variable {ι R S:Type*}[Fintype ι][DecidableEq ι][CommRing R][CommRing S]
theorem actionA (φ:Pol ι R→+*S)(H:∀f,φ (obs [f])=0)(n:S):
    evalSum φ n (rawTerms wa singleTrace)=(-8-12*n^2)*evU φ+(24+4*n^2)*evV φ-24*n*evW φ:=by
  rw [raw_to_measured φ H,show evalSum φ n (measuredTerms wa singleTrace)=evalSum φ n ta by exact (certA.map (evalTerm φ n)).sum_eq]
  simp [ta,evalSum,evalTerm,evalKey,atom,evU,evV,evW]
  ring
#print axioms actionA
end AdS5CFT4.SUSY.SixImpurity
