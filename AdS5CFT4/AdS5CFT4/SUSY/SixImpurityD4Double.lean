import AdS5CFT4.SUSY.SixImpurityD4SingleA
import AdS5CFT4.SUSY.SixImpurityD4SingleB
import AdS5CFT4.SUSY.SixImpurityD4SingleC
import AdS5CFT4.SUSY.SixImpurityD4DoubleD
import AdS5CFT4.SUSY.SixImpurityD4DoubleE
namespace AdS5CFT4.SUSY.SixImpurity
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.TwoLoopSpinBit
variable {ι R S:Type*}[Fintype ι][DecidableEq ι][CommRing R][CommRing S]
/-- The coefficient columns of the actual N²H4 source. -/
def spinBitD4Mat (n:S):Matrix (Fin 3) (Fin 3) S:=
  !![-16-28*n^2,8+24*n^2,-72*n;
      48+20*n^2,-24-40*n^2,152*n;
      -56*n,48*n,-64-48*n^2]

theorem active4 (φ:Pol ι R→+*S)(H:∀f,φ (obs [f])=0)(n:S):
    evalSum φ n (rawTerms wa singleTrace)-evalSum φ n (rawTerms wb singleTrace)
      =(-16-28*n^2)*evU φ+(48+20*n^2)*evV φ-56*n*evW φ ∧
    evalSum φ n (rawTerms wb singleTrace)-evalSum φ n (rawTerms wc singleTrace)
      =(8+24*n^2)*evU φ+(-24-40*n^2)*evV φ+48*n*evW φ ∧
    evalSum φ n (rawTerms wa doubleTrace)-evalSum φ n (rawTerms wb doubleTrace)
      = -72*n*evU φ+152*n*evV φ+(-64-48*n^2)*evW φ:=by
  rw [actionA φ H,actionB φ H,actionC φ H,actionD φ H,actionE φ H]
  constructor
  · ring
  · constructor <;>ring
#print axioms active4
end AdS5CFT4.SUSY.SixImpurity
