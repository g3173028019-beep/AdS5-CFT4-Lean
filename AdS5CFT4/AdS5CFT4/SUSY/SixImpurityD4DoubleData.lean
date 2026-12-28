import AdS5CFT4.SUSY.SixImpurityD4Single
/-! Two active length-six double traces, then the entire
three-state U,V,W derivative block. Every marked source triple
is a literal color reconnection; no trace-label independence. -/
namespace AdS5CFT4.SUSY.SixImpurity
open AdS5CFT4.Perturbative
open AdS5CFT4.Perturbative.TwoLoopSpinBit

def td:List Term:=
  [atom 0 pd (-32),atom 0 pe 32,atom 1 pa (-40),atom 1 pb 96,atom 1 pc (-56),
    atom 2 pd (-16),atom 2 pe 16]
def te:List Term:=
  [atom 0 pd 32,atom 0 pe (-32),atom 1 pa 32,atom 1 pb (-128),atom 1 pc 96,
    atom 2 pd 32,atom 2 pe (-32)]
end AdS5CFT4.SUSY.SixImpurity
