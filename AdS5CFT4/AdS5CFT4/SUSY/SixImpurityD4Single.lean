import AdS5CFT4.Perturbative.TwoLoopSpinBitEvaluation
/-! Selected length-six two-holomorphic-impurity sector (2X,4Z).
The complete literal two-loop spin-bit triples are independently
collected on A,B,C, all multiplicities and N powers retained.
Different from the earlier 3X,3Z calculations. Physical reduction
of BKS D4 to hep-th/0411261 Eq.(3.7) is a stated source input. -/
namespace AdS5CFT4.SUSY.SixImpurity
open AdS5CFT4.Perturbative
open AdS5CFT4.Perturbative.TwoLoopSpinBit

def wa:Word:=[false,false,true,true,true,true]
def wb:Word:=[false,true,false,true,true,true]
def wc:Word:=[false,true,true,false,true,true]
def pa:Packet:=[wa]
def pb:Packet:=[wb]
def pc:Packet:=[wc]
def pd:Packet:=[[true,true],[false,false,true,true]]
def pe:Packet:=[[true,true],[false,true,false,true]]
def atom (r:ℕ)(p:Packet)(c:ℤ):Term:=((r,p),c)

def ta:List Term:=
  [atom 0 pa (-8),atom 0 pb 32,atom 0 pc (-24),atom 1 pd (-24),atom 1 pe 24,
    atom 2 pa (-12),atom 2 pb 16,atom 2 pc (-4)]
def tb:List Term:=
  [atom 0 pa 8,atom 0 pb (-32),atom 0 pc 24,atom 1 pd 32,atom 1 pe (-32),
    atom 2 pa 16,atom 2 pb (-32),atom 2 pc 16]
def tc:List Term:=
  [atom 1 pd (-16),atom 1 pe 16,atom 2 pa (-8),atom 2 pb 32,atom 2 pc (-24)]

variable {ι R S:Type*}[Fintype ι][DecidableEq ι][CommRing R][CommRing S]
noncomputable def evU (φ:Pol ι R→+*S):S:=evalPacket φ pa-evalPacket φ pb
noncomputable def evV (φ:Pol ι R→+*S):S:=evalPacket φ pb-evalPacket φ pc
noncomputable def evW (φ:Pol ι R→+*S):S:=evalPacket φ pd-evalPacket φ pe

end AdS5CFT4.SUSY.SixImpurity
