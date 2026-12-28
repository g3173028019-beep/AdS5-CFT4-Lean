import AdS5CFT4.Perturbative.QSCSpinFourThreeLoopReadout
/-! # Independent finite S=4 harmonic-sum comparison at three loops
Input: KLOV hep-th/0404092 Eq.(12), maximal-transcendentality selection
from the three-loop QCD splitting data. The result is not an independent
direct three-loop N=4 graph calculation. Restrict positive even spin,
where the even-signature continuation equals the literal signed sums.
The physical γ convention is -2 times their γ_uni at j=S+2. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC
open Finset
open scoped BigOperators

def signedH:List ℤ→ℕ→ℚ
  | [],_=>1
  | a::as,n=>∑k∈range n, (if a<0 then (-1:ℚ)^(k+1) else 1)/
      ((k+1:ℕ):ℚ)^a.natAbs * signedH as (k+1)

def klovBracket(n:ℕ):ℚ:=
  2*signedH [-3] n*signedH [2] n-signedH [5] n-
  2*signedH [-2] n*signedH [3] n-3*signedH [-5] n+
  24*signedH [-2,1,1,1] n+6*(signedH [-4,1] n+signedH [-3,2] n+signedH [-2,3] n)-
  12*(signedH [-3,1,1] n+signedH [-2,1,2] n+signedH [-2,2,1] n)-
  (signedH [2] n+2*(signedH [1] n)^2)*(3*signedH [-3] n+signedH [3] n-2*signedH [-2,1] n)-
  signedH [1] n*(8*signedH [-4] n+(signedH [-2] n)^2+
    4*signedH [2] n*signedH [-2] n+2*(signedH [2] n)^2+3*signedH [4] n-
    12*signedH [-3,1] n-10*signedH [-2,2] n+16*signedH [-2,1,1] n)

def gammaSixKLOV(n:ℕ):ℚ:= -64*klovBracket n

theorem klov_s4:gammaSixKLOV 4=241325/486:=by
  norm_num [gammaSixKLOV,klovBracket,signedH,Finset.sum_range_succ]

theorem three_loop_dictionary:(gammaSixKLOV 4:ℂ)=spectralSix:=by
  rw [klov_s4,actual_three_loop_readout]
  push_cast
  norm_num

end AdS5CFT4.Perturbative.QSC
#print axioms AdS5CFT4.Perturbative.QSC.three_loop_dictionary
