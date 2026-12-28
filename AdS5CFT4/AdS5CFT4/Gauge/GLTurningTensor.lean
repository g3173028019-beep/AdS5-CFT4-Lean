import AdS5CFT4.Gauge.GLTTTrialSectional
/-! General diagonal static Euclidean tensor, retaining all genuine
connection rotations. The next endpoint uses it to write an explicit
TT representative of the canonical Schwarzschild-AdS5 turning mode.
No time-coordinate or radial gauge singularity is suppressed here. -/
noncomputable section
namespace AdS5CFT4.Gauge.GLTurningTT
open Real Filter Set
open AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Black.Ix AdS5CFT4.Moduli.Global
open scoped Topology
def eig(t q a:ℝ):Ix→ℝ
  | v=>t | r=>q | x _=>a
def tfield(T Q A:ℝ→ℝ)(u:ℝ)(i j:Ix):ℝ:=if i=j then eig (T u) (Q u) (A u) i else 0
def grad(f T Q A:ℝ→ℝ)(u:ℝ)(c i j:Ix):ℝ:=
  (if c=r then deriv (fun z=>tfield T Q A z i j) u else 0)+
    sum5 (fun p=>staticGamma f u i c p*tfield T Q A u p j-staticGamma f u p c j*tfield T Q A u i p)
def gradAlg(u f d t q a td qd ad:ℝ)(c i j:Ix):ℝ:=
  (if c=r∧i=j then eig td qd ad i else 0)+
  staticSym u f d i c j*(eig t q a j-eig t q a i)

theorem actual_field_jet {T Q A:ℝ→ℝ}{u td qd ad:ℝ}
    (D:HasDerivAt T td u)(E:HasDerivAt Q qd u)(F:HasDerivAt A ad u)(i j:Ix):
    deriv (fun z=>tfield T Q A z i j) u=if i=j then eig td qd ad i else 0:=by
  unfold tfield
  split_ifs
  · cases i
    · exact D.deriv
    · exact E.deriv
    · exact F.deriv
  · simp

theorem actual_grad {f T Q A:ℝ→ℝ}{u d td qd ad:ℝ}(up:0<u)(fp:0<f u)(L0:HasDerivAt f d u)
    (D:HasDerivAt T td u)(E:HasDerivAt Q qd u)(F:HasDerivAt A ad u)(c i j:Ix):
    grad f T Q A u c i j=gradAlg u (f u) d (T u) (Q u) (A u) td qd ad c i j:=by
  unfold grad gradAlg
  simp_rw [euclidean_symbols up L0 fp,actual_field_jet D E F]
  cases i <;>cases j <;>cases c <;>
    simp [tfield,eig,sum5,Fin.sum_univ_three,staticSym,AdS4CFT3.OneLoop.Frame.eps]
  all_goals repeat' split_ifs at *
  all_goals try simp_all
  all_goals ring

def trace(T Q A:ℝ→ℝ)(u:ℝ):ℝ:=sum5 (fun i=>tfield T Q A u i i)
theorem actual_trace(T Q A:ℝ→ℝ)(u:ℝ):trace T Q A u=T u+Q u+3*A u:=by
  norm_num [trace,tfield,eig,sum5,Fin.sum_univ_three]

def div(f T Q A:ℝ→ℝ)(u:ℝ)(j:Ix):ℝ:=sum5 (fun i=>grad f T Q A u i i j)
theorem actual_div {f T Q A:ℝ→ℝ}{u d td qd ad:ℝ}(up:0<u)(fp:0<f u)(L0:HasDerivAt f d u)
    (D:HasDerivAt T td u)(E:HasDerivAt Q qd u)(F:HasDerivAt A ad u)(j:Ix):
    div f T Q A u j=if j=r then qd+d/(2*f u)*(Q u-T u)+3/u*(Q u-A u) else 0:=by
  unfold div
  simp_rw [actual_grad up fp L0 D E F]
  cases j <;>norm_num [sum5,Fin.sum_univ_three,gradAlg,staticSym,eig,
    AdS4CFT3.OneLoop.Frame.eps] <;>ring

#print axioms actual_grad
#print axioms actual_trace
#print axioms actual_div
end AdS5CFT4.Gauge.GLTurningTT
