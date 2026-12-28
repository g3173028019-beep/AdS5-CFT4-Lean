import AdS5CFT4.Gauge.GLTurningTensor
/-! Actual metric inverse contraction of the second covariant
derivative of a mixed-index static tensor. The additional
connection on the first derivative slot is included. The three
diagonal rows are not assumed from a scalar radial wave equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.GLTurningTT
open Real Filter Set
open AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Black.Ix AdS5CFT4.Moduli.Global
open scoped Topology

theorem radial_gradient {f T Q A:ℝ→ℝ}{u d td qd ad:ℝ}(up:0<u)(fp:0<f u)(L0:HasDerivAt f d u)
    (D:HasDerivAt T td u)(E:HasDerivAt Q qd u)(F:HasDerivAt A ad u)(i j:Ix):
    grad f T Q A u r i j=if i=j then eig td qd ad i else 0:=by
  rw [actual_grad up fp L0 D E F]
  cases i <;>cases j <;>simp [gradAlg,staticSym,eig]
  all_goals split_ifs <;>simp_all

theorem actual_radial_second {f d T Q A Td Qd Ad:ℝ→ℝ}{u tdd qdd add:ℝ}
    (up:0<u)(fp:0<f u)(L0:∀z>0,HasDerivAt f (d z) z)
    (D:∀z>0,HasDerivAt T (Td z) z)(E:∀z>0,HasDerivAt Q (Qd z) z)(F:∀z>0,HasDerivAt A (Ad z) z)
    (DD:HasDerivAt Td tdd u)(EE:HasDerivAt Qd qdd u)(FF:HasDerivAt Ad add u)(i j:Ix):
    deriv (fun z=>grad f T Q A z r i j) u=if i=j then eig tdd qdd add i else 0:=by
  have ev:(fun z=>grad f T Q A z r i j)=ᶠ[𝓝 u](fun z=>if i=j then eig (Td z) (Qd z) (Ad z) i else 0):=by
    filter_upwards [eventually_gt_nhds up,(L0 u up).continuousAt (Ioi_mem_nhds fp)] with z zp zf
    exact radial_gradient zp zf (L0 z zp) (D z zp) (E z zp) (F z zp) i j
  rw [ev.deriv_eq]
  split_ifs
  · cases i
    · exact DD.deriv
    · exact EE.deriv
    · exact FF.deriv
  · simp

def rough(f T Q A:ℝ→ℝ)(u:ℝ)(i j:Ix):ℝ:=
  sum5 (fun c=>(eDiag f u c)⁻¹*
    ((if c=r then deriv (fun z=>grad f T Q A z c i j) u else 0)+
      sum5 (fun p=>staticGamma f u i c p*grad f T Q A u c p j-
        staticGamma f u p c j*grad f T Q A u c i p-
        staticGamma f u p c c*grad f T Q A u p i j)))

def scalarRad(u f d diff diff2:ℝ):ℝ:=f*diff2+(d+3*f/u)*diff

def roughExpected(u f d t q a td qd ad tdd qdd add:ℝ):Ix→ℝ
  | v=>scalarRad u f d td tdd-d^2/(2*f)*(t-q)
  | r=>scalarRad u f d qd qdd-d^2/(2*f)*(q-t)-6*f/u^2*(q-a)
  | x _=>scalarRad u f d ad add-2*f/u^2*(a-q)

theorem actual_rough_all {f d T Q A Td Qd Ad:ℝ→ℝ}{u tdd qdd add:ℝ}
    (up:0<u)(fp:0<f u)(L0:∀z>0,HasDerivAt f (d z) z)
    (D:∀z>0,HasDerivAt T (Td z) z)(E:∀z>0,HasDerivAt Q (Qd z) z)(F:∀z>0,HasDerivAt A (Ad z) z)
    (DD:HasDerivAt Td tdd u)(EE:HasDerivAt Qd qdd u)(FF:HasDerivAt Ad add u)(i j:Ix):
    rough f T Q A u i j=if i=j then roughExpected u (f u) (d u)
      (T u) (Q u) (A u) (Td u) (Qd u) (Ad u) tdd qdd add i else 0:=by
  unfold rough
  simp_rw [euclidean_symbols up (L0 u up) fp,
    actual_grad up fp (L0 u up) (D u up) (E u up) (F u up)]
  have R:=actual_radial_second up fp L0 D E F DD EE FF i j
  rcases i with (_|_|i) <;>rcases j with (_|_|j)
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals norm_num [sum5,Fin.sum_univ_three,gradAlg,staticSym,eig,eDiag,scalarRad,roughExpected,R,
    AdS4CFT3.OneLoop.Frame.eps]
  all_goals try simp_rw [actual_radial_second up fp L0 D E F DD EE FF]
  all_goals try norm_num [eig]
  all_goals try field_simp [up.ne',fp.ne']
  all_goals ring

#print axioms actual_radial_second
#print axioms actual_rough_all
end AdS5CFT4.Gauge.GLTurningTT
