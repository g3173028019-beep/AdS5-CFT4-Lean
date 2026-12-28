import AdS5CFT4.Gauge.GravityDressingField
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The defining geometric line is an actual affinely parametrized
unit spacelike geodesic orthogonal to the finite cutoff in a
Fefferman–Graham chart, independently of tangential metric g(z,x).
The true inverse and original Christoffel radial contraction are
computed, and the line z=b exp(s/L) has literal derivatives.
Together with the inhomogeneous linear FG removal this identifies
the classical geodesic/normal-coordinate interpretation of the
linear dressing (no full nonlinear caustic/global claim). -/
noncomputable section
namespace AdS5CFT4.Gauge.GravityDressing
open Real Set Matrix Finset
open AdS5CFT4.Protected.PBH (B X I LocalFG radial tang coordPartial warp warp_jet bulkMetric Dx)
open scoped BigOperators Topology

def Ginv(D:LocalFG)(L z:ℝ)(x:X)(i j:I):ℝ:=match i,j with
  | .inl _,.inl _=>1/warp L z
  | .inr i,.inr j=>D.inv z x i j/warp L z
  | _,_=>0

theorem actual_Ginv(D:LocalFG){L z:ℝ}(hL:0<L)(hz:0<z)(x:X)(i j:I):
    (∑k:I,bulkMetric D L z x i k*Ginv D L z x k j)=if i=j then 1 else 0:=by
  have W:warp L z≠0:=by unfold warp;positivity
  cases i with
  | inl i=>cases i;cases j <;>simp [Fintype.sum_sum_type,bulkMetric,Ginv,W]
  | inr i=>
    cases j with
    | inl j=>cases j;simp [Fintype.sum_sum_type,bulkMetric,Ginv]
    | inr j=>
      simp only [Fintype.sum_sum_type,bulkMetric,Ginv,mul_zero,Finset.sum_const_zero,zero_add,Sum.inr.injEq]
      calc
        _=∑k:B,D.g z x i k*D.inv z x k j:=by
          apply Finset.sum_congr rfl
          intro k _
          field_simp [W]
        _=(D.g z x*D.inv z x) i j:=rfl
        _=_:=by rw [D.inverse];simp [Matrix.one_apply]

def GammaRR(D:LocalFG)(L z:ℝ)(x:X)(i:I):ℝ:=
  (∑k:I,Ginv D L z x i k*(2*coordPartial (fun r y=>bulkMetric D L r y radial k) z x radial-
      coordPartial (fun r y=>bulkMetric D L r y radial radial) z x k))/2

theorem actual_GammaRR(D:LocalFG){L z:ℝ}(hL:0<L)(hz:0<z)(x:X):
    GammaRR D L z x radial= -1/z ∧ ∀i:B,GammaRR D L z x (tang i)=0:=by
  constructor
  · simp [GammaRR,Ginv,Fintype.sum_sum_type,bulkMetric,coordPartial,radial,tang,Dx,(warp_jet L z hz).deriv]
    unfold warp
    field_simp [hL.ne',hz.ne']
    ring
  · intro i
    simp [GammaRR,Ginv,Fintype.sum_sum_type,bulkMetric,coordPartial,radial,tang,Dx]

def lineZ(L b s:ℝ):ℝ:=b*exp (s/L)

theorem actual_line_jets(L b s:ℝ):
    HasDerivAt (lineZ L b) (lineZ L b s/L) s ∧
    HasDerivAt (fun t=>lineZ L b t/L) (lineZ L b s/L^2) s:=by
  have H:HasDerivAt (lineZ L b) (lineZ L b s/L) s:=by
    unfold lineZ
    apply ((((hasDerivAt_id' s).div_const L).exp).const_mul b).congr_deriv
    ring
  exact ⟨H,(H.div_const L).congr_deriv (by ring)⟩

theorem actual_unit_normal_line(D:LocalFG){L b:ℝ}(hL:0<L)(hb:0<b)(s:ℝ)(x:X):
    let z:=lineZ L b s
    let d:=deriv (lineZ L b) s
    let dd:=deriv (fun t=>lineZ L b t/L) s
    bulkMetric D L z x radial radial*d^2=1 ∧
      dd+GammaRR D L z x radial*d^2=0 ∧
      ∀i:B,GammaRR D L z x (tang i)*d^2=0 ∧
        bulkMetric D L z x radial (tang i)*d=0:=by
  dsimp only
  have zp:0<lineZ L b s:=by unfold lineZ;positivity
  obtain ⟨G0,G1⟩:=actual_GammaRR D hL zp x
  rw [(actual_line_jets L b s).1.deriv,(actual_line_jets L b s).2.deriv,G0]
  refine ⟨?_,?_,?_⟩
  · change warp L (lineZ L b s)*(lineZ L b s/L)^2=1
    unfold warp
    field_simp [hL.ne',zp.ne']
  · field_simp [hL.ne',zp.ne']
    ring
  · intro i
    rw [G1 i]
    simp [bulkMetric,radial,tang]

#print axioms actual_Ginv
#print axioms actual_GammaRR
#print axioms actual_unit_normal_line
end AdS5CFT4.Gauge.GravityDressing
