import AdS5CFT4.Gauge.STULongState
/-! Independent constrained initial coordinates and their true
coordinate derivatives. The first-order RHS never reads a
metric derivative or second derivative as a free input. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset Filter
open scoped BigOperators
def profileState(P:CoupledProfile)(r:ℝ):State15:=
  ![P.tt r,P.tz r,P.zz r,P.φ r,P.φD r,
    P.ξ 0 r,P.ξD 0 r,P.ξ 1 r,P.ξD 1 r,
    P.ψ 0 r,P.ψD 0 r,P.ψ 1 r,P.ψD 1 r,P.ψ 2 r,P.ψD 2 r]
def profileDr(P:CoupledProfile)(r:ℝ):State15:=
  ![deriv P.tt r,deriv P.tz r,deriv P.zz r,P.φD r,deriv P.φD r,
    P.ξD 0 r,deriv (P.ξD 0) r,P.ξD 1 r,deriv (P.ξD 1) r,
    P.ψD 0 r,deriv (P.ψD 0) r,P.ψD 1 r,deriv (P.ψD 1) r,P.ψD 2 r,deriv (P.ψD 2) r]
theorem actual_profile_jet(P:CoupledProfile)(r:ℝ)(J:GenuineAt P r):
    HasDerivAt (profileState P) (profileDr P r) r:=by
  apply hasDerivAt_pi.mpr
  intro i;fin_cases i <;>simp [profileState,profileDr]
  · exact J.tt
  · exact J.tz
  · exact J.zz
  · exact J.b
  · exact J.b2
  · exact J.x 0
  · exact J.x2 0
  · exact J.x 1
  · exact J.x2 1
  · exact J.q 0
  · exact J.q2 0
  · exact J.q 1
  · exact J.q2 1
  · exact J.q 2
  · exact J.q2 2
theorem true_trace_D(P:CoupledProfile)(r:ℝ)(J:GenuineAt P r):
    ∑i:N,P.ξD i r=0:=by
  have D:HasDerivAt (fun t=>∑i:N,P.ξ i t) (∑i:N,P.ξD i r) r:=
    HasDerivAt.fun_sum (fun i _=>J.x i)
  have E:(fun t=>∑i:N,P.ξ i t)=fun _=>0:=funext P.ξConstraint
  rw [E] at D
  exact D.unique (hasDerivAt_const r 0)
theorem true_trace_DD(P:CoupledProfile)(r:ℝ)
    (J:∀ᶠ t in nhds r,GenuineAt P t)(J0:GenuineAt P r):
    ∑i:N,deriv (P.ξD i) r=0:=by
  have D:HasDerivAt (fun t=>∑i:N,P.ξD i t) (∑i:N,deriv (P.ξD i) r) r:=
    HasDerivAt.fun_sum (fun i _=>(J0.x2 i).hasDerivAt)
  have E:∀ᶠ t in nhds r,(∑i:N,P.ξD i t)=0:=by
    filter_upwards [J] with t ht
    exact true_trace_D P t ht
  exact D.unique ((hasDerivAt_const r (0:ℂ)).congr_of_eventuallyEq E)
def zeroUpper(J:ModeJet):ModeJet:=⟨J.val,J.dr,0⟩
def onlyVal(J:ModeJet):ModeJet:=⟨J.val,0,0⟩
def trimMode(F:FourierFields):FourierFields where
  s:=F.s
  k:=F.k
  t:=onlyVal F.t
  v:=onlyVal F.v
  z:=onlyVal F.z
  b:=zeroUpper F.b
  x:=fun i=>zeroUpper (F.x i)
  q:=fun i=>zeroUpper (F.q i)
theorem state_matches_trim(P:CoupledProfile)(r:ℝ)(J:GenuineAt P r):
    stateFields P.s P.k (profileState P r)=trimMode (modeAt P r):=by
  have S:=P.ξConstraint r
  have D:=true_trace_D P r J
  simp only [Fin.sum_univ_three] at S D
  have E: -P.ξ 0 r-P.ξ 1 r=P.ξ 2 r:=by linear_combination -S
  have ED: -P.ξD 0 r-P.ξD 1 r=P.ξD 2 r:=by linear_combination -D
  unfold stateFields profileState trimMode modeAt onlyVal zeroUpper
  congr 1
  · funext i;fin_cases i <;>simp [E,ED]
  · funext i;fin_cases i <;>simp
theorem rhsTrim(M:Base)(B:BgJet)(P:RadialMatter)(F:FourierFields):
    rhsCon M B P (trimMode F)=rhsCon M B P F:=by
  unfold rhsCon trimMode onlyVal zeroUpper matRt matRz matH matQ matU mom j1 fGrad
  rfl
theorem accTrim(M:Base)(P:RadialMatter)(F:FourierFields)(d:TripleC)(L:ℝ)(i:N):
    bAccelPoint M P (trimMode F) d L=bAccelPoint M P F d L∧
    xAccelPoint M P (trimMode F) d L i=xAccelPoint M P F d L i∧
    axAccelPoint M P (trimMode F) L i=axAccelPoint M P F L i:=by
  unfold bAccelPoint xAccelPoint axAccelPoint bForcePoint xForcePoint axForcePoint uForcePoint freqPoint mom projectC trimMode onlyVal zeroUpper
  exact ⟨rfl,rfl,rfl⟩
#print axioms actual_profile_jet
#print axioms true_trace_D
#print axioms true_trace_DD
#print axioms state_matches_trim
#print axioms rhsTrim
#print axioms accTrim
end AdS5CFT4.Gauge.STULongDual
