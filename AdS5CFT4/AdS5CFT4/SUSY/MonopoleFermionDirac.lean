import AdS5CFT4.SUSY.MonopoleFermionBianchi
/-! Actual classical gaugino variation of a static one-scalar
magnetic BPS background in the original four-dimensional
reduced chart. The background's inactive curvature and three
ASD field identities are explicit hypotheses on literal
covariant curvature, and their jet implications follow by the
actual coupled derivative. This is not a claim that the historical
Cartesian profile candidate has been checked. -/
noncomputable section
namespace AdS5CFT4.SUSY.ClassicalSYM.Monopole
open Matrix BigOperators IIBSpin MWBianchi AdS5CFT4.Gauge
variable {R:Type*}[CommRing R]{N:ℕ}
def actualF(p:Chart R)(C:Bosons N R)(i j:I10):Colour N R:=
 tensor p C (labelEquiv i) (labelEquiv j)

theorem actual_PS_variation_Dirac(p:Chart R)(C:Bosons N R)(ev:R→+*ℂ)(a b:Fin N)(ε:V32)
 (inactiveF:∀i,inactive i→∀j,actualF p C i j=0)
 (A:actualF p C (active 0) (active 1)= -actualF p C (active 2) (active 3))
 (B:actualF p C (active 0) (active 2)=actualF p C (active 1) (active 3))
 (D:actualF p C (active 0) (active 3)= -actualF p C (active 1) (active 2)):
 (∑i:I10,g10 i*ᵥ deltaJet ε (colorJet p C ev a b) i)=0:=by
 let T:=colorJet p C ev a b
 have sk:=colorJet_skew p C ev a b
 have diag:=colorJet_diag p C ev a b
 have cyc:=colorJet_cyclic p C ev a b
 have first:∀i k,inactive i→T i i k=0:=by
  intro i k hi
  unfold T colorJet
  change ev (coupled p C (labelEquiv i) (actualF p C i k) a b)=0
  rw [inactiveF i hi k,show coupled p C (labelEquiv i) 0=0 from (coupledAdd p C (labelEquiv i)).map_zero]
  simp
 have last:∀i k,inactive k→T i i k=0:=by
  intro i k hk
  have H:actualF p C i k=0:=by
   unfold actualF
   rw [tensor_skew p C (labelEquiv k) (labelEquiv i)]
   change -(actualF p C k i)=0
   rw [inactiveF k hk i,neg_zero]
  unfold T colorJet
  change ev (coupled p C (labelEquiv i) (actualF p C i k) a b)=0
  rw [H,show coupled p C (labelEquiv i) 0=0 from (coupledAdd p C (labelEquiv i)).map_zero]
  simp
 have Ajet:∀i,restrictJet T i 0 1= -restrictJet T i 2 3:=by
  intro i
  unfold restrictJet T colorJet
  change ev (coupled p C (labelEquiv (active i)) (actualF p C (active 0) (active 1)) a b)=_
  rw [A,coupled_neg,Matrix.neg_apply,map_neg]
  rfl
 have Bjet:∀i,restrictJet T i 0 2=restrictJet T i 1 3:=by
  intro i
  unfold restrictJet T colorJet
  change ev (coupled p C (labelEquiv (active i)) (actualF p C (active 0) (active 2)) a b)=_
  rw [B]
  rfl
 have Djet:∀i,restrictJet T i 0 3= -restrictJet T i 1 2:=by
  intro i
  unfold restrictJet T colorJet
  change ev (coupled p C (labelEquiv (active i)) (actualF p C (active 0) (active 3)) a b)=_
  rw [D,coupled_neg,Matrix.neg_apply,map_neg]
  rfl
 rw [actual_derivative_bridge p C ev a b ε,actual_reduced_YM T sk diag cyc first last Ajet Bjet Djet,
   Matrix.zero_mulVec]
#print axioms actual_PS_variation_Dirac
end AdS5CFT4.SUSY.ClassicalSYM.Monopole
