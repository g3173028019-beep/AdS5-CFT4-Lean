import AdS5CFT4.Gauge.RNHelicalExteriorPair
import AdS5CFT4.Gauge.RNHelicalExteriorRead
/-! Physical original NOP Eq.(4.17) curl amplitudes. The
normalizable source branch uses φ=u²X, ξ=√3 k u²Y and
ψ=ξ+6qu²φ. Full original first and second derivatives are
those of the actual lifted profiles. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNHelicalExterior
open Real Complex Set
def φfield(q k:ℝ)(hk:k≠0)(s:ℂ)(X:HelicalField q k hk s)(u:ℝ):ℂ:=l0 u (X.U u)
def ξfield(q k:ℝ)(hk:k≠0)(s:ℂ)(Y:HelicalField q k hk s)(u:ℝ):ℂ:=(rescale k:ℝ)*l0 u (Y.U u)
def ψfield(q k:ℝ)(hk:k≠0)(s:ℂ)(X Y:HelicalField q k hk s)(u:ℝ):ℂ:=
  ξfield q k hk s Y u+(6*q*u^2:ℝ)*φfield q k hk s X u
theorem φ_jet(q k:ℝ)(hk:k≠0)(s:ℂ)(X:HelicalField q k hk s){u:ℝ}(hu:u∈exterior):
    HasDerivAt (φfield q k hk s X) (l1 u (X.U u) (X.D u)) u ∧
    HasDerivAt (fun t=>l1 t (X.U t) (X.D t)) (l2 u (X.U u) (X.D u) (deriv X.D u)) u:=
  lift_jets (X.jet u hu) (X.diff u hu).hasDerivAt
theorem ξ_jet(q k:ℝ)(hk:k≠0)(s:ℂ)(Y:HelicalField q k hk s){u:ℝ}(hu:u∈exterior):
    HasDerivAt (ξfield q k hk s Y) ((rescale k:ℝ)*l1 u (Y.U u) (Y.D u)) u ∧
    HasDerivAt (fun t=>(rescale k:ℝ)*l1 t (Y.U t) (Y.D t))
      ((rescale k:ℝ)*l2 u (Y.U u) (Y.D u) (deriv Y.D u)) u:=
  ⟨((φ_jet q k hk s Y hu).1).const_mul _,((φ_jet q k hk s Y hu).2).const_mul _⟩
def PhysicalRows(q k:ℝ)(hk:k≠0)(s:ℂ)(X Y:HelicalField q k hk s):Prop:=
  ∀u∈exterior,
    firstRaw q k (1/(2*Real.sqrt 3)) u (Complex.I*s) (φfield q k hk s X u)
      (l1 u (X.U u) (X.D u)) (l2 u (X.U u) (X.D u) (deriv X.D u))
      (ψfield q k hk s X Y u)=0 ∧
    secondRaw q k u (Complex.I*s) (ψfield q k hk s X Y u)
      (ξfield q k hk s Y u) ((rescale k:ℝ)*l1 u (Y.U u) (Y.D u))
      ((rescale k:ℝ)*l2 u (Y.U u) (Y.D u) (deriv Y.D u))=0
theorem literal_to_matrix(q k:ℝ)(hk:k≠0)(s:ℂ)(X Y:HelicalField q k hk s)
    (R:PhysicalRows q k hk s X Y):Rows q k hk s X Y:=by
  intro u hu
  obtain ⟨E1,E2⟩:=R u hu
  unfold ψfield φfield ξfield at E1 E2
  have E:=literal_reduction q k (1/(2*Real.sqrt 3)) hu.1 (Complex.I*s)
    (l0 u (X.U u)) (l1 u (X.U u) (X.D u)) (l2 u (X.U u) (X.D u) (deriv X.D u))
    ((rescale k:ℝ)*l0 u (Y.U u)) ((rescale k:ℝ)*l1 u (Y.U u) (Y.D u))
    ((rescale k:ℝ)*l2 u (Y.U u) (Y.D u) (deriv Y.D u))
  -- obtain zero in the reduced two rows without imposing a
  -- new equation on the matrix amplitudes.
  have F1:=E.1.symm.trans E1
  have F2:=E.2.symm.trans E2
  rw [lift_first q k hu.1] at F1
  rw [lift_second q k hu.1] at F2
  have N0:(u^2:ℝ)≠0:=(sq_pos_of_pos hu.1).ne'
  have N1:rescale k*u^2≠0:=mul_ne_zero (rescale_ne hk) N0
  exact ⟨(mul_eq_zero.mp F1).resolve_left (ofReal_ne_zero.mpr N0),
    (mul_eq_zero.mp F2).resolve_left (ofReal_ne_zero.mpr N1)⟩
theorem physical_no_growth(q k:ℝ)(hk:k≠0)(hA:q^2≤1){s:ℂ}(hs:0<s.re)
    (X Y:HelicalField q k hk s)(R:PhysicalRows q k hk s X Y):
    ∀u∈exterior,φfield q k hk s X u=0∧ψfield q k hk s X Y u=0:=by
  intro u hu
  obtain ⟨X0,Y0⟩:=pair_no_growth q k hk hA hs X Y (literal_to_matrix q k hk s X Y R) u hu
  simp [φfield,ψfield,ξfield,l0,X0,Y0]
#print axioms literal_to_matrix
#print axioms physical_no_growth
end AdS5CFT4.Gauge.RNHelicalExterior
