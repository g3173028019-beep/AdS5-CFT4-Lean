import AdS5CFT4.Perturbative.GiantBoundaryRapidityBinding

/-! The reflected four-flavor wave with the literal source S and K
passes the check-R boundary Yang–Baxter relation. Scalar factors
from the source are equal on the two compositions and kept to the
end. All real rapidities are allowed; special zero-momentum limit
u=∞ is not included. One-loop planar maximal giant only. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantBoundary
open Complex

def scaled(s:ℂ)(f:PairWave):PairWave:=fun a b=>s*f a b

theorem scaled_scaled(a b:ℂ)(f:PairWave):scaled a (scaled b f)=scaled (a*b) f:=by
  funext i j
  unfold scaled
  ring

theorem gauge_injective:Function.Injective gaugeSign:=by
  intro f h E
  have J:=congrArg gaugeSign E
  rwa [gauge_square,gauge_square] at J

theorem gauge_K(c d u:ℂ)(f:PairWave):
    gaugeSign (tensorK c d u f)=tensorK c d u (gaugeSign f):=by
  funext a b
  simp [tensorK,kL,kR,gaugeSign];ring

theorem physical_poly_RE(u v:ℝ)(f:PairWave):
    polynomialS u v (polynomialK u (polynomialS u (-v) (polynomialK v f)))=
      polynomialK v (polynomialS u (-v) (polynomialK u (polynomialS u v f))):=by
  apply gauge_injective
  unfold polynomialS polynomialK
  simp only [gauge_square,gauge_K]
  push_cast
  rw [show ((u:ℂ)- -(v:ℂ))=(u:ℂ)+(v:ℂ) by ring]
  exact four_flavor_reflection I (-I/2) (I/2) (u:ℂ) (v:ℂ) (gaugeSign f)

theorem polyS_scaled(u v:ℝ)(c:ℂ)(f:PairWave):
    polynomialS u v (scaled c f)=scaled c (polynomialS u v f):=by
  funext a b
  simp [polynomialS,gaugeSign,tensorR,rL,rR,scaled];ring

theorem polyK_scaled(u:ℝ)(c:ℂ)(f:PairWave):
    polynomialK u (scaled c f)=scaled c (polynomialK u f):=by
  funext a b
  simp [polynomialK,tensorK,kL,kR,scaled];ring

def literalS(u v:ℝ)(f:PairWave):PairWave:=factorSource (mom u) (mom v) f

theorem literalS_bind(u v:ℝ)(f:PairWave):
    literalS u v f=scaled (sScale u v) (polynomialS u v f):=by
  funext a b
  exact actual_S_scaled u v f a b

theorem literalK_bind(u:ℝ)(f:PairWave):actualK u f=scaled (kScale u) (polynomialK u f):=by
  funext a b
  exact actual_K_scaled u f a b

theorem source_boundary_Yang_Baxter(u v:ℝ)(f:PairWave):
    literalS u v (actualK u (literalS u (-v) (actualK v f)))=
      actualK v (literalS u (-v) (actualK u (literalS u v f))):=by
  simp only [literalS_bind,literalK_bind,polyS_scaled,polyK_scaled,scaled_scaled]
  rw [physical_poly_RE]
  funext a b
  unfold scaled
  ring

#print axioms physical_poly_RE
#print axioms source_boundary_Yang_Baxter
end AdS5CFT4.Perturbative.GiantBoundary
