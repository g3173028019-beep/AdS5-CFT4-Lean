import AdS5CFT4.SUSY.HooftLineColor
import AdS5CFT4.SUSY.HooftLineAngularSource
import AdS5CFT4.SUSY.HooftLineWeylRadial
import AdS5CFT4.SUSY.HooftLineFlatMetric
/-! Actual root-entry scalar fluctuation equation, with the
true finite colour Hessian, actual charged angular differential
operator and original real flat radial geometry. The local
singular-line result is a gauge-covariant Gaussian mode dictionary,
not an undressed gauge-invariant interacting defect operator. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.HooftLine
open AdS5CFT4.Gauge
variable {N:ℕ}
def originalRootKG(bs:Fin N→ℤ)(i j0:Fin N)(m:ℤ)(n:ℕ)
 (χ:ℝ→ℝ)(r χtt u φ:ℝ)(X:CMat N):ℂ:=
 ((-χtt/r-deriv (deriv (flatten χ)) r-2/r*deriv (flatten χ) r:ℝ):ℂ) *
   fullMode (p bs i j0) m n u φ+
 ((flatten χ r/r^2:ℝ):ℂ)*originalAngular (p bs i j0) m n u φ+
 bracket (Phi bs r) (bracket (Phi bs r) X) i j0
theorem actual_root_equation(bs:Fin N→ℤ)(i j0:Fin N)(m:ℤ)(n:ℕ)
 (χ d:ℝ→ℝ){r u:ℝ}(hr:0<r)(hu:0<u)(hv:u<1)(φ χtt dd:ℝ)
 (H:∀s>0,HasDerivAt χ (d s) s)(D:HasDerivAt d dd r)
 (X:CMat N)(hx:X i j0=(flatten χ r:ℂ)*fullMode (p bs i j0) m n u φ):
 originalRootKG bs i j0 m n χ r χtt u φ X=
 ((1/r*(-χtt-dd+j (p bs i j0) m n*(j (p bs i j0) m n+1)/r^2*χ r):ℝ):ℂ)*
 fullMode (p bs i j0) m n u φ:=by
 have E:originalRootKG bs i j0 m n χ r χtt u φ X=
   (flatKG (p bs i j0) m n r (flatten χ r) (deriv (flatten χ) r)
    (deriv (deriv (flatten χ)) r) (χtt/r):ℂ)*fullMode (p bs i j0) m n u φ:=by
  unfold originalRootKG
  rw [actual_complex_angular _ _ _ hu hv φ,actual_HiggsHess,hx]
  unfold flatKG totalMass monopoleMass
  push_cast
  have R:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  field_simp [R] <;>ring
 rw [E,actual_Weyl_operator _ _ _ χ d hr dd χtt H D]
theorem actual_defect_dimension(bs:Fin N→ℤ)(i j0:Fin N)(m:ℤ)(n:ℕ)(Δ:ℝ)(hd:1/2≤Δ):
 Δ*(Δ-1)=totalMass (p bs i j0) m n ↔ Δ=j (p bs i j0) m n+1:=
 standard_dimension _ _ _ _ hd
#print axioms actual_root_equation
#print axioms actual_defect_dimension
end AdS5CFT4.SUSY.HooftLine
