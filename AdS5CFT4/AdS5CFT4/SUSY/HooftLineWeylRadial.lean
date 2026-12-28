import AdS5CFT4.SUSY.HooftLineAngularMode
/-! Original local Euclidean 4d scalar fluctuation radial operator,
after physical monopole eigenvalue and Higgs shift. The actual
Weyl transformation φ=χ/r removes the radial first derivative,
and the radial action changes only by a genuine boundary derivative.
AdS2 uses the standard regular dimension root. -/
noncomputable section
open Filter Real
open scoped Topology
namespace AdS5CFT4.SUSY.HooftLine
def flatten(χ:ℝ→ℝ)(r:ℝ):ℝ:=χ r/r
lemma flat_derivative(χ:ℝ→ℝ){r:ℝ}(hr:r≠0)(d:ℝ)(H:HasDerivAt χ d r):
 HasDerivAt (flatten χ) (d/r-χ r/r^2) r:=by
 have E:=H.div (hasDerivAt_id r) hr
 convert E using 1
 · rfl
 · simp only [id_eq];field_simp [hr] <;>ring
lemma flat_second(χ d:ℝ→ℝ){r:ℝ}(hr:0<r)(dd:ℝ)
 (H:∀s>0,HasDerivAt χ (d s) s)(D:HasDerivAt d dd r):
 HasDerivAt (deriv (flatten χ)) (dd/r-2*d r/r^2+2*χ r/r^3) r:=by
 have HD:=D.div (hasDerivAt_id r) hr.ne'
 have HC:HasDerivAt (fun x:ℝ=>x^2) (2*r) r:=by simpa using hasDerivAt_pow 2 r
 have Hχ:=(H r hr).div HC (pow_ne_zero _ hr.ne')
 have E:deriv (flatten χ)=ᶠ[𝓝 r]fun x=>d x/x-χ x/x^2:=by
  filter_upwards [isOpen_Ioi.mem_nhds (show r∈Set.Ioi (0:ℝ) from hr)] with x hx
  have hx':0<x:=hx
  exact (flat_derivative χ hx'.ne' _ (H x hx')).deriv
 apply ((HD.sub Hχ).congr_of_eventuallyEq E).congr_deriv
 simp only [id_eq]
 field_simp [hr.ne'] <;>ring
def monopoleMass(p m:ℤ)(n:ℕ):ℝ:=j p m n*(j p m n+1)-(p:ℝ)^2/4
def totalMass(p m:ℤ)(n:ℕ):ℝ:=monopoleMass p m n+(p:ℝ)^2/4
theorem actual_mass(p m:ℤ)(n:ℕ):totalMass p m n=j p m n*(j p m n+1):=by unfold totalMass monopoleMass;ring
/-- Original 4d −D² + ad Φ² in radial and time coefficient jets.
Here time second derivative is the χ second derivative, divided
by r; original angular/higgs coefficients are in totalMass. -/
def flatKG(p m:ℤ)(n:ℕ)(r f fr frr ftt:ℝ):ℝ:=
 -ftt-frr-2/r*fr+totalMass p m n/r^2*f
theorem actual_Weyl_operator(p m:ℤ)(n:ℕ)(χ d:ℝ→ℝ){r:ℝ}(hr:0<r)(dd χtt:ℝ)
 (H:∀s>0,HasDerivAt χ (d s) s)(D:HasDerivAt d dd r):
 flatKG p m n r (flatten χ r) (deriv (flatten χ) r)
  (deriv (deriv (flatten χ)) r) (χtt/r)=
 1/r*(-χtt-dd+j p m n*(j p m n+1)/r^2*χ r):=by
 rw [flatKG,(flat_derivative χ hr.ne' _ (H r hr)).deriv,(flat_second χ d hr dd H D).deriv,
   actual_mass,flatten]
 field_simp [hr.ne'] <;>ring
def flatAction(p m:ℤ)(n:ℕ)(r f fr ft:ℝ):ℝ:=r^2*(fr^2+ft^2)+totalMass p m n*f^2
def reducedAction(p m:ℤ)(n:ℕ)(r f fr ft:ℝ):ℝ:=fr^2+ft^2+j p m n*(j p m n+1)/r^2*f^2
def boundary(χ:ℝ→ℝ)(r:ℝ):ℝ:=(χ r)^2/r
lemma boundary_derivative(χ:ℝ→ℝ){r:ℝ}(hr:r≠0)(d:ℝ)(H:HasDerivAt χ d r):
 HasDerivAt (boundary χ) (2*χ r*d/r-(χ r)^2/r^2) r:=by
 have E:=(H.pow 2).div (hasDerivAt_id r) hr
 convert E using 1
 · rfl
 · simp only [Nat.cast_ofNat,id_eq,pow_one,Pi.pow_apply];field_simp [hr] <;>ring
theorem actual_Weyl_action(p m:ℤ)(n:ℕ)(χ:ℝ→ℝ){r:ℝ}(hr:0<r)(d χt:ℝ)
 (H:HasDerivAt χ d r):
 flatAction p m n r (flatten χ r) (deriv (flatten χ) r) (χt/r)=
 reducedAction p m n r (χ r) d χt-deriv (boundary χ) r:=by
 rw [flatAction,reducedAction,actual_mass,flatten,(flat_derivative χ hr.ne' d H).deriv,
  (boundary_derivative χ hr.ne' d H).deriv]
 field_simp [hr.ne'] <;>ring
lemma j_nonneg(p m:ℤ)(n:ℕ):0≤j p m n:=by unfold j shell;positivity
theorem standard_dimension(p m:ℤ)(n:ℕ)(Δ:ℝ)(hΔ:1/2≤Δ):
 Δ*(Δ-1)=totalMass p m n ↔ Δ=j p m n+1:=by
 rw [actual_mass]
 constructor
 · intro h
   have H:(Δ+j p m n)*(Δ-j p m n-1)=0:=by linear_combination h
   rcases mul_eq_zero.mp H with A|B
   · linarith [j_nonneg p m n]
   · linarith
 · intro h;rw [h];ring
#print axioms flat_derivative
#print axioms flat_second
#print axioms actual_Weyl_operator
#print axioms actual_Weyl_action
#print axioms standard_dimension
end AdS5CFT4.SUSY.HooftLine
