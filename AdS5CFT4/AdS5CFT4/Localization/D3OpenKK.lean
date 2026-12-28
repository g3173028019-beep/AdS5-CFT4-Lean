import AdS5CFT4.Localization.D3OpenGeometry
import AdS4CFT3.AngularCasimir
/-! # The scalar Kaluza-Klein tower of the electric open metric
The physical quadratic field is massless on the worldvolume
with a pair of equal radii L sinh u. The SO(3) angular vector
fields are *actual* ambient rotations preserving the real
unit S²; their squared frame sum is the tangent projector.
The reused generic angular Casimir independently evaluates
the solid-harmonic Laplacian; no 4/3 physical spectrum is used.
The AdS₂ Poincaré indicial equation follows from the same
radius in the time-radial metric, and has standard Δ=ℓ+1
rather than a dimension obtained from the closed radius L cosh u.
-/
noncomputable section
open Real Matrix MvPolynomial Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.D3Open
open AdS4CFT3.AngularCasimir (sphereCasimir flatLaplacian)
abbrev V3:=Fin 3→ℝ
abbrev P3:=MvPolynomial (Fin 3) ℂ
def dot3(x y:V3):ℝ:=∑i:Fin 3,x i*y i
def rotationFrame(x:V3):Fin 3→V3:= ![
  ![-x 1,x 0,0],![-x 2,0,x 0],![0,-x 2,x 1]]
theorem rotation_tangent(x:V3)(a:Fin 3):dot3 x (rotationFrame x a)=0:=by
  fin_cases a <;> simp [dot3,rotationFrame,Fin.sum_univ_succ] <;> ring
theorem rotation_complete(x:V3)(X:dot3 x x=1)(i j:Fin 3):
    (∑a:Fin 3,rotationFrame x a i*rotationFrame x a j)=(if i=j then 1 else 0)-x i*x j:=by
  simp [dot3,Fin.sum_univ_succ] at X
  fin_cases i <;> fin_cases j <;>
    simp [rotationFrame,Fin.sum_univ_succ] <;> nlinarith
theorem actual_S2_casimir(l:ℕ)(p:P3)(H:flatLaplacian p=0)(D:p.IsHomogeneous l):
    sphereCasimir p=(l:P3)*((l:P3)+1)*p:=by
  rw [AdS4CFT3.AngularCasimir.sphereCasimir_harmonic_homogeneous l p H D]
  simp only [Fintype.card_fin,Nat.cast_ofNat]
  ring
def openMass(L u:ℝ)(l:ℕ):ℝ:=(l:ℝ)*(l+1)/(L*sinh u)^2
theorem mass_nonnegative(L u:ℝ)(l:ℕ):0≤openMass L u l:=by unfold openMass;positivity
theorem angular_mass {L u:ℝ}(L0:0 < L)(U:0<u)(l:ℕ)(p:P3)(H:flatLaplacian p=0)(D:p.IsHomogeneous l):
    ((1/((L*sinh u)^2):ℝ):ℂ) • sphereCasimir p=((openMass L u l:ℝ):ℂ) • p:=by
  have E:(l:P3)*((l:P3)+1)*p=((l:ℂ)*((l:ℂ)+1)) • p:=by
    simp [Algebra.smul_def,map_mul,map_add,map_natCast]
  rw [actual_S2_casimir _ p H D,E,smul_smul]
  congr 1
  unfold openMass
  push_cast
  ring
def radialPow(δ z:ℝ):ℝ:=z^δ
theorem indicialEquation{z:ℝ}(Z:0 < z)(δ:ℝ):
    z^2*deriv (deriv (radialPow δ)) z=δ*(δ-1)*radialPow δ z:=by
  have DJ:∀ y:ℝ,0 < y→deriv (radialPow δ) y=δ*y^(δ-1):=by
    intro y Y
    exact (Real.hasDerivAt_rpow_const (p:=δ) (Or.inl Y.ne')).deriv
  have DD:HasDerivAt (fun y:ℝ↦δ*y^(δ-1)) (δ*((δ-1)*z^(δ-1-1))) z:=
    (Real.hasDerivAt_rpow_const (p:=δ-1) (Or.inl Z.ne')).const_mul δ
  have E:deriv (radialPow δ)=ᶠ[nhds z] (fun y:ℝ↦δ*y^(δ-1)):=by
    filter_upwards [eventually_gt_nhds Z] with y Y
    exact DJ y Y
  rw [E.deriv_eq,DD.deriv]
  unfold radialPow
  rw [←Real.rpow_natCast z 2]
  calc
    _=δ*(δ-1)*(z^(2:ℝ)*z^(δ-1-1)):=by ring
    _=_:=by rw [←Real.rpow_add Z];congr 2;ring
theorem unique_standard_dimension {L u δ:ℝ}(L0:0 < L)(U:0<u)(l:ℕ)(D:1/2≤δ):
    δ*(δ-1)=(L*sinh u)^2*openMass L u l↔δ=(l:ℝ)+1:=by
  have S:0 < sinh u:=sinh_pos_iff.mpr U
  have N:0<(L*sinh u)^2:=by positivity
  unfold openMass
  rw [mul_div_cancel₀ _ N.ne']
  constructor
  · intro H
    have J:(δ-((l:ℝ)+1))*(δ+l)=0:=by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp J).resolve_right (ne_of_gt (by positivity)))
  · rintro rfl;ring
#print axioms rotation_complete
#print axioms actual_S2_casimir
#print axioms indicialEquation
#print axioms unique_standard_dimension
end AdS5CFT4.Localization.D3Open
