import AdS5CFT4.SUSY.HooftLineHardLowSpectrum
import AdS5CFT4.SUSY.HooftLineWeylRadial
/-! Original flat radial coefficient after spherical
Cartesian component Laplacian and coupled hard source. Reuse
the measured r^{-1} Weyl calculus without duplicating it.
All source functions come from the actual angular hard mode;
the repeated-root BF mode is kept separate from a complete
choice of interacting defect boundary domain. -/
noncomputable section
namespace AdS5CFT4.SUSY.HooftLine
def originalRad(χ:ℝ→ℝ)(r χtt:ℝ):ℝ:=
 -χtt/r-deriv (deriv (flatten χ)) r-2/r*deriv (flatten χ) r
def hardReduced(i:Fin 3)(χ:ℝ→ℝ)(r dd χtt:ℝ):ℝ:=
 (-χtt-dd+lowMass i/r^2*χ r)/r
lemma actual_hard_radial(i:Fin 3)(χ d:ℝ→ℝ){r:ℝ}(hr:0<r)(dd χtt:ℝ)
 (H:∀s>0,HasDerivAt χ (d s) s)(D:HasDerivAt d dd r):
 originalRad χ r χtt+lowMass i*flatten χ r/r^2=hardReduced i χ r dd χtt:=by
 rw [originalRad,hardReduced,(flat_derivative χ hr.ne' _ (H r hr)).deriv,(flat_second χ d hr dd H D).deriv,flatten]
 field_simp [hr.ne'];ring
def originalHardScalar(i:Fin 3)(χ:ℝ→ℝ)(r χtt u φ:ℝ):ℂ:=
 (originalRad χ r χtt:ℂ)*scalarSeed (lowEigen i 0) u+
 ((flatten χ r/(r^2):ℝ):ℂ)*scalarSource (lowEigen i 0) (lowEigen i 1) (lowEigen i 2) u φ
def originalHardVector(i j:Fin 3)(χ:ℝ→ℝ)(r χtt u φ:ℝ):ℂ:=
 (originalRad χ r χtt:ℂ)*comboH (lowEigen i 1) (lowEigen i 2) u φ j+
 ((flatten χ r/(r^2):ℝ):ℂ)*vectorSourceH (lowEigen i 0) (lowEigen i 1) (lowEigen i 2) u φ j
theorem actual_full_scalar(i:Fin 3)(χ d:ℝ→ℝ){r u:ℝ}(hr:0<r)(hu:0<u)(hv:u<1)(dd χtt φ:ℝ)
 (H:∀s>0,HasDerivAt χ (d s) s)(D:HasDerivAt d dd r):
 originalHardScalar i χ r χtt u φ=(hardReduced i χ r dd χtt:ℂ)*scalarSeed (lowEigen i 0) u:=by
 unfold originalHardScalar
 rw [actual_low_scalar_mode i hu hv]
 have E:=congrArg Complex.ofReal (actual_hard_radial i χ d hr dd χtt H D)
 push_cast at E ⊢
 linear_combination scalarSeed (lowEigen i 0) u * E
theorem actual_full_vector(i j:Fin 3)(χ d:ℝ→ℝ){r u:ℝ}(hr:0<r)(hu:0<u)(hv:u<1)(dd χtt φ:ℝ)
 (H:∀s>0,HasDerivAt χ (d s) s)(D:HasDerivAt d dd r):
 originalHardVector i j χ r χtt u φ=(hardReduced i χ r dd χtt:ℂ)*comboH (lowEigen i 1) (lowEigen i 2) u φ j:=by
 unfold originalHardVector
 rw [actual_low_vector_mode i hu hv]
 have E:=congrArg Complex.ofReal (actual_hard_radial i χ d hr dd χtt H D)
 push_cast at E ⊢
 linear_combination comboH (lowEigen i 1) (lowEigen i 2) u φ j * E
#print axioms actual_hard_radial
#print axioms actual_full_scalar
#print axioms actual_full_vector
end AdS5CFT4.SUSY.HooftLine
