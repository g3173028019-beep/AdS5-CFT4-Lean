import AdS5CFT4.SUSY.ScalarPolarization

/-! # All complex null scalar sources give actual round-S⁵ harmonics
For each degree ≥2, harmonicity of the pure power (Y·x)^k is equivalent to
the computed Klein-cone condition on the antisymmetric SU(4) tensor.  The
quadratic exception k=0,1 (always harmonic) is kept separate.  This does not
postulate an identification of color traces with every sphere eigenstate. -/
noncomputable section
namespace AdS5CFT4.SUSY.Polarized
open MvPolynomial
open AdS5CFT4.Protected.KK.Polarization (Axis P)
open AdS5CFT4.Protected.KK.S5 (UnitSphere restrict)
open AdS4CFT3.AngularCasimir (flatLaplacian sphereCasimir)
open scoped Classical

def sourceLin (Y : Source) : P := ∑ i, C (Y i)*X i
def wave (Y : Source) (k : ℕ) : P := sourceLin Y^k

theorem source_deriv (i : Axis) (Y : Source) : pderiv i (sourceLin Y)=C (Y i) := by
  simp [sourceLin,map_sum,pderiv_C_mul,pderiv_X,Pi.single_apply]
  
theorem homogeneous (Y : Source) (k : ℕ) : (wave Y k).IsHomogeneous k := by
  have h : (sourceLin Y).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun j _ ↦ isHomogeneous_C_mul_X (Y j) j)
  simpa [wave] using h.pow k

private theorem deriv_pow (Y : Source) (i : Axis) (k : ℕ) :
    pderiv i (sourceLin Y^(k+1))=C ((k:ℂ)+1)*sourceLin Y^k*C (Y i) := by
  rw [pderiv_pow,source_deriv]; simp

private theorem double_deriv (Y : Source) (i : Axis) (k : ℕ) :
    pderiv i (pderiv i (sourceLin Y^(k+2)))=
      (C ((k:ℂ)+2)*C ((k:ℂ)+1)*sourceLin Y^k)*C (Y i)^2 := by
  rw [deriv_pow,pderiv_mul,pderiv_C,pderiv_C_mul,deriv_pow]; push_cast; ring

theorem exact_laplacian (Y : Source) (k : ℕ) :
    flatLaplacian (wave Y (k+2))=
      (C ((k:ℂ)+2)*C ((k:ℂ)+1)*(sourceLin Y)^k)*C (dot6 Y Y) := by
  simp only [wave,flatLaplacian,double_deriv,← Finset.mul_sum]
  congr 1
  simp [dot6,map_sum,map_mul,pow_two]

theorem source_nonzero {Y : Source} (hn : Y≠0) : sourceLin Y≠0 := by
  intro h; apply hn; funext i
  have t := congrArg (pderiv i) h
  rw [source_deriv,map_zero] at t
  simpa using t

theorem harmonic_iff_klein (Y : Source) (k : ℕ) :
    flatLaplacian (wave Y (k+2))=0 ↔ ∃u v : RVector, tensor Y=blade u v := by
  rw [← source_null_iff,exact_laplacian]
  constructor
  · intro h
    by_cases zero:Y=0
    · simp [zero,dot6]
    · have hK : ((k:ℂ)+2)≠0 := by exact_mod_cast (by omega : k+2≠0)
      have hL : ((k:ℂ)+1)≠0 := by exact_mod_cast (by omega : k+1≠0)
      have ncoeff : C ((k:ℂ)+2)*C ((k:ℂ)+1)*(sourceLin Y)^k≠0 :=
        mul_ne_zero (mul_ne_zero (by simpa only [map_zero] using (C_injective Axis ℂ).ne hK)
          (by simpa only [map_zero] using (C_injective Axis ℂ).ne hL))
          (pow_ne_zero _ (source_nonzero zero))
      have c := (mul_eq_zero.mp h).resolve_left ncoeff
      simpa using c
  · intro h; simp [h]

theorem all_degrees {Y : Source} (n : dot6 Y Y=0) (k : ℕ) : flatLaplacian (wave Y k)=0 := by
  match k with
  | 0 => simp [wave,flatLaplacian,pderiv_one]
  | 1 => simp [wave,flatLaplacian,source_deriv,pderiv_C]
  | k+2 => simp [exact_laplacian,n]

theorem all_casimir {Y : Source} (n : dot6 Y Y=0) (k : ℕ) :
    sphereCasimir (wave Y k)=(k:P)*((k:P)+4)*wave Y k := by
  rw [AdS4CFT3.AngularCasimir.sphereCasimir_harmonic_homogeneous k _ (all_degrees n _) (homogeneous _ _)]
  simp only [Fintype.card_fin,Nat.cast_ofNat]; ring

def realAxis (j : Axis) : UnitSphere :=
  ⟨Pi.single j 1, by simp [Pi.single_apply,Finset.sum_ite_eq',ite_pow]⟩

theorem axis_readout (Y : Source) (j : Axis) (k : ℕ) :
    restrict (wave Y k) (realAxis j)=Y j^k := by
  simp [restrict,wave,sourceLin,realAxis,Pi.single_apply,Finset.sum_ite_eq',map_sum,apply_ite,mul_ite]

/-- A nonzero null source gives a genuinely nonzero sphere mode for *every*
degree, and its eigenvalue is read from the archived angular differential operator. -/
theorem actual_mode {Y : Source} (hY : Y≠0) (h : dot6 Y Y=0) (k : ℕ) :
    restrict (wave Y k)≠0 ∧ ∀x : UnitSphere,
      restrict (sphereCasimir (wave Y k)) x=(k:ℂ)*((k:ℂ)+4)*restrict (wave Y k) x := by
  constructor
  · obtain ⟨j,hj⟩ : ∃j,Y j≠0 := by by_contra! hh; apply hY; funext i; exact hh i
    intro z
    have ep:=congrFun z (realAxis j)
    exact pow_ne_zero k hj (by simpa [axis_readout] using ep)
  · intro x; simp [all_casimir h,restrict]

#print axioms harmonic_iff_klein
#print axioms actual_mode
end AdS5CFT4.SUSY.Polarized
