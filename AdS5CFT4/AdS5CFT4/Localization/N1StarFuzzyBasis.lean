import AdS5CFT4.Localization.N1StarFuzzyAlgebra
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
/-! # Completeness of the finite fuzzy-sphere harmonic tower
No continuum spherical-harmonic counting is imposed on the matrix
model. For each l<k, actual superdiagonal E^l is nonzero. Its
lowering ladder has precisely 2l+1 displayed nonzero modes with
independent simultaneous Casimir and weight eigenvalues. A single
combined linear operator has distinct eigenvalues on the union;
the count k² then gives a basis of the genuine finite matrix algebra.
-/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace AdS5CFT4.Localization.N1StarFuzzyBasis
open RankJumpNahm N1StarFuzzyAlgebra
theorem nonzero_raise_entry{k:ℕ}(i j:Fin k)(H:j.val=i.val+1):E k i j ≠0:=by
  unfold E
  rw [Matrix.of_apply,if_pos H]
  have P:0<(j:ℝ):=by exact_mod_cast (show 0<j.val by omega)
  have Q:(j:ℝ)<(k:ℝ):=by exact_mod_cast j.isLt
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos P (sub_pos.mpr Q))).ne'
theorem power_entry{k:ℕ}(l:ℕ)(i j:Fin k)(H:j.val=i.val+l):((E k)^l) i j≠0:=by
  induction l generalizing j with
  | zero =>
    have J:i=j:=Fin.ext (by omega)
    subst j
    simp
  | succ l ih =>
    let b:Fin k:=⟨i.val+l,by have J:=j.isLt;omega⟩
    rw [pow_succ,Matrix.mul_apply,sum_eq_single b]
    · exact mul_ne_zero (ih b rfl) (nonzero_raise_entry b j (by dsimp [b];omega))
    · intro a _ Q
      have J:¬ j.val=a.val+1:=by
        intro E;apply Q;exact Fin.ext (by dsimp [b];omega)
      simp [RankJumpNahm.E,J]
    · simp
theorem highest_ne{k l:ℕ}(L:l<k):E k^l≠0:=by
  intro G
  let i:Fin k:=⟨0,by omega⟩
  let j:Fin k:=⟨l,L⟩
  exact power_entry l i j (by simp [i,j]) (by rw [G,Matrix.zero_apply])
theorem ladder_ne{k l r:ℕ}(L:l<k)(R:r≤2*l):ladder k l r≠0:=by
  induction r with
  | zero=>exact highest_ne L
  | succ r ih =>
    intro Z
    have E:=ladder_raise (k:=k) l r
    rw [Z,map_zero] at E
    have C:((r+1:ℂ)*(2*l-r))≠0:=by
      have P:0<(r+1:ℝ):=by positivity
      have Q:0<(2:ℝ)*l-r:=by exact sub_pos.mpr (by exact_mod_cast (show r<2*l by omega))
      exact_mod_cast (mul_pos P Q).ne'
    exact ih (by omega) ((smul_eq_zero.mp E.symm).resolve_left C)

abbrev Index(k:ℕ):=Σl:Fin k,Fin (2*l.val+1)
def vector{k:ℕ}(i:Index k):Mat k:=ladder k i.1.val i.2.val
def eigen(k:ℕ)(i:Index k):ℂ:=((2*k+1:ℕ):ℂ)*((i.1.val:ℂ)*(i.1.val+1))+
  (i.1.val:ℂ)-i.2.val
def separating(k:ℕ):Mat k→ₗ[ℂ]Mat k:=(↑(2*k+1):ℂ) • lap+weight
theorem actual_eigen{k:ℕ}(i:Index k):separating k (vector i)=eigen k i • vector i:=by
  simp only [separating,LinearMap.add_apply,LinearMap.smul_apply,vector,ladder_lap,ladder_weight,
    smul_smul,←add_smul,eigen]
  congr 1;ring
theorem eigen_injective(k:ℕ):Function.Injective (eigen k):=by
  intro i j H
  have I:i.1.val<k:=i.1.isLt
  have J:j.1.val<k:=j.1.isLt
  have U:i.2.val≤2*i.1.val:=by have E:=i.2.isLt;omega
  have V:j.2.val≤2*j.1.val:=by have E:=j.2.isLt;omega
  have E: (2*(k:ℤ)+1)*((i.1.val:ℤ)*((i.1.val:ℤ)+1))+(i.1.val:ℤ)-i.2.val=
    (2*(k:ℤ)+1)*((j.1.val:ℤ)*((j.1.val:ℤ)+1))+(j.1.val:ℤ)-j.2.val:=by
    unfold eigen at H
    exact_mod_cast H
  have W:i.1.val=j.1.val:=by
    by_contra N
    rcases lt_or_gt_of_ne N with Q|Q
    · have A:(i.1.val:ℤ)+1≤ j.1.val:=by omega
      have B:(i.1.val:ℤ)*((i.1.val:ℤ)+1)+1≤(j.1.val:ℤ)*((j.1.val:ℤ)+1):=by
        nlinarith [mul_nonneg (show 0≤(i.1.val:ℤ) by positivity) (show 0≤(j.1.val:ℤ)-i.1.val-1 by omega),
          mul_nonneg (show 0≤(j.1.val:ℤ) by positivity) (show 0≤(j.1.val:ℤ)-i.1.val-1 by omega)]
      have T:=mul_le_mul_of_nonneg_left B (show 0≤2*(k:ℤ)+1 by positivity)
      have D1:(i.1.val:ℤ)<k:=by omega
      have D2:(j.1.val:ℤ)<k:=by omega
      have D3 : (0:ℤ) ≤ (i.2.val:ℤ) := by positivity
      have D4:(j.2.val:ℤ)≤2*j.1.val:=by omega
      nlinarith only [T,E,D1,D2,D3,D4]
    · have A:(j.1.val:ℤ)+1≤ i.1.val:=by omega
      have B:(j.1.val:ℤ)*((j.1.val:ℤ)+1)+1≤(i.1.val:ℤ)*((i.1.val:ℤ)+1):=by
        nlinarith [mul_nonneg (show 0≤(j.1.val:ℤ) by positivity) (show 0≤(i.1.val:ℤ)-j.1.val-1 by omega),
          mul_nonneg (show 0≤(i.1.val:ℤ) by positivity) (show 0≤(i.1.val:ℤ)-j.1.val-1 by omega)]
      have T:=mul_le_mul_of_nonneg_left B (show 0≤2*(k:ℤ)+1 by positivity)
      have D1:(i.1.val:ℤ)<k:=by omega
      have D2:(j.1.val:ℤ)<k:=by omega
      have D3 : (0:ℤ) ≤ (j.2.val:ℤ) := by positivity
      have D4:(i.2.val:ℤ)≤2*i.1.val:=by omega
      nlinarith only [T,E,D1,D2,D3,D4]
  have R:i.2.val=j.2.val:=by
    have T:=congrArg (fun a:ℕ ↦(2*(k:ℤ)+1)*((a:ℤ)*((a:ℤ)+1))+(a:ℤ)) W
    omega
  rcases i with ⟨a,b⟩;rcases j with ⟨c,d⟩
  have Z:a=c:=Fin.ext W
  subst c
  have B:b=d:=Fin.ext R
  subst d;rfl
theorem family_independent(k:ℕ):LinearIndependent ℂ (@vector k):=by
  apply Module.End.eigenvectors_linearIndependent' (separating k) (eigen k) (eigen_injective k)
  intro i
  refine ⟨?_,ladder_ne i.1.isLt (Nat.le_of_lt_succ i.2.isLt)⟩
  exact Module.End.mem_eigenspace_iff.mpr (actual_eigen i)
theorem mode_count(k:ℕ):Fintype.card (Index k)=k^2:=by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction k with
  |zero=>simp
  |succ k ih=>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    ring
theorem finrank_match(k:ℕ):Fintype.card (Index k)=Module.finrank ℂ (Mat k):=by
  rw [mode_count,Module.finrank_matrix];simp [pow_two]
def harmonics(k:ℕ):Basis (Index k) ℂ (Mat k):=
  basisOfLinearIndependentOfCardEqFinrank' (@vector k) (family_independent k) (finrank_match k)
theorem actual_basis(k:ℕ)(i:Index k):
    lap (harmonics k i)=((i.1.val:ℂ)*(i.1.val+1)) • harmonics k i:=by
  unfold harmonics
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  exact ladder_lap i.1.val i.2.val
#print axioms power_entry
#print axioms ladder_ne
#print axioms family_independent
#print axioms actual_basis
end AdS5CFT4.Localization.N1StarFuzzyBasis
