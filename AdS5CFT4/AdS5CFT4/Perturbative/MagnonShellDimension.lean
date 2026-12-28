import AdS5CFT4.Perturbative.MagnonShellCoefficients
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fintype.BigOperators
/-! # Actual 4Q-dimensional short shell: complete coordinate isomorphism.
The proof reconstructs every true total-degree eigenpolynomial from
its monomial coordinates, including both fermions and the empty
two-fermion component at Q=1. This is not just an occupation count. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc
open MvPolynomial Finset
set_option backward.isDefEq.respectTransparency false
abbrev Occupation (n:ℕ):=Σ x:Bool,Σ y:Bool,Fin (n+1-fc x y)
def basisExp (n:ℕ) (x y:Bool) (k:Fin (n+1-fc x y)):Bool→₀ℕ:=
  Finsupp.single false k.val+Finsupp.single true (n-fc x y-k.val)
theorem basisExp_false (n:ℕ) (x y:Bool) (k:Fin (n+1-fc x y)):(basisExp n x y k) false=k.val:=by simp [basisExp]
theorem basisExp_true (n:ℕ) (x y:Bool) (k:Fin (n+1-fc x y)):(basisExp n x y k) true=n-fc x y-k.val:=by simp [basisExp]
theorem basisExp_total (n:ℕ) (x y:Bool) (k:Fin (n+1-fc x y)):
    totalOccupation x y (basisExp n x y k)=n:=by
  unfold totalOccupation;rw [basisExp_false,basisExp_true]
  have K:=k.isLt
  omega
theorem basisExp_inj (n:ℕ) (x y:Bool):Function.Injective (basisExp n x y):=by
  intro k l H
  apply Fin.ext
  have E:=congrArg (fun d:Bool→₀ℕ=>d false) H
  rwa [basisExp_false,basisExp_false] at E
def coords (n:ℕ) (f:Wave) (i:Occupation n):ℂ:=(f i.1 i.2.1).coeff (basisExp n i.1 i.2.1 i.2.2)
def reconstruct (n:ℕ) (v:Occupation n→ℂ):Wave:=fun x y=>
  ∑k:Fin (n+1-fc x y),monomial (basisExp n x y k) (v ⟨x,y,k⟩)
theorem reconstruct_mem (n:ℕ) (v:Occupation n→ℂ):reconstruct n v∈shellSpace n:=by
  intro x y d D
  unfold reconstruct
  rw [coeff_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [coeff_monomial]
  split
  · rename_i E
    exact False.elim (D (by rw [E,basisExp_total]))
  · rfl
theorem coords_reconstruct (n:ℕ) (v:Occupation n→ℂ):coords n (reconstruct n v)=v:=by
  funext i
  rcases i with ⟨x,y,k⟩
  unfold coords reconstruct
  rw [coeff_sum]
  simp only [coeff_monomial,(basisExp_inj n x y).eq_iff]
  simp
theorem basisExp_of_total {n:ℕ} {x y:Bool} {d:Bool→₀ℕ} (D:totalOccupation x y d=n):
    ∃ k : Fin (n+1-fc x y),basisExp n x y k=d:=by
  unfold totalOccupation at D
  let k : Fin (n+1-fc x y) :=⟨d false,by omega⟩
  use k
  apply Finsupp.ext
  intro i
  cases i
  · rw [basisExp_false]
  · rw [basisExp_true];change n-fc x y-d false=d true;omega
theorem reconstruct_coords (n:ℕ) (f:Wave) (H:f∈shellSpace n):reconstruct n (coords n f)=f:=by
  funext x y
  apply MvPolynomial.ext
  intro d
  by_cases D:totalOccupation x y d=n
  · obtain ⟨k,K⟩:=basisExp_of_total D
    have E:=congrFun (coords_reconstruct n (coords n f)) ⟨x,y,k⟩
    change (reconstruct n (coords n f) x y).coeff (basisExp n x y k)=(f x y).coeff (basisExp n x y k) at E
    rwa [K] at E
  · have Z:(f x y).coeff d=0:=H x y d D
    rw [Z]
    unfold reconstruct
    rw [coeff_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [coeff_monomial]
    split
    · rename_i E
      exact False.elim (D (by rw [E,basisExp_total]))
    · rfl
def shellCoordinateEquiv (n:ℕ):shellSpace n ≃ₗ[ℂ] (Occupation n→ℂ) where
  toFun f:=coords n f
  invFun v:=⟨reconstruct n v,reconstruct_mem n v⟩
  left_inv f:=Subtype.ext (reconstruct_coords n f f.property)
  right_inv v:=coords_reconstruct n v
  map_add' f g:=by
    funext i;unfold coords
    exact MvPolynomial.coeff_add _ _ _
  map_smul' a f:=by
    funext i;unfold coords
    exact MvPolynomial.coeff_smul _ _ _
theorem occupation_card (n:ℕ) (N:0<n):Fintype.card (Occupation n)=4*n:=by
  simp [Occupation,Fintype.card_sigma,Fintype.sum_bool,fc]
  omega
theorem genuine_shell_dimension (n:ℕ) (N:0<n):Module.finrank ℂ (shellSpace n)=4*n:=by
  rw [(shellCoordinateEquiv n).finrank_eq,Module.finrank_fintype_fun_eq_card,occupation_card n N]
end AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc
#print axioms AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc.genuine_shell_dimension
