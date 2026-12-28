import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Polynomial.BigOperators
/-! General genuine finite rational expansion using monic linear
polynomial partial fractions. Proper degree rules out the polynomial
quotient. No analytic contour theorem or S=4 residue premise. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MirrorPolePeriod
open Polynomial Finset
set_option backward.isDefEq.respectTransparency false
def lin(p:ℂ):Polynomial ℂ:=X-C p
def poleDen(s:Finset ℂ)(n:ℂ→ℕ):Polynomial ℂ:=∏p∈s,lin p^n p
theorem lin_monic(p:ℂ):(lin p).Monic:=monic_X_sub_C p
theorem poleDen_monic(s:Finset ℂ)(n:ℂ→ℕ):(poleDen s n).Monic:=
  monic_prod_of_monic s _ fun p _=>(lin_monic p).pow _
theorem poleDen_degree(s:Finset ℂ)(n:ℂ→ℕ):
    (poleDen s n).natDegree=∑p∈s,n p:=by
  unfold poleDen
  rw [natDegree_prod_of_monic]
  · apply sum_congr rfl
    intro p _
    rw [(lin_monic p).natDegree_pow]
    simp [lin]
  · intro p _;exact (lin_monic p).pow _
theorem linear_const {p:Polynomial ℂ}(D:p.degree<1):p=C (p.coeff 0):=by
  apply eq_C_of_natDegree_le_zero
  by_cases Z:p=0
  · simp [Z]
  · have E:(p.natDegree:ℤ)<1:=by
      have K: p.natDegree<1:=(natDegree_lt_iff_degree_lt Z).2 (by simpa using D)
      exact_mod_cast K
    omega

theorem proper_atom_degree(s:Finset ℂ)(n:ℂ→ℕ){p:ℂ}(P:p∈s)(j:Fin (n p))(c:ℂ):
    (C c*lin p^j.val*poleDen (s.erase p) n).degree<(poleDen s n).degree:=by
  by_cases Z:c=0
  · rw [Z,C_0,zero_mul,zero_mul,degree_zero,bot_lt_iff_ne_bot,degree_ne_bot]
    exact (poleDen_monic s n).ne_zero
  have A:(lin p^j.val).Monic:=(lin_monic p).pow _
  have B: (poleDen (s.erase p) n).Monic:=poleDen_monic _ _
  have E:(C c*lin p^j.val*poleDen (s.erase p) n).natDegree=j.val+∑q∈s.erase p,n q:=by
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr Z) A.ne_zero) B.ne_zero,
      natDegree_C_mul Z,(lin_monic p).natDegree_pow]
    simp [lin,poleDen_degree]
  rw [degree_eq_natDegree (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr Z) A.ne_zero) B.ne_zero),
    degree_eq_natDegree (poleDen_monic s n).ne_zero,E,poleDen_degree,
    ←Finset.add_sum_erase s n P]
  exact Nat.cast_lt.mpr (by omega)

theorem proper_linear_expansion(s:Finset ℂ)(n:ℂ→ℕ)(f:Polynomial ℂ)
    (D:f.degree<(poleDen s n).degree):
    ∃ c:(p:ℂ)→Fin (n p)→ℂ,
      f=∑p∈s,∑j:Fin (n p),C (c p j)*lin p^j.val*poleDen (s.erase p) n:=by
  classical
  have H: Set.Pairwise (↑s:Set ℂ) (fun p q=>IsCoprime (lin p) (lin q)):=by
    intro p _ q _ N
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr N).isUnit
  obtain ⟨q,r,R,F⟩:=eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow (s:=s) f
    (fun p _=>lin_monic p) H n
  let c:(p:ℂ)→Fin (n p)→ℂ:=fun p j=>(r p j).coeff 0
  let A:=∑p∈s,∑j:Fin (n p),C (c p j)*lin p^j.val*poleDen (s.erase p) n
  have M:(∑p∈s,∑j:Fin (n p),r p j*lin p^j.val*poleDen (s.erase p) n)=A:=by
    change _=∑p∈s,∑j:Fin (n p),C (c p j)*lin p^j.val*poleDen (s.erase p) n
    apply sum_congr rfl
    intro p P
    apply sum_congr rfl
    intro j _
    have D0: (r p j).degree<1:=by
      have T:=R p P j
      rwa [lin,degree_X_sub_C] at T
    have C0:r p j=C (c p j):=linear_const D0
    rw [C0]
  have B:f=q*poleDen s n+A:=by
    change f=q*(∏p∈s,lin p^n p)+A
    exact F.trans (congrArg (fun k:Polynomial ℂ=>q*poleDen s n+k) M)
  have AD:A.degree<(poleDen s n).degree:=by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff ?_).2 fun p P=>?_ )
    · rw [bot_lt_iff_ne_bot,degree_ne_bot];exact (poleDen_monic s n).ne_zero
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff ?_).2 fun j _=>proper_atom_degree s n P j (c p j))
    rw [bot_lt_iff_ne_bot,degree_ne_bot];exact (poleDen_monic s n).ne_zero
  have Z:q=0:=by
    by_contra N
    have T:(q*poleDen s n).degree<(poleDen s n).degree:=by
      rw [←show f-A=q*poleDen s n by rw [B];ring]
      exact (degree_sub_le f A).trans_lt (max_lt D AD)
    rw [degree_eq_natDegree (mul_ne_zero N (poleDen_monic s n).ne_zero),
      natDegree_mul N (poleDen_monic s n).ne_zero,
      degree_eq_natDegree (poleDen_monic s n).ne_zero] at T
    exact (not_lt_of_ge (by exact_mod_cast (Nat.le_add_left (poleDen s n).natDegree q.natDegree))) T
  refine ⟨c,?_⟩
  rw [B,Z,zero_mul,zero_add]
end AdS5CFT4.Perturbative.MirrorPolePeriod
#print axioms AdS5CFT4.Perturbative.MirrorPolePeriod.proper_linear_expansion
