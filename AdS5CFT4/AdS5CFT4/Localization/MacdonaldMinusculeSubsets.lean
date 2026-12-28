import AdS5CFT4.Localization.MacdonaldLineVacuum
/-! # Actual arbitrary-rank minuscule antisymmetric difference operators
The degree-k elementary Macdonald operator sums over all k-element
coordinate shifts (arXiv:2606.16660 5.14). At the torus pole point,
all but the contiguous top k subset vanish because exactly one
root numerator vanishes across an internal cut. -/
open Finset
noncomputable section
namespace AdS5CFT4.Localization.MacdonaldLine
variable {K:Type*} [Field K]
def chooseTri(k:ℕ):ℕ:=∑i∈range k,i
theorem tri_succ(k:ℕ):chooseTri (k+1)=chooseTri k+k:=by rw [chooseTri,sum_range_succ];rfl
theorem tri_add(l k:ℕ):chooseTri (l+k)=chooseTri l+chooseTri k+l*k:=by
  induction k with
  | zero=>simp [chooseTri]
  | succ k ih=>rw [Nat.add_succ,tri_succ,tri_succ,ih];ring
theorem chooseTri_formula(k:ℕ):chooseTri k=k*(k-1)/2:=by
  unfold chooseTri
  exact Finset.sum_range_id k
def top(l k:ℕ):Finset ℕ:=Ico l (l+k)
theorem top_card(l k:ℕ):(top l k).card=k:=by simp [top]
theorem top_mem(l k:ℕ):top l k∈(range (l+k)).powersetCard k:=by
  rw [mem_powersetCard,top_card]
  refine ⟨?_,rfl⟩
  intro i hi;exact mem_range.mpr ((mem_Ico.mp hi).2)
theorem top_compl(l k:ℕ):range (l+k)\top l k=range l:=by
  ext i;simp only [mem_sdiff,mem_range,top,mem_Ico];omega
def shiftSubset(q:K)(I:Finset ℕ)(x:Config K):Config K:=
  fun i↦if i∈I then q*x i else x i
def plusSubset(N k:ℕ)(t:K)(x:Config K)(I:Finset ℕ):K:=
  t^(chooseTri k)*∏i∈I,∏j∈(range N)\I,(t*x i-x j)/(x i-x j)
def minusSubset(N k:ℕ)(t:K)(x:Config K)(I:Finset ℕ):K:=
  (t^(chooseTri k))⁻¹*∏i∈I,∏j∈(range N)\I,(x j-t⁻¹*x i)/(x j-x i)
def Dplus(N k:ℕ)(q t:K)(f:Obs K):Obs K:=fun x↦
  ∑I∈(range N).powersetCard k,plusSubset N k t x I*f (shiftSubset q I x)
def Dminus(N k:ℕ)(q t:K)(f:Obs K):Obs K:=fun x↦
  ∑I∈(range N).powersetCard k,minusSubset N k t x I*f (shiftSubset q⁻¹ I x)
/-- Normalization in D_N⁻¹ D_{N-k} after the factor t per cross-root pair. -/
theorem opposite_prefactor{t:K}(ht:t≠0)(l k:ℕ):
    (t^chooseTri (l+k))⁻¹*t^chooseTri l*t^(l*k)=(t^chooseTri k)⁻¹:=by
  rw [tri_add,pow_add,pow_add]
  field_simp [pow_ne_zero _ ht] <;> ring
theorem shiftSubset_inverse{q:K}(hq:q≠0)(I:Finset ℕ)(x:Config K):
    shiftSubset q⁻¹ I (shiftSubset q I x)=x:=by
  funext i;by_cases H:i∈I <;> simp [shiftSubset,H,←mul_assoc,hq]
theorem subset_return_only{q:K}(hq:q≠0)(hq1:q≠1)(I J:Finset ℕ)(x:Config K)
    (hx:∀i,x i≠0):shiftSubset q⁻¹ J (shiftSubset q I x)=x ↔ I=J:=by
  constructor
  · intro E
    ext i
    have H:=congrFun E i
    by_cases A:i∈I <;> by_cases B:i∈J
    · exact iff_of_true A B
    · exfalso
      simp only [shiftSubset,A,B,ite_true,ite_false] at H
      have P:q*x i=1*x i:=by simpa using H
      exact hq1 (mul_right_cancel₀ (hx i) P)
    · exfalso
      simp only [shiftSubset,A,B,ite_true,ite_false] at H
      have P:q⁻¹*x i=1*x i:=by simpa using H
      have Q:q⁻¹=1:=mul_right_cancel₀ (hx i) P
      apply hq1
      have R:=congrArg Inv.inv Q
      simpa using R
    · exact iff_of_false A B
  · rintro rfl
    exact shiftSubset_inverse hq I x
theorem subset_product_formula(N k:ℕ)(q t:K)(x:Config K)(f:Obs K):
    Dplus N k q t (Dminus N k q t f) x=
      ∑I∈(range N).powersetCard k,∑J∈(range N).powersetCard k,
        plusSubset N k t x I*minusSubset N k t (shiftSubset q I x) J*
          f (shiftSubset q⁻¹ J (shiftSubset q I x)):=by
  unfold Dplus Dminus
  apply sum_congr rfl;intro I _
  rw [mul_sum]
  apply sum_congr rfl;intro J _
  ring
theorem cutoff_gap(l k:ℕ){I:Finset ℕ}(hI:I∈(range (l+k)).powersetCard k)
    (H:I≠top l k):∃i∈I,i+1∈range (l+k)\I:=by
  obtain ⟨hsub,hcard⟩:=mem_powersetCard.mp hI
  by_contra! NG
  have cl:∀i∈I,i+1<l+k→i+1∈I:=by
    intro i hi L
    by_contra bad
    exact NG i hi (mem_sdiff.mpr ⟨mem_range.mpr L,bad⟩)
  have allUp(i:ℕ)(hi:i∈I):∀j:ℕ,i≤j→j<l+k→j∈I:=by
    intro j
    induction j with
    | zero=>
      intro J _
      have E:i=0:=by omega
      simpa [E] using hi
    | succ j ih=>
      intro J L
      by_cases E:i=j+1
      · simpa [E] using hi
      · exact cl j (ih (by omega) (by omega)) (by omega)
  by_cases E:∃i∈I,i<l
  · obtain ⟨i,hi,il⟩:=E
    have T:top l k⊆I:=by
      intro j hj
      obtain ⟨J,L⟩:=mem_Ico.mp hj
      exact allUp i hi j (by omega) L
    exact H (eq_of_subset_of_card_le T (by rw [hcard,top_card])).symm
  · have T:I⊆top l k:=by
      intro i hi
      apply mem_Ico.mpr
      exact ⟨by by_contra! bad;exact E ⟨i,hi,bad⟩,mem_range.mp (hsub hi)⟩
    exact H (eq_of_subset_of_card_le T (by rw [hcard,top_card]))
theorem inactive_subset(t:ℝ)(l k:ℕ){I:Finset ℕ}(hI:I∈(range (l+k)).powersetCard k)
    (H:I≠top l k):plusSubset (l+k) k t (vacuum t) I=0:=by
  obtain ⟨i,hi,hj⟩:=cutoff_gap l k hI H
  unfold plusSubset
  have E:∏a∈I,∏b∈(range (l+k))\I,(t*vacuum t a-vacuum t b)/(vacuum t a-vacuum t b)=0:=by
    apply prod_eq_zero hi
    apply prod_eq_zero hj
    unfold vacuum
    rw [pow_succ];ring
  rw [E,mul_zero]
theorem only_top(t q:ℝ)(l k:ℕ)(f:Obs ℝ):
    Dplus (l+k) k q t f (vacuum t)=
      plusSubset (l+k) k t (vacuum t) (top l k)*f (shiftSubset q (top l k) (vacuum t)):=by
  unfold Dplus
  apply sum_eq_single_of_mem (top l k) (top_mem l k)
  intro I hi H
  rw [inactive_subset t l k hi H,zero_mul]
def subsetReturn(N k:ℕ)(q t:K)(x:Config K):K:=
    ∑I∈(range N).powersetCard k,
      plusSubset N k t x I*minusSubset N k t (shiftSubset q I x) I
theorem only_top_return(q t:ℝ)(l k:ℕ):
    subsetReturn (l+k) k q t (vacuum t)=
      plusSubset (l+k) k t (vacuum t) (top l k)*
      minusSubset (l+k) k t (shiftSubset q (top l k) (vacuum t)) (top l k):=by
  unfold subsetReturn
  apply sum_eq_single_of_mem (top l k) (top_mem l k)
  intro I hi H
  rw [inactive_subset t l k hi H,zero_mul]
#print axioms opposite_prefactor
#print axioms subset_return_only
#print axioms subset_product_formula
#print axioms only_top
#print axioms only_top_return
end AdS5CFT4.Localization.MacdonaldLine
