import AdS5CFT4.Localization.SchurGasFinite
import AdS5CFT4.Localization.SchurGasKernel
/-! # Actual absolutely summable finite-rank occupation measure
All injective assignments of N half-odd Fourier modes, counted
with 1/N!. Every finite subset of assignments fits into a finite
product of mode subsets. The nonnegative sum is therefore bounded
by the full one-body sum to the Nth power. Genuine directed
limits of finite Fourier cutoffs are used, not a formal expansion.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas
def allowed(n:ℕ)(s:Finset ℤ):Finset (Fin n→ℤ):=Fintype.piFinset (fun _:Fin n↦s)
def productWeight{n:ℕ}(r:ℝ)(a:Fin n→ℤ):ℝ:=∏i,lambda r (a i)
def occupation{n:ℕ}(r:ℝ)(a:Fin n→ℤ):ℝ:=
  if Function.Injective a then productWeight r a else 0
theorem product_nonneg{n:ℕ}{r:ℝ}(R:0<r)(a:Fin n→ℤ):0≤productWeight r a:=
  prod_nonneg (fun i _↦(positive R (a i)).le)
theorem occupation_nonneg{n:ℕ}{r:ℝ}(R:0<r)(a:Fin n→ℤ):0≤occupation r a:=by
  unfold occupation;split_ifs <;>simp [product_nonneg R]
theorem occupation_le{n:ℕ}{r:ℝ}(R:0<r)(a:Fin n→ℤ):occupation r a≤productWeight r a:=by
  unfold occupation;split_ifs <;>simp [product_nonneg R]
theorem sum_products(n:ℕ)(r:ℝ)(s:Finset ℤ):
    ∑a∈allowed n s,productWeight r a=(∑p∈s,lambda r p)^n:=by
  unfold allowed productWeight
  rw [Finset.sum_prod_piFinset]
  simp
theorem all_finite_bound(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(T:Finset (Fin n→ℤ)):
    ∑a∈T,occupation r a≤(total r)^n:=by
  let s:=T.biUnion (fun a↦univ.image a)
  have S:T⊆allowed n s:=by
    intro a A
    apply Fintype.mem_piFinset.mpr
    intro i;apply mem_biUnion.mpr
    exact ⟨a,A,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  calc _≤∑a∈allowed n s,occupation r a:=sum_le_sum_of_subset_of_nonneg S (fun a _ _↦occupation_nonneg R a)
       _≤∑a∈allowed n s,productWeight r a:=sum_le_sum (fun a _↦occupation_le R a)
       _=(∑p∈s,lambda r p)^n:=sum_products n r s
       _≤(total r)^n:=pow_le_pow_left₀ (sum_nonneg (fun p _↦(positive R p).le))
         ((weight_summable R R1).sum_le_tsum s (fun p _↦(positive R p).le)) _
theorem occupation_summable(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    Summable (occupation r : (Fin n→ℤ)→ℝ):=
  summable_of_sum_le (fun a↦occupation_nonneg R a) (all_finite_bound n R R1)
theorem allowed_tendsto(n:ℕ):
    Tendsto (allowed n) atTop atTop:=by
  apply tendsto_atTop_finset_of_monotone
  · intro s t S a A
    exact Fintype.mem_piFinset.mpr (fun i↦S (Fintype.mem_piFinset.mp A i))
  · intro a
    refine ⟨univ.image a,Fintype.mem_piFinset.mpr ?_⟩
    intro i;exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
theorem occupation_limit(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    Tendsto (fun s:Finset ℤ↦∑a∈allowed n s,occupation r a) atTop
      (𝓝 (∑'a:Fin n→ℤ,occupation r a)):=
  (occupation_summable n R R1).hasSum.comp (allowed_tendsto n)

theorem subtype_sum(n:ℕ)(r:ℝ)(s:Finset ℤ):
    (∑a:Fin n→s,if Function.Injective a then
      occWeight (fun p:s↦(lambda r (p:ℤ):ℂ)) a else 0)=
      ∑a∈allowed n s,(occupation r a:ℂ):=by
  classical
  apply Finset.sum_bij (fun a _ i↦(a i:ℤ))
  · intro a _
    apply Fintype.mem_piFinset.mpr
    intro i;exact (a i).property
  · intro a _ b _ E
    funext i;apply Subtype.ext;exact congrFun E i
  · intro a A
    have H:=Fintype.mem_piFinset.mp A
    exact ⟨fun i↦⟨a i,H i⟩,mem_univ _,rfl⟩
  · intro a _
    have E:Function.Injective a↔Function.Injective (fun i↦(a i:ℤ)):=by
      constructor
      · intro H;exact Subtype.val_injective.comp H
      · intro H i j J;exact H (congrArg Subtype.val J)
    unfold occupation
    by_cases H:Function.Injective a
    · simp [H,E.mp H,occWeight,productWeight,Complex.ofReal_prod]
    · have J:¬Function.Injective (fun i↦(a i:ℤ)):=fun A↦H (E.mpr A)
      simp [H,J]
#print axioms occupation_summable
#print axioms occupation_limit
#print axioms subtype_sum
end AdS5CFT4.Localization.SchurGas
