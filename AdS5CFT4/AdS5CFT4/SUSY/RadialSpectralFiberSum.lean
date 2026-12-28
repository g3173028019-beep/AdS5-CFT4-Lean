import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Group a true summable positive discrete measure by its
actual energy map. The fiber bijection and weighted change
of order use absolute sums and do not require finite
degeneracy or an enumeration of distinct energies. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialSpectralInverse

abbrev Fiber {ι:Type*}(E:ι→ℝ)(e:ℝ):={p:ι // E p=e}

def groupEquiv {ι:Type*}(E:ι→ℝ):(Σe:ℝ,Fiber E e)≃ι where
  toFun p:=p.2.1
  invFun p:=⟨E p,⟨p,rfl⟩⟩
  left_inv p:=by rcases p with ⟨e,p,h⟩;subst e;rfl
  right_inv _:=rfl

def groupWeight {ι:Type*}(E:ι→ℝ)(f:ι→ℝ)(e:ℝ):ℝ:=∑'p:Fiber E e,f p.1

theorem group_sum {ι:Type*}(E:ι→ℝ)(f:ι→ℝ)(S:Summable f)(N:∀p,0≤f p):
    Summable (groupWeight E f) ∧ (∑'e,groupWeight E f e)=∑'p,f p:=by
  have A:Summable (fun p:(Σe:ℝ,Fiber E e)=>f p.2.1):=
    (groupEquiv E).summable_iff.mpr S
  have B:=(summable_sigma_of_nonneg (fun p:(Σe:ℝ,Fiber E e)=>N p.2.1)).mp A
  refine ⟨B.2,?_⟩
  unfold groupWeight
  rw [←A.tsum_sigma' B.1]
  exact (groupEquiv E).tsum_eq f

theorem group_weighted {ι:Type*}(E:ι→ℝ)(f:ι→ℝ)(g:ℝ→ℝ)(e:ℝ):
    groupWeight E (fun p=>f p*g (E p)) e=groupWeight E f e*g e:=by
  unfold groupWeight
  rw [←tsum_mul_right]
  apply tsum_congr
  intro p
  change f p.1*g (E p.1)=f p.1*g e
  rw [p.2]

#print axioms group_sum
#print axioms group_weighted
end AdS5CFT4.SUSY.RadialSpectralInverse
