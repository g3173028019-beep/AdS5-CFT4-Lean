import AdS5CFT4.SUSY.FullMixedPlanarRealLimit
/-! A uniform bound for true eigenvalues of the common finite
stable quotient as |1/N|<=1, using the actual finite matrix
eigenvector and a maximal-magnitude component. This is a
finite spectral bound, not a statement on all field states
at arbitrary dimensions. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset Matrix Polynomial
open scoped Classical BigOperators
theorem mat_family_bound {ι:Type*}[Fintype ι](A B:Matrix ι ι ℂ)(t e:ℂ)(ht:‖t‖≤1)
    (x:ι→ℂ)(X:x≠0)(E:(A+t • B).mulVec x=e • x):
    ‖e‖≤∑i:ι,∑j:ι,(‖A i j‖+‖B i j‖):=by
  classical
  have X0:∃i,x i≠0:=by
    by_contra H
    push_neg at H
    apply X
    funext i
    exact H i
  obtain ⟨k,hk⟩:=X0
  obtain ⟨i,hi,Max⟩:=Finset.exists_max_image (univ:Finset ι) (fun j=>‖x j‖) ⟨k,mem_univ _⟩
  have I:0<‖x i‖:=(norm_pos_iff.mpr hk).trans_le (Max k (mem_univ _))
  have row(j:ι):‖A i j+t*B i j‖≤‖A i j‖+‖B i j‖:=by
    calc
      _≤‖A i j‖+‖t*B i j‖:=norm_add_le _ _
      _≤_:=by rw [norm_mul];nlinarith [norm_nonneg (B i j)]
  have P:=congrFun E i
  change (∑j:ι,(A i j+t*B i j)*x j)=e*x i at P
  have U:‖e‖*‖x i‖≤(∑j:ι,(‖A i j‖+‖B i j‖))*‖x i‖:=by
    calc
      _=‖∑j:ι,(A i j+t*B i j)*x j‖:=by rw [P,norm_mul]
      _≤∑j:ι,‖(A i j+t*B i j)*x j‖:=norm_sum_le _ _
      _≤∑j:ι,(‖A i j‖+‖B i j‖)*‖x i‖:=by
        apply sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul (row j) (Max j (mem_univ _)) (norm_nonneg _) (by positivity)
      _=_:=by rw [sum_mul]
  have D:‖e‖≤∑j:ι,(‖A i j‖+‖B i j‖):= le_of_mul_le_mul_right U I
  exact D.trans (single_le_sum (f:=fun r:ι=>∑j:ι,(‖A r j‖+‖B r j‖)) (fun r _=>sum_nonneg (fun j _=>by positivity)) hi)

theorem stable_uniform_root_bound {K L m:ℕ}(h:LPair K L→LPair K L→ℂ):
    ∃R:ℝ,0≤R∧∀t e:ℂ,‖t‖≤1→(stableFamily (m:=m) h t).charpoly.IsRoot e→‖e‖≤R:=by
  classical
  let b:=Module.Free.chooseBasis ℂ (StableQuot K L m)
  let A:=LinearMap.toMatrix b b (stablePlanarH h)
  let B:=LinearMap.toMatrix b b (stableNonplanarH h)
  refine ⟨∑i,∑j,(‖A i j‖+‖B i j‖),by positivity,?_⟩
  intro t e T H
  obtain ⟨v,V⟩:=((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr H).exists_hasEigenvector
  have E:stableFamily h t v=e • v:=Module.End.mem_eigenspace_iff.mp V.1
  have X:(fun i=>b.repr v i)≠0:=by
    intro X0
    apply V.2
    apply b.repr.injective
    rw [map_zero]
    ext i
    exact congrFun X0 i
  have Q:(A+t • B).mulVec (b.repr v)=e • (b.repr v: _→ℂ):=by
    change (LinearMap.toMatrix b b (stablePlanarH h)+t • LinearMap.toMatrix b b (stableNonplanarH h)).mulVec _=_
    rw [←map_smul,←map_add,LinearMap.toMatrix_mulVec_repr]
    change (b.repr (stableFamily h t v):_→ℂ)=_
    rw [E,map_smul]
    rfl
  exact mat_family_bound A B t e T _ X Q

#print axioms mat_family_bound
#print axioms stable_uniform_root_bound
end AdS5CFT4.SUSY.FullMixed
