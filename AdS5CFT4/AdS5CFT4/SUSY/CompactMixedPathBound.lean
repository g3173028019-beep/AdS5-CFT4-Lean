import AdS5CFT4.SUSY.CompactMixedPairNorm
/-! The actual contracted two-annihilator matrix paths form a
positive subset of all ordered color pairs, at all finite ranks. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def pathNorm{N:ℕ}(A B:Color N→Op N)(v:Mix N):ℝ:=
  ∑i:Fin N,∑j:Fin N,∑k:Fin N,normG (A (k,j) (B (i,k) v))

lemma color_path_subset{N:ℕ}(f:Color N→Color N→ℝ)(h:∀p q,0≤f p q):
    (∑i:Fin N,∑j:Fin N,∑k:Fin N,f (k,j) (i,k))≤
      ∑q:Color N,∑p:Color N,f p q:=by
  calc
    _=∑i:Fin N,∑k:Fin N,∑j:Fin N,f (k,j) (i,k):=by
      apply Finset.sum_congr rfl;intro i _
      rw [Finset.sum_comm]
    _≤∑i:Fin N,∑k:Fin N,∑l:Fin N,∑j:Fin N,f (l,j) (i,k):=by
      apply Finset.sum_le_sum;intro i _
      apply Finset.sum_le_sum;intro k _
      apply Finset.single_le_sum (f:=fun l:Fin N=>∑j:Fin N,f (l,j) (i,k)) _ (Finset.mem_univ k)
      intro l _
      exact Finset.sum_nonneg fun j _=>h (l,j) (i,k)
    _=_:=by simp only [Fintype.sum_prod_type,Color]

set_option backward.isDefEq.respectTransparency true in
lemma actual_path_norm_bound{N:ℕ}(A B:Color N→Op N)(v:Mix N):
    pathNorm A B v≤∑q:Color N,∑p:Color N,normG (A p (B q v)):=by
  unfold pathNorm
  exact color_path_subset (N:=N) (fun p q=>normG (A p (B q v))) (fun p q=>normG_nonneg (A p (B q v)))

lemma real_double_factor{N:ℕ}(a:ℝ)(f g:Fin N→Fin N→ℝ):
    (∑i:Fin N,∑j:Fin N,a*(f i j+g i j))=
      a*((∑i:Fin N,∑j:Fin N,f i j)+(∑i:Fin N,∑j:Fin N,g i j)):=by
  simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add]

lemma Bminus_each_bound{N:ℕ}(v:Mix N)(i j:Fin N):
    normG (Bminus i j v)≤(2*(N:ℝ))*
      ((∑k:Fin N,normG (FA (k,j) (BA (i,k) v)))+
       (∑k:Fin N,normG (BA (k,j) (FA (i,k) v)))):=by
  unfold Bminus
  simp only [LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply]
  calc
    _≤(N:ℝ)*(∑k:Fin N,normG (FA (k,j) (BA (i,k) v)-BA (k,j) (FA (i,k) v))) :=by
      simpa only [Fintype.card_fin] using normG_sum_bound (fun k:Fin N=>FA (k,j) (BA (i,k) v)-BA (k,j) (FA (i,k) v))
    _≤(N:ℝ)*(∑k:Fin N,2*(normG (FA (k,j) (BA (i,k) v))+normG (BA (k,j) (FA (i,k) v)))):=by
      gcongr
      exact normG_sub_bound _ _
    _=_:=by rw [←Finset.mul_sum,Finset.sum_add_distrib];ring

theorem actual_Bminus_bound{N:ℕ}(v:Mix N):
    ∑i:Fin N,∑j:Fin N,normG (Bminus i j v)≤
      2*(N:ℝ)*(pathNorm FA BA v+pathNorm BA FA v):=by
  calc
    _≤∑i:Fin N,∑j:Fin N,2*(N:ℝ)*
      ((∑k:Fin N,normG (FA (k,j) (BA (i,k) v)))+
       (∑k:Fin N,normG (BA (k,j) (FA (i,k) v)))):=by
      apply Finset.sum_le_sum;intro i _
      apply Finset.sum_le_sum;intro j _
      exact Bminus_each_bound v i j
    _=_:=real_double_factor (2*(N:ℝ)) (fun i j=>∑k:Fin N,normG (FA (k,j) (BA (i,k) v))) (fun i j=>∑k:Fin N,normG (BA (k,j) (FA (i,k) v)))

lemma Fminus_each_bound{N:ℕ}(v:Mix N)(i j:Fin N):
    normG (Fminus i j v)≤(N:ℝ)*(∑k:Fin N,normG (FA (k,j) (FA (i,k) v))):=by
  unfold Fminus
  simp only [LinearMap.sum_apply,Module.End.mul_apply]
  simpa only [Fintype.card_fin] using normG_sum_bound (fun k:Fin N=>FA (k,j) (FA (i,k) v))

theorem actual_Fminus_bound{N:ℕ}(v:Mix N):
    ∑i:Fin N,∑j:Fin N,normG (Fminus i j v)≤(N:ℝ)*pathNorm FA FA v:=by
  calc
    _≤∑i:Fin N,∑j:Fin N,(N:ℝ)*(∑k:Fin N,normG (FA (k,j) (FA (i,k) v))):=by
      apply Finset.sum_le_sum;intro i _
      apply Finset.sum_le_sum;intro j _
      exact Fminus_each_bound v i j
    _=_:=by simp only [pathNorm,Finset.mul_sum]

#print axioms actual_path_norm_bound
#print axioms actual_Bminus_bound
#print axioms actual_Fminus_bound
end AdS5CFT4.SUSY.CompactMixed
