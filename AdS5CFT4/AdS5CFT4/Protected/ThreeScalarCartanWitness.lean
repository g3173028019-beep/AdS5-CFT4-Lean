import AdS5CFT4.Protected.ThreeScalarCartanRank
/-! Actual nonzero traceless commuting Cartan witness at every
rank N≥4, built from the three independent adjacent differences
of the first four color eigenvalues. The selected trace Gram
is the A3 Cartan matrix and its determinant is 4. -/
noncomputable section
namespace AdS5CFT4.Protected.ThreeScalarGram
open Matrix Finset

def first{N:ℕ}(hN:4≤N)(i:Fin 3):Fin N:=⟨i.val,by omega⟩
def next{N:ℕ}(hN:4≤N)(i:Fin 3):Fin N:=⟨i.val+1,by omega⟩
def δ{N:ℕ}(a b:Fin N):ℂ:=if a=b then 1 else 0
def witness{N:ℕ}(hN:4≤N):Chart N:=fun i a=>δ (first hN i) a-δ (next hN i) a

lemma delta_sum{N:ℕ}(a:Fin N):(∑j:Fin N,δ a j)=1:=by simp [δ]
lemma delta_pair{N:ℕ}(a b:Fin N):(∑j:Fin N,δ a j*δ b j)=δ a b:=by
 rw [sum_eq_single a]
 · simp [δ,eq_comm]
 · intro j _ H;simp [δ,Ne.symm H]
 · simp

theorem witness_tracefree{N:ℕ}(hN:4≤N):traceless (witness hN):=by
 intro i
 unfold witness
 rw [sum_sub_distrib,delta_sum,delta_sum,sub_self]

lemma gram_witness_read{N:ℕ}(hN:4≤N)(i j:Fin 3):
 gram N (witness hN) i j=
 δ (first hN i) (first hN j)-δ (first hN i) (next hN j)-
 δ (next hN i) (first hN j)+δ (next hN i) (next hN j):=by
 unfold gram witness
 have E(a:Fin N):(δ (first hN i) a-δ (next hN i) a)*(δ (first hN j) a-δ (next hN j) a)=
 δ (first hN i) a*δ (first hN j) a-δ (first hN i) a*δ (next hN j) a-
 δ (next hN i) a*δ (first hN j) a+δ (next hN i) a*δ (next hN j) a:=by ring
 simp_rw [E,sum_add_distrib,sum_sub_distrib,delta_pair]

theorem actual_cartan_gram{N:ℕ}(hN:4≤N):gram N (witness hN)=!![2,-1,0;-1,2,-1;0,-1,2]:=by
 ext i j
 rw [gram_witness_read]
 fin_cases i <;>fin_cases j <;>norm_num [δ,first,next,Fin.ext_iff]

theorem true_rank_four_witness{N:ℕ}(hN:4≤N):
 ∃x:Chart N,traceless x∧detGram N x=4:=by
 refine ⟨witness hN,witness_tracefree hN,?_⟩
 rw [detGram,actual_cartan_gram]
 norm_num [Matrix.det_fin_three]

theorem actual_finite_rank_threshold(N:ℕ):
 (∃x:Chart N,traceless x∧detGram N x≠0)↔4≤N:=by
 constructor
 · rintro ⟨x,h,nonzero⟩
   by_contra H;exact nonzero (no_commuting_degree_six (by omega) x h)
 · intro H
   obtain ⟨x,h,v⟩:=true_rank_four_witness H
   exact ⟨x,h,by rw [v];norm_num⟩

#print axioms true_rank_four_witness
#print axioms actual_finite_rank_threshold
end AdS5CFT4.Protected.ThreeScalarGram
