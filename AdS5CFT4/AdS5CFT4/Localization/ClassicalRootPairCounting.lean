import AdS5CFT4.Localization.ClassicalRootMassRoots
/-! Exact positive-root counting in ordered physical eigenvalue
pairs. With an even root test, the two long/pair signs each yield
one half of the corresponding ordered pair statistic. The axial
B/C roots remain a separate single-color sum. -/
open Finset Real
noncomputable section
namespace AdS5CFT4.Localization.ClassicalRootMass
lemma symmetric_pair_count(n:ℕ)(f:Fin (n+2)→Fin (n+2)→ℝ)(F:∀i j,f i j=f j i):
    2*(∑i:Fin (n+2),∑j∈Ioi i,f i j)=
      ∑i:Fin (n+2),∑l:Fin (n+1),f i (i.succAbove l):=by
  have Hmark (i:Fin (n+2)):(∑l:Fin (n+1),f i (i.succAbove l))=
      ∑j:Fin (n+2),if i=j then 0 else f i j:=by
    rw [Fin.sum_univ_succAbove _ i]
    simp [Fin.ne_succAbove]
  have Htrich (i j:Fin (n+2)):(if i=j then 0 else f i j)=
      (if i < j then f i j else 0)+(if j < i then f j i else 0):=by
    rcases lt_trichotomy i j with H|H|H
    · simp [H,H.ne,not_lt_of_ge H.le]
    · subst j;simp
    · simp [H,H.ne',not_lt_of_ge H.le,F i j]
  have Hfilter (i:Fin (n+2)):(∑j:Fin (n+2),if i < j then f i j else 0)=∑j∈Ioi i,f i j:=by
    rw [←sum_filter]
    congr 1
    ext j
    simp
  simp_rw [Hmark,Htrich,sum_add_distrib]
  rw [sum_comm (f:=fun i j:Fin (n+2)↦if j < i then f j i else 0)]
  simp_rw [Hfilter]
  ring
theorem count_positive_roots(n k:ℕ)(x:cartan (n+2))(g:ℝ→ℝ)(E:∀z,g (-z)=g z):
    (∑r∈roots (n+2) k,g (rootVal k x r))=
      ((∑i:Fin (n+2),∑l:Fin (n+1),g (x i-x (i.succAbove l)))+
       (∑i:Fin (n+2),∑l:Fin (n+1),g (x i+x (i.succAbove l))))/2+
      (if k=0 then 0 else ∑i:Fin (n+2),g ((k:ℝ)*x i)):=by
  rw [root_sum k x g]
  have F(i j:Fin (n+2)):g (x i-x j)=g (x j-x i):=by
    rw [show x i-x j=-(x j-x i) by ring,E]
  have J:=symmetric_pair_count n (fun i j↦g (x i+x j)) (by intro i j;rw [add_comm])
  simp only [sum_add_distrib]
  -- Reorient the first unordered sum only; the ordered test is
  -- unchanged because each summand is even.
  have A:(∑i:Fin (n+2),∑j∈Ioi i,g (x j-x i))=
      ∑i:Fin (n+2),∑j∈Ioi i,g (x i-x j):=by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact (F i j).symm
  have B:=symmetric_pair_count n (fun i j↦g (x i-x j)) F
  have D:(∑i:Fin (n+2),∑j∈Ioi i,g (x j+x i))=
      ∑i:Fin (n+2),∑j∈Ioi i,g (x i+x j):=by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [add_comm]
  rw [A,D,←B,←J]
  ring
#print axioms count_positive_roots
end AdS5CFT4.Localization.ClassicalRootMass
