import AdS5CFT4.Localization.AnnularHermiteMeasure
import AdS5CFT4.Localization.AnnularHermiteEdgeLimit
/-! # The actual occupied-to-empty edge crossings
Finite polynomial degree implies strict bandedness, so the occupied
trace covariance is exactly a finite strip of matrix entries crossing
the Fermi edge. No infinite oscillator completeness hypothesis is
needed: finite composition is enough. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.Annular

def crossing(N p q:ℕ)(i j:ℕ):ℝ:=entry N p i j*entry N q j i

theorem split_range{f:ℕ→ℝ}(a b:ℕ):
    (∑i∈range (a+b),f i)=(∑i∈range a,f i)+∑i∈range b,f (a+i):=by
  rw [←sum_range_add_sum_Ico f (by omega: a≤a+b),sum_Ico_eq_sum_range]
  simp [add_comm]

theorem exact_crossing(n p q:ℕ):
    connected n p q=
      ∑i∈range (n+2),∑j∈range p,crossing (n+2) p q i (n+2+j):=by
  rw [measured_connected]
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ↦entry (n+2) (p+q) i i) (n+2)]
  have E(i:Fin (n+2)):(∑j:Fin (n+2),entry (n+2) p i j*entry (n+2) q j i)=
      ∑j∈range (n+2),entry (n+2) p i j*entry (n+2) q j i:=
    Fin.sum_univ_eq_sum_range (fun j:ℕ↦entry (n+2) p i j*entry (n+2) q j i) (n+2)
  simp_rw [E]
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ↦∑j∈range (n+2),entry (n+2) p i j*entry (n+2) q j i) (n+2)]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i I
  have H:i+p<n+2+p:=by have:=mem_range.mp I;omega
  rw [finite_composition (n+2) p q i i (n+2+p) H,split_range (a:=n+2) (b:=p)]
  unfold crossing
  ring

theorem edge_crossing(n p q:ℕ)(P:p≤n+2):
    connected n p q=
      ∑i∈range p,∑j∈range p,crossing (n+2) p q (n+2-p+i) (n+2+j):=by
  rw [exact_crossing]
  have H:=split_range (f:=fun i↦∑j∈range p,crossing (n+2) p q i (n+2+j)) (n+2-p) p
  rw [Nat.sub_add_cancel P] at H
  rw [H]
  have E:(∑i∈range (n+2-p),∑j∈range p,crossing (n+2) p q i (n+2+j))=0:=by
    apply sum_eq_zero
    intro i I
    apply sum_eq_zero
    intro j _
    unfold crossing
    rw [entry_band _ _ _ _ (Or.inl (by have:=mem_range.mp I;omega)),zero_mul]
  rw [E,zero_add]

def rectangularLimit(p q:ℕ):ℝ:=
    ∑i∈range p,∑j∈range p,walk p ((p:ℤ)+j-i)*walk q ((p:ℤ)+j-i)

theorem rectangular_edge_limit(p q:ℕ):
    Tendsto (fun n:ℕ↦connected n p q) atTop (𝓝 (rectangularLimit p q)):=by
  let C:=2*p+q
  let D:=C+2
  have S: Tendsto (fun n:ℕ↦∑i∈range p,∑j∈range p,
      crossing (n+D) p q (n+(D-p+i)) (n+(D+j))) atTop (𝓝 (rectangularLimit p q)):=by
    unfold rectangularLimit
    apply tendsto_finsetSum
    intro i I
    apply tendsto_finsetSum
    intro j J
    have U:=actual_edge_limit D p (D-p+i) (D+j) (by dsimp [D,C];omega)
    have V:=actual_edge_limit D q (D+j) (D-p+i) (by dsimp [D,C];omega)
    have E:(↑(D+j):ℤ)-↑(D-p+i)=(p:ℤ)+j-i:=by dsimp [D,C];omega
    have F:(↑(D-p+i):ℤ)-↑(D+j)=-((p:ℤ)+j-i):=by omega
    rw [E] at U
    rw [F,walk_symmetric] at V
    exact U.mul V
  apply (tendsto_add_atTop_iff_nat C).1
  apply S.congr
  intro n
  rw [edge_crossing (n+C) p q (by dsimp [C];omega)]
  have K:n+C+2=n+D:=by dsimp [D];omega
  rw [K]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show n+D-p+i=n+(D-p+i) by dsimp [D,C];omega,show n+D+j=n+(D+j) by omega]

#print axioms exact_crossing
#print axioms rectangular_edge_limit
end AdS5CFT4.Localization.Annular
