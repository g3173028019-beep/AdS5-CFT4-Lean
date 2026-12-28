import AdS5CFT4.Localization.AnnularTransferCovariance
import AdS5CFT4.Localization.AnnularHermiteLaurent
/-! Fixed-degree, true two-time Cartan-Slater transfer limit. The exact
discrete edge retains the transfer weight r^d; it is not fitted by a
large-rank covariance or a resolvent ansatz. -/
open Real Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.AnnularTransfer
open Annular

def weighted(N p q i j:ℕ)(r:ℝ):ℝ:=entry N p i j*entry N q i j*r^(j-i)
theorem edge_strip(N p q:ℕ)(r c:ℝ)(HR:r^2+c^2=1)(R:r≠0)(P:p≤N):
    crossMoment N p q r c=
      ∑i∈range p,∑j∈range p,weighted N p q (N-p+i) (N+j) r:=by
  rw [exact_weighted_crossing N p q r c HR R]
  change (∑i:Fin N,∑j∈range p,weighted N p q i (N+j) r)=_
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>∑j∈range p,weighted N p q i (N+j) r) N]
  have H:=split_range (f:=fun i=>∑j∈range p,weighted N p q i (N+j) r) (N-p) p
  rw [Nat.sub_add_cancel P] at H
  rw [H,show (∑i∈range (N-p),∑j∈range p,weighted N p q i (N+j) r)=0 by
    apply sum_eq_zero;intro i I;apply sum_eq_zero;intro j J
    unfold weighted
    rw [entry_band _ _ _ _ (Or.inl (by have:=mem_range.mp I;omega)),zero_mul,zero_mul],zero_add]

def rect(p q:ℕ)(r:ℝ):ℝ:=∑i∈range p,∑j∈range p,
    walk p ((p:ℤ)+j-i)*walk q ((p:ℤ)+j-i)*r^(p+j-i)

theorem rect_limit(p q:ℕ)(r c:ℝ)(HR:r^2+c^2=1)(R:r≠0):
    Tendsto (fun n:ℕ=>crossMoment n p q r c) atTop (𝓝 (rect p q r)):=by
  let D:=2*p+q+2
  have H:Tendsto (fun n:ℕ=>∑i∈range p,∑j∈range p,
      weighted (n+D) p q (n+(D-p+i)) (n+(D+j)) r) atTop (𝓝 (rect p q r)):=by
    unfold rect
    apply tendsto_finsetSum;intro i I
    apply tendsto_finsetSum;intro j J
    unfold weighted
    have U:=actual_edge_limit D p (D-p+i) (D+j) (by dsimp [D];omega)
    have V:=actual_edge_limit D q (D-p+i) (D+j) (by dsimp [D];omega)
    have E:(↑(D+j):ℤ)-↑(D-p+i)=(p:ℤ)+j-i:=by dsimp [D];omega
    rw [E] at U V
    have F(n:ℕ):n+(D+j)-(n+(D-p+i))=p+j-i:=by dsimp [D];omega
    simp_rw [F]
    exact (U.mul V).mul_const _
  apply (tendsto_add_atTop_iff_nat D).1
  apply H.congr
  intro n
  rw [edge_strip (n+D) p q r c HR R (by dsimp [D];omega)]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  rw [show n+D-p+i=n+(D-p+i) by dsimp [D];omega,show n+D+j=n+(D+j) by omega]

def modeSum(p q:ℕ)(r:ℝ):ℝ:=∑k∈range p,((k:ℝ)+1)*
    (circleVariable^p).coeff (k+1:ℕ)*(circleVariable^q).coeff (k+1:ℕ)*r^(k+1)

theorem rect_modes(p q:ℕ)(r:ℝ):rect p q r=modeSum p q r:=by
  let f:ℕ→ℝ:=fun k=>walk p ((k:ℤ)+1)*walk q ((k:ℤ)+1)*r^(k+1)
  have F:∀k,p≤k→f k=0:=by
    intro k K;unfold f
    rw [walk_band p _ (Or.inl (by omega)),zero_mul,zero_mul]
  have E:rect p q r=∑i∈range p,∑j∈range p,f (i+j):=by
    unfold rect
    rw [←sum_range_reflect (fun i=>∑j∈range p,f (i+j)) p]
    apply sum_congr rfl;intro i I
    apply sum_congr rfl;intro j J
    have K:=mem_range.mp I
    unfold f
    rw [show (p:ℤ)+j-i=(↑(p-1-i+j):ℤ)+1 by omega,
      show p+j-i=p-1-i+j+1 by omega]
  rw [E,triangular_count p f F,modeSum]
  apply sum_congr rfl;intro k _
  unfold f
  push_cast
  simp_rw [walk_coeff]
  ring

theorem actual_fixed_degree_limit(p q:ℕ)(r c:ℝ)(HR:r^2+c^2=1)(R:r≠0):
    Tendsto (fun n:ℕ=>crossMoment n p q r c) atTop (𝓝 (modeSum p q r)):=by
  rw [←rect_modes]
  exact rect_limit p q r c HR R

#print axioms actual_fixed_degree_limit
end AdS5CFT4.Localization.AnnularTransfer
