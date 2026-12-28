import AdS5CFT4.Localization.AnnularHermiteMoments
/-! # The finite-walk limit at the Fermi edge
At fixed polynomial degree and any fixed offsets from a growing positive
rank, each normalized Hermite up/down edge tends to weight one. The
resulting integer walk recurrence is precisely that of coefficients of
(z+z^{-1})^p. This is a fixed-degree rank limit, not a claim of a
uniform limit in polynomial degree or an all-correlator CLT. -/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace AdS5CFT4.Localization.Annular
open JointHermite

def walk:ℕ→ℤ→ℝ
| 0,d=>if d=0 then 1 else 0
| p+1,d=>walk p (d-1)+walk p (d+1)

theorem walk_symmetric(p:ℕ)(d:ℤ):walk p (-d)=walk p d:=by
  induction p generalizing d with
  | zero => simp [walk]
  | succ p ih =>
    rw [walk,walk,show -d-1= -(d+1) by ring,show -d+1= -(d-1) by ring,ih,ih,add_comm]

theorem walk_band(p:ℕ)(d:ℤ)(D:(p:ℤ)<d ∨ d< -(p:ℤ)):walk p d=0:=by
  induction p generalizing d with
  | zero => simp [walk,show d≠0 by omega]
  | succ p ih =>
    rw [walk,ih (d-1) (by omega),ih (d+1) (by omega),add_zero]

theorem ratio_near_edge(D c:ℕ):
    Tendsto (fun n:ℕ↦((n:ℝ)+c)/((n:ℝ)+D)) atTop (𝓝 1):=by
  have H:Tendsto (fun n:ℕ↦((n:ℝ)+D)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have T:Tendsto (fun n:ℕ↦1+((c:ℝ)-D)*((n:ℝ)+D)⁻¹) atTop (𝓝 1):=by
    simpa using (H.const_mul ((c:ℝ)-D)).const_add 1
  apply T.congr'
  filter_upwards [eventually_ge_atTop 1] with n N
  have P:0<(n:ℝ)+D:=by exact_mod_cast (show 0<n+D by omega)
  field_simp [P.ne']
  ring

theorem up_edge(D i:ℕ):
    Tendsto (fun n:ℕ↦up (n+D) (n+i)) atTop (𝓝 1):=by
  have H: Tendsto (fun n:ℕ↦sqrt (((n:ℝ)+(i+1:ℕ))/((n:ℝ)+D))) atTop (𝓝 1):=by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp (ratio_near_edge D (i+1))
  apply H.congr
  intro n
  unfold up scale
  rw [Real.sqrt_div (by positivity)]
  push_cast
  ring

theorem down_edge(D i:ℕ):
    Tendsto (fun n:ℕ↦down (n+D) (n+i)) atTop (𝓝 1):=by
  have H: Tendsto (fun n:ℕ↦sqrt (((n:ℝ)+i)/((n:ℝ)+D))) atTop (𝓝 1):=by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp (ratio_near_edge D i)
  apply H.congr
  intro n
  unfold down scale
  rw [Real.sqrt_div (by positivity)]
  push_cast
  ring

theorem actual_edge_limit(D p i j:ℕ)(I:p ≤ i):
    Tendsto (fun n:ℕ↦entry (n+D) p (n+i) (n+j)) atTop
      (𝓝 (walk p ((j:ℤ) - i))):=by
  induction p generalizing i j with
  | zero =>
    have E(n:ℕ):entry (n+D) 0 (n+i) (n+j)=walk 0 ((j:ℤ)-i):=by
      rw [entry_zero,walk]
      by_cases H:i=j
      · subst j;simp
      · rw [if_neg (by omega),if_neg (by omega)]
    simp_rw [E]
    exact tendsto_const_nhds
  | succ p ih=>
    have A:=ih (i+1) j (by omega)
    have B:=ih (i-1) j (by omega)
    have E:(j:ℤ)-(↑(i+1):ℤ)=(j:ℤ)-i-1:=by push_cast;ring
    have F:(j:ℤ)-(↑(i-1):ℤ)=(j:ℤ)-i+1:=by omega
    rw [E] at A
    rw [F] at B
    have T:=((up_edge D i).mul A).add ((down_edge D i).mul B)
    simp only [one_mul] at T
    rw [walk]
    apply T.congr
    intro n
    rw [recurrence,show n+i+1=n+(i+1) by omega,show n+i-1=n+(i-1) by omega]

#print axioms actual_edge_limit
end AdS5CFT4.Localization.Annular
