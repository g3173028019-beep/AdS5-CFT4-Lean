import AdS5CFT4.SUSY.CompactFlavorPairConstraints
/-! All finite-color actual H and gauge constraints preserved by
both measured flavor supercharges. The Hamiltonian adjoint uses
the true original normal-ordered color packets and their adjoints. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma flavor_adj_const{N:ℕ}{A B:Op N}(h:Adj A B)(z:ℂ)(hz:star z=z):
    Adj (z • A) (z • B):=by
  intro u v
  simp only [LinearMap.smul_apply,gram_smul_left,gram_smul_right,h u v,hz]

lemma flavor_Hmixed_adjoint(N:ℕ):Adj (Hmixed N) (Hmixed N):=by
  unfold Hmixed
  apply Adj_sum
  intro i hi
  apply Adj_sum
  intro j hj
  exact Adj_mul (mixed_F_adjoint i j) (Adj_symm (mixed_F_adjoint i j))

lemma flavor_Hfermion_adjoint(N:ℕ):Adj (Hfermion N) (Hfermion N):=by
  unfold Hfermion
  apply Adj_sum
  intro i hi
  apply Adj_sum
  intro j hj
  exact Adj_mul (fermion_F_adjoint i j) (Adj_symm (fermion_F_adjoint i j))

theorem actual_flavor_Hadj(N:ℕ):Adj (H N) (H N):=by
  unfold H
  have E:Adj (Hmixed N+(2:ℂ) • Hfermion N) (Hmixed N+(2:ℂ) • Hfermion N):=
    Adj_add (flavor_Hmixed_adjoint N) (flavor_adj_const (flavor_Hfermion_adjoint N) 2 (by norm_num))
  exact flavor_adj_const E (1/(N:ℂ)) (by rw [Complex.star_def,map_div₀,map_one,map_natCast])

theorem actual_flavor_T_H(N:ℕ):flavorT N*H N=H N*flavorT N:=by
  have E:=Adj_mul (actual_flavor_pair_adj N) (actual_flavor_Hadj N)
  have K:=Adj_mul (actual_flavor_Hadj N) (actual_flavor_pair_adj N)
  rw [exact_S_H N] at E
  exact (Adj_unique E K).symm

#print axioms actual_flavor_Hadj
#print axioms actual_flavor_T_H
end AdS5CFT4.SUSY.CompactMixed
