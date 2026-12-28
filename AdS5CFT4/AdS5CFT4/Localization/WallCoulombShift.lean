import AdS5CFT4.Localization.WallHiggsGreen
/-! Real magnetic-charge-sector shifts in the Coulomb topological
localization of massless SQED with two unit hypers. Source
Dedushenko–Fan–Pufu–Yacoby arXiv:1712.09384 Eq.(F.22–F.23).
The hemisphere shift-operator localization is the named physical
input. This checks the actual composed functions on an arbitrary
wavefunction, not a formal commuting substitution in its products.
Dimensionless Coulomb coordinate u=iσ−B/2, ℓ=4πr. -/
noncomputable section
namespace AdS5CFT4.Localization.WallCoulomb
abbrev Wave:=ℂ→ℤ→ℂ
def u(σ:ℂ)(B:ℤ):ℂ:=Complex.I*σ-(B:ℂ)/2
def X(ℓ:ℝ)(f:Wave):Wave:=fun σ B=>
  (u σ B+1/2)^2/(-(ℓ:ℂ))*f (σ-Complex.I/2) (B-1)
def Y(ℓ:ℝ)(f:Wave):Wave:=fun σ B=>
  f (σ+Complex.I/2) (B+1)/(-(ℓ:ℂ))
def Z(ℓ:ℝ)(f:Wave):Wave:=fun σ B=>u σ B/(ℓ:ℂ)*f σ B

theorem uForward(σ:ℂ)(B:ℤ):u (σ-Complex.I/2) (B-1)=u σ B+1:=by
  unfold u
  push_cast
  linear_combination -(Complex.I_sq)/2
theorem uBack(σ:ℂ)(B:ℤ):u (σ+Complex.I/2) (B+1)=u σ B-1:=by
  unfold u
  push_cast
  linear_combination (Complex.I_sq)/2

def rise:ℕ→ℂ→ℂ
  | 0,_=>1
  | p+1,z=>(z+1/2)*rise p (z+1)

theorem rise_prod(p:ℕ)(z:ℂ):rise p z=∏ i∈Finset.range p,(z+(i:ℂ)+1/2):=by
  induction p generalizing z with
  | zero=>simp [rise]
  | succ p IH=>
    rw [rise,IH,Finset.prod_range_succ',mul_comm (z+1/2)]
    simp only [Nat.cast_zero,add_zero]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    push_cast;ring

theorem X_iterate(ℓ:ℝ)(f:Wave)(p:ℕ)(σ:ℂ)(B:ℤ):
    ((X ℓ)^[p]) f σ B=(rise p (u σ B))^2/(-(ℓ:ℂ))^p *
      f (σ-Complex.I*(p:ℂ)/2) (B-p):=by
  induction p generalizing σ B with
  | zero=>simp [rise]
  | succ p IH=>
    rw [Function.iterate_succ_apply',X,IH,uForward,rise]
    rw [show σ-Complex.I/2-Complex.I*(p:ℂ)/2=σ-Complex.I*((p+1:ℕ):ℂ)/2 by push_cast;ring,
      show B-1-(p:ℤ)=B-(p+1:ℕ) by push_cast;ring]
    simp only [div_eq_mul_inv,pow_succ (-(ℓ:ℂ)) p,mul_inv_rev,mul_pow]
    ring

theorem Y_iterate(ℓ:ℝ)(f:Wave)(p:ℕ)(σ:ℂ)(B:ℤ):
    ((Y ℓ)^[p]) f σ B=f (σ+Complex.I*(p:ℂ)/2) (B+p)/(-(ℓ:ℂ))^p:=by
  induction p generalizing σ B with
  | zero=>simp
  | succ p IH=>
    rw [Function.iterate_succ_apply',Y,IH,div_div,pow_succ]
    rw [show σ+Complex.I/2+Complex.I*(p:ℂ)/2=σ+Complex.I*((p+1:ℕ):ℂ)/2 by push_cast;ring,
      show B+1+(p:ℤ)=B+(p+1:ℕ) by push_cast;ring]

theorem neutral_pair(ℓ:ℝ)(f:Wave)(p:ℕ)(σ:ℂ)(B:ℤ):
    ((X ℓ)^[p]) (((Y ℓ)^[p]) f) σ B= (rise p (u σ B))^2/(ℓ:ℂ)^(2*p)*f σ B:=by
  rw [X_iterate,Y_iterate,sub_add_cancel,sub_add_cancel]
  have H:(-(ℓ:ℂ))^p*(-(ℓ:ℂ))^p=(ℓ:ℂ)^(2*p):=by
    rw [←pow_add,show p+p=2*p by omega,pow_mul,neg_sq]
    rw [←pow_mul]
  rw [div_mul_div_comm,H]
  ring

theorem return_pair(ℓ:ℝ)(f:Wave)(σ:ℂ)(B:ℤ):
    X ℓ (Y ℓ f) σ B=(u σ B+1/2)^2/((ℓ:ℂ)^2)*f σ B ∧
    Y ℓ (X ℓ f) σ B=(u σ B-1/2)^2/((ℓ:ℂ)^2)*f σ B:=by
  constructor
  · simpa [rise,Function.iterate_one] using neutral_pair ℓ f 1 σ B
  · unfold Y X
    rw [uBack,add_sub_cancel_right,add_sub_cancel_right]
    ring

#print axioms X_iterate
#print axioms Y_iterate
#print axioms neutral_pair
#print axioms return_pair
end AdS5CFT4.Localization.WallCoulomb
