import AdS5CFT4.Localization.IndexEulerPE
/-! Genuine convergent Fock plethystic product from the bulk short tower
plus the free singleton. The gauge confined product is a candidate for
the actual U(N) large-rank Haar integral, not a substitute for its proof. -/
noncomputable section
open Complex Finset
namespace AdS5CFT4.Localization.KKIndex
def windY(Y:Fin 3→ℂ)(n:ℕ):Fin 3→ℂ:=fun i↦Y i^(n+1)
def fockTerm(p q:ℂ)(Y:Fin 3→ℂ)(n:ℕ):ℂ:=
  singleTrace (p^(n+1)) (q^(n+1)) (windY Y n)/((n:ℂ)+1)
theorem fock_decompose(p q:ℂ)(Y:Fin 3→ℂ)(n:ℕ):
    fockTerm p q Y n=cycleTerm (Y 0) n+cycleTerm (Y 1) n+cycleTerm (Y 2) n-cycleTerm p n-cycleTerm q n:=by
  unfold fockTerm singleTrace windY cycleTerm
  ring
theorem fock_summable {p q:ℂ}(P:‖p‖<1)(Q:‖q‖<1){Y:Fin 3→ℂ}(H:∀i,‖Y i‖<1):
    Summable (fockTerm p q Y):=by
  exact (((((cycle_summable (H 0)).add (cycle_summable (H 1))).add (cycle_summable (H 2))).sub (cycle_summable P)).sub (cycle_summable Q)).congr (fun n↦(fock_decompose p q Y n).symm)

theorem euler_nonzero{z:ℂ}(H:‖z‖<1):euler z≠0:=by
  intro E
  have K:=euler_exp H
  rw [E,inv_zero] at K
  exact exp_ne_zero _ K

theorem actual_fock {p q:ℂ}(P:‖p‖<1)(Q:‖q‖<1){Y:Fin 3→ℂ}(H:∀i,‖Y i‖<1):
    exp (∑'n:ℕ,fockTerm p q Y n)=
      euler p*euler q/(euler (Y 0)*euler (Y 1)*euler (Y 2)):=by
  simp_rw [fock_decompose]
  let A:=cycle_summable (H 0);let B:=cycle_summable (H 1);let C:=cycle_summable (H 2)
  let V:=cycle_summable P;let W:=cycle_summable Q
  rw [((((A.add B).add C).sub V).tsum_sub W),(((A.add B).add C).tsum_sub V),((A.add B).tsum_add C),A.tsum_add B]
  simp only [exp_sub,exp_add,euler_exp P,euler_exp Q,euler_exp (H 0),euler_exp (H 1),euler_exp (H 2)]
  field_simp [euler_nonzero P,euler_nonzero Q,euler_nonzero (H 0),euler_nonzero (H 1),euler_nonzero (H 2)]

theorem factor_at_winding {p q:ℂ}(P:‖p‖<1)(Q:‖q‖<1){Y:Fin 3→ℂ}(Bal:e3 Y=p*q)(n:ℕ):
    1-AdS5CFT4.SUSY.OneLetter.f (p^(n+1)) (q^(n+1)) (windY Y n)=
      (1-Y 0^(n+1))*(1-Y 1^(n+1))*(1-Y 2^(n+1))/((1-p^(n+1))*(1-q^(n+1))):=by
  apply AdS5CFT4.SUSY.OneLetter.factor
  · exact (sub_ne_zero.mp (one_ne (power_lt_unit P n))).symm
  · exact (sub_ne_zero.mp (one_ne (power_lt_unit Q n))).symm
  unfold e3 at Bal
  unfold windY;rw [←mul_pow,←mul_pow,Bal,mul_pow]

def confinedFactor(p q:ℂ)(Y:Fin 3→ℂ)(n:ℕ):ℂ:=
  (1-AdS5CFT4.SUSY.OneLetter.f (p^(n+1)) (q^(n+1)) (windY Y n))⁻¹

theorem factors_at_winding {p q:ℂ}(P:‖p‖<1)(Q:‖q‖<1){Y:Fin 3→ℂ}(H:∀i,‖Y i‖<1)(Bal:e3 Y=p*q)(n:ℕ):
    confinedFactor p q Y n=
      (1-p^(n+1))*(1-q^(n+1))/((1-Y 0^(n+1))*(1-Y 1^(n+1))*(1-Y 2^(n+1))):=by
  unfold confinedFactor;rw [factor_at_winding P Q Bal];simp [mul_comm,div_eq_mul_inv]

theorem actual_confined_product {p q:ℂ}(P:‖p‖<1)(Q:‖q‖<1){Y:Fin 3→ℂ}(H:∀i,‖Y i‖<1)(Bal:e3 Y=p*q):
    Multipliable (confinedFactor p q Y)∧
    (∏' n,confinedFactor p q Y n)=exp (∑'n:ℕ,fockTerm p q Y n):=by
  have F:confinedFactor p q Y=(fun n:ℕ↦
      ((1-p^(n+1))*(1-q^(n+1)))/((1-Y 0^(n+1))*(1-Y 1^(n+1))*(1-Y 2^(n+1)))):=funext (factors_at_winding P Q H Bal)
  rw [F]
  let A:=euler_multipliable P;let B:=euler_multipliable Q
  let C:=euler_multipliable (H 0);let D:=euler_multipliable (H 1);let E:=euler_multipliable (H 2)
  have J:(∏' n:ℕ,(1-Y 0^(n+1))*(1-Y 1^(n+1))*(1-Y 2^(n+1)))≠0:=by
    rw [(C.mul D).tprod_mul E,C.tprod_mul D]
    exact mul_ne_zero (mul_ne_zero (euler_nonzero (H 0)) (euler_nonzero (H 1))) (euler_nonzero (H 2))
  refine ⟨(A.mul B).div₀ ((C.mul D).mul E) J,?_⟩
  rw [(A.mul B).tprod_div₀ ((C.mul D).mul E) J,A.tprod_mul B,(C.mul D).tprod_mul E,C.tprod_mul D,actual_fock P Q H]
  rfl

theorem tower_fock_term {p q:ℂ}(P:‖p‖<1)(Q:‖q‖<1){Y:Fin 3→ℂ}(H:∀i,‖Y i‖<1)(Bal:e3 Y=p*q)
    (n:ℕ)(R:denom (windY Y n)≠0):
    (graviton (p^(n+1)) (q^(n+1)) (windY Y n)+
      AdS5CFT4.SUSY.OneLetter.f (p^(n+1)) (q^(n+1)) (windY Y n))/((n:ℂ)+1)=fockTerm p q Y n:=by
  have B:e3 (windY Y n)=p^(n+1)*q^(n+1):=by
    unfold e3 windY at *;rw [←mul_pow,←mul_pow,Bal,mul_pow]
  have K:=graviton_matches (Y:=windY Y n) (power_lt_unit P n) (power_lt_unit Q n) (fun i↦power_lt_unit (H i) n) R B
  rw [K]
  unfold fockTerm;ring
#print axioms actual_confined_product
#print axioms tower_fock_term
end AdS5CFT4.Localization.KKIndex
