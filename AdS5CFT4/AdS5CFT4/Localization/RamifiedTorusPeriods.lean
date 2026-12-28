import AdS5CFT4.Localization.RamifiedTorusModular
/-! Actual electric and magnetic periodicity and charge conjugation
for both characteristics. These finite transformations verify the
selected ramified harmonic torus quotient, not just a parameter map. -/
noncomputable section
open Real Complex
namespace AdS5CFT4.Localization.RamifiedTorus
def shiftFirst (k : ℤ) : Pair≃Pair where
  toFun p:=(p.1-k,p.2)
  invFun p:=(p.1+k,p.2)
  left_inv p:=by simp
  right_inv p:=by simp
def inversion : Pair≃Pair where
  toFun p:=(-p.1,-p.2)
  invFun p:=(-p.1,-p.2)
  left_inv p:=by simp
  right_inv p:=by simp
theorem alpha_term (d x y a e : ℝ) (k : ℤ) (p : Pair) :
    weight d x y (a+k) e p.1 p.2=
      weight d x y a e (shiftFirst k p).1 (shiftFirst k p).2 := by
  unfold weight shiftFirst;simp only [Equiv.coe_fn_mk];push_cast;congr 1;ring
theorem alpha_period (d x y a e : ℝ) (k : ℤ) :
    theta d x y (a+k) e=theta d x y a e := by
  unfold theta
  simp_rw [alpha_term]
  exact (shiftFirst k).tsum_eq (fun p : Pair ↦ weight d x y a e p.1 p.2)
theorem eta_term (d x y a e : ℝ) (k m n : ℤ) :
    weight d x y a (e+k) m n=weight d x y a e m n := by
  unfold weight
  have H : (((-π*y*(d*((m:ℝ)-a)^2+d⁻¹*(n:ℝ)^2):ℝ):ℂ)+
    2*π*Complex.I*(((x*((m:ℝ)-a)-(e+k))*(n:ℝ):ℝ):ℂ)) =
    (((-π*y*(d*((m:ℝ)-a)^2+d⁻¹*(n:ℝ)^2):ℝ):ℂ)+
      2*π*Complex.I*(((x*((m:ℝ)-a)-e)*(n:ℝ):ℝ):ℂ))+
      ((-k*n:ℤ):ℂ)*(2*π*Complex.I) := by push_cast;ring
  rw [H,Complex.exp_add,exp_int_mul_two_pi_mul_I,mul_one]
theorem eta_period (d x y a e : ℝ) (k : ℤ) :
    theta d x y a (e+k)=theta d x y a e := by unfold theta;simp_rw [eta_term]
theorem charge_conjugate_term (d x y a e : ℝ) (p : Pair) :
    weight d x y (-a) (-e) p.1 p.2=
      weight d x y a e (inversion p).1 (inversion p).2 := by
  unfold weight inversion;simp only [Equiv.coe_fn_mk];push_cast;congr 1;ring
theorem charge_conjugate (d x y a e : ℝ) :
    theta d x y (-a) (-e)=theta d x y a e := by
  unfold theta; simp_rw [charge_conjugate_term]
  exact inversion.tsum_eq (fun p : Pair ↦ weight d x y a e p.1 p.2)
#print axioms alpha_period
#print axioms eta_period
#print axioms charge_conjugate
end AdS5CFT4.Localization.RamifiedTorus
