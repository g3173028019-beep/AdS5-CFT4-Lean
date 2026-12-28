import Mathlib
/-! # Actual anti-periodic circle orbitals of the N=4 Schur gas
Bourdier--Drukker--Felix arXiv:1507.08659 Eqs.(5)--(7).
Use real r=√q∈(0,1). The elliptic-Cauchy identity and identification
of the physical theta-function holonomy integral with this gas
are separate physical/mathematical inputs. Here the original
circle Fourier weights are positive and truly absolutely summable.
The coordinate x=α/π has ordinary restricted Lebesgue mass one.
-/
noncomputable section
open Complex MeasureTheory Set Filter Finset
open scoped ComplexConjugate Topology
namespace AdS5CFT4.Localization.SchurGas
def level(p:ℤ):ℕ:=(2*p-1).natAbs
def lambda(r:ℝ)(p:ℤ):ℝ:=r^(level p)/(1+r^(2*level p))
def orbit(p:ℤ)(x:ℝ):ℂ:=Complex.exp (((2*(p:ℝ)-1)*Real.pi*x:ℝ)*Complex.I)
def circle:=volume.restrict (Ioc (0:ℝ) 1)
def angles(n:ℕ):Measure (Fin n→ℝ):=Measure.pi (fun _:Fin n↦circle)
theorem level_ne_zero(p:ℤ):level p≠0:=by
  unfold level
  intro E
  have H:2*p-1=0:=Int.natAbs_eq_zero.mp E
  omega
theorem positive{r:ℝ}(R:0<r)(p:ℤ):0<lambda r p:=by unfold lambda;positivity
theorem weight_bound{r:ℝ}(R:0<r)(p:ℤ):lambda r p≤r^(level p):=by
  unfold lambda
  apply div_le_self (by positivity)
  exact le_add_of_nonneg_right (pow_nonneg R.le _)
theorem even_pair(r:ℝ)(p:ℤ):lambda r (1-p)=lambda r p:=by
  have E:level (1-p)=level p:=by unfold level;rw [show 2*(1-p:ℤ)-1= -(2*p-1) by ring,Int.natAbs_neg]
  unfold lambda;rw [E]
theorem level_nat_succ(n:ℕ):level (↑(n+1):ℤ)=2*n+1:=by
  unfold level
  have E:2*(↑(n+1):ℤ)-1=(↑(2*n+1):ℤ):=by push_cast;ring
  rw [E,Int.natAbs_natCast]
theorem level_neg_nat(n:ℕ):level (-(n:ℤ))=2*n+1:=by
  unfold level
  have E:2*(-(n:ℤ))-1= -(↑(2*n+1):ℤ):=by push_cast;ring
  rw [E,Int.natAbs_neg,Int.natAbs_natCast]
theorem base_summable{r:ℝ}(R:0<r)(R1:r<1):Summable (fun p:ℤ↦r^(level p)):=by
  rw [summable_int_iff_summable_nat_and_neg]
  have H:Summable (fun n:ℕ↦r^(2*n+1)):=by
    have T:Summable (fun n:ℕ↦(r^2)^n):=summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith)
    simpa only [pow_add,pow_mul,pow_one] using T.mul_right r
  refine ⟨?_,?_⟩
  · apply (summable_nat_add_iff 1).mp
    simpa only [level_nat_succ] using H
  · simpa only [level_neg_nat] using H
theorem weight_summable{r:ℝ}(R:0<r)(R1:r<1):Summable (lambda r):=
  Summable.of_nonneg_of_le (fun p↦(positive R p).le) (weight_bound R) (base_summable R R1)

theorem orbit_norm(p:ℤ)(x:ℝ):‖orbit p x‖=1:=by unfold orbit;exact norm_exp_ofReal_mul_I _
theorem orbit_conjugate(p:ℤ)(x:ℝ):conj (orbit p x)=orbit p (-x):=by
  unfold orbit
  rw [←Complex.exp_conj]
  congr 1
  rw [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast;ring
theorem orbit_mixed(p k:ℤ)(x:ℝ):
    orbit p x*conj (orbit k x)=Complex.exp (((p-k:ℤ):ℂ)*(2*Real.pi*Complex.I)*(x:ℂ)):=by
  rw [orbit_conjugate]
  unfold orbit
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring
theorem circle_mass:circle Set.univ=1:=by simp [circle,Real.volume_Ioc]
instance circleFinite:IsFiniteMeasure circle:=⟨by rw [circle_mass];exact ENNReal.one_lt_top⟩
theorem orbit_mix_i(p k:ℤ):Integrable (fun x:ℝ↦orbit p x*conj (orbit k x)) circle:=by
  have C:Continuous (fun x:ℝ↦orbit p x*conj (orbit k x)):=by unfold orbit;fun_prop
  apply Integrable.mono' (integrable_const (1:ℝ)) C.aestronglyMeasurable
  exact Eventually.of_forall (fun x↦by rw [norm_mul,Complex.norm_conj,orbit_norm,orbit_norm,one_mul])
theorem orthogonality(p k:ℤ):
    (∫x,orbit p x*conj (orbit k x) ∂circle)=if p=k then 1 else 0:=by
  simp_rw [orbit_mixed]
  unfold circle
  rw [←intervalIntegral.integral_of_le zero_le_one]
  by_cases P:p=k
  · subst k;simp
  · rw [if_neg P]
    have N:(((p-k:ℤ):ℂ)*(2*Real.pi*Complex.I))≠0:=by
      apply mul_ne_zero
      · exact_mod_cast sub_ne_zero.mpr P
      · exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    rw [integral_exp_mul_complex N]
    rw [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,Complex.exp_zero,Complex.exp_int_mul_two_pi_mul_I,sub_self,zero_div]
#print axioms weight_summable
#print axioms orthogonality
end AdS5CFT4.Localization.SchurGas
