import AdS5CFT4.Localization.MacdonaldMinusculeProduct
import AdS5CFT4.Localization.MacdonaldNahmPhysical
/-! # Original arbitrary-rank antisymmetric Higgsed Nahm-pole formula
Hatsuda–Okazaki arXiv:2505.14962 Eq.(3.50), N=l+k.
Four first-factor splits per selected index give the exact normalized
infinite-product result, independently of the finite rational
difference-operator calculation.
-/
open Finset Complex
noncomputable section
namespace AdS5CFT4.Localization.MacdonaldLine
open DefectIndexTheta

def nahmAntisymFactor(q t:ℂ)(l i:ℕ):ℂ:=
    (poch q (q*t^i)/poch q (t^(i+1)))*
    (poch q (q*t^(i+1))/poch q (q*q*t^i))*
    (poch q (q*q*t^(i+l))/poch q (q*t^(i+l+1)))
def nahmAntisym(q t:ℂ)(l k:ℕ):ℂ:=
    nahmVacuum q t l * ∏i∈range k,nahmAntisymFactor q t l i
theorem vacuum_split(q t:ℂ)(l k:ℕ):
    nahmVacuum q t (l+k)=nahmVacuum q t l*
      ∏i∈range k,poch q (q*t^(i+l))/poch q (t^(i+l+1)):=by
  induction k with
  | zero=>simp
  | succ k ih=>
    unfold nahmVacuum at *
    rw [Nat.add_succ,prod_range_succ _ (l+k),ih,prod_range_succ _ k]
    rw [Nat.add_comm l k]
    ring
theorem small_one_sub{z:ℂ}(hz:‖z‖<1):1-z≠0:=by
  intro E
  have J:z=1:=by linear_combination -E
  rw [J,norm_one] at hz;exact lt_irrefl 1 hz
theorem factor_normalized{q t:ℂ}(hq:‖q‖<1)(ht:‖t‖<1)(l i:ℕ):
    nahmAntisymFactor q t l i/(poch q (q*t^(i+l))/poch q (t^(i+l+1)))=
      ((1-t^(i+l+1))/(1-t^(i+1)))*((1-q*t^i)/(1-q*t^(i+l))):=by
  have Q:‖q*q‖<1:=by simpa only [pow_one] using q_times_power hq hq 1
  have A(n:ℕ):poch q (q*q*t^n)≠0:=small_argument_nonzero hq (q_times_power Q ht n)
  have B(n:ℕ):poch q (q*t^n)≠0:=small_argument_nonzero hq (q_times_power hq ht n)
  have HC(n:ℕ):1-t^(n+1)≠0:=small_one_sub (power_small ht n)
  have D(n:ℕ):1-q*t^n≠0:=small_one_sub (q_times_power hq ht n)
  have E(n:ℕ):poch q (q*t^n)=(1-q*t^n)*poch q (q*q*t^n):=by
    rw [split hq (q*t^n)];congr 2;ring
  have F(n:ℕ):poch q (t^(n+1))=(1-t^(n+1))*poch q (q*t^(n+1)):=by
    rw [split hq (t^(n+1)),mul_comm (t^(n+1)) q]
  unfold nahmAntisymFactor
  rw [E i,F i,E (i+l),F (i+l)]
  have A'(n:ℕ):poch q (q^2*t^n)≠0:=by simpa [pow_two] using A n
  field_simp [A,A',B,HC,D] <;> ring
theorem normalized_nahm_antisymmetric{q t:ℂ}(hq:‖q‖<1)(ht:‖t‖<1)(l k:ℕ):
    nahmAntisym q t l k/nahmVacuum q t (l+k)=
      ∏i∈range k,((1-t^(i+l+1))/(1-t^(i+1)))*((1-q*t^i)/(1-q*t^(i+l))):=by
  rw [nahmAntisym,vacuum_split,mul_div_mul_left _ _ (nahm_vacuum_ne hq ht l),←prod_div_distrib]
  apply prod_congr rfl;intro i _
  exact factor_normalized hq ht l i
theorem dual_antisymmetric_real{q t:ℝ}(hq:0<q)(hq1:q<1)(ht:0<t)(ht1:t<1)(l k:ℕ):
    nahmAntisym (q:ℂ) (t:ℂ) l k/nahmVacuum (q:ℂ) (t:ℂ) (l+k)=
      ((subsetReturn (l+k) k q t (vacuum t):ℝ):ℂ):=by
  rw [normalized_nahm_antisymmetric (by simpa [abs_of_pos hq] using hq1)
      (by simpa [abs_of_pos ht] using ht1),
      antisymmetric_return hq hq1 ht ht1,minusculeProduct,Complex.ofReal_prod]
  apply prod_congr rfl;intro i _
  push_cast
  rfl
#print axioms normalized_nahm_antisymmetric
#print axioms dual_antisymmetric_real
end AdS5CFT4.Localization.MacdonaldLine
