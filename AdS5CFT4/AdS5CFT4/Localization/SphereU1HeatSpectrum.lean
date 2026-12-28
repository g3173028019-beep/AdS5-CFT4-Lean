import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
/-! # Actual compact U(1) two-circle heat-character sector sum
The ordinary positive-coupling compact 2d Yang-Mills heat-kernel gluing
uses integer representations and charges. The physical heat-spectrum
input is the Abelian heat time g² A/2 of a face of area A. For three
nested regions A₁,A₂,A₃, two oriented Wilson charges m,n shift the
three consecutive integer face labels by (m+n,n,0). The selected
exact convergent character sum is evaluated with a square
completion; the flux Gaussian variance it produces is identical
to the previously derived projected cap covariance. No claim is
made that its nontrivial flux sectors survive the negative-coupling
continuation of the supersymmetric 4d observable.
-/
open Real Set Finset
noncomputable section
namespace AdS5CFT4.Localization.SphereU1HeatSpectrum
def area(A B C:ℝ):ℝ:=A+B+C
def offset(A B C:ℝ)(m n:ℤ):ℝ:=(A*((m:ℝ)+n)+B*n)/area A B C
def fluct(A B C:ℝ)(m n:ℤ):ℝ:=
  (m:ℝ)^2*A*(B+C)/area A B C+2*(m:ℝ)*n*A*C/area A B C+(n:ℝ)^2*(A+B)*C/area A B C
def energy(A B C:ℝ)(m n k:ℤ):ℝ:=A*((k+m+n:ℤ):ℝ)^2+B*((k+n:ℤ):ℝ)^2+C*(k:ℝ)^2
theorem square_complete {A B C:ℝ}(H:area A B C≠0)(m n k:ℤ):
    energy A B C m n k=area A B C*((k:ℝ)+offset A B C m n)^2+fluct A B C m n:=by
  unfold energy offset fluct
  push_cast
  field_simp [H]
  unfold area
  ring
theorem covariance_nonneg {A B C:ℝ}(A0:0<A)(B0:0<B)(C0:0<C)(m n:ℤ):0≤fluct A B C m n:=by
  have S:0<area A B C:=by unfold area;positivity
  have E:fluct A B C m n=(A*B*(m:ℝ)^2+A*C*((m:ℝ)+n)^2+B*C*(n:ℝ)^2)/area A B C:=by
    unfold fluct
    field_simp [S.ne'] <;>ring
  rw [E];positivity
def weight(g A B C:ℝ)(m n k:ℤ):ℝ:=exp (-(g/2)*energy A B C m n k)
def heatSum(g A B C:ℝ)(m n:ℤ):ℝ:=∑'k:ℤ,weight g A B C m n k
def shiftedTheta(t x:ℝ):ℝ:=∑'k:ℤ,exp (-π*t*((k:ℝ)+x)^2)
theorem gauss_sum {c:ℝ}(C0:0<c):Summable (fun k:ℤ ↦exp (-(c*(k:ℝ)^2))):=by
  have Q:Summable (fun k:ℤ ↦1/(k:ℝ)^2):=(Real.summable_one_div_int_pow (p:=2)).2 (by norm_num)
  have K:=((hasSum_ite_eq (0:ℤ) (1:ℝ)).summable).add (Q.mul_left (1/c))
  apply K.of_nonneg_of_le (fun _ ↦(exp_pos _).le)
  intro k
  by_cases H:k=0
  · subst k;simp
  · have H0:0<c*(k:ℝ)^2:=mul_pos C0 (sq_pos_of_ne_zero (by exact_mod_cast H))
    have E:c*(k:ℝ)^2≤exp (c*(k:ℝ)^2):=by linarith [Real.add_one_le_exp (c*(k:ℝ)^2)]
    simp only [Pi.add_apply,if_neg H,zero_add]
    rw [Real.exp_neg]
    have I:(1/c)*(1/(k:ℝ)^2)=1/(c*(k:ℝ)^2):=by ring
    rw [I,←one_div]
    exact one_div_le_one_div_of_le H0 E
theorem energy_lower {A B C:ℝ}(A0:0≤A)(B0:0≤B)(m n k:ℤ):
    C*(k:ℝ)^2≤energy A B C m n k:=by
  unfold energy
  exact le_add_of_nonneg_left (add_nonneg (mul_nonneg A0 (sq_nonneg _)) (mul_nonneg B0 (sq_nonneg _)))
theorem summable_weight {g A B C:ℝ}(G:0<g)(A0:0≤A)(B0:0≤B)(C0:0<C)(m n:ℤ):
    Summable (weight g A B C m n):=by
  apply (gauss_sum (show 0<g*C/2 by positivity)).of_nonneg_of_le (fun _ ↦(exp_pos _).le)
  intro k
  apply exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left (energy_lower (C:=C) A0 B0 m n k) G.le]
theorem heat_positive {g A B C:ℝ}(G:0<g)(A0:0≤A)(B0:0≤B)(C0:0<C)(m n:ℤ):
    0<heatSum g A B C m n:=by
  have Q:Summable (weight g A B C m n):=summable_weight G A0 B0 C0 m n
  have NN(k:ℤ):0≤weight g A B C m n k:=(exp_pos _).le
  have H:=Q.sum_le_tsum ({(0:ℤ)}:Finset ℤ) (fun k _ ↦NN k)
  rw [Finset.sum_singleton] at H
  exact (show 0<weight g A B C m n 0 from exp_pos _).trans_le H
theorem sector_factor {g A B C:ℝ}(A0:0<A)(B0:0<B)(C0:0<C)(m n:ℤ):
    heatSum g A B C m n=exp (-(g/2)*fluct A B C m n)*
      shiftedTheta (g*area A B C/(2*π)) (offset A B C m n):=by
  have S:0<area A B C:=by unfold area;positivity
  have E(k:ℤ):weight g A B C m n k=
    exp (-(g/2)*fluct A B C m n)*exp (-π*(g*area A B C/(2*π))*((k:ℝ)+offset A B C m n)^2):=by
    unfold weight
    rw [square_complete S.ne',←exp_add]
    congr 1;field_simp [pi_ne_zero] <;>ring
  unfold heatSum shiftedTheta
  simp_rw [E,tsum_mul_left]
theorem vacuum_shift {g A B C:ℝ}(A0:0<A)(B0:0<B)(C0:0<C):
    heatSum g A B C 0 0=shiftedTheta (g*area A B C/(2*π)) 0:=by
  rw [sector_factor A0 B0 C0]
  simp [fluct,offset]
theorem normalized {g A B C:ℝ}(G:0<g)(A0:0<A)(B0:0<B)(C0:0<C)(m n:ℤ):
    heatSum g A B C m n/heatSum g A B C 0 0=
      exp (-(g/2)*fluct A B C m n)*
      shiftedTheta (g*area A B C/(2*π)) (offset A B C m n)/
      shiftedTheta (g*area A B C/(2*π)) 0:=by
  rw [sector_factor A0 B0 C0,vacuum_shift A0 B0 C0]
#print axioms square_complete
#print axioms covariance_nonneg
#print axioms summable_weight
#print axioms heat_positive
#print axioms normalized
end AdS5CFT4.Localization.SphereU1HeatSpectrum
