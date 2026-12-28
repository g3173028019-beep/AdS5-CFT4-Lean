import AdS5CFT4.Gauge.LensScalarMode
/-! Spectral zeta evaluation for the selected trivial-holonomy scalar.
Usual positive Hurwitz zeta values ζ(-2,x)=−B₃(x)/3 and
ζ(-3,x)=−B₄(x)/4 (x>0, not the periodically symmetrized Hurwitz function)
are standard analytic-continuation inputs. Actual residue-class energies
and multiplicities were derived from the Hopf quotient, rather than
assuming a known lens Casimir coefficient. -/
noncomputable section
namespace AdS5CFT4.Gauge.LensScalar
open Finset
open scoped BigOperators
def B3(x:ℝ):ℝ:=x^3-3*x^2/2+x/2
def B4(x:ℝ):ℝ:=x^4-2*x^3+x^2-1/30
def residueZeta(p s:ℝ):ℝ:=
    -p^2*B4 ((2*s+1)/p)/4 - (p-(2*s+1))*p*B3 ((2*s+1)/p)/3
def vacuumZeta(L:ℝ)(p:ℕ):ℝ:=
    (∑s∈Finset.range p,residueZeta p s)/(2*L)
theorem shell_zeta_argument {p:ℕ}(pp:0<p)(s n:ℕ):
    let e:ℝ:=shellEnergy p s n
    ((n:ℝ)+1)*e^2=(e^3+((p:ℝ)-(2*s+1))*e^2)/p:=by
  dsimp [shellEnergy]
  push_cast
  have P:(p:ℝ)≠0:=by exact_mod_cast pp.ne'
  field_simp [P] <;>ring
theorem sum_power_1(n:ℕ):(∑s∈range n,(s:ℝ))=(n:ℝ)*(n-1)/2:=by
  induction n with
  | zero=>simp
  | succ n h=>rw [sum_range_succ,h];push_cast;ring
theorem sum_power_2(n:ℕ):(∑s∈range n,(s:ℝ)^2)=(n:ℝ)*(n-1)*(2*n-1)/6:=by
  induction n with
  | zero=>simp
  | succ n h=>rw [sum_range_succ,h];push_cast;ring
theorem sum_power_3(n:ℕ):(∑s∈range n,(s:ℝ)^3)=(n:ℝ)^2*(n-1)^2/4:=by
  induction n with
  | zero=>simp
  | succ n h=>rw [sum_range_succ,h];push_cast;ring
theorem sum_power_4(n:ℕ):(∑s∈range n,(s:ℝ)^4)=(n:ℝ)*(n-1)*(2*n-1)*(3*n^2-3*n-1)/30:=by
  induction n with
  | zero=>simp
  | succ n h=>rw [sum_range_succ,h];push_cast;ring
theorem residue_polynomial {p:ℝ}(P:p≠0)(s:ℝ):
    residueZeta p s= (4/(3*p^2))*s^4+(8/(3*p^2)-8/(3*p))*s^3+
        (2/p^2-4/p+5/3)*s^2+(2/(3*p^2)-2/p+5/3-p/3)*s+
        (1/(12*p^2)-1/(3*p)+5/12-p/6+p^2/120) :=by
  unfold residueZeta B3 B4
  field_simp [P];ring
theorem physical_scalar_casimir {p:ℕ}(pp:0<p)(L:ℝ):
    vacuumZeta L p= -( (p:ℝ)^4+10*p^2-14)/(720*p*L):=by
  have P:(p:ℝ)≠0:=by exact_mod_cast pp.ne'
  unfold vacuumZeta
  simp_rw [residue_polynomial P]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib]
  simp_rw [←mul_sum]
  rw [sum_power_1,sum_power_2,sum_power_3,sum_power_4]
  simp only [sum_const,card_range,nsmul_eq_mul]
  by_cases hl:L=0
  · simp [hl]
  · field_simp [P,hl];ring
theorem round_scalar(L:ℝ):vacuumZeta L 1=1/(240*L):=by
  rw [physical_scalar_casimir (by decide:0<1)]
  norm_num
  ring
theorem subtract_same_boundary_Casimir {p:ℕ}(pp:0<p)(L:ℝ):
    vacuumZeta L p-vacuumZeta L 1/p=-( (p:ℝ)^4+10*p^2-11)/(720*p*L):=by
  have P:(p:ℝ)≠0:=by exact_mod_cast pp.ne'
  rw [physical_scalar_casimir pp,round_scalar]
  by_cases h:L=0
  · simp [h]
  · field_simp [P,h];ring
#print axioms shell_zeta_argument
#print axioms physical_scalar_casimir
#print axioms subtract_same_boundary_Casimir
end AdS5CFT4.Gauge.LensScalar
