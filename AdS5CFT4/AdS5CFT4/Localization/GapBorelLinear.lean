import AdS5CFT4.Localization.GapBorelEuler
import AdS5CFT4.Localization.GapGaussianLaplace
/-! # A genuine finite linear lift of Gaussian polynomials to Borel kernels
Even monomials map to the original rational D_h; odd monomials do not
contribute. Work over the actual polynomial support, then recover the
earlier finite-degree cutoff exactly, with no infinite rearrangement.
-/
noncomputable section
open Real Polynomial Finset
namespace AdS5CFT4.Localization.GapRank
open GapBorel

def weight(k:ℕ)(t:ℝ):ℝ:=if k%2=0 then 3/2*4^(k/2)*D (k/2) t else 0
def liftWeight(p:ℝ[X])(t:ℝ):ℝ:=p.sum (fun k a↦a*weight k t)

theorem lift_add(p q:ℝ[X])(t:ℝ):liftWeight (p+q) t=liftWeight p t+liftWeight q t:=by
  unfold liftWeight
  apply Polynomial.sum_add_index <;> intros <;> ring
theorem lift_C_mul(c:ℝ)(p:ℝ[X])(t:ℝ):liftWeight (C c*p) t=c*liftWeight p t:=by
  unfold liftWeight
  rw [←smul_eq_C_mul,Polynomial.sum_smul_index _ _ _ (fun _↦zero_mul _),←smul_eq_mul,Polynomial.smul_sum]
  congr 1
  funext k x
  simp only [smul_eq_mul]
  ring
theorem lift_mono(k:ℕ)(c t:ℝ):liftWeight (monomial k c) t=c*weight k t:=by
  unfold liftWeight
  exact sum_monomial_index (n:=k) c (fun j a↦a*weight j t) (zero_mul _)
theorem lift_zero(t:ℝ):liftWeight 0 t=0:=by simp [liftWeight]
theorem lift_neg(p:ℝ[X])(t:ℝ):liftWeight (-p) t= -liftWeight p t:=by
  rw [←show C (-1:ℝ)*p= -p by simp,lift_C_mul,neg_one_mul]
theorem lift_sub(p q:ℝ[X])(t:ℝ):liftWeight (p-q) t=liftWeight p t-liftWeight q t:=by
  rw [sub_eq_add_neg,lift_add,lift_neg]
  ring

theorem sum_pair(f:ℕ→ℝ)(k:ℕ):
    (∑i∈range (2*k),f i)=∑h∈range k,(f (2*h)+f (2*h+1)):=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [show 2*(k+1)=2*k+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    ring

theorem weight_even(h:ℕ)(t:ℝ):weight (2*h) t=3/2*4^h*D h t:=by
  simp [weight]
theorem weight_odd(h:ℕ)(t:ℝ):weight (2*h+1) t=0:=by
  unfold weight
  rw [if_neg (by omega)]

theorem lift_generated(n:ℕ)(t:ℝ):liftWeight (JointHermite.gapPolynomial (n+2)) t=generatedB n t:=by
  let p:=JointHermite.gapPolynomial (n+2)
  let M:=p.natDegree+1
  unfold liftWeight
  change p.sum (fun k a↦a*weight k t)=_
  rw [sum_over_range' _ (fun _↦zero_mul _) (2*M) (by unfold M;omega),sum_pair]
  simp_rw [weight_even,weight_odd,mul_zero,add_zero]
  unfold generatedB c indices
  change (∑h∈range M,p.coeff (2*h)*(3/2*4^h*D h t))=3/2*∑h∈range M,p.coeff (2*h)*4^h*D h t
  rw [mul_sum]
  apply sum_congr rfl
  intro h _
  ring

#print axioms lift_add
#print axioms lift_generated
end AdS5CFT4.Localization.GapRank
