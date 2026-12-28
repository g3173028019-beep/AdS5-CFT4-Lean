import AdS5CFT4.Protected.StringPoleNonintegral

/-! Whole physical-angle residue of the massive Virasoro-Shapiro
reduced scalar amplitude. In the original convention a=-s,b=-t,
at the m-th massive pole (m=n+1) b=m(1−x)/2, with −1<x<1.
For all noninteger b the actual Gamma residue is the square of
the real polynomial. The latter, not the full amplitude at a
crossed pole, is continuously defined on the closed angular range. -/
noncomputable section
namespace AdS5CFT4.Protected.StringPole
open AdS5CFT4.Perturbative.Sphere
open Complex Filter Finset Set
open scoped Topology

lemma full_reduced_pole(n:ℕ)(b:ℝ)(H:NonIntegral b):
 Tendsto (fun w:ℂ=>w*reducedContinuation (w-n) b) (𝓝[≠] 0)
 (𝓝 ((diskPolynomial n b/(n.factorial:ℂ))^2/((b:ℂ)-n)^2)):=by
 have L:=full_raw_pole n b H
 rw [full_raw_square n b H] at L
 have T:Tendsto (fun w:ℂ=>(Real.pi:ℂ)*(w-n+b)^2) (𝓝[≠] 0)
     (𝓝 ((Real.pi:ℂ)*((b:ℂ)-n)^2)):=by
  have D:=cont_shift (fun w:ℂ=>(Real.pi:ℂ)*(w-n+b)^2) (by fun_prop)
  rw [show (0:ℂ)-n+b=(b:ℂ)-n by ring] at D
  exact D
 have B:(b:ℂ)-n≠0:=by simpa using minus_nat_np b H n 0
 have P:(Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
 have J:=L.div T (mul_ne_zero P (pow_ne_zero 2 B))
 have E:((Real.pi:ℂ)*(diskPolynomial n b/(n.factorial:ℂ))^2)/
   ((Real.pi:ℂ)*((b:ℂ)-n)^2)=(diskPolynomial n b/(n.factorial:ℂ))^2/((b:ℂ)-n)^2:=by
  field_simp [P,B]
 rw [E] at J
 exact J.congr' (Eventually.of_forall (fun w=>mul_div_assoc _ _ _))

theorem full_massive_pole(n:ℕ)(b:ℝ)(H:NonIntegral b):
 Tendsto (fun w:ℂ=>w*reducedContinuation (w-(n+1:ℕ)) b) (𝓝[≠] 0)
 (𝓝 ((diskPolynomial n b/((n+1).factorial:ℂ))^2)):=by
 have T:=full_reduced_pole (n+1) b H
 have B:(b:ℂ)-(n+1:ℕ)≠0:=by simpa using minus_nat_np b H (n+1) 0
 have E:(diskPolynomial (n+1) b/((n+1).factorial:ℂ))^2/((b:ℂ)-(n+1:ℕ))^2=
   (diskPolynomial n b/((n+1).factorial:ℂ))^2:=by rw [diskPolynomial_succ];field_simp [B]
 rw [E] at T
 exact T

def crossed(n:ℕ)(x:ℝ):ℝ:=(n+1)*(1-x)/2
def realPolynomial(n:ℕ)(b:ℝ):ℝ:=∏j∈range n,(b-(j+1:ℕ))
def angularResidue(n:ℕ)(x:ℝ):ℝ:=(realPolynomial n (crossed n x)/(n+1).factorial)^2

lemma disk_real(n:ℕ)(b:ℝ):(realPolynomial n b:ℂ)=diskPolynomial n b:=by
 unfold realPolynomial diskPolynomial
 push_cast
 rfl

theorem actual_angular_pole(n:ℕ)(x:ℝ)(H:NonIntegral (crossed n x)):
 Tendsto (fun w:ℂ=>w*reducedContinuation (w-(n+1:ℕ)) (crossed n x)) (𝓝[≠] 0)
  (𝓝 ((angularResidue n x:ℝ):ℂ)):=by
 have E:((angularResidue n x:ℝ):ℂ)=(diskPolynomial n (crossed n x)/((n+1).factorial:ℂ))^2:=by
  unfold angularResidue
  push_cast
  rw [disk_real]
 rw [E]
 exact full_massive_pole n (crossed n x) H

theorem angular_positive(n:ℕ)(x:ℝ):0≤angularResidue n x:=sq_nonneg _
theorem angular_continuous(n:ℕ):Continuous (angularResidue n):=by unfold angularResidue realPolynomial crossed;fun_prop

theorem first_angular(x:ℝ):angularResidue 0 x=1:=by norm_num [angularResidue,realPolynomial,crossed]
theorem second_angular(x:ℝ):angularResidue 1 x=x^2/4:=by norm_num [angularResidue,realPolynomial,crossed] <;>ring
theorem third_angular(x:ℝ):angularResidue 2 x=(9*x^2-1)^2/576:=by
 norm_num [angularResidue,realPolynomial,crossed,Finset.prod_range_succ] <;>ring

#print axioms actual_angular_pole
#print axioms angular_continuous
#print axioms second_angular
#print axioms third_angular
end AdS5CFT4.Protected.StringPole
