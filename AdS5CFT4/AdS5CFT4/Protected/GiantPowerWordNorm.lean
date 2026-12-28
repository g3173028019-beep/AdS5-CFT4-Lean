import AdS5CFT4.Protected.GiantMarkedWordGram
import AdS5CFT4.Protected.SingleParticleQuadraticGround

/-! The exact one-mark determinant norm for an independent power
Y^J is the measured norm of the closed trace Tr(Y^(J+1)), times
(N−1)!/(J+1). This uses the actual cyclic derivative and measured
Euler creation/annihilation relation, with all nonplanar terms
retained and without a large-N representation hypothesis. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantCofactor
open MvPolynomial Matrix Finset
open AdS5CFT4.Protected.TraceSplit (tr mat derivative_trace)
open AdS5CFT4.Protected.SingleParticle (raw_trace_homogeneous)
open AdS5CFT4.Protected.OneBridge (actual_gradient_sum)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate

def powerWord(N J:ℕ):Word N:=(mat N)^J

lemma actual_gradient_entry(N J:ℕ)(e:Exterior.Edge N):
 Gaussian.inner (pderiv e (tr N (J+1))) (pderiv e (tr N (J+1)))=
 ((J+1:ℕ):ℂ)^2*Gaussian.inner (powerWord N J e.2 e.1) (powerWord N J e.2 e.1):=by
 rcases e with ⟨a,b⟩
 rw [derivative_trace]
 change Gaussian.inner ((J+1) • powerWord N J b a) ((J+1) • powerWord N J b a)=_
 rw [show (J+1) • powerWord N J b a=C ((J+1:ℕ):ℂ)*powerWord N J b a by simp [nsmul_eq_mul],
     inner_scalarL,inner_scalarR]
 simp
 ring

theorem actual_closed_to_open(N J:ℕ):
 (∑e:Exterior.Edge N,Gaussian.inner (powerWord N J e.1 e.2) (powerWord N J e.1 e.2))=
 Gaussian.inner (tr N (J+1)) (tr N (J+1))/((J+1:ℕ):ℂ):=by
 have G:=actual_gradient_sum (tr N (J+1)) (raw_trace_homogeneous N (J+1))
 simp_rw [actual_gradient_entry,←mul_sum] at G
 have E:(∑e:Exterior.Edge N,Gaussian.inner (powerWord N J e.2 e.1) (powerWord N J e.2 e.1))=
       (∑e:Exterior.Edge N,Gaussian.inner (powerWord N J e.1 e.2) (powerWord N J e.1 e.2)):=by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
 rw [E] at G
 have P:((J+1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero J)
 apply (eq_div_iff P).2
 apply mul_left_cancel₀ P
 linear_combination G

theorem exact_power_norm(n J:ℕ):
 jointInner (powerWord (n+1) J) (powerWord (n+1) J)=
 (n.factorial:ℂ)/((J+1:ℕ):ℂ)*Gaussian.inner (tr (n+1) (J+1)) (tr (n+1) (J+1)):=by
 rw [whole_marked_inner,actual_closed_to_open]
 ring

#print axioms actual_closed_to_open
#print axioms exact_power_norm
end AdS5CFT4.Protected.GiantCofactor
