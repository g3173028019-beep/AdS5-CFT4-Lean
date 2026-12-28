import AdS5CFT4.Perturbative.HolomorphicFtermVertex
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import AdS5CFT4.Protected.NormalLinearIsometry
noncomputable section
namespace AdS5CFT4.Protected.FtermBound
open Finset MeasureTheory MvPolynomial Gaussian
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_sum_left)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL)
open scoped Classical ComplexConjugate
variable {α ι:Type*} [Fintype α] [Fintype ι]
def v2(z:ℂ):ℝ:=z.re^2+z.im^2
lemma v2_eval(z:ℂ):(conj z*z).re=v2 z:=by simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,v2];ring
lemma v2_sum(f:ι→ℂ):v2 (∑i,f i)≤(Fintype.card ι:ℝ)*(∑i,v2 (f i)):=by
 have R:=sum_mul_sq_le_sq_mul_sq univ (fun _:ι=>(1:ℝ)) (fun i=>(f i).re)
 have I:=sum_mul_sq_le_sq_mul_sq univ (fun _:ι=>(1:ℝ)) (fun i=>(f i).im)
 simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul] at R I
 simp only [v2,Complex.re_sum,Complex.im_sum,sum_add_distrib,mul_add]
 linarith
lemma v2_sub(z w:ℂ):v2 (z-w)≤2*(v2 z+v2 w):=by
 simp only [v2,Complex.sub_re,Complex.sub_im];nlinarith [sq_nonneg (z.re+w.re),sq_nonneg (z.im+w.im)]
lemma v2_int(P:MvPolynomial α ℂ):Integrable (fun z=>v2 (eval z P)) (ensemble α):=by
 have I:Integrable (fun z=>(conj (eval z P)*eval z P).re) (ensemble α):=(integrable_pair P P).re
 simpa only [v2_eval] using I
lemma v2_mass(P:MvPolynomial α ℂ):(∫z,v2 (eval z P) ∂ensemble α)=(inner P P).re:=by
 change (∫z,v2 (eval z P) ∂ensemble α)=(∫z,conj (eval z P)*eval z P ∂ensemble α).re
 calc
  _=∫z,(conj (eval z P)*eval z P).re ∂ensemble α:=by simp only [v2_eval]
  _=_:=integral_re (integrable_pair P P)
lemma signed_point_bound(f g:ι→ℂ):v2 (∑i,(f i-g i))≤2*(Fintype.card ι:ℝ)*(∑i,(v2 (f i)+v2 (g i))):=by
 have E:(∑i,v2 (f i-g i))≤2*(∑i,(v2 (f i)+v2 (g i))):=by
  rw [mul_sum];exact sum_le_sum (fun i _=>v2_sub _ _)
 calc
  _≤(Fintype.card ι:ℝ)*(∑i,v2 (f i-g i)):=v2_sum _
  _≤(Fintype.card ι:ℝ)*(2*(∑i,(v2 (f i)+v2 (g i)))):=mul_le_mul_of_nonneg_left E (by positivity)
  _=_:=by ring
def signedDensity(A B:ι→MvPolynomial α ℂ)(z:α→ℂ):ℝ:=∑i,(v2 (eval z (A i))+v2 (eval z (B i)))
lemma signedDensity_int(A B:ι→MvPolynomial α ℂ):Integrable (signedDensity A B) (ensemble α):=by
 unfold signedDensity
 have I (i:ι):Integrable (fun z=>v2 (eval z (A i))+v2 (eval z (B i))) (ensemble α):=(v2_int (A i)).add (v2_int (B i))
 exact integrable_finsetSum _ (fun i _=>I i)
lemma signedDensity_mass(A B:ι→MvPolynomial α ℂ):
 (∫z,signedDensity A B z ∂ensemble α)=∑i,((inner (A i) (A i)).re+(inner (B i) (B i)).re):=by
 unfold signedDensity
 have I (i:ι):Integrable (fun z=>v2 (eval z (A i))+v2 (eval z (B i))) (ensemble α):=(v2_int (A i)).add (v2_int (B i))
 rw [integral_finsetSum _ (fun i _=>I i)]
 apply sum_congr rfl;intro i _
 rw [integral_add (v2_int (A i)) (v2_int (B i)),v2_mass,v2_mass]
theorem actual_signed_packet_bound(A B:ι→MvPolynomial α ℂ):
 (inner (∑i,(A i-B i)) (∑i,(A i-B i))).re≤2*(Fintype.card ι:ℝ)*(∑i,((inner (A i) (A i)).re+(inner (B i) (B i)).re)):=by
 let Q:=∑i,(A i-B i)
 have D(z:α→ℂ):v2 (eval z Q)≤2*(Fintype.card ι:ℝ)*signedDensity A B z:=by
  simpa only [Q,map_sum,map_sub,signedDensity] using signed_point_bound (fun i=>eval z (A i)) (fun i=>eval z (B i))
 calc
  _=∫z,v2 (eval z Q) ∂ensemble α:=(v2_mass Q).symm
  _≤∫z,(2*(Fintype.card ι:ℝ))*signedDensity A B z ∂ensemble α:=integral_mono (v2_int Q) ((signedDensity_int A B).const_mul _) D
  _=_:=by rw [integral_const_mul,signedDensity_mass]
lemma flat_first_euler{l:ℕ}(P:MvPolynomial α ℂ)(HP:P.IsHomogeneous l):
 (∑i:α,inner (pderiv i P) (pderiv i P))=(l:ℂ)*inner P P:=by
 have E:(∑i:α,X i*pderiv i P)=C (l:ℂ)*P:=by simpa [nsmul_eq_mul] using HP.sum_X_mul_pderiv
 simp_rw [←actual_adjoint,←inner_sum_left]
 rw [E,inner_scalarL];simp
lemma flat_second_euler{l:ℕ}(P:MvPolynomial α ℂ)(HP:P.IsHomogeneous l):
 (∑i:α,∑j:α,inner (pderiv j (pderiv i P)) (pderiv j (pderiv i P)))=((l-1:ℕ):ℂ)*(l:ℂ)*inner P P:=by
 have E(i:α):(∑j:α,inner (pderiv j (pderiv i P)) (pderiv j (pderiv i P)))=((l-1:ℕ):ℂ)*inner (pderiv i P) (pderiv i P):=flat_first_euler _ HP.pderiv
 simp_rw [E,←mul_sum,flat_first_euler P HP];ring
#print axioms actual_signed_packet_bound
#print axioms flat_second_euler
end AdS5CFT4.Protected.FtermBound
