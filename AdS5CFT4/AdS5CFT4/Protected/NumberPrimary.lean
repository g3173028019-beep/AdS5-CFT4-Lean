import AdS5CFT4.Perturbative.BargmannTransport
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.MeasureTheory.Integral.Prod

/-! # Actual finite-rank 20' insertion in the holomorphic sector
In a Gaussian adjoint basis take H=||Z||²−||W||² with independent complex
matrices Z,W. The subtraction is between two equal scalar flavors and
cancels the disconnected trace; on the six real fields this is traceless.
The following expectation is computed using actual probability measures and
the integration-by-parts adjoint, not an assigned R-charge eigenvalue. -/
noncomputable section
namespace AdS5CFT4.Protected.NumberPrimary
open MeasureTheory MvPolynomial Finset Perturbative.BargmannTransport
open scoped Classical ComplexConjugate
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
abbrev P (ι:Type*) := MvPolynomial ι ℂ
def density (z:ι→ℂ):ℂ:=∑i,conj (z i)*z i
def obs (F G:P ι) (z:ι→ℂ):ℂ:=conj (eval z F)*eval z G
def H (zw:(ι→ℂ)×(ι→ℂ)):ℂ:=density zw.1-density zw.2
lemma eval_marked (i:ι) (F G:P ι) (z:ι→ℂ):
 obs (X i*F) (X i*G) z=(conj (z i)*z i)*obs F G z:=by simp [obs,map_mul];ring
lemma mark_sum (F G:P ι) (z:ι→ℂ):density z*obs F G z=∑i,obs (X i*F) (X i*G) z:=by
 simp only [density,Finset.sum_mul,eval_marked]
theorem weighted_integrable (F G:P ι):
 Integrable (fun z=>density z*obs F G z) (Gaussian.ensemble ι):=by
 simp_rw [mark_sum]
 exact integrable_finsetSum _ (fun i _=>Gaussian.integrable_pair _ _)
lemma obs_integrable (F G:P ι):Integrable (obs F G) (Gaussian.ensemble ι):=Gaussian.integrable_pair F G
lemma inner_nsmul (n:ℕ) (F G:P ι):Gaussian.inner F (n • G)=(n:ℂ)*Gaussian.inner F G:=by
 induction n with
 | zero=>simp [Gaussian.inner]
 | succ n ih=>rw [succ_nsmul,Perturbative.BargmannTransport.inner_add_right,ih];push_cast;ring
theorem weighted {k:ℕ} (F G:P ι) (hk:G.IsHomogeneous k):
 (∫z,density z*obs F G z ∂Gaussian.ensemble ι)=
 ((Fintype.card ι:ℂ)+k)*Gaussian.inner F G:=by
 classical
 simp_rw [mark_sum]
 rw [integral_finsetSum _ (fun i _=>obs_integrable _ _)]
 change (∑i,Gaussian.inner (X i*F) (X i*G))=_
 simp_rw [actual_adjoint,pderiv_mul,pderiv_X_self,one_mul,Perturbative.BargmannTransport.inner_add_right]
 rw [Finset.sum_add_distrib,Finset.sum_const,←inner_sum_right,hk.sum_X_mul_pderiv,inner_nsmul]
 simp [nsmul_eq_mul];ring
lemma expectation_density:(∫z,density z ∂Gaussian.ensemble ι)=(Fintype.card ι:ℂ):=by
 simpa [obs,Gaussian.inner] using weighted (ι:=ι) (1:P ι) 1 (isHomogeneous_one (R:=ℂ) ι)
lemma density_integrable:Integrable (density (ι:=ι)) (Gaussian.ensemble ι):=by
 simpa [obs] using weighted_integrable (1:P ι) 1
lemma density_by_terms (z:ι→ℂ):density z=∑i,obs (X i) (X i) z:=by simp [density,obs]
lemma density_square (z:ι→ℂ):density z^2=∑i,density z*obs (X i) (X i) z:=by
 rw [sq,←Finset.mul_sum,←density_by_terms]
lemma square_integrable:Integrable (fun z=>density z^2) (Gaussian.ensemble ι):=by
 simp_rw [density_square];exact integrable_finsetSum _ (fun i _=>weighted_integrable _ _)
lemma square_mean:(∫z,density z^2 ∂Gaussian.ensemble ι)=
 ((Fintype.card ι:ℂ)+1)*(Fintype.card ι:ℂ):=by
 simp_rw [density_square]
 rw [integral_finsetSum _ (fun i _=>weighted_integrable _ _)]
 simp_rw [weighted _ _ (isHomogeneous_X ℂ _),Nat.cast_one]
 rw [←Finset.mul_sum]
 congr 1
 rw [←expectation_density]
 simp_rw [density_by_terms]
 rw [integral_finsetSum _ (fun i _=>obs_integrable _ _)]
 rfl
def pairLaw (ι:Type*) [Fintype ι]:Measure ((ι→ℂ)×(ι→ℂ)) := (Gaussian.ensemble ι).prod (Gaussian.ensemble ι)
/-- The exact finite-rank coefficient for **every** homogeneous holomorphic
observable (multi-trace as well). No leading genus replacement is made. -/
theorem measured_insertion {k:ℕ} (F G:P ι) (hk:G.IsHomogeneous k):
 (∫zw,H zw*obs F G zw.1 ∂pairLaw ι)=(k:ℂ)*Gaussian.inner F G:=by
 let f (zw:(ι→ℂ)×(ι→ℂ)):= (density zw.1*obs F G zw.1)*(1:ℂ)
 let g (zw:(ι→ℂ)×(ι→ℂ)):=obs F G zw.1*density zw.2
 have eq (zw:(ι→ℂ)×(ι→ℂ)):H zw*obs F G zw.1=f zw-g zw:=by unfold H f g;ring
 have hf:Integrable f (pairLaw ι):=(weighted_integrable F G).mul_prod (integrable_const (1:ℂ))
 have hg:Integrable g (pairLaw ι):=(Gaussian.integrable_pair F G).mul_prod density_integrable
 simp_rw [eq]
 rw [integral_sub hf hg]
 unfold f g pairLaw
 rw [integral_prod_mul (fun z=>density z*obs F G z) (fun _=>1),
   integral_prod_mul (obs F G) density,weighted F G hk,expectation_density]
 simp [obs,Gaussian.inner];ring
end AdS5CFT4.Protected.NumberPrimary
#print axioms AdS5CFT4.Protected.NumberPrimary.measured_insertion
