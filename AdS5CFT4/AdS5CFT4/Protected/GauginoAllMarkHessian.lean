import AdS5CFT4.Protected.GauginoBilinearWick
import AdS5CFT4.Protected.NormalLinearIsometry
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
noncomputable section
namespace AdS5CFT4.Protected.GauginoAllMark
open MvPolynomial Finset Complex
open AdS5CFT4.Protected.Gaugino
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_sum_left inner_sum_right)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate
abbrev B (d:ℕ):=MvPolynomial (Fin d) ℂ
variable {d:ℕ}
theorem gradient_pair{p:ℕ}(F G:B d)(HF:F.IsHomogeneous p):
 (∑ a:Fin d,Gaussian.inner (pderiv a F) (pderiv a G))=(p:ℂ)*Gaussian.inner F G:=by
 have E:(∑ a:Fin d,X a*pderiv a F)=(p:B d)*F:=by simpa [nsmul_eq_mul] using HF.sum_X_mul_pderiv
 simp_rw [←actual_adjoint]
 rw [←inner_sum_left,E,show (p:B d)=C (p:ℂ) by simp,inner_scalarL,map_natCast]

theorem hessian_pair{p:ℕ}(F G:B d)(HF:F.IsHomogeneous p)(HP : 0 < p):
 (∑ a:Fin d,∑ b:Fin d,Gaussian.inner (pderiv b (pderiv a F)) (pderiv b (pderiv a G)))=((p:ℂ)-1)*p*Gaussian.inner F G:=by
 simp_rw [gradient_pair _ _ (HF.pderiv (i:=_)),←mul_sum]
 rw [gradient_pair F G HF,Nat.cast_sub (by omega:1≤p)];push_cast;ring
def marked(p:ℕ)(F:B d)(a b:Fin d):B d:=C ((p:ℂ)⁻¹)*pderiv b (pderiv a F)
lemma marked_pair(p:ℕ)(F G:B d)(a b:Fin d):Gaussian.inner (marked p F a b) (marked p G a b)=((p:ℂ)⁻¹)^2*Gaussian.inner (pderiv b (pderiv a F)) (pderiv b (pderiv a G)):=by
 unfold marked;rw [inner_scalarL,inner_scalarR];simp [map_inv₀,map_natCast];ring

theorem actual_marked_gram{p:ℕ}(F G:B d)(HF:F.IsHomogeneous p)(HP : 0 < p):
 (∑ a:Fin d,∑ b:Fin d,Gaussian.inner (marked p F a b) (marked p G a b))=((p:ℂ)-1)/p*Gaussian.inner F G:=by
 simp_rw [marked_pair,←mul_sum]
 rw [hessian_pair F G HF HP]
 field_simp [show (p:ℂ)≠0 by exact_mod_cast HP.ne'] <;>ring
def braRead(a b c e:Fin d):ℂ:=ExteriorAlgebra.algebraMapInv (remove (b,0,true) (remove (a,0,false) (pair (c,0,false) (e,0,true))))
lemma actual_bra_read(a b c e:Fin d):braRead a b c e=kr a c*kr b e:=by
 unfold braRead
 rw [pairWick]
 simp [mode_kr,kr] <;> split_ifs <;> simp
def measured(p:ℕ)(F G:B d):ℂ:=∑ a:Fin d,∑ b:Fin d,∑ c:Fin d,∑ e:Fin d,Gaussian.inner (marked p F a b) (marked p G c e)*braRead a b c e
lemma actual_row(p:ℕ)(F G:B d)(a b:Fin d):
 (∑ c:Fin d,∑ e:Fin d,Gaussian.inner (marked p F a b) (marked p G c e)*braRead a b c e)=Gaussian.inner (marked p F a b) (marked p G a b):=by
 simp_rw [actual_bra_read]
 rw [sum_eq_single a]
 · simp only [kr,if_true,one_mul]
   rw [sum_eq_single b]
   · simp
   · intro e _ H;simp [Ne.symm H]
   · simp
 · intro c _ H;simp [kr,Ne.symm H]
 · simp

theorem actual_measured_pair{p:ℕ}(F G:B d)(HF:F.IsHomogeneous p)(HP : 0 < p):measured p F G=((p:ℂ)-1)/p*Gaussian.inner F G:=by
 unfold measured;simp_rw [actual_row];exact actual_marked_gram F G HF HP
#print axioms hessian_pair
#print axioms actual_marked_gram
#print axioms actual_bra_read
#print axioms actual_measured_pair
end AdS5CFT4.Protected.GauginoAllMark
