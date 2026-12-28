import AdS5CFT4.Localization.MagneticOscillator
/-! Displaced Gaussian Slater pair, for arbitrary occupied oscillator degrees.
This does not assume consecutive occupation numbers. In particular the even
and odd Weyl alternants of the classical orthogonal/symplectic groups obey
the same exact integrated complex phase cancellation. -/
open Polynomial Finset Matrix MeasureTheory
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.SelectedMagnetic
open MagneticHermite MagneticOscillator

def slaterC{N:ℕ}(ν:Fin N→ℕ)(B:cartan N)(z:ℂ)(x:cartan N):Matrix (Fin N) (Fin N) ℂ:=
  fun i j ↦ shift (ν j) (z*(B i:ℂ)) (x i)
def A{N:ℕ}(ν:Fin N→ℕ)(B:cartan N)(z:ℂ)(x:cartan N):ℂ:=
  (slaterC ν B z x).det
def W{N:ℕ}(ν:Fin N→ℕ)(B:cartan N)(z w:ℂ):ℂ:=
  ∫x,A ν B z x*A ν B w x ∂gaussianCartan N
def eps{N:ℕ}(p:Equiv.Perm (Fin N)):ℂ:=(p.sign:ℤ)
lemma expansion{N:ℕ}(ν:Fin N→ℕ)(B:cartan N)(z:ℂ)(x:cartan N):
    A ν B z x=∑p:Equiv.Perm (Fin N),eps p*∏i,shift (ν (p i)) (z*(B i:ℂ)) (x i):=by
  unfold A
  rw [←Matrix.det_transpose,Matrix.det_apply']
  rfl
def sector{N:ℕ}(ν:Fin N→ℕ)(B:cartan N)(z w:ℂ)(p q:Equiv.Perm (Fin N))(x:cartan N):ℂ:=
  eps p*eps q*∏i,pair (ν (p i)) (ν (q i)) (z*(B i:ℂ)) (w*(B i:ℂ)) (x i)
lemma products{N:ℕ}(ν:Fin N→ℕ)(B:cartan N)(z w:ℂ)(x:cartan N):
    A ν B z x*A ν B w x=∑p:Equiv.Perm (Fin N),∑q:Equiv.Perm (Fin N),sector ν B z w p q x:=by
  rw [expansion,expansion,sum_mul]
  apply sum_congr rfl;intro p _;rw [mul_sum]
  apply sum_congr rfl;intro q _;simp [sector,pair,prod_mul_distrib];ring
lemma sector_integrable{N:ℕ}(ν:Fin N→ℕ)(B:cartan N)(z w:ℂ)(p q:Equiv.Perm (Fin N)):
    Integrable (sector ν B z w p q) (gaussianCartan N):=
  (Integrable.fintype_prod (f:=fun i:Fin N↦pair (ν (p i)) (ν (q i)) (z*(B i:ℂ)) (w*(B i:ℂ)))
    (fun _↦pair_i ..)).const_mul _
theorem product_integrable{N:ℕ}(ν:Fin N→ℕ)(B:cartan N)(z w:ℂ):
    Integrable (fun x↦A ν B z x * A ν B w x) (gaussianCartan N):=by
  simp_rw [products]
  exact integrable_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦sector_integrable _ _ _ _ p q))
theorem contracted{N:ℕ}(ν:Fin N→ℕ)(B:cartan N)(z w:ℂ):
    W ν B z w=∑p:Equiv.Perm (Fin N),∑q:Equiv.Perm (Fin N),eps p*eps q*
      ∏i,gram (ν (p i)) (ν (q i)) (z*(B i:ℂ)) (w*(B i:ℂ)):=by
  unfold W;simp_rw [products]
  rw [integral_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦sector_integrable _ _ _ _ p q))]
  simp_rw [integral_finsetSum _ (fun q _↦sector_integrable _ _ _ _ _ q),sector,integral_const_mul]
  apply sum_congr rfl;intro p _;apply sum_congr rfl;intro q _
  apply congrArg (fun c:ℂ↦(eps p*eps q)*c)
  exact integral_fin_nat_prod_eq_prod (μ:=fun _:Fin N↦stdGaussian) _
theorem balanced{N:ℕ}(ν:Fin N→ℕ)(B:cartan N)(z w s t:ℂ)(h:s*t=1):
    W ν B (s*z) (t*w)=W ν B z w:=by
  rw [contracted,contracted]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  apply congrArg (fun c:ℂ↦(eps p*eps q)*c)
  simp_rw [mul_assoc s z,mul_assoc t w,phase h,prod_mul_distrib]
  have P:(∏i,s^(ν (p i)))=s^(∑i,ν i):=by
    rw [Finset.prod_pow_eq_pow_sum,Equiv.sum_comp p ν]
  have Q:(∏i,t^(ν (q i)))=t^(∑i,ν i):=by
    rw [Finset.prod_pow_eq_pow_sum,Equiv.sum_comp q ν]
  rw [P,Q,←mul_pow,h,one_pow,one_mul]
#print axioms product_integrable
#print axioms balanced
end AdS5CFT4.Localization.SelectedMagnetic
