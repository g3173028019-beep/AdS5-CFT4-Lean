import AdS5CFT4.Protected.KonishiN1CubicCenter
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Selected classical N=1 superpotential descendant in canonical
matrix-trace convention Tr(T^aT^b)=δ_ab. W=gYM Tr(Z₀[Z₁,Z₂]);
equivalently √2 gYM times the structure tensor in generators with
Tr(T^aT^b)=δ/2 and canonically rescaled component fields.
The ordinary gauge-covariant chiral superspace EOM
D̄²(̄Φe^V)=4·∂W/∂Φ is an independent classical input;
actual finite polynomial Euler contraction is checked here.
A quantum Konishi chiral anomaly term is not asserted absent. -/
noncomputable section
namespace AdS5CFT4.Protected.KonishiN1
open AdS5CFT4.Perturbative HolomorphicFterm HolomorphicTraceless
open MvPolynomial Finset MeasureTheory
open AdS5CFT4.Protected.Gaussian (inner)
open scoped BigOperators ComplexConjugate
lemma word_hom{N:ℕ}(a b c:Edge N):(word a b c).IsHomogeneous 3:=by
  unfold word
  simpa only [mul_one] using (isHomogeneous_X ℂ ((0:Fin 3),a)).mul ((isHomogeneous_X ℂ ((1:Fin 3),b)).mul (isHomogeneous_X ℂ ((2:Fin 3),c)))
lemma cubic_hom(N:ℕ):(cubic N).IsHomogeneous 3:=by
  unfold cubic Ftrace Rtrace
  apply IsHomogeneous.sub
  · apply IsHomogeneous.sum;intro u hu;exact word_hom _ _ _
  · apply IsHomogeneous.sum;intro u hu;exact word_hom _ _ _
def superpot(N:ℕ)(g:ℝ):Poly N:=C (g:ℂ)*cubic N
lemma superpot_hom(N:ℕ)(g:ℝ):(superpot N g).IsHomogeneous 3:=(cubic_hom N).C_mul _
def eomDesc(N:ℕ)(g:ℝ):Poly N:=4*∑i:HolomorphicFterm.Coord (Fin 3) (Fin N),X i*pderiv i (superpot N g)
theorem actual_classical_EOM(N:ℕ)(g:ℝ):eomDesc N g=C (12*(g:ℂ))*cubic N:=by
  unfold eomDesc
  rw [(superpot_hom N g).sum_X_mul_pderiv]
  unfold superpot
  rw [nsmul_eq_mul,←map_ofNat C 4,←map_natCast (C : ℂ→+* Poly N) 3,←mul_assoc,←mul_assoc,←map_mul,←map_mul]
  congr 2
  ring
lemma scaled_inner{N:ℕ}(p:Poly N)(a:ℝ):inner (C (a:ℂ)*p) (C (a:ℂ)*p)=(a:ℂ)^2*inner p p:=by
  unfold AdS5CFT4.Protected.Gaussian.inner
  have H(x:HolomorphicFterm.Coord (Fin 3) (Fin N)→ℂ):
      conj (eval x (C (a:ℂ)*p))*eval x (C (a:ℂ)*p)=(a:ℂ)^2*(conj (eval x p)*eval x p):=by simp only [map_mul,eval_C,Complex.conj_ofReal];ring
  simp_rw [H,integral_const_mul]
theorem original_classical_desc_norm(N:ℕ)[Nonempty (Fin N)](g:ℝ):
    inner (P (F:=Fin 3) (ι:=Fin N) (eomDesc N g)) (P (eomDesc N g))=
      288*(g:ℂ)^2*(N:ℂ)*((N:ℂ)^2-1):=by
  have E:P (F:=Fin 3) (ι:=Fin N) (C (12*(g:ℂ)))=C (12*(g:ℂ)):=by
    simpa only [MvPolynomial.algebraMap_eq] using (P (F:=Fin 3) (ι:=Fin N)).commutes (12*(g:ℂ))
  have T:P (F:=Fin 3) (ι:=Fin N) (eomDesc N g)=C (12*(g:ℂ))*cubic N:=by
    rw [actual_classical_EOM]
    calc _=P (C (12*(g:ℂ)))*P (cubic N):=map_mul _ _ _
         _=_:=by rw [E,SU_cubic_actual]
  rw [T,show C (12*(g:ℂ))=C ((12*g:ℝ):ℂ) by push_cast;rfl,
    scaled_inner,true_cubic_gram]
  push_cast
  ring
#print axioms actual_classical_EOM
#print axioms original_classical_desc_norm
end AdS5CFT4.Protected.KonishiN1
