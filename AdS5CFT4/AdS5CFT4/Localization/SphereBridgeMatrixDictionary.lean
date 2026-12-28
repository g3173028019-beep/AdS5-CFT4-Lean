import AdS5CFT4.Localization.SphereBridgeColourLaw
import AdS5CFT4.Localization.SphereBridgeHermitian
import AdS5CFT4.Localization.SphereBridgeRawWick
/-! # Exact ordinary polynomial matrix bridge dictionary
Use the original Hermitian materialization, actual theorems for
arbitrary area cuts and genuine finite colour Gaussian pair law.
Every raw polynomial observable in the two physical matrices has
a finite, constructive Hermite coefficient expansion, and its
actual joint measured Gram is the exact correlation-weighted sum.
The external 4d→zero-instanton DGRT identification remains input.
-/
noncomputable section
open MeasureTheory MvPolynomial Finset Complex
open scoped ComplexConjugate Classical
namespace AdS5CFT4.Localization.SphereBridge
open DGWGapGaussian AdS5CFT4.Protected WickReal.Herm
def physicalStd{m:ℕ}(g:ℝ)(d:Fin m→ℝ)(i:ℕ):ℝ:=
    g/Real.sqrt (totalArea d)*Real.sqrt (dot (coeff d i) (coeff d i))
theorem physical_coordinate{m:ℕ}(g:ℝ)(d:Fin m→ℝ)(i:ℕ)
    (A:0<dot (coeff d i) (coeff d i))(z:cartan m):
    g/Real.sqrt (totalArea d)*bridge d i z=
      physicalStd g d i*lin (normalize (coeff d i)) z:=by
  unfold physicalStd normalize
  rw [lin_scale]
  have H:Real.sqrt (dot (coeff d i) (coeff d i))≠0:=(Real.sqrt_pos.mpr A).ne'
  rw [←mul_assoc,mul_assoc (g/Real.sqrt (totalArea d)),mul_inv_cancel₀ H,mul_one]
  rfl
def sourceScale{ι:Type*}(t:ℝ):MvPolynomial ι ℂ→ₐ[ℂ]MvPolynomial ι ℂ:=
    aeval (fun i↦C (t:ℂ)*X i)
theorem scale_read{ι:Type*}(F:MvPolynomial ι ℂ)(t:ℝ)(u:ι→ℝ):
    eval (fun i↦(u i:ℂ)) (sourceScale t F)=eval (fun i↦((t*u i:ℝ):ℂ)) F:=by
  induction F using MvPolynomial.induction_on with
  | C a=>simp [sourceScale]
  | add p q A B=>simp [map_add,A,B]
  | mul_X p i A=>
    simp only [map_mul,A]
    congr 1
    simp [sourceScale,Complex.ofReal_mul]
def rawMatrix{N:ℕ}(p:MvPolynomial (Edge N) ℂ)(X:MatN N):ℂ:=eval (fun e↦X e.1 e.2) p
def physicalPoly{N m:ℕ}(p:MvPolynomial (Edge N) ℂ)(g:ℝ)(d:Fin m→ℝ)(i:ℕ):MvPolynomial (Edge N) ℂ:=
    sourceScale (physicalStd g d i) (WickReal.Frame.lift WickReal.Herm.row p)
theorem physical_poly_read{N m:ℕ}(p:MvPolynomial (Edge N) ℂ)(g:ℝ)(d:Fin m→ℝ)(i:ℕ)
    (A:0<dot (coeff d i) (coeff d i))(z:ColourState N m):
    rawMatrix p (matrixBridge g d i z)=
      eval (fun e↦(lin (normalize (coeff d i)) (z e):ℂ)) (physicalPoly p g d i):=by
  unfold rawMatrix matrixBridge colourBridge physicalPoly
  rw [scale_read,WickReal.Herm.literal]
  have E:(fun e:Edge N↦g/Real.sqrt (totalArea d)*bridge d i (z e))=
    fun e↦physicalStd g d i*lin (normalize (coeff d i)) (z e):=funext (fun e↦physical_coordinate g d i A (z e))
  rw [E]
theorem true_matrix_polynomial_pair{N m:ℕ}(p q:MvPolynomial (Edge N) ℂ)(g:ℝ)
    (d:Fin m→ℝ)(D:∀j,0≤d j)(A:0<totalArea d)(i k:ℕ)(I:i≤k)
    (L:0<area d i)(M:area d i < area d k)(R:area d k < totalArea d):
    ∃P Q:MvPolynomial (Edge N) ℂ,
      (∀u:Edge N→ℝ,WickReal.wick P u=eval (fun e↦(u e:ℂ)) (physicalPoly p g d i)) ∧
      (∀u:Edge N→ℝ,WickReal.wick Q u=eval (fun e↦(u e:ℂ)) (physicalPoly q g d k)) ∧
      (∫z:ColourState N m,conj (rawMatrix p (matrixBridge g d i z))*rawMatrix q (matrixBridge g d k z)
          ∂colourMeasure N m)=
      ∑h∈P.support,conj (P.coeff h)*Q.coeff h*
        ((((Real.sqrt (area d i*(totalArea d-area d k)/(area d k*(totalArea d-area d i)))):ℝ):ℂ)^(degree h)*
          (Gaussian.multiplicity h:ℂ)):=by
  obtain ⟨P,HP⟩:=raw_expansion (physicalPoly p g d i)
  obtain ⟨Q,HQ⟩:=raw_expansion (physicalPoly q g d k)
  have V:=interior_dot_pos d D A i L (M.trans R)
  have W:=interior_dot_pos d D A k (L.trans M) R
  have E:0<dot (coeff d i) (coeff d i)*dot (coeff d k) (coeff d k)-(dot (coeff d i) (coeff d k))^2:=by
    rw [pair_determinant d D A i k I]
    exact div_pos (mul_pos (mul_pos L (sub_pos.mpr M)) (sub_pos.mpr R)) A
  refine ⟨P,Q,HP,HQ,?_⟩
  simp_rw [physical_poly_read p g d i V,physical_poly_read q g d k W,←HP,←HQ]
  have H:=measured_bridge_gram (coeff d i) (coeff d k) V W
    (sub_pos.mpr (corr_square_lt _ _ V W E)) P Q
  rw [area_corr d D A i k I L M R] at H
  exact H
#print axioms physical_poly_read
#print axioms true_matrix_polynomial_pair
end AdS5CFT4.Localization.SphereBridge
