import AdS5CFT4.Protected.DilatinoAngularUnit
import AdS5CFT4.Protected.DilatinoBoundaryAction
import AdS5CFT4.Protected.GravitinoKineticAbsolute

/-! Actual right-chiral 10d dilatino kinetic bilinear on the
measured selected angular modes. The coefficient kappa of the
original 10d Dirac kinetic term is explicitly supplied in units
1/(16πG10); the measured angular and external canonical field
scaling are outputs, not fixed by requiring a CFT correlator. -/
noncomputable section
namespace AdS5CFT4.Protected.Dilatino
open AdS5CFT4.SUSY.IIBSpin AdS5CFT4.SUSY.SpinBilinear AdS5CFT4.Moduli AdS5CFT4.Protected.RoundFive Matrix MeasureTheory Real Complex
open scoped BigOperators Kronecker
lemma pair_right_block(A:M32)(u v:V16):pair (right u) (right v) A=pair u v (A.submatrix Sum.inr Sum.inr):=by
  simp [pair,AdS5CFT4.SUSY.IIBSpin.right,Fintype.sum_sum_type,Matrix.submatrix_apply]
theorem actual_right_kinetic(u v α β:V4)(i:Fin 5):
    pair (right (tens u α)) (right (tens v β)) (diracH10*GA i)=pair u v (1:M)*pair α β (diracH*ga i):=by
  rw [←right_mul,GA,oddA_right]
  have H:pair (right (tens u α)) (left (tens v (ga i *ᵥβ))) diracH10=
    pair (right (tens u α)) (diracH10 *ᵥleft (tens v (ga i *ᵥβ))) 1:=by rw [right_mul,one_mul]
  rw [H,diracH10,oddA_left,pair_right_block]
  have E:((1:M32).submatrix Sum.inr Sum.inr)=(1:M16):=by ext a b;simp [Matrix.one_apply]
  rw [E]
  have F:(1:M16)=(1:M)⊗ₖ(1:M):=by
    ext ⟨a,b⟩ ⟨c,d⟩
    by_cases A:a=c <;>by_cases B:b=d <;>simp [Matrix.one_apply,Prod.ext_iff,A,B]
  rw [F,pair_kron,right_mul,right_mul,one_mul]
/-- A selected physical spherical branch, normalized to the measured
geometric volume at every harmonic degree. -/
def harmonicMode(k:ℕ)(heavy:Bool)(x:S):V4:=if heavy then scaledHeavy k x else scaledLight k x
lemma harmonic_mode_norm(k:ℕ)(heavy:Bool):
    (∫s:S,pair (harmonicMode k heavy s) (harmonicMode k heavy s) (1:M) ∂angular)=(π:ℂ)^3:=by
  cases heavy
  · exact canonical_light_angular k
  · exact canonical_heavy_angular k
def kineticAngular(k:ℕ)(heavy:Bool)(L G10 kappa:ℝ)(α β:V4)(i:Fin 5):ℂ:=
  ∫s:S,((kappa*L^5/(16*π*G10):ℝ):ℂ)*
    pair (right (tens (harmonicMode k heavy s) α)) (right (tens (harmonicMode k heavy s) β)) (diracH10*GA i) ∂angular
theorem kineticAngular_reduction(k:ℕ)(heavy:Bool){L G10 G5:ℝ}(hL:0<L)(h10:0<G10)(h5:0<G5)(eh:EHZeroModeMatches L G10 G5)
    (kappa:ℝ)(α β:V4)(i:Fin 5):
    kineticAngular k heavy L G10 kappa α β i=((kappa/(16*π*G5):ℝ):ℂ)*pair α β (diracH*ga i):=by
  unfold kineticAngular
  simp_rw [actual_right_kinetic,mul_assoc]
  rw [integral_const_mul,integral_mul_const,harmonic_mode_norm]
  have E:π^3*L^5/(16*π*G10)=1/(16*π*G5):=by
    have H:=eh 1
    rw [reducedEH_density,mul_one] at H;exact H
  have F:((π:ℂ)^3)*(L:ℂ)^5/(16*(π:ℂ)*(G10:ℂ))=1/(16*(π:ℂ)*(G5:ℂ)):=by exact_mod_cast E
  push_cast
  calc _=(kappa:ℂ)*(((π:ℂ)^3)*(L:ℂ)^5/(16*(π:ℂ)*(G10:ℂ)))*pair α β (diracH*ga i):=by ring
       _=_:=by rw [F];ring
/-- Coordinate-independent canonical external unit-radius rescaling,
using the already proved actual spinor bilinear scaling. -/
theorem dimensionless_kineticAngular(k:ℕ)(heavy:Bool){L G10 G5:ℝ}(hL:0<L)(h10:0<G10)(h5:0<G5)(eh:EHZeroModeMatches L G10 G5)
    (kappa:ℝ)(α β:V4)(i:Fin 5):
    (L:ℂ)^5*kineticAngular k heavy L G10 kappa (((L^(-(1/2:ℝ)):ℝ):ℂ) • α) (((L^(-(1/2:ℝ))/L:ℝ):ℂ) • β) i=
    ((kappa*L^3/(16*π*G5):ℝ):ℂ)*pair α β (diracH*ga i):=by
  rw [kineticAngular_reduction k heavy hL h10 h5 eh,AdS5CFT4.Protected.Gravitino.unit_frame_pair hL]
  have E:L^5*L^(-2:ℝ)=L^3:=by rw [rpow_neg hL.le,Real.rpow_two];field_simp [hL.ne'] <;>ring
  have F:(L:ℂ)^5*((L^(-2:ℝ):ℝ):ℂ)=(L:ℂ)^3:=by exact_mod_cast E
  push_cast
  calc _=(kappa:ℂ)*((L:ℂ)^5*((L^(-2:ℝ):ℝ):ℂ))/(16*(π:ℂ)*(G5:ℂ))*pair α β (diracH*ga i):=by ring
       _=_:=by rw [F]
#print axioms actual_right_kinetic
#print axioms kineticAngular_reduction
#print axioms dimensionless_kineticAngular
end AdS5CFT4.Protected.Dilatino
