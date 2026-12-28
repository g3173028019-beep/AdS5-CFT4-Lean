import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-! # The true regular off-shell Euclidean four-dimensional box.
Four arbitrary distinct external dual positions, not null boundary
positions. The normalized position-space integrand is the product of
the four literal inverse squared distances times the two diagonal
squared distances. Under true Euclidean inversion its change of measure
cancels exactly. Integrability is supplied separately; no IR-divergent
Lorentzian on-shell conclusion is obtained from this domain. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Dual.Box
open Real Set MeasureTheory EuclideanGeometry Filter
open scoped Topology
abbrev E4:=EuclideanSpace ℝ (Fin 4)
abbrev Quad:=Fin 4→E4
def inv (x:E4):E4:=EuclideanGeometry.inversion 0 1 x
def propagator (a x:E4):ℝ:=(dist x a^2)⁻¹
def kernel (q:Quad) (x:E4):ℝ:=∏ i:Fin 4,propagator (q i) x
def normFactor (q:Quad):ℝ:=dist (q 0) (q 2)^2*dist (q 1) (q 3)^2
def density (q:Quad) (x:E4):ℝ:=normFactor q*kernel q x
def box (q:Quad):ℝ:=∫x,density q x
theorem dist_inv {x y:E4} (X:x≠0) (Y:y≠0):
    dist (inv x) (inv y)=dist x y/(dist x 0*dist y 0):=by
  unfold inv
  rw [dist_inversion_inversion X Y]
  ring
theorem prop_inv {x y:E4} (X:x≠0) (Y:y≠0):
    propagator (inv y) (inv x)=dist x 0^2*dist y 0^2*propagator y x:=by
  unfold propagator
  rw [dist_inv X Y,div_pow,mul_pow,inv_div]
  ring
theorem normalized_inv (q:Quad) (Q:∀i,q i≠0) {x:E4} (X:x≠0):
    density (inv ∘ q) (inv x)=dist x 0^8*density q x:=by
  have N (i:Fin 4):dist (q i) 0≠0:=(dist_pos.mpr (Q i)).ne'
  have A:dist x 0≠0:=(dist_pos.mpr X).ne'
  unfold density normFactor kernel
  simp only [Function.comp_apply,prop_inv X (Q _),dist_inv (Q 0) (Q 2),dist_inv (Q 1) (Q 3),Fin.prod_univ_four]
  have C (i j:Fin 4):(dist (q i) (q j)/(dist (q i) 0*dist (q j) 0))^2*
      (dist (q i) 0^2*dist (q j) 0^2)=dist (q i) (q j)^2:=by
    rw [div_pow,mul_pow,div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (N i)) (pow_ne_zero _ (N j)))]
  calc
    _=(dist (q 0) (q 2)/(dist (q 0) 0*dist (q 2) 0))^2*(dist (q 0) 0^2*dist (q 2) 0^2)*
       ((dist (q 1) (q 3)/(dist (q 1) 0*dist (q 3) 0))^2*(dist (q 1) 0^2*dist (q 3) 0^2))*
       dist x 0^8*(propagator (q 0) x*propagator (q 1) x*propagator (q 2) x*propagator (q 3) x):=by ring
    _=_:=by rw [C 0 2,C 1 3];ring
def punctured:Set E4:={0}ᶜ
theorem inv_image:inv '' punctured=punctured:=by
  ext x
  constructor
  · rintro ⟨y,Y,rfl⟩
    exact fun E=>Y ((inversion_eq_center one_ne_zero).mp E)
  · intro Y
    refine ⟨inv x,?_,?_⟩
    · exact fun E=>Y ((inversion_eq_center one_ne_zero).mp E)
    · exact inversion_involutive 0 one_ne_zero x
theorem inv_jacobian {x:E4} (X:x≠0):
    |(fderiv ℝ inv x).det|=1/dist x 0^8:=by
  change |(fderiv ℝ (EuclideanGeometry.inversion (0:E4) 1) x).det|=1/dist x 0^8
  rw [fderiv_inversion]
  let U:Submodule ℝ E4:=(ℝ ∙ (x-0))ᗮ
  change |LinearMap.det (((1:ℝ)/dist x 0)^2 • U.reflection.toLinearMap)|=_
  have R:Module.finrank ℝ E4=4:=by simp [E4]
  simp only [LinearMap.det_smul,U.det_reflection,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,R,←pow_mul,one_div,inv_pow]
  exact abs_of_nonneg (by positivity)
theorem punctured_full:punctured=ᵐ[volume] (univ:Set E4):=by
  rw [ae_eq_univ]
  simp [punctured]
theorem actual_box_inversion (q:Quad) (Q:∀i,q i≠0):
    box (inv ∘ q)=box q:=by
  let F:=density (inv ∘ q)
  have H:=integral_image_eq_integral_abs_det_fderiv_smul volume (s:=punctured) (f:=inv)
      (f':=fun x=>fderiv ℝ inv x) (by exact (measurableSet_singleton (0:E4)).compl)
      (fun x X=>(hasFDerivAt_inversion (c:=(0:E4)) (R:=1) (x:=x) X).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
      ((inversion_injective (0:E4) one_ne_zero).injOn) F
  rw [inv_image] at H
  have E:(∫ x in punctured,|(fderiv ℝ inv x).det|•F (inv x))=
      ∫ x in punctured,density q x:=by
    apply setIntegral_congr_fun (measurableSet_singleton (0:E4)).compl
    intro x X
    change |(fderiv ℝ inv x).det|•F (inv x)=density q x
    rw [inv_jacobian X,smul_eq_mul]
    unfold F
    rw [normalized_inv q Q X]
    rw [←mul_assoc,one_div,inv_mul_cancel₀ (pow_ne_zero _ (dist_pos.mpr X).ne'),one_mul]
  rw [E] at H
  unfold box
  simpa only [F, setIntegral_congr_set punctured_full,setIntegral_univ] using H
end AdS5CFT4.Perturbative.Dual.Box
#print axioms AdS5CFT4.Perturbative.Dual.Box.actual_box_inversion
