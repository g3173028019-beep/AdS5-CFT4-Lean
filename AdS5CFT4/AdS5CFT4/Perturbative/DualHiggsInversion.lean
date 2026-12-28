import AdS5CFT4.Perturbative.DualEuclideanBoxL1
import Mathlib

/-! Actual Higgs-regulator augmented region coordinates, source
0908.0684 Eq.(20)–(28). Four physical Euclidean loop coordinates and
one external real mass coordinate. Work on the regular Euclidean
branch, not a real null Lorentzian polygon. The mass-transformed
integral maps between distinct choices of Coulomb moduli. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Dual.Higgs
open Real Set MeasureTheory EuclideanGeometry Filter Finset
open scoped Topology RealInnerProductSpace
abbrev E4:=Box.E4
abbrev Region:=E4×ℝ
abbrev Quad:=Fin 4→Region
def radius(a:Region):ℝ:=‖a.1‖^2+a.2^2
def gap(a b:Region):ℝ:=‖a.1-b.1‖^2+(a.2-b.2)^2
def inv5(a:Region):Region:=((radius a)⁻¹•a.1,a.2/radius a)
def loop(x:E4):Region:=(x,0)

theorem radius_pos(a:Region)(M:a.2≠0):0<radius a:=by unfold radius;positivity
theorem radius_loop(x:E4):radius (loop x)=‖x‖^2:=by simp [radius,loop]
theorem radius_loop_pos {x:E4}(X:x≠0):0<radius (loop x):=by rw [radius_loop];positivity

theorem gap_inversion(a b:Region)(A:0<radius a)(B:0<radius b):
    gap (inv5 a) (inv5 b)=gap a b/(radius a*radius b):=by
  have DA:radius a≠0:=A.ne'
  have DB:radius b≠0:=B.ne'
  unfold gap inv5
  simp only [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr A.le),
    abs_of_nonneg (inv_nonneg.mpr B.le),real_inner_smul_left,real_inner_smul_right,mul_pow]
  field_simp [DA,DB]
  unfold radius
  ring

theorem loop_inv(x:E4):loop (Box.inv x)=inv5 (loop x):=by
  unfold Box.inv inv5 loop radius EuclideanGeometry.inversion
  simp [dist_zero_right,div_pow]

def crossMass(a b:Region):ℝ:=a.2*b.2/gap a b
theorem cross_mass_invariant(a b:Region)(A:0<radius a)(B:0<radius b)
    (D:gap a b≠0):crossMass (inv5 a) (inv5 b)=crossMass a b:=by
  unfold crossMass
  rw [gap_inversion a b A B]
  unfold inv5
  field_simp [A.ne',B.ne',D]

def prop(a:Region)(x:E4):ℝ:=(gap (loop x) a)⁻¹
def kernel(q:Quad)(x:E4):ℝ:=∏i:Fin 4,prop (q i) x
def numerator(q:Quad):ℝ:=gap (q 0) (q 2)*gap (q 1) (q 3)
def density(q:Quad)(x:E4):ℝ:=numerator q*kernel q x
def value(q:Quad):ℝ:=∫x:E4,density q x

theorem prop_positive_mass(a:Region)(x:E4)(P:a.2≠0):0<prop a x:=by
  unfold prop gap loop
  positivity

theorem prop_inv5(a:Region)(x:E4)(X:x≠0)(A:0<radius a):
    prop (inv5 a) (Box.inv x)=‖x‖^2*radius a*prop a x:=by
  unfold prop
  rw [loop_inv,gap_inversion _ _ (radius_loop_pos X) A,inv_div,radius_loop]
  ring

theorem integrand_weight(q:Quad)(Q:∀i,0<radius (q i))(x:E4)(X:x≠0):
    density (inv5 ∘ q) (Box.inv x)=‖x‖^8*density q x:=by
  unfold density numerator kernel
  simp only [Function.comp_apply,prop_inv5 _ _ X (Q _),gap_inversion _ _ (Q _) (Q _),Fin.prod_univ_four]
  field_simp [(Q 0).ne',(Q 1).ne',(Q 2).ne',(Q 3).ne'] <;>ring

theorem actual_higgs_box_invariance(q:Quad)(Q:∀i,0<radius (q i)):
    value (inv5 ∘ q)=value q:=by
  let F:=density (inv5 ∘ q)
  have H:=integral_image_eq_integral_abs_det_fderiv_smul volume (s:=Box.punctured) (f:=Box.inv)
      (f':=fun x=>fderiv ℝ Box.inv x) (measurableSet_singleton (0:E4)).compl
      (fun x X=>(hasFDerivAt_inversion (c:=(0:E4)) (R:=1) (x:=x) X).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
      ((inversion_injective (0:E4) one_ne_zero).injOn) F
  rw [Box.inv_image] at H
  have E:(∫x in Box.punctured,|(fderiv ℝ Box.inv x).det|•F (Box.inv x))=
      ∫x in Box.punctured,density q x:=by
    apply setIntegral_congr_fun (measurableSet_singleton (0:E4)).compl
    intro x X
    change |(fderiv ℝ Box.inv x).det|•F (Box.inv x)=density q x
    rw [Box.inv_jacobian X,smul_eq_mul,dist_zero_right]
    unfold F
    rw [integrand_weight q Q x X,←mul_assoc,one_div,
      inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr X)),one_mul]
  rw [E] at H
  unfold value
  simpa only [F,setIntegral_congr_set Box.punctured_full,setIntegral_univ] using H

#print axioms gap_inversion
#print axioms cross_mass_invariant
#print axioms actual_higgs_box_invariance
end AdS5CFT4.Perturbative.Dual.Higgs
