import AdS5CFT4.Perturbative.DualHiggsInversion

/-! Selected Euclidean Wick--Cutkosky massive Bethe--Salpeter integral
operator, arXiv:1408.0296v2 Eq.(3)--(4). Actual Euclidean loop momenta,
external augmented (y,m) and two massive propagators. The physical
choice of the ladder equation (and a real Wick-rotated common prefactor)
is an input, not the full planar scattering theory. Inversion transports
the unknown wavefunction itself, the L1 domain of every kernel row,
and its genuine weighted L2 norm, retaining the coupling/eigenvalue. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombWickCutkosky
open Real Set Filter MeasureTheory EuclideanGeometry
open AdS5CFT4.Perturbative.Dual
open Higgs
open scoped Topology

/-- Four-dimensional wave conformal weight. Values at the deleted
center are immaterial to measured integrals. -/
def transport (ψ:E4→ℝ)(q:E4):ℝ:=(‖q‖^2)⁻¹*ψ (Box.inv q)

theorem inv_twice (q:E4):Box.inv (Box.inv q)=q:=inversion_involutive 0 one_ne_zero q

theorem actual_wave_at_inv (ψ:E4→ℝ)(q:E4):transport ψ (Box.inv q)=‖q‖^2*ψ q:=by
 have H:‖Box.inv q‖=‖q‖⁻¹:=by
   simpa only [Box.inv,dist_zero_right,one_pow,one_div] using
     (dist_inversion_center (0:E4) q (1:ℝ))
 unfold transport
 rw [H,inv_pow,inv_inv,inv_twice]

theorem actual_wave_involution (ψ:E4→ℝ){q:E4}(Q:q≠0):
 transport (transport ψ) q=ψ q:=by
 change (‖q‖^2)⁻¹*transport ψ (Box.inv q)=ψ q
 rw [actual_wave_at_inv,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr Q)),one_mul]

/-- Literal massless exchanged scalar between two loop momenta,
plus two massive constituent propagators from the old actual gap. -/
def density (a b:Region)(ψ:E4→ℝ)(p q:E4):ℝ:=
 a.2*b.2*prop a q*prop b q*prop (loop p) q*ψ q

def ladder (lam:ℝ)(a b:Region)(ψ:E4→ℝ)(p:E4):ℝ:=
 (4*lam/(2*π)^4)*(∫ q:E4,density a b ψ p q)

theorem actual_kernel_weight {a b:Region}(A:0<a.2)(B:0<b.2)(ψ:E4→ℝ)
 {p q:E4}(P:p≠0)(Q:q≠0):
 density (inv5 a) (inv5 b) (transport ψ) (Box.inv p) (Box.inv q)=
   ‖q‖^8*(‖p‖^2*density a b ψ p q):=by
 have Ra:=radius_pos a A.ne';have Rb:=radius_pos b B.ne'
 unfold density
 rw [loop_inv p,prop_inv5 a q Q Ra,prop_inv5 b q Q Rb,
   prop_inv5 (loop p) q Q (radius_loop_pos P),radius_loop,actual_wave_at_inv]
 change (a.2/radius a)*(b.2/radius b)*(‖q‖^2*radius a*prop a q)*
   (‖q‖^2*radius b*prop b q)*(‖q‖^2*‖p‖^2*prop (loop p) q)*(‖q‖^2*ψ q)=_
 field_simp [Ra.ne',Rb.ne'] <;> ring

/-- Not a formal coordinate substitution: exact Haar Jacobian on
punctured R⁴ and true L¹ equivalence, inherited from the checked box. -/
theorem actual_measure (f g:E4→ℝ)
 (W:∀q:E4,q≠0→f (Box.inv q)=‖q‖^8*g q):
 (∫q:E4,f q)=(∫q:E4,g q) ∧ (Integrable f↔Integrable g):=by
 have M:MeasurableSet Box.punctured:=(measurableSet_singleton (0:E4)).compl
 have D (q:E4)(Q:q∈Box.punctured):HasFDerivWithinAt Box.inv (fderiv ℝ Box.inv q) Box.punctured q:=
   (hasFDerivAt_inversion (c:=(0:E4)) (R:=1) (x:=q) Q).differentiableAt.hasFDerivAt.hasFDerivWithinAt
 have J:InjOn Box.inv Box.punctured:=(inversion_injective (0:E4) one_ne_zero).injOn
 have E(q:E4)(Q:q∈Box.punctured):|(fderiv ℝ Box.inv q).det|•f (Box.inv q)=g q:=by
   rw [Box.inv_jacobian Q,smul_eq_mul,dist_zero_right,W q Q,←mul_assoc,one_div,
     inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr Q)),one_mul]
 constructor
 · have H:=integral_image_eq_integral_abs_det_fderiv_smul volume M D J f
   rw [Box.inv_image,setIntegral_congr_fun M E] at H
   simpa only [setIntegral_congr_set Box.punctured_full,setIntegral_univ] using H
 · have H:=integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume M D J f
   rw [Box.inv_image] at H
   have K:=H.trans (integrableOn_congr_fun E M)
   simpa only [integrableOn_congr_set_ae Box.punctured_full,integrableOn_univ] using K

theorem actual_operator_covariance {a b:Region}(A:0<a.2)(B:0<b.2)(ψ:E4→ℝ)
 (lam:ℝ){p:E4}(P:p≠0):
 ladder lam (inv5 a) (inv5 b) (transport ψ) (Box.inv p)=‖p‖^2*ladder lam a b ψ p ∧
 (Integrable (density (inv5 a) (inv5 b) (transport ψ) (Box.inv p))↔Integrable (density a b ψ p)):=by
 have H:=actual_measure (density (inv5 a) (inv5 b) (transport ψ) (Box.inv p))
   (fun q=>‖p‖^2*density a b ψ p q) (fun q Q=>actual_kernel_weight A B ψ P Q)
 constructor
 · unfold ladder
   rw [H.1,integral_const_mul]
   ring
 · have U:=integrable_const_mul_iff (μ:=volume) (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr P)))
     (density a b ψ p)
   exact H.2.trans U

/-- Positive mass-weighted symmetrizing Hilbert form; the two mass factors
make the wavefunction transformation exactly isometric, not merely
homogeneous up to a state-independent constant. -/
def normDensity (a b:Region)(ψ:E4→ℝ)(q:E4):ℝ:=
 a.2*b.2*prop a q*prop b q*(ψ q)^2

def normSq (a b:Region)(ψ:E4→ℝ):ℝ:=∫q:E4,normDensity a b ψ q

theorem actual_norm_weight {a b:Region}(A:0<a.2)(B:0<b.2)(ψ:E4→ℝ){q:E4}(Q:q≠0):
 normDensity (inv5 a) (inv5 b) (transport ψ) (Box.inv q)=‖q‖^8*normDensity a b ψ q:=by
 have Ra:=radius_pos a A.ne';have Rb:=radius_pos b B.ne'
 unfold normDensity
 rw [prop_inv5 a q Q Ra,prop_inv5 b q Q Rb,actual_wave_at_inv]
 change (a.2/radius a)*(b.2/radius b)*(‖q‖^2*radius a*prop a q)*
   (‖q‖^2*radius b*prop b q)*(‖q‖^2*ψ q)^2=_
 field_simp [Ra.ne',Rb.ne'] <;> ring

theorem actual_weighted_norm {a b:Region}(A:0<a.2)(B:0<b.2)(ψ:E4→ℝ):
 normSq (inv5 a) (inv5 b) (transport ψ)=normSq a b ψ ∧
 (Integrable (normDensity (inv5 a) (inv5 b) (transport ψ))↔Integrable (normDensity a b ψ)):=
 actual_measure _ _ (fun q Q=>actual_norm_weight A B ψ Q)

/-- Exact transport of a solution at the same eigenvalue and coupling.
Only the Euclidean ladder equation is imposed. No existence of a
normalizable state nor physical timelike analytic continuation inferred. -/
theorem actual_solution_transport {a b:Region}(A:0<a.2)(B:0<b.2)(ψ:E4→ℝ)
 (lam e:ℝ)(S:∀p:E4,p≠0→Integrable (density a b ψ p) ∧ ladder lam a b ψ p=e*ψ p)
 {p:E4}(P:p≠0):
 Integrable (density (inv5 a) (inv5 b) (transport ψ) (Box.inv p)) ∧
 ladder lam (inv5 a) (inv5 b) (transport ψ) (Box.inv p)=e*transport ψ (Box.inv p):=by
 have H:=actual_operator_covariance A B ψ lam P
 refine ⟨H.2.mpr (S p P).1,?_⟩
 rw [H.1,(S p P).2,actual_wave_at_inv];ring

#print axioms actual_wave_involution
#print axioms actual_kernel_weight
#print axioms actual_measure
#print axioms actual_operator_covariance
#print axioms actual_weighted_norm
#print axioms actual_solution_transport
end AdS5CFT4.Moduli.CoulombWickCutkosky
