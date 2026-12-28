import AdS5CFT4.Localization.DGWSelect
import AdS5CFT4.Localization.DGWHeat
import AdS5CFT4.Localization.DGWIntegrationByParts
import AdS5CFT4.Localization.IIBR4Saddle
/-! # End-to-end selected nonperturbative SU(2) modular test
Left: actual axion average of the independently supplied entire signed
two-dimensional DGW lattice observable. Right: a true k=1 normalized
one-box massive Nekrasov residue after its mass and coupling derivatives.
The equality below holds at every positive gauge coupling, not just one
instanton action or a finite list of weak-coupling coefficients.
It does not identify all instanton sectors or the full partition function. -/
open Real MeasureTheory Set Filter
noncomputable section
namespace AdS5CFT4.Localization.DGWMatched
open DGWRadial DGWLattice DGWHeat DGWSelect IIBR4Saddle InstantonMode

theorem transformed_kernel (r : ℝ) : diff r*(B₂ (p r)/sqrt (p r))=rational r := by
  have ap := apos r
  have rp := rpos r
  have pp : 0<p r := sq_pos_of_pos ap
  have v : sqrt (p r)=a r := sqrt_sq ap.le
  have R : rad r=a r+1/a r := by rw [ainv];unfold a;ring
  have dd : diff r=2*p r/rad r := by unfold diff p a;field_simp [rp.ne'];linear_combination -(rsq r)
  have jac : diff r/sqrt (p r)=2*p r/(p r+1) := by rw [dd,v,R];unfold p;field_simp [ap.ne',(by positivity : a r^2+1≠0), (by positivity : a r+1/a r≠0)] <;>ring
  have x : r^2=p r+1/p r-2 := by linarith only [p_cost r]
  rw [show diff r*(B₂ (p r)/sqrt (p r))=diff r/sqrt (p r)*B₂ (p r) by ring,jac]
  unfold B₂ rational D;rw [x]
  have e : p r+1/p r-2+4=(p r+1)^2/p r := by field_simp [pp.ne'];ring
  rw [e];field_simp [pp.ne',(by positivity : p r+1≠0),(by positivity : 1+p r≠0)] <;>ring

theorem change_of_variable (Y : ℝ) : schwinger Y=exp (-2*Y)*∫r : ℝ,e Y r*rational r := by
  let f (t : ℝ) := B₂ t/sqrt t*exp (-Y*(t+1/t))
  have J := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ (fun t _ ↦(dp t).hasDerivWithinAt)
    (show InjOn p univ from (fun x _ t _ eq ↦(inv_p x).symm.trans ((congrArg (fun z : ℝ ↦sqrt z-1/sqrt z) eq).trans (inv_p t)))) f
  rw [imageP,setIntegral_univ] at J
  have T (r : ℝ) : |diff r| • f (p r)= exp (-2*Y)*(e Y r*rational r) := by
    rw [abs_of_pos (diff_pos _),smul_eq_mul];unfold f e;rw [p_cost,
      show -Y*(r^2+2)= -2*Y+(-Y*r^2) by ring,exp_add]
    linear_combination exp (-2*Y)*exp (-Y*r^2)*transformed_kernel r
  simp_rw [T] at J;rw [integral_const_mul] at J;exact J

theorem first {y : ℝ} (hy : 0<y) : mode y hy=exp (-2*(π*y))*A (π*y) := by
  rw [extract hy,unfold_one hy,transformed hy,change_of_variable,DGWIntegrationByParts.rational_mode (mul_pos pi_pos hy)]
  rw [pref,sqrt_mul pi_pos.le];field_simp [(sqrt_pos.2 pi_pos).ne'] <;>ring

theorem even_theta {y : ℝ} (hy : 0<y) (x : ℝ) : theta (IIBR4Lattice.point (1-x) y hy)=theta (IIBR4Lattice.point x y hy) := by
  rw [DGWRows.split (1-x) y hy,DGWRows.split x y hy];congr 2;apply tsum_congr;intro c
  rw [show 1-x=(-x)+1 by ring,DGWRows.one y c];unfold DGWRows.line DGWRows.periodize
  nth_rw 1 [←tsum_comp_neg];apply tsum_congr;intro d;unfold DGWRows.w;push_cast;rw [mul_neg,←neg_add,neg_sq]

theorem sine_zero {y : ℝ} (hy : 0<y) : (∫x in (0:ℝ)..1,sin (2*π*x)*theta (IIBR4Lattice.point x y hy))=0 := by
  let f := fun x : ℝ ↦sin (2*π*x)*theta (IIBR4Lattice.point x y hy)
  have R := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) f 1
  have H (x : ℝ) : f (1-x)= -f x := by unfold f;rw [even_theta hy,show 2*π*(1-x)=2*π-2*π*x by ring,sin_two_pi_sub];ring
  simp_rw [H] at R;rw [intervalIntegral.integral_neg,sub_self,sub_zero] at R;change (∫x in (0:ℝ)..1,f x)=0;linarith

/-- Includes the original normalized localized mass and coupling derivatives
with the independently obtained Fourier mode, at the full axion angle. -/
theorem original {y : ℝ} (hy : 0<y) (θ : ℝ) :
    (π*y)^2/4*(deriv (deriv (fun t ↦InstantonExact.original t θ)) (π*y)+
      4*deriv (deriv (InstantonExact.original (π*y))) θ) = cos θ*mode y hy := by
  have pos := mul_pos pi_pos hy
  rw [InstantonExact.original_mode pos,first hy,InstantonExact.amplitude pos];ring

#print axioms first
#print axioms original
#print axioms sine_zero
end AdS5CFT4.Localization.DGWMatched
