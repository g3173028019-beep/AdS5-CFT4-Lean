import AdS5CFT4.Localization.BubbleResolution
import AdS5CFT4.Localization.MagneticPositivity
/-! # The first resolved non-minuscule insertion is not a bare charge-2 orbit
For two coincident minimal rank-one defects the resolved transverse
ADHM ⊂ T*P¹ calculation contributes two zero weights. Count the poles of
the same Cartan integral; they cannot be simulated by squaring its mean.
The normalized triplet instead subtracts one identity in the representation
ring. No all-charge or generic-mass monopole factor is presumed. -/
open Real MeasureTheory Finset Matrix
open scoped BigOperators UpperHalfPlane
noncomputable section
namespace AdS5CFT4.Localization.BubbleCircle
open BubbleResolution MagneticUnshifted MagneticMehta MagneticCircle InstantonRadial

def high (r : ℝ) : cartan 2 := ![r,-r]
def U (t : ℝ) := ∫x : cartan 2,weylWeight x*exp (t*gap x) ∂gaussianCartan 2
def root (s : ℝ) (x : cartan 2) : ℂ := (exp (s*gap x):ℂ)
def bubble (s : ℝ) := ∫x : cartan 2,weylWeight x*(index (root s x) 1 1).re ∂gaussianCartan 2
def fused (τ : ℍ) := (raw (high 1) (MinusculeMagnet.z τ)+raw (high (-1)) (MinusculeMagnet.z τ)
    +bubble (sqrt (π/τ.im)))/(4*partition 2)

theorem charged (r t : ℝ) (x : cartan 2) : sourceWeight (fun i ↦t*high r i) x=weylWeight x*exp ((t*r)*gap x) := by
  simp only [sourceWeight,Fin.prod_univ_two,high,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,←exp_add,gap];congr 2;ring
theorem orbit (r : ℝ) (u : ℂ) : raw (high r) u=U (‖u‖*r) := by
  rw [complete,measured];unfold sourceIntegral U;simp_rw [charged]
theorem U_i (t : ℝ) : Integrable (fun x : cartan 2 ↦weylWeight x*exp (t*gap x)) (gaussianCartan 2) := by
  have I := integrable_sourceWeight (fun i ↦t*high 1 i)
  apply I.congr;filter_upwards with x;simpa using charged 1 t x

theorem vacuum_i : Integrable (fun x : cartan 2 ↦weylWeight x) (gaussianCartan 2) := by simpa using U_i 0
theorem vacuum_eq : (∫x : cartan 2,weylWeight x ∂gaussianCartan 2)=partition 2 := by simp [partition,sourceIntegral,sourceWeight]

theorem bubble_measured {s : ℝ} (hs : 0<s) : bubble s=2*partition 2 := by
  rw [←vacuum_eq,←integral_const_mul];unfold bubble;apply integral_congr_ae;filter_upwards with x
  by_cases C : gap x=0
  · simp [det2,C]
  · have r0 : root s x≠0 := by unfold root;exact_mod_cast (exp_pos (s*gap x)).ne'
    have r1 : root s x≠1 := by
      have V : exp (s*gap x)≠1 := by rw [Ne,Real.exp_eq_one_iff];exact mul_ne_zero hs.ne' C
      unfold root;exact_mod_cast V
    rw [massless _ _ r0 r1 (Ne.symm r1) (by simpa using r1)]
    norm_num;ring

def char (t : ℝ) (x : cartan 2) := exp (t*traceFree x 0)+exp (t*traceFree x 1)
theorem trace0 (x : cartan 2) : 2*traceFree x 0=gap x := by simp [traceFree,gap,Fin.sum_univ_two];ring
theorem trace1 (x : cartan 2) : 2*traceFree x 1= -gap x := by simp [traceFree,gap,Fin.sum_univ_two];ring
theorem weights (t : ℝ) (x : cartan 2) : char t x^2=exp (t*gap x)+exp (-t*gap x)+2 := by
  have A : exp (t*traceFree x 0)^2=exp (t*gap x) := by rw [pow_two,←exp_add,←trace0];congr 1;ring
  have B : exp (t*traceFree x 1)^2=exp (-t*gap x) := by rw [pow_two,←exp_add];congr 1;linear_combination t*trace1 x
  have C : exp (t*traceFree x 0)*exp (t*traceFree x 1)=1 := by rw [←exp_add,←mul_add,show traceFree x 0+traceFree x 1=0 by linarith only [trace0 x,trace1 x],mul_zero,exp_zero]
  unfold char;rw [add_sq,A,B,show 2*exp (t*traceFree x 0)*exp (t*traceFree x 1)=2 by rw [mul_assoc,C,mul_one]];ring

def electricSquare (t : ℝ) := (∫x : cartan 2,weylWeight x*char t x^2 ∂gaussianCartan 2)/(4*partition 2)
theorem electric_square (t : ℝ) :
    electricSquare t=(U t+U (-t)+2*partition 2)/(4*partition 2) := by
  unfold electricSquare
  have P (x : cartan 2) : weylWeight x*char t x^2=(weylWeight x*exp (t*gap x)+weylWeight x*exp (-t*gap x))+2*weylWeight x := by rw [weights];ring
  have I : Integrable (fun x : cartan 2 ↦weylWeight x*exp (t*gap x)+weylWeight x*exp (-t*gap x)) (gaussianCartan 2) := (U_i t).add (U_i (-t))
  simp_rw [P];rw [integral_add I (vacuum_i.const_mul (2:ℝ)),integral_add (U_i t) (U_i (-t)),integral_const_mul,vacuum_eq];rfl

theorem screened_electric (τ : ℍ) : fused τ=electricSquare (sqrt (π/(ModularGroup.S • τ).im)) := by
  have P : sqrt (π/(ModularGroup.S • τ).im)=‖MinusculeMagnet.z τ‖ := by rw [DyonicCircle.S_parameter,←MinusculeMagnet.phase_norm,sqrt_sq (norm_nonneg _)]
  rw [P,fused,orbit,orbit,bubble_measured (by positivity),electric_square];simp

#print axioms bubble_measured
#print axioms screened_electric
end AdS5CFT4.Localization.BubbleCircle
