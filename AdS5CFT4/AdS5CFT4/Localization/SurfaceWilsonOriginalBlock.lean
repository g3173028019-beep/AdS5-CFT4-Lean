import AdS5CFT4.Localization.SurfaceWilsonHeatPhase

/-! The literal two-area Gaussian and the two holonomy-character
exponents of the Levi zero-flux sector, before completion of the
square. Reference arXiv:2406.08541 (4.94)--(4.96).
A,B here denote g²₂d A₁/4,g²₂d A₂/4. The common Weyl-vector
offset is first removed by a real translation, leaving the common
constant phase (cancelling against the vacuum).
-/
noncomputable section
open MeasureTheory Finset Matrix Real Complex
namespace AdS5CFT4.Localization.SurfaceWilson
open SphereYMHeat

def localFactor (A B α β d x : ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (-A*x^2-B*(x-d)^2+2*π*α*d) +
     Complex.ofReal (2*π*β*(2*x-d))*Complex.I)

def completedScalar (A B α β d : ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (-(A*B/(A+B))*d^2+2*π*α*d) +
    Complex.ofReal (2*π*β*((B-A)/(A+B))*d)*Complex.I)

theorem scalar_square {A B : ℝ} (H : A+B≠0) (α β d x : ℝ) :
    localFactor A B α β d (x+(B/(A+B))*d)=
      completedScalar A B α β d * (Real.exp (-(A+B)*x^2):ℂ) * phaseAtom (4*π*β) x := by
  unfold localFactor completedScalar phaseAtom
  rw [Complex.ofReal_exp,←Complex.exp_add,←Complex.exp_add]
  congr 1
  push_cast
  have H' : ((A:ℂ)+(B:ℂ))≠0 := by exact_mod_cast H
  field_simp [H'] <;> ring

def originalWeight {N : ℕ} (A B α β : ℝ) (d x : cartan N) : ℂ :=
  ((Matrix.vandermonde x).det:ℂ) *
    ((Matrix.vandermonde (fun i ↦ x i-d i)).det:ℂ) *
      ∏ i,localFactor A B α β (d i) (x i)

def originalBlock {N : ℕ} (A B α β : ℝ) (d : cartan N) : ℂ :=
  ∫ x,originalWeight A B α β d x

theorem phase_product {N : ℕ} (w : ℝ) (x : cartan N) :
    (∏i,phaseAtom w (x i))=heatPhase w x := by
  unfold phaseAtom heatPhase
  rw [←Complex.exp_sum]
  congr 1
  simp only [ofReal_mul,ofReal_sum,Finset.sum_mul,Finset.mul_sum]

theorem completed_pointwise {N : ℕ} {A B : ℝ} (H : A+B≠0) (α β : ℝ) (d x : cartan N) :
    originalWeight A B α β d (x+(B/(A+B)) • d) =
      (∏i,completedScalar A B α β (d i)) *
       (heatPhase (4*π*β) x *
         (heatKernel (A+B) ((B/(A+B)) • d) ((-A/(A+B)) • d) x:ℂ)) := by
  unfold originalWeight heatKernel
  rw [show x+(B/(A+B)) • d = (fun i ↦x i+(B/(A+B))*d i) by rfl]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have K (i : Fin N) : x i+B/(A+B)*d i-d i=x i+(-A/(A+B))*d i := by field_simp [H];ring
  simp_rw [K,scalar_square H,Finset.prod_mul_distrib,phase_product,ofReal_mul,ofReal_prod]
  ring

theorem originalBlock_read {N : ℕ} (hN : 0<N) {A B : ℝ} (H : 0<A+B)
    (α β : ℝ) (d : cartan N) :
    originalBlock A B α β d =
      (∏i,completedScalar A B α β (d i)) *
      (Complex.exp (Complex.ofReal (-((4*π*β)^2)*N/(4*(A+B)))) *
          (zeroIntegral (A+B) ((B/(A+B)) • d) ((-A/(A+B)) • d):ℂ)) := by
  rw [originalBlock,←integral_add_right_eq_self (μ:=volume) (originalWeight A B α β d) ((B/(A+B)) • d)]
  simp_rw [completed_pointwise H.ne',integral_const_mul]
  change _=(∏i,completedScalar A B α β (d i))*_
  rw [←phasedHeat,heat_phase_read hN H]

theorem originalWeight_i {N : ℕ} {A B : ℝ} (H : 0<A+B) (α β : ℝ) (d : cartan N) :
    Integrable (originalWeight A B α β d) := by
  let t:cartan N := (B/(A+B)) • d
  have T : Integrable (fun x ↦ originalWeight A B α β d (x+t)) := by
    apply ((phasedHeat_i H (4*π*β) ((B/(A+B)) • d) ((-A/(A+B)) • d)).const_mul
      (∏i,completedScalar A B α β (d i))).congr
    exact Filter.Eventually.of_forall (fun x ↦ (completed_pointwise H.ne' α β d x).symm)
  exact (measurePreserving_add_right (volume:Measure (cartan N)) t).integrable_comp_emb
    (MeasurableEquiv.addRight t).measurableEmbedding |>.mp T

@[simp] theorem completed_zero (A B α β : ℝ) : completedScalar A B α β 0=1 := by simp [completedScalar]

theorem completed_mark {N : ℕ} (A B α β : ℝ) (j : Fin N) :
    (∏i,completedScalar A B α β (singleSource j 1 i))=completedScalar A B α β 1 := by
  rw [prod_eq_single j]
  · simp [singleSource]
  · intro i _ hi;simp [singleSource,hi]
  · simp

#print axioms scalar_square
#print axioms originalBlock_read
#print axioms originalWeight_i
end AdS5CFT4.Localization.SurfaceWilson
