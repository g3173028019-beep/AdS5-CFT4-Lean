import AdS5CFT4.Localization.SurfaceWilsonLeviMeasure
import AdS5CFT4.Localization.AnnularCenterGaussian
import AdS5CFT4.Localization.SphereComplexGaussian

/-! The center Fourier phase in the Levi-block surface integral is
not removed by an unjustified complex translation of the real contour.
For any two independent translated Vandermondes it cancels by the actual
Gaussian center independence, including finite rank and collisions.
-/
noncomputable section
open MeasureTheory Finset Matrix Real Complex ProbabilityTheory
namespace AdS5CFT4.Localization.SurfaceWilson
open SphereYMHeat AnnularCenter

def phaseAtom (w z : ℝ) : ℂ := Complex.exp (Complex.ofReal (w*z)*Complex.I)
def phasedUnit {N : ℕ} (w : ℝ) (r s : cartan N) : ℂ :=
  ∫x, phaseAtom (w*Real.sqrt (N:ℝ)) (center x) * (unitWeight r s x:ℂ) ∂gaussianCartan N

theorem unit_centered {N : ℕ} (r s x : cartan N) :
    unitWeight r s (traceFree x)=unitWeight r s x := by
  unfold unitWeight
  have F (r : cartan N) : (fun i ↦ traceFree x i+r i) =
      fun i ↦ (x i+r i)-(∑j,x j)/N := by
    funext i;unfold traceFree;ring
  rw [F,F,det_vandermonde_sub,det_vandermonde_sub]

theorem phaseAtom_norm (w z : ℝ) : ‖phaseAtom w z‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem unitWeight_meas {N : ℕ} (r s : cartan N) :
    Measurable (unitWeight r s) := by
  unfold unitWeight
  simp_rw [Matrix.det_vandermonde]
  fun_prop

theorem centerPhase_i {N : ℕ} (w : ℝ) (r s : cartan N) :
    Integrable (fun x ↦ phaseAtom (w*Real.sqrt (N:ℝ)) (center x) * (unitWeight r s x:ℂ))
      (gaussianCartan N) := by
  apply ((unit_integrable r s).ofReal.bdd_mul (c:=1)
      (f:=fun x:cartan N ↦ phaseAtom (w*Real.sqrt (N:ℝ)) (center x))
      (by apply Measurable.aestronglyMeasurable;unfold phaseAtom center DGWGapGaussian.lin;fun_prop)
      (Filter.Eventually.of_forall (fun x ↦ le_of_eq (phaseAtom_norm _ _)))).congr
  exact Filter.Eventually.of_forall (fun _ ↦ rfl)

theorem phase_atom_integral (w : ℝ) :
    (∫ z,phaseAtom w z ∂stdGaussian)=Complex.exp (Complex.ofReal (-(w^2)/2)) := by
  have P : (∫z,phaseAtom w z ∂stdGaussian)=SphereComplexGaussian.atom (Complex.ofReal w*Complex.I) := by
    unfold SphereComplexGaussian.atom complexMGF phaseAtom
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    simp only [id_eq];push_cast
    ring
  rw [P,SphereComplexGaussian.atom_value]
  congr 1
  push_cast
  rw [mul_pow,Complex.I_sq]
  ring

theorem centerPhase_read {N : ℕ} (H : 0<N) (w : ℝ) (r s : cartan N) :
    phasedUnit w r s =
      Complex.exp (Complex.ofReal (-(w^2)*N/2)) * (unitIntegral r s:ℂ) := by
  let f : ℝ → ℂ := phaseAtom (w*Real.sqrt (N:ℝ))
  let g : cartan N → ℂ := fun x ↦ (unitWeight r s x:ℂ)
  have F : Measurable f := by unfold f phaseAtom;fun_prop
  have G : Measurable g := Complex.continuous_ofReal.measurable.comp (unitWeight_meas r s)
  have C : Measurable (center (N:=N)) := by unfold center DGWGapGaussian.lin;fun_prop
  have T : Measurable (traceFree (N:=N)) := by unfold traceFree;fun_prop
  have I := (actual_independent H).comp F G
  have Q := I.integral_fun_mul_eq_mul_integral
    (F.comp C).aestronglyMeasurable (G.comp T).aestronglyMeasurable
  have E : (∫x:cartan N,f (center x) ∂gaussianCartan N)=
      ∫ z, f z ∂stdGaussian := by
    rw [←integral_map C.aemeasurable F.aestronglyMeasurable,center_map H]
  unfold phasedUnit
  change (∫x:cartan N,f (center x)*g x ∂gaussianCartan N)=_
  simp only [Function.comp_apply,g,unit_centered] at Q
  rw [Q,E,integral_complex_ofReal,←unitIntegral]
  unfold f
  rw [phase_atom_integral,mul_pow,Real.sq_sqrt (Nat.cast_nonneg N)]
  congr 2
  ring

#print axioms centerPhase_i
#print axioms centerPhase_read
end AdS5CFT4.Localization.SurfaceWilson
