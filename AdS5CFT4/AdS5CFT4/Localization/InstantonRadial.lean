import AdS5CFT4.Localization.InstantonMode
import Mathlib.Probability.Independence.Basic
/-! # Exact SU(2) gap law and its Laplace transform
The Mehta eigenvalue measure is neither two independent eigenvalues nor
an unweighted Gaussian gap. The squared Vandermonde changes the radial
law by z²/2. Its Laplace transform is (1+4u)^(-3/2). -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal
noncomputable section
namespace AdS5CFT4.Localization.InstantonRadial
open InstantonResidue

def gap (x : cartan 2) := x 0-x 1

theorem background : (gaussianCartan 2).map gap=gaussianReal 0 2 := by
  let X (i : Fin 2) (x : cartan 2) := x i
  have L (i : Fin 2) : HasLaw (X i) stdGaussian (gaussianCartan 2) :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ stdGaussian) i).hasLaw
  have I : iIndepFun X (gaussianCartan 2) := iIndepFun_pi (X:=fun _ : Fin 2 ↦ (id : ℝ→ℝ)) (fun _ ↦aemeasurable_id)
  have I' := (I.indepFun (show (0:Fin 2)≠1 by decide)).comp measurable_id (by exact measurable_neg : Measurable (fun t : ℝ ↦-t))
  have N : HasLaw (fun x : cartan 2 ↦-(X 1 x)) stdGaussian (gaussianCartan 2) := by
    exact HasLaw.comp (X:=X 1) (show HasLaw (fun t : ℝ ↦-t) stdGaussian stdGaussian from ⟨by fun_prop,by rw [gaussianReal_map_neg,neg_zero]⟩) (L 1)
  have E := gaussianReal_add_gaussianReal_of_indepFun I' (L 0) N
  change (gaussianCartan 2).map (fun x : cartan 2 ↦x 0-x 1)=_
  simpa only [X,id_eq,Pi.add_def,Function.comp_def,sub_eq_add_neg,zero_add,one_add_one_eq_two] using E

theorem z2 : partition 2=2 := by norm_num [partition_exact,normProduct,Fin.prod_univ_two,Nat.factorial]
theorem det2 (x : cartan 2) : weylWeight x=(gap x)^2 := by
  simp [weylWeight,Matrix.det_fin_two,Matrix.vandermonde,gap];ring

theorem radial (f : ℝ→ℝ) (mf : Measurable f) : avg (fun x ↦f (gap x))=
    (∫ z : ℝ,z^2*f z ∂gaussianReal 0 2)/2 := by
  unfold avg;rw [integral_weylMeasure,z2,←background];erw [integral_map (φ:=gap) (f:=fun z : ℝ ↦z^2*f z) (by unfold gap;fun_prop) (show AEStronglyMeasurable (fun z : ℝ ↦z^2*f z) _ from ((measurable_id.pow_const 2).mul mf).aestronglyMeasurable)]
  simp_rw [det2]

theorem variance (v : ℝ≥0) : ∫ z : ℝ,z^2 ∂gaussianReal 0 v=(v:ℝ) := by
  have H := variance_fun_id_gaussianReal (μ:=0) (v:=v)
  erw [variance_eq_integral measurable_id.aemeasurable] at H;simpa only [id_eq,integral_id_gaussianReal,sub_zero] using H

theorem laplace {u : ℝ} (hu : 0≤u) : avg (fun x ↦ exp (-u*(gap x)^2))=1/((1+4*u)*sqrt (1+4*u)) := by
  let a := 1+4*u
  have A : 0<a := by dsimp [a];positivity
  let v : ℝ≥0 := ⟨2/a, by positivity⟩
  have V : (v:ℝ)=2/a := rfl
  have vp : v≠0 := NNReal.coe_ne_zero.mp (by rw [V];positivity : (v:ℝ)≠0)
  have sp := Real.sqrt_pos.2 A
  have S : sqrt (2*π*(v:ℝ))*sqrt a=sqrt (2*π*2) := by
    rw [←Real.sqrt_mul (by positivity)];congr 1;rw [V];field_simp [A.ne']
  have EQ (z : ℝ) : gaussianPDFReal 0 2 z * (z^2*exp (-u*z^2))=
      (1/sqrt a)*(gaussianPDFReal 0 v z*z^2) := by
    unfold gaussianPDFReal;simp only [sub_zero,NNReal.coe_ofNat];
    have E : -(z^2)/(2*2)+(-u*z^2)=-(z^2)/(2*(v:ℝ)) := by rw [V];field_simp [A.ne'];dsimp [a];ring
    rw [show (sqrt (2*π*2))⁻¹*exp (-(z^2)/(2*2))*(z^2*exp (-u*z^2))=
      (sqrt (2*π*2))⁻¹*z^2*exp (-(z^2)/(2*2)+(-u*z^2)) by rw [exp_add];ring,E,←S];ring
  rw [radial (fun z ↦exp (-u*z^2)) (by fun_prop),integral_gaussianReal_eq_integral_smul (by norm_num : (2:ℝ≥0)≠0)]
  simp only [smul_eq_mul,EQ,integral_const_mul]
  have E := integral_gaussianReal_eq_integral_smul (f:=fun z : ℝ ↦z^2) (μ:=0) vp
  simp only [smul_eq_mul] at E;rw [←E,variance,V];change (1/sqrt a*(2/a))/2=1/(a*sqrt a);ring
#print axioms radial
#print axioms laplace
end AdS5CFT4.Localization.InstantonRadial
