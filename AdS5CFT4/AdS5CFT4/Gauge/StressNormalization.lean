import AdS5CFT4.Gauge.FreeWeylShear
import AdS5CFT4.Gauge.StressStructure

/-! # CFT₄ two-point normalization from the Gaussian N=4 multiplet

The explicit shape obeys the Ward equations off coincidence, in either
insertion, by the dimension-parametric calculation. Free shear fixes its
normalization independently of heat-kernel data. Extending that single
component to a given correlator requires that the latter has the conformal
spin-two form; no interacting correlator or contact term is silently inferred. -/
namespace AdS5CFT4.Gauge.TT
noncomputable section
open scoped BigOperators

theorem shape_sym_left {d : ℕ} (x : V d) (i j k l : Fin d) :
    shape x j i k l=shape x i j k l := by
  rw [shape,shape,delta_symm j i]; ring
theorem shape_point_exchange {d : ℕ} (x : V d) (i j k l : Fin d) :
    shape x k l i j=shape x i j k l := by
  rw [shape,shape,reflection_symm x k i,reflection_symm x l j,
    reflection_symm x k j,reflection_symm x l i]; ring

/-- The Euclidean non-contact kernel before multiplication by C_T. -/
def stressKernel (C : ℝ) (x : Point) (i j k l : Space) := C*tensorTwo 4 x i j k l

theorem flat_ward (C : ℝ) {x : Point} (hx : x ≠ 0) (j k l : Space) :
    (∑ i : Space, stressKernel C x i i k l)=0 ∧
    (∑ i : Space, stressKernel C x k l i i)=0 ∧
    (∑ i : Space, partialD i (fun y => stressKernel C y i j k l) x)=0 ∧
    (∑ i : Space, partialD i (fun y => stressKernel C y k l i j) x)=0 := by
  have div (i : Space) : partialD i (fun y => stressKernel C y i j k l) x =
      C*partialD i (fun y => tensorTwo 4 y i j k l) x := by
    rw [partialD,partialD]
    exact deriv_const_mul_field C
  have exch (z : Point) (i j k l : Space) :
      stressKernel C z k l i j=stressKernel C z i j k l := by
    simp only [stressKernel,tensorTwo,shape_point_exchange z i j k l]
  have tr : (∑ i : Space, stressKernel C x i i k l)=0 := by
    simp only [stressKernel,←Finset.mul_sum,tensorTwo_traceless 4 hx,mul_zero]
  have ds : (∑ i : Space, partialD i (fun y => stressKernel C y i j k l) x)=0 := by
    simp only [div,←Finset.mul_sum]
    rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,stress_tensor_conserved hx,mul_zero]
  exact ⟨tr,by simpa only [exch x _ _ k l] using tr,ds,by simpa only [exch _ _ j k l] using ds⟩

theorem axis_kernel (C t : ℝ) : stressKernel C (FreeVector.axis t) 1 2 1 2 = C/(2*t^8) := by
  have s : sqr (FreeVector.axis t)=t^2 := by
    rw [sqr_sum]; exact FreeVector.axis_rSquare t
  have p : (t^2)^(-(4:ℝ)) = ((t^2)^4)⁻¹ := by
    rw [Real.rpow_neg (sq_nonneg _),show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  simp only [stressKernel,tensorTwo,s,p]
  norm_num [shape,reflection,δ,FreeVector.axis]; ring

theorem shear_fixes_CT (A B : ℝ)
    (h : stressKernel A (FreeVector.axis 1) 1 2 1 2 =
      stressKernel B (FreeVector.axis 1) 1 2 1 2) : A=B := by
  simpa [axis_kernel] using h

/-- No circular input equating a and C_T is used: independent Wick and
R-anomaly/heat-kernel calculations yield the free SU(N) Ward ratio. -/
theorem match_free_shear (N : ℕ) (hN : 0<N) (t : ℝ) (ht : t≠0) :
    FreeWeyl.freeMultipletShear (Anomaly.adjointDim N) t =
      stressKernel (40*(Anomaly.fromR_C (Anomaly.adjointDim N) : ℝ)/Real.pi^4)
        (FreeVector.axis t) 1 2 1 2 := by
  have w := FreeWeyl.su_free_CT N hN t ht
  have a : (Anomaly.fromR_C (Anomaly.adjointDim N) : ℝ)=((N:ℝ)^2-1)/4 := by
    exact_mod_cast (Anomaly.exact_su_colour_factor N hN).2
  rw [axis_kernel,a]
  field_simp [ht,Real.pi_ne_zero] at w ⊢
  nlinarith

/-- Conditional reconstruction of an independently supplied conformal-primary
two-point tensor. One measured Wick component suffices to select C_T globally. -/
theorem reconstruct_from_free (N : ℕ) (hN : 0<N)
    (F : Point → Space → Space → Space → Space → ℝ)
    (conformalForm : ∃ C : ℝ, ∀ x ≠ 0, ∀ i j k l, F x i j k l=stressKernel C x i j k l)
    (shear : F (FreeVector.axis 1) 1 2 1 2=FreeWeyl.freeMultipletShear (Anomaly.adjointDim N) 1) :
    ∀ x ≠ 0, ∀ i j k l, F x i j k l=
      stressKernel (40*(Anomaly.fromR_C (Anomaly.adjointDim N) : ℝ)/Real.pi^4) x i j k l := by
  obtain ⟨C,hC⟩ := conformalForm
  have hn : FreeVector.axis 1 ≠ 0 := fun h => by
    simpa [FreeVector.axis] using congrFun h 0
  have e := shear_fixes_CT C _ ((hC _ hn 1 2 1 2).symm.trans
    (shear.trans (match_free_shear N hN 1 one_ne_zero)))
  subst C; exact hC

#print axioms flat_ward
#print axioms match_free_shear
#print axioms reconstruct_from_free
end
end AdS5CFT4.Gauge.TT
