import AdS5CFT4.Perturbative.BMNNonzero
import AdS5CFT4.Perturbative.BMNPlaneWave
import AdS5CFT4.Perturbative.TracelessVertex

/-! # Exact finite-color remainder and nonzero physical Fourier vectors

An eigenvector of the planar component is not asserted to diagonalize full
finite-N SYM. The genuine action is its planar eigenvalue plus explicitly
specified nonempty products-of-traces, before taking the BMN limit. -/
namespace AdS5CFT4.Perturbative.BMN
open Matrix Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem loop_scale (c : ℂ) (p : Pol ι ℂ) :
    oneLoop (MvPolynomial.C c * p) = MvPolynomial.C c * oneLoop p := by
  have h : derivativeComm (MvPolynomial.C c*p) = (MvPolynomial.C c : Pol ι ℂ) • derivativeComm p := by
    apply Matrix.ext
    intro i j
    simp only [derivativeComm,part,MvPolynomial.pderiv_C_mul,Matrix.smul_apply,smul_eq_mul,
      ←mul_sub,←Finset.mul_sum]
  simp [oneLoop,h,Matrix.mul_smul]

theorem loop_sum {α : Type*} (s : Finset α) (p : α → Pol ι ℂ) :
    oneLoop (∑ a ∈ s,p a) = ∑ a ∈ s,oneLoop (p a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using oneLoop_sub (0:Pol ι ℂ) 0
  | insert a s h ih => simp [h,oneLoop_add,ih]

noncomputable def nonplanarRemainder (J : ℕ) (z : ℂ) : Pol ι ℂ :=
  ∑ r ∈ Finset.range (J+1), MvPolynomial.C (phase z r) * nonplanar (twoWord r (J-r))

theorem actual_mode_action (J : ℕ) (z : ℂ) (hz : z≠0) (hp : z^(J+1)=1) :
    oneLoop (mode J z : Pol ι ℂ) =
      (Fintype.card ι : Pol ι ℂ)*MvPolynomial.C (energy z)*mode J z + nonplanarRemainder J z := by
  conv_lhs => rw [mode,loop_sum]
  conv_rhs => rw [mul_assoc,←planar_eigenmode J z hz hp]
  unfold nonplanarRemainder
  simp only [loop_scale,two,planar_and_nonplanar,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [add_left_inj]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem physical_mode_nonzero (J m : ℕ) (h : 2*m<J+1) (i j k : ι)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) : (mode J (momentum J m) : Pol ι ℂ) ≠ 0 := by
  apply mode_nonzero i j k hij hik hjk J _ (Complex.exp_ne_zero _) (momentum_period J m)
  intro bad
  have e := congrArg Complex.re bad
  have hJ : 0<(J:ℝ)+1 := by positivity
  have ha : 0 ≤ 2*angle J m := by unfold angle; positivity
  have hb : 2*angle J m < Real.pi := by
    unfold angle
    rw [←mul_div_assoc,div_lt_iff₀ hJ]
    have mlt : 2*(m:ℝ)<(J:ℝ)+1 := by exact_mod_cast h
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr mlt)]
  have hs := Real.strictAntiOn_cos (show 2*angle J m ∈ Set.Icc 0 Real.pi from ⟨ha,hb.le⟩)
    (show Real.pi ∈ Set.Icc 0 Real.pi from ⟨Real.pi_pos.le,le_rfl⟩) hb
  simp only [momentum,Complex.exp_ofReal_mul_I_re,Complex.neg_re,Complex.one_re] at e
  simp only [Real.cos_pi,e,lt_self_iff_false] at hs

end AdS5CFT4.Perturbative.BMN
#print axioms AdS5CFT4.Perturbative.BMN.actual_mode_action
#print axioms AdS5CFT4.Perturbative.BMN.physical_mode_nonzero
