import AdS5CFT4.Perturbative.BFKLAnomalousDimension
import AdS5CFT4.Perturbative.BFKLCharacteristic
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Existence and uniqueness of the dilute collinear branch

The inverse expansion is attached to a real solution for every physical
b in (0,1/(4 log 2)]; the companion shadow γ↦1−γ has the same eigenvalue.
Prove the unique lower branch from the actual positive log-radius kernel,
not by selecting a formal root of a power series. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge.Collinear
open Real Filter MeasureTheory Set
open scoped Topology
set_option linter.unusedSimpArgs false

theorem off_fold (γ:ℝ) {x:ℝ} (X:0<x):π*colShell γ x=
    2*base x+2*(cosh ((2*γ-1)*x)-1)*transfer x:=by
  rw [←fold γ X];simp only [logShell,powerTest,mul_zero,exp_zero,one_mul,base,transfer,abs_neg,abs_of_pos X,cosh_eq,mul_neg]
  ring

theorem coeff_positive {γ:ℝ} (G:0<γ) (H:γ<1):0<stripCoeff γ:=
  add_pos_of_pos_of_nonneg (one_div_pos.mpr G) (tsum_nonneg (fun n=>(bands_range G H n).1))
theorem shell_read {γ:ℝ} (G:0<γ) (H:γ<1):
    IntegrableOn (colShell γ) (Ioi (0:ℝ)) ∧ (∫x in Ioi (0:ℝ),colShell γ x)=stripCoeff γ:=by
  have K:=((plane_strip G H).2.symm.trans (actual_mellin G H).2)
  exact ⟨Integrable.of_integral_ne_zero (K.trans_ne (coeff_positive G H).ne'),K⟩

theorem shadow {γ:ℝ} (G:0<γ) (H:γ<1):stripCoeff (1-γ)=stripCoeff γ:=by
  rw [←(shell_read (sub_pos.mpr H) (by linarith:1-γ<1)).2,←(shell_read G H).2]
  apply setIntegral_congr_fun measurableSet_Ioi;intro x hx
  apply mul_left_cancel₀ pi_ne_zero
  rw [off_fold _ hx,off_fold _ hx,show (2*(1-γ)-1)*x= -((2*γ-1)*x) by ring,cosh_neg]

theorem center:stripCoeff (1/2)=4*log 2:=by
  have Q:=actual_mellin (γ:=1/2) (by norm_num) (by norm_num)
  have F:powerTest (2*(1/2)-1)=test 0 0:=by funext x;simp [powerTest,test]
  rw [F] at Q;rw [←Q.2];simpa [(leading_intercept 0).2.mpr rfl] using (unit_action 0 0).2

theorem lower_strict {γ η:ℝ} (G:0<γ) (O:γ<η) (H:η≤1/2):stripCoeff η<stripCoeff γ:=by
  have L:=shell_read G (show γ<1 by linarith);have V:=shell_read (G.trans O) (by linarith:η<1)
  have P (x:ℝ) (X:0<x):colShell η x<colShell γ x:=by
    apply (mul_lt_mul_iff_right₀ pi_pos).mp;rw [off_fold _ X,off_fold _ X]
    have S:cosh ((2*η-1)*x)<cosh ((2*γ-1)*x):=by
      apply cosh_lt_cosh.mpr;rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) X.le),abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) X.le)]
      nlinarith [mul_pos (sub_pos.mpr O) X]
    have E:=exp_lt_one_iff.mpr (neg_lt_zero.mpr X)
    have K:0<transfer x:=by unfold transfer;rw [abs_of_pos X];apply div_pos (by positivity);nlinarith [mul_pos (sub_pos.mpr E) (exp_pos (-x))]
    linarith [mul_lt_mul_of_pos_right (sub_lt_sub_right S 1) K]
  have E:∀ᵐx ∂volume.restrict (Ioi (0:ℝ)),colShell η x<colShell γ x:=(ae_restrict_mem measurableSet_Ioi).mono (fun x h=>P x h)
  have B:=E.mono (fun _ h=>h.le)
  rw [←V.2,←L.2];apply lt_of_le_of_ne (integral_mono_ae V.1 L.1 B);intro he
  have J:colShell η=ᵐ[volume.restrict (Ioi (0:ℝ))]colShell γ:=(integral_eq_iff_of_ae_le V.1 L.1 B).mp he
  haveI : NeZero (volume (Ioi (0:ℝ))):=⟨by simp⟩
  obtain ⟨_,lt,eq⟩:=(E.and J).exists;exact lt.ne eq

theorem center_cont {a:ℝ} (A:0<a) (B:a≤1/2):ContinuousOn ratio (Icc a (1/2)):=by
  have A0:ContinuousOn (fun γ:ℝ=>1/γ) (Icc a (1/2)):=by
    intro γ h;exact (continuousAt_const.div continuousAt_id (A.trans_le h.1).ne').continuousWithinAt
  have F:ContinuousOn stripCoeff (Icc a (1/2)):=by
    apply A0.add
    have C (n:ℕ):ContinuousOn (fun γ=>stripBand (level n) γ) (Icc a (1/2)):=by
      intro γ h
      have M:1≤level n:=by unfold level;linarith [Nat.cast_nonneg (α:=ℝ) n]
      have G:=A.trans_le h.1;have H:=h.2
      have NZ:level n*(level n^2-γ^2)≠0:=by
        apply mul_ne_zero (by linarith);nlinarith [sq_nonneg (level n-1),mul_nonneg G.le (sub_nonneg.mpr H)]
      have C1:Continuous (fun z:ℝ=>2*z^2):=by fun_prop
      have C2:Continuous (fun z:ℝ=>level n*(level n^2-z^2)):=by fun_prop
      exact (C1.continuousAt.div C2.continuousAt NZ).continuousWithinAt
    apply continuousOn_tsum C (((Konishi.zsum (s:=3) (by norm_num)).mul_left (2:ℝ)).summable)
    intro n γ h;have G:=A.trans_le h.1;have H:=h.2
    have K:=bands_range G (by linarith) n;rw [Real.norm_of_nonneg K.1]
    apply K.2.trans;apply mul_le_mul_of_nonneg_right _ (by unfold Konishi.zTerm;positivity)
    have U:γ^2≤1/4:=by nlinarith [mul_nonneg (sub_nonneg.mpr H) G.le]
    apply (div_le_iff₀ (by linarith :0<1-γ^2)).mpr;linarith
  exact F.inv₀ (fun γ h=>(coeff_positive (A.trans_le h.1) (lt_of_le_of_lt h.2 (by norm_num))).ne')

theorem lower_branch {b:ℝ} (B:0<b) (H:b≤1/(4*log 2)):
    ∃! γ:ℝ,γ∈Ioc (0:ℝ) (1/2) ∧ ratio γ=b:=by
  let a:=min (b/2) (1/4);have A:0<a:=lt_min (half_pos B) (by norm_num)
  have half:a≤1/2:=by have:=min_le_right (b/2) (1/4:ℝ);change min _ _≤_;linarith
  have upper:ratio (1/2)=1/(4*log 2):=by unfold ratio;rw [center,one_div]
  have lower:ratio a≤b:=by
    have C:=coeff_positive A (by linarith:a<1)
    have D:1/a≤stripCoeff a:=le_add_of_nonneg_right (tsum_nonneg (fun n=>(bands_range A (by linarith:a<1) n).1))
    have I:ratio a≤a:=by
      unfold ratio;rw [←one_div];apply (div_le_iff₀ C).mpr
      exact ((div_le_iff₀ A).1 D).trans_eq (mul_comm _ _)
    exact I.trans ((min_le_left _ _).trans (half_le_self B.le))
  have M:b∈Icc (ratio a) (ratio (1/2)):=⟨lower,by rwa [upper]⟩
  obtain ⟨γ,hg,e⟩:=(intermediate_value_Icc half (center_cont A half)) M
  refine ⟨γ,⟨⟨A.trans_le hg.1,hg.2⟩,e⟩,?_⟩
  rintro η ⟨hη,k⟩
  have E:stripCoeff η=stripCoeff γ:=inv_inj.mp (k.trans e.symm)
  rcases lt_trichotomy η γ with U|U|U
  · exact ((lower_strict hη.1 U hg.2).ne E.symm).elim
  · exact U
  · exact ((lower_strict (A.trans_le hg.1) U hη.2).ne E).elim

end AdS5CFT4.Perturbative.Regge.Collinear
#print axioms AdS5CFT4.Perturbative.Regge.Collinear.lower_branch
