import AdS5CFT4.Localization.WallConfluent
import AdS5CFT4.Localization.BoundaryFlavorSinhc
/-! # Actual asymmetric FI confluence with arbitrary moving real masses
Factor each ordinary exponential Vandermonde root *before* taking the
FI limit. The regularized hyperbolic factor is genuinely continuous
and nonzero even at a coincident mass. -/
noncomputable section
open Real Complex Filter
open scoped Topology
namespace AdS5CFT4.Localization.WallMassRay
open WallHyper WallEnvelope WallConfluent
theorem root_b_eq (z : ℝ) : b z=BoundaryFlavor.sinhc z := by
  by_cases H : z=0
  · subst z;rw [b0,BoundaryFlavor.sinhc_zero]
  · unfold BoundaryFlavor.sinhc
    rw [if_neg H]
    exact (eq_div_iff H).mpr (by rw [mul_comm,←root_scale])
theorem root_b_pos (z : ℝ) : 0<b z := by rw [root_b_eq];exact BoundaryFlavor.sinhc_pos z
@[fun_prop] theorem root_b_cont : Continuous b := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases H:z=0
  · subst z;exact cb
  · exact (continuousAt_dslope_of_ne H).2 Real.continuous_sinh.continuousAt
theorem s_factor (z : ℝ) : s z=q*z*b (π*z) := by
  unfold s q
  rw [root_scale (π*z)]
  ring
def massPair (d t u v : ℝ) : ℂ :=
  phase t u*a (t*(v-u)) /
    (Complex.I*(q:ℂ)^2*(d:ℂ)*(b (π*(v-u)):ℂ)*(b (π*t*d):ℂ))
theorem exact_pair (d t u v : ℝ) (hd : 0<d) :
    phase t v-phase t u=Complex.I*(s (v-u):ℂ)*(s (t*d):ℂ)*massPair d t u v := by
  have E:phase t v=phase t u*phase 1 (t*(v-u)) := by
    unfold phase AdS4CFT3.Oscillatory.char
    rw [←Complex.exp_add];congr 1;push_cast;ring
  rw [E,←mul_sub_one,sub_phase_scale,s_factor (v-u),s_factor (t*d)]
  unfold massPair
  have Q:(q:ℂ)≠0:=by unfold q;exact_mod_cast (show 0<2*π by positivity).ne'
  have D:(d:ℂ)≠0:=by exact_mod_cast hd.ne'
  have X:(b (π*(v-u)):ℂ)≠0:=by exact_mod_cast (root_b_pos _).ne'
  have Y:(b (π*t*d):ℂ)≠0:=by exact_mod_cast (root_b_pos _).ne'
  rw [show π*(t*d)=π*t*d by ring]
  generalize hX : (b (π*(v-u)):ℂ) = x at X ⊢
  generalize hY : (b (π*t*d):ℂ) = y at Y ⊢
  push_cast
  field_simp [Complex.I_ne_zero,Q,D,X,Y]
  ring_nf
  rw [←hX,←hY,show v*π-u*π=π*(v-u) by ring,show t*π*d=π*t*d by ring]
theorem phase_joint_cont : Continuous (fun p : ℝ×ℝ ↦ phase p.1 p.2) := by
  unfold phase AdS4CFT3.Oscillatory.char;fun_prop
theorem pair_limit {ι : Type*} {l : Filter ι} (d : ℝ) (hd : 0<d)
    (t u v : ι→ℝ) (U V : ℝ) (T : Tendsto t l (𝓝 0))
    (H : Tendsto u l (𝓝 U)) (J : Tendsto v l (𝓝 V)) :
    Tendsto (fun k ↦ massPair d (t k) (u k) (v k)) l
      (𝓝 (((q*d:ℝ):ℂ)⁻¹*(b (π*(V-U)):ℂ)⁻¹)) := by
  have D := J.sub H
  have A := T.mul D
  simp only [zero_mul] at A
  have B := ca.tendsto.comp A
  rw [a0] at B
  have M := (root_b_cont.continuousAt.tendsto.comp (D.const_mul π))
  have TN : Tendsto (fun k ↦π*t k*d) l (𝓝 0) := by simpa using (T.const_mul π).mul_const d
  have N := cb.tendsto.comp TN
  rw [b0] at N
  have TP : Tendsto (fun k ↦(t k,u k)) l (𝓝 (0,U)) := by rw [nhds_prod_eq]; exact T.prodMk H
  have P := phase_joint_cont.continuousAt.tendsto.comp TP
  simp only [phase_zero] at P
  have C := Complex.continuous_ofReal.continuousAt.tendsto.comp M
  have E := Complex.continuous_ofReal.continuousAt.tendsto.comp N
  have BQ : (b (π*(V-U)):ℂ)≠0 := by exact_mod_cast (root_b_pos _).ne'
  have Q : (q:ℂ)≠0 := by unfold q;exact_mod_cast (show 0<2*π by positivity).ne'
  have DQ : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  have K := (C.const_mul (Complex.I*(q:ℂ)^2*(d:ℂ))).mul E
  have K0 : Complex.I*(q:ℂ)^2*(d:ℂ)*(b (π*(V-U)):ℂ)*(1:ℂ)≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (pow_ne_zero _ Q)) DQ) BQ) one_ne_zero
  simp only [Complex.ofReal_one] at K
  have W := (P.mul B).div K K0
  convert W using 1
  · rfl
  · congr 1;push_cast;field_simp [Complex.I_ne_zero,Q,DQ,BQ] <;> ring
#print axioms exact_pair
#print axioms pair_limit
end AdS5CFT4.Localization.WallMassRay
