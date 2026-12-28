import AdS5CFT4.Localization.InstantonResidue
/-! # Actual mass derivative of the normalized one-box partition
The coefficient of q in log(Z₀+q Z₁+…) is the original measured Z₁/Z₀,
not the integral of a postulated mass observable. This file differentiates
that ratio twice at zero real mass; the massive one-loop determinant is
kept inside the eigenvalue integral. -/
open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.InstantonMass
open MassHessian MassEnvelope InstantonResidue

def gapₐ (s : ℝ) (x : cartan 2) := s*(x 0-x 1)
def w (s : ℝ) (x : cartan 2) := 1/((gapₐ s x)^2+4)
def U (s m : ℝ) := ∫ x : cartan 2,w s x*F s m x ∂weylMeasure 2
def U1 (s m : ℝ) := ∫ x : cartan 2,w s x*F1 s m x ∂weylMeasure 2
def U2 (s m : ℝ) := ∫ x : cartan 2,w s x*F2 s m x ∂weylMeasure 2
def chiral (s m : ℝ) := (∫ x : cartan 2,F s m x*reg m (gapₐ s x) ∂weylMeasure 2)/Z 2 s m

theorem mw (s : ℝ) : Measurable (w s) := by unfold w gapₐ;fun_prop
private theorem bd (s : ℝ) (x : cartan 2) (v d : ℝ) (h : ‖v‖≤d) : ‖w s x*v‖≤d := by
  have hW : ‖w s x‖≤1 := by unfold w;rw [norm_eq_abs,abs_of_nonneg (by positivity)];exact (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg (gapₐ s x)])
  simpa [norm_mul] using (mul_le_mul_of_nonneg_right hW (norm_nonneg v)).trans (by simpa using h)

private theorem du (s : ℝ) {m : ℝ} (hm : m∈Ioo (-1:ℝ) 1) : HasDerivAt (U s) (U1 s m) m := by
  have I := integrable_dom 2 s
  have M (z : ℝ) : AEStronglyMeasurable (fun x ↦w s x*F s z x) (weylMeasure 2) := ((mw s).mul (insertion_meas 2 s z).1).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Icc_mem_nhds hm.1 hm.2)
    (Eventually.of_forall M) (I.mono' (M m) (Eventually.of_forall (fun x ↦bd s x _ _ (insertion_envelope s x (Ioo_subset_Icc_self hm)).1)))
    (((mw s).mul (insertion_meas 2 s m).2.1).aestronglyMeasurable)
    (Eventually.of_forall (fun x z hz ↦bd s x _ _ (insertion_envelope s x hz).2.1)) I
    (Eventually.of_forall (fun x z _ ↦(MassHessian.d0 s x z).const_mul (w s x)))).2
private theorem du1 (s : ℝ) {m : ℝ} (hm : m∈Ioo (-1:ℝ) 1) : HasDerivAt (U1 s) (U2 s m) m := by
  have I := integrable_dom 2 s
  have M (z : ℝ) : AEStronglyMeasurable (fun x ↦w s x*F1 s z x) (weylMeasure 2) := ((mw s).mul (insertion_meas 2 s z).2.1).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Icc_mem_nhds hm.1 hm.2)
    (Eventually.of_forall M) (I.mono' (M m) (Eventually.of_forall (fun x ↦bd s x _ _ (insertion_envelope s x (Ioo_subset_Icc_self hm)).2.1)))
    (((mw s).mul (insertion_meas 2 s m).2.2).aestronglyMeasurable)
    (Eventually.of_forall (fun x z hz ↦bd s x _ _ (insertion_envelope s x hz).2.2)) I
    (Eventually.of_forall (fun x z _ ↦(MassHessian.d1 s x z).const_mul (w s x)))).2

theorem numerator (s : ℝ) {m : ℝ} (hm : m∈Icc (-1:ℝ) 1) :
    (∫ x : cartan 2,F s m x*reg m (gapₐ s x) ∂weylMeasure 2)=
      -2*m^2*Z 2 s m+2*m^2*(1+m^2)*U s m := by
  have I := integrable_dom 2 s
  have I0 := I.mono' (insertion_meas 2 s m).1.aestronglyMeasurable (Eventually.of_forall (fun x ↦(insertion_envelope s x hm).1))
  have IW : Integrable (fun x ↦w s x*F s m x) (weylMeasure 2) := I.mono' (((mw s).mul (insertion_meas 2 s m).1).aestronglyMeasurable) (Eventually.of_forall (fun x ↦bd s x _ _ (insertion_envelope s x hm).1))
  unfold Z U;rw [←integral_const_mul,←integral_const_mul,←integral_add (I0.const_mul _) (IW.const_mul _)]
  apply integral_congr_ae;filter_upwards with x;unfold reg w;ring

def ratio (s m : ℝ) := U s m/Z 2 s m
def ratio1 (s m : ℝ) := (U1 s m*Z 2 s m-U s m*Z1 2 s m)/(Z 2 s m)^2
def pref (s m : ℝ) := -2+2*(1+m^2)*ratio s m
def pref1 (s m : ℝ) := 4*m*ratio s m+2*(1+m^2)*ratio1 s m

private theorem dratio (s : ℝ) {m : ℝ} (h : m∈Ioo (-1:ℝ) 1) (hZ : Z 2 s m≠0) : HasDerivAt (ratio s) (ratio1 s m) m :=
  (du s h).fun_div (dZ 2 s h) hZ
private theorem dpref (s : ℝ) {m : ℝ} (h : m∈Ioo (-1:ℝ) 1) (hZ : Z 2 s m≠0) : HasDerivAt (pref s) (pref1 s m) m := by
  apply ((((((hasDerivAt_id' m).pow 2).const_add 1).const_mul (2:ℝ)).fun_mul (dratio s h hZ)).const_add (-2)).congr_deriv
  simp only [pref1,Pi.add_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one];ring

theorem normalized_mass (s : ℝ) : deriv (deriv (chiral s)) 0=avg (fun x ↦hess (gapₐ s x)) := by
  have h : (0:ℝ)∈Ioo (-1:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have Z0 : Z 2 s 0≠0 := by rw [Z_zero];exact (partition_pos 2).ne'
  have E : chiral s =ᶠ[𝓝 0] (fun m : ℝ ↦m^2*pref s m) := by
    filter_upwards [Ioo_mem_nhds h.1 h.2,(dZ 2 s h).continuousAt.eventually_ne Z0] with m hm hz
    unfold chiral;rw [numerator s (Ioo_subset_Icc_self hm)];unfold pref ratio;field_simp [hz] <;> ring
  have D : deriv (fun m : ℝ ↦m^2*pref s m) =ᶠ[𝓝 0] (fun m : ℝ ↦2*m*pref s m+m^2*pref1 s m) := by
    filter_upwards [Ioo_mem_nhds h.1 h.2,(dZ 2 s h).continuousAt.eventually_ne Z0] with m hm hz
    exact (((hasDerivAt_id' m).pow 2).fun_mul (dpref s hm hz)).deriv.trans (by simp <;> ring)
  have dR1 : DifferentiableAt ℝ (ratio1 s) 0 := by
    exact (((du1 s h).differentiableAt.mul (dZ 2 s h).differentiableAt).sub
      ((du s h).differentiableAt.mul (integral_d1 2 s).differentiableAt)).div ((dZ 2 s h).differentiableAt.pow 2) (pow_ne_zero 2 Z0)
  have dP1 : DifferentiableAt ℝ (pref1 s) 0 := by
    exact (((differentiableAt_id.const_mul (4:ℝ)).mul (dratio s h Z0).differentiableAt).add
      (((differentiableAt_id.pow 2).const_add (1:ℝ)).const_mul (2:ℝ) |>.mul dR1))
  have DD := ((((hasDerivAt_id' (0:ℝ)).const_mul 2).fun_mul (dpref s h Z0)).fun_add
    (((hasDerivAt_id' (0:ℝ)).pow 2).fun_mul dP1.hasDerivAt)).deriv
  rw [(E.deriv).deriv_eq,D.deriv_eq];erw [DD]
  simp only [zero_pow (by decide : 2≠0),Nat.reduceSub,pow_one,zero_mul,mul_zero,mul_one,add_zero,zero_add]
  have Iw : Integrable (w s) (weylMeasure 2) := (integrable_dom 2 s).mono' (mw s).aestronglyMeasurable (Eventually.of_forall (fun x ↦ by simpa [F] using bd s x _ _ (insertion_envelope s x (show (0:ℝ)∈Icc (-1:ℝ) 1 by constructor <;>norm_num)).1))
  have Ic : Integrable (fun _ : cartan 2 ↦(1:ℝ)) (weylMeasure 2) := by simpa using int_bpow 0
  have K (x : cartan 2) : hess (gapₐ s x) = -4*(1:ℝ)+4*w s x := by unfold hess w;ring
  unfold avg;simp_rw [K]; rw [integral_add (Ic.const_mul (-4)) (Iw.const_mul 4),integral_const_mul,integral_const_mul,MassLinear.measure_one]
  simp [pref,ratio,U,F];field_simp [(partition_pos 2).ne'] <;>ring
#print axioms normalized_mass
end AdS5CFT4.Localization.InstantonMass
