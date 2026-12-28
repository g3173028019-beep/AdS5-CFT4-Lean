import AdS5CFT4.Localization.DefectThetaThermalContinuation

/-! The excluded boundary Imτ=Imσ/2 contains actual theta singularities
on the prescribed uniform roots. The especially transparent path
τ=(1/2−t)σ meets a primitive third root; N divisible by three gives a
genuine simple-zero denominator before any 4d integral. -/
namespace AdS5CFT4.Localization.DefectIndexTheta
open Complex Filter
open scoped Topology

noncomputable def boundaryTau (σ : ℂ) (t : ℝ) : ℂ :=
  ((1/2:ℂ)-(t:ℂ))*σ

theorem boundaryTau_im (σ : ℂ) (t : ℝ) :
    (boundaryTau σ t).im=(1/2-t)*σ.im := by
  unfold boundaryTau
  simp [Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.div_re,Complex.div_im]

theorem boundaryD_split (σ : ℂ) (t : ℝ) :
    genericD σ (boundaryTau σ t) = (thermalW 2)⁻¹ * exp2 ((2*σ/3)*(t:ℂ)) := by
  unfold genericD boundaryTau thermalW
  have H : (σ-2*(((1/2:ℂ)-(t:ℂ))*σ)-1)/3 =
      -(1/(2+1:ℂ))+(2*σ/3)*(t:ℂ) := by ring
  rw [H,exp2_add,exp2_neg]; norm_num

theorem boundaryD_prim (σ : ℂ) : IsPrimitiveRoot (genericD σ (boundaryTau σ 0)) 3 := by
  rw [boundaryD_split]
  simpa [exp2] using (thermal_primitive 2).inv

theorem poch_small_nonzero {q z : ℂ} (Q : ‖q‖<1) (hz : ‖z‖<1) : poch q z≠0 := by
  apply poch_nonzero Q
  intro n hn
  have H : ‖z*q^n‖<1 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg q) Q.le)).trans_lt hz
  rw [hn,norm_one] at H
  exact (lt_irrefl 1 H)

theorem theta_unit_nonzero {q z : ℂ} (Q : ‖q‖<1) (h : ‖z‖=1) (hz:z≠1) :
    theta q z≠0 := by
  unfold theta
  rw [split Q z]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hz.symm)
    (poch_small_nonzero Q (by simpa [norm_mul,h] using Q)))
    (poch_small_nonzero Q (by simpa [norm_div,h] using Q))

theorem boundaryD_nonzero_theta {σ : ℂ} (hs:0<σ.im) :
    theta (thermalQ σ) (genericD σ (boundaryTau σ 0))≠0 := by
  let d := genericD σ (boundaryTau σ 0)
  have hd := boundaryD_prim σ
  have hn : d≠1 := by
    intro H
    have H0 : (d)^1=1 := by rw [pow_one,H]
    have hx := hd.dvd_of_pow_eq_one 1 H0
    norm_num at hx
  exact theta_unit_nonzero (qmag hs) (hd.norm'_eq_one (by norm_num)) hn

theorem boundaryD_pow {N : ℕ} (hN : 3∣N) (σ : ℂ) (t : ℝ) :
    (genericD σ (boundaryTau σ t))^N =
      exp2 (((N:ℂ)*2*σ/3)*(t:ℂ)) := by
  rw [boundaryD_split,mul_pow]
  have H : ((thermalW 2)⁻¹)^N=1 := by
    obtain ⟨m,hm⟩ := hN
    rw [hm,pow_mul,(thermal_primitive 2).inv.pow_eq_one,one_pow]
  rw [H,one_mul,← exp2_nat_mul]
  congr 1
  ring

theorem boundary_zero_mode {N : ℕ} (hN : 3∣N) (σ : ℂ) (t : ℝ) :
    theta ((thermalQ σ)^N) ((genericD σ (boundaryTau σ t))^N) =
      physical ((N:ℂ)*σ) (((N:ℂ)*2*σ/3)*(t:ℂ)) := by
  rw [boundaryD_pow hN]
  unfold thermalQ physical
  rw [exp2_nat_mul]

theorem boundary_simple_zero {N : ℕ} (hN:0<N) (h3:3∣N) {σ : ℂ} (hσ:0<σ.im) :
    HasDerivAt (fun t : ℝ =>
      theta ((thermalQ σ)^N) ((genericD σ (boundaryTau σ t))^N))
      (-(2*(Real.pi:ℂ)*Complex.I)*
        (poch (exp2 ((N:ℂ)*σ)) (exp2 ((N:ℂ)*σ)))^2*((N:ℂ)*2*σ/3)) 0 := by
  have hp : 0 < ((N:ℂ)*σ).im := by
    simp [Complex.mul_im]
    exact mul_pos (by exact_mod_cast hN) hσ
  let K : ℂ := (N:ℂ)*2*σ/3
  let S : ℂ := (N:ℂ)*σ
  let D : ℂ := -(2*(Real.pi:ℂ)*Complex.I)*(poch (exp2 S) (exp2 S))^2
  have hd : HasDerivAt (physical S) D (K*0) := by
    rw [mul_zero]
    exact actual_simple_zero hp
  have hl : HasDerivAt (fun t : ℂ => K*t) K 0 := by
    simpa only [mul_one,id_eq] using ((hasDerivAt_id (0:ℂ)).const_mul K)
  have H : HasDerivAt (fun t : ℂ => physical S (K*t)) (D*K) 0 := hd.comp 0 hl
  have Hr : HasDerivAt (fun t : ℝ => physical S (K*(t:ℂ))) (D*K) 0 :=
    H.comp_ofReal (z:=0)
  have hf : (fun t : ℝ => theta ((thermalQ σ)^N) ((genericD σ (boundaryTau σ t))^N)) =
      (fun t : ℝ => physical S (K*(t:ℂ))) := funext (boundary_zero_mode h3 σ)
  rw [hf]
  exact Hr

theorem boundary_derivative_ne_zero {N : ℕ} (hN:0<N) {σ : ℂ} (hσ:0<σ.im) :
    -(2*(Real.pi:ℂ)*Complex.I)*
        (poch (exp2 ((N:ℂ)*σ)) (exp2 ((N:ℂ)*σ)))^2*((N:ℂ)*2*σ/3)≠0 := by
  have hp : 0 < ((N:ℂ)*σ).im := by
    simp [Complex.mul_im]
    exact mul_pos (by exact_mod_cast hN) hσ
  have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  have hN0 : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  have hσ0 : σ≠0 := by intro he; simp [he] at hσ
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hπ)
      Complex.I_ne_zero)) (pow_ne_zero _ (poch_q_nonzero (qmag hp))))
    (div_ne_zero (mul_ne_zero (mul_ne_zero hN0 (by norm_num)) hσ0) (by norm_num))

#print axioms boundary_simple_zero
#print axioms boundary_derivative_ne_zero
end AdS5CFT4.Localization.DefectIndexTheta
