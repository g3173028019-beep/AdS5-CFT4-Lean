import AdS5CFT4.SUSY.BromwichMoments

/-! # Actual relative-frequency integration of two detector Mellin lines
For rate(t)=1+2πit, the ℝ Lebesgue measure is the vertical
dj/(2πi) normalization. The first and second Cauchy denominators
are integrated by L¹ Fourier inversion and a convergent partial fraction;
no isolated non-L¹ simple pole is integrated. -/
open Real Set Filter MeasureTheory FourierTransform
open scoped Topology FourierTransform
noncomputable section
namespace AdS5CFT4.SUSY.Detector
open FlatLimit BetaContour AdS4CFT3.MellinContactDoubleFourier

def total (t:ℝ):ℂ:=2-freq t
def line (p:ℕ)(x:ℝ):ℂ:=1/(rate x)^p
def fiber (p:ℕ)(t x:ℝ):=line p x*line p (t-x)
theorem sum_rate (t x:ℝ):rate x+rate (t-x)=total t:=by unfold rate total freq;push_cast;ring
theorem total_ne (t:ℝ):total t≠0:=by intro H;have R:=congrArg Complex.re H;simp [total,freq] at R

theorem line_two (x:ℝ):line 2 x=𝓕 (f 1) x:=by rw [f_hat];rfl
theorem line_int:Integrable (line 2):=by simpa only [funext line_two] using fhat_int 0
theorem line_cont:Continuous (line 2):=by unfold line rate freq;fun_prop (disch:=intro x;exact pow_ne_zero _ (rate_nz x))

theorem reflected (x:ℝ):𝓕 (fun t:ℝ↦line 2 (-t)) x=f 1 x:=by
  have T:=congrFun ((f_cont 0).fourierInv_fourier_eq (f_int 1) (fhat_int 0)) x
  rw [Real.fourierInv_eq_fourier_neg,formula] at T
  rw [formula,←integral_neg_eq_self];convert T using 1
  apply integral_congr_ae (.of_forall ?_);intro s
  simp only [neg_neg,line_two];unfold phase;congr 2;push_cast;ring

theorem f_sq (x:ℝ):f 1 x*f 1 x=(1/4:ℂ)*f 2 (2*x):=by
  by_cases p:0<x
  · simp only [f,if_pos p,if_pos (show 0<2*x by linarith),mon,pow_one,one_mul]
    push_cast;rw [show -(1:ℂ)*(2*x)=(-1*x)+(-1*x) by ring,Complex.exp_add];ring
  · simp [f,p,show ¬0<2*x by linarith]

theorem fiber_two (t:ℝ):(∫x,fiber 2 t x)=2/(total t)^3:=by
  have H:=translated (fun x:ℝ↦line 2 (-x)) (f 1) (line_cont.comp continuous_neg) (f_cont 0)
    ((Measure.measurePreserving_neg _).integrable_comp_of_integrable line_int) (f_int 1) t
  simp_rw [←line_two,reflected,f_sq] at H
  have E:(∫x,fiber 2 t x)=∫x,line 2 (-x)*line 2 (x+t):=by
    rw [←integral_neg_eq_self];apply integral_congr_ae (.of_forall ?_);intro x;unfold fiber;rw [sub_neg_eq_add,add_comm t x]
  rw [E,H]
  have Q:(∫x:ℝ,phase x t*((1/4:ℂ)*f 2 (2*x)))=
      (1/4:ℂ)*∫x:ℝ,(fun s↦phase s (t/2)*f 2 s) (2*x):=by
    rw [←integral_const_mul];apply integral_congr_ae (.of_forall ?_);intro x
    have P:phase (2*x) (t/2)=phase x t:=by unfold phase;congr 2;ring
    dsimp only;rw [P];ring
  rw [Q,Measure.integral_comp_mul_left (fun s:ℝ↦phase s (t/2)*f 2 s) (2:ℝ),Complex.real_smul,←formula,f_hat]
  have T:rate (t/2)=total t/2:=by unfold rate total freq;push_cast;ring
  rw [T];norm_num;field_simp [total_ne t] <;>ring

theorem line_zero:(∫x,line 2 x)=0:=by
  have T:=congrFun ((f_cont 0).fourierInv_fourier_eq (f_int 1) (fhat_int 0)) 0
  rw [Real.fourierInv_eq_fourier_neg,neg_zero,formula] at T
  simp [phase,f] at T;simpa only [funext line_two] using T

theorem amp (x:ℝ):‖line 2 x‖≤1:=by
  have H:=rate_square x
  unfold line;rw [norm_div,norm_one,norm_pow,div_le_one (sq_pos_of_pos (norm_pos_iff.mpr (rate_nz x)))]
  nlinarith [sq_nonneg (2*π*x)]

theorem fiber2_int (t:ℝ):Integrable (fiber 2 t):=by
  apply line_int.norm.mono' ((line_cont.mul (line_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
  filter_upwards with x;change ‖line 2 x*line 2 (t-x)‖≤‖line 2 x‖;rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (amp _)

theorem fraction (t x:ℝ):fiber 1 t x=(total t^2*fiber 2 t x-(line 2 x+line 2 (t-x)))/2:=by
  rw [←sum_rate t x];unfold fiber line;field_simp [rate_nz x,rate_nz (t-x)] <;>ring

set_option maxHeartbeats 500000 in
theorem fiber_one (t:ℝ):Integrable (fiber 1 t) ∧ (∫x,fiber 1 t x)=1/total t:=by
  have MP:MeasurePreserving (fun x:ℝ↦t-x) volume volume:=(volume:Measure ℝ).measurePreserving_sub_left t
  have A:=MP.integrable_comp_of_integrable (g:=line 2) line_int
  change Integrable (fun x:ℝ↦line 2 (t-x)) at A
  have U:Integrable (fun x:ℝ↦line 2 x+line 2 (t-x)):=(line_int.add A).congr (Eventually.of_forall fun _↦rfl)
  have J:=((fiber2_int t).const_mul (total t^2)).sub U
  constructor
  · apply (J.div_const 2).congr;filter_upwards with x;exact (fraction t x).symm
  · simp_rw [fraction];rw [integral_div,integral_sub ((fiber2_int t).const_mul _) U,
      integral_const_mul,integral_add line_int A,integral_sub_left_eq_self,line_zero,fiber_two]
    field_simp [total_ne t] <;>ring

#print axioms fiber_two
#print axioms fiber_one
end AdS5CFT4.SUSY.Detector
