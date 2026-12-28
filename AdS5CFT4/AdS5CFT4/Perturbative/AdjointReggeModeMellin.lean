import AdS5CFT4.Perturbative.AdjointReggeModeRadialShape
import AdS5CFT4.Perturbative.AdjointReggeLaplaceMoment
import AdS5CFT4.Perturbative.AdjointReggeZeroSource

/-! Absolute radial Fourier–Mellin integration of every nonzero
azimuthal harmonic, including the finite harmonic term, the mixed
opposite-sign tower, and the signed first logarithmic moment. -/
noncomputable section
namespace AdS5CFT4.Perturbative.AdjointRegge
open Real MeasureTheory Set Filter

def rate(k m:ℕ):ℝ:=2*freq m+freq k
def den(k:ℕ)(w:ℝ):ℝ:=freq k^2+w^2
def mixedPeriod(k m:ℕ)(w:ℝ):ℝ:=rate k m/(freq m*(freq m+freq k)*(rate k m^2+w^2))
def dampMixed(k m:ℕ)(w x:ℝ):ℝ:=decayTerm k m x*cos (w*x)
def radialSpectrum(k:ℕ)(w:ℝ):ℝ:=
  signK k*(4*harmonicK k/den k w+4*(∑'m,mixedPeriod k m w)
    -4*(freq k^2-w^2)/(freq k*(den k w)^2))

theorem rate_pos(k m:ℕ):0<rate k m:=by unfold rate;linarith [freq_pos k,freq_pos m]

theorem actual_mixed(k m:ℕ)(w:ℝ):
    IntegrableOn (dampMixed k m w) (Ioi 0) ∧
    (∫x in Ioi 0,dampMixed k m w x)=mixedPeriod k m w:=by
  have G:=Regge.damped_cos (rate_pos k m) w
  have E:dampMixed k m w=fun x=>
      (1/(freq m*(freq m+freq k)))*(exp (-rate k m*x)*cos (w*x)):=by
    funext x;unfold dampMixed decayTerm rate;ring
  rw [E]
  refine ⟨G.1.const_mul _,?_⟩
  rw [integral_const_mul,G.2]
  unfold mixedPeriod
  rw [div_mul_div_comm,one_mul]

theorem mixed_major_L1(k m:ℕ):IntegrableOn (decayTerm k m) (Ioi 0):=by
  have G:=integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (rate_pos k m)) 0
  have E:decayTerm k m=fun x=>(1/(freq m*(freq m+freq k)))*exp (-rate k m*x):=by
    funext x;unfold decayTerm rate;ring
  rw [E];exact G.const_mul _

theorem mixed_major_period(k m:ℕ):
    (∫x in Ioi 0,decayTerm k m x)=1/(freq m*(freq m+freq k)*rate k m):=by
  have E:decayTerm k m=fun x=>(1/(freq m*(freq m+freq k)))*exp (-rate k m*x):=by
    funext x;unfold decayTerm rate;ring
  rw [E,integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr (rate_pos k m))]
  simp;ring

theorem mixed_major_bound(k m:ℕ):1/(freq m*(freq m+freq k)*rate k m)≤1/freq m^3:=by
  have M:=freq_pos m
  have K:=freq_pos k
  apply div_le_div_of_nonneg_left (by norm_num) (pow_pos M _)
  calc
    freq m^3=freq m*freq m*freq m:=by ring
    _≤freq m*(freq m+freq k)*rate k m:=by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right K.le) M.le
      · unfold rate;linarith
      · exact M.le
      · positivity

theorem actual_mixed_abs(k:ℕ)(w:ℝ):Summable (fun m=>∫x in Ioi 0,‖dampMixed k m w x‖):=by
  apply Summable.of_nonneg_of_le (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _
    ((Konishi.zsum (s:=3) (by decide)).summable : Summable (fun m=>1/freq m^3))
  intro m
  apply le_trans _ (mixed_major_bound k m)
  rw [←mixed_major_period]
  apply integral_mono (actual_mixed k m w).1.norm (mixed_major_L1 k m)
  intro x
  change ‖decayTerm k m x*cos (w*x)‖≤decayTerm k m x
  have D:0≤decayTerm k m x:=by unfold decayTerm;positivity [freq_pos m,freq_pos k]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg D]
  exact mul_le_of_le_one_right D (abs_cos_le_one _)

theorem actual_mixed_sum(k:ℕ)(w:ℝ):
    IntegrableOn (fun x=>(∑'m,decayTerm k m x)*cos (w*x)) (Ioi 0) ∧
      (∫x in Ioi 0,(∑'m,decayTerm k m x)*cos (w*x))=∑'m,mixedPeriod k m w:=by
  have S:=hasSum_integral_of_summable_integral_norm (fun m=>(actual_mixed k m w).1) (actual_mixed_abs k w)
  have E:(fun x=>∑'m,dampMixed k m w x)=fun x=>(∑'m,decayTerm k m x)*cos (w*x):=by
    funext x;unfold dampMixed;rw [tsum_mul_right]
  rw [E] at S
  simp_rw [(actual_mixed k _ w).2] at S
  refine ⟨?_,S.tsum_eq.symm⟩
  apply Integrable.of_integral_ne_zero
  rw [←S.tsum_eq]
  have P(m:ℕ):0<mixedPeriod k m w:=by
    unfold mixedPeriod;positivity [freq_pos m,freq_pos k,rate_pos k m]
  exact (lt_of_lt_of_le (P 0) (S.summable.le_tsum 0 (fun m _=>(P m).le))).ne'

theorem actual_bracket_half(k:ℕ)(w:ℝ):
    IntegrableOn (fun x=>bracketProfile k x*cos (w*x)) (Ioi 0) ∧
    (∫x in Ioi 0,bracketProfile k x*cos (w*x))=
      2*harmonicK k/den k w+2*(∑'m,mixedPeriod k m w)-
        2*(freq k^2-w^2)/(freq k*(den k w)^2):=by
  have A:=Regge.damped_cos (freq_pos k) w
  have B:=actual_mixed_sum k w
  have C₁:=actual_lap_moment (freq_pos k) w
  have E:(fun x=>bracketProfile k x*cos (w*x))=
      fun x=>(2*harmonicK k/freq k)*(exp (-freq k*x)*cos (w*x))+
        2*((∑'m,decayTerm k m x)*cos (w*x))-
        (2/freq k)*(x*exp (-freq k*x)*cos (w*x)):=by
    funext x;unfold bracketProfile;ring
  rw [E]
  have I₁:IntegrableOn (fun x=>(2*harmonicK k/freq k)*(exp (-freq k*x)*cos (w*x))) (Ioi 0):=A.1.const_mul _
  have I₂:IntegrableOn (fun x=>2*((∑'m,decayTerm k m x)*cos (w*x))) (Ioi 0):=B.1.const_mul _
  have I₃:IntegrableOn (fun x=>(2/freq k)*(x*exp (-freq k*x)*cos (w*x))) (Ioi 0):=C₁.1.const_mul _
  have F:=I₁.add I₂
  refine ⟨F.sub I₃,?_⟩
  have J:IntegrableOn (fun x=>(2*harmonicK k/freq k)*(exp (-freq k*x)*cos (w*x))+2*((∑'m,decayTerm k m x)*cos (w*x))) (Ioi 0):=F
  rw [integral_sub J I₃,integral_add I₁ I₂,integral_const_mul,A.2,
    integral_const_mul,B.2,integral_const_mul,C₁.2]
  unfold den
  field_simp [(freq_pos k).ne',show freq k^2+w^2≠0 by positivity [freq_pos k]]
  <;>ring

def originalMode(k:ℕ)(w x:ℝ):ℝ:=
   avg (fun θ=>cw (k+1) θ*literalProduct (point (exp (-x)) θ))*cos (w*x)

theorem actual_mode_ae(k:ℕ)(w:ℝ):originalMode k w=ᵐ[volume]
    (fun x:ℝ=>signK k*(bracketProfile k |x| *cos (w*|x|))) :=by
  filter_upwards [Measure.ae_ne (volume:Measure ℝ) (0:ℝ)] with x X
  unfold originalMode
  simp_rw [actual_literal_fold X,actual_shape (abs_pos.mpr X)]
  have E:cos (w*x)=cos (w*|x|):=by
    by_cases B:0≤x
    · rw [abs_of_nonneg B]
    · rw [abs_of_neg (lt_of_not_ge B),mul_neg,cos_neg]
  rw [E];ring

theorem actual_nonzero_transform(k:ℕ)(w:ℝ):
    (∫x,originalMode k w x)=radialSpectrum k w:=by
  rw [integral_congr_ae (actual_mode_ae k w),integral_const_mul,
    integral_comp_abs (f:=fun x=>bracketProfile k x*cos (w*x)),(actual_bracket_half k w).2]
  unfold radialSpectrum
  ring

theorem actual_nonzero_L1(k:ℕ)(w:ℝ):Integrable (originalMode k w):=by
  let f:ℝ→ℝ:=fun x=>bracketProfile k x*cos (w*x)
  have H:IntegrableOn f (Ioi 0):=(actual_bracket_half k w).1
  have A:IntegrableOn (fun x=>f |x|) (Ioi 0):=
    H.congr_fun (fun x X=>by rw [abs_of_pos X]) measurableSet_Ioi
  have N:IntegrableOn (fun x=>f |x|) (Iic 0):=by
    rw [←Measure.map_neg_eq_self (volume:Measure ℝ)]
    let m:MeasurableEmbedding (fun x:ℝ=> -x):=(Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def,abs_neg,neg_preimage,neg_Iic,neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi A
  have I:Integrable (fun x:ℝ=>f |x|):=by
    simpa only [Iic_union_Ioi,integrableOn_univ] using N.union A
  exact (I.const_mul (signK k)).congr (actual_mode_ae k w).symm

#print axioms actual_nonzero_L1
#print axioms actual_mixed_sum
#print axioms actual_nonzero_transform
end AdS5CFT4.Perturbative.AdjointRegge
