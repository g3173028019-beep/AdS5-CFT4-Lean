import AdS5CFT4.Localization.DGWZeroBorel
import AdS5CFT4.Localization.DGWSelect
import AdS5CFT4.Localization.DGWHeat
/-! # The actual zero Fourier orbit of the signed SU(2) lattice
Unfold all nonhorizontal orbits. This is the average over the real
axion, not evaluation at zero axion (which includes charged terms). -/
open Real MeasureTheory Filter Set Function
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DGWZeroOrbit
open DGWLattice DGWRows DGWZeroBorel IIBR4Lattice
abbrev unit := IIBR4Constant.unit
def axis (y : ℝ) := periodize y 0 0
def mean (y : ℝ) (hy : 0<y) := ∫t in (0:ℝ)..1,theta (point t y hy)
theorem v0 : V 0=0 := by simpa [V] using DGWZeroKernel.no_half_weight

/-- For an absolutely L¹-summable countable family. -/
theorem sum_i (f : ℤ→ℝ→ℝ) (m : ∀n,Measurable (f n)) (i : ∀n,Integrable (f n) unit)
    (s : Summable (fun n ↦∫x,‖f n x‖ ∂unit)) : Integrable (fun x ↦∑'n,f n x) unit := by
  have J : Integrable (uncurry f) (Measure.count.prod unit) := by
    apply (integrable_prod_iff (stronglyMeasurable_uncurry_of_countable (fun n ↦(m n).stronglyMeasurable)).aestronglyMeasurable).2
    exact ⟨Eventually.of_forall i,integrable_count_iff.2 s.norm⟩
  apply J.integral_prod_right.congr;filter_upwards [J.prod_left_ae] with x hx
  rw [integral_countable hx];simp [uncurry,Measure.real]

theorem zero_transform {v : ℝ} (hv : 0<v) : (∫x : ℝ,w v v x)=sqrt v*V (π*v) := by
  have E (x : ℝ) : w v v x=∫t in Ioi (0:ℝ),DGWHeat.mix v x t := by rw [w,cell,if_neg (DGWHeat.positive v hv x).ne'];rfl
  simp_rw [E];rw [integral_integral_swap (DGWHeat.mix_i hv),V,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro t ht;have T := ht.out
  let u := π*t/v
  have U : 0<u := by dsimp [u];positivity
  have H (x : ℝ) : DGWHeat.mix v x t=(B₂ t*exp (-π*v*t))*exp (-u*x^2) := by
    unfold DGWHeat.mix;rw [show -(π/v*(x^2+v^2))*t= -π*v*t+ -u*x^2 by dsimp [u];field_simp [hv.ne'] <;>ring,exp_add];ring
  simp_rw [H];rw [integral_const_mul,integral_gaussian,show π/u=v/t by dsimp [u];field_simp [pi_ne_zero,hv.ne',T.ne'],sqrt_div hv.le];ring

theorem finite_unfold {y : ℝ} (c : ℤ) (hn : c≠0) (hy : 0<y) :
    (∫x,line y c x ∂unit)=sqrt y*V (π*y*(c:ℝ)^2) := by
  let a := (c:ℝ)*y
  let v := (c:ℝ)^2*y
  have nc : (c:ℝ)≠0 := by exact_mod_cast hn
  have vp : 0<v := by dsimp [v];positivity
  have W (x : ℝ) : w y a x = w v v ((c:ℝ)*x) := by unfold w;congr 1;dsimp [v,a];field_simp [nc,hy.ne'] <;>ring
  have I : Integrable (w y a) := by
    simpa only [funext W] using (DGWHeat.w_i vp).comp_mul_left' nc
  have SN := I.norm.hasSum_intervalIntegral_comp_add_int.summable
  have SX := I.hasSum_intervalIntegral_comp_add_int
  simp_rw [intervalIntegral.integral_of_le zero_le_one] at SN SX
  let f : ℤ→ℝ→ℝ := fun d x ↦w y a (x+d)
  have M (d : ℤ) : Measurable (f d) := by unfold f w;fun_prop
  have I' (d : ℤ) : Integrable (f d) unit := (I.comp_add_right (d:ℝ)).integrableOn
  have P : IntervalIntegrable (periodize y a) volume 0 1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (sum_i f M I' SN)
  have J (x : ℝ) : periodize y a x=∑'d,f d x := rfl
  have K : (∫x in (0:ℝ)..1,periodize y a x)=∫x:ℝ,w y a x := by
    rw [intervalIntegral.integral_of_le zero_le_one];simp_rw [J];rw [←integral_tsum_of_summable_integral_norm I' SN,SX.tsum_eq]
  have R := (period y a).intervalIntegral_add_zsmul_eq c 0 ((period y a).intervalIntegrable₀ one_ne_zero P)
  simp only [zero_add,zsmul_eq_mul,mul_one,K] at R
  have D := Measure.integral_comp_mul_left (w v v) (c:ℝ)
  simp_rw [←W] at D;rw [zero_transform vp,smul_eq_mul,abs_inv] at D
  rw [←intervalIntegral.integral_of_le (f:=line y c) zero_le_one]
  change (∫x in (0:ℝ)..1,periodize y a ((c:ℝ)*x))=_
  rw [intervalIntegral.integral_comp_mul_left _ nc]
  simp only [mul_zero,mul_one,smul_eq_mul];change (c:ℝ)⁻¹*(∫x in (0:ℝ)..c,periodize y a x)=_;rw [R,D]
  dsimp [v];rw [sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs,show π*((c:ℝ)^2*y)=π*y*(c:ℝ)^2 by ring]
  field_simp [nc,(abs_ne_zero.mpr nc)] <;>ring

theorem orbit {y : ℝ} (hy : 0<y) (sV : Summable (fun n : ℤ ↦V (π*y*(n:ℝ)^2))) :
    mean y hy=1/4+(1/2)*(axis y+sqrt y*∑'n : ℤ,V (π*y*(n:ℝ)^2)) := by
  have I := DGWSelect.line_i hy
  let Z := ∫x,‖line y 0 x‖ ∂unit
  have S : Summable (fun c : ℤ ↦∫x,‖line y c x‖ ∂unit) := by
    apply (((hasSum_ite_eq (0:ℤ) Z).summable).add ((IIBR4Fourier.twist_mean hy).mul_left (cap y))).of_nonneg_of_le (fun _ ↦integral_nonneg (fun _ ↦norm_nonneg _))
    intro c;by_cases hc : c=0
    · subst c;simp only [ite_true];apply le_add_of_nonneg_right;exact mul_nonneg (DGWSelect.cap_nn hy) (integral_nonneg (IIBR4Projector.line_nn hy 0))
    · simp only [if_neg hc,zero_add];rw [←integral_const_mul];apply integral_mono (I c).norm ((IIBR4Projector.line_i hy c).const_mul _);intro x
      change ‖line y c x‖≤_;rw [Real.norm_eq_abs];exact row_major hy hc x
  have A (c : ℤ) : (∫x,line y c x ∂unit)=(if c=0 then axis y else 0)+sqrt y*V (π*y*(c:ℝ)^2) := by
    by_cases hc : c=0
    · subst c;simp [line,axis,v0,unit,Real.volume_real_Ioc_of_le zero_le_one]
    · rw [finite_unfold c hc hy];simp [hc]
  unfold mean;simp_rw [split _ y hy];rw [intervalIntegral.integral_of_le zero_le_one,integral_add (integrable_const _) ((sum_i _ (mline y) I S).const_mul _),integral_const_mul,
    ←integral_tsum_of_summable_integral_norm I S];simp_rw [A];rw [Summable.tsum_add (hasSum_ite_eq _ _).summable (sV.mul_left _),tsum_ite_eq,tsum_mul_left]
  simp [unit,Real.volume_real_Ioc_of_le zero_le_one]

#print axioms orbit
end AdS5CFT4.Localization.DGWZeroOrbit
