import AdS5CFT4.Perturbative.StrongOctagonBoundaryLayer
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! Genuine mass boundary-layer contribution and its cancellation
against the BDS subtraction in the selected strong eight-cusp
remainder. No differentiation under a nonuniform mass kernel. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StrongOctagon
open Real Set Filter MeasureTheory
open AdS5CFT4.Perturbative.Octagon (logistic)
open scoped Topology

def weightLoss(l p:ℝ):ℝ:=l/(l^2+2*p^2)*F (E l p)

theorem loss_identity(l p:ℝ)(L:0<l):
    energyLoss l p+weightLoss l p=(F p-momKernel l p)/l:=by
  unfold energyLoss weightLoss momKernel
  field_simp [L.ne',show l^2+2*p^2≠0 by positivity]
  ring

theorem weightLoss_L1(l:ℝ)(L:0<l):IntegrableOn (weightLoss l) (Ioi 0):=by
  have A:IntegrableOn (fun p=> (F p-momKernel l p)/l-energyLoss l p) (Ioi 0):=
    ((F_L1.sub (momKernel_L1 l)).div_const l).sub (energyLoss_L1 l L)
  apply A.congr
  filter_upwards with p
  rw [←loss_identity l p L]
  ring

theorem energy_scaled(l q:ℝ)(L:0<l):
    E l (l*q)=l*sqrt (q^2+1):=by
  unfold E
  rw [show (l*q)^2+l^2=l^2*(q^2+1) by ring,sqrt_mul (sq_nonneg _),sqrt_sq L.le]

theorem weight_scaled(l q:ℝ)(L:0<l):
    l*weightLoss l (l*q)=scaledWeight l q:=by
  unfold weightLoss scaledWeight
  rw [energy_scaled l q L,show l^2+2*(l*q)^2=l^2*(1+2*q^2) by ring]
  field_simp [L.ne']

theorem weight_integral(l:ℝ)(L:0<l):
    (∫p in Ioi 0,weightLoss l p)=∫q in Ioi 0,scaledWeight l q:=by
  have H:=integral_comp_mul_left_Ioi (weightLoss l) 0 L
  rw [mul_zero,smul_eq_mul] at H
  rw [setIntegral_congr_fun measurableSet_Ioi (fun q _=>(weight_scaled l q L).symm),integral_const_mul,H]
  field_simp [L.ne']

theorem areaLoss_identity(l:ℝ)(L:0<l):
    (π/12-freeArea l)/l=(1/π)*((∫p in Ioi 0,energyLoss l p)+(∫q in Ioi 0,scaledWeight l q)):=by
  rw [←weight_integral l L,←integral_add (energyLoss_L1 l L) (weightLoss_L1 l L)]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun p _=>loss_identity l p L),integral_div,
    integral_sub F_L1 (momKernel_L1 l),F_mass]
  unfold freeArea
  field_simp [pi_ne_zero,L.ne']
  <;>ring

theorem areaLoss_limit:
    Tendsto (fun l:ℝ=>(π/12-freeArea l)/l) (𝓝[>] 0) (𝓝 (log 2/(2*sqrt 2))):=by
  have A:=((energyLoss_integral.add scaledWeight_limit).const_mul (1/π))
  have B: (1/π)*(0+log 2*π/(2*sqrt 2))=log 2/(2*sqrt 2):=by
    field_simp [pi_ne_zero];ring
  rw [B] at A
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin] with l L
  exact (areaLoss_identity l L).symm

def bds(l:ℝ):ℝ:=F (l/sqrt 2)^2/2

theorem bds_jet:HasDerivAt bds (-(log 2/(2*sqrt 2))) 0:=by
  have H:=((F_jet (0/sqrt 2)).comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).div_const (sqrt 2))).pow 2
  have A:=H.div_const 2
  convert A using 1
  · rfl
  · simp only [Function.comp_apply,zero_div, F_zero,show logistic 0=1/2 by norm_num [logistic]]
    ring

theorem bds_linear:
    Tendsto (fun l:ℝ=>(bds l-(log 2)^2/2)/l) (𝓝[>] 0) (𝓝 (-(log 2/(2*sqrt 2)))):=by
  simpa only [bds,F_zero,zero_div,zero_add,zero_mul,smul_eq_mul,div_eq_mul_inv,mul_comm] using
    bds_jet.tendsto_slope_zero_right

theorem remainder_linear_cancel:
    Tendsto (fun l:ℝ=>(remainder l-(5*π/4-(log 2)^2/2))/l) (𝓝[>] 0) (𝓝 0):=by
  have A:=areaLoss_limit.neg.sub bds_linear
  have B:-(log 2/(2*sqrt 2))-(-(log 2/(2*sqrt 2)))=0:=by ring
  rw [B] at A
  apply A.congr
  intro l
  unfold remainder bds
  ring

#print axioms remainder_linear_cancel
end AdS5CFT4.Perturbative.StrongOctagon
