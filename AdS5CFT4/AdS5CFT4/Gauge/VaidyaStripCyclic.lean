import AdS5CFT4.Gauge.VaidyaStripSegments
/-! Horizontal translational momentum from actual fixed-endpoint
stationarity, without assuming its Euler–Lagrange derivative. Choose
the true mean-subtracted momentum primitive as deformation. The first
variation is its nonnegative variance, forcing the momentum to be
constant on the entire compact regular branch. A continuous extension
p of the branch momentum and local integral domination are explicit. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya.Strip
open Real Set Filter MeasureTheory
open scoped Topology Interval
def momentumMean (p:ℝ→ℝ) (a b:ℝ):ℝ:=(∫v in a..b,p v)/(b-a)
def cyclicProbe (p:ℝ→ℝ) (a b v:ℝ):ℝ:=
  ∫t in a..v,(p t-momentumMean p a b)
theorem mean_sub_integral {p:ℝ→ℝ} (Cp:Continuous p) {a b:ℝ} (ab:a<b):
    (∫v in a..b,(p v-momentumMean p a b))=0:=by
  have C:Continuous (fun _ :ℝ=>momentumMean p a b):=continuous_const
  rw [intervalIntegral.integral_sub (Cp.intervalIntegrable a b) (C.intervalIntegrable a b),
      intervalIntegral.integral_const]
  unfold momentumMean
  simp only [smul_eq_mul]
  field_simp [(sub_ne_zero.mpr ab.ne')] <;>ring
theorem probe_pins {p:ℝ→ℝ} (Cp:Continuous p) {a b:ℝ} (ab:a<b):
    cyclicProbe p a b a=0 ∧ cyclicProbe p a b b=0:=by unfold cyclicProbe;exact ⟨by simp,mean_sub_integral Cp ab⟩
theorem probe_jet {p:ℝ→ℝ} (Cp:Continuous p) (a b v:ℝ):
    HasDerivAt (cyclicProbe p a b) (p v-momentumMean p a b) v:=by
  have C:Continuous (fun t=>p t-momentumMean p a b):=Cp.sub continuous_const
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable a v)
    C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt
theorem zero_variance_constant {p:ℝ→ℝ} (Cp:Continuous p) {a b:ℝ} (ab:a<b)
    (H:(∫v in a..b,p v*(p v-momentumMean p a b))=0):
    ∀v∈Icc a b,p v=momentumMean p a b:=by
  let c:=momentumMean p a b
  have D:Continuous (fun v=>p v-c):=Cp.sub continuous_const
  have C1:Continuous (fun v=>p v*(p v-c)):=Cp.mul D
  have C2:Continuous (fun v=>c*(p v-c)):=continuous_const.mul D
  have E:(∫v in a..b,(p v-c)^2)=0:=by
    calc (∫v in a..b,(p v-c)^2)=(∫v in a..b,(p v*(p v-c)-c*(p v-c))):=by
          apply intervalIntegral.integral_congr;intro v hv;simp only [];ring
         _=(∫v in a..b,p v*(p v-c))-(∫v in a..b,c*(p v-c)):=intervalIntegral.integral_sub (C1.intervalIntegrable a b) (C2.intervalIntegrable a b)
         _=0:=by rw [H,intervalIntegral.integral_const_mul,mean_sub_integral Cp ab];ring
  intro v hv
  by_contra hn
  have pos:0<∫w in a..b,(p w-c)^2:=
    intervalIntegral.integral_pos ab (D.pow 2).continuousOn (fun w _=>sq_nonneg _) ⟨v,hv,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)⟩
  rw [E] at pos;exact (lt_irrefl 0) pos
structure CyclicBranch (L m a b:ℝ) where
  X : ℝ→ℝ
  R : ℝ→ℝ
  u : ℝ→ℝ
  w : ℝ→ℝ
  p : ℝ→ℝ
  length_pos : 0<L
  order : a<b
  pcont : Continuous p
  p_actual : ∀v∈Icc a b,p v=pX L m (R v) (u v) (w v)
  Xjet : ∀v∈Icc a b,HasDerivAt X (u v) v
  Rjet : ∀v∈Icc a b,HasDerivAt R (w v) v
  Rpos : ∀v∈Icc a b,0<R v
  spatial : ∀v∈Icc a b,0<q L m (R v) (u v) (w v)
namespace CyclicBranch
variable {L m a b:ℝ}
def movedX (S:CyclicBranch L m a b) (η v:ℝ):ℝ:=S.X v+η*cyclicProbe S.p a b v
def movedU (S:CyclicBranch L m a b) (η v:ℝ):ℝ:=S.u v+η*(S.p v-momentumMean S.p a b)
def movedDensity (S:CyclicBranch L m a b) (η v:ℝ):ℝ:=
  lag L m (S.R v) (S.movedU η v) (S.w v)
def originalArea (S:CyclicBranch L m a b) (η:ℝ):ℝ:=
  ∫v in a..b,areaDensity L (fun _=>m) (S.movedX η) S.R (worldPoint v)
theorem X_pinned (S:CyclicBranch L m a b) (η:ℝ):
    S.movedX η a=S.X a ∧ S.movedX η b=S.X b:=by
  unfold movedX;rw [(probe_pins S.pcont S.order).1,(probe_pins S.pcont S.order).2];simp
theorem movedX_jet (S:CyclicBranch L m a b) (η:ℝ) {v:ℝ} (V:v∈Icc a b):
    HasDerivAt (S.movedX η) (S.movedU η v) v:=
  (S.Xjet v V).fun_add ((probe_jet S.pcont a b v).const_mul η)
theorem density_jet (S:CyclicBranch L m a b) {v:ℝ} (V:v∈Icc a b):
    HasDerivAt (fun η=>S.movedDensity η v) (S.p v*(S.p v-momentumMean S.p a b)) 0:=by
  have U:HasDerivAt (fun η:ℝ=>S.movedU η v) (S.p v-momentumMean S.p a b) 0:=by
    unfold movedU;simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (S.p v-momentumMean S.p a b)).const_add (S.u v)
  have Q:0<q L m (S.R v) (S.movedU 0 v) (S.w v):=by simpa [movedU] using S.spatial v V
  apply (action_differential S.length_pos (hasDerivAt_const (0:ℝ) m)
    (hasDerivAt_const (0:ℝ) (S.R v)) U (hasDerivAt_const (0:ℝ) (S.w v)) (S.Rpos v V) Q).congr_deriv
  rw [S.p_actual v V]
  simp [movedU]
structure Tame (S:CyclicBranch L m a b) where
  neighborhood : Set ℝ
  openAt : neighborhood∈𝓝 (0:ℝ)
  bound : ℝ→ℝ
  regular : ∀ᶠ η in 𝓝 (0:ℝ),∀v∈Icc a b,0<q L m (S.R v) (S.movedU η v) (S.w v)
  measurable : ∀ᶠ η in 𝓝 (0:ℝ),AEStronglyMeasurable (S.movedDensity η) (volume.restrict (Ioc a b))
  base : IntegrableOn (S.movedDensity 0) (Ioc a b)
  lip : ∀ᵐ v ∂volume.restrict (Ioc a b),LipschitzOnWith (nnabs (bound v)) (fun η=>S.movedDensity η v) neighborhood
  bound_int : IntegrableOn bound (Ioc a b)
theorem actual_neighborhood (S:CyclicBranch L m a b) (H:S.Tame):
    S.originalArea=ᶠ[𝓝 (0:ℝ)] (fun η=>∫v in a..b,S.movedDensity η v):=by
  filter_upwards [H.regular] with η Hη
  unfold originalArea
  apply intervalIntegral.integral_congr
  intro v V
  rw [uIcc_of_le S.order.le] at V
  apply actual_area_density (u:=S.movedU η v) (w:=S.w v)
  · simpa only [worldPoint_time] using S.movedX_jet η V
  · simpa only [worldPoint_time] using S.Rjet v V
  · simpa only [worldPoint_time] using S.Rpos v V
  · exact S.length_pos
  · simpa only [worldPoint_time] using Hη v V
theorem horizontal_momentum_from_stationarity (S:CyclicBranch L m a b) (H:S.Tame)
    (stationary:HasDerivAt S.originalArea 0 0):
    ∀v∈Icc a b,pX L m (S.R v) (S.u v) (S.w v)=momentumMean S.p a b:=by
  have C:Continuous (fun v=>S.p v*(S.p v-momentumMean S.p a b)):=S.pcont.mul (S.pcont.sub continuous_const)
  have D:=hasDerivAt_integral_of_dominated_loc_of_lip H.openAt H.measurable H.base
    (C.aestronglyMeasurable.restrict) H.lip H.bound_int (by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc a b) measurableSet_Ioc] with v V
      exact S.density_jet ⟨V.1.le,V.2⟩)
  have E:HasDerivAt (fun η=>∫v in a..b,S.movedDensity η v)
      (∫v in a..b,S.p v*(S.p v-momentumMean S.p a b)) 0:=by
    simp_rw [intervalIntegral.integral_of_le S.order.le]
    exact D.2
  have d:HasDerivAt S.originalArea
      (∫v in a..b,S.p v*(S.p v-momentumMean S.p a b)) 0:=E.congr_of_eventuallyEq (S.actual_neighborhood H)
  have Z:=d.unique stationary
  intro v V
  rw [←S.p_actual v V]
  exact zero_variance_constant S.pcont S.order Z v V
end CyclicBranch
#print axioms zero_variance_constant
#print axioms CyclicBranch.horizontal_momentum_from_stationarity
end AdS5CFT4.Gauge.Vaidya.Strip
