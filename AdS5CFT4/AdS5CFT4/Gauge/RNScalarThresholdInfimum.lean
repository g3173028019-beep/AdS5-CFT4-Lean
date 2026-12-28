import AdS5CFT4.Gauge.RNScalarThresholdTrials
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
/-! The actual infimum over all genuine compact C¹ Dirichlet tests,
each normalized by its own positive weighted mass. Uniform coercivity
on every strict nonextremal charge interval gives a Lipschitz estimate;
strict potential drop gives a unique possible static form threshold.
No assumption of an attained infimum or of existence of a global
source-free solution is made here. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar.Threshold
open Real Set Filter
open scoped Topology NNReal

def bottom(e:ℝ):ℝ:=sInf (Set.range (rayleigh e))

theorem range_nonempty(e:ℝ):(Set.range (rayleigh e)).Nonempty:=⟨rayleigh e trial0,⟨trial0,rfl⟩⟩

theorem range_below {e:ℝ}(e0:0≤e)(e2:e<2):BddBelow (Set.range (rayleigh e)):=by
  refine ⟨-2*boundConstant e,?_⟩
  intro u hu
  obtain ⟨t,rfl⟩:=hu
  have B:=trial_lower e0 le_rfl e2 t
  have K:=mul_nonneg (show 0≤gap e by unfold gap;linarith) (KR_nonnegative t)
  linarith

theorem bottom_le_trial {e:ℝ}(e0:0≤e)(e2:e<2)(t:Trial):bottom e≤rayleigh e t:=
  csInf_le (range_below e0 e2) ⟨t,rfl⟩

theorem bottom_mono {e1 e2:ℝ}(e10:0≤e1)(he:e1≤e2)(e22:e2<2):
    bottom e2+(e2-e1)/2≤bottom e1:=by
  apply le_csInf (range_nonempty e1)
  intro u hu
  obtain ⟨t,rfl⟩:=hu
  have A:=bottom_le_trial (e10.trans he) e22 t
  have B:=trial_mono e10 he e22 t
  linarith

theorem bottom_highT {e:ℝ}(e0:0≤e)(e8:e≤1/8):17/56≤bottom e:=by
  apply le_csInf (range_nonempty e)
  rintro u ⟨t,rfl⟩
  exact highT_rayleigh e0 e8 t

def upperReference:ℝ:=max 0 (rayleigh 0 trial0)
theorem upper_nonneg:0≤upperReference:=le_max_left .. 
theorem bottom_upper {e:ℝ}(e0:0≤e)(e2:e<2):bottom e≤upperReference:=by
  have A:=bottom_mono (e1:=0) le_rfl e0 e2
  have B:=bottom_le_trial (e:=0) le_rfl (by norm_num) trial0
  unfold upperReference
  linarith [le_max_right (0:ℝ) (rayleigh 0 trial0)]

def kineticBound(E:ℝ):ℝ:=(upperReference+2*boundConstant E)/gap E
def lipConstant(E:ℝ):ℝ:=kineticBound E/2+boundConstant E

theorem kineticBound_nonneg {E:ℝ}(E2:E<2):0≤kineticBound E:=by
  have G:0<gap E:=by unfold gap;linarith
  unfold kineticBound
  exact div_nonneg (add_nonneg upper_nonneg (mul_nonneg (by norm_num) (C_nonneg E))) G.le

theorem lip_nonneg {E:ℝ}(E2:E<2):0≤lipConstant E:=by unfold lipConstant;have X:=kineticBound_nonneg E2;have Y:=C_nonneg E;positivity

theorem upper_kinetic {E e:ℝ}(e0:0≤e)(eE:e≤E)(E2:E<2)(t:Trial)(h:rayleigh e t≤upperReference):
    kineticRatio t≤kineticBound E:=by
  have B:=trial_lower e0 eE E2 t
  have G:0<gap E:=by unfold gap;linarith
  unfold kineticBound
  apply (le_div_iff₀ G).mpr
  linarith

theorem bottom_lipschitz_ordered {E e1 e2:ℝ}(e10:0≤e1)(he:e1≤e2)(e2E:e2≤E)(E2:E<2):
    bottom e1-bottom e2≤(e2-e1)*lipConstant E:=by
  have H:bottom e1-(e2-e1)*lipConstant E≤bottom e2:=by
    apply le_csInf (range_nonempty e2)
    rintro u ⟨t,rfl⟩
    by_cases B:rayleigh e2 t≤upperReference
    · have Z:=upper_kinetic (e10.trans he) e2E E2 t B
      have L:=trial_lipschitz e10 he e2E E2 t
      have J:=mul_le_mul_of_nonneg_left (show kineticRatio t/2+boundConstant E≤lipConstant E by
        unfold lipConstant;linarith) (sub_nonneg.mpr he)
      have Q:=bottom_le_trial e10 ((he.trans e2E).trans_lt E2) t
      linarith
    · have Q:=bottom_upper e10 ((he.trans e2E).trans_lt E2)
      have L:=mul_nonneg (sub_nonneg.mpr he) (lip_nonneg E2)
      linarith
  linarith

theorem bottom_dist_ordered {E e1 e2:ℝ}(E2:E<2)(h1:e1∈Icc (0:ℝ) E)(h2:e2∈Icc (0:ℝ) E)(h:e1≤e2):
    dist (bottom e1) (bottom e2)≤lipConstant E*dist e1 e2:=by
  have A:=bottom_mono h1.1 h (h2.2.trans_lt E2)
  have B:=bottom_lipschitz_ordered h1.1 h h2.2 E2
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (show 0≤bottom e1-bottom e2 by linarith),
    abs_of_nonpos (sub_nonpos.mpr h),neg_sub,mul_comm]
  exact B

theorem bottom_dist {E e1 e2:ℝ}(E2:E<2)(h1:e1∈Icc (0:ℝ) E)(h2:e2∈Icc (0:ℝ) E):
    dist (bottom e1) (bottom e2)≤lipConstant E*dist e1 e2:=by
  rcases le_total e1 e2 with h|h
  · exact bottom_dist_ordered E2 h1 h2 h
  · rw [dist_comm (bottom e1),dist_comm e1]
    exact bottom_dist_ordered E2 h2 h1 h

theorem bottom_continuous_on {E:ℝ}(E2:E<2):
    ContinuousOn bottom (Icc (0:ℝ) E):=by
  let K:ℝ≥0:=⟨lipConstant E,lip_nonneg E2⟩
  have H:LipschitzOnWith K bottom (Icc (0:ℝ) E):=
    LipschitzOnWith.of_dist_le_mul (fun a ha b hb=>bottom_dist E2 ha hb)
  exact H.continuousOn

theorem unique_threshold_of_actual_negative {E:ℝ}(hi:1/8<E)(E2:E<2)
    (negative:∃t:Trial,form E t<0):
    ∃! e:ℝ,e∈Ioo (1/8) E ∧ bottom e=0:=by
  obtain ⟨t,T⟩:=negative
  have A:0<bottom (1/8):=(by norm_num:0<(17/56:ℝ)).trans_le (bottom_highT (by norm_num) le_rfl)
  have B:bottom E<0:=(bottom_le_trial (by linarith) E2 t).trans_lt (div_neg_of_neg_of_pos T (normMass_positive t))
  have cont:ContinuousOn bottom (Icc (1/8:ℝ) E):=
    (bottom_continuous_on E2).mono (fun _ hx=>⟨(by norm_num:0≤(1/8:ℝ)).trans hx.1,hx.2⟩)
  obtain ⟨e,he,e0⟩:=intermediate_value_Icc' hi.le cont (show (0:ℝ)∈Icc (bottom E) (bottom (1/8)) from ⟨B.le,A.le⟩)
  have H:1/8<e:=he.1.lt_of_ne (by intro eq;rw [←eq] at e0;linarith)
  have K:e<E:=he.2.lt_of_ne (by intro eq;rw [eq] at e0;linarith)
  refine ⟨e,⟨⟨H,K⟩,e0⟩,?_⟩
  intro u hu
  rcases lt_trichotomy u e with ue|rfl|eu
  · have D:=bottom_mono (e1:=u) (e2:=e) (by linarith [hu.1.1]) ue.le (K.trans E2)
    rw [e0,hu.2] at D
    linarith
  · rfl
  · have D:=bottom_mono (e1:=e) (e2:=u) (by linarith [H]) eu.le (hu.1.2.trans E2)
    rw [e0,hu.2] at D
    linarith

#print axioms bottom_mono
#print axioms bottom_continuous_on
#print axioms unique_threshold_of_actual_negative
end AdS5CFT4.Gauge.RNScalar.Threshold
