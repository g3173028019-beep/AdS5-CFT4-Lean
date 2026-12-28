import AdS5CFT4.Protected.JanusDilatonBranchFacts
import AdS5CFT4.Gauge.MassThermalEulerIntegral
/-! Actual nonlinear Janus dilaton jump normalized to a fixed compact
integration interval. Subcritical t=y0 ranges from 1 to 4/3; the
positive charge branch is constructed from the exact turning root.
This isolates continuity and the critical logarithmic divergence,
needed to obtain arbitrary finite axion-dilaton endpoint separation.
-/
noncomputable section
namespace AdS5CFT4.Gauge.JanusTau
open AdS5CFT4.Protected.DilatonJanus Real Set Filter MeasureTheory
open scoped Topology Interval
def positiveBranch(t:ℝ)(ht:1≤t)(hu:t<4/3):Branch:=
  ⟨t,ht,hu,sqrt (24*rootParam t),by
    rw [sq_sqrt (by unfold rootParam;positivity)];ring⟩
def lam(t:ℝ):ℝ:=(t-1)/t
def w(v:ℝ):ℝ:=1-v^2
def normQ(t v:ℝ):ℝ:=1-lam t*(1+w v+(w v)^2+(w v)^3)
def lowerQ(t:ℝ):ℝ:=(4-3*t)/t
def normKernel(t v:ℝ):ℝ:=w v/sqrt (normQ t v)
def normalizedJump(t:ℝ):ℝ:=2*sqrt (24*lam t)*(∫v in (0:ℝ)..1,normKernel t v)
theorem lam_bounds {t:ℝ}(ht:1≤t)(hu:t<4/3):0≤lam t∧lam t<1/4:=by
  have h:0<t:=by linarith
  unfold lam;constructor
  · exact div_nonneg (sub_nonneg.mpr ht) h.le
  · apply (div_lt_iff₀ h).mpr;linarith
theorem w_bounds {v:ℝ}(hv:v∈Icc (0:ℝ) 1):0≤w v∧w v≤1:=by
  unfold w
  have J:=mul_le_mul_of_nonneg_left hv.2 hv.1
  constructor <;>nlinarith
theorem positive_lowerQ {t:ℝ}(ht:1≤t)(hu:t<4/3):0<lowerQ t:=
  div_pos (by linarith) (by linarith)
theorem normQ_lower {t v:ℝ}(ht:1≤t)(hu:t<4/3)(hv:v∈Icc (0:ℝ) 1):
    lowerQ t≤normQ t v:=by
  have l:=lam_bounds ht hu
  have p:=w_bounds hv
  have h:1+w v+w v^2+w v^3≤4:=by
    have e: w v^2≤1:=pow_le_one₀ p.1 p.2
    have f:w v^3≤1:=pow_le_one₀ p.1 p.2
    linarith
  have J:=mul_le_mul_of_nonneg_left h l.1
  have E:lowerQ t=1-4*lam t:=by
    unfold lowerQ lam
    field_simp [show t≠0 by linarith];ring
  rw [E];unfold normQ;linarith
theorem normQ_positive {t v:ℝ}(ht:1≤t)(hu:t<4/3)(hv:v∈Icc (0:ℝ) 1):
    0<normQ t v:=(positive_lowerQ ht hu).trans_le (normQ_lower ht hu hv)
theorem normKernel_nonneg {t v:ℝ}(hv:v∈Icc (0:ℝ) 1):0≤normKernel t v:=
  div_nonneg (w_bounds hv).1 (sqrt_nonneg _)
theorem normKernel_cont {t:ℝ}(ht:1≤t)(hu:t<4/3):
    ContinuousOn (normKernel t) (Icc (0:ℝ) 1):=by
  intro v hv
  have W:Continuous w:=by unfold w;fun_prop
  have Q:Continuous (normQ t):=by unfold normQ;fun_prop
  exact (W.continuousAt.div (continuous_sqrt.continuousAt.comp Q.continuousAt)
    (sqrt_pos.2 (normQ_positive ht hu hv)).ne').continuousWithinAt
theorem actual_Q_chart {t:ℝ}(ht:1≤t)(hu:t<4/3)(v:ℝ):
    (positiveBranch t ht hu).Q (sqrt t*v)=normQ t v:=by
  have h:0<t:=by linarith
  unfold Branch.Q Branch.y quotient normQ lam w positiveBranch rootParam
  rw [mul_pow,sq_sqrt h.le]
  field_simp [h.ne'] <;>ring
theorem actual_prefactor {t:ℝ}(ht:1≤t)(hu:t<4/3):
    (positiveBranch t ht hu).c*t*sqrt t=sqrt (24*lam t):=by
  have h:0<t:=by linarith
  have l:0≤lam t:=(lam_bounds ht hu).1
  apply (pow_left_inj₀ (by unfold positiveBranch;positivity) (sqrt_nonneg _) (by decide:2≠0)).mp
  simp only [positiveBranch,mul_pow]
  rw [sq_sqrt (by unfold rootParam;positivity),sq_sqrt h.le,sq_sqrt (by positivity)]
  unfold rootParam lam
  field_simp [h.ne'] <;>ring
theorem actual_normalized_jump {t:ℝ}(ht:1≤t)(hu:t<4/3):
    (positiveBranch t ht hu).jump=normalizedJump t:=by
  let B:=positiveBranch t ht hu
  have hr:B.radius=sqrt t:=rfl
  have hp:B.radius>0:=B.radius_pos
  have J:=intervalIntegral.integral_comp_mul_left (a:=0) (b:=1) B.scalarSlope hp.ne'
  rw [mul_zero,mul_one] at J
  have E:(fun v=>B.scalarSlope (B.radius*v))=fun v=>B.c*t*normKernel t v:=by
    funext v
    unfold Branch.scalarSlope normKernel
    rw [hr,actual_Q_chart ht hu]
    unfold B positiveBranch Branch.y
    rw [mul_pow,sq_sqrt (show 0≤t by linarith)]
    unfold w
    ring
  rw [E,intervalIntegral.integral_const_mul,smul_eq_mul] at J
  change B.jump=normalizedJump t
  rw [B.finite_jump_exact,Branch.scalar,normalizedJump]
  have F:=actual_prefactor ht hu
  change B.c*t*sqrt t=sqrt (24*lam t) at F
  have K:(∫x in (0:ℝ)..B.radius,B.scalarSlope x)=B.radius*(B.c*t*(∫v in (0:ℝ)..1,normKernel t v)):=by
    rw [J]
    field_simp [hp.ne']
  rw [K,←F,←hr]
  ring

#print axioms normQ_positive
#print axioms actual_prefactor
#print axioms actual_normalized_jump
end AdS5CFT4.Gauge.JanusTau
