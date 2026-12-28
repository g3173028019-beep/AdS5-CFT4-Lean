import AdS5CFT4.Moduli.SphereSTUEVHLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! The smooth positive-μ1 part of the warped limit has an
actual seven-dimensional metric (unit external S³ and two
polar planes). The spin-two external Einstein coefficient uses
sqrt(μ1)*sqrt(det g7), not the unweighted transverse volume.
The factor cancels the apparent μ1→0 singularity in the measure.
Integrate the real quarter disk and the three compact angles,
not any guessed 3d Newton constant. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUEVH
open Real Matrix MeasureTheory
open scoped Matrix Interval
variable (P:Params)

def metric7(u v:ℝ):Matrix (Fin 7) (Fin 7) ℝ:=
  let w:=u1 u v
  let A:=P.L^2*P.q/(Q P*w)
  let B:=P.L^2*P.p/(Q P*w)
  Matrix.diagonal ![Q P*w,Q P*w,Q P*w,A,u^2*A,B,v^2*B]

theorem actual_det7(u v:ℝ)(UV:0<1-u^2-v^2):
    (metric7 P u v).det=P.L^8*(Q P)^3*u^2*v^2/u1 u v:=by
  have Qp:=Qpos P
  have Wp:0<u1 u v:=sqrt_pos.mpr UV
  unfold metric7
  rw [Matrix.det_diagonal]
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.head_cons, mul_one]
  field_simp [Qp.ne',Wp.ne']
  have E:=Qsq P
  ring_nf
  -- q²p² = Q⁴.
  have E2:P.q^2*P.p^2=(Q P)^4:=by rw [show (Q P)^4=((Q P)^2)^2 by ring,E];ring
  linear_combination P.L^8*u^2*v^2*E2

def weightedDensity(u v:ℝ):ℝ:=sqrt (u1 u v)*sqrt ((metric7 P u v).det)
def densityFlat(u v:ℝ):ℝ:=P.L^4*Q P*sqrt (Q P)*u*v

theorem exact_weight(u v:ℝ)(U:0≤u)(V:0≤v)(UV:0<1-u^2-v^2):
    weightedDensity P u v=densityFlat P u v:=by
  have Wp:0<u1 u v:=sqrt_pos.mpr UV
  have Qp:=Qpos P
  rw [weightedDensity,actual_det7 P u v UV,←sqrt_mul Wp.le]
  apply (sqrt_eq_iff_eq_sq (by positivity [P.Lpos,Qp]) (by unfold densityFlat;positivity)).mpr
  unfold densityFlat
  field_simp [Wp.ne']
  ring_nf
  rw [sq_sqrt Qp.le]
  ring

/-- Actual block determinant of an arbitrary external 3d tensor
with the common warp μ1; the Einstein coefficient has one inverse
power of μ1 from the external scalar curvature term. -/
def warpedMetric(g:Matrix (Fin 3) (Fin 3) ℝ)(u v:ℝ):Matrix (Fin 3⊕Fin 7) (Fin 3⊕Fin 7) ℝ:=
  Matrix.fromBlocks (u1 u v • g) 0 0 (metric7 P u v)

theorem EH_actual_weight(g:Matrix (Fin 3) (Fin 3) ℝ)(u v:ℝ)(U:0≤u)(V:0≤v)(UV:0<1-u^2-v^2):
    sqrt |(warpedMetric P g u v).det|/u1 u v=sqrt |g.det| * densityFlat P u v:=by
  have Wp:0<u1 u v:=sqrt_pos.mpr UV
  have Qp:=Qpos P
  have Dp:0≤(metric7 P u v).det:=by rw [actual_det7 P u v UV];positivity [P.Lpos,Qp]
  rw [warpedMetric,det_fromBlocks_zero₂₁,det_smul,Fintype.card_fin,abs_mul,abs_mul,
    abs_of_nonneg (pow_nonneg Wp.le _),abs_of_nonneg Dp,sqrt_mul (mul_nonneg (pow_nonneg Wp.le _) (abs_nonneg _)),
    sqrt_mul (pow_nonneg Wp.le _),show u1 u v^3=(u1 u v)^2*u1 u v by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq Wp.le,←exact_weight P u v U V UV]
  unfold weightedDensity
  field_simp [Wp.ne']

theorem quarter_disk_integral:
    (∫u:ℝ in (0:ℝ)..1,∫v:ℝ in (0:ℝ)..sqrt (1-u^2),u*v)=1/8:=by
  have E:∀u:ℝ,u∈Set.Icc 0 1→
      (∫v:ℝ in (0:ℝ)..sqrt (1-u^2),u*v)=u*(1-u^2)/2:=by
    intro u U
    have p:0≤1-u^2:=sub_nonneg.mpr (by simpa using ((sq_le_sq₀ U.1 (by norm_num:0≤(1:ℝ))).mpr U.2))
    rw [intervalIntegral.integral_const_mul,integral_id,sq_sqrt p]
    ring
  rw [intervalIntegral.integral_congr (fun u U=>E u (by simpa [Set.uIcc_of_le (by norm_num: (0:ℝ)≤1)] using U))]
  have I:IntervalIntegrable (fun u:ℝ=>u) volume 0 1:=continuous_id.intervalIntegrable 0 1
  have J:IntervalIntegrable (fun u:ℝ=>u^3) volume 0 1:=(continuous_id.pow _).intervalIntegrable 0 1
  simp_rw [show ∀u:ℝ,u*(1-u^2)/2=(u-u^3)*(1/2) by intro u;ring]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub I J,integral_id,integral_pow]
  norm_num

/-- The actual compact angles φ₂,φ₃ each give 2π, the round
external S³ gives 2π². Integrate only the flat, a.e. equivalent
weighted determinant, which extends over the chart boundary. -/
def integratedWeight:ℝ:=
  (2*Real.pi)^2*(2*Real.pi^2)*(∫u:ℝ in (0:ℝ)..1,∫v:ℝ in (0:ℝ)..sqrt (1-u^2),densityFlat P u v)

theorem integrated_weight:
    integratedWeight P=Real.pi^4*P.L^4*Q P*sqrt (Q P):=by
  unfold integratedWeight densityFlat
  simp_rw [show ∀u v:ℝ,P.L^4*Q P*sqrt (Q P)*u*v=
      (P.L^4*Q P*sqrt (Q P))*(u*v) by intro u v;ring,intervalIntegral.integral_const_mul]
  rw [quarter_disk_integral]
  ring

def reducedEH (G10 R:ℝ):ℝ:=integratedWeight P*R/(16*Real.pi*G10)
def EHMatches(G10 G3:ℝ):Prop:=∀R:ℝ,reducedEH P G10 R=R/(16*Real.pi*G3)
theorem newton_iff{G10 G3:ℝ}(A:0<G10)(B:0<G3):
    EHMatches P G10 G3 ↔ G3=G10/(Real.pi^4*P.L^4*Q P*sqrt (Q P)):=by
  have I:0<Real.pi^4*P.L^4*Q P*sqrt (Q P):=by positivity [P.Lpos,Qpos P]
  constructor
  · intro H
    have T:=H 1
    unfold reducedEH at T
    rw [integrated_weight P] at T
    apply (eq_div_iff I.ne').mpr
    field_simp [A.ne',B.ne',pi_ne_zero] at T
    nlinarith only [T]
  · rintro rfl R
    unfold reducedEH
    rw [integrated_weight P]
    field_simp [A.ne',I.ne',pi_ne_zero,P.Lpos.ne',(Qpos P).ne',(sqrt_pos.mpr (Qpos P)).ne'] <;>ring

#print axioms actual_det7
#print axioms EH_actual_weight
#print axioms integrated_weight
#print axioms newton_iff
end AdS5CFT4.Moduli.SphereSTUEVH
