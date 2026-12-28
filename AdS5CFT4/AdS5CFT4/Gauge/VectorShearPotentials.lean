import AdS5CFT4.Gauge.VectorShearMode

/-! # Reconstructing metric sources from the true vector radial charge

Real Fourier convention is a_v=V(r) e^{sv} cos(kx), a_x=X(r) e^{sv} sin(kx),
a_r=0. The gauge-invariant electric coefficient is E=sX+kV. Both original
boundary sources vanish, not just an artificial boundary condition on Q.
At the same time V has a nonzero normalizable coefficient, certified from
an actual radial integral. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorShear
open Real Set Filter MeasureTheory
open ShearVolterra (Seg clip clipC)
open AdS5CFT4.Moduli.Black
open scoped Topology BigOperators Interval

def primitive (Y : S) (x : ℝ) := ∫ t in 0..x,t^3*extn Y t
private theorem contW (Y : S) : Continuous (extn Y) := Y.continuous.comp clipC
theorem primitiveD (Y : S) (x : ℝ) : HasDerivAt (primitive Y) (x^3*extn Y x) x := by
  have c := (continuous_id.pow 3).mul (contW Y)
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
    (c.stronglyMeasurableAtFilter ..) c.continuousAt

def timePot (L H : ℝ) (W : S) (x : ℝ) := -(L^5/H^4)*primitive (Q W) x
def spacePot (L H k : ℝ) (W : S) (x : ℝ) := -((L/H)^3/k)*primitive W x

theorem electric_identification {L H k : ℝ} (hL : 0<L) (hH : 0<H) (hk : k≠0)
    (small : |momentum2 L H k|<1/64) (x : ℝ) :
    let W := branch _ small
    k*(decay L H k small*spacePot L H k W x+k*timePot L H W x)=
      (L/H^2)*src W (momentum2 L H k) x := by
  dsimp only
  let W := branch _ small
  have c (Z : S) : Continuous (fun t : ℝ=>t^3*extn Z t) := (continuous_id.pow 3).mul (contW Z)
  have id (t : ℝ) : t^3*extn (V (momentum2 L H k) W) t=
      eig (momentum2 L H k) W*(t^3*extn W t)+momentum2 L H k*(t^3*extn (Q W) t) := by
    change t^3*(eig _ W*W _+_*Q W _)=_; unfold extn; ring
  change k*(_*spacePot L H k W x+k*timePot L H W x)=(L/H^2)*src W _ x
  unfold src
  simp_rw [id]; rw [intervalIntegral.integral_add (((c W).const_mul _).intervalIntegrable 0 x)
    (((c (Q W)).const_mul _).intervalIntegrable 0 x),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  change k*((H/L^2*eig _ W)*(-((L/H)^3/k)*primitive W x)+k*(-(L^5/H^4)*primitive (Q W) x))=
    (L/H^2)*(-(eig _ W*primitive W x+momentum2 L H k*primitive (Q W) x))
  unfold momentum2; field_simp [hk,hL.ne',hH.ne']; ring

theorem genuine_sources_zero (L H k : ℝ) (W : S) : timePot L H W 0=0 ∧ spacePot L H k W 0=0 := by
  simp [timePot,spacePot,primitive]

private theorem Azero (W : S) : A W zero=W zero/4 := by
  change (∫ t in (0:ℝ)..1,(clip t:ℝ)^3*W (left zero (clip t)))=_
  rw [intervalIntegral.integral_congr (g:=fun t : ℝ=>t^3*W zero) (by
    intro t ht; rw [uIcc_of_le zero_le_one] at ht
    have eq : left zero (clip t)=zero := by apply Subtype.ext; simp [left,zero]
    change (clip t:ℝ)^3*W (left zero (clip t))=t^3*W zero
    rw [eq]; simp [clip,projIcc_of_mem zero_le_one ht]),intervalIntegral.integral_mul_const,integral_pow]
  norm_num; ring

theorem normalizable_UV (L H : ℝ) (W : S) :
    Tendsto (fun x => timePot L H W x / x^4) (𝓝[>] 0) (𝓝 (-(L^5/H^4)*(Q W zero/4))) := by
  have c := ((A (Q W)).continuous.comp clipC).continuousAt (x:=0)
  have z : clip 0=zero := by apply Subtype.ext; simp [zero,clip]
  rw [←Azero,←z]
  apply (c.continuousWithinAt.tendsto.const_mul (-(L^5/H^4))).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with x hp hu
  change 0<x at hp; change x<1 at hu
  let t : Seg := ⟨x,hp.le,hu.le⟩
  have ex : clip x=t := projIcc_of_mem zero_le_one t.property
  have a := left_frame (Q W) t
  change x^4*A (Q W) t=primitive (Q W) x at a
  change _=timePot L H W x/x^4
  rw [timePot,←a]; change -(L^5/H^4)*A (Q W) (clip x)=_; rw [ex]; field_simp [hp.ne']

#print axioms electric_identification
#print axioms normalizable_UV
end AdS5CFT4.Gauge.VectorShear
