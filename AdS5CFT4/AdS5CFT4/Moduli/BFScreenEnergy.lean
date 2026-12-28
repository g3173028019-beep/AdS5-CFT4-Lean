import AdS5CFT4.Moduli.BFScreenGeometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! The real BF counterterm and positive ground transform.
The selected source-free normalizable class is Y=u/z²,
with regular C¹ core up to both endpoints. At the BF bound
integration of the unrenormalized density would retain a
finite endpoint term, even though the source logarithm is zero. -/
noncomputable section
namespace AdS5CFT4.Moduli.BFScreen
open Real Set Filter MeasureTheory
open scoped Topology Interval

def uvBoundary(Y:ℝ→ℝ)(z:ℝ):ℝ:=2*f z*(Y z)^2
def squareBoundary(Y:ℝ→ℝ)(z:ℝ):ℝ:=(2/3)*(z^2*f z*(Y z)^2)
def sqDensity(z y d:ℝ):ℝ:=z*f z*(d+(2/3)*(z*y))^2+z^3*(4/9)*(1-z^2)*(8-z^2)*y^2
def energy(Y D:ℝ→ℝ):ℝ:=∫z in (0:ℝ)..1,reg z (Y z) (D z)
def weight(Y:ℝ→ℝ):ℝ:=∫z in (0:ℝ)..1,wt z (Y z)
def cutoff(Y D:ℝ→ℝ)(e:ℝ):ℝ:=(∫z in e..1,bare z (Y z) (D z))+uvBoundary Y e
structure RegularCore where
  Y:ℝ→ℝ
  D:ℝ→ℝ
  C:ContinuousOn Y (Icc (0:ℝ) 1)
  CD:ContinuousOn D (Icc (0:ℝ) 1)
  deriv_interior:∀z∈Ioo (0:ℝ) 1,HasDerivAt Y (D z) z
  nonzero:∃z∈Ioo (0:ℝ) 1,Y z≠0

theorem core_regular_density(A:RegularCore):
    ContinuousOn (fun z=>reg z (A.Y z) (A.D z)) (Icc 0 1):=by
  have X:ContinuousOn (fun z:ℝ=>z) (Icc 0 1):=continuous_id.continuousOn
  have F:ContinuousOn f (Icc 0 1):=continuousOn_const.sub (X.pow 4)
  exact ((X.mul F).mul (A.CD.pow 2)).add (((X.pow 3).const_mul 4).mul (A.C.pow 2))
theorem core_weight_cont(A:RegularCore):ContinuousOn (fun z=>wt z (A.Y z)) (Icc 0 1):=by
  have X:ContinuousOn (fun z:ℝ=>z) (Icc 0 1):=continuous_id.continuousOn
  exact X.mul (A.C.pow 2)
theorem wt_nonneg{z:ℝ}(z0:0≤z)(y:ℝ):0≤wt z y:=by unfold wt;positivity
theorem core_weight_pos(A:RegularCore):0<weight A.Y:=by
  obtain ⟨z,hz,N⟩:=A.nonzero
  have C:=core_weight_cont A
  have w:0<wt z (A.Y z):=by unfold wt;exact mul_pos hz.1 (sq_pos_of_ne_zero N)
  apply intervalIntegral.integral_pos zero_lt_one C
  · intro t ht;exact wt_nonneg ht.1.le (A.Y t)
  · exact ⟨z,⟨hz.1.le,hz.2.le⟩,w⟩

theorem uvBoundary_deriv{Y D:ℝ→ℝ}{z:ℝ}(zp:0<z)(E:HasDerivAt Y (D z) z):
    HasDerivAt (uvBoundary Y) (bare z (Y z) (D z)-reg z (Y z) (D z)) z:=by
  have F:=((hasDerivAt_id' z).pow 4).const_sub 1
  have B:=((F.mul (E.pow 2)).const_mul 2)
  unfold uvBoundary bare reg f
  convert B using 1
  · funext t;simp only [Pi.pow_apply,Pi.mul_apply];ring
  · simp only [Pi.pow_apply,Pi.mul_apply];norm_num;field_simp [zp.ne'] <;>ring
theorem cutoff_equals_reg(A:RegularCore){e:ℝ}(he:e∈Ioo (0:ℝ) 1):
    cutoff A.Y A.D e=∫z in e..1,reg z (A.Y z) (A.D z):=by
  have H:Icc e 1⊆Icc (0:ℝ) 1:=Icc_subset_Icc he.1.le le_rfl
  have Y:=A.C.mono H
  have D:=A.CD.mono H
  have B:ContinuousOn (fun z=>bare z (A.Y z) (A.D z)) (Icc e 1):=by
    have P:∀z∈Icc e 1,z≠0:=fun z hz=>(he.1.trans_le hz.1).ne'
    have X:ContinuousOn (fun z:ℝ=>z) (Icc e 1):=continuous_id.continuousOn
    have F:ContinuousOn f (Icc e 1):=continuousOn_const.sub (X.pow 4)
    exact ((F.div X P).mul (((Y.const_mul 2).add (X.mul D)).pow 2)).sub ((continuousOn_const.div X P).mul (Y.pow 2))
  have R:ContinuousOn (fun z=>reg z (A.Y z) (A.D z)) (Icc e 1):=(core_regular_density A).mono H
  have C:ContinuousOn (uvBoundary A.Y) (Icc e 1):=by
    have X:ContinuousOn (fun z:ℝ=>z) (Icc e 1):=continuous_id.continuousOn
    have F:ContinuousOn f (Icc e 1):=continuousOn_const.sub (X.pow 4)
    exact (F.const_mul 2).mul (Y.pow 2)
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he.2.le C
    (fun z hz=>uvBoundary_deriv (he.1.trans hz.1) (A.deriv_interior z ⟨he.1.trans hz.1,hz.2⟩))
    ((B.sub R).intervalIntegrable_of_Icc he.2.le)
  rw [intervalIntegral.integral_sub (B.intervalIntegrable_of_Icc he.2.le) (R.intervalIntegrable_of_Icc he.2.le)] at I
  have Z:uvBoundary A.Y 1=0:=by simp [uvBoundary,f]
  unfold cutoff
  linarith
theorem actual_BF_renormalization(A:RegularCore):
    Tendsto (cutoff A.Y A.D) (𝓝[>] (0:ℝ)) (𝓝 (energy A.Y A.D)):=by
  have C:=core_regular_density A
  have I:IntegrableOn (fun z=>reg z (A.Y z) (A.D z)) (uIcc (0:ℝ) 1):=by
    rw [uIcc_of_le zero_le_one]
    exact C.integrableOn_Icc
  have C' := intervalIntegral.continuousOn_primitive_interval_left I
  have CC:ContinuousWithinAt (fun e=>∫z in e..1,reg z (A.Y z) (A.D z)) (Icc (0:ℝ) 1) 0:=by
    simpa [uIcc_of_le zero_le_one] using C' 0 left_mem_uIcc
  have L:=CC.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝[Icc (0:ℝ) 1] 0 from by
    apply nhdsWithin_le_iff.mpr
    filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with z hz
    exact ⟨hz.1.le,hz.2.le⟩)
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with e he
  exact (cutoff_equals_reg A he).symm

theorem actual_squareBoundary{Y D:ℝ→ℝ}{z:ℝ}(E:HasDerivAt Y (D z) z):
    HasDerivAt (squareBoundary Y) (sqDensity z (Y z) (D z)+(4/3)*wt z (Y z)-reg z (Y z) (D z)) z:=by
  have F:=((hasDerivAt_id' z).pow 4).const_sub 1
  have Z:=(hasDerivAt_id' z).pow 2
  have B:=((Z.mul F).mul (E.pow 2)).const_mul (2/3)
  unfold squareBoundary sqDensity wt reg f
  apply B.congr_deriv
  simp only [Pi.pow_apply,Pi.mul_apply]
  norm_num <;> ring

theorem squareDensity_nonneg{z:ℝ}(hz:z∈Icc (0:ℝ) 1)(y d:ℝ):
    0 ≤ sqDensity z y d:=by
  have F:0≤f z:=sub_nonneg.mpr (pow_le_one₀ hz.1 hz.2)
  have P:0≤1-z^2:=sub_nonneg.mpr (pow_le_one₀ hz.1 hz.2)
  have Q:0≤8-z^2:=by linarith
  unfold sqDensity
  exact add_nonneg (mul_nonneg (mul_nonneg hz.1 F) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hz.1 _) (by norm_num)) P) Q) (sq_nonneg _))

theorem BF_core_lower(A:RegularCore):(4/3)*weight A.Y≤energy A.Y A.D:=by
  have Y:=A.C;have D:=A.CD
  have X:ContinuousOn (fun z:ℝ=>z) (Icc 0 1):=continuous_id.continuousOn
  have F:ContinuousOn f (Icc 0 1):=continuousOn_const.sub (X.pow 4)
  have C:ContinuousOn (squareBoundary A.Y) (Icc (0:ℝ) 1):=((X.pow 2).mul F |>.mul (Y.pow 2)).const_mul (2/3)
  have B:ContinuousOn (fun z=>sqDensity z (A.Y z) (A.D z)) (Icc (0:ℝ) 1):=
    ((X.mul F).mul ((D.add ((X.mul Y).const_mul (2/3))).pow 2)).add
      ((((((X.pow 3).mul continuousOn_const).mul (continuousOn_const.sub (X.pow 2))).mul (continuousOn_const.sub (X.pow 2))).mul (Y.pow 2)))
  have W:ContinuousOn (fun z=>(4/3)*wt z (A.Y z)) (Icc (0:ℝ) 1):=(core_weight_cont A).const_mul (4/3)
  have R:=core_regular_density A
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one C
    (fun z hz=>actual_squareBoundary (A.deriv_interior z hz))
    (((B.add W).sub R).intervalIntegrable_of_Icc zero_le_one)
  change (∫z in (0:ℝ)..1,((fun z=>sqDensity z (A.Y z) (A.D z)) + (fun z=>(4/3)*wt z (A.Y z))) z-reg z (A.Y z) (A.D z))=_ at I
  rw [intervalIntegral.integral_sub ((B.add W).intervalIntegrable_of_Icc zero_le_one) (R.intervalIntegrable_of_Icc zero_le_one)] at I
  simp only [Pi.add_apply] at I
  rw [intervalIntegral.integral_add (B.intervalIntegrable_of_Icc zero_le_one) (W.intervalIntegrable_of_Icc zero_le_one)] at I
  change (∫z in (0:ℝ)..1,sqDensity z (A.Y z) (A.D z))+(∫z in (0:ℝ)..1,(4/3)*wt z (A.Y z))-(∫z in (0:ℝ)..1,reg z (A.Y z) (A.D z))=_ at I
  rw [intervalIntegral.integral_const_mul] at I
  have z0:squareBoundary A.Y 0=0:=by simp [squareBoundary]
  have z1:squareBoundary A.Y 1=0:=by simp [squareBoundary,f]
  have N:=intervalIntegral.integral_nonneg (μ:=volume) zero_le_one (fun z hz=>squareDensity_nonneg hz (A.Y z) (A.D z))
  unfold weight energy
  linarith

#print axioms BF_core_lower
#print axioms actual_BF_renormalization
end AdS5CFT4.Moduli.BFScreen
