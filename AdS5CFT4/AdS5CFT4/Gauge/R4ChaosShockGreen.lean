import AdS5CFT4.Gauge.R4ChaosFrame
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Local corrected W⁴ planar *one-dimensional* shock (uniform
along two spatial coordinates). Input arXiv:1811.09641 Eq3.36--3.37:
(∂z²−6H²)h0 is a sheet-local delta source;
(∂z²−6H²)h1=42H² h0 away from its source. Demonstrate the true
unit-source Green function and its first correction. This is not a
3D spherical point-source Green function. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Chaos
open Real Set Filter MeasureTheory
open scoped Topology Interval
def m0(H:ℝ):ℝ:=sqrt 6*H
def mass(H γ:ℝ):ℝ:=m0 H*sqrt (1+7*γ)
theorem mass_sq {H γ:ℝ}(hc:0≤1+7*γ):
    mass H γ^2=6*H^2+42*γ*H^2:=by
  unfold mass m0
  rw [mul_pow,mul_pow,sq_sqrt hc,sq_sqrt (by norm_num:0≤(6:ℝ))]
  ring
theorem actual_mass_jet(H:ℝ):
    mass H 0=m0 H∧HasDerivAt (mass H) ((7/2)*m0 H) 0:=by
  constructor
  · norm_num [mass]
  · have A:HasDerivAt (fun t:ℝ=>1+7*t) 7 0:=by
      convert ((hasDerivAt_id' (0:ℝ)).const_mul 7).const_add 1 using 1 <;>ring
    have B:=((A.sqrt (by norm_num)).const_mul (m0 H))
    convert B using 1
    · rfl
    · norm_num;ring

def side(m s z:ℝ):ℝ:=exp (s*m*z)/(2*m)
def sideD(m s z:ℝ):ℝ:=s*m*side m s z
theorem side_jet {m:ℝ}(hm:0<m)(s z:ℝ):
    HasDerivAt (side m s) (sideD m s z) z ∧
    HasDerivAt (sideD m s) ((s*m)^2*side m s z) z:=by
  have J:=(((hasDerivAt_id' z).const_mul (s*m)).exp.div_const (2*m))
  have D:HasDerivAt (side m s) (sideD m s z) z:=by
    convert J using 1
    · rfl
    · unfold sideD side;field_simp [hm.ne'] <;>ring
  refine ⟨D,?_⟩
  convert D.const_mul (s*m) using 1
  · rfl
  · unfold sideD;ring
def wr (m s:ℝ)(a b:ℝ→ℝ)(z:ℝ):ℝ:=
    sideD m s z*a z-side m s z*b z
def testD (m s:ℝ)(a c:ℝ→ℝ)(z:ℝ):ℝ:=
    side m s z*(m^2*a z-c z)
theorem actual_work {m s z:ℝ}(hm:0<m)(hs:s^2=1){a b c:ℝ→ℝ}
    (A:HasDerivAt a (b z) z)(B:HasDerivAt b (c z) z):
    HasDerivAt (wr m s a b) (testD m s a c z) z:=by
  have G:=side_jet hm s z
  have J:=(G.2.fun_mul A).sub (G.1.fun_mul B)
  convert J using 1
  · rfl
  · unfold testD
    rw [mul_pow,hs,one_mul]
    ring

theorem actual_sheet_source {m R:ℝ}(hm:0<m)(hR:0<R)
    (a b c:ℝ→ℝ)(A:∀z∈Icc (-R) R,HasDerivAt a (b z) z)
    (B:∀z∈Icc (-R) R,HasDerivAt b (c z) z)
    (C:ContinuousOn c (Icc (-R) R))
    (a0:a (-R)=0)(a1:a R=0)(b0:b (-R)=0)(b1:b R=0):
    (∫z in (-R)..0,side m 1 z*(m^2*a z-c z))+
    (∫z in (0:ℝ)..R,side m (-1) z*(m^2*a z-c z))=a 0:=by
  have I0:Icc (-R) 0⊆Icc (-R) R:=Icc_subset_Icc_right hR.le
  have I1:Icc 0 R⊆Icc (-R) R:=Icc_subset_Icc_left (by linarith)
  have Ca:ContinuousOn a (Icc (-R) R):=fun z hz=>(A z hz).continuousAt.continuousWithinAt
  have cs (s:ℝ):Continuous (side m s):=by unfold side;fun_prop
  have Ct (s:ℝ):ContinuousOn (testD m s a c) (Icc (-R) R):=
    (cs s).continuousOn.mul ((Ca.const_mul _).sub C)
  have P0:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:= -R) (b:=0) (f:=wr m 1 a b) (f':=testD m 1 a c)
    (fun z hz=>actual_work hm (s:=1) (by norm_num)
      (A z (I0 (by simpa [uIcc_of_le (show -R≤0 by linarith)] using hz)))
      (B z (I0 (by simpa [uIcc_of_le (show -R≤0 by linarith)] using hz))))
    (((Ct 1).mono I0).intervalIntegrable_of_Icc (by linarith))
  have P1:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=R) (f:=wr m (-1) a b) (f':=testD m (-1) a c)
    (fun z hz=>actual_work hm (s:= -1) (by norm_num)
      (A z (I1 (by simpa [uIcc_of_le hR.le] using hz)))
      (B z (I1 (by simpa [uIcc_of_le hR.le] using hz))))
    (((Ct (-1)).mono I1).intervalIntegrable_of_Icc hR.le)
  change (∫z in (-R)..0,testD m 1 a c z)+(∫z in (0:ℝ)..R,testD m (-1) a c z)=_
  rw [P0,P1]
  unfold wr sideD side
  rw [a0,a1,b0,b1]
  norm_num
  field_simp [hm.ne'] <;>ring

/-- Literal order-γ perturbation of the exponentially decaying shock
profile, choosing its horizon-normalized amplitude as in the paper. -/
def h0(H z:ℝ):ℝ:=exp (-m0 H*z)
def h1(H z:ℝ):ℝ:= -(7/2)*m0 H*z*h0 H z
def h0D(H z:ℝ):ℝ:= -m0 H*h0 H z
def h1D(H z:ℝ):ℝ:= -(7/2)*m0 H*(1-m0 H*z)*h0 H z
theorem actual_shock_first_jet (H z:ℝ):
    HasDerivAt (h0 H) (h0D H z) z ∧
    HasDerivAt (h1 H) (h1D H z) z ∧
    HasDerivAt (h0D H) (6*H^2*h0 H z) z ∧
    HasDerivAt (h1D H) (6*H^2*h1 H z+42*H^2*h0 H z) z:=by
  have M:m0 H^2=6*H^2:=by unfold m0;rw [mul_pow,sq_sqrt (by norm_num:0≤(6:ℝ))]
  have A:HasDerivAt (h0 H) (h0D H z) z:=by
    convert ((hasDerivAt_id' z).const_mul (-m0 H)).exp using 1
    · funext x;unfold h0;congr 1
    · simp [h0D,h0];ring
  refine ⟨A,?_,?_,?_⟩
  · have J:=((hasDerivAt_id' z).const_mul (-(7/2)*m0 H)).fun_mul A
    convert J using 1
    · rfl
    · unfold h1D h0D;ring
  · convert A.const_mul (-m0 H) using 1
    · rfl
    · unfold h0D;linear_combination -(h0 H z)*M
  · have J:=(((((hasDerivAt_id' z).const_mul (m0 H)).const_sub 1).const_mul (-(7/2)*m0 H)).fun_mul A)
    convert J using 1
    · rfl
    · unfold h1 h0D
      linear_combination (-(7*h0 H z)+(7/2)*m0 H*z*h0 H z)*M

theorem actual_exponential_perturbation (H z:ℝ):
    HasDerivAt (fun γ=>exp (-mass H γ*z)) (h1 H z) 0:=by
  have J:=(((actual_mass_jet H).2.neg).mul_const z).exp
  convert J using 1
  simp only [Pi.neg_apply,(actual_mass_jet H).1]
  unfold h1 h0;ring
#print axioms actual_mass_jet
#print axioms actual_sheet_source
#print axioms actual_shock_first_jet
#print axioms actual_exponential_perturbation
end AdS5CFT4.Gauge.R4Chaos
