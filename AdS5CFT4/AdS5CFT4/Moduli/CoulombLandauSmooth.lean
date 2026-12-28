import AdS5CFT4.Moduli.CoulombBlockOperators
import AdS5CFT4.Gauge.RealForm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! Actual smooth four-coordinate fields and derivatives used by
the original Coulomb W magnetic Hessian. Use the same continuum
Chart as the rest of the gauge lane, not independently assigned
first and second derivatives. -/
noncomputable section
namespace AdS5CFT4.Moduli.LandauW
open Gauge Matrix Complex
open scoped ContDiff

def const(z:ℂ):Smooth:=algebraMap ℂ Smooth z
def realProjection(i:Space):Point→L[ℝ]ℝ:=ContinuousLinearMap.proj i
def coordProjection(i:Space):Point→L[ℝ]ℂ:=Complex.ofRealCLM.comp (realProjection i)
def coord(i:Space):Smooth:=⟨coordProjection i,by change ContDiff ℝ ∞ (coordProjection i);exact (coordProjection i).contDiff⟩
theorem coord_read(i:Space)(p:Point):(coord i).val p=(p i:ℂ):=rfl

theorem coord_deriv(μ i:Space):continuum.partialD μ (coord i)=if i=μ then 1 else 0:=by
  ext p
  change fderiv ℝ (coordProjection i) p (direction μ)=_
  rw [(coordProjection i).hasFDerivAt.fderiv]
  by_cases h:i=μ
  · subst i; simp [coordProjection,realProjection,direction]
  · simp [h,coordProjection,realProjection,direction,Pi.single_apply]

def expS(f:Smooth):Smooth:=⟨fun p=>Complex.exp (f.val p),by change ContDiff ℝ ∞ (fun p=>Complex.exp (f.val p));exact (show ContDiff ℝ ∞ f.val from f.property).cexp⟩
theorem expS_read(f:Smooth)(p:Point):(expS f).val p=Complex.exp (f.val p):=rfl
theorem actual_exp_deriv(μ:Space)(f:Smooth):continuum.partialD μ (expS f)=expS f*continuum.partialD μ f:=by
  ext p
  change fderiv ℝ (fun p=>Complex.exp (f.val p)) p (direction μ)=Complex.exp (f.val p)*fderiv ℝ f.val p (direction μ)
  have h:HasFDerivAt f.val (fderiv ℝ f.val p) p:=((show ContDiff ℝ ∞ f.val from f.property).differentiable (by simp) p).hasFDerivAt
  rw [h.cexp.fderiv]
  rfl

def weights(B ε:ℝ)(i:Space):ℝ:=if i=1∨i=2 then B/2 else ε
def gaussLog(B ε:ℝ):Smooth:=∑ i:Space,const (-(weights B ε i:ℂ)/2)*coord i^2
def packet(B ε:ℝ):Smooth:=expS (gaussLog B ε)

theorem actual_gauss_log_deriv(B ε:ℝ)(μ:Space):
    continuum.partialD μ (gaussLog B ε)=const (-(weights B ε μ:ℂ))*coord μ:=by
  unfold gaussLog
  rw [map_sum]
  simp only [const,pow_two,continuum.leibniz,d_constant,zero_mul,zero_add,coord_deriv]
  calc
    _=∑i:Space,if i=μ then const (-(weights B ε i:ℂ))*coord i else 0:=by
      apply Finset.sum_congr rfl;intro i _;by_cases h:i=μ
      · subst i
        have hh:const (-(weights B ε μ:ℂ)/2)+const (-(weights B ε μ:ℂ)/2)=const (-(weights B ε μ:ℂ)):=by
          unfold const;rw [←map_add];congr 1;ring
        simp only [if_pos rfl]
        change const (-(weights B ε μ:ℂ)/2)*(1*coord μ+coord μ*1)=const (-(weights B ε μ:ℂ))*coord μ
        rw [←hh];ring
      · simp [h]
    _=_:=by simp [const]

theorem actual_packet_deriv(B ε:ℝ)(μ:Space):
    continuum.partialD μ (packet B ε)=const (-(weights B ε μ:ℂ))*coord μ*packet B ε:=by
  rw [packet,actual_exp_deriv,actual_gauss_log_deriv]
  ring

theorem packet_value(B ε:ℝ)(p:Point):(packet B ε).val p=(Real.exp (∑i:Space,-weights B ε i*(p i)^2/2):ℂ):=by
  unfold packet expS
  change Complex.exp ((gaussLog B ε).val p)=_
  rw [Complex.ofReal_exp]
  congr 1
  change (ev p) (gaussLog B ε)=_
  unfold gaussLog
  simp only [map_sum,map_mul,map_pow,Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_ofNat]
  apply Finset.sum_congr rfl
  intro i _
  change (-(weights B ε i:ℂ)/2)*(p i:ℂ)^2=-(weights B ε i:ℂ)*(p i:ℂ)^2/2
  ring
#print axioms coord_deriv
#print axioms actual_exp_deriv
#print axioms actual_packet_deriv
#print axioms packet_value
end AdS5CFT4.Moduli.LandauW
