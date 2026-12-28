import AdS5CFT4.Gauge.RDiffusionResolvent
import AdS5CFT4.Gauge.BulkSoundSourceJet

/-! # Unit electric boundary source and the four-dimensional current logarithm
A nonzero S(0) forces Q to contain −log x; this is absent for a QNM.
Subtract the first three log terms from the actual Maxwell density.
The original residual divided by x is now continuous at both endpoints.
Its weighted origin moment is −1, so the sourced retarded response
cannot cancel the source-free diffusion denominator. -/
noncomputable section
namespace AdS5CFT4.Gauge.RDiff
open Complex Set Filter MeasureTheory
open RadialMoment (weighted)
open BulkSound (S xM xlog extn)
open ShearVolterra (Seg)
open scoped Topology ContDiff
def bcoef (l p:ℂ):= -(3*l^2+p)/4
def rawQ (l p u z:ℂ):= -z-l*u*z+bcoef l p*u^2*z
def rawD (l p u z:ℂ):= -1/u-l*(z+1)+bcoef l p*u*(2*z+1)
def rawDD (l p u z:ℂ):=1/u^2-l/u+bcoef l p*(2*z+3)
def jet (l p:ℂ) (x:ℝ):=rawQ l p x (Real.log x)
def jetD (l p:ℂ) (x:ℝ):=rawD l p x (Real.log x)
def je (l p:ℂ) (x:ℝ):=(x:ℂ)*(l*jet l p x-(1-(x:ℂ)^4)*jetD l p x)

def remainder (l p u v:ℂ):=l^2+p-4*u^2-(3*l^3+l*p)*u/2-6*l*u^3-(6*l^2+2*p)*u^4+
  v*(-(15*l^3+9*l*p)/4-(3*l^2*p+p^2)*u/4-5*l*u^2-(9*l^2+3*p)*u^3)
def con (x:ℂ):S:=ContinuousMap.const _ x
def remF (l p:ℂ):S:=con (l^2+p)-con 4*xM^2-((3*l^3+l*p)/2)•xM-(6*l)•xM^3-(6*l^2+2*p)•xM^4+
  xlog*(con (-(15*l^3+9*l*p)/4)-((3*l^2*p+p^2)/4)•xM-(5*l)•xM^2-(9*l^2+3*p)•xM^3)

theorem rem_value (l p:ℂ) (x:Seg):remF l p x=remainder l p x (((x:ℝ):ℂ)*(Real.log x:ℂ)) := by
  change _=remainder l p _ _
  simp [remF,con,xM,xlog,remainder];push_cast;ring

theorem raw_residual {u:ℂ} (n:u≠0) (l p z:ℂ) :
    l*rawQ l p u z-(1-u^4)*rawD l p u z+
      u*(l*rawD l p u z+4*u^3*rawD l p u z-(1-u^4)*rawDD l p u z)+
      u*(l*rawD l p u z+p*rawQ l p u z)=u*remainder l p u (u*z) := by
  unfold rawQ rawD rawDD bcoef remainder;field_simp [n];ring

theorem jet_der {t:ℝ} (pt:0<t) (l p:ℂ):HasDerivAt (jet l p) (jetD l p t) t ∧
    HasDerivAt (jetD l p) (rawDD l p t (Real.log t)) t:=by
  have n:(t:ℂ)≠0:=ofReal_ne_zero.mpr pt.ne'
  have U : HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 t:=(hasDerivAt_id' t).ofReal_comp
  have L := (Real.hasDerivAt_log pt.ne').ofReal_comp
  constructor
  · apply ((L.neg.sub (((U.const_mul l).mul L))).add (((U.pow 2).const_mul (bcoef l p)).mul L)).congr_deriv
    unfold jetD rawD;push_cast;simp only [Pi.pow_apply,Pi.mul_apply];field_simp [n] <;> ring
  · apply ((((hasDerivAt_const t (-1:ℂ)).fun_div U n).sub ((L.add_const 1).const_mul l)).add
      ((U.const_mul (bcoef l p)).mul ((L.const_mul 2).add_const 1))).congr_deriv
    unfold rawDD;push_cast;field_simp [n] <;> ring

theorem je_der {t:ℝ} (pt:0<t) (l p:ℂ):
    HasDerivAt (je l p) ((t:ℂ)*(remainder l p t ((t:ℂ)*(Real.log t:ℂ))-l*jetD l p t-p*jet l p t)) t := by
  have U : HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 t:=(hasDerivAt_id' t).ofReal_comp
  obtain ⟨q,d⟩:=jet_der pt l p
  apply (U.mul ((q.const_mul l).sub (((hasDerivAt_const t (1:ℂ)).sub (U.pow 4)).mul d))).congr_deriv
  simp only [Pi.pow_apply,Pi.sub_apply,Pi.mul_apply]
  unfold jet jetD;linear_combination raw_residual (ofReal_ne_zero.mpr pt.ne') l p (Real.log t)

theorem origin_jet_moment : weighted 1 (remF 0 0)= -1 := by
  rw [RadialMoment.weighted_int]
  have eq: ∀t∈uIcc (0:ℝ) 1,(t:ℂ)^1*extn (remF 0 0) t=(-4:ℂ)*((t:ℂ)^3*extn (1:S) t):=by
    intro t h;rw [uIcc_of_le zero_le_one] at h;let x:Seg:=⟨t,h⟩
    rw [show t=(x:ℝ) by rfl,BulkSound.ext_val,rem_value]
    simp [remainder,BulkSound.extn];ring
  rw [intervalIntegral.integral_congr eq,intervalIntegral.integral_const_mul,←RadialMoment.weighted_int,RadialMoment.weighted_one];norm_num

def jetFluxReg (l p u z:ℂ):=1+l*u-u^4-l*u^5+(3*l^2+p)*(u^2-u^6)/4+
  z*((l^2+p)*u/2-(3*l^3+l*p)*u^2/4-l*u^4-(3*l^2+p)*u^5/2)
theorem je0 (l p:ℂ):Tendsto (je l p) (𝓝[>] 0) (𝓝 1) := by
  have C:Continuous (fun t:ℝ=>jetFluxReg l p t ((t*Real.log t:ℝ):ℂ)):=by unfold jetFluxReg;fun_prop
  have eq:∀ᶠ t:ℝ in 𝓝[>] 0,jetFluxReg l p t ((t*Real.log t:ℝ):ℂ)=je l p t:=by
    filter_upwards [self_mem_nhdsWithin] with t pos;change 0<t at pos
    unfold jetFluxReg je jet jetD rawD rawQ bcoef;push_cast;field_simp [ofReal_ne_zero.mpr pos.ne'];ring
  simpa [jetFluxReg] using (C.continuousAt.continuousWithinAt (s:=Ioi 0)).tendsto.congr' eq
#print axioms je_der
#print axioms origin_jet_moment
#print axioms je0
end AdS5CFT4.Gauge.RDiff
