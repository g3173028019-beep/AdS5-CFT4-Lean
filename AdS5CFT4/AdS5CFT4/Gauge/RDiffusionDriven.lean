import AdS5CFT4.Gauge.RDiffusionElectricJet
import AdS5CFT4.Gauge.RDiffusionPhysical

/-! # Real two-ended driven Maxwell problem, including logarithmic UV renormalization
The subtraction solves the original (not a fitted) Maxwell equation up to
the known continuous residual. The inhomogeneous resolvent cancels it.
Compatibility uniquely fixes the horizon amplitude off the true source-free
pole. The radial finite-part readout is measured from the same solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.RDiff
open Complex Filter Set MeasureTheory
open BulkSound (S EndS extn ext_val ext_cont primitive primitive_exact rightOp xM)
open RadialMoment (weighted leftW)
open ShearVolterra (Seg)
open scoped Topology ContDiff

def drivenW (l p:ℂ):S:=(Ring.inverse (1-iter l p)) (fluxOp (remF l p))
def drivenQ (l p:ℂ):S:=primitive (drivenW l p)
def drivenF (l p:ℂ):S:=l•drivenW l p+p•drivenQ l p+remF l p
def drivenE (l p:ℂ):=weighted 1 (drivenF l p)
def amplitude (l p:ℂ):= -drivenE l p/ev l p
def finite (l p:ℂ):=drivenQ l p VectorShear.zero+amplitude l p*Q l p VectorShear.zero

theorem dfix {l p:ℂ} (h:regular l p):drivenW l p=l•hOp (drivenW l p)+fluxOp (drivenF l p):=by
  have e:=congrArg (fun E:EndS=>E (fluxOp (remF l p))) (Ring.mul_inverse_cancel _ h)
  change drivenW l p-(l•hOp (drivenW l p)+l•fluxOp (drivenW l p)+p•fluxOp (primitive (drivenW l p)))=fluxOp (remF l p) at e
  calc
    drivenW l p=(l•hOp (drivenW l p)+l•fluxOp (drivenW l p)+p•fluxOp (primitive (drivenW l p)))+fluxOp (remF l p):=sub_eq_iff_eq_add'.mp e
    _=l•hOp (drivenW l p)+fluxOp (drivenF l p):=by unfold drivenF drivenQ;simp only [map_add,map_smul];abel

theorem reg_source {l p:ℂ} (h:regular l p) (x:Seg):
    ((x:ℝ):ℂ)*(l*drivenQ l p x-(1-((x:ℝ):ℂ)^4)*drivenW l p x)=
      ((x:ℝ):ℂ)*drivenE l p-momentTo (drivenF l p) x:=by
  let X:ℂ:=(x:ℝ)
  have n:1+(x:ℝ)≠0:=by linarith [x.property.1]
  have m:1+(x:ℝ)^2≠0:=by positivity
  have nz:(1+X)*(1+X^2)≠0:=by dsimp [X];apply mul_ne_zero <;> first | exact_mod_cast n | exact_mod_cast m
  have r:=congrArg (fun f:S=>f x) (dfix h)
  change drivenW l p x=l*(-(((1+X)*(1+X^2))⁻¹*rightOp 0 (drivenW l p) x))+((1+X)*(1+X^2))⁻¹*(X*leftW 1 (drivenF l p) x-rightOp 1 (drivenF l p) x) at r
  rw [show l*(-(((1+X)*(1+X^2))⁻¹*rightOp 0 (drivenW l p) x))+((1+X)*(1+X^2))⁻¹*(X*leftW 1 (drivenF l p) x-rightOp 1 (drivenF l p) x)=
    (-l*rightOp 0 (drivenW l p) x+X*leftW 1 (drivenF l p) x-rightOp 1 (drivenF l p) x)/((1+X)*(1+X^2)) by ring] at r
  have b:=(eq_div_iff nz).mp r
  have J:=RadialMoment.left_int 1 (drivenF l p) x
  simp only [pow_one] at J
  unfold drivenE momentTo;rw [←J,RadialMoment.cut 1 (drivenF l p) x]
  change X*(l*((X-1)*rightOp 0 (drivenW l p) x)-(1-X^4)*drivenW l p x)=_
  change _=X*(X^(1+1)*leftW 1 (drivenF l p) x+(1-X)*rightOp 1 (drivenF l p) x)-X^(1+1)*leftW 1 (drivenF l p) x
  linear_combination -X*(1-X)*b

theorem center_source : drivenE 0 0= -1 := by
  have e:drivenF 0 0=remF 0 0:=by ext x;change (0:ℂ)*_+0*_+_=_;ring
  rw [drivenE,e,origin_jet_moment]
theorem sourced_sm {z:RPars} (r:regular z.2 z.1) :
    ContDiffAt ℂ ω (fun a:RPars=>drivenE a.2 a.1) z ∧ ContDiffAt ℂ ω (fun a:RPars=>drivenQ a.2 a.1 VectorShear.zero) z := by
  have K:ContDiffAt ℂ ω (fun u:RPars=>(1:EndS)-iter u.2 u.1) z:=by unfold iter;fun_prop
  have iu:IsUnit ((1:EndS)-iter z.2 z.1):=r
  have iv:ContDiffAt ℂ ω (@Ring.inverse EndS _) (↑iu.unit:EndS):=(analyticAt_inverse (A:=EndS) (𝕜:=ℂ) iu.unit).contDiffAt
  rw [iu.unit_spec] at iv
  have conS (t:ℂ):con t=t•(1:S):=by ext x;change t=t*1;ring
  have c:ContDiffAt ℂ ω (fun a:RPars=>remF a.2 a.1) z:=by unfold remF;simp_rw [conS];fun_prop
  have A:=iv.comp z K
  have force:ContDiffAt ℂ ω (fun a:RPars=>fluxOp (remF a.2 a.1)) z:=fluxOp.contDiff.contDiffAt.comp z c
  have w:ContDiffAt ℂ ω (fun a:RPars=>drivenW a.2 a.1) z:=A.clm_apply force
  have q:ContDiffAt ℂ ω (fun a:RPars=>drivenQ a.2 a.1) z:=primitive.contDiff.contDiffAt.comp _ w
  constructor
  · unfold drivenE drivenF;fun_prop
  · exact (ContinuousMap.evalCLM ℂ VectorShear.zero).contDiff.contDiffAt.comp _ q
#print axioms reg_source
#print axioms center_source
end AdS5CFT4.Gauge.RDiff
