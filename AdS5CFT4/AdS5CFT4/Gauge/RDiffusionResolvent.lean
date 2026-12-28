import AdS5CFT4.Gauge.RadialMoment
import Mathlib.Analysis.Analytic.Constructions

/-! # Genuine neutral Maxwell diffusion: complex regularized radial resolvent
x=H/r, l=sL²/H, p=k²L⁴/H². With Q the radial charge and S=LikE_z, the
original equations are S=x(lQ−(1−x⁴)Q′), S′=−x(lQ′+pQ). Both endpoints
are included in sup norm; the x weight is Maxwell's, not gravity's x³.
Normalize Q(1)=1 and project off the horizon obstruction l+∫x(lQ′+pQ). -/
noncomputable section
namespace AdS5CFT4.Gauge.RDiff
open Complex Set Filter MeasureTheory
open BulkSound (S EndS xM extn ext_val ext_cont rightOp primitive primitive_exact)
open ShearVolterra (Seg)
open RadialMoment (weighted leftW)
open scoped Topology ContDiff
private instance : IsBoundedSMul ℂ EndS := IsBoundedSMul.of_norm_smul_le (fun c X=>ContinuousLinearMap.opNorm_smul_le c X)
abbrev RPars := ℂ × ℂ
def invB:S:=⟨fun x=> ((1+(x:ℝ):ℂ)*(1+((x:ℝ):ℂ)^2))⁻¹,by
  apply Continuous.inv₀;fun_prop
  intro x;apply mul_ne_zero
  · exact_mod_cast (show 1+(x:ℝ)≠0 by linarith [x.property.1])
  · exact_mod_cast (show 1+(x:ℝ)^2≠0 by positivity)⟩
def mBy (g:S):EndS:=ContinuousLinearMap.mul ℂ S g
def fluxOp:EndS:=(mBy invB).comp ((mBy xM).comp (leftW 1)-rightOp 1)
def hOp:EndS:= -(mBy invB).comp (rightOp 0)
def iter (l p:ℂ):EndS:=l•hOp+l•fluxOp+p•(fluxOp.comp primitive)
def regular (l p:ℂ):Prop:=IsUnit (1-iter l p)
def W (l p:ℂ):S:=(Ring.inverse (1-iter l p)) (p•(fluxOp 1))
def Q (l p:ℂ):S:=1+primitive (W l p)
def flux (l p:ℂ):S:=l•W l p+p•Q l p
def ev (l p:ℂ):=l+weighted 1 (flux l p)
theorem fixed {l p:ℂ} (h:regular l p):W l p=l•hOp (W l p)+fluxOp (flux l p) := by
  have D:=congrArg (fun E:EndS=>E (p•(fluxOp 1))) (Ring.mul_inverse_cancel _ h)
  change W l p-iter l p (W l p)=p•fluxOp 1 at D
  change W l p-(l•(hOp (W l p))+l•(fluxOp (W l p))+p•(fluxOp (primitive (W l p))))=p•fluxOp 1 at D
  calc
    W l p=(l•hOp (W l p)+l•fluxOp (W l p)+p•fluxOp (primitive (W l p)))+p•fluxOp 1:=sub_eq_iff_eq_add'.mp D
    _=l•hOp (W l p)+fluxOp (flux l p):=by unfold flux Q;simp only [map_add,map_smul];ext x;simp [mul_add];ring

theorem ev_decompose (l p:ℂ):ev l p=l*(1+weighted 1 (W l p))+p*weighted 1 (Q l p):=by
  unfold ev flux;simp;ring
theorem center:W 0 0=0 ∧ Q 0 0=1 ∧ ev 0 0=0 ∧ regular 0 0:=by
  have z:iter 0 0=0:=by ext X x;change (0:ℂ)*_+0*_+0*_=0;ring
  have v:(0:ℂ)•(fluxOp 1)=(0:S):=by ext x;change (0:ℂ)*_=0;ring
  have w:W 0 0=0:=by rw [W,v,map_zero]
  have u:Q 0 0=1:=by rw [Q,w,map_zero,add_zero]
  refine ⟨w,u,?_,?_⟩
  · simp [ev_decompose]
  · have k:((1:EndS)-iter 0 0)=(1:EndS):=by rw [z];ext X x;change X x-0=X x;exact sub_zero _
    unfold regular;rw [k];exact isUnit_one
theorem unit_near : ∀ᶠ z:RPars in 𝓝 (0,0),regular z.2 z.1 := by
  have c:ContDiffAt ℂ ω (fun z:RPars=>(1:EndS)-iter z.2 z.1) (0,0):=by unfold iter;fun_prop
  exact c.continuousAt.tendsto.eventually ((Units.isOpen (R:=EndS)).mem_nhds (show (1:EndS)-iter 0 0∈{x:EndS|IsUnit x} from center.2.2.2))

theorem sm {z:RPars} (good:regular z.2 z.1):
  ContDiffAt ℂ ω (fun u:RPars=>W u.2 u.1) z ∧ ContDiffAt ℂ ω (fun u:RPars=>Q u.2 u.1) z ∧
  ContDiffAt ℂ ω (fun u:RPars=>ev u.2 u.1) z := by
  have K:ContDiffAt ℂ ω (fun z:RPars=>(1:EndS)-iter z.2 z.1) z:=by unfold iter;fun_prop
  have iu:IsUnit ((1:EndS)-iter z.2 z.1):=good
  have iv0:ContDiffAt ℂ ω (@Ring.inverse EndS _) (↑iu.unit:EndS):=(analyticAt_inverse (A:=EndS) (𝕜:=ℂ) iu.unit).contDiffAt
  rw [iu.unit_spec] at iv0
  have A:=iv0.comp z K
  have force:ContDiffAt ℂ ω (fun u:RPars=>u.1•fluxOp 1) z:=by fun_prop
  have L:ContDiffAt ℂ ω (fun u:RPars=>W u.2 u.1) z:=A.clm_apply force
  have P:ContDiffAt ℂ ω (fun u:RPars=>Q u.2 u.1) z:=by unfold Q;fun_prop
  refine ⟨L,P,?_⟩;simp_rw [ev_decompose];fun_prop

theorem radial {l p:ℂ} (h:regular l p) (x:Seg):
  ((x:ℝ):ℂ)*(l*Q l p x-(1-((x:ℝ):ℂ)^4)*W l p x)=((x:ℝ):ℂ)*ev l p-
    ∫t in (0:ℝ)..(x:ℝ),(t:ℂ)*extn (flux l p) t := by
  have eq:=congrArg (fun f:S=>f x) (fixed h)
  change W l p x=l*(-(invB x*rightOp 0 (W l p) x))+invB x*(xM x*leftW 1 (flux l p) x-rightOp 1 (flux l p) x) at eq
  have n:1+(x:ℝ)≠0:=by linarith [x.property.1]
  have m:1+(x:ℝ)^2≠0:=by positivity
  have nz:(1+((x:ℝ):ℂ))*(1+((x:ℝ):ℂ)^2)≠0:=by exact_mod_cast mul_ne_zero n m
  let X:ℂ:=(x:ℝ)
  have base : (1+X)*(1+X^2)*W l p x= -l*rightOp 0 (W l p) x+X*leftW 1 (flux l p) x-rightOp 1 (flux l p) x := by
    change W l p x=l*(-(((1+X)*(1+X^2))⁻¹*rightOp 0 (W l p) x))+((1+X)*(1+X^2))⁻¹*(X*leftW 1 (flux l p) x-rightOp 1 (flux l p) x) at eq
    have n0:(1+X)*(1+X^2)≠0:=nz
    rw [show l*(-(((1+X)*(1+X^2))⁻¹*rightOp 0 (W l p) x))+((1+X)*(1+X^2))⁻¹*(X*leftW 1 (flux l p) x-rightOp 1 (flux l p) x)=(-l*rightOp 0 (W l p) x+X*leftW 1 (flux l p) x-rightOp 1 (flux l p) x)/((1+X)*(1+X^2)) by ring] at eq
    linear_combination (eq_div_iff n0).mp eq
  have J:=RadialMoment.left_int 1 (flux l p) x
  have C:=RadialMoment.cut 1 (flux l p) x
  simp only [pow_one] at J
  rw [←J,ev,C]
  change X*(l*(1+(X-1)*rightOp 0 (W l p) x)-(1-X^4)*W l p x)=
    X*(l+(X^(1+1)*leftW 1 (flux l p) x+(1-X)*rightOp 1 (flux l p) x))-X^(1+1)*leftW 1 (flux l p) x
  linear_combination -X*(1-X)*base
#print axioms radial
end AdS5CFT4.Gauge.RDiff
