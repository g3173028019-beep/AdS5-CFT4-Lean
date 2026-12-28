import AdS5CFT4.Gauge.RadialRatio
import Mathlib.Analysis.Analytic.Constructions
/-! Neutral black D3 transverse Maxwell, x=H/r, l=s L²/H,
p=k² L⁴/H². Horizon-normalized bulk profile A=1−∫_x^1 W,
A'=W. The additional spatial momentum term has the same bounded
x/y average as the homogeneous Maxwell term. This is a two-
complex-parameter actual closed-interval resolvent. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticPhoton
open Complex Filter Set
open BulkSound (S EndS xM extn ext_val ext_cont rightOp primitive primitive_exact)
open ShearVolterra (Seg)
open scoped Topology ContDiff
private instance : IsBoundedSMul ℂ EndS := IsBoundedSMul.of_norm_smul_le
  (fun c X=>ContinuousLinearMap.opNorm_smul_le c X)
abbrev Par := ℂ × ℂ
def invB:S:=⟨fun x=> ((1+(x:ℝ):ℂ)*(1+((x:ℝ):ℂ)^2))⁻¹,by
  apply Continuous.inv₀;fun_prop
  intro x;apply mul_ne_zero
  · exact_mod_cast (show 1+(x:ℝ)≠0 by linarith [x.property.1])
  · exact_mod_cast (show 1+(x:ℝ)^2≠0 by positivity)⟩
def mulB:EndS:=ContinuousLinearMap.mul ℂ S invB
def timeKernel:EndS:= -mulB.comp (rightOp 0+RadialRatio.op 1)
def momentumOp:EndS:= -mulB.comp (RadialRatio.op 1)
def momentumKernel:EndS:=momentumOp.comp primitive
def iter(z:Par):EndS:=z.1•timeKernel+z.2•momentumKernel
def drive(z:Par):S:=z.1•invB+z.2•momentumOp 1
def good(z:Par):Prop:=IsUnit (1-iter z)
def slope(z:Par):S:=Ring.inverse (1-iter z) (drive z)
def profile(z:Par):S:=1+primitive (slope z)
def source(z:Par):ℂ:=profile z VectorShear.zero

theorem fixed {z:Par}(h:good z):slope z=z.1•invB+z.1•timeKernel (slope z)+z.2•momentumOp (profile z):=by
  have D:=congrArg (fun A:EndS=>A (drive z)) (Ring.mul_inverse_cancel (1-iter z) h)
  change slope z-iter z (slope z)=drive z at D
  have T:=sub_eq_iff_eq_add.mp D
  calc
    _=drive z+iter z (slope z):=T
    _=(z.1•invB+z.2•momentumOp 1)+(z.1•timeKernel (slope z)+z.2•momentumOp (primitive (slope z))):=rfl
    _=_:=by
      rw [profile,map_add]
      ext x
      change z.1*invB x+z.2*momentumOp 1 x+
        (z.1*timeKernel (slope z) x+z.2*momentumOp (primitive (slope z)) x)=
        z.1*invB x+z.1*timeKernel (slope z) x+
          z.2*(momentumOp 1 x+momentumOp (primitive (slope z)) x)
      ring

theorem good_zero:good (0,0):=by
  have E:(1:EndS)-iter (0,0)=1:=by
    ext W x;change W x-((0:ℂ)*timeKernel W x+0*momentumKernel W x)=W x;ring
  rw [good,E];exact isUnit_one
theorem slope_zero:slope (0,0)=0:=by
  have D:drive (0,0)=0:=by ext x;change (0:ℂ)*invB x+0*momentumOp 1 x=0;ring
  rw [slope,D,map_zero]
theorem profile_zero:profile (0,0)=1:=by simp [profile,slope_zero]
theorem source_zero:source (0,0)=1:=by simp [source,profile_zero]
theorem iter_smooth(z:Par):ContDiffAt ℂ ω (fun u=>(1:EndS)-iter u) z:=by unfold iter;fun_prop
theorem near_good:∀ᶠ z:Par in 𝓝 (0,0),good z:=
  (iter_smooth (0,0)).continuousAt.tendsto.eventually
    ((Units.isOpen (R:=EndS)).mem_nhds (show (1:EndS)-iter (0,0)∈{x:EndS|IsUnit x} from good_zero))

theorem slope_smooth {z:Par}(h:good z):ContDiffAt ℂ ω slope z:=by
  let u:IsUnit ((1:EndS)-iter z):=h
  have A:ContDiffAt ℂ ω (@Ring.inverse EndS _) (↑u.unit:EndS):=
    (analyticAt_inverse (A:=EndS) (𝕜:=ℂ) u.unit).contDiffAt
  rw [u.unit_spec] at A
  have D:ContDiffAt ℂ ω drive z:=by unfold drive;fun_prop
  exact (A.comp z (iter_smooth z)).clm_apply D

theorem profile_smooth {z:Par}(h:good z):ContDiffAt ℂ ω profile z:=by
  unfold profile
  exact contDiffAt_const.add (primitive.contDiff.contDiffAt.comp z (slope_smooth h))
theorem source_smooth {z:Par}(h:good z):ContDiffAt ℂ ω source z:=by
  change ContDiffAt ℂ ω ((ContinuousMap.evalCLM ℂ VectorShear.zero : S→L[ℂ]ℂ) ∘ profile) z
  exact (ContinuousMap.evalCLM ℂ VectorShear.zero).contDiff.contDiffAt.comp z (profile_smooth h)

theorem actual_source_near:∀ᶠ z:Par in 𝓝 (0,0),good z ∧ source z≠0 ∧ ‖slope z‖≤1:=by
  have D:ContinuousAt (fun z=>‖slope z‖) (0,0):=(slope_smooth good_zero).continuousAt.norm
  have F:∀ᶠ z:Par in 𝓝 (0,0),‖slope z‖<(1:ℝ):=
    D.eventually_lt (continuousAt_const (y:=(1:ℝ))) (by rw [slope_zero,norm_zero];norm_num)
  have N:∀ᶠ z:Par in 𝓝 (0,0),source z≠0:=
    (source_smooth good_zero).continuousAt.eventually_ne (show source (0,0)≠0 by rw [source_zero];exact one_ne_zero)
  filter_upwards [near_good,N,F] with z hg hs hn
  exact ⟨hg,hs,hn.le⟩

#print axioms fixed
#print axioms actual_source_near
#print axioms slope_smooth
end AdS5CFT4.Gauge.MagneticPhoton
