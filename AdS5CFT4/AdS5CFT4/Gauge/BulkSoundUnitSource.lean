import AdS5CFT4.Gauge.BulkSoundSourceJet
import AdS5CFT4.Gauge.BulkSoundEvans

/-! # Genuine nonzero UV source, finite normalizable response and the pole numerator
An independent particular profile solves the *same* projected boundary value
problem with the computed unit-source logarithmic subtraction as forcing.
Only its compatibility moment remains, and at either acoustic centre it is
+1/2, so the sound-mode zero cannot be canceled from the sourced response. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound
open Complex Filter Set
open ShearVolterra (Seg)
open scoped Topology ContDiff

def srcF (c q : ℂ) : S :=
  ((3*c^2-3)•(con (4*dd c q)+(aa c q*dd c q)•xlog)+
  (1-con (3*c^2-3)-xM^2)*(bb c q•(2*xlog+3*xM)+dd c q•(6*xM*xlog+5*xM^2))+
  ((2*I*c*q)•den c-con (3*c^2+2)+3*xM^2)*(con (aa c q)+bb c q•(2*xlog+xM)+dd c q•(3*xM*xlog+xM^2))+
  ((-4-4*I*c*q)•xM+q^2•((con (3*c^4-2*c^2-1)+(c^2-1)•xM+c^2•xM^2)*invPlus))*
    (1+aa c q•xM+bb c q•(xM*xlog)+dd c q•(xM^2*xlog)))*invDen c^3

def sourceSlope (c q : ℂ) : S := (Ring.inverse (1-iter c q)) (project c (srcF c q))
def sourceY (c q : ℂ) := primitive (sourceSlope c q)
def sourceDrive (c q : ℂ) := bFun c q*sourceSlope c q+vFun c q*sourceY c q+srcF c q
def sourceMoment (c q : ℂ) := moment (sourceDrive c q)
def finitePart (c q : ℂ) := sourceY c q VectorShear.zero-
  sourceMoment c q * (profile c q VectorShear.zero) / evans c q

theorem source_val {c q : ℂ} (hg : IsUnit (den c)) (u : Seg) :
    srcF c q u=subR c q u (((u:ℝ):ℂ)*(Real.log u:ℂ))/(g c u)^3 := by
  let t:ℂ:=(u:ℝ)
  have lx : xlog u=t*(Real.log u:ℂ) := by dsimp [xlog,t];push_cast;rfl
  unfold srcF
  simp only [ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,ContinuousMap.one_apply,ContinuousMap.pow_apply,
    show (2:S) u=(2:ℂ) by rfl,show (3:S) u=(3:ℂ) by rfl,show (5:S) u=(5:ℂ) by rfl,show (6:S) u=(6:ℂ) by rfl,
    smul_eq_mul,con,xM,ContinuousMap.coe_mk,den_val,iv_val hg,lx]
  change _=subR c q t (t*(Real.log u:ℂ))/(g c t)^3
  unfold subR subA subB subC;change _=_;dsimp [t,invPlus];ring

theorem source_fixed {c q : ℂ} (ok : good c q) : sourceSlope c q=project c (sourceDrive c q) := by
  have h:=congrArg (fun T : EndS=>T (project c (srcF c q))) (Ring.mul_inverse_cancel _ ok.2)
  change sourceSlope c q-iter c q (sourceSlope c q)=project c (srcF c q) at h
  unfold sourceDrive sourceY;rw [map_add];exact sub_eq_iff_eq_add'.mp h

theorem source_center {c : ℂ} (hc : IsUnit (den c)) : srcF c 0=(-4:ℂ)•w1 c := by
  ext u;rw [source_val hc]
  change _=(-4:ℂ)*(((u:ℝ):ℂ)*(invDen c u)^3)
  rw [iv_val hc];simp [subR,bb,dd,aa,subC];ring

theorem numerator_at_center {c : ℂ} (hs : c^2=1/3) : sourceMoment c 0=1/2 := by
  unfold sourceMoment sourceDrive;rw [(center_coeff hs).1,(center_coeff hs).2,zero_mul,zero_mul,zero_add,zero_add,source_center (sound_good hs).1,map_smul,smul_eq_mul]
  have e:=center_moment hs;unfold h1 at e;rw [(center_actual hs).2.1,mul_one] at e
  rw [e];norm_num

private instance : IsBoundedSMul ℂ EndS := IsBoundedSMul.of_norm_smul_le
  (fun c X=>ContinuousLinearMap.opNorm_smul_le c X)
theorem source_analytic {z : Params} (ok : good z.2 z.1) :
    sm z (fun z=>sourceMoment z.2 z.1) ∧ sm z (fun z=>sourceY z.2 z.1 VectorShear.zero) := by
  have denR : sm z (fun t=>den t.2) := by unfold sm den con alpha;fun_prop
  have vi : sm z (fun t=>invDen t.2) :=
    (analyticAt_inverse (𝕜:=ℂ) ok.1.unit).contDiffAt.comp z denR
  have w1R : sm z (fun z=>w1 z.2) := by unfold sm w1;exact contDiffAt_const.mul (vi.pow _)
  have w2R : sm z (fun z=>w2 z.2) := by unfold sm w2;exact contDiffAt_const.mul (vi.pow _)
  have w3R : sm z (fun z=>w3 z.2) := by unfold sm w3 rMap con;unfold sm at vi;fun_prop
  unfold sm at denR vi w1R w2R w3R ⊢
  have ff : ContDiffAt ℂ ω (fun t : Params=>srcF t.2 t.1) z := by unfold srcF con bb dd aa;fun_prop
  have v : ContDiffAt ℂ ω (fun p : Params=>vFun p.2 p.1) z := by unfold vFun lead alpha;fun_prop
  have b : ContDiffAt ℂ ω (fun p : Params=>bFun p.2 p.1) z := by unfold bFun;fun_prop
  have j : ContDiffAt ℂ ω (fun p : Params=>project p.2) z := by unfold project;fun_prop
  have k : ContDiffAt ℂ ω (fun p : Params=>(1:EndS)-iter p.2 p.1) z := by unfold iter;fun_prop
  have iu : IsUnit ((1:EndS)-iter z.2 z.1):=ok.2
  have iv : ContDiffAt ℂ ω (@Ring.inverse EndS _) (↑iu.unit:EndS) :=
    (analyticAt_inverse (A:=EndS) (𝕜:=ℂ) iu.unit).contDiffAt
  rw [iu.unit_spec] at iv
  have gi := iv.comp z k
  have d : ContDiffAt ℂ ω (fun t : Params=>sourceSlope t.2 t.1) z := gi.clm_apply (j.clm_apply ff)
  have y : ContDiffAt ℂ ω (fun t : Params=>sourceY t.2 t.1) z := primitive.contDiff.contDiffAt.comp z d
  constructor
  · unfold sourceMoment sourceDrive;fun_prop
  · exact (ContinuousMap.evalCLM ℂ VectorShear.zero).contDiff.contDiffAt.comp z y

#print axioms source_fixed
#print axioms numerator_at_center
#print axioms source_analytic
end AdS5CFT4.Gauge.BulkSound
