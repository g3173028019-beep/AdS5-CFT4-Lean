import AdS5CFT4.Gauge.RadialRatio
/-! Closed interval matrix Volterra inverse. Mathematical part
of the unequal-charge optical problem: three independent source
directions and genuine bounded radial averages, not three separately
guessed scalar profiles. Physical matrix/jet binding separate.
The previous scalar interval-integral operators are reused. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUOptical.Volterra
open Complex Filter Set
open BulkSound (S EndS rightOp primitive)
open ShearVolterra (Seg)
open scoped Topology ContDiff BigOperators
abbrev I:=Fin 3
abbrev V:=I→ℂ
abbrev VS:=I→S
abbrev MS:=I→I→S
abbrev End:=VS→L[ℂ] VS
abbrev SeedMap:=V→L[ℂ] VS
abbrev ReadMap:=VS→L[ℂ] V
abbrev EndV:=V→L[ℂ] V
def mBy (g:S):EndS:=ContinuousLinearMap.mul ℂ S g
def act(M:MS):End:=ContinuousLinearMap.pi (fun i=>∑j:I,(mBy (M i j)).comp (ContinuousLinearMap.proj j))
def scale(g:S):End:=ContinuousLinearMap.pi (fun i=>(mBy g).comp (ContinuousLinearMap.proj i))
def compwise (L:EndS):End:=ContinuousLinearMap.pi (fun i=>L.comp (ContinuousLinearMap.proj i))
def constV:SeedMap:=ContinuousLinearMap.pi (fun i=>((1:ℂ→L[ℂ]ℂ).smulRight (1:S)).comp (ContinuousLinearMap.proj i))
def read(x:Seg):ReadMap:=ContinuousLinearMap.pi (fun i=>(ContinuousMap.evalCLM ℂ x).comp (ContinuousLinearMap.proj i))
theorem act_apply(M:MS)(X:VS)(i:I)(u:Seg):
    act M X i u=∑j:I,M i j u*X j u:=by
  unfold act mBy
  norm_num [Fin.sum_univ_three]
theorem scalar_apply(g:S)(X:VS)(i:I)(u:Seg):scale g X i u=g u*X i u:=by rfl
theorem compwise_apply(L:EndS)(X:VS)(i:I):compwise L X i=L (X i):=by rfl
theorem constant_apply(a:V)(i:I)(u:Seg):constV a i u=a i:=by
  simp [constV]
theorem read_apply(x:Seg)(X:VS)(i:I):read x X i=X i x:=by rfl
theorem read_const(x:Seg): (read x).comp constV=1:=by
  ext a i
  -- Evaluation of a constant function is the identity.
  simp [read_apply,constant_apply]
structure Input where
  A : MS
  Ainv : MS
  numerator : MS
  invB : S
def kick(P:Input):SeedMap:=
  (scale P.invB).comp ((act P.Ainv).comp ((act P.numerator).comp constV))
def kernel(P:Input):End:= -((scale P.invB).comp
  (compwise (rightOp 0)+(act P.Ainv).comp ((compwise (RadialRatio.op 1)).comp (act P.A))))
def good(P:Input)(s:ℂ):Prop:=IsUnit (1-s•kernel P)
def slope(P:Input)(s:ℂ):SeedMap:=(Ring.inverse (1-s•kernel P)).comp (s•kick P)
def family(P:Input)(s:ℂ):SeedMap:=constV+(compwise primitive).comp (slope P s)
def source(P:Input)(s:ℂ):EndV:=(read VectorShear.zero).comp (family P s)
private instance : IsBoundedSMul ℂ End := IsBoundedSMul.of_norm_smul_le (fun c X=>ContinuousLinearMap.opNorm_smul_le c X)
private instance : IsBoundedSMul ℂ SeedMap := IsBoundedSMul.of_norm_smul_le (fun c X=>ContinuousLinearMap.opNorm_smul_le c X)
private instance : IsBoundedSMul ℂ EndV := IsBoundedSMul.of_norm_smul_le (fun c X=>ContinuousLinearMap.opNorm_smul_le c X)
theorem good0(P:Input):good P 0:=by
  have E:(1:End)-(0:ℂ)•kernel P=1:=by
    apply ContinuousLinearMap.ext
    intro a
    change a-(0:ℂ)•kernel P a=a
    have Z:(0:ℂ)•kernel P a=0:=by ext i u;change 0*kernel P a i u=0;ring
    rw [Z,sub_zero]
  rw [good,E];exact isUnit_one
private theorem kernel_smooth(P:Input)(s:ℂ):
    ContDiffAt ℂ ω (fun z:ℂ=>(1:End)-z•kernel P) s:=contDiffAt_const.sub (contDiffAt_id.smul contDiffAt_const)
theorem near_zero(P:Input):∀ᶠ s:ℂ in 𝓝 0,good P s:=by
  exact (kernel_smooth P 0).continuousAt.tendsto.eventually
    ((Units.isOpen (R:=End)).mem_nhds (show (1:End)-(0:ℂ)•kernel P∈{x:End|IsUnit x} from good0 P))
theorem fixed(P:Input){s:ℂ}(hs:good P s)(a:V):
    slope P s a=s•kick P a+s•kernel P (slope P s a):=by
  have z:=congrArg (fun A:End=>A ((s•kick P) a)) (Ring.mul_inverse_cancel (1-s•kernel P) hs)
  change slope P s a-s•kernel P (slope P s a)=s•kick P a at z
  exact sub_eq_iff_eq_add.mp z
theorem analytic_slope(P:Input){s:ℂ}(hs:good P s):ContDiffAt ℂ ω (slope P) s:=by
  let iu:IsUnit ((1:End)-s•kernel P):=hs
  have iv:ContDiffAt ℂ ω (@Ring.inverse End _) (↑iu.unit:End):=
    (analyticAt_inverse (A:=End) (𝕜:=ℂ) iu.unit).contDiffAt
  rw [iu.unit_spec] at iv
  have F:ContDiffAt ℂ ω (fun z:ℂ=>z•kick P) s:=contDiffAt_id.smul contDiffAt_const
  exact (iv.comp s (kernel_smooth P s)).clm_comp F
theorem analytic_family(P:Input){s:ℂ}(hs:good P s):ContDiffAt ℂ ω (family P) s:=
  contDiffAt_const.add (contDiffAt_const.clm_comp (analytic_slope P hs))
theorem analytic_source(P:Input){s:ℂ}(hs:good P s):ContDiffAt ℂ ω (source P) s:=
  contDiffAt_const.clm_comp (analytic_family P hs)
theorem center(P:Input):slope P 0=0∧family P 0=constV∧source P 0=1:=by
  have E:slope P 0=0:=by ext a i u;simp [slope]
  refine ⟨E,?_,?_⟩
  · simp [family,E]
  · simp [source,family,E,read_const]
theorem near_unit_source(P:Input):∀ᶠ s:ℂ in 𝓝 0, IsUnit (source P s):=by
  have T:ContinuousAt (source P) 0:=(analytic_source P (good0 P)).continuousAt
  exact T.tendsto.eventually ((Units.isOpen (R:=EndV)).mem_nhds
    (show source P 0∈{x:EndV|IsUnit x} by rw [(center P).2.2];exact isUnit_one))
def normalized(P:Input)(s:ℂ):SeedMap:=(family P s).comp (Ring.inverse (source P s))
theorem source_exact(P:Input){s:ℂ}(H:IsUnit (source P s))(a:V):
    read VectorShear.zero (normalized P s a)=a:=by
  have E:=congrArg (fun A:EndV=>A a) (Ring.mul_inverse_cancel (source P s) H)
  exact E
theorem normalized_center(P:Input):normalized P 0=constV:=by
  unfold normalized
  rw [(center P).2.1,(center P).2.2,Ring.inverse_one]
  rfl
theorem analytic_normalized(P:Input){s:ℂ}(hs:good P s)(H:IsUnit (source P s)):
    ContDiffAt ℂ ω (normalized P) s:=by
  let iu:IsUnit (source P s):=H
  have iv:ContDiffAt ℂ ω (@Ring.inverse EndV _) (↑iu.unit:EndV):=
    (analyticAt_inverse (A:=EndV) (𝕜:=ℂ) iu.unit).contDiffAt
  rw [iu.unit_spec] at iv
  exact (analytic_family P hs).clm_comp (iv.comp s (analytic_source P hs))
theorem convergence(P:Input)(a:V):
    Tendsto (fun s=>normalized P s a) (𝓝 0) (𝓝 (constV a)):=by
  have H:IsUnit (source P 0):=by rw [(center P).2.2];exact isUnit_one
  have E:=((analytic_normalized P (good0 P) H).clm_apply (contDiffAt_const (c:=a))).continuousAt.tendsto
  rw [normalized_center] at E
  exact E
#print axioms fixed
#print axioms near_unit_source
#print axioms source_exact
#print axioms convergence
end AdS5CFT4.Gauge.STUOptical.Volterra
