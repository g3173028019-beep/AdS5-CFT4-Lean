import AdS5CFT4.Gauge.HoloCompactFamily
noncomputable section
namespace AdS5CFT4.Gauge.HoloFamily
open Set Filter AdS5CFT4.Gauge.UniformRadial AdS5CFT4.Gauge.FuchsTaylor
variable {K V:Set ℂ}[CompactSpace K]
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
def holoConst(VK:V⊆K)(v:E):Holo K V E:=⟨ContinuousMap.const K v,by
  change DifferentiableOn ℂ (extend (ContinuousMap.const K v)) V
  have D:DifferentiableOn ℂ (fun _ : ℂ=>v) V:=differentiableOn_const v
  apply D.congr
  intro z hz;rw [extend_mem _ (VK hz)];rfl⟩
theorem extend_family_apply(A:C(K,End E))(f:C(K,E)):
    extend (familyApply A f)=(fun z=>extend A z (extend f z)):=by
  classical
  funext z;by_cases H:z∈K <;>simp [extend,H,familyApply]
def holoApply(A:Holo K V (End E))(f:Holo K V E):Holo K V E:=⟨familyApply A.1 f.1,by
  have C:DifferentiableOn ℂ (extend A.1) V:=A.2
  have D:DifferentiableOn ℂ (extend f.1) V:=f.2
  change DifferentiableOn ℂ (extend (familyApply A.1 f.1)) V
  rw [extend_family_apply]
  exact C.clm_apply D⟩
def holoOpLin(A:Holo K V (End E)):Holo K V E→ₗ[ℂ]Holo K V E where
  toFun:=holoApply A
  map_add' f g:=by apply Subtype.ext;ext q;exact (A.1 q).map_add (f.1 q) (g.1 q)
  map_smul' x f:=by apply Subtype.ext;ext q;exact (A.1 q).map_smul x (f.1 q)
def holoOp(A:Holo K V (End E)):End (Holo K V E):=(holoOpLin A).mkContinuous ‖A‖ (fun f=>family_apply_norm A.1 f.1)
theorem holo_op_read(A:Holo K V (End E))(f:Holo K V E)(q:K):(holoOp A f).1 q=A.1 q (f.1 q):=rfl
theorem holo_op_norm(A:Holo K V (End E)):‖holoOp A‖≤‖A‖:=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun f=>family_apply_norm A.1 f.1)
def holoOpCLM:Holo K V (End E)→L[ℂ]End (Holo K V E):=
  ({toFun:=holoOp,map_add':=by intro A B;apply ContinuousLinearMap.ext;intro f;apply Subtype.ext;ext q;rfl,
    map_smul':=by intro c A;apply ContinuousLinearMap.ext;intro f;apply Subtype.ext;ext q;rfl}:Holo K V (End E)→ₗ[ℂ]End (Holo K V E)).mkContinuous 1
      (fun A=>by rw [one_mul];exact holo_op_norm A)
variable [CompleteSpace E]
def holoInverse(VK:V⊆K)(hV:IsOpen V)(A:Holo K V (End E))(U:∀q:K,IsUnit (A.1 q)):Holo K V (End E):=
  ⟨familyInverse A.1 U,by
    change DifferentiableOn ℂ (extend (familyInverse A.1 U)) V
    have C:DifferentiableOn ℂ (extend A.1) V:=A.2
    have D:DifferentiableOn ℂ (fun z=>Ring.inverse (extend A.1 z)) V:=by
      intro z hz
      have B: DifferentiableAt ℂ (extend A.1) z:=(C z hz).differentiableAt (hV.mem_nhds hz)
      obtain ⟨a,ha⟩:=U ⟨z,VK hz⟩
      have H:extend A.1 z=(a:End E):=(extend_mem A.1 (VK hz)).trans ha.symm
      have R:DifferentiableAt ℂ Ring.inverse (extend A.1 z):=by rw [H];exact (analyticAt_inverse (𝕜:=ℂ) a).differentiableAt
      exact (R.comp z B).differentiableWithinAt
    apply D.congr
    intro z hz
    rw [extend_mem _ (VK hz),extend_mem _ (VK hz)];rfl⟩
theorem holo_op_unit(VK:V⊆K)(hV:IsOpen V)(A:Holo K V (End E))(U:∀q:K,IsUnit (A.1 q)):IsUnit (holoOp A):=by
  let B:=holoInverse VK hV A U
  have L:holoOp A*holoOp B=1:=by
    apply ContinuousLinearMap.ext;intro f;apply Subtype.ext;ext q
    change A.1 q (Ring.inverse (A.1 q) (f.1 q))=f.1 q
    exact congrArg (fun S:End E=>S (f.1 q)) (Ring.mul_inverse_cancel _ (U q))
  have R:holoOp B*holoOp A=1:=by
    apply ContinuousLinearMap.ext;intro f;apply Subtype.ext;ext q
    change Ring.inverse (A.1 q) (A.1 q (f.1 q))=f.1 q
    exact congrArg (fun S:End E=>S (f.1 q)) (Ring.inverse_mul_cancel _ (U q))
  exact ⟨⟨_,_,L,R⟩,rfl⟩
theorem holo_op_shift_unit(VK:V⊆K)(hV:IsOpen V)(A:Holo K V (End E))(n:ℕ)
    (U:∀q:K,IsUnit (FuchsTaylor.shift (A.1 q) n)):IsUnit (FuchsTaylor.shift (holoOp A) n):=by
  let S: Holo K V (End E):=(n:ℂ) • holoConst VK (1:End E)-A
  have L:holoOp S=FuchsTaylor.shift (holoOp A) n:=by
    apply ContinuousLinearMap.ext;intro f;apply Subtype.ext;ext q;rfl
  rw [←L]
  exact holo_op_unit VK hV S U
#print axioms holo_op_unit
#print axioms holo_op_shift_unit
end AdS5CFT4.Gauge.HoloFamily
