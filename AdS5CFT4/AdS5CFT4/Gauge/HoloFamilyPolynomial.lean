import AdS5CFT4.Gauge.HoloFamilyOperator
noncomputable section
namespace AdS5CFT4.Gauge.HoloFamily
open Set Filter AdS5CFT4.Gauge.UniformRadial AdS5CFT4.Gauge.FuchsTaylor
variable {K V:Set ℂ}[CompactSpace K]
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
variable {F:Type*}[NormedAddCommGroup F][NormedSpace ℂ F]
def holoPostLin(L:E→L[ℂ]F):Holo K V E→ₗ[ℂ]Holo K V F where
  toFun f:=⟨familyPostLinear L f.1,by
    have C:DifferentiableOn ℂ (extend f.1) V:=f.2
    change DifferentiableOn ℂ (extend (familyPostLinear L f.1)) V
    have D:DifferentiableOn ℂ (fun z=>L (extend f.1 z)) V:=L.differentiable.comp_differentiableOn C
    apply D.congr
    intro z hz
    classical
    by_cases H:z∈K <;>simp [extend,H,familyPostLinear]⟩
  map_add' f g:=by apply Subtype.ext;ext q;exact L.map_add _ _
  map_smul' c f:=by apply Subtype.ext;ext q;exact L.map_smul _ _
theorem holo_post_norm(L:E→L[ℂ]F)(f:Holo K V E):‖holoPostLin L f‖≤‖L‖*‖f‖:=by
  change ‖familyPostLinear L f.1‖≤‖L‖*‖f.1‖
  exact family_post_norm L f.1
def holoPostCLM(L:E→L[ℂ]F):Holo K V E→L[ℂ]Holo K V F:=
  (holoPostLin (K:=K) (V:=V) L).mkContinuous ‖L‖ (fun f:Holo K V E=>holo_post_norm L f)
theorem holo_post_read(L:E→L[ℂ]F)(f:Holo K V E)(q:K):(holoPostCLM L f).1 q=L (f.1 q):=rfl
def freqPower(n:ℕ):C(K,ℂ):=⟨fun z=>(z:ℂ)^n,continuous_subtype_val.pow n⟩
def holoPower(VK:V⊆K)(n:ℕ)(v:E):Holo K V E:=⟨⟨fun z=>(z:ℂ)^n • v,(continuous_subtype_val.pow n).smul continuous_const⟩,by
  change DifferentiableOn ℂ (extend (⟨fun z=>(z:ℂ)^n • v,(continuous_subtype_val.pow n).smul continuous_const⟩:C(K,E))) V
  have D:DifferentiableOn ℂ (fun z:ℂ=>z^n • v) V:=((differentiable_id.pow n).smul (differentiable_const v)).differentiableOn
  apply D.congr;intro z hz;rw [extend_mem _ (VK hz)];rfl⟩
def holoPowerLin(VK:V⊆K)(n:ℕ):E→ₗ[ℂ]Holo K V E where
  toFun:=holoPower VK n
  map_add' x y:=by apply Subtype.ext;ext q;exact smul_add _ _ _
  map_smul' c x:=by apply Subtype.ext;ext q;exact smul_comm _ _ _
def holoPowerCLM(VK:V⊆K)(n:ℕ):E→L[ℂ]Holo K V E:=
  (holoPowerLin VK n).mkContinuous ‖freqPower (K:=K) n‖ (fun x=>by
    apply (ContinuousMap.norm_le (holoPower VK n x).1 (by positivity)).mpr
    intro q
    change ‖(q:ℂ)^n • x‖≤‖freqPower (K:=K) n‖*‖x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm (freqPower (K:=K) n) q) (norm_nonneg x))
def poly2(F:ℂ→E)(z:ℂ):E:=F 0+z • ((1/2:ℂ) • (F 1-F (-1)))+z^2 • ((1/2:ℂ) • (F 1+F (-1))-F 0)
def polyLift(VK:V⊆K)(F:ℂ→ℝ→E)(t:ℝ):Holo K V E:=
  holoPower VK 0 (F 0 t)+holoPower VK 1 ((1/2:ℂ) • (F 1 t-F (-1) t))+
  holoPower VK 2 ((1/2:ℂ) • (F 1 t+F (-1) t)-F 0 t)
theorem polyLift_read(VK:V⊆K)(F:ℂ→ℝ→E)(t:ℝ)(q:K):
    (polyLift VK F t).1 q=poly2 (fun z=>F z t) (q:ℂ):=by
  change (q:ℂ)^0 • F 0 t+(q:ℂ)^1 • ((1/2:ℂ) • (F 1 t-F (-1) t))+(q:ℂ)^2 • ((1/2:ℂ) • (F 1 t+F (-1) t)-F 0 t)=_
  simp only [poly2,pow_zero,one_smul,pow_one]
variable [NormedSpace ℝ E][IsScalarTower ℝ ℂ E]
theorem polyLift_analytic(VK:V⊆K){F:ℂ→ℝ→E}{t:ℝ}
    (A:AnalyticAt ℝ (F 0) t)(B:AnalyticAt ℝ (F 1) t)(C:AnalyticAt ℝ (F (-1)) t):AnalyticAt ℝ (polyLift VK F) t:=by
  let P(n:ℕ):E→L[ℝ]Holo K V E:=(holoPowerCLM VK n).restrictScalars ℝ
  have A0:AnalyticAt ℝ (fun u=>P 0 (F 0 u)) t:=(P 0).analyticAt _ |>.comp A
  have B1:AnalyticAt ℝ (fun u=>(1/2:ℂ) • (F 1 u-F (-1) u)) t := (B.sub C).const_smul
  have A1:AnalyticAt ℝ (fun u=>P 1 ((1/2:ℂ) • (F 1 u-F (-1) u))) t:=(P 1).analyticAt _ |>.comp B1
  have B2:AnalyticAt ℝ (fun u=>(1/2:ℂ) • (F 1 u+F (-1) u)) t := (B.add C).const_smul
  have A2:AnalyticAt ℝ (fun u=>P 2 ((1/2:ℂ) • (F 1 u+F (-1) u)-F 0 u)) t:=(P 2).analyticAt _ |>.comp (B2.sub A)
  exact (A0.add A1).add A2
theorem polyLift_cont(VK:V⊆K){F:ℂ→ℝ→E}{S:Set ℝ}
    (A:ContinuousOn (F 0) S)(B:ContinuousOn (F 1) S)(C:ContinuousOn (F (-1)) S):ContinuousOn (polyLift VK F) S:=by
  let P(n:ℕ):E→L[ℂ]Holo K V E:=holoPowerCLM VK n
  have T0 := (P 0).continuous.comp_continuousOn A
  have T1 := (P 1).continuous.comp_continuousOn ((B.sub C).const_smul (1/2:ℂ))
  have T2 := (P 2).continuous.comp_continuousOn (((B.add C).const_smul (1/2:ℂ)).sub A)
  exact (T0.add T1).add T2
#print axioms polyLift_analytic
end AdS5CFT4.Gauge.HoloFamily
