import AdS5CFT4.Gauge.KKNonlinearTGaussianPolar
/-! Uniform strictly positive lower warp and finite directional
quadratic bound on the actual compact unit sphere. Thus small
symmetric scalar variations have controlled genuine integrands,
not merely pointwise derivatives with an unjustified integral swap. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli Matrix Real Set
open scoped BigOperators
theorem angular_delta_cont(Ts:Mat):Continuous (fun ω:FiveSphere=>delta Ts (fluxPoint ω)):=by
  change Continuous (fun ω:FiveSphere=>∑i:I,ω.val i*(∑j:I,Ts i j*ω.val j))
  have hc (i:I):Continuous (fun ω:FiveSphere=>ω.val i):=
    (PiLp.continuous_apply 2 (fun _:I=>ℝ) i).comp continuous_subtypeVal
  exact continuous_finsetSum Finset.univ (fun i _=>(hc i).mul
    (continuous_finsetSum Finset.univ (fun j _=>
      (continuous_const : Continuous (fun _:FiveSphere=>Ts i j)).mul (hc j))))

theorem actual_warp_bounds(Ts H:Mat)(hp:positiveScalar Ts):
    ∃m M:ℝ,0<m∧0≤M∧(∀ω:FiveSphere,m≤delta Ts (fluxPoint ω))∧
      ∀ω:FiveSphere,|delta H (fluxPoint ω)|≤M:=by
  have ne:(univ:Set FiveSphere).Nonempty:=by
    let ω:FiveSphere:=⟨EuclideanSpace.single (0:I) (1:ℝ),by
      rw [Metric.mem_sphere,dist_zero_right]
      simp⟩
    exact ⟨ω,mem_univ _⟩
  have C:IsCompact (univ:Set FiveSphere):=isCompact_univ
  obtain ⟨lo,hlo,hmin⟩:=C.exists_isMinOn ne (angular_delta_cont Ts).continuousOn
  obtain ⟨hi,hhi,hmax⟩:=C.exists_isMaxOn ne (angular_delta_cont H).abs.continuousOn
  refine ⟨delta Ts (fluxPoint lo),|delta H (fluxPoint hi)|,
    delta_pos Ts hp _ (actual_fluxPoint_unit lo),abs_nonneg _,?_,?_⟩
  · intro ω;exact hmin (mem_univ ω)
  · intro ω;exact hmax (mem_univ ω)

theorem actual_delta_add(Ts H:Mat)(t:ℝ)(y:Vec):
    delta (Ts+t•H) y=delta Ts y+t*delta H y:=by
  unfold delta
  have E:action (Ts+t•H) y=action Ts y+t•action H y:=by
    unfold action
    rw [Matrix.add_mulVec,Matrix.smul_mulVec]
  rw [E,dot_add_right,dot_smul_right]

theorem actual_small_warp(Ts H:Mat){m M t:ℝ}(hm:0<m)(hM:0≤M)
    (ht:|t|<m/(2*(M+1)))(lo:∀ω:FiveSphere,m≤delta Ts (fluxPoint ω))
    (hi:∀ω:FiveSphere,|delta H (fluxPoint ω)|≤M)(ω:FiveSphere):
    m/2<delta (Ts+t•H) (fluxPoint ω):=by
  have X:|t*delta H (fluxPoint ω)|<m/2:=by
    rw [abs_mul]
    calc _≤|t| *M:=mul_le_mul_of_nonneg_left (hi ω) (abs_nonneg _)
      _≤|t| *(M+1):=mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _<m/(2*(M+1))*(M+1):=mul_lt_mul_of_pos_right ht (by linarith)
      _=m/2:=by field_simp [show M+1≠0 by linarith]
  rw [actual_delta_add]
  have Y:=neg_abs_le (t*delta H (fluxPoint ω))
  linarith [lo ω]

theorem angular_normalization(y:Vec)(hy:y≠0):
    ∃ω:FiveSphere,∃r:ℝ,0<r∧y=r•fluxPoint ω:=by
  let v:D3Transverse:=WithLp.toLp 2 y
  have hv:v≠0:=by
    intro E
    apply hy
    funext i
    exact congrArg (fun x:D3Transverse=>x i) E
  have p:0<‖v‖:=norm_pos_iff.mpr hv
  let z:D3Transverse:=‖v‖⁻¹•v
  have zn:‖z‖=1:=by
    unfold z
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne']
  let ω:FiveSphere:=⟨z,by rwa [Metric.mem_sphere,dist_zero_right]⟩
  refine ⟨ω,‖v‖,p,?_⟩
  funext i
  change y i=‖v‖*(‖v‖⁻¹*y i)
  field_simp [p.ne']

theorem small_warp_positive(Ts H:Mat){m M t:ℝ}(hm:0<m)(hM:0≤M)
    (ht:|t|<m/(2*(M+1)))(lo:∀ω:FiveSphere,m≤delta Ts (fluxPoint ω))
    (hi:∀ω:FiveSphere,|delta H (fluxPoint ω)|≤M):
    positiveScalar (Ts+t•H):=by
  intro y hy
  change 0<delta (Ts+t•H) y
  obtain ⟨ω,r,hr,E⟩:=angular_normalization y hy
  rw [E,actual_warp_homogeneous]
  exact mul_pos (sq_pos_of_pos hr) (by linarith [actual_small_warp Ts H hm hM ht lo hi ω])
#print axioms actual_warp_bounds
#print axioms actual_small_warp
#print axioms small_warp_positive
end AdS5CFT4.Gauge.KKNonAbelian
