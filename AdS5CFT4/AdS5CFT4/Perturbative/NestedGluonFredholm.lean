import AdS5CFT4.Perturbative.NestedGluonFredholmSource

/-! Actual small-g solution of the nested Tr F^L effective
thermodynamic equation. Reuse the existing inverse operator
for arbitrary bounded forcing and instantiate the distinct
physical Fermi/nesting source. No discrete root convergence
or unrestricted all-coupling invertibility claim. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NestedGluon
open Real MeasureTheory Set Filter BES BES.Cusp AF
open scoped Topology BoundedContinuousFunction

def sourceSolve(g:ℝ)(k:Kernel)(H:contraction g k<1)(f:B):B:=
  (((inverseUnit g k H)⁻¹:Lˣ):L) f

theorem sourceSolve_eq(g:ℝ)(k:Kernel)(H:contraction g k<1)(f:B):
    sourceSolve g k H f=f-correction g k (sourceSolve g k H f):=by
  have E:(1+correction g k)*(((inverseUnit g k H)⁻¹:Lˣ):L)=1:=by
    rw [←inverseUnit_val g k H]
    exact (inverseUnit g k H).mul_inv
  have J:=congrArg (fun A:L=>A f) E
  simp only [mul_apply_eq_comp,add_apply,one_apply_eq_self] at J
  change sourceSolve g k H f+correction g k (sourceSolve g k H f)=f at J
  exact eq_sub_iff_add_eq.mpr J

theorem sourceSolve_unique(g:ℝ)(k:Kernel)(H:contraction g k<1)(f b:B)
    (F:b=f-correction g k b):b=sourceSolve g k H f:=by
  have S:=sourceSolve_eq g k H f
  have D:b-sourceSolve g k H f= -(correction g k (b-sourceSolve g k H f)):=by
    calc b-sourceSolve g k H f=(f-correction g k b)-(f-correction g k (sourceSolve g k H f)):=by rw [←F,←S]
         _=-(correction g k (b-sourceSolve g k H f)):=by rw [map_sub];abel
  have N:‖b-sourceSolve g k H f‖≤contraction g k*‖b-sourceSolve g k H f‖:=by
    calc _=‖correction g k (b-sourceSolve g k H f)‖:=by simpa only [norm_neg] using congrArg norm D
         _≤‖correction g k‖*‖b-sourceSolve g k H f‖:=ContinuousLinearMap.le_opNorm _ _
         _≤_:=mul_le_mul_of_nonneg_right (correction_bound _ _) (norm_nonneg _)
  have Z:‖b-sourceSolve g k H f‖=0:=by
    by_contra C
    have P:0<‖b-sourceSolve g k H f‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm C)
    have W:=mul_lt_mul_of_pos_right H P
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp Z)

theorem sourceSolve_unique_positive(g:ℝ)(k:Kernel)(H:contraction g k<1)(f b:B)
    (F:∀ t:ℝ,0≤t→b t=(f-correction g k b) t):
    ∀ t:ℝ,0≤t→b t=sourceSolve g k H f t:=by
  let c:=f-correction g k b
  have E:correction g k c=correction g k b:=by
    ext t
    simp only [correction,smul_apply,smul_eq_mul,thermalOp_apply,thermalApply]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r R
    change z r*(k.run t r*c r)=z r*(k.run t r*b r)
    rw [show c r=b r from (F r R.le).symm]
  have V:c=f-correction g k c:=by rw [E]
  have J:=sourceSolve_unique g k H f c V
  intro t T
  have M:b t=c t:=F t T
  exact M.trans (congrArg (fun x:B=>x t) J)

def nestedSolve(g:ℝ)(H:contraction g (nestedKernel g)<1):B:=sourceSolve g (nestedKernel g) H (nestedSource g)
def nestedDensity(g:ℝ)(H:contraction g (nestedKernel g)<1)(t:ℝ):ℝ:=zbar t*nestedSolve g H t

theorem nestedDensity_L1(g:ℝ)(H:contraction g (nestedKernel g)<1):IntegrableOn (nestedDensity g H) (Ioi 0):=by
  apply Integrable.congr (thermal_L1 (nestedSolve g H).continuous.measurable ‖nestedSolve g H‖ (fun t=>by
    simpa only [Real.norm_eq_abs] using (nestedSolve g H).norm_coe_le_norm t))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  unfold nestedDensity
  rw [zbar_actual T]

theorem nestedDensity_cont(g:ℝ)(H:contraction g (nestedKernel g)<1):Continuous (nestedDensity g H):=
  (mean_cont.inv₀ (fun t=>(mean_pos t).ne')).mul (nestedSolve g H).continuous

theorem effective_act_split(g t:ℝ){ρ:ℝ→ℝ}(R:IntegrableOn ρ (Ioi 0)):
    Kact (effectiveKernel g) ρ t=Kact (Kmain g) ρ t+Kact (Kd g) ρ t+Kact (Kn g) ρ t-
      fermi t*Kact (K0 g) ρ t-Kact (K1 g) (fun s=>fermi s*ρ s) t:=by
  have A:=Kact_L1 (continuous_Kmain g) _ (Kmain_bound g) R t
  have B:=Kact_L1 (continuous_Kd g) _ (Kd_bound g) R t
  have C:=Kact_L1 (Kn_cont g) _ (Kn_bound g) R t
  have D:=Kact_L1 (continuous_K0 g) _ (K0_bound g) R t
  have E:=Kact_L1 (continuous_K1 g) _ (K1_bound g) (fermi_times_density_L1 R) t
  unfold Kact effectiveKernel
  have F:(fun s=>(Kmain g t s+Kd g t s+Kn g t s-fermi t*K0 g t s-fermi s*K1 g t s)*ρ s)=
    fun s=>Kmain g t s*ρ s+Kd g t s*ρ s+Kn g t s*ρ s-fermi t*(K0 g t s*ρ s)-K1 g t s*(fermi s*ρ s):=by
    funext s
    ring
  have J:=integral_sub (((A.add B).add C).sub (D.const_mul (fermi t))) E
  have Z:=integral_sub ((A.add B).add C) (D.const_mul (fermi t))
  have U:=integral_add (A.add B) C
  have V:=integral_add A B
  simp only [Pi.add_apply,Pi.sub_apply] at J Z U V
  rw [F,J,Z,U,V,integral_const_mul]

theorem actual_nested_solve(g:ℝ)(H:contraction g (nestedKernel g)<1)(t:ℝ)(T:0≤t):
    nestedDensity g H t=effectiveWeight t*effectiveDrive g (nestedDensity g H) t:=by
  have Q: nestedSolve g H=nestedSource g-correction g (nestedKernel g) (nestedSolve g H):=
    sourceSolve_eq g (nestedKernel g) H (nestedSource g)
  have E:=congrArg (fun f:B=>f t) Q
  simp only [nestedSource_eval,correction,smul_apply,sub_apply,smul_eq_mul,thermalOp_apply,
    thermalApply,nestedKernel] at E
  have J:(∫s in Ioi (0:ℝ),z s*(nestedSwitch t*effectiveKernel g t s*nestedSolve g H s))=
      nestedSwitch t*Kact (effectiveKernel g) (nestedDensity g H) t:=by
    unfold Kact
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s S
    change z s*(nestedSwitch t*effectiveKernel g t s*nestedSolve g H s)=
      nestedSwitch t*(effectiveKernel g t s*(zbar s*nestedSolve g H s))
    rw [zbar_actual S]
    ring
  rw [J,nested_switch_eq t T] at E
  change zbar t*nestedSolve g H t=_
  rw [E]
  calc _=zbar t*nestedMean t*(bessel0 (g*t)-4*g^2*t*Kact (effectiveKernel g) (nestedDensity g H) t):=by ring
       _=_:=by
         rw [nested_weight t T,effective_act_split g t (nestedDensity_L1 g H)]
         unfold effectiveDrive
         ring

theorem actual_nested_source_equations(g:ℝ)(H:contraction g (nestedKernel g)<1):
    (∀ t:ℝ,0≤t→bessel0 (g*t)=mainRow g (nestedDensity g H) (auxiliary g (nestedDensity g H)) t) ∧
    nestedDensity g H 0=2 ∧ auxiliary g (nestedDensity g H) 0=1:=by
  have E(t:ℝ)(T:0≤t):bessel0 (g*t)=mainRow g (nestedDensity g H) (auxiliary g (nestedDensity g H)) t:=
    (actual_effective_iff g t (nestedDensity_cont g H) (nestedDensity_L1 g H)).mpr (actual_nested_solve g H t T)
  exact ⟨E,actual_nested_occupations g (E 0 (by norm_num))⟩

#print axioms sourceSolve_unique
#print axioms sourceSolve_unique_positive
#print axioms actual_nested_solve
#print axioms actual_nested_source_equations
end AdS5CFT4.Perturbative.NestedGluon
