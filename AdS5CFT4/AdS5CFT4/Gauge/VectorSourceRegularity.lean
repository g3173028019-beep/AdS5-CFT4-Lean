import AdS5CFT4.Gauge.VectorSourceEvans

/-! # Non-degenerate frequency derivative of the genuine matching determinant

The Banach inverse of the full smooth radial operator is analytic where it is
invertible. Consequently the frequency derivative of A is continuous and
nonzero near (λ,p)=(0,0). No transversality assumption on the eigenvalue is used. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorSource
open Real Set Filter VectorShear
open scoped Topology
abbrev Pars := ℝ×ℝ
def detA (z : Pars) := hA z.1 z.2
def detL (l p : ℝ) := (fderiv ℝ detA (l,p)) (1,0)

private instance : IsBoundedSMul ℝ Cend := IsBoundedSMul.of_norm_smul_le
  (fun l f=> ContinuousLinearMap.opNorm_smul_le l f)

theorem good_zero : inverseGood 0 0 := by
  change ‖(0:ℝ)•Uop+(0:ℝ)•Vop‖<1;rw [zero_smul ℝ Uop,zero_smul ℝ Vop,zero_add,ContinuousLinearMap.opNorm_zero];norm_num
theorem good_near (z : Pars) (g : inverseGood z.1 z.2) : ∀ᶠ y : Pars in 𝓝 z,inverseGood y.1 y.2 := by
  let err := fun y : Pars=> |y.1-z.1| *‖Uop‖ + |y.2-z.2| *‖Vop‖
  have ce : Continuous err := by unfold err;fun_prop
  have lt : err z<1-‖LOp z.1 z.2‖ := by simp only [err,sub_self,abs_zero,zero_mul,zero_add];exact sub_pos.2 g
  filter_upwards [ce.continuousAt.eventually_lt continuousAt_const lt] with t ht
  have eq : LOp t.1 t.2=(LOp z.1 z.2+(t.1-z.1)•Uop)+(t.2-z.2)•Vop := by unfold LOp;module
  have a := ContinuousLinearMap.opNorm_add_le (LOp z.1 z.2) ((t.1-z.1)•Uop)
  have b := ContinuousLinearMap.opNorm_add_le (LOp z.1 z.2+(t.1-z.1)•Uop) ((t.2-z.2)•Vop)
  have c := ContinuousLinearMap.opNorm_smul_le (t.1-z.1) Uop
  have d := ContinuousLinearMap.opNorm_smul_le (t.2-z.2) Vop
  unfold inverseGood; rw [eq]; change _+_<1-_ at ht; simp only [Real.norm_eq_abs] at c d;linarith

private theorem scoulomb (z : Pars) (g : inverseGood z.1 z.2) :
    ContDiffAt ℝ 1 (fun t : Pars=>coulomb t.1 t.2) z := by
  let W := Units.oneSub (LOp z.1 z.2) g
  have a : ContDiffAt ℝ 1 (@Ring.inverse Cend _) (1-LOp z.1 z.2) :=
    (analyticAt_inverse (𝕜:=ℝ) W).contDiffAt
  apply a.comp z
  exact contDiffAt_const.sub ((contDiffAt_fst.smul (contDiffAt_const (c:=Uop))).add (contDiffAt_snd.smul (contDiffAt_const (c:=Vop))))
private theorem sut (z : Pars) (g : inverseGood z.1 z.2) : ContDiffAt ℝ 1 (fun t : Pars=> ut t.1 t.2) z := by
  unfold ut;apply (scoulomb z g).clm_apply;fun_prop

theorem det_smooth (z : Pars) (g : inverseGood z.1 z.2) : ContDiffAt ℝ 1 detA z := by
  have hu := sut z g
  unfold detA hA qReg;fun_prop (disch:=assumption)

theorem det_deriv {l p : ℝ} (g : inverseGood l p) : HasDerivAt (fun t=>hA t p) (detL l p) l := by
  have d : HasDerivAt (fun t : ℝ=>(t,p)) (1,0) l := (hasDerivAt_id l).prodMk (hasDerivAt_const l p)
  exact ((det_smooth (l,p) g).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt l d

theorem detL_cont (z : Pars) (g : inverseGood z.1 z.2) : ContinuousAt (fun t : Pars=>detL t.1 t.2) z := by
  apply ((det_smooth z g).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const

theorem detL_origin : detL 0 0=1 := by
  have d := det_deriv good_zero
  have f : (fun t : ℝ=>hA t 0)=id := by funext t; simp [hA,ut,qReg]
  rw [f] at d; simpa using d.deriv.symm

private theorem fcont : Continuous (fun z : Pars=>sourceR z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : Pars×ShearVolterra.Seg=>remainder z.1.1 z.1.2 z.2)
  unfold remainder a c d e b;fun_prop
private theorem vcont (z : Pars) (g : inverseGood z.1 z.2) : ContinuousAt (fun t : Pars=>vt t.1 t.2) z := by
  unfold vt
  exact (scoulomb z g).continuousAt.clm_apply (Ktwo.continuous.continuousAt.comp fcont.continuousAt)

theorem detB_cont (z : Pars) (g : inverseGood z.1 z.2) : ContinuousAt (fun t : Pars=>hB t.1 t.2) z := by
  have v := vcont z g;have f := fcont.continuousAt (x:=z)
  unfold hB qReg; fun_prop (disch:=assumption)

theorem out_cont (z : Pars) (g : inverseGood z.1 z.2) :
    ContinuousAt (fun t : Pars=>outA t.1 t.2) z ∧ ContinuousAt (fun t : Pars=>outB t.1 t.2) z := by
  have u := (sut z g).continuousAt;have v := vcont z g
  constructor
  · change ContinuousAt (fun t : Pars=>(ContinuousMap.evalCLM ℝ zero) ((1:ℝ)•(1:S)+T (ut t.1 t.2))) z
    fun_prop (disch:=assumption)
  · change ContinuousAt (fun t : Pars=>(ContinuousMap.evalCLM ℝ zero) ((0:ℝ)•(1:S)+T (vt t.1 t.2))) z
    fun_prop (disch:=assumption)

theorem detB_origin : hB 0 0 = -1 := by
  have f : sourceR 0 0=(-4:ℝ)•(1:S) := by ext x; norm_num [sourceR,remainder,a,b,c,d,e]
  simp only [hB,zero_smul,zero_add,f,map_smul]
  change (-4:ℝ)*M 3 (1:S)=-1; rw [M_one];norm_num

theorem coulomb_at (z : Pars) (g : inverseGood z.1 z.2) : ContinuousAt (fun t : Pars=>coulomb t.1 t.2) z := (scoulomb z g).continuousAt

#print axioms det_deriv
#print axioms detL_origin
#print axioms detB_origin
end AdS5CFT4.Gauge.VectorSource
