import AdS5CFT4.Gauge.RNDiracJordanAlgebra
/-! Actual logarithmic generalized mode at a zero discriminant:
z^(1/2)[w+log(z) Bw]. Real-coordinate derivatives prove the
extra Γ_z/ℓ term; the Jordan relation then cancels it. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNDirac
open Complex Matrix
def jField(k:ℝ)(w u:V4)(Y:Ix→ℝ):V4:=
  spinField (1/2) 0 k w Y+(Real.log (Y 0):ℂ) • spinField (1/2) 0 k u Y
def jGradient(k:ℝ)(w u:V4)(Y:Ix→ℝ)(i:Ix):V4:=
  fun a=>deriv (fun t=>jField k w u (coord Y i t) a) (Y i)
theorem mode_component_diff(d:ℂ)(ω k:ℝ)(v:V4)(Y:Ix→ℝ)(zp:0<Y 0)(i:Ix)(a:AdS5CFT4.SUSY.SchurKK.Spin):
    DifferentiableAt ℝ (fun x=>spinField d ω k v (coord Y i x) a) (Y i):=by
  fin_cases i <;>
    norm_num [spinField,amplitude,coord,radialPower,phase] <;>fun_prop (disch := positivity)
theorem mode_component_jet(d:ℂ)(ω k:ℝ)(v:V4)(Y:Ix→ℝ)(zp:0<Y 0)(i:Ix)(a:AdS5CFT4.SUSY.SchurKK.Spin):
    HasDerivAt (fun x=>spinField d ω k v (coord Y i x) a) (realGradient d ω k v Y i a) (Y i):=
  (mode_component_diff d ω k v Y zp i a).hasDerivAt
theorem log_coord_jet(Y:Ix→ℝ)(zp:0<Y 0)(i:Ix):
    HasDerivAt (fun x:ℝ=>(Real.log (coord Y i x 0):ℂ))
      (if i=0 then (1/(Y 0:ℂ)) else 0) (Y i):=by
  fin_cases i
  · change HasDerivAt (fun x:ℝ=>(Real.log (coord Y 0 x 0):ℂ)) (1/(Y 0:ℂ)) (Y 0)
    simp [coord]
    convert (Real.hasDerivAt_log zp.ne').ofReal_comp using 1
    push_cast;ring
  all_goals norm_num [coord] <;>exact hasDerivAt_const _ _
theorem actual_j_gradient(k:ℝ)(w u:V4)(Y:Ix→ℝ)(zp:0<Y 0)(i:Ix):
    jGradient k w u Y i=realGradient (1/2) 0 k w Y i+
      (Real.log (Y 0):ℂ) • realGradient (1/2) 0 k u Y i+
      (if i=0 then (1/(Y 0:ℂ)) • spinField (1/2) 0 k u Y else 0):=by
  ext a
  have W:=mode_component_jet (1/2) 0 k w Y zp i a
  have U:=mode_component_jet (1/2) 0 k u Y zp i a
  have L:=log_coord_jet Y zp i
  have C:coord Y i (Y i)=Y:=by funext j;unfold coord;split_ifs <;>simp_all
  have R:HasDerivAt (fun x=>jField k w u (coord Y i x) a)
      ((realGradient (1/2) 0 k w Y i a)+
        (Real.log (Y 0):ℂ)*realGradient (1/2) 0 k u Y i a+
        (if i=0 then (1/(Y 0:ℂ))*spinField (1/2) 0 k u Y a else 0)) (Y i):=by
    apply (W.fun_add (L.fun_mul U)).congr_deriv
    rw [C]
    split_ifs <;>ring
  unfold jGradient
  rw [R.deriv]
  split_ifs <;>rfl
def jAction(ell b e m q p k:ℝ)(w u:V4)(Y:Ix→ℝ):V4:=
  (∑μ:Ix,(invViel ell b (Y 0) μ μ:ℂ) • (gamma μ*ᵥ
    (jGradient k w u Y μ+spinConnection (Y 0) μ*ᵥjField k w u Y-
      (I*(q:ℂ)*(gaugeOne e (Y 0) μ:ℂ)) • jField k w u Y)))-
      (m:ℂ) • jField k w u Y+pauliTerm ell e p*ᵥjField k w u Y
theorem actual_j_action {ell b e m q p k:ℝ}(ep:0<ell)(w u:V4)(Y:Ix→ℝ)(zp:0<Y 0):
    jAction ell b e m q p k w u Y=
      fullAction ell b e m q p (1/2) 0 k w Y+
      (Real.log (Y 0):ℂ) • fullAction ell b e m q p (1/2) 0 k u Y+
      (1/(ell:ℂ)) • (gamma 0*ᵥspinField (1/2) 0 k u Y):=by
  let W:=spinField (1/2) 0 k w Y
  let U:=spinField (1/2) 0 k u Y
  let t:ℂ:=(Real.log (Y 0):ℂ)
  let c(μ:Ix):ℂ:=(invViel ell b (Y 0) μ μ:ℂ)
  let h(μ:Ix):ℂ:=I*(q:ℂ)*(gaugeOne e (Y 0) μ:ℂ)
  have Row(μ:Ix):c μ • (gamma μ*ᵥ
      (jGradient k w u Y μ+spinConnection (Y 0) μ*ᵥjField k w u Y-h μ • jField k w u Y))=
    c μ • (gamma μ*ᵥ(realGradient (1/2) 0 k w Y μ+spinConnection (Y 0) μ*ᵥW-h μ • W))+
    t • (c μ • (gamma μ*ᵥ(realGradient (1/2) 0 k u Y μ+spinConnection (Y 0) μ*ᵥU-h μ • U)))+
    (if μ=0 then (1/(ell:ℂ)) • (gamma 0*ᵥU) else 0):=by
    rw [actual_j_gradient k w u Y zp μ]
    change c μ • (gamma μ*ᵥ
      (realGradient (1/2) 0 k w Y μ+t • realGradient (1/2) 0 k u Y μ+
        (if μ=0 then (1/(Y 0:ℂ)) • U else 0)+
        spinConnection (Y 0) μ*ᵥ (W+t • U)-h μ • (W+t • U)))=_
    by_cases I0:μ=0
    · subst μ
      have E:c 0*(1/(Y 0:ℂ))=1/(ell:ℂ):=by
        dsimp [c,invViel,scale]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr ep.ne',Complex.ofReal_ne_zero.mpr zp.ne']
      simp only [eq_self,ite_true, Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_smul,smul_add,smul_sub,smul_smul,E]
      module
    · simp only [I0,if_false,add_zero, Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_smul,smul_add,smul_sub,smul_smul]
      module
  unfold jAction fullAction
  change (∑μ:Ix,c μ • (gamma μ*ᵥ
      (jGradient k w u Y μ+spinConnection (Y 0) μ*ᵥjField k w u Y-h μ • jField k w u Y)))-
      (m:ℂ) • jField k w u Y+pauliTerm ell e p*ᵥjField k w u Y=_
  simp_rw [Row,Finset.sum_add_distrib,←Finset.smul_sum]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  let X:=∑μ:Ix,c μ • (gamma μ*ᵥ(realGradient (1/2) 0 k w Y μ+spinConnection (Y 0) μ*ᵥW-h μ • W))
  let Z:=∑μ:Ix,c μ • (gamma μ*ᵥ(realGradient (1/2) 0 k u Y μ+spinConnection (Y 0) μ*ᵥU-h μ • U))
  let E:V4:=(1/(ell:ℂ)) • (gamma 0*ᵥU)
  change X+t • Z+E-(m:ℂ) • (W+t • U)+pauliTerm ell e p*ᵥ(W+t • U)=
    X-(m:ℂ) • W+pauliTerm ell e p*ᵥW+t • (Z-(m:ℂ) • U+pauliTerm ell e p*ᵥU)+E
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,smul_add,smul_sub,smul_smul]
  module

theorem physical_jordan_solution {ell b:ℝ}(ep:0<ell)(bp:0<b)(e m q p k:ℝ)(s:Fin 2)
    (w u:V2)
    (J:indicial (physicalM ell m) (q*e) (physicalK ell b e p k s)*ᵥw=u)
    (Z:indicial (physicalM ell m) (q*e) (physicalK ell b e p k s)*ᵥu=0):
    ∀Y:Ix→ℝ,0<Y 0→jAction ell b e m q p k (embed s w) (embed s u) Y=0:=by
  intro Y yp
  rw [actual_j_action ep (embed s w) (embed s u) Y yp,
    actual_field_action ell b e m q p _ _ _ _ _ yp,
    actual_field_action ell b e m q p _ _ _ _ _ yp]
  unfold spinField
  rw [Matrix.mulVec_smul,Matrix.mulVec_smul,actual_generalized_matrix ep bp yp e m q p k s w u J,
    actual_generalized_matrix ep bp yp e m q p k s u 0 Z]
  have E:embed s (0:V2)=0:=(embed_zero s 0).2 rfl
  rw [E,Matrix.mulVec_zero,smul_zero,smul_zero,smul_zero,add_zero,Matrix.mulVec_smul]
  simp only [smul_smul]
  module
#print axioms actual_j_gradient
#print axioms actual_j_action
#print axioms physical_jordan_solution
end AdS5CFT4.Gauge.RNDirac
