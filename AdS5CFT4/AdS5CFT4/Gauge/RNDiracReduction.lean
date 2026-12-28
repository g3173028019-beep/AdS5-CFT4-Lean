import AdS5CFT4.Gauge.RNDiracMode
import AdS5CFT4.Gauge.RNDiracIndicial
/-! Genuine original Dirac field action and helicity reduction.
The phase and radial derivatives used here are the actual earlier
real-coordinate derivatives. The matrix multiplying the spinor
contains the physical Pauli term, original spin connection, and
canonical R gauge normalization; no free indicial matrix is
postulated as the defining field equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNDirac
open Complex Matrix AdS5CFT4.SUSY.SchurKK
def fullAction(ell b e m q p:ℝ)(d:ℂ)(ω k:ℝ)(v:V4)(Y:Ix→ℝ):V4:=
  (∑μ:Ix,(invViel ell b (Y 0) μ μ:ℂ) •
    (gamma μ*ᵥ (realGradient d ω k v Y μ+spinConnection (Y 0) μ*ᵥspinField d ω k v Y-
      (I*(q:ℂ)*(gaugeOne e (Y 0) μ:ℂ)) • spinField d ω k v Y)))-
    (m:ℂ) • spinField d ω k v Y+pauliTerm ell e p*ᵥspinField d ω k v Y
def fullModeMat(ell b z e m q p:ℝ)(d:ℂ)(ω k:ℝ):Mat:=
  (∑μ:Ix,(invViel ell b z μ μ:ℂ) • ((gradCoeff d z ω k μ-I*(q:ℂ)*(gaugeOne e z μ:ℂ)) • gamma μ))+
    originalConnectionTerm ell b z-(m:ℂ) • 1+pauliTerm ell e p
theorem actual_field_action(ell b e m q p:ℝ)(d:ℂ)(ω k:ℝ)(v:V4)(Y:Ix→ℝ)(zp:0<Y 0):
    fullAction ell b e m q p d ω k v Y=
      fullModeMat ell b (Y 0) e m q p d ω k*ᵥspinField d ω k v Y:=by
  let ψ:=spinField d ω k v Y
  have Row(μ:Ix):(invViel ell b (Y 0) μ μ:ℂ) •
      (gamma μ*ᵥ (realGradient d ω k v Y μ+spinConnection (Y 0) μ*ᵥψ-
      (I*(q:ℂ)*(gaugeOne e (Y 0) μ:ℂ)) • ψ))=
    ((invViel ell b (Y 0) μ μ:ℂ) • ((gradCoeff d (Y 0) ω k μ-I*(q:ℂ)*(gaugeOne e (Y 0) μ:ℂ)) • gamma μ))*ᵥψ+
    ((invViel ell b (Y 0) μ μ:ℂ) • (gamma μ*spinConnection (Y 0) μ))*ᵥψ:=by
    rw [true_mode_gradient d ω k v Y zp]
    change (invViel ell b (Y 0) μ μ:ℂ) •
      (gamma μ*ᵥ (gradCoeff d (Y 0) ω k μ • ψ+spinConnection (Y 0) μ*ᵥψ-
        (I*(q:ℂ)*(gaugeOne e (Y 0) μ:ℂ)) • ψ))=_
    rw [Matrix.mulVec_sub,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]
    rw [Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec]
    let X:=gamma μ*ᵥψ
    let W:=gamma μ*ᵥ(spinConnection (Y 0) μ*ᵥψ)
    let c:ℂ:=(invViel ell b (Y 0) μ μ:ℂ)
    let d0:=gradCoeff d (Y 0) ω k μ
    let a0:=I*(q:ℂ)*(gaugeOne e (Y 0) μ:ℂ)
    change c • (d0 • X+W-a0 • X)=c • ((d0-a0) • X)+c • W
    rw [smul_sub,smul_add,sub_smul,smul_sub]
    abel
  unfold fullAction fullModeMat originalConnectionTerm
  change (∑μ:Ix, (invViel ell b (Y 0) μ μ:ℂ) •
    (gamma μ*ᵥ (realGradient d ω k v Y μ+spinConnection (Y 0) μ*ᵥψ-
      (I*(q:ℂ)*(gaugeOne e (Y 0) μ:ℂ)) • ψ)))-(m:ℂ) • ψ+pauliTerm ell e p*ᵥψ=_
  simp_rw [Row,Finset.sum_add_distrib]
  simp only [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.sum_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  rfl

theorem full_mode_split {ell b z:ℝ}(ep:0<ell)(bp:0<b)(zp:0<z)(e m q p:ℝ)(d:ℂ)(ω k:ℝ):
    fullModeMat ell b z e m q p d ω k=
      (d/(ell:ℂ)) • gamma 0+localMatrix ell b z e m q p ω k:=by
  unfold fullModeMat localMatrix derivativeTerm
  have E(μ:Ix):gradCoeff d z ω k μ=modeCoeff ω k μ+(if μ=0 then d/(z:ℂ) else 0):=by
    fin_cases μ <;>simp [gradCoeff,modeCoeff]
  simp_rw [E]
  have R(μ:Ix):(invViel ell b z μ μ:ℂ) •
       ((modeCoeff ω k μ+(if μ=0 then d/(z:ℂ) else 0)-I*(q:ℂ)*(gaugeOne e z μ:ℂ)) • gamma μ)=
      (invViel ell b z μ μ:ℂ) • ((modeCoeff ω k μ-I*(q:ℂ)*(gaugeOne e z μ:ℂ)) • gamma μ)+
      (if μ=0 then (d/(ell:ℂ)) • gamma 0 else 0):=by
    by_cases H:μ=0
    · subst μ
      simp [invViel,scale,modeCoeff,gaugeOne,smul_smul]
      push_cast
      congr 1
      field_simp [Complex.ofReal_ne_zero.mpr ep.ne',Complex.ofReal_ne_zero.mpr zp.ne']
    · simp [H]
  simp_rw [R,Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq',Finset.mem_univ]
  abel
def reducedMat(ell b z e m q p:ℝ)(d:ℂ)(ω k:ℝ)(s:Fin 2):M2:=
  (d/(ell:ℂ)) • radial2+
  (-I*((ω:ℂ)*(z:ℂ)+(q:ℂ)*(e:ℂ))/(ell:ℂ)) • time2+
  (I*(k:ℂ)/(b:ℂ)) • momentum2 s+
  (-1/(2*(ell:ℂ))) • radial2-(m:ℂ) • 1+
  (I*(p:ℂ)*(e:ℂ)/(ell:ℂ)^2) • (radial2*time2)
theorem embed_add(s:Fin 2)(u w:V2):embed s (u+w)=embed s u+embed s w:=by
  ext i;rcases i with i|i <;>simp [embed] <;>split_ifs <;>simp
theorem embed_sub(s:Fin 2)(u w:V2):embed s (u-w)=embed s u-embed s w:=by
  ext i;rcases i with i|i <;>simp [embed] <;>split_ifs <;>simp
theorem embed_smul(s:Fin 2)(c:ℂ)(u:V2):embed s (c • u)=c • embed s u:=by
  ext i;rcases i with i|i <;>simp [embed] <;>split_ifs <;>simp
theorem true_helicity_action {ell b z:ℝ}(ep:0<ell)(bp:0<b)(zp:0<z)(e m q p:ℝ)
    (d:ℂ)(ω k:ℝ)(s:Fin 2)(u:V2):
    fullModeMat ell b z e m q p d ω k*ᵥembed s u=
      embed s (reducedMat ell b z e m q p d ω k s*ᵥu):=by
  rw [full_mode_split ep bp zp,actual_local_matrix ep bp zp]
  unfold reducedMat
  simp only [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,radial_embed,time_embed,momentum_embed,pauli_embed,
    embed_add,embed_sub,embed_smul]
  abel
def physicalK(ell b e p k:ℝ)(s:Fin 2):ℝ:=helicity s*k*ell/b+p*e/ell
def physicalQ(e q z ω:ℝ):ℝ:=q*e+ω*z
def physicalM(ell m:ℝ):ℝ:=m*ell
theorem normalize_reduced {ell b z:ℝ}(ep:0<ell)(bp:0<b)(e m q p:ℝ)(d:ℂ)(ω k:ℝ)(s:Fin 2):
    (ell:ℂ) • (radial2*reducedMat ell b z e m q p d ω k s)=
      (d-1/2) • (1:M2)-indicial (physicalM ell m) (physicalQ e q z ω) (physicalK ell b e p k s):=by
  unfold reducedMat physicalK physicalM physicalQ
  rw [momentum_sign]
  ext i j
  simp only [Matrix.smul_apply,Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply,smul_eq_mul,Fin.sum_univ_two]
  fin_cases i <;>fin_cases j <;>
    norm_num [radial2,time2,indicial,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Matrix.add_apply,Matrix.sub_apply] <;>
    push_cast <;>field_simp [Complex.ofReal_ne_zero.mpr ep.ne',Complex.ofReal_ne_zero.mpr bp.ne'] <;>ring

theorem radial2_square:radial2*radial2=1:=by
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [radial2,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
theorem true_reduced_kernel {ell b z:ℝ}(ep:0<ell)(bp:0<b)(e m q p:ℝ)(d:ℂ)(ω k:ℝ)(s:Fin 2)(u:V2):
    reducedMat ell b z e m q p d ω k s*ᵥu=0 ↔
      indicial (physicalM ell m) (physicalQ e q z ω) (physicalK ell b e p k s)*ᵥu=(d-1/2) • u:=by
  have T:=congrArg (fun M:M2=>M*ᵥu) (normalize_reduced (z:=z) ep bp e m q p d ω k s)
  simp only [Matrix.smul_mulVec,←Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec] at T
  constructor
  · intro H
    rw [H,Matrix.mulVec_zero,smul_zero] at T
    exact (sub_eq_zero.mp T.symm).symm
  · intro H
    rw [H,sub_self] at T
    have R:= (smul_eq_zero.mp T).resolve_left (Complex.ofReal_ne_zero.mpr ep.ne')
    have S:=congrArg (fun w:V2=>radial2*ᵥw) R
    rw [Matrix.mulVec_mulVec,radial2_square,one_mulVec,Matrix.mulVec_zero] at S
    exact S
theorem physical_indicial_field {ell b:ℝ}(ep:0<ell)(bp:0<b)(e m q p k:ℝ)(ν:ℂ)(s:Fin 2)(u:V2)
    (N:u≠0)(H:indicial (physicalM ell m) (q*e) (physicalK ell b e p k s)*ᵥu=ν • u):
    ∀Y:Ix→ℝ,0<Y 0→
      spinField (1/2+ν) 0 k (embed s u) Y≠0 ∧ fullAction ell b e m q p (1/2+ν) 0 k (embed s u) Y=0:=by
  intro Y yp
  refine ⟨mode_nonzero _ _ _ _ (fun h=>N ((embed_zero s u).1 h)) _,?_⟩
  rw [actual_field_action ell b e m q p _ _ _ _ _ yp]
  unfold spinField
  rw [Matrix.mulVec_smul,true_helicity_action ep bp yp]
  have T:reducedMat ell b (Y 0) e m q p (1/2+ν) 0 k s*ᵥu=0:=by
    apply (true_reduced_kernel (z:=Y 0) ep bp _ _ _ _ _ _ _ _ _).2
    convert H using 1 <;>simp [physicalQ] <;>ring
  rw [T]
  have E:embed s (0:V2)=0:=(embed_zero s 0).2 rfl
  rw [E,smul_zero]
#print axioms actual_field_action
#print axioms true_helicity_action
#print axioms physical_indicial_field
end AdS5CFT4.Gauge.RNDirac
