import AdS5CFT4.SUSY.SchurGiantPlaneRotation
/-! Dual spherical giant wrapping the actual AdS spatial S3 and
orbiting the internal circle at φdot=1/L. Source hep-th/0008015
Eq91 with the stated opposite orientation condition, expressed
as +1 physical projector in our lower-time Clifford convention.
Unit orthonormal S3 frame; a=coshα,b=sinhα>0. -/
noncomputable section
open Matrix BigOperators Real
open scoped Kronecker
namespace AdS5CFT4.SUSY.IIBSpin
open SphereSpin SpatialTwist

def dualRadial:M16:=aK rGamma
def dualMetric(L a b:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
 Matrix.diagonal ![-a^2+1,(L*b)^2,(L*b)^2,(L*b)^2]
def dualTime(a:ℝ)(T:M):M32:=(a:ℂ) • GALower 0+oddS T
def dualSpace(L b:ℝ)(i:Fin 3):M32:=((L*b:ℝ):ℂ) • GALower i.succ.castSucc
def dualVol(L a b:ℝ)(T:M):M32:=
 dualTime a T*dualSpace L b 0*dualSpace L b 1*dualSpace L b 2
def dualD3Kappa(L a b:ℝ)(T:M):M32:=
 (Complex.I/(√(-Matrix.det (dualMetric L a b)):ℝ)) • dualVol L a b T
theorem dual_metric_det(L a b:ℝ)(h:a^2-b^2=1):
 Matrix.det (dualMetric L a b)= -(L^6*b^8):=by
 rw [dualMetric,Matrix.det_diagonal]
 norm_num [Fin.prod_univ_succ]
 linear_combination -(L^6*b^6)*h
lemma dual_metric_volume{L a b:ℝ}(hL:0<L)(hb:0<b)(h:a^2-b^2=1):
 √(-Matrix.det (dualMetric L a b))=L^3*b^4:=by
 rw [dual_metric_det L a b h,neg_neg,show L^6*b^8=(L^3*b^4)^2 by ring,
  Real.sqrt_sq (by positivity)]
lemma dual_space_word(L b:ℝ):
 dualSpace L b 0*dualSpace L b 1*dualSpace L b 2=
 ((L*b:ℝ):ℂ)^3 • oddA (gLower 1*gLower 2*gLower 3):=by
 unfold dualSpace
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul,GALower_odd,aa,ea]
 change (((L*b:ℝ):ℂ)*(((L*b:ℝ):ℂ)*((L*b:ℝ):ℂ))) • oddA (gLower 1*gLower 2*gLower 3)=_
 congr 1;ring
lemma dual_normalized{L a b:ℝ}(hL:0<L)(hb:0<b)(h:a^2-b^2=1)(T:M):
 dualD3Kappa L a b T=(Complex.I/(b:ℂ)) • (dualTime a T*oddA (gLower 1*gLower 2*gLower 3)):=by
 rw [dualD3Kappa,dual_metric_volume hL hb h,dualVol,
     show dualTime a T*dualSpace L b 0*dualSpace L b 1*dualSpace L b 2=
       dualTime a T*(dualSpace L b 0*dualSpace L b 1*dualSpace L b 2) by noncomm_ring,
     dual_space_word,mul_smul_comm,smul_smul]
 congr 1
 push_cast
 field_simp [show (L:ℂ)≠0 by exact_mod_cast hL.ne',show (b:ℂ)≠0 by exact_mod_cast hb.ne']
lemma gLower_spatial_triple:gLower 1*gLower 2*gLower 3=Complex.I • (gLower 0*rGamma):=by
 have Q:gLower 0*gLower 0= -(1:M):=by rw [lower_diag];norm_num [η]
 have E:gLower 0*(gLower 1*gLower 2*gLower 3)=(-Complex.I) • rGamma:=by
  rw [show gLower 0*(gLower 1*gLower 2*gLower 3)=gLower 0*gLower 1*gLower 2*gLower 3 by noncomm_ring,gLower_word]
 calc
  _= -(gLower 0*(gLower 0*(gLower 1*gLower 2*gLower 3))):=by rw [←mul_assoc,Q,neg_mul,one_mul,neg_neg]
  _=_:=by rw [E,mul_smul_comm,neg_smul,neg_neg]
lemma Sodd_Aodd_block(A B:M):
 (oddS A*oddA B).submatrix Sum.inl Sum.inl=Complex.I • (A⊗ₖ B):=by
 unfold oddS oddA
 rw [Matrix.fromBlocks_multiply]
 simp only [zero_mul,zero_add,add_zero,smul_mul_assoc]
 change Complex.I • (sK A*aK B)=_
 rw [sK,aK,←Matrix.mul_kronecker_mul,mul_one,one_mul]
theorem phi_circle_tau(φ:ℝ):τdir (planeN φ) (planeP φ)=Complex.I • rB 0:=by
 have E:pairSlash (planeN φ) (planeP φ)=rB 0:=by
  have H:=plane_pair_constant φ
  rw [pairSlash_anti _ _ (planeNP_orth φ),neg_inj] at H
  exact H
 unfold τdir SphereSpin.c
 rw [upper_smul]
 change Complex.I • pairSlash (planeN φ) (planeP φ)=_
 rw [E]
/-- The genuine positive-half normalized dual giant projector. -/
def dualGate(a b:ℝ):M16:=(1/b:ℝ) • (((a:ℝ) • (1:M16)-giantConstantA)*dualRadial)
theorem dual_gate_actual{L a b:ℝ}(hL:0<L)(hb:0<b)(h:a^2-b^2=1)(φ:ℝ):
 (dualD3Kappa L a b (τdir (planeN φ) (planeP φ))).submatrix Sum.inl Sum.inl=dualGate a b:=by
 rw [dual_normalized hL hb h,dualTime,GALower_odd,add_mul,smul_mul_assoc,aa,
   show gLower 0*(gLower 1*gLower 2*gLower 3)=(-Complex.I) • rGamma by
    rw [show gLower 0*(gLower 1*gLower 2*gLower 3)=gLower 0*gLower 1*gLower 2*gLower 3 by noncomm_ring,gLower_word]]
 change (Complex.I/(b:ℂ)) • ((a:ℂ) • (evenA ((-Complex.I) • rGamma)).submatrix Sum.inl Sum.inl+
   (oddS (τdir (planeN φ) (planeP φ))*oddA (gLower 1*gLower 2*gLower 3)).submatrix Sum.inl Sum.inl)=_
 rw [Sodd_Aodd_block,gLower_spatial_triple,phi_circle_tau]
 change (Complex.I/(b:ℂ)) • ((a:ℂ) • aK ((-Complex.I) • rGamma)+
      Complex.I • ((Complex.I • rB 0)⊗ₖ (Complex.I • (gLower 0*rGamma))))=_
 rw [aK_smul,Matrix.smul_kronecker,Matrix.kronecker_smul]
 unfold dualGate dualRadial giantConstantA aK
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_sub,Matrix.sub_mul,smul_mul_assoc,
    one_mul,←Matrix.mul_kronecker_mul,one_mul,smul_add,smul_smul]
 have E:Complex.I/(b:ℂ)*((a:ℂ)*(-Complex.I))=((1/b:ℝ):ℂ)*(a:ℂ):=by
  push_cast
  field_simp [show (b:ℂ)≠0 by exact_mod_cast hb.ne']
  ring_nf;rw [pow_two,Complex.I_mul_I];ring
 have F:Complex.I/(b:ℂ)*(Complex.I*(Complex.I*Complex.I))=((1/b:ℝ):ℂ):=by
  push_cast
  field_simp [show (b:ℂ)≠0 by exact_mod_cast hb.ne']
  have H:Complex.I^4=(1:ℂ):=by
   calc
    _=(Complex.I*Complex.I)^2:=by ring
    _=_:=by rw [Complex.I_mul_I];norm_num
  ring_nf;rw [H]
 rw [E,F,mul_one]
 have N:(-(rB 0))⊗ₖ (gLower 0*rGamma)= -((rB 0)⊗ₖ (gLower 0*rGamma)):=by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [Matrix.kronecker_apply]
 rw [N,smul_neg,sub_neg_eq_add]
 rfl
#print axioms dual_metric_det
#print axioms dual_gate_actual
end AdS5CFT4.SUSY.IIBSpin
