import AdS5CFT4.Gauge.SO6HiggsKinetic
/-! Goldstone direction is the derivative of an actual real plane
rotation of the constant scalar, not an independent Stückelberg field.
Its physical covariant derivative consists of the same (dχ+gA) matrix
direction. The local broken-plane mass is normalized by the original
kinetic density in the previous leaf. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix
open AdS5CFT4.Gauge.IIBLinear (EntryJet)
def planeProj(i j:Fin 6):Mat:=Matrix.single i i 1+Matrix.single j j 1
theorem plane_one_single(i j:Fin 6):
    plane i j 1=Matrix.single i j 1-Matrix.single j i 1:=by
  ext r s
  simp only [plane,pairField,Matrix.sub_apply,Matrix.single_apply]
  simp only [show (i=r ∧ j=s)↔(r=i ∧ s=j) by tauto,
    show (j=r ∧ i=s)↔(r=j ∧ s=i) by tauto]
  split_ifs <;> ring
theorem planeProj_symm(i j:Fin 6):(planeProj i j)ᵀ=planeProj i j:=by
  simp [planeProj,Matrix.transpose_add,Matrix.transpose_single]
theorem planeProj_idem(i j:Fin 6)(h:i≠j):planeProj i j*planeProj i j=planeProj i j:=by
  simp [planeProj,Matrix.add_mul,Matrix.mul_add,h,Ne.symm h]
theorem plane_sq(i j:Fin 6)(h:i≠j):plane i j 1*plane i j 1= -planeProj i j:=by
  rw [plane_one_single]
  simp [planeProj,Matrix.sub_mul,Matrix.mul_sub,h,Ne.symm h]
  abel
theorem planeProj_left(i j:Fin 6)(h:i≠j):planeProj i j*plane i j 1=plane i j 1:=by
  rw [plane_one_single]
  simp [planeProj,Matrix.add_mul,Matrix.mul_sub,h,Ne.symm h]
theorem planeProj_right(i j:Fin 6)(h:i≠j):plane i j 1*planeProj i j=plane i j 1:=by
  rw [plane_one_single]
  simp [planeProj,Matrix.sub_mul,Matrix.mul_add,h,Ne.symm h]
  <;> abel

def rotPlane(i j:Fin 6)(θ:ℝ):Mat:=
  1+(Real.cos θ-1)•planeProj i j+Real.sin θ•plane i j 1
theorem rot_zero(i j:Fin 6):rotPlane i j 0=1:=by simp [rotPlane]
theorem rot_orthogonal(i j:Fin 6)(h:i≠j)(θ:ℝ):
    rotPlane i j θ*(rotPlane i j θ)ᵀ=1:=by
  let P:=planeProj i j
  let J:=plane i j 1
  let a:=Real.cos θ-1
  let b:=Real.sin θ
  have pp:P*P=P:=planeProj_idem i j h
  have jj:J*J= -P:=plane_sq i j h
  have pj:P*J=J:=planeProj_left i j h
  have jp:J*P=J:=planeProj_right i j h
  have M:(1+a•P+b•J)*(1+a•P-b•J)=(1:Mat)+(2*a+a^2+b^2)•P:=by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_neg,one_mul,mul_one,pp,jj,pj,jp]
    module
  have tr:(rotPlane i j θ)ᵀ=1+a•P-b•J:=by
    simp [rotPlane,P,J,a,b,Matrix.transpose_add,Matrix.transpose_smul,planeProj_symm,
      plane_skew,smul_neg,sub_eq_add_neg]
  have E:2*a+a^2+b^2=0:=by
    dsimp [a,b]
    linear_combination Real.sin_sq_add_cos_sq θ
  change (1+a•P+b•J)*(rotPlane i j θ)ᵀ=1
  rw [tr,M,E,zero_smul,add_zero]

theorem rot_actualJet0(i j:Fin 6):EntryJet (rotPlane i j) (plane i j 1) 0:=by
  intro r s
  have C:HasDerivAt (fun θ=>Real.cos θ-1) 0 0:=by
    simpa using (Real.hasDerivAt_cos 0).sub_const 1
  have S:HasDerivAt Real.sin 1 0:=by simpa using Real.hasDerivAt_sin 0
  have D:=((C.mul_const (planeProj i j r s)).const_add ((1:Mat) r s)).fun_add
    (S.mul_const (plane i j 1 r s))
  simpa [rotPlane,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] using D

theorem actual_rotated_scalar(T:Mat)(i j:Fin 6):
    EntryJet (fun θ=>rotPlane i j θ*T*(rotPlane i j θ)ᵀ)
      (bracket (plane i j 1) T) 0:=by
  have C:EntryJet (fun _:ℝ=>T) 0 0:=fun r s=>by simpa using hasDerivAt_const (0:ℝ) (T r s)
  have X:EntryJet (fun θ=>(rotPlane i j θ)ᵀ) ((plane i j 1)ᵀ) 0:=fun r s=>
    rot_actualJet0 i j s r
  have H:=productJet (productJet (rot_actualJet0 i j) C) X
  simpa [rot_zero,plane_skew,bracket,sub_eq_add_neg] using H

def goldstoneCov(v:EigenSix)(i j:Fin 6)(g x χd:ℝ):Mat:=
  cov g (plane i j x) (diagonal v) (bracket (plane i j χd) (diagonal v))
theorem goldstoneCov_exact(v:EigenSix)(i j:Fin 6)(hij:i≠j)(g x χd:ℝ):
    goldstoneCov v i j g x χd=
      pairField i j ((v j-v i)*(χd+g*x)) ((v j-v i)*(χd+g*x)):=by
  unfold goldstoneCov cov plane
  rw [pair_bracket v i j hij,pair_bracket v i j hij]
  ext r s
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,pairField]
  by_cases ri:r=i <;> by_cases rj:r=j <;> by_cases si:s=i <;> by_cases sj:s=j <;>
    simp [ri,rj,si,sj,hij,Ne.symm hij] <;>ring

theorem actual_goldstone_gauge_invariance(v:EigenSix)(i j:Fin 6)(hij:i≠j)(g x χd ld:ℝ)(hg:g≠0):
    goldstoneCov v i j g (x-ld/g) (χd+ld)=goldstoneCov v i j g x χd:=by
  rw [goldstoneCov_exact v i j hij,goldstoneCov_exact v i j hij]
  have E:χd+ld+g*(x-ld/g)=χd+g*x:=by field_simp;ring
  rw [E]
#print axioms rot_orthogonal
#print axioms actual_rotated_scalar
#print axioms actual_goldstone_gauge_invariance
end AdS5CFT4.Gauge.SO6
