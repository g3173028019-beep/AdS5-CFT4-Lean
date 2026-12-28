import AdS5CFT4.SUSY.EuclideanD3FluxCount
/-! The original two-block selfdual flux kappa matrix is a
genuine involution on the entire 32-complex-component positive
Weyl doublet, not only on the eight selected compatible seeds.
Its normalization is exactly the measured DBI square root. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.EuD3
open Latitude

lemma J_sq:J*J=(-2:ℂ) • (1-H):=by
 unfold J
 rw [add_mul,mul_add,mul_add,U_sq,V_sq,←UV_comm,←true_volume]
 module
lemma j_square(v:V16):jOp (jOp v)=(-2:ℂ) • (v-pureH v):=by
 apply left_inj_real
 rw [j_full,j_full,Matrix.mulVec_mulVec,J_sq,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,
   left_smul,←h_full]
 rw [show left (v-pureH v)=left v-left (pureH v) by
       rw [sub_eq_add_neg,left_add,left_neg,sub_eq_add_neg]]
lemma plus_minus(f:ℝ)(v:V16):plus f (minus f v)=nrm f^2 • v:=by
 unfold plus minus nrm
 simp only [map_add,map_sub,map_smul,pureH2,Hj,jH,j_square]
 module
lemma minus_plus(f:ℝ)(v:V16):minus f (plus f v)=nrm f^2 • v:=by
 unfold plus minus nrm
 simp only [map_add,map_sub,map_smul,pureH2,Hj,jH,j_square]
 module
lemma plus_smul(f:ℝ)(a:ℂ)(v:V16):plus f (a • v)=a • plus f v:=by
 unfold plus;rw [map_smul,map_smul];module
lemma minus_smul(f:ℝ)(a:ℂ)(v:V16):minus f (a • v)=a • minus f v:=by
 unfold minus;rw [map_smul,map_smul];module
lemma back_smul(a:ℂ)(v:V16):back (a • v)=a • back v:=by unfold back;module
lemma minus_back(f:ℝ)(v:V16):minus f (back v)=back (minus f v):=minus_smul f _ _
lemma inverse_twice(f:ℝ)(u:V16):
 (nrm f)⁻¹ • ((nrm f)⁻¹ • (nrm f^2 • u))=u:=by
 rw [smul_smul,smul_smul]
 have E:(nrm f)⁻¹*(nrm f)⁻¹*nrm f^2=1:=by
  field_simp [nrm_ne f]
 rw [E,one_smul]
theorem physical_kappa_square(f:ℝ)(e:Pair):fluxKappa f (fluxKappa f e)=e:=by
 obtain ⟨u,v⟩:=e
 apply Prod.ext
 · change (nrm f)⁻¹ • back (plus f ((nrm f)⁻¹ • rot (minus f u)))=u
   rw [plus_smul,back_smul,plus_rot,back_rot,plus_minus,inverse_twice]
 · change (nrm f)⁻¹ • rot (minus f ((nrm f)⁻¹ • back (plus f v)))=v
   rw [minus_smul,rot_scale,minus_back,rot_back,minus_plus,inverse_twice]
#print axioms J_sq
#print axioms physical_kappa_square
end AdS5CFT4.SUSY.IIBSpin.EuD3
