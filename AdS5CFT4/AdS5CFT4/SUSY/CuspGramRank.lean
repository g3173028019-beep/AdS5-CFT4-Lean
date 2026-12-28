import AdS5CFT4.SUSY.CuspGramAdapted
import AdS5CFT4.SUSY.DGRTCount

/-! Actual gate involution on positive complex Weyl seeds. Use
the previously verified trace-flip/projection lemmas from the
sphere-Wilson argument as mathematics, not the DGRT source
equations. A spare Clifford vector orthogonal to any four
selected unit directions exists by true finite-dimensional
rank, rather than assigning a preselected unused coordinate. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.WilsonCusp
open IIBSpin EuInstanton
open ZaremboCalibration (dot dot_comm dot_add dot_sub dot_smul dot_sub_right dot_smul_right dot_nonneg dot_zero)
open DGRT (trace_anti proj proj_gate gate_proj_comm proj_fix C_sq)

def plane(t n:X):M32:=Complex.I • (slash t*slash n)
lemma plane_sq {t n:X}(ht:dot t t=1)(hn:dot n n=1)(h:dot t n=0):plane t n*plane t n=1:=by
 unfold plane
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul]
 have A:=slash_anti h
 calc
  _= -(slash t*(slash n*slash t)*slash n):=by noncomm_ring
  _=(slash t*slash t)*(slash n*slash n):=by rw [show slash n*slash t= -(slash t*slash n) by rw [A,neg_neg]];noncomm_ring
  _=_:=by rw [slash_sq,slash_sq,ht,hn,Complex.ofReal_one,one_smul,one_mul]
lemma chir_plane(t n:X):chirality*plane t n=plane t n*chirality:=by
 unfold plane
 rw [mul_smul_comm,smul_mul_assoc]
 apply congrArg (fun A:M32=>Complex.I • A)
 rw [←mul_assoc,slash_chiral,neg_mul,mul_assoc,slash_chiral,mul_neg,neg_neg,←mul_assoc]
lemma gate_plane_eq {t n:X}(ht:dot t t=1):gate t n=(-Complex.I) • (slash t*(plane t n-1)):=by
 unfold gate plane
 rw [mul_sub,mul_one,mul_smul_comm,←mul_assoc,slash_sq,ht,Complex.ofReal_one,one_smul,one_mul,smul_sub,smul_smul]
 rw [neg_mul,Complex.I_mul_I,neg_neg,one_smul,neg_smul,sub_neg_eq_add,add_comm]
lemma gate_iff_fixed {t n:X}(ht:dot t t=1)(v:V):
 gate t n*ᵥ v=0↔plane t n*ᵥ v=v:=by
 rw [gate_plane_eq ht,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec]
 constructor
 · intro H
   have E:slash t*ᵥ (plane t n*ᵥ v-v)=0:=(smul_eq_zero.mp H).resolve_left (by simp)
   have F:=congrArg (fun u:V=>slash t*ᵥ u) E
   rw [Matrix.mulVec_mulVec,slash_sq,ht,Complex.ofReal_one,one_smul,Matrix.one_mulVec,Matrix.mulVec_zero] at F
   exact sub_eq_zero.mp F
 · intro H;rw [H,sub_self,Matrix.mulVec_zero,smul_zero]
lemma slash_plane_flip {t n:X}(ht:dot t t=1)(h:dot t n=0):
 slash t*plane t n= -(plane t n*slash t):=by
 unfold plane
 rw [mul_smul_comm,smul_mul_assoc,←smul_neg]
 apply congrArg (fun A:M32=>Complex.I • A)
 rw [←mul_assoc,slash_sq,ht,Complex.ofReal_one,one_smul,one_mul,mul_assoc,
  show slash n*slash t= -(slash t*slash n) by rw [slash_anti h,neg_neg],mul_neg,neg_neg,←mul_assoc,
  slash_sq,ht,Complex.ofReal_one,one_smul,one_mul]
lemma slash_plane_comm {x t n:X}(ht:dot x t=0)(hn:dot x n=0):
 slash x*plane t n=plane t n*slash x:=by
 unfold plane
 rw [mul_smul_comm,smul_mul_assoc]
 apply congrArg (fun A:M32=>Complex.I • A)
 rw [←mul_assoc,slash_anti ht,neg_mul,mul_assoc,slash_anti hn,mul_neg,neg_neg,←mul_assoc]
lemma plane_comm {t n u m:X}(h1:dot t u=0)(h2:dot n u=0)(h3:dot t m=0)(h4:dot n m=0):
 plane t n*plane u m=plane u m*plane t n:=by
 unfold plane
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul,
     smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul]
 calc
  _= -(slash t*(slash n*slash u)*slash m):=by noncomm_ring
  _=(slash t*slash u)*(slash n*slash m):=by rw [slash_anti h2];noncomm_ring
  _=(slash u*slash t)*(slash m*slash n):=by rw [slash_anti h1,slash_anti h4];noncomm_ring
  _= -(slash u*(slash m*slash t)*slash n):=by
   rw [show slash m*slash t= -(slash t*slash m) by rw [slash_anti h3,neg_neg]]
   noncomm_ring
  _=_:=by noncomm_ring

/-- Rank gives a nonzero vector orthogonal to any four selected real
vectors in this actual 10-label Clifford space. Normalization uses
the measured positive norm, not a genericity hypothesis. -/
theorem spare(v:Fin 4→X):∃w:X,dot w w=1∧∀j,dot w (v j)=0:=by
 let F:X→ₗ[ℝ](Fin 4→ℝ):=
  { toFun:=fun w j=>dot w (v j)
    map_add':=by intro u w;funext j;exact dot_add u w (v j)
    map_smul':=by intro c u;funext j;exact dot_smul c u (v j) }
 have hF:¬Function.Injective F:=by
  intro h
  have H:=LinearMap.finrank_le_finrank_of_injective h
  norm_num [X,I10,Module.finrank_fintype_fun_eq_card] at H
 obtain ⟨a,b,E,N⟩:=Function.not_injective_iff.mp hF
 have J:a-b≠0:=sub_ne_zero.mpr N
 have K:0<dot (a-b) (a-b):=lt_of_le_of_ne (dot_nonneg _) (Ne.symm (fun h=>
   J ((dot_zero _).mp h)))
 let r:=Real.sqrt (dot (a-b) (a-b))
 have rp:0<r:=Real.sqrt_pos.2 K
 refine ⟨r⁻¹ • (a-b),?_,?_⟩
 · rw [dot_smul,dot_smul_right]
   have R:r^2=dot (a-b) (a-b):=Real.sq_sqrt K.le
   rw [←R]
   field_simp [rp.ne']
 · intro j
   rw [dot_smul,dot_sub]
   have C:dot a (v j)=dot b (v j):=congrFun E j
   rw [C,sub_self,mul_zero]
lemma trace_chir:Matrix.trace chirality=0:=DGRT.trace_C
lemma trace_plane {t n:X}(ht:dot t t=1)(h:dot t n=0):Matrix.trace (plane t n)=0:=by
 apply trace_anti
 · rw [slash_sq,ht,Complex.ofReal_one,one_smul]
 · exact slash_plane_flip ht h
lemma trace_chir_plane(t n:X):Matrix.trace (chirality*plane t n)=0:=by
 obtain ⟨w,hw,ho⟩:=spare ![t,n,t,n]
 have A:dot w t=0:=ho 0
 have B:dot w n=0:=ho 1
 apply trace_anti
 · rw [slash_sq,hw,Complex.ofReal_one,one_smul]
 · rw [←mul_assoc,show slash w*chirality= -(chirality*slash w) by rw [slash_chiral,neg_neg],
      neg_mul,mul_assoc,slash_plane_comm A B,←mul_assoc]

#print axioms gate_iff_fixed
#print axioms plane_comm
#print axioms spare
#print axioms trace_chir_plane
end AdS5CFT4.SUSY.WilsonCusp
