import AdS5CFT4.SUSY.PWMMVectorCubic
/-! Explicit Lagrange projectors of the physical magnetic curl.
For positive orbital spin ℓ the three roots are ℓ,−1,−ℓ−1,
giving the exact vector Hessian branches (ℓ+1)²,0,ℓ² in
units (2/R)². No completeness claim by mere degree counting:
the sum of actual operators is the identity. -/
noncomputable section
namespace AdS5CFT4.SUSY.PWMM
theorem projections_sum(k:ℕ)(r u v:ℂ)(a:XYZ k)
 (ru:r≠u)(rv:r≠v)(uv:u≠v):
 projection k r u v a+projection k u v r a+projection k v r u a=a:=by
 let d₁:ℂ:=((r-u)*(r-v))⁻¹
 let d₂:ℂ:=((u-v)*(u-r))⁻¹
 let d₃:ℂ:=((v-r)*(v-u))⁻¹
 have H₁:d₁+d₂+d₃=0:=by
  dsimp [d₁,d₂,d₃]
  field_simp [sub_ne_zero.mpr ru,sub_ne_zero.mpr rv,sub_ne_zero.mpr uv,
    sub_ne_zero.mpr ru.symm,sub_ne_zero.mpr rv.symm,sub_ne_zero.mpr uv.symm] <;>ring
 have H₂: -(d₁*(u+v)+d₂*(v+r)+d₃*(r+u))=0:=by
  dsimp [d₁,d₂,d₃]
  field_simp [sub_ne_zero.mpr ru,sub_ne_zero.mpr rv,sub_ne_zero.mpr uv,
    sub_ne_zero.mpr ru.symm,sub_ne_zero.mpr rv.symm,sub_ne_zero.mpr uv.symm] <;>ring
 have H₃:d₁*(u*v)+d₂*(v*r)+d₃*(r*u)=1:=by
  dsimp [d₁,d₂,d₃]
  field_simp [sub_ne_zero.mpr ru,sub_ne_zero.mpr rv,sub_ne_zero.mpr uv,
    sub_ne_zero.mpr ru.symm,sub_ne_zero.mpr rv.symm,sub_ne_zero.mpr uv.symm] <;>ring
 change d₁ • numerator k u v a+d₂ • numerator k v r a+d₃ • numerator k r u a=a
 calc
  _=(d₁+d₂+d₃) • T2 k a+(-(d₁*(u+v)+d₂*(v+r)+d₃*(r+u))) • curl k a+
     (d₁*(u*v)+d₂*(v*r)+d₃*(r*u)) • a:=by unfold numerator;module
  _=a:=by rw [H₁,H₂,H₃];simp
def hi(k l:ℕ)(a:XYZ k):XYZ k:=projection k (l:ℂ) (-1) (-(l:ℂ)-1) a
def mid(k l:ℕ)(a:XYZ k):XYZ k:=projection k (-1) (-(l:ℂ)-1) (l:ℂ) a
def low(k l:ℕ)(a:XYZ k):XYZ k:=projection k (-(l:ℂ)-1) (l:ℂ) (-1) a
theorem actual_decomposition(k l:ℕ)(hl:0<l)(a:XYZ k):
 hi k l a+mid k l a+low k l a=a:=by
 unfold hi mid low
 apply projections_sum
 all_goals intro H
 all_goals have E:=congrArg Complex.re H
 all_goals simp at E
 all_goals have P:(0:ℝ)<l:=by exact_mod_cast hl
 all_goals linarith
theorem actual_curl_branches(k l:ℕ)(a:XYZ k)(h:vecC k a=((l:ℂ)*(l+1)) • a):
 curl k (hi k l a)=(l:ℂ) • hi k l a∧
 curl k (mid k l a)=(-1:ℂ) • mid k l a∧
 curl k (low k l a)=(-(l:ℂ)-1) • low k l a:=by
 unfold hi mid low
 refine ⟨actual_projection_eigen k _ _ _ _ a h (by ring) (by ring) (by ring),?_,?_⟩
 · exact actual_projection_eigen k _ _ _ _ a h (by ring) (by ring) (by ring)
 · exact actual_projection_eigen k _ _ _ _ a h (by ring) (by ring) (by ring)
theorem actual_hessian_branches(k l:ℕ)(a:XYZ k)(h:vecC k a=((l:ℂ)*(l+1)) • a):
 linearHessian k (hi k l a)=((l:ℂ)+1)^2 • hi k l a∧
 linearHessian k (mid k l a)=0∧
 linearHessian k (low k l a)=(l:ℂ)^2 • low k l a:=by
 obtain ⟨H,M,L⟩:=actual_curl_branches k l a h
 refine ⟨?_,?_,?_⟩
 · rw [hessian_eigen k _ _ H,add_comm (1:ℂ)]
 · rw [hessian_eigen k _ _ M];norm_num
 · rw [hessian_eigen k _ _ L]
   congr 1;ring
#print axioms projections_sum
#print axioms actual_decomposition
#print axioms actual_curl_branches
#print axioms actual_hessian_branches
end AdS5CFT4.SUSY.PWMM
