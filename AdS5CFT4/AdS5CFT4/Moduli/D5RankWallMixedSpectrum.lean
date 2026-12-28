import AdS5CFT4.Moduli.D5RankWallMixedMeasure
noncomputable section
open Matrix Real
namespace AdS5CFT4.Moduli.D5RankWallMixed
/-- Actual two radial jets under the open coordinate y=C z. -/
theorem actual_graph_pullback(C z:ℝ)(φ:ℝ→ℝ)(u:ℝ)(h:HasDerivAt φ u (C*z)):
 HasDerivAt (fun s=>C*s*φ (C*s)) (C*(φ (C*z)+C*z*u)) z:=by
 have J:HasDerivAt (fun s:ℝ=>C*s) C z:=by simpa only [mul_one] using (hasDerivAt_id' z).const_mul C
 convert J.mul (h.comp z J) using 1
 · rfl
 · simp only [Function.comp_apply];ring

theorem actual_gauge_pullback(C R z:ℝ)(β:ℝ→ℝ)(u:ℝ)(h:HasDerivAt β u (C*z)):
 HasDerivAt (fun s=>C/R*β (C*s)) (C^2/R*u) z:=by
 have J:HasDerivAt (fun s:ℝ=>C*s) C z:=by simpa only [mul_one] using (hasDerivAt_id' z).const_mul C
 convert (h.comp z J).const_mul (C/R) using 1
 · rfl
 · ring

def preCanonical(y R φ u β v pφ pβ:ℝ):ℝ:=
 ((φ+y*u)^2+y^2*pφ+R^2*φ^2+R^2*β^2+8*R*φ*β)/y^4+(pβ+v^2)/y^2
/-- C²=c=1+q², R²=l(l+1), both positive. The coefficient C³ is
physical from the original frame measure and actual inverse radial
gradient; R handles the coexact mode norm. -/
theorem actual_density_transform(q:ℝ){C R y:ℝ}(hc:0<C)(hr:0<R)(hy:0<y)(h:C^2=c q)
 (φ u β v pφ pβ:ℝ):
 bulkDensity q (y/C) (R^2) (y*φ) (C*(φ+y*u)) (C/R*β) (C^2/R*v)
   (y^2*pφ) ((C/R)^2*pβ)/C=C^3/2*preCanonical y R φ u β v pφ pβ:=by
 unfold bulkDensity preCanonical
 rw [←h]
 field_simp [hc.ne',hr.ne',hy.ne'] <;>ring

def canonical(y R φ u β v pφ pβ:ℝ):ℝ:=
 (u^2+pφ+v^2+pβ)/y^2+((R^2+4)*φ^2+R^2*β^2+8*R*φ*β)/y^4

theorem actual_normal_boundary {y:ℝ}(hy:0<y)(φ:ℝ→ℝ)(u:ℝ)(hx:HasDerivAt φ u y):
 HasDerivAt (fun s=>φ s^2/s^3) ((φ y+y*u)^2/y^4-u^2/y^2-4*φ y^2/y^4) y:=by
 apply ((hx.pow 2).div (hasDerivAt_pow 3 y) (pow_ne_zero 3 hy.ne')).congr_deriv
 simp only [Pi.pow_apply]
 field_simp [hy.ne'] <;>ring

theorem actual_canonical_boundary {y:ℝ}(hy:0<y)(φ:ℝ→ℝ)(u R β v pφ pβ:ℝ)(hx:HasDerivAt φ u y):
 preCanonical y R (φ y) u β v pφ pβ=canonical y R (φ y) u β v pφ pβ+deriv (fun s=>φ s^2/s^3) y:=by
 rw [(actual_normal_boundary hy φ u hx).deriv]
 unfold preCanonical canonical;field_simp [hy.ne'] <;>ring

def ae(l:ℕ):ℝ:=(l:ℝ)*((l:ℝ)+1)
def mass(l:ℕ):Matrix (Fin 2) (Fin 2) ℝ:=!![ae l+4,4*sqrt (ae l);4*sqrt (ae l),ae l]
def eigenFrames(l:ℕ):Matrix (Fin 2) (Fin 2) ℝ:=!![(l:ℝ)+1,-(l:ℝ);sqrt (ae l),sqrt (ae l)]
def mplus(l:ℕ):ℝ:=((l:ℝ)+1)*((l:ℝ)+4)
def mminus(l:ℕ):ℝ:=(l:ℝ)*((l:ℝ)-3)
theorem actual_mass_form(l:ℕ)(φ β:ℝ):
 let v:Fin 2→ℝ:=![φ,β]
 ∑i:Fin 2,∑j:Fin 2,v i*mass l i j*v j=(sqrt (ae l)^2+4)*φ^2+ae l*β^2+8*sqrt (ae l)*φ*β:=by
 dsimp only
 have S:sqrt (ae l)^2=ae l:=sq_sqrt (by unfold ae;positivity)
 norm_num [mass,Fin.sum_univ_two]
 rw [S];ring

theorem actual_eigenframes(l:ℕ):mass l*eigenFrames l=eigenFrames l*diagonal ![mplus l,mminus l]:=by
 have S:sqrt (ae l)^2=ae l:=sq_sqrt (by unfold ae;positivity)
 ext i j;fin_cases i <;>fin_cases j <;>
 norm_num [mass,eigenFrames,mplus,mminus,Matrix.mul_apply,Matrix.diagonal_apply,Fin.sum_univ_two] <;>
 unfold ae at * <;>nlinarith [S]

theorem actual_basis {l:ℕ}(hl:0<l):(eigenFrames l).det≠0:=by
 have L0:0<(l:ℝ):=by exact_mod_cast hl
 have A:0<ae l:=by unfold ae;positivity
 rw [eigenFrames,det_fin_two_of]
 have C:0<sqrt (ae l):=sqrt_pos.mpr A
 have L:0<((l:ℝ)+1)+(l:ℝ):=by positivity
 exact (show 0<((l:ℝ)+1)*sqrt (ae l)-(-(l:ℝ))*sqrt (ae l) by nlinarith [mul_pos C L]).ne'

theorem BF_and_dimensions(l:ℕ):
 (-9/4:ℝ)≤ mminus l ∧ ((l:ℝ)+4)*((l:ℝ)+4-3)=mplus l ∧ (l:ℝ)*((l:ℝ)-3)=mminus l:=by
 unfold mplus mminus
 exact ⟨by nlinarith [sq_nonneg ((l:ℝ)-3/2)],by ring,rfl⟩
#print axioms actual_graph_pullback
#print axioms actual_density_transform
#print axioms actual_canonical_boundary
#print axioms actual_mass_form
#print axioms actual_eigenframes
#print axioms actual_basis
#print axioms BF_and_dimensions
end AdS5CFT4.Moduli.D5RankWallMixed
