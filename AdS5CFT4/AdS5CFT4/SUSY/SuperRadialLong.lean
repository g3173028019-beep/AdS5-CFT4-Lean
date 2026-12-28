import AdS5CFT4.SUSY.SuperRadialActual
import AdS5CFT4.SUSY.SuperRadialInternal
import AdS5CFT4.SUSY.LongAtomic2222
import AdS5CFT4.SUSY.ProjectiveCasimirWeight

/-! Actual all paired-external-weight long superblock
lowest component with the full original four-variable
differential Casimir. The source Ward elimination of
fermionic descendants is input as in SuperRadialSymbol.
No interacting OPE, state existence, or full spectrum is input
to this mathematical eigenfunction check. -/
noncomputable section
namespace AdS5CFT4.SUSY.SuperRadial
open Blocks Long2222
abbrev PC:=AdS5CFT4.SUSY.Super.ProjectiveCasimir.I

def separated(H Y:ℂ→ℂ→ℂ):QuadFun:=fun x y a b=>H x y*Y a b
lemma c2_mul_const(H:ℂ→ℂ→ℂ)(c x y:ℂ):
 reducedC2 (fun s t=>H s t*c) x y=reducedC2 H x y*c:=by
 simp only [reduced_symbol,deriv_mul_const_field,deriv_mul_const_field']
 unfold reduced ordinary col
 ring
lemma c2_const_mul(H:ℂ→ℂ→ℂ)(c x y:ℂ):
 reducedC2 (fun s t=>c*H s t) x y=c*reducedC2 H x y:=by
 simpa only [mul_comm c] using c2_mul_const H c x y

theorem separated_eigen(H Y:ℂ→ℂ→ℂ)(x y a b k l:ℂ)
 (xy:x≠y)(ab:a≠b)(xa:x≠a)(xb:x≠b)(ya:y≠a)(yb:y≠b)
 (X:AnalyticAt ℂ (fun t=>H t y) x)(Y0:AnalyticAt ℂ (H x) y)
 (A:AnalyticAt ℂ (fun t=>Y t b) a)(B:AnalyticAt ℂ (Y a) b)
 (h:reducedC2 H x y=k*H x y)(g:reducedC2 Y a b=l*Y a b):
 fullCasimir (dressed (separated H Y)) x y a b=(k-l)*dressed (separated H Y) x y a b:=by
 rw [full_conjugation _ x y a b xy ab xa xb ya yb
  (X.mul analyticAt_const) (Y0.mul analyticAt_const)
  (analyticAt_const.mul A) (analyticAt_const.mul B)]
 unfold separated dressed
 rw [c2_mul_const,c2_const_mul,h,g]
 ring

def longBlock(Δ:ℂ)(ℓ n m:ℕ):QuadFun:=
 dressed (separated (atomic Δ ℓ) (internalWave n m))
lemma actual_atomic_x {Δ:ℂ}{ℓ:ℕ}{x y:ℂ}(xy:x≠y)(X:InPatch x)(Y:InPatch y)
 (h:Regular (2*high (Δ+4) ℓ))(l:Regular (2*low (Δ+4) ℓ)):
 AnalyticAt ℂ (fun t=>atomic Δ ℓ t y) x:=by
 unfold atomic
 apply (analytic_block_x xy (seed_analytic 0 0 _ h X) (seed_analytic 0 0 _ l X)).div
 · fun_prop
 · exact pow_ne_zero _ (mul_ne_zero (Complex.slitPlane_ne_zero X.2) (Complex.slitPlane_ne_zero Y.2))

/-- Actual differential eigenvalue for the all-R paired long
superblocks, using the separately established ordinary block
and internal polynomial eigenfunctions. -/
theorem long_eigen {Δ:ℝ}{ℓ n m:ℕ}(bound:(ℓ:ℝ)+2<Δ)
 {x y a b:ℂ}(xy:x≠y)(ab:a≠b)(xa:x≠a)(xb:x≠b)(ya:y≠a)(yb:y≠b)
 (ha:a≠0)(hb:b≠0)(X:InPatch x)(Y:InPatch y):
 fullCasimir (longBlock Δ ℓ n m) x y a b=
 ((Δ:ℂ)*((Δ:ℂ)+4)+(ℓ:ℂ)*(ℓ+2)-2*((n:ℂ)*(n+3)+(m:ℂ)*(m+1))) *
 longBlock Δ ℓ n m x y a b:=by
 obtain ⟨h,l⟩:=lower_params bound
 have AX:=actual_atomic_x xy X Y h l
 have AY:AnalyticAt ℂ (atomic (Δ:ℂ) ℓ x) y:=by
  convert actual_atomic_x xy.symm Y X h l using 1
  funext t;exact atomic_symmetric _ _ _ _
 exact separated_eigen _ _ x y a b _ _ xy ab xa xb ya yb AX AY
  (internal_x n m ha hb ab) (internal_y n m ha hb ab) (atomic_C2 bound xy X Y)
  (internal_eigen n m ha hb ab)

/-- The physical eigenvalue of the true projective Casimir
is exactly the preceding differential eigenvalue, for the
highest weight [n−m,2m,n−m], jW=jE=ℓ/2. -/
theorem representation_match(Δ ℓ:ℂ)(n m:ℕ)(mn:m≤n):
 Super.ProjectiveCasimir.highestEigen
 (Super.ProjectiveCasimir.weight Δ (ℓ/2) (ℓ/2) ((n-m:ℕ):ℂ) (2*(m:ℂ)) ((n-m:ℕ):ℂ))=
 Δ*(Δ+4)+ℓ*(ℓ+2)-2*((n:ℂ)*(n+3)+(m:ℂ)*(m+1)):=by
 rw [Super.ProjectiveCasimir.eigen_read]
 unfold Super.ProjectiveCasimir.C_R_twice
 rw [Nat.cast_sub mn]
 ring

#print axioms long_eigen
#print axioms representation_match
end AdS5CFT4.SUSY.SuperRadial
