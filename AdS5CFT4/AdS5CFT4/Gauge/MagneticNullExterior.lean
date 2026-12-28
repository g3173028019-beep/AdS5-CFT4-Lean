import AdS5CFT4.Gauge.MagneticNullEquations

/-! Original gauge potential, signed exterior slots and exact support
of the null Maxwell–CS equations. This binds the selected Maxwell
row to all original coordinate four-form equations on the ansatz. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticNull
open Real

def gauge (B:ℝ) (Au:ℝ→ℝ) (rho X:ℝ) (i:I):ℝ :=
  if i=u then Au rho else if i=y then B*X else 0

def pcoord (i:I) (f:ℝ→ℝ→ℝ) (rho X:ℝ):ℝ:=
  if i=r then deriv (fun t=>f t X) rho else
  if i=x then deriv (f rho) X else 0

def rawField (B:ℝ) (Au:ℝ→ℝ) (rho X:ℝ) (i j:I):ℝ:=
  pcoord i (fun t z=>gauge B Au t z j) rho X-
  pcoord j (fun t z=>gauge B Au t z i) rho X

theorem actual_field {rho X E:ℝ} {Au:ℝ→ℝ} (D:HasDerivAt Au E rho) (B:ℝ) (i j:I) :
    rawField B Au rho X i j=F E B i j:=by
  have P:deriv (fun t=>B*t) X=B:=by simpa using ((hasDerivAt_id X).const_mul B).deriv
  have cases5 (i:I):i=r∨i=u∨i=v∨i=x∨i=y:=by
    rcases i with i|i
    · cases i;exact Or.inl rfl
    · rcases i with i|i <;>fin_cases i <;>simp [r,u,v,x,y]
  rcases cases5 i with rfl|rfl|rfl|rfl|rfl <;>
    rcases cases5 j with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [rawField,pcoord,gauge,F,r,u,v,x,y,D.deriv,P]

/-- All five ordered quadruples (omit one index from ρ,u,v,x,y). -/
def order4 (k:Fin 5):Fin 4→I:=
  ![![u,v,x,y],![r,v,x,y],![r,u,x,y],![r,u,v,y],![r,u,v,x]] k

def wedgeFull (E B:ℝ) (k:Fin 5):ℝ:=
  let i:=order4 k 0;let j:=order4 k 1;let l:=order4 k 2;let m:=order4 k 3
  2*(F E B i j*F E B l m-F E B i l*F E B j m+F E B i m*F E B j l)

theorem all_wedges (E B:ℝ) (k:Fin 5):
    wedgeFull E B k=if k=2 then 2*B*E else 0:=by
  fin_cases k <;>norm_num [wedgeFull,order4,F,r,u,v,x,y] <;>ring

/-- The Hodge complement table was computed from true_raise: only
(*F)_(u,x,y) and (*F)_(ρ,u,v) survive. All derivatives other than ∂ρ
vanish. The latter triple already contains ρ and thus gives zero
exterior derivative; the only nonzero sorted row is omit-v. -/
def starExterior (Q:Fields) (B:ℝ) (E:ℝ→ℝ) (t:ℝ) (k:Fin 5):ℝ:=
  if k=2 then deriv (fun rho=>starElectric (Q.p rho) (Q.w rho) (Q.h rho) (E rho) B) t else 0

theorem full_Maxwell (Q:Fields) (B:ℝ) (E:ℝ→ℝ) (t:ℝ):
    (∀k:Fin 5,starExterior Q B E t k+(1/sqrt 3)*wedgeFull (E t) B k=0) ↔
      Maxwell Q B E t:=by
  constructor
  · intro H
    have E0:=H 2
    simpa [starExterior,all_wedges,Maxwell,actual_wedge] using E0
  · intro H k
    rw [starExterior,all_wedges]
    split_ifs
    · simpa [Maxwell,actual_wedge] using H
    · ring

/-- Original equal-three-Cartan Maxwell equation normalization:
each F_i=F/√3, d*F_i=(d*F)/√3 and F_j∧F_k=(F∧F)/3. -/
theorem diagonal_normalization (dF FF:ℝ) :
    dF/sqrt 3+FF/3=0 ↔ dF+FF/sqrt 3=0 := by
  have n:sqrt (3:ℝ)≠0:=sqrt_ne_zero'.mpr (by norm_num)
  have sq:=sq_sqrt (show (0:ℝ)≤3 by norm_num)
  constructor <;>intro H <;>field_simp [n] at H ⊢
  · linear_combination (sqrt 3/3)*H-(FF/3)*sq
  · linear_combination (sqrt 3)*H-dF*sq

#print axioms actual_field
#print axioms all_wedges
#print axioms full_Maxwell
#print axioms diagonal_normalization
end AdS5CFT4.Gauge.MagneticNull
