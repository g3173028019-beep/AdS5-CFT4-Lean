import AdS5CFT4.Perturbative.GKPHomogeneousLimit

/-! # The actual local long-string continuation is the null-cusp surface

The limiting folded string has global coordinates
(cosh v cos t, cosh v sin t, sinh v cos t, sinh v sin t).
Continue the entire time dependence t→i b, and choose the real section
(A,−iD,−iB,C); it preserves the complexified target quadratic form.
A fixed real O(2,2) rotation gives literally the D3 Poincaré null-cusp
sheet at (s,η)=(v+b,v−b). This classical local geometric continuation
does not continue a quantum path integral or its cutoff prescription. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullCusp
open Penrose AdS5CFT4.Moduli CircularString
open scoped Topology
set_option linter.unusedSimpArgs false

abbrev C4 := Fin 4→ℂ
def entireSheet (v : ℝ) (w : ℂ) : C4 :=
 ![(Real.cosh v:ℂ)*Complex.cos w,(Real.cosh v:ℂ)*Complex.sin w,
   (Real.sinh v:ℂ)*Complex.cos w,(Real.sinh v:ℂ)*Complex.sin w]
def cPair (a b : C4) := -a 0*b 0-a 1*b 1+a 2*b 2+a 3*b 3
def realSection (a : C4) : C4 := ![a 0,-Complex.I*a 3,-Complex.I*a 1,a 2]
def continued (v b : ℝ) : Four :=
 ![Real.cosh v*Real.cosh b,Real.sinh v*Real.sinh b,Real.cosh v*Real.sinh b,Real.sinh v*Real.cosh b]

theorem holomorphic_time (v : ℝ) (i : Fin 4) : Differentiable ℂ (fun w=>entireSheet v w i) :=by
  fin_cases i <;>simp [entireSheet] <;> fun_prop

theorem real_time (v t : ℝ) (i : Fin 4) :
    entireSheet v (t:ℂ) i=(GKP.homogeneous v t i:ℂ) :=by
  fin_cases i <;>simp [entireSheet,GKP.homogeneous,GKP.rot4]

theorem isometric_section (a b : C4) : cPair (realSection a) (realSection b)=cPair a b :=by
  change -a 0*b 0-(-Complex.I*a 3)*(-Complex.I*b 3)+(-Complex.I*a 1)*(-Complex.I*b 1)+a 2*b 2=_
  unfold cPair
  linear_combination (norm:=ring) (a 1*b 1-a 3*b 3)*Complex.I_sq

theorem wick_real (v b : ℝ) (i : Fin 4) :
    realSection (entireSheet v ((b:ℂ)*Complex.I)) i=(continued v b i:ℂ) :=by
  fin_cases i <;>simp [realSection,entireSheet,continued,Complex.cos_mul_I,Complex.sin_mul_I] <;>
    ring_nf <;>rw [Complex.I_sq] <;>ring

def toPatch (a : Four) : Amb :=
  ⟨rad*(a 0+a 1-a 2-a 3),rad*(a 0+a 1+a 2+a 3),
   vec (rad*(a 0-a 1)) (rad*(a 3-a 2))⟩

theorem isometry (a b : Four) :
    amb (toPatch a) (toPatch b)= -a 0*b 0-a 1*b 1+a 2*b 2+a 3*b 3 :=by
  simp only [toPatch,amb,mink]
  linear_combination (norm:=ring) 2*(-a 0*b 0-a 1*b 1+a 2*b 2+a 3*b 3)*rad_sq

theorem rotated_surface (v b : ℝ) : toPatch (continued v b)=sheet (v+b) (v-b) :=by
  have E := Real.cosh_sub_sinh (v+b)
  have F := Real.cosh_add_sinh (v+b)
  rw [Real.cosh_add,Real.sinh_add] at E F
  ext i
  · change rad*(Real.cosh v*Real.cosh b+Real.sinh v*Real.sinh b-Real.cosh v*Real.sinh b-Real.sinh v*Real.cosh b)=rad*Real.exp (-(v+b))
    linear_combination rad*E
  · change rad*(Real.cosh v*Real.cosh b+Real.sinh v*Real.sinh b+Real.cosh v*Real.sinh b+Real.sinh v*Real.cosh b)=rad*Real.exp (v+b)
    linear_combination rad*F
  · fin_cases i <;>simp [toPatch,continued,sheet,vec,Real.cosh_sub,Real.sinh_sub] <;>ring

/-- Includes the independently checked finite-q folded-string limit and
the actual D3 Poincaré parametrization, in addition to the classical Wick map. -/
theorem gkp_to_cusp (v b : ℝ) :
    (∀t i,Filter.Tendsto (fun q=>GKP.read4 (GKP.atRadius q v t) i) Filter.atTop (𝓝 (GKP.homogeneous v t i))) ∧
    (∀i,realSection (entireSheet v ((b:ℂ)*Complex.I)) i=(continued v b i:ℂ)) ∧
    toPatch (continued v b)=poinc (z (v+b)) (boundary (v+b) (v-b)) :=by
  refine ⟨fun t i=>GKP.center_limit v t i,wick_real v b,?_⟩
  rw [rotated_surface,poincare_sheet]

end AdS5CFT4.Perturbative.NullCusp
#print axioms AdS5CFT4.Perturbative.NullCusp.isometric_section
#print axioms AdS5CFT4.Perturbative.NullCusp.gkp_to_cusp
