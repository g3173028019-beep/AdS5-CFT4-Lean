import AdS5CFT4.Perturbative.CircularFluctLinear
import AdS5CFT4.Perturbative.CircularStringEnergy

/-! # Actual angular Fourier modes, including the unstable branch

Take n≠0, winding m≠0 and rotation ω>0. The normal-mode equations
are the complexified first variations of the previous three angular EL
equations. Two Virasoro constraints select consistent polarizations. A
negative squared frequency means a true exponentially growing perturbation,
not a negative anomalous dimension of a unitary finite-N gauge theory. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CircularFluct
open Complex Real
set_option linter.unusedSimpArgs false

def mode (n f : ℂ) (t s : ℝ) := Complex.exp (I*(n*s-f*t))

theorem mode_tau (n f : ℂ) (t s : ℝ) :
    HasDerivAt (fun τ=>mode n f τ s) (-I*f*mode n f t s) t := by
  have D:= Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)
  have E:= (((D.const_mul f).const_sub (n*s)).const_mul I).cexp
  convert E using 1 <;> simp [mode,Function.comp_def] <;> ring

theorem mode_sigma (n f : ℂ) (t s : ℝ) :
    HasDerivAt (fun σ=>mode n f t σ) (I*n*mode n f t s) s := by
  have D:= Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id' s)
  have E:= (((D.const_mul n).sub_const (f*t)).const_mul I).cexp
  convert E using 1 <;> simp [mode,Function.comp_def] <;> ring

theorem mode_box (n f : ℂ) (t s : ℝ) :
    deriv (fun τ=>deriv (fun u=>mode n f u s) τ) t -
      deriv (fun σ=>deriv (fun u=>mode n f t u) σ) s = (n^2-f^2)*mode n f t s := by
  simp_rw [(mode_tau n f _ _).deriv,(mode_sigma n f _ _).deriv]
  rw [((mode_tau n f t s).const_mul (-I*f)).deriv,
      ((mode_sigma n f t s).const_mul (I*n)).deriv]
  calc
    _ = (I^2*(f^2-n^2))*mode n f t s := by ring
    _ = _ := by rw [I_sq];ring

/-- Common amplitude of all three linear residuals, with the radial
polarization normalized to one. -/
def δ (n f:ℂ) := n^2-f^2
def A (m n f:ℂ) := -2*I*m*n/δ n f
def B (ω n f:ℂ) := -2*I*ω*f/δ n f
def char (ω m n f:ℂ) := (δ n f)^2-4*(ω^2*f^2+m^2*n^2)

theorem Fourier_system (ω m n f:ℂ) (h:δ n f≠0) :
    (δ n f-2*I*ω*f*B ω n f-2*I*m*n*A m n f=0 ∧
      δ n f*A m n f+2*I*m*n=0 ∧ δ n f*B ω n f+2*I*ω*f=0 ∧
      -(ω*f*A m n f)+m*n*B ω n f=0 ∧
      I*ω*n*A m n f-I*m*f*B ω n f-2*ω*m=0) ↔ char ω m n f=0 := by
  have H : I^2=(-1:ℂ):=I_sq
  have F : (δ n f-2*I*ω*f*B ω n f-2*I*m*n*A m n f)*δ n f=char ω m n f := by
    unfold A B char
    field_simp [h]
    linear_combination 4*(ω^2*f^2+m^2*n^2)*H
  have G : δ n f*A m n f+2*I*m*n=0 := by unfold A;field_simp [h];ring
  have J : δ n f*B ω n f+2*I*ω*f=0 := by unfold B;field_simp [h];ring
  have C : -(ω*f*A m n f)+m*n*B ω n f=0 := by unfold A B;field_simp [h];ring
  have V : I*ω*n*A m n f-I*m*f*B ω n f-2*ω*m=0 := by
    unfold A B
    field_simp [h]
    unfold δ
    linear_combination -2*ω*m*(n^2-f^2)*H
  simp only [G,J,C,V,and_self,and_true]
  rw [←F,mul_eq_zero]
  simp [h]

def discr (ω m n:ℝ) := Real.sqrt (ω^4+n^2*(ω^2+m^2))
def low (ω m n:ℝ) := n^2+2*ω^2-2*discr ω m n
def high (ω m n:ℝ) := n^2+2*ω^2+2*discr ω m n

theorem real_roots (ω m n x:ℝ) :
    (n^2-x)^2-4*(ω^2*x+m^2*n^2)=
      (x-low ω m n)*(x-high ω m n) := by
  have H:=Real.sq_sqrt (show 0≤ω^4+n^2*(ω^2+m^2) by positivity)
  unfold low high discr
  linear_combination 4*H

theorem high_pos {ω:ℝ} (w:0<ω) (m n:ℝ) : 0<high ω m n := by
  unfold high discr
  positivity

theorem low_factor {ω:ℝ} (w:0<ω) (m n:ℝ) :
    low ω m n=n^2*(n^2-4*m^2)/high ω m n := by
  have H:=real_roots ω m n 0
  apply (eq_div_iff (high_pos w m n).ne').2
  linear_combination H.symm

theorem unstable_iff {ω:ℝ} (w:0<ω) (m:ℝ) {n:ℝ} (n0:n≠0) :
    low ω m n<0 ↔ n^2<4*m^2 := by
  rw [low_factor w,div_neg_iff]
  have h:=high_pos w m n
  have N : 0<n^2 := sq_pos_of_ne_zero n0
  simp only [not_lt_of_ge h.le,and_false,false_or,h,and_true]
  rw [mul_neg_iff]
  simp [N,not_lt_of_ge N.le]

/-- Every low/high characteristic root has a genuine nonzero normalized
polarization away from the exceptional uncharged n=0,m=0 sectors. -/
theorem root_mode {ω m n:ℝ} (w:0<ω) (hn:n≠0) (hm:m≠0)
    (f:ℂ) (F:f^2=(low ω m n:ℂ) ∨ f^2=(high ω m n:ℂ)) :
    δ n f≠0 ∧ char ω m n f=0 := by
  have eq (x:ℝ) : ((n:ℂ)^2-(x:ℂ))^2-4*((ω:ℂ)^2*x+(m:ℂ)^2*n^2)=
      ((x:ℂ)-low ω m n)*((x:ℂ)-high ω m n) := by exact_mod_cast real_roots ω m n x
  have C : char ω m n f=0 := by
    unfold char δ
    rcases F with F|F <;> rw [F,eq] <;> simp
  refine ⟨?_,C⟩
  intro zero
  have Z : f^2=(n:ℂ)^2 := (sub_eq_zero.mp zero).symm
  unfold char at C
  rw [zero,Z] at C
  have H : (0:ℝ)<ω^2*n^2+m^2*n^2 := by positivity
  have U:(4:ℂ)*((ω:ℂ)^2*(n:ℂ)^2+(m:ℂ)^2*(n:ℂ)^2)≠0 := by
    exact_mod_cast (show (4:ℝ)*(ω^2*n^2+m^2*n^2)≠0 by positivity)
  exact U (by linear_combination -C)

end AdS5CFT4.Perturbative.CircularFluct
#print axioms AdS5CFT4.Perturbative.CircularFluct.mode_box
#print axioms AdS5CFT4.Perturbative.CircularFluct.Fourier_system
#print axioms AdS5CFT4.Perturbative.CircularFluct.root_mode
#print axioms AdS5CFT4.Perturbative.CircularFluct.unstable_iff
