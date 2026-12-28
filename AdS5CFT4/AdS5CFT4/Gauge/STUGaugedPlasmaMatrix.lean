import AdS5CFT4.Gauge.STUGaugedPlasmaWard
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
/-! Two dynamical photons and one homogeneous momentum in the
leading small-gauge-coupling charged-plasma EFT. Equal boundary
gauge couplings e are a concrete choice, independent of the
unequal charges and off-diagonal matter conductivity. Divide the
electric fields by e and use s=e ell. The resulting regular pencil
is the original Maxwell and Ward system, not an assumed plasma
polynomial. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUGaugedPlasma
open Complex Matrix Finset
open scoped BigOperators
abbrev Sigma:=Matrix (Fin 2) (Fin 2) ℝ
abbrev Mode:=Fin 3→ℂ
def applySigma(S:Sigma)(F:C2):C2:=fun i=>∑j:Fin 2,(S i j:ℂ)*F j
def currentLaw(S:Sigma)(n:R2)(E:C2)(v:ℂ):C2:=fun i=>(n i:ℂ)*v+applySigma S E i
def momentumForce(n:R2)(E:C2):ℂ:=∑i:Fin 2,(n i:ℂ)*E i
def packMode(v:ℂ)(F:C2):Mode:=![v,F 0,F 1]
def traceS(S:Sigma):ℝ:=S 0 0+S 1 1
def detS(S:Sigma):ℝ:=S 0 0*S 1 1-S 0 1*S 1 0
def nSq(n:R2):ℝ:=n 0^2+n 1^2
def nForm(S:Sigma)(n:R2):ℝ:=
  n 0^2*S 0 0+n 0*n 1*(S 0 1+S 1 0)+n 1^2*S 1 1
def perpForm(S:Sigma)(n:R2):ℝ:=
  n 1^2*S 0 0-n 0*n 1*(S 0 1+S 1 0)+n 0^2*S 1 1
def matrix(S:Sigma)(n:R2)(w:ℝ)(e ell:ℂ):Matrix (Fin 3) (Fin 3) ℂ:=
  !![ell,-(n 0:ℂ)/(w:ℂ),-(n 1:ℂ)/(w:ℂ);
     (n 0:ℂ),ell+e*(S 0 0:ℂ),e*(S 0 1:ℂ);
     (n 1:ℂ),e*(S 1 0:ℂ),ell+e*(S 1 1:ℂ)]
def polynomial(S:Sigma)(n:R2)(w:ℝ)(e ell:ℂ):ℂ:=
  ell^3+e*(traceS S:ℂ)*ell^2+((nSq n/w:ℝ)+e^2*(detS S:ℂ))*ell+
    e*(perpForm S n/w:ℝ)

theorem genuine_polynomial(S:Sigma)(n:R2)(w:ℝ)(e ell:ℂ):
    (matrix S n w e ell).det=polynomial S n w e ell:=by
  unfold matrix polynomial traceS detS nSq perpForm
  rw [Matrix.det_fin_three]
  norm_num [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div]
  ring

theorem actual_rows(S:Sigma)(n:R2)(w:ℝ)(e ell v:ℂ)(F:C2):
    matrix S n w e ell *ᵥ packMode v F=0↔
      ell*v=momentumForce n F/(w:ℂ)∧
      (∀i:Fin 2,ell*F i= -(n i:ℂ)*v-e*applySigma S F i):=by
  constructor
  · intro M
    have m0:=congrFun M 0
    have m1:=congrFun M 1
    have m2:=congrFun M 2
    norm_num [matrix,packMode,Matrix.mulVec,dotProduct,Fin.sum_univ_three] at m0 m1 m2
    refine ⟨?_,?_⟩
    · unfold momentumForce;norm_num [Fin.sum_univ_two];linear_combination m0
    · intro i;fin_cases i <;>norm_num [applySigma,Fin.sum_univ_two] <;>first | linear_combination m1 | linear_combination m2
  · rintro ⟨v0,FF⟩
    have f0:=FF 0;have f1:=FF 1
    unfold momentumForce at v0
    unfold applySigma at f0 f1
    norm_num [Fin.sum_univ_two] at v0 f0 f1
    funext i;fin_cases i <;>
      norm_num [matrix,packMode,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;>
      first | linear_combination v0 | linear_combination f0 | linear_combination f1

theorem original_rows_rescaled(S:Sigma)(n:R2)(w e:ℝ)(ell v:ℂ)(F:C2)
    (ep:0<e)(wp:0<w):
    matrix S n w e ell *ᵥ packMode v F=0↔
      (w:ℂ)*((e:ℂ)*ell)*v=momentumForce n (fun i=>(e:ℂ)*F i)∧
      (∀i:Fin 2,((e:ℂ)*ell)*((e:ℂ)*F i)+(e:ℂ)^2*
        currentLaw S n (fun i=>(e:ℂ)*F i) v i=0):=by
  rw [actual_rows]
  constructor
  · rintro ⟨m,f⟩
    constructor
    · unfold momentumForce at m ⊢
      norm_num [Fin.sum_univ_two] at m ⊢
      field_simp [Complex.ofReal_ne_zero.mpr wp.ne'] at m
      linear_combination (e:ℂ)*m
    · intro i
      have F0:=f i
      unfold applySigma at F0
      unfold currentLaw applySigma
      norm_num [Fin.sum_univ_two] at F0 ⊢
      linear_combination (e:ℂ)^2*F0
  · rintro ⟨m,f⟩
    constructor
    · unfold momentumForce at m ⊢
      norm_num [Fin.sum_univ_two] at m ⊢
      field_simp [Complex.ofReal_ne_zero.mpr wp.ne']
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ep.ne')
      linear_combination m
    · intro i
      have F0:=f i
      unfold currentLaw applySigma at F0
      unfold applySigma
      norm_num [Fin.sum_univ_two] at F0 ⊢
      apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ep.ne'))
      linear_combination F0

theorem measured_mode_iff(S:Sigma)(n:R2)(w:ℝ)(e ell:ℂ):
    polynomial S n w e ell=0↔
      ∃v:Mode,v≠0∧matrix S n w e ell *ᵥ v=0:=by
  rw [←genuine_polynomial,Matrix.exists_mulVec_eq_zero_iff]

theorem n_form_plus_perp(S:Sigma)(n:R2):
    nForm S n+perpForm S n=traceS S*nSq n:=by unfold nForm perpForm traceS nSq;ring

#print axioms genuine_polynomial
#print axioms original_rows_rescaled
#print axioms measured_mode_iff
end AdS5CFT4.Gauge.STUGaugedPlasma
