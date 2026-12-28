import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! # Four-loop asymptotic Konishi from the two physical Bethe roots

Inputs are the physical asymptotic two-root quantization equation
of Bajnok–Janik (2)–(4), the short-magnon mass shell and the first BES
phase, not their evaluated energy (7). Write t=g², x=sin²(p/2), E the
single-particle energy. A local formal branch suffices: all higher
dressing coefficients are arbitrary. The mirror tower is separate. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Konishi.ABA
open Real PowerSeries Finset
open scoped PowerSeries
set_option linter.unusedSimpArgs false

def D (a E : ℝ) :=cos a/sin a*E*cos (4*a)+sin (4*a)
def L (x E : ℝ) :=3-4*x+(4-12*x+8*x^2)*(E-1)

/-- Half-angle a=p/2 and b=tan θ convert the real phase quantization
to an algebraic energy equation exactly, before any expansion. -/
theorem real_equation {a E b:ℝ} (s : sin a≠0)
    (H : cos a/sin a*E*(sin (4*a)-b*cos (4*a))=cos (4*a)+b*sin (4*a)) :
    L (sin a^2) E=b*D a E:=by
  have U : sin (4*a)=4*sin a*cos a*(1-2*sin a^2):=by
    rw [show 4*a=2*(2*a) by ring,sin_two_mul,sin_two_mul,cos_two_mul];rw [show cos a^2=1-sin a^2 by nlinarith [sin_sq_add_cos_sq a]];ring
  have V : cos (4*a)=1-8*sin a^2+8*sin a^4:=by
    rw [show 4*a=2*(2*a) by ring,cos_two_mul,cos_two_mul]
    rw [show cos a^2=1-sin a^2 by nlinarith [sin_sq_add_cos_sq a]];ring
  have P : cos a/sin a*sin (4*a)=4*(1-sin a^2)*(1-2*sin a^2):=by
    calc
      _=4*cos a^2*(1-2*sin a^2):=by rw [U];field_simp [s]
      _=_:=by rw [show cos a^2=1-sin a^2 by nlinarith [sin_sq_add_cos_sq a]]
  unfold L D;linear_combination H - E*P + V

theorem threshold :
    sin (π/3)^2=3/4 ∧ D (π/3) 1= -2/sqrt 3:=by
  have S : sin (4*(π/3))= -sqrt 3/2:=by
    rw [show 4*(π/3)=π/3+π by ring,sin_add_pi,sin_pi_div_three];ring
  have C : cos (4*(π/3))= -(1/2):=by
    rw [show 4*(π/3)=π/3+π by ring,cos_add_pi,cos_pi_div_three]
  have F:=sq_sqrt (show (0:ℝ)≤3 by norm_num);have N : sqrt 3≠0:=by positivity
  unfold D;rw [C,S,cos_pi_div_three,sin_pi_div_three];constructor <;> field_simp [N] <;> nlinarith

abbrev Series := PowerSeries ℝ
def quant (x e:Series) :=C 3-C 4*x+(C 4-C 12*x+C 8*(x*x))*(e-C 1)

private theorem m0 (a b:Series) : coeff 0 (a*b)=coeff 0 a*coeff 0 b:=by
  rw [coeff_mul,show Finset.antidiagonal (0:ℕ) = {(0,0)} by decide];simp <;> ring
private theorem m1 (a b:Series) : coeff 1 (a*b)=coeff 0 a*coeff 1 b+coeff 1 a*coeff 0 b:=by
  rw [coeff_mul,show Finset.antidiagonal (1:ℕ) = {(0,1),(1,0)} by decide];simp <;> ring
private theorem m2 (a b:Series) : coeff 2 (a*b)=coeff 0 a*coeff 2 b+coeff 1 a*coeff 1 b+coeff 2 a*coeff 0 b:=by
  rw [coeff_mul,show Finset.antidiagonal (2:ℕ) = {(0,2),(1,1),(2,0)} by decide];simp <;> ring
private theorem m3 (a b:Series) : coeff 3 (a*b)=coeff 0 a*coeff 3 b+coeff 1 a*coeff 2 b+coeff 2 a*coeff 1 b+coeff 3 a*coeff 0 b:=by
  rw [coeff_mul,show Finset.antidiagonal (3:ℕ) = {(0,3),(1,2),(2,1),(3,0)} by decide];simp <;> ring
private theorem m4 (a b:Series) : coeff 4 (a*b)=coeff 0 a*coeff 4 b+coeff 1 a*coeff 3 b+coeff 2 a*coeff 2 b+coeff 3 a*coeff 1 b+coeff 4 a*coeff 0 b:=by
  rw [coeff_mul,show Finset.antidiagonal (4:ℕ) = {(0,4),(1,3),(2,2),(3,1),(4,0)} by decide];simp <;> ring

/-- Any formal root branch at p₀=2π/3 has these coefficients. G represents
(tan θ)/t³ times the real scattering denominator D. Its further coefficients
are unconstrained, so this does not assume a four-loop momentum series. -/
def jetEq (n : ℕ) (a b:Series) :=∀k,k≤n→coeff k a=coeff k b

theorem leading_dressing (z:ℝ) : (-36*sqrt 3*z)*D (π/3) 1=72*z:=by
  rw [threshold.2];field_simp [show sqrt 3≠0 by positivity];ring

theorem energy_coeff {x e G : Series} (z : ℝ) (x0 : coeff 0 x=3/4) (e0 : coeff 0 e=1)
    (G0 : coeff 0 G=72*z)
    (mass : jetEq 4 (e*e) (C 1+C 16*(X*x)))
    (bethe : jetEq 3 (quant x e) (X^3*G)) :
    coeff 1 e=6 ∧ coeff 2 e= -24 ∧ coeff 3 e=168 ∧ coeff 4 e= -1410-144*z:=by
  have M1:=mass 1 (by decide)
  have M2:=mass 2 (by decide)
  have M3:=mass 3 (by decide)
  have M4:=mass 4 (by decide)
  have B1:=bethe 1 (by decide)
  have B2:=bethe 2 (by decide)
  have B3:=bethe 3 (by decide)
  simp only [quant,map_add,map_sub,coeff_C_mul,coeff_X_pow_mul'] at B1 B2 B3
  simp only [map_add,coeff_C_mul] at M1 M2 M3 M4
  norm_num [m0,m1,m2,m3,m4,coeff_C,coeff_X,x0,e0,G0] at M1 M2 M3 M4 B1 B2 B3
  have CX:constantCoeff x=3/4:=by simpa only [←coeff_zero_eq_constantCoeff_apply] using x0
  have CE:constantCoeff e=1:=by simpa only [←coeff_zero_eq_constantCoeff_apply] using e0
  simp only [CX,CE] at B1 B2 B3
  have A1 : coeff 1 e=6:=by linarith
  have X1 : coeff 1 x= -(3/4):=by rw [A1] at B1;linarith
  have A2 : coeff 2 e= -24:=by rw [A1,X1] at M2;linarith
  have X2 : coeff 2 x=3:=by rw [A1,A2,X1] at B2;linarith
  have A3 : coeff 3 e=168:=by rw [A1,A2,X2] at M3;linarith
  have X3 : coeff 3 x= -(57/4)-18*z:=by rw [A1,A2,A3,X1,X2] at B3;linarith
  refine ⟨A1,A2,A3,?_⟩;rw [A1,A2,A3,X3] at M4;linarith

/-- Existence through the required order, for every unspecified higher
dressing phase. Neither root nor energy jets are part of the input. -/
theorem jet_exists {G:Series} (z : ℝ) (G0:coeff 0 G=72*z) :
    ∃x e : Series, coeff 0 x=3/4 ∧ coeff 0 e=1 ∧
      jetEq 4 (e*e) (C 1+C 16*(X*x)) ∧ jetEq 3 (quant x e) (X^3*G):=by
  let x:Series:=PowerSeries.mk fun n=>match n with
    | 0=>3/4 | 1=> -(3/4) | 2=>3 | 3=> -(57/4)-18*z | _=>0
  let e:Series:=PowerSeries.mk fun n=>match n with
    | 0=>1 | 1=>6 | 2=> -24 | 3=>168 | 4=> -1410-144*z | _=>0
  refine ⟨x,e,by simp [x],by simp [e],?_,?_⟩
  · intro k h;interval_cases k <;>norm_num [m0,m1,m2,m3,m4,coeff_C,coeff_X,x,e] <;>ring
  · intro k h;interval_cases k <;>simp only [quant,map_add,map_sub,coeff_C_mul,coeff_X_pow_mul'] <;>
      norm_num [m0,m1,m2,m3,coeff_C,x,e,G0] <;>ring

end AdS5CFT4.Perturbative.Konishi.ABA
#print axioms AdS5CFT4.Perturbative.Konishi.ABA.real_equation
#print axioms AdS5CFT4.Perturbative.Konishi.ABA.energy_coeff
