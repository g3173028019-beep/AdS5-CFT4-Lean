import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
open Real Set
namespace AdS5CFT4.Moduli.D3GiantEuclideanCalibration
noncomputable section
/-- Literal continuation of previously checked fixed-J DBI Routhians,
with dimensionless time and radius-squared u, per N. -/
def LS(j u v:ℝ):ℝ:=sqrt ((j^2+u/(1-u)*(j-u)^2)*(1+v^2/(4*u*(1-u))))-j
def LD(j u v:ℝ):ℝ:=sqrt ((1+u)*(j^2+u^3)*(1+v^2/(4*u*(1+u)^2)))-u^2-j
def p (s j u:ℝ):ℝ:=(j-u)/(2*(1+s*u))
def BS(u:ℝ):ℝ:=4*u*(1-u)
def BD(u:ℝ):ℝ:=4*u*(1+u)^2

theorem square_calibration{a b:ℝ}(ha:0<a)(hb:0<b)(P v:ℝ):
 let q:=sqrt ((a^2+b*P^2)*(1+v^2/b))
 P*v≤q-a ∧ (a*v=b*P → q-a=P*v):=by
 dsimp only
 set q:=sqrt ((a^2+b*P^2)*(1+v^2/b)) with hq
 have Q:q^2=(a^2+b*P^2)*(1+v^2/b):=by rw [hq,Real.sq_sqrt (by positivity)]
 have Q0:0≤q:=by rw [hq];positivity
 have I:b*(q^2-(a+P*v)^2)=(a*v-b*P)^2:=by rw [Q];field_simp [hb.ne'] <;>ring
 have J:0≤b*(q^2-(a+P*v)^2):=by rw [I];positivity
 have K:0≤q^2-(a+P*v)^2:=nonneg_of_mul_nonneg_right J hb
 refine ⟨by linarith [le_of_sq_le_sq (by linarith: (a+P*v)^2≤q^2) Q0],?_⟩
 intro h
 have E:q^2=(a+P*v)^2:=by
  have Z:b*(q^2-(a+P*v)^2)=0:=by simpa [h] using I
  exact sub_eq_zero.mp ((mul_eq_zero.mp Z).resolve_left hb.ne')
 have V:v=b*P/a:=by apply (eq_div_iff ha.ne').mpr;linarith
 have A:0≤a+P*v:=by rw [V,show P*(b*P/a)=b*P^2/a by ring];positivity
 have F:=congrArg sqrt E
 rw [Real.sqrt_sq Q0,Real.sqrt_sq A] at F
 linarith

theorem actual_sphere{j u:ℝ}(hu:0<u)(hj:u<j)(h1:j<1)(v:ℝ):
 p (-1) j u*v≤LS j u v ∧ LS j u (2*u*(j-u)/j)=p (-1) j u*(2*u*(j-u)/j):=by
 have jp:0<j:=hu.trans hj
 have bp:0<BS u:=by unfold BS;positivity [show 0<1-u by linarith]
 have E:j^2+u/(1-u)*(j-u)^2=j^2+BS u*(p (-1) j u)^2:=by
   unfold BS p;rw [show 1+(-1)*u=1-u by ring]; field_simp [show 1-u≠0 by linarith] <;>ring
 have V:j*(2*u*(j-u)/j)=BS u*p (-1) j u:=by
   unfold BS p;rw [show 1+(-1)*u=1-u by ring];field_simp [jp.ne',show 1-u≠0 by linarith] <;>ring
 unfold LS
 rw [E]
 exact ⟨(square_calibration jp bp (p (-1) j u) v).1,(square_calibration jp bp (p (-1) j u) _).2 V⟩

theorem actual_dual{j u:ℝ}(hu:0<u)(hj:u<j)(v:ℝ):
 p 1 j u*v≤LD j u v ∧ LD j u (2*u*(1+u)*(j-u)/(j+u^2))=p 1 j u*(2*u*(1+u)*(j-u)/(j+u^2)):=by
 have jp:0<j:=hu.trans hj
 have ap:0<j+u^2:=by positivity
 have bp:0<BD u:=by unfold BD;positivity
 have E:(1+u)*(j^2+u^3)=(j+u^2)^2+BD u*(p 1 j u)^2:=by
   unfold BD p;field_simp [show 1+u≠0 by positivity,show 1+1*u≠0 by positivity] <;>ring
 have V:(j+u^2)*(2*u*(1+u)*(j-u)/(j+u^2))=BD u*p 1 j u:=by
   unfold BD p;field_simp [ap.ne',show 1+1*u≠0 by positivity] <;>ring
 unfold LD
 rw [E]
 have A:=(square_calibration ap bp (p 1 j u) v).1
 have B:=(square_calibration ap bp (p 1 j u) _).2 V
 dsimp [BD] at A B ⊢
 exact ⟨by linarith,by linarith⟩
#print axioms square_calibration
#print axioms actual_sphere
#print axioms actual_dual
end
end AdS5CFT4.Moduli.D3GiantEuclideanCalibration
