import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
/-! The actual hard-loop polarization tensor integrand, in mostly-minus
signature and analytic retarded frequency Im ω>0. The one-loop hard-loop
approximation and raw integrand are the separate physical input
(Czajka--Mrówczyński, arXiv:1203.1856v2, Eqs.(47),(48)). No Ward identity,
angular integral, static mass, or pole is assumed. For complex frequency
the analytic denominator is k·v without a second independent regulator. -/
noncomputable section
namespace AdS5CFT4.Gauge.HTL
abbrev I:=Fin 4
abbrev Vec:=I→ℂ
def sig(i:I):ℂ:=if i=0 then 1 else -1
def metric(i j:I):ℂ:=if i=j then sig i else 0
def dot(p q:Vec):ℂ:=∑i,sig i*p i*q i
def raw(q v:Vec)(i j:I):ℂ:=
  (dot q q*v i*v j-(q i*v j+v i*q j-metric i j*dot q v)*dot q v)/(dot q v)^2

theorem symmetric(q v:Vec)(i j:I):raw q v i j=raw q v j i:=by
  have M:metric i j=metric j i:=by
    by_cases h:i=j
    · subst j;rfl
    · simp [metric,h,Ne.symm h]
  unfold raw;rw [M];ring

theorem ward(q v:Vec)(h:dot q v≠0)(j:I):
    (∑i,sig i*q i*raw q v i j)=0:=by
  unfold raw dot at *
  fin_cases j <;>simp only [Fin.sum_univ_succ,metric,sig] at * <;>
    norm_num at * <;>field_simp [h] <;>ring

def wave(ω:ℂ)(k:ℝ):Vec:=![ω,0,0,k]
def velocity(u φ:ℝ):Vec:=![1,Real.sqrt (1-u^2)*Real.cos φ,Real.sqrt (1-u^2)*Real.sin φ,u]
def denom(ω:ℂ)(k u:ℝ):ℂ:=ω-(k:ℂ)*(u:ℂ)
theorem actual_dot(ω:ℂ)(k u φ:ℝ):dot (wave ω k) (velocity u φ)=denom ω k u:=by
  norm_num [dot,wave,velocity,denom,sig,Fin.sum_univ_succ];ring

theorem actual_null {u:ℝ}(h:u^2≤1)(φ:ℝ):dot (velocity u φ) (velocity u φ)=0:=by
  have A:Real.sqrt (1-u^2)^2=1-u^2:=Real.sq_sqrt (sub_nonneg.mpr h)
  have B:=Real.sin_sq_add_cos_sq φ
  push_cast [←Complex.ofReal_pow]
  norm_num [dot,velocity,sig,Fin.sum_univ_succ,←Complex.ofReal_mul,←Complex.ofReal_add,←Complex.ofReal_sub]
  have C:(Real.sqrt (1-u^2)*Real.cos φ)^2+(Real.sqrt (1-u^2)*Real.sin φ)^2+u^2=1:=by
    calc _=(Real.sqrt (1-u^2))^2*(Real.sin φ^2+Real.cos φ^2)+u^2:=by ring
         _=1:=by rw [A,B];ring
  norm_cast at *
  linarith

theorem denominator_nonzero {ω:ℂ}(p:0<ω.im)(k u:ℝ):denom ω k u≠0:=by
  intro H
  have E:=congrArg Complex.im H
  simp [denom] at E;linarith

theorem wave_square(ω:ℂ)(k:ℝ):dot (wave ω k) (wave ω k)=ω^2-(k:ℂ)^2:=by
  norm_num [dot,wave,sig,Fin.sum_univ_succ];ring

theorem actual_time (ω:ℂ)(k u φ:ℝ)(h:denom ω k u≠0):
    raw (wave ω k) (velocity u φ) 0 0=(ω^2-(k:ℂ)^2)/(denom ω k u)^2-2*ω/denom ω k u+1:=by
  rw [raw,wave_square,actual_dot]
  norm_num [wave,velocity,metric,sig]
  field_simp [h];ring

theorem actual_transverse (ω:ℂ)(k u φ:ℝ)(h:denom ω k u≠0)(H:u^2≤1):
    raw (wave ω k) (velocity u φ) 1 1=(ω^2-(k:ℂ)^2)*((1-u^2:ℝ):ℂ)*(Real.cos φ:ℂ)^2/(denom ω k u)^2-1:=by
  rw [raw,wave_square,actual_dot]
  norm_num [wave,velocity,metric,sig]
  have A:((Real.sqrt (1-u^2):ℝ):ℂ)^2=((1-u^2:ℝ):ℂ):=by exact_mod_cast (Real.sq_sqrt (sub_nonneg.mpr H))
  push_cast at A ⊢
  field_simp [h];linear_combination (ω^2-(k:ℂ)^2)*(Complex.cos φ)^2*A
#print axioms ward
#print axioms actual_time
end AdS5CFT4.Gauge.HTL
