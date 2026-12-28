import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! Selected physical 20′ charge-two polarizations in any of the
three SO(2) planes of the true nonround SL(6)/SO(6) STU scalar.
Use a unimodular symmetric 2×2 chart, not a probe with a fitted
mass. Full six-dimensional block matrices are literal. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCharged20
open Matrix Real Finset
open scoped BigOperators
abbrev Two:=Matrix (Fin 2) (Fin 2) ℝ
abbrev Six:=Matrix (Fin 2×Fin 3) (Fin 2×Fin 3) ℝ
abbrev Vec:=Fin 3→ℝ
def mode(s t:ℝ):Two:=!![s,t;t,-s]
def J:Two:=!![0,1;-1,0]
def chart(a s t:ℝ):Two:=!![a+s,t;t,a-s]
def a(s t:ℝ):ℝ:=sqrt (1+s^2+t^2)
def Q(s t:ℝ):Two:=chart (a s t) s t
def Qinv(s t:ℝ):Two:=chart (a s t) (-s) (-t)

theorem charge_bracket(s t:ℝ):J*mode s t-mode s t*J=mode (2*t) (-2*s):=by
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [J,mode,Matrix.mul_apply,Fin.sum_univ_two] <;>ring
theorem mode_trace(s t:ℝ):(mode s t).trace=0:=by norm_num [mode,Matrix.trace,Fin.sum_univ_two]
theorem mode_square(s t:ℝ):((mode s t)^2).trace=2*(s^2+t^2):=by
  norm_num [mode,Matrix.trace,pow_two,Matrix.mul_apply,Fin.sum_univ_two];ring

theorem a_square(s t:ℝ):a s t^2=1+s^2+t^2:=sq_sqrt (by positivity)
theorem chart_det(s t:ℝ):(Q s t).det=1:=by
  rw [Matrix.det_fin_two]
  norm_num [Q,chart]
  nlinarith [a_square s t]
theorem chart_inverse(s t:ℝ):Q s t*Qinv s t=1∧Qinv s t*Q s t=1:=by
  constructor <;> ext i j <;>fin_cases i <;>fin_cases j <;>
    norm_num [Q,Qinv,chart,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two] <;>
    nlinarith [a_square s t]
theorem exact_J_congruence(s t:ℝ):Qinv s t*J*Qinv s t=J:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [Qinv,chart,J,Matrix.mul_apply,Fin.sum_univ_two] <;>
    nlinarith [a_square s t]

def bkg(X:Vec):Six:=blockDiagonal (fun i=>X i • (1:Two))
def bkgInv(X:Vec):Six:=blockDiagonal (fun i=>(X i)⁻¹ • (1:Two))
def T(X:Vec)(i:Fin 3)(s t:ℝ):Six:=
  blockDiagonal (fun j=>X j • (if j=i then Q s t else 1))
def S(X:Vec)(i:Fin 3)(s t:ℝ):Six:=
  blockDiagonal (fun j=>(X j)⁻¹ • (if j=i then Qinv s t else 1))
def F(E:Vec):Six:=blockDiagonal (fun j=>E j • J)
def fluct(X:Vec)(i:Fin 3)(s t:ℝ):Six:=
  blockDiagonal (fun j=>if j=i then X i • mode s t else 0)
def bareMode(i:Fin 3)(s t:ℝ):Six:=
  blockDiagonal (fun j=>if j=i then mode s t else 0)

theorem true_inverse(X:Vec)(i:Fin 3)(s t:ℝ)(Xp:∀i,0<X i):
    S X i s t*T X i s t=1∧T X i s t*S X i s t=1:=by
  unfold T S
  constructor <;>rw [←Matrix.blockDiagonal_mul,←Matrix.blockDiagonal_one]
  all_goals
    congr 1
    funext j
    have A:X j≠0:=(Xp j).ne'
    by_cases E:j=i
    · subst j;simp [smul_mul_assoc,mul_smul_comm,smul_smul,A,(chart_inverse s t).1,(chart_inverse s t).2]
    · simp [E,smul_mul_assoc,mul_smul_comm,smul_smul,A]

/-- All three original background Cartan field strengths retain
their exact scalar-weighted inverse congruence: no δF mixing
at linear order and no extra quadratic F² mass term in this plane. -/
theorem actual_displacement(X E:Vec)(i:Fin 3)(s t:ℝ):
    S X i s t*F E*S X i s t=bkgInv X*F E*bkgInv X:=by
  unfold S F bkgInv
  simp only [←Matrix.blockDiagonal_mul]
  congr 1
  funext j
  by_cases H:j=i
  · subst j
    simp only [ite_true,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,mul_one]
    rw [exact_J_congruence]
  · simp [H]

theorem gauge_cross(X E:Vec)(i:Fin 3)(s t:ℝ)(G:Six):
    ((S X i s t*F E*S X i s t)*G).trace=
      ((bkgInv X*F E*bkgInv X)*G).trace:=by rw [actual_displacement]

theorem actual_covariance(X A:Vec)(i:Fin 3)(s t ds dt:ℝ):
    fluct X i ds dt+(F A*fluct X i s t-fluct X i s t*F A)=
      fluct X i (ds+2*A i*t) (dt-2*A i*s):=by
  unfold fluct F
  simp only [←Matrix.blockDiagonal_mul,←Matrix.blockDiagonal_sub,←Matrix.blockDiagonal_add]
  congr 1
  funext j
  change (if j=i then X i • mode ds dt else 0)+
    ((A j • J)*(if j=i then X i • mode s t else 0)-
      (if j=i then X i • mode s t else 0)*(A j • J))=_
  by_cases H:j=i
  · subst j
    simp only [if_pos rfl,smul_mul_assoc,mul_smul_comm,smul_smul]
    ext u v;fin_cases u <;>fin_cases v <;>
      norm_num [J,mode,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply] <;>ring
  · simp [H]

theorem actual_normalized_tangent(X:Vec)(i:Fin 3)(s t:ℝ)(Xp:∀i,0<X i):
    bkgInv X*fluct X i s t=bareMode i s t:=by
  unfold bkgInv fluct bareMode
  rw [←Matrix.blockDiagonal_mul]
  congr 1;funext j
  by_cases H:j=i
  · subst j;simp [smul_mul_assoc,mul_smul_comm,smul_smul,(Xp i).ne']
  · simp [H]

theorem actual_kinetic(X A:Vec)(i:Fin 3)(s t ds dt:ℝ)(Xp:∀i,0<X i):
    ((bkgInv X*(fluct X i ds dt+(F A*fluct X i s t-fluct X i s t*F A)))^2).trace/4=
      ((ds+2*A i*t)^2+(dt-2*A i*s)^2)/2:=by
  rw [actual_covariance,actual_normalized_tangent X i _ _ Xp]
  unfold bareMode
  rw [←Matrix.blockDiagonal_pow,Matrix.trace_blockDiagonal]
  have H(j:Fin 3):((if j=i then mode (ds+2*A i*t) (dt-2*A i*s) else 0)^2).trace=
      if j=i then 2*((ds+2*A i*t)^2+(dt-2*A i*s)^2) else 0:=by
    by_cases J:j=i <;> simp [J,mode_square]
  simp_rw [Pi.pow_apply,H]
  simp
  ring

#print axioms chart_det
#print axioms actual_displacement
#print axioms actual_covariance
#print axioms actual_kinetic
end AdS5CFT4.Gauge.STUCharged20
