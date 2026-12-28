import AdS5CFT4.Perturbative.QSCHahnYangYangConvex
/-! # Actual arbitrary-length noncompact one-loop Yang--Yang action.
Only the bare length coefficient is changed from the previously verified
physical twist-two action; the PLUS reciprocal scattering term is
unchanged. The actual first directional phase gradient and strict
monotonicity of the derivative along any nonconstant line are derived. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.General
open AdS5CFT4.Perturbative.QSC.Hahn
open Real Finset Set

def phase {n:ℕ}(L:ℕ)(r:Fin n→ℝ)(x:ℝ):ℝ:=(L:ℝ)*arctan (2*x)+∑j,arctan (x-r j)
def action {n:ℕ}(L:ℕ)(b r:Fin n→ℝ):ℝ:=
  yyAction b r+((L:ℝ)-2)*(∑i,atanPrimitive 2 (r i))
def lineFirst {n:ℕ}(L:ℕ)(b r v:Fin n→ℝ)(t:ℝ):ℝ:=
  yyLineFirst b r v t+((L:ℝ)-2)*(∑i,v i*arctan (2*rootPath r v t i))
def lineSecond {n:ℕ}(L:ℕ)(r v:Fin n→ℝ)(t:ℝ):ℝ:=
  yyLineSecond r v t+((L:ℝ)-2)*(∑i,2*(v i)^2/(1+(2*rootPath r v t i)^2))

theorem action_expanded {n:ℕ}(L:ℕ)(b r:Fin n→ℝ):
    action L b r=(L:ℝ)*(∑i,atanPrimitive 2 (r i))+
      (1/2)*(∑i,∑j,atanPrimitive 1 (r i-r j))-∑i,b i*r i:=by
  unfold action yyAction
  ring

theorem line_gradient {n:ℕ}(L:ℕ)(b r v:Fin n→ℝ)(t:ℝ):
    lineFirst L b r v t=∑i,v i*(phase L (rootPath r v t) (rootPath r v t i)-b i):=by
  unfold lineFirst phase
  rw [yyLineFirst_phase,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _=>?_
  rw [sl2Phase_arctan]
  ring

theorem action_line_jet {n:ℕ}(L:ℕ)(b r v:Fin n→ℝ)(t:ℝ):
    HasDerivAt (fun s=>action L b (rootPath r v s)) (lineFirst L b r v t) t:=by
  have A(i:Fin n):HasDerivAt (fun s=>atanPrimitive 2 (rootPath r v s i))
      (v i*arctan (2*rootPath r v t i)) t:=by
    convert (atanPrimitive_jet (by norm_num: (2:ℝ)≠0) (rootPath r v t i)).comp t (rootPath_jet r v i t) using 1
    · rfl
    · ring
  have S0:=HasDerivAt.fun_sum (u:=univ) (fun i _=>A i)
  unfold action lineFirst
  convert (yyLine_jet b r v t).add (S0.const_mul ((L:ℝ)-2)) using 1

theorem lineFirst_jet {n:ℕ}(L:ℕ)(b r v:Fin n→ℝ)(t:ℝ):
    HasDerivAt (lineFirst L b r v) (lineSecond L r v t) t:=by
  have A(i:Fin n):HasDerivAt (fun s=>v i*arctan (2*rootPath r v s i))
      (2*(v i)^2/(1+(2*rootPath r v t i)^2)) t:=by
    convert ((atan_scaled_jet 2 _).comp t (rootPath_jet r v i t)).const_mul (v i) using 1
    · rfl
    · ring
  have S0:=HasDerivAt.fun_sum (u:=univ) (fun i _=>A i)
  unfold lineFirst lineSecond
  convert (yyLineFirst_jet b r v t).add (S0.const_mul ((L:ℝ)-2)) using 1

theorem line_second_pos {n L:ℕ}(HL:2≤L)(b r v:Fin n→ℝ)(V:v≠0)(t:ℝ):
    0 < lineSecond L r v t:=by
  unfold lineSecond
  have H:=yyLineSecond_pos r v V t
  have A:0≤(L:ℝ)-2:=sub_nonneg.mpr (by exact_mod_cast HL)
  have B:0≤∑i:Fin n,2*(v i)^2/(1+(2*rootPath r v t i)^2):=sum_nonneg fun _ _=>by positivity
  exact add_pos_of_pos_of_nonneg H (mul_nonneg A B)

theorem line_first_strict {n L:ℕ}(HL:2≤L)(b r v:Fin n→ℝ)(V:v≠0):
    StrictMono (lineFirst L b r v):=by
  apply strictMono_of_deriv_pos
  intro t
  rw [(lineFirst_jet L b r v t).deriv]
  exact line_second_pos HL b r v V t

theorem actual_stationary_unique {n L:ℕ}(HL:2≤L)(b r s:Fin n→ℝ)
    (A:∀i,phase L r (r i)=b i)(B:∀i,phase L s (s i)=b i):r=s:=by
  by_contra H
  let v:=s-r
  have V:v≠0:=by intro E;exact H (sub_eq_zero.mp E).symm
  have F:=line_first_strict HL b r v V
  have R0:rootPath r v 0=r:=by funext i;simp [rootPath]
  have R1:rootPath r v 1=s:=by funext i;simp [v,rootPath]
  have E0:lineFirst L b r v 0=0:=by rw [line_gradient,R0];simp [A]
  have E1:lineFirst L b r v 1=0:=by rw [line_gradient,R1];simp [B]
  have T:=F (show (0:ℝ)<1 by norm_num)
  rw [E0,E1] at T
  exact (lt_irrefl _ T)
end AdS5CFT4.Perturbative.SL2.General
#print axioms AdS5CFT4.Perturbative.SL2.General.action_line_jet
#print axioms AdS5CFT4.Perturbative.SL2.General.actual_stationary_unique
