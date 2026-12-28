import AdS5CFT4.SUSY.PestunNorthCompleteness
import AdS5CFT4.SUSY.PestunS4Geometry
import Mathlib.Tactic.Module
/-! Literal real Spin(5) rotor in the same octonionic
chiral frame, for arbitrary vector in the four
spacetime directions. β uses unnormalized y; no
singular n=y/|y| at the North pole. The auxiliary
frame must undergo the SAME rotor as ε. -/
noncomputable section
open Matrix BigOperators Finset
namespace AdS5CFT4.SUSY.PestunLocal
open AdS5CFT4.SUSY.PestunS4 (X4 sqNorm)

def world(i:Fin 4):Fin 9:=i.castAdd 5
def slash(y:X4):M:=∑i:Fin 4,y i • gam (world i)
def component(y:X4)(j:Fin 9):ℝ:=if H:j.val<4 then y ⟨j.val,H⟩ else 0
lemma gam_pair(i j:Fin 9):
 gam i*gam j+gam j*gam i=(if i=j then (2:ℝ) • (1:M) else 0):=by
 by_cases H:i=j
 · subst j;simp [actual_gam_sq,two_smul]
 · rw [actual_gam_anti i j H];simp [H]
lemma actual_slash_anti(y:X4)(j:Fin 9):
 gam j*slash y+slash y*gam j=(2*component y j) • (1:M):=by
 classical
 unfold slash
 simp only [mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,←sum_add_distrib,←smul_add,gam_pair,smul_ite,smul_zero,smul_smul]
 by_cases H:j.val<4
 · let i:Fin 4:=⟨j.val,H⟩
   have E:j=world i:=by apply Fin.ext;rfl
   rw [E]
   simp [world,component,Fin.ext_iff,mul_comm]
   have H'(x:Fin 4):((i:ℕ)=(x:ℕ))↔i=x:=Fin.ext_iff.symm
   simp [H',eq_comm]
 · have E(i:Fin 4):j≠world i:=by intro J;apply H;rw [J];exact i.isLt
   simp [E,component,H]
lemma actual_slash_sq(y:X4):slash y*slash y=sqNorm y • (1:M):=by
 have E:slash y*slash y+slash y*slash y=∑i:Fin 4,y i • (gam (world i)*slash y+slash y*gam (world i)):=by
  conv_lhs => enter [1,1];unfold slash
  conv_lhs => enter [2,2];unfold slash
  simp [sum_mul,mul_sum,mul_smul_comm,smul_mul_assoc,smul_add,sum_add_distrib]
 rw [show (∑i:Fin 4,y i • (gam (world i)*slash y+slash y*gam (world i)))=
    ∑i:Fin 4,(2*y i^2) • (1:M) by
      apply sum_congr rfl;intro i _
      rw [actual_slash_anti];simp [component,world,smul_smul]
      ring] at E
 rw [←sum_smul,←mul_sum,←smul_smul] at E
 change _=(2:ℝ) • (sqNorm y • (1:M)) at E
 calc
  _=(1/2:ℝ) • (slash y * slash y + slash y * slash y):=by module
  _=_:=by rw [E,smul_smul];norm_num
lemma actual_slash_sym(y:X4):(slash y)ᵀ=slash y:=by
 simp [slash,Matrix.transpose_sum,Matrix.transpose_smul,actual_gam_sym]
lemma actual_slash_anti9(y:X4):gam 8*slash y= -(slash y*gam 8):=by
 have E:=actual_slash_anti y 8
 norm_num [component] at E
 exact eq_neg_of_add_eq_zero_left E

def axisGen(y:X4):M:=slash y*gam 8
lemma actual_axis_skew(y:X4):(axisGen y)ᵀ= -axisGen y:=by
 unfold axisGen
 rw [Matrix.transpose_mul,actual_gam_sym,actual_slash_sym,actual_slash_anti9]
lemma actual_axis_square(y:X4):axisGen y*axisGen y= -(sqNorm y) • (1:M):=by
 unfold axisGen
 calc
  _=slash y*(gam 8*slash y)*gam 8:=by simp only [Matrix.mul_assoc]
  _= -(slash y*slash y*(gam 8*gam 8)):=by rw [actual_slash_anti9];noncomm_ring
  _=_:=by rw [actual_gam_sq,actual_slash_sq,mul_one,neg_smul]
def rotor(y:X4)(c s:ℝ):M:=c • (1:M)-s • axisGen y
lemma actual_rotor_transpose(y:X4)(c s:ℝ):(rotor y c s)ᵀ=c • (1:M)+s • axisGen y:=by
 simp [rotor,Matrix.transpose_sub,Matrix.transpose_smul,actual_axis_skew,sub_eq_add_neg]
theorem actual_rotor_orth(y:X4)(c s:ℝ)(H:c^2+s^2*sqNorm y=1):
 (rotor y c s)ᵀ*rotor y c s=1 ∧ rotor y c s*(rotor y c s)ᵀ=1:=by
 have E:c*c+s*s*sqNorm y=1:=by nlinarith
 constructor <;>rw [actual_rotor_transpose] <;>unfold rotor <;>
 simp only [add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,mul_one,actual_axis_square] <;>
 calc
  _=(c*c+s*s*sqNorm y) • (1:M):=by module
  _=1:=by rw [E,one_smul]
lemma actual_rotor_dot(y:X4)(c s:ℝ)(H:c^2+s^2*sqNorm y=1)(u v:V):
 (rotor y c s *ᵥ u) ⬝ᵥ (rotor y c s *ᵥ v)=u ⬝ᵥ v:=by
 rw [←Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,(actual_rotor_orth y c s H).1,Matrix.one_mulVec]
 exact dotProduct_comm _ _
#print axioms actual_slash_anti
#print axioms actual_slash_sq
#print axioms actual_rotor_orth
#print axioms actual_rotor_dot
end AdS5CFT4.SUSY.PestunLocal
