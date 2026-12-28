import AdS5CFT4.SUSY.UnitaryWalls

/-! The actual two compact su(2|1) corners of the radial N=4
supermatrix algebra. The east orientation uses upper-block odd
Q, the west uses lower-block odd Q to have positive conformal
energy in both cases. Normalize H0,H1 so their mean equals
(energy−Rwall)/2. These are true matrix brackets, not a supplied
unitarity-bound formula. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
open BPS
open SharedGrading
open Matrix

def root (westSide:Bool)(i:Fin 2):Roots:=if westSide then west i else east i
def q (side:Bool)(i:Fin 2):SMat:=if side then partner (root side i) else raising (root side i)
def s (side:Bool)(i:Fin 2):SMat:=if side then raising (root side i) else partner (root side i)
def h (side:Bool)(i:Fin 2):SMat:=ac (root side i)
def jp(side:Bool):SMat:=if side then -Matrix.single (tM 1) (tM 0) 1
 else Matrix.single (tP 0) (tP 1) 1
def jm(side:Bool):SMat:=if side then -Matrix.single (tM 0) (tM 1) 1
 else Matrix.single (tP 1) (tP 0) 1
def kappa(side:Bool):SMat:=(1/2:ℂ) • (h side 0+h side 1)
def spin(side:Bool):SMat:=(1/2:ℂ) • (h side 0-h side 1)
def RW(side:Bool):SMat:=if side then westCartan else eastCartan

theorem kappa_wall(side:Bool):kappa side=(1/2:ℂ) • (energy-RW side):=by
 cases side
 · change (1/2:ℂ) • (ac (east 0)+ac (east 1))=(1/2:ℂ) • (energy-eastCartan)
   have E:=east_sum
   rw [Fin.sum_univ_two] at E
   rw [E]
 · change (1/2:ℂ) • (ac (west 0)+ac (west 1))=(1/2:ℂ) • (energy-westCartan)
   have E:=west_sum
   rw [Fin.sum_univ_two] at E
   rw [E]

theorem h0_mean(side:Bool):h side 0=kappa side+spin side:=by
 unfold kappa spin;module
theorem h1_mean(side:Bool):h side 1=kappa side-spin side:=by
 unfold kappa spin;module

theorem sq_diag(side:Bool)(i:Fin 2):superBracket true true (s side i) (q side i)=h side i:=by
 cases side <;>simp [q,s,h,ac,superBracket,add_comm]
theorem s0q1(side:Bool):superBracket true true (s side 0) (q side 1)=jm side:=by
 cases side <;>norm_num [q,s,root,jm,partner,raising,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,Matrix.mul_smul,Matrix.smul_mul]
theorem s1q0(side:Bool):superBracket true true (s side 1) (q side 0)=jp side:=by
 cases side <;>norm_num [q,s,root,jp,partner,raising,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,Matrix.mul_smul,Matrix.smul_mul]
theorem jp_jm(side:Bool):superBracket false false (jp side) (jm side)=h side 0-h side 1:=by
 cases side <;>norm_num [h,root,jp,jm,ac_formula,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,diagEntry] <;> abel
theorem h0_jm(side:Bool):superBracket false false (h side 0) (jm side)= -jm side:=by
 cases side <;>norm_num [h,root,jm,ac_formula,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,diagEntry,add_mul,mul_add,Matrix.mul_smul,Matrix.smul_mul]
theorem s0_jm(side:Bool):superBracket true false (s side 0) (jm side)=0:=by
 cases side <;>norm_num [s,root,jm,partner,raising,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,Matrix.mul_smul,Matrix.smul_mul]
theorem s1_jm(side:Bool):superBracket true false (s side 1) (jm side)=s side 0:=by
 cases side <;>norm_num [s,root,jm,partner,raising,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,Matrix.mul_smul,Matrix.smul_mul]
theorem h0_q1(side:Bool):superBracket false true (h side 0) (q side 1)= -q side 1:=by
 cases side <;>norm_num [h,root,q,ac_formula,partner,raising,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,diagEntry,add_mul,mul_add,Matrix.mul_smul,Matrix.smul_mul]
theorem jp_q1(side:Bool):superBracket false true (jp side) (q side 1)=q side 0:=by
 cases side <;>norm_num [jp,q,root,partner,raising,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,Matrix.mul_smul,Matrix.smul_mul]
theorem jp_q0(side:Bool):superBracket false true (jp side) (q side 0)=0:=by
 cases side <;>norm_num [jp,q,root,partner,raising,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,Matrix.mul_smul,Matrix.smul_mul]

#print axioms kappa_wall
#print axioms s0q1
#print axioms s1q0
#print axioms jp_jm
#print axioms h0_jm
#print axioms s1_jm
#print axioms h0_q1
end AdS5CFT4.SUSY.Super.Gap
