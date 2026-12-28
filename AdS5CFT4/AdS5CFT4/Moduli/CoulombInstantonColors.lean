import AdS5CFT4.Localization.BPSTConnection
/-! Actual anti-'t Hooft symbols for the singular gauge BPST
ansatz, in the same SU2 real color basis with [t_a,t_b]=ε_abc t_c.
Prove the relevant radial/color contractions from the original
small finite coefficients, not from an assumed covariant ODE. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombInstanton
open AdS5CFT4.Localization.BPSTConnection
open AdS4CFT3.OneLoop.Frame (eps)
open Real Finset
open scoped BigOperators
abbrev Color:=Fin 3→ℝ

def barEta(a:Fin 3)(i j:Fin 4):ℝ:=if i=3 ∨ j=3 then -eta a i j else eta a i j
def barLine(a:Fin 3)(i:Fin 4)(x:X):ℝ:=∑j,barEta a i j*x j

theorem barSkew(a:Fin 3)(i j:Fin 4):barEta a i j= -barEta a j i:=by
  fin_cases a <;>fin_cases i <;>fin_cases j <;>norm_num [barEta,eta,eps,Fin.ofNat]

theorem bar_line_radial(a:Fin 3)(x:X):∑i:Fin 4,x i*barLine a i x=0:=by
  fin_cases a <;>norm_num [barLine,barEta,eta,eps,Fin.ofNat,Fin.sum_univ_four] <;>ring

theorem bar_line_gram(a b:Fin 3)(x:X):
    (∑i:Fin 4,barLine a i x*barLine b i x)=if a=b then n2 x else 0:=by
  fin_cases a <;>fin_cases b <;>norm_num [barLine,barEta,eta,eps,Fin.ofNat,n2,Fin.sum_univ_four] <;>ring

def cross (u v:Color):Color:=fun a=>∑b:Fin 3,∑c:Fin 3,eps a b c*u b*v c
def lines(x:X)(i:Fin 4):Color:=fun a=>barLine a i x

theorem cross_radial_sum(x:X)(v:Color)(a:Fin 3):
    ∑i:Fin 4,x i*cross (lines x i) v a=0:=by
  fin_cases a <;>norm_num [cross,lines,barLine,barEta,eta,eps,Fin.ofNat,Fin.sum_univ_three,Fin.sum_univ_four] <;>ring

theorem cross_square_sum(x:X)(v:Color)(a:Fin 3):
    (∑i:Fin 4,cross (lines x i) (cross (lines x i) v) a)= -2*n2 x*v a:=by
  fin_cases a <;>norm_num [cross,lines,barLine,barEta,eta,eps,Fin.ofNat,n2,Fin.sum_univ_three,Fin.sum_univ_four] <;>ring

def scalarSq(v:Color):ℝ:=∑a:Fin 3,v a^2
def covNumerator(x:X)(v:Color)(i:Fin 4)(a:Fin 3):ℝ:=x i*v a+cross (lines x i) v a

theorem actual_cov_norm(x:X)(v:Color):
    (∑i:Fin 4,∑a:Fin 3,(covNumerator x v i a)^2)=3*n2 x*scalarSq v:=by
  norm_num [covNumerator,cross,lines,barLine,barEta,eta,eps,Fin.ofNat,n2,scalarSq,
    Fin.sum_univ_three,Fin.sum_univ_four]
  ring

theorem actual_bracket_lines(x:X)(a:Fin 3)(i j:Fin 4):
    cross (lines x i) (lines x j) a=barEta a i j*n2 x+barLine a j x*x i-barLine a i x*x j:=by
  fin_cases a <;>fin_cases i <;>fin_cases j <;>
    norm_num [cross,lines,barLine,barEta,eta,eps,Fin.ofNat,n2,Fin.sum_univ_three,Fin.sum_univ_four] <;>ring

#print axioms bar_line_gram
#print axioms cross_square_sum
#print axioms actual_cov_norm
#print axioms actual_bracket_lines
end AdS5CFT4.Moduli.CoulombInstanton
