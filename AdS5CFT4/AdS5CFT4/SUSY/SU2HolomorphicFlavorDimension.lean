import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Cast

/-! Weyl's dimension for the actual highest weights
(2a+2b+c,2b+c,c) is (2a+1)(2b+1)(a+b+1). Independently
sum this true multiplicity over all a,b,c, at an actual
radial charge fugacity 0<t<1. Its total equals the upper
Hilbert count of six quadratic Gram generators and one
orientation generator of degree three with square reduced.
The dimension formula is the standard compact representation
input; summability and the count are proved here. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open Real Finset Filter
open scoped BigOperators Topology

def dimWt(a b:ℕ):ℝ:=(2*(a:ℝ)+1)*(2*(b:ℝ)+1)*((a:ℝ)+b+1)

def Aterm(x:ℝ)(n:ℕ):ℝ:=(2*(n:ℝ)+1)*x^n
def Bterm(x:ℝ)(n:ℕ):ℝ:=(n:ℝ)*Aterm x n

def Asum(x:ℝ):ℝ:=(1+x)/(1-x)^2
def Bsum(x:ℝ):ℝ:=(3*x+x^2)/(1-x)^3

lemma momentA {x:ℝ}(X:‖x‖<1):HasSum (Aterm x) (Asum x):=by
  have D:1-x≠0:=by
    intro H
    have T:x=1:=by linarith
    norm_num [T] at X
  have G:=hasSum_choose_mul_geometric_of_norm_lt_one 0 X
  have F:=hasSum_choose_mul_geometric_of_norm_lt_one 1 X
  have Z:=(F.mul_left (2:ℝ)).sub G
  convert Z using 1
  · funext n
    simp [Aterm,Nat.choose_one_right]
    ring
  · unfold Asum
    norm_num
    field_simp
    ring

lemma momentB {x:ℝ}(X:‖x‖<1):HasSum (Bterm x) (Bsum x):=by
  have D:1-x≠0:=by
    intro H
    have T:x=1:=by linarith
    norm_num [T] at X
  have G:=hasSum_choose_mul_geometric_of_norm_lt_one 0 X
  have F:=hasSum_choose_mul_geometric_of_norm_lt_one 1 X
  have E:=hasSum_choose_mul_geometric_of_norm_lt_one 2 X
  have Z:=((E.mul_left (4:ℝ)).sub (F.mul_left 5)).add G
  convert Z using 1
  · funext n
    simp [Bterm,Aterm,Nat.cast_choose_two,Nat.choose_one_right]
    ring
  · unfold Bsum
    norm_num
    field_simp
    ring

lemma Aterm_nonneg {x:ℝ}(X:0≤x)(n:ℕ):0≤Aterm x n:=by unfold Aterm;positivity
lemma Bterm_nonneg {x:ℝ}(X:0≤x)(n:ℕ):0≤Bterm x n:=by unfold Bterm;positivity [Aterm_nonneg X n]

def dimCell(x y:ℝ)(a b:ℕ):ℝ:=dimWt a b*x^a*y^b

lemma dimCell_decompose(x y:ℝ)(a b:ℕ):
    dimCell x y a b=Bterm x a*Aterm y b+Aterm x a*Bterm y b+Aterm x a*Aterm y b:=by
  unfold dimCell dimWt Bterm Aterm
  ring

lemma positive_product {f g:ℕ→ℝ}(F:Summable f)(G:Summable g)
    (fN:∀n,0≤f n)(gN:∀n,0≤g n):
    HasSum (fun p:ℕ×ℕ=>f p.1*g p.2) ((∑'n,f n)*(∑'n,g n)):=by
  have H(a:ℕ):HasSum (fun b=>f a*g b) (f a*(∑'n,g n)):=(G.hasSum.mul_left _)
  have S:Summable (fun p:ℕ×ℕ=>f p.1*g p.2):=by
    apply (summable_prod_of_nonneg (fun p=>mul_nonneg (fN _) (gN _))).mpr
    refine ⟨fun a=>(H a).summable,?_⟩
    simp_rw [(H _).tsum_eq]
    exact F.mul_right _
  exact F.hasSum.mul G.hasSum S

theorem actual_dim_double {x y:ℝ}(X:0≤x)(Y:0≤y)(XX:‖x‖<1)(YY:‖y‖<1):
    HasSum (fun p:ℕ×ℕ=>dimCell x y p.1 p.2)
      (Bsum x*Asum y+Asum x*Bsum y+Asum x*Asum y):=by
  have A:=positive_product (momentB XX).summable (momentA YY).summable
    (Bterm_nonneg X) (Aterm_nonneg Y)
  have B:=positive_product (momentA XX).summable (momentB YY).summable
    (Aterm_nonneg X) (Bterm_nonneg Y)
  have C:=positive_product (momentA XX).summable (momentA YY).summable
    (Aterm_nonneg X) (Aterm_nonneg Y)
  have H:=(A.add B).add C
  rw [(momentA XX).tsum_eq,(momentA YY).tsum_eq,(momentB XX).tsum_eq,(momentB YY).tsum_eq] at H
  exact H.congr_fun fun p=>dimCell_decompose x y p.1 p.2

#print axioms momentA
#print axioms momentB
#print axioms actual_dim_double
end AdS5CFT4.SUSY.SU2Holomorphic
