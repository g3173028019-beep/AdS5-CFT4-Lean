import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Finite polynomial response in a genuine complex
source parameter survives analytic residual division
at inverse rapidity zero. Bounded degree is essential;
the proof uses actual interpolation at complex integer
nodes and the genuine continuous limits, not an
unjustified termwise Taylor coefficient. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Polynomial Finset Filter
open scoped Topology

def ParamPolynomial(F:ℂ→ℂ→ℂ):Prop:=
  ∃k:ℕ,∀w:ℂ,∃P:Polynomial ℂ,P.natDegree≤k ∧ ∀u:ℂ,F u w=P.eval u

theorem paramPoly_const(F:ℂ→ℂ):ParamPolynomial (fun _ w=>F w):=by
  exact ⟨0,fun w=>⟨C (F w),by simp,fun _=>by simp⟩⟩

theorem paramPoly_unary(P:Polynomial ℂ):ParamPolynomial (fun u _=>P.eval u):=
  ⟨P.natDegree,fun _=>⟨P,le_rfl,fun _=>rfl⟩⟩

theorem paramPoly_add {A B:ℂ→ℂ→ℂ}(P:ParamPolynomial A)(Q:ParamPolynomial B):
    ParamPolynomial (fun u w=>A u w+B u w):=by
  obtain ⟨a,A0⟩:=P
  obtain ⟨b,B0⟩:=Q
  refine ⟨max a b,fun w=>?_⟩
  obtain ⟨F,DF,HF⟩:=A0 w
  obtain ⟨G,DG,HG⟩:=B0 w
  exact ⟨F+G,natDegree_add_le_of_le DF DG,fun u=>by change A u w+B u w=(F+G).eval u; rw [HF,HG,eval_add]⟩

theorem paramPoly_sub {A B:ℂ→ℂ→ℂ}(P:ParamPolynomial A)(Q:ParamPolynomial B):
    ParamPolynomial (fun u w=>A u w-B u w):=by
  obtain ⟨a,A0⟩:=P
  obtain ⟨b,B0⟩:=Q
  refine ⟨max a b,fun w=>?_⟩
  obtain ⟨F,DF,HF⟩:=A0 w
  obtain ⟨G,DG,HG⟩:=B0 w
  exact ⟨F-G,natDegree_sub_le_of_le DF DG,fun u=>by change A u w-B u w=(F-G).eval u; rw [HF,HG,eval_sub]⟩

theorem paramPoly_mul {A B:ℂ→ℂ→ℂ}(P:ParamPolynomial A)(Q:ParamPolynomial B):
    ParamPolynomial (fun u w=>A u w*B u w):=by
  obtain ⟨a,A0⟩:=P
  obtain ⟨b,B0⟩:=Q
  refine ⟨a+b,fun w=>?_⟩
  obtain ⟨F,DF,HF⟩:=A0 w
  obtain ⟨G,DG,HG⟩:=B0 w
  exact ⟨F*G,natDegree_mul_le_of_le DF DG,fun u=>by change A u w*B u w=(F*G).eval u; rw [HF,HG,eval_mul]⟩

theorem paramPoly_comp_right {A:ℂ→ℂ→ℂ}(P:ParamPolynomial A)(v:ℂ→ℂ):
    ParamPolynomial (fun u w=>A u (v w)):=by
  obtain ⟨k,H⟩:=P
  exact ⟨k,fun w=>H (v w)⟩

theorem paramPoly_sum {ι:Type*}(s:Finset ι)(F:ι→ℂ→ℂ→ℂ)(H:∀i∈s,ParamPolynomial (F i)):
    ParamPolynomial (fun u w=>∑i∈s,F i u w):=by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using paramPoly_const (fun _=>0)
  | insert i s I IH =>
    simp only [Finset.sum_insert I]
    exact paramPoly_add (H i (mem_insert_self _ _)) (IH (fun j J=>H j (mem_insert_of_mem J)))

theorem paramPoly_divided_center(F G:ℂ→ℂ→ℂ)(n:ℕ)(H:ParamPolynomial F)
    (Factor:∀u w,F u w=w^n*G u w)(Cont:∀u,ContinuousAt (G u) 0):
    ∃P:Polynomial ℂ,∀u,G u 0=P.eval u:=by
  obtain ⟨k,K⟩:=H
  let nodes:Finset ℕ:=range (k+1)
  let v:ℕ→ℂ:=fun j=>(j:ℂ)
  let I:ℂ→Polynomial ℂ:=fun w=>Lagrange.interpolate nodes v (fun j=>G (v j) w)
  have VI:Set.InjOn v nodes:=fun i _ j _ J=>by change (i:ℂ)=(j:ℂ) at J; exact_mod_cast J
  have E(w:ℂ)(W:w≠0)(u:ℂ):G u w=(I w).eval u:=by
    obtain ⟨P,D,HP⟩:=K w
    let Q:=C ((w^n)⁻¹)*P
    have V(u:ℂ):Q.eval u=G u w:=by
      unfold Q
      rw [eval_mul,eval_C,←HP,Factor,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero n W),one_mul]
    have DQ:Q.natDegree≤k:=(natDegree_C_mul_le _ _).trans D
    have D1:Q.degree < (#nodes:WithBot ℕ):=by
      apply Q.degree_le_natDegree.trans_lt
      unfold nodes
      norm_cast
      simp only [card_range]
      omega
    have J:Q=I w:=Lagrange.eq_interpolate_of_eval_eq _ VI D1 (fun j _=>V (v j))
    rw [←J,V]
  refine ⟨I 0,?_⟩
  intro u
  let w:ℕ→ℂ:=fun j=>1/((j:ℂ)+1)
  have W0:∀j,w j≠0:=by intro j;unfold w;exact one_div_ne_zero (by exact_mod_cast (show (j:ℝ)+1≠0 by positivity))
  have W:Tendsto w atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have A:Tendsto (fun j=>G u (w j)) atTop (𝓝 (G u 0)):=(Cont u).tendsto.comp W
  have B:Tendsto (fun j=>(I (w j)).eval u) atTop (𝓝 ((I 0).eval u)):=by
    unfold I
    simp_rw [Lagrange.interpolate_apply,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C]
    exact tendsto_finsetSum _ (fun j _=>((Cont (v j)).tendsto.comp W).mul_const _)
  exact tendsto_nhds_unique A (B.congr (fun j=>(E _ (W0 j) u).symm))

#print axioms paramPoly_mul
#print axioms paramPoly_divided_center
end AdS5CFT4.Perturbative.QSC.MixedQ
