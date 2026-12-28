import AdS5CFT4.Protected.AdjointGaussian
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Order.Fin.Basic
/-! # Canonically ordered perfect-matching expansion of an SO(2n) Pfaffian
Use the ordinary first-row Pfaffian recursion (not n! trace words):
pair the smallest remaining vertex with one of its partners, lift the
remaining ordered vertices through the two deleted slots. The true
independent complex entries are strictly upper-triangular edges.
Prove distinct choices have distinct supports, each square-free of
degree n. This provides an exact finite-rank Gaussian computation
without enumerating permutations with duplicate coefficients.
-/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace AdS5CFT4.Localization.OrientifoldPfaffianMatching

def Matching : ℕ→Type
  | 0=>Unit
  | n+1=>Fin (2*n+1)×Matching n
instance finiteMatching : (n:ℕ)→Fintype (Matching n)
  | 0=>inferInstanceAs (Fintype Unit)
  | n+1=>by
    letI : Fintype (Matching n) := finiteMatching n
    exact inferInstanceAs (Fintype (Fin (2*n+1)×Matching n))
abbrev Edge(n:ℕ):Type:={p:Fin (2*n)×Fin (2*n)//p.1<p.2}

def firstEdge{n:ℕ}(p:Fin (2*n+1)):Edge (n+1):=⟨(0,p.succ),by exact Fin.succ_pos p⟩
def vertexLift{n:ℕ}(p:Fin (2*n+1))(i:Fin (2*n)):Fin (2*(n+1)):=(p.succAbove i).succ
theorem lift_strict{n:ℕ}(p:Fin (2*n+1)):StrictMono (vertexLift p):=
  Fin.strictMono_succ.comp (Fin.strictMono_succAbove p)
theorem lift_positive{n:ℕ}(p:Fin (2*n+1))(i:Fin (2*n)):0<vertexLift p i:=Fin.succ_pos _
theorem lift_avoid{n:ℕ}(p:Fin (2*n+1))(i:Fin (2*n)):vertexLift p i≠p.succ:=by
  intro H
  exact Fin.succAbove_ne p i (Fin.succ_injective _ H)
def edgeLift{n:ℕ}(p:Fin (2*n+1)):Edge n↪Edge (n+1) where
  toFun e:=⟨(vertexLift p e.val.1,vertexLift p e.val.2),lift_strict p e.property⟩
  inj' a b H:=by
    apply Subtype.ext
    apply Prod.ext
    · exact (lift_strict p).injective (congrArg (fun e:Edge (n+1)↦e.val.1) H)
    · exact (lift_strict p).injective (congrArg (fun e:Edge (n+1)↦e.val.2) H)
theorem first_not_lift{n:ℕ}(p q:Fin (2*n+1))(e:Edge n):firstEdge p≠edgeLift q e:=by
  intro H
  have Z:0=vertexLift q e.val.1:=congrArg (fun e:Edge (n+1)↦e.val.1) H
  exact (ne_of_gt (lift_positive q e.val.1)) Z.symm

def edges : (n:ℕ)→Matching n→Finset (Edge n)
  | 0,_=>∅
  | n+1,m=>insert (firstEdge m.1) ((edges n m.2).map (edgeLift m.1))

theorem edges_card : ∀(n:ℕ)(m:Matching n),(edges n m).card=n
  | 0,_=>by simp [edges]
  | n+1,m=>by
      have H:firstEdge m.1∉(edges n m.2).map (edgeLift m.1):=by
        intro K
        obtain ⟨e,_,E⟩:=mem_map.mp K
        exact first_not_lift _ _ e E.symm
      rw [edges,card_insert_of_notMem H,card_map,edges_card]

theorem firstEdge_eq{n:ℕ}{p q:Fin (2*n+1)}(H:firstEdge p=firstEdge q):p=q:=
  Fin.succ_injective _ (congrArg (fun e:Edge (n+1)↦e.val.2) H)

theorem edges_injective : ∀n:ℕ,Function.Injective (edges n)
  | 0=>by
    intro a b _
    change (a:Unit)=(b:Unit)
    exact @Subsingleton.elim Unit (inferInstance : Subsingleton Unit) a b
  | n+1=>by
    intro a b H
    change insert (firstEdge a.1) ((edges n a.2).map (edgeLift a.1))=
      insert (firstEdge b.1) ((edges n b.2).map (edgeLift b.1)) at H
    have M:firstEdge a.1∈insert (firstEdge b.1) ((edges n b.2).map (edgeLift b.1)):=by
      rw [←H];exact mem_insert_self ..
    have Q:a.1=b.1:=by
      rcases mem_insert.mp M with K|K
      · exact firstEdge_eq K
      · obtain ⟨e,_,E⟩:=mem_map.mp K
        exact (first_not_lift _ _ e E.symm).elim
    rcases a with ⟨p,a⟩
    rcases b with ⟨q,b⟩
    change p=q at Q
    subst q
    have Z:(edges n a).map (edgeLift p)=(edges n b).map (edgeLift p):=by
      have W:=congrArg (fun s:Finset (Edge (n+1))↦s.erase (firstEdge p)) H
      have A(x:Matching n):firstEdge p∉(edges n x).map (edgeLift p):=by
        intro M
        obtain ⟨e,_,E⟩:=mem_map.mp M
        exact first_not_lift _ _ e E.symm
      simpa [erase_insert,A] using W
    have E:edges n a=edges n b:=Finset.map_injective _ Z
    rw [edges_injective n E]

def coefficient : (n:ℕ)→Matching n→ℂ
  | 0,_=>1
  | n+1,m=>(-1:ℂ)^m.1.val*coefficient n m.2

theorem coefficient_norm : ∀(n:ℕ)(m:Matching n),conj (coefficient n m)*coefficient n m=1
  | 0,_=>by norm_num [coefficient]
  | n+1,m=>by
    rw [coefficient,map_mul,map_pow,map_neg,map_one]
    calc _ = ((-1:ℂ)^m.1.val*(-1)^m.1.val)*(conj (coefficient n m.2)*coefficient n m.2) := by ring
         _ = _ := by rw [coefficient_norm,←mul_pow];norm_num

def matchingCount : ℕ→ℕ
  | 0=>1
  | n+1=>(2*n+1)*matchingCount n
theorem true_matching_count : ∀n:ℕ,Fintype.card (Matching n)=matchingCount n
  | 0=>rfl
  | n+1=>by
    change Fintype.card (Fin (2*n+1)×Matching n)=_
    rw [Fintype.card_prod,Fintype.card_fin,true_matching_count,matchingCount]

theorem factorial_count(n:ℕ):matchingCount n * 2^n * n.factorial=(2*n).factorial:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [matchingCount,pow_succ,Nat.factorial_succ,
      show 2*(n+1)=2*n+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ,←ih]
    ring

def exponent{n:ℕ}(m:Matching n):Edge n→₀ℕ:=
  Finsupp.onFinset (edges n m) (fun i↦if i∈edges n m then 1 else 0) (by
    intro i H;by_contra K;simp [K] at H)
theorem exponent_value{n:ℕ}(m:Matching n)(e:Edge n):
    exponent m e=(if e∈edges n m then 1 else 0):=Finsupp.onFinset_apply
theorem exponent_injective{n:ℕ}:Function.Injective (@exponent n):=by
  intro a b H
  apply edges_injective n
  ext i
  have Q:=congrArg (fun d:Edge n→₀ℕ↦d i) H
  rw [exponent_value,exponent_value] at Q
  by_cases A:i∈edges n a <;> by_cases B:i∈edges n b <;> simp_all
theorem exponent_factorial{n:ℕ}(m:Matching n):Protected.Gaussian.multiplicity (exponent m)=1:=by
  unfold Protected.Gaussian.multiplicity
  apply prod_eq_one
  intro i _
  rw [exponent_value]
  split <;> simp
#print axioms edges_card
#print axioms edges_injective
#print axioms coefficient_norm
#print axioms true_matching_count
#print axioms exponent_injective
end AdS5CFT4.Localization.OrientifoldPfaffianMatching
