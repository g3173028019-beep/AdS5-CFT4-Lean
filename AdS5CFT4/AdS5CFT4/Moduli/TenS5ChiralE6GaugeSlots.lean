import AdS5CFT4.Moduli.TenS5ChiralMovingMass
import Mathlib.LinearAlgebra.Matrix.Notation
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Finset Matrix ChiralTTGeometry
open scoped BigOperators Matrix
abbrev Pair15:=Fin 15
abbrev Idx:=Sum Pair15 (Axis×Fin 2)
def aOf:Pair15→Axis:=![0,0,0,0,0,1,1,1,1,2,2,2,3,3,4]
def bOf:Pair15→Axis:=![1,2,3,4,5,2,3,4,5,3,4,5,4,5,5]
def encPair(i j:Axis):Pair15:=let a:=min i.val j.val;let b:=max i.val j.val;⟨(a*(11-a)/2+b-a-1)%15,Nat.mod_lt _ (by decide)⟩
lemma actual_pairs(g:Pair15):aOf g<bOf g∧encPair (aOf g) (bOf g)=g:=by fin_cases g <;>decide
def switch(g:Pair15)(i:Axis):Axis:=if i=aOf g then bOf g else if i=bOf g then aOf g else i
def jSignV(g:Pair15)(i:Axis):ℤ:=if i=aOf g then -1 else if i=bOf g then 1 else 0
def jPartner(g:Pair15):Idx→Idx
 | .inl k=>.inl (encPair (switch g (aOf k)) (switch g (bOf k)))
 | .inr k=>.inr (switch g k.1,k.2)
/-- Actual J_ab: e_a→−e_b,e_b→e_a; on exterior^2 apply to one
factor and reorder increasing indices. If both are affected the
infinitesimal wedge action is zero. Doublet labels unchanged. -/
def jSign(g:Pair15):Idx→ℤ
 | .inl k=>let a:=jSignV g (aOf k);let b:=jSignV g (bOf k);
   (if a=0 then b else if b=0 then a else 0)*(if switch g (aOf k)<switch g (bOf k) then 1 else -1)
 | .inr k=>jSignV g k.1
def ratioSign(g:Pair15)(n:Idx):ℤ:=if jSign g n=0 then 0 else match n with
 | .inl k=>if aOf g=aOf k∨aOf g=bOf k then 1 else -1
 | .inr k=>if k.1=aOf g then -1 else 1
def deltaZ(i j:Axis):ℤ:=if i=j then 1 else 0
/-- Literal diagonal SL6 representation weights: wedge d_a d_b,
fundamental covector d_c⁻¹, each repeated across doublets. -/
def exp27(n:Idx)(i:Axis):ℤ:=match n with
 | .inl k=>deltaZ i (aOf k)+deltaZ i (bOf k)
 | .inr k=> -deltaZ i k.1
lemma cert_j_invol(g:Pair15):∀n:Idx,jPartner g (jPartner g n)=n:=by fin_cases g <;>decide
lemma cert_j_sign(g:Pair15):∀n:Idx,jSign g (jPartner g n)= -jSign g n∧(jSign g n)^2=(ratioSign g n)^2∧(ratioSign g n=0∨ratioSign g n=1∨ratioSign g n= -1):=by fin_cases g <;>decide
/-- True monomial weights under a gauge transition; three possible
ratios 1,d_a/d_b,d_b/d_a. Cert uses integers only. -/
theorem cert_exp_diff(g:Pair15):∀n:Idx,∀i:Axis,exp27 n i-exp27 (jPartner g n) i=ratioSign g n*(deltaZ i (aOf g)-deltaZ i (bOf g)):=by fin_cases g <;>decide
def posCount(g:Pair15):ℕ:=∑n:Idx,if ratioSign g n=1 then 1 else 0
def negCount(g:Pair15):ℕ:=∑n:Idx,if ratioSign g n= -1 then 1 else 0
/-- 4 exterior swaps + 2 lower-doublet swaps, actual supports. -/
theorem cert_counts(g:Pair15):posCount g=6∧negCount g=6:=by fin_cases g <;>decide
#print axioms actual_pairs
#print axioms cert_j_invol
#print axioms cert_j_sign
#print axioms cert_exp_diff
#print axioms cert_counts
end AdS5CFT4.Moduli.ChiralE6
