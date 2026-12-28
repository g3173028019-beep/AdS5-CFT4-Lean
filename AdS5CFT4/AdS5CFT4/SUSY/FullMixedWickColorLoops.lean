import AdS5CFT4.SUSY.FullMixedWickRouting
import AdS5CFT4.SUSY.FullMixedWordHamiltonian
import AdS5CFT4.SUSY.FullMixedPermTraceGauss
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! # All-rank actual graded trace Gram, signed ribbon color loops
For the original normalized mixed oscillator word states,
every Wick sewing has its true flavor-only Koszul sign,
and the literal independent ordered matrix entries identify
the colors by a loop permutation. The result is the U(N)
uncentered Gram; no claim that centering leaves it unaltered.

The small purely combinatorial cycle-coloring argument is
rechecked here from Protected.ColorLoops (historical true
theorem, 42-module cold closure not restored). The new content
is the independent signed mixed CAR/CCR sewing and application
to the true original finite-color graded trace state. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset BigOperators
open scoped Classical

abbrev TracePerm (n:ℕ):=Equiv.Perm (Fin n)
abbrev Colors(N n:ℕ):=Fin n→Fin N
def wickLoop {n:ℕ}(s t p:TracePerm n):TracePerm n:=p⁻¹*t*p*s⁻¹
abbrev LoopOrbits {n:ℕ}(p:TracePerm n):=Quotient (Equiv.Perm.SameCycle.setoid p)
def loopCount {n:ℕ}(p:TracePerm n):ℕ:=Fintype.card (LoopOrbits p)
def consistent {N n:ℕ}(p:TracePerm n)(u:Colors N n):Prop:=∀i,u (p i)=u i

private lemma const_cycle {N n:ℕ}{p:TracePerm n}{u:Colors N n}(h:consistent p u)
    {i j:Fin n}(hij:p.SameCycle i j):u i=u j:=by
  obtain ⟨m,rfl⟩:=hij.exists_nat_pow_eq
  clear hij
  induction m with
  | zero=>rfl
  | succ m ih=>rw [pow_succ',Equiv.Perm.mul_apply,h];exact ih

def loopColoringEquiv (N:ℕ){n:ℕ}(p:TracePerm n):
    {u:Colors N n // consistent p u}≃(LoopOrbits p→Fin N) where
  toFun u:=Quotient.lift u.1 (fun _ _ h=>const_cycle u.2 h)
  invFun f:=⟨fun i=>f (Quotient.mk _ i),fun i=>congrArg f
    (Quotient.sound (show p.SameCycle (p i) i by simp;exact Equiv.Perm.SameCycle.rfl))⟩
  left_inv _:=rfl
  right_inv f:=funext (fun x=>Quotient.inductionOn x (fun _=>rfl))

lemma loop_color_count (N:ℕ){n:ℕ}(p:TracePerm n):
    (∑u:Colors N n,if consistent p u then (1:ℕ) else 0)=N^(loopCount p):=by
  calc
    _=Fintype.card {u:Colors N n // consistent p u}:=by simp [Fintype.card_subtype]
    _=Fintype.card (LoopOrbits p→Fin N):=Fintype.card_congr (loopColoringEquiv N p)
    _=_:=by simp [loopCount]

lemma color_match {K L N n:ℕ}(a b:Fin n→Label K L)(s t p:TracePerm n)(u v:Colors N n):
    colorWord b t v∘p=colorWord a s u ↔ b∘p=a ∧ v=u∘p.symm ∧ consistent (wickLoop s t p) u :=by
  constructor
  · intro H
    have A:b∘p=a:=funext fun i=>congrArg Prod.fst (congrFun H i)
    have B(i:Fin n):v (p i)=u i:=congrArg (Prod.fst∘Prod.snd) (congrFun H i)
    have CC (i : Fin n):v (t (p i))=u (s i):=congrArg (Prod.snd∘Prod.snd) (congrFun H i)
    have V:v=u∘p.symm:=by funext j;simpa using B (p.symm j)
    refine ⟨A,V,fun j=>?_⟩
    rw [V] at CC
    simpa [wickLoop,Equiv.Perm.mul_apply] using CC (s.symm j)
  · rintro ⟨A,rfl,H⟩
    funext i
    apply Prod.ext
    · exact congrFun A i
    · apply Prod.ext
      · simp [colorWord]
      · simpa [colorWord,wickLoop,Equiv.Perm.mul_apply] using H (s i)

theorem color_match_count {K L n:ℕ}(N:ℕ)(a b:Fin n→Label K L)(s t p:TracePerm n):
    (∑u:Colors N n,∑v:Colors N n,if colorWord b t v∘p=colorWord a s u then (1:ℂ) else 0)=
      if b∘p=a then (N:ℂ)^(loopCount (wickLoop s t p)) else 0:=by
  by_cases H:b∘p=a
  · simp only [color_match,H,true_and,if_true]
    rw [←show (∑u:Colors N n,if consistent (wickLoop s t p) u then (1:ℂ) else 0)=
      (N:ℂ)^(loopCount (wickLoop s t p)) from by exact_mod_cast loop_color_count N (wickLoop s t p)]
    apply sum_congr rfl
    intro u _
    by_cases U:consistent (wickLoop s t p) u <;>simp [U]
  · simp [color_match,H]

lemma deltas_iff {K L N n:ℕ}(x y:Fin n→MMode K L N)(p:TracePerm n):
    (∏i:Fin n,δ (x i) (y (p i)))=if y∘p=x then (1:ℂ) else 0:=by
  by_cases H:y∘p=x
  · rw [if_pos H]
    apply Finset.prod_eq_one
    intro i _
    exact if_pos (congrFun H i).symm
  · have E:∃i:Fin n,x i≠y (p i):=by
      by_contra! Z
      exact H (funext fun i=>(Z i).symm)
    obtain ⟨i,I⟩:=E
    rw [if_neg H]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [δ,I])

theorem actual_graded_trace_gram {K L n:ℕ}(N:ℕ)(a b:Fin n→Label K L)(s t:TracePerm n):
    gram (permTrace (N:=N) a s) (permTrace b t)=
      ∑p:TracePerm n,routeWeight n a b p*
        (if b∘p=a then (N:ℂ)^(loopCount (wickLoop s t p)) else 0) :=by
  change gram (∑u:Colors N n,tupleState (colorWord a s u))
    (∑v:Colors N n,tupleState (colorWord b t v))=_
  rw [gram_sum_left]
  simp_rw [gram_sum_right,actual_Wick_perm,deltas_iff]
  change (∑u:Colors N n,∑v:Colors N n,∑p:TracePerm n,routeWeight n a b p*
    (if colorWord b t v∘p=colorWord a s u then 1 else 0))=_
  conv_lhs=>enter [2,u];rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro p _
  simp_rw [←Finset.mul_sum]
  rw [color_match_count]

#print axioms loop_color_count
#print axioms actual_graded_trace_gram
end AdS5CFT4.SUSY.FullMixed
