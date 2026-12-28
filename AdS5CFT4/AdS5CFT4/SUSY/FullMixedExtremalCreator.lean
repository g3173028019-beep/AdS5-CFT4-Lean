import AdS5CFT4.SUSY.FullMixedWickProjectedGram
import AdS5CFT4.SUSY.FullMixedWickColorLoops
import Mathlib.Data.List.OfFn

/-! Literal multiplication of separate graded trace operators:
normal-ordered physical traceless creation words act on the
second daughter's Fock state, rather than assuming a
factorized pair of color Hilbert spaces. Concatenation keeps
the two daughters' original order, including odd letters. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset BigOperators
open scoped Classical

def suWordOp {K L N:ℕ}:Word K L N→Op K L N
  | []=>1
  | p::ps=>suCreator p.1 p.2 * suWordOp ps

lemma suWordOp_append {K L N:ℕ}(u v:Word K L N):
    suWordOp (u++v)=suWordOp u*suWordOp v:=by
  induction u with
  | nil=>simp [suWordOp]
  | cons p ps IH=>simp [suWordOp,IH,mul_assoc]

lemma suWordOp_vac {K L N:ℕ}(w:Word K L N):
    suWordOp w (vacuum K L N)=suWordState w:=by
  induction w with
  | nil=>rfl
  | cons p ps IH=>simp [suWordOp,suWordState,Module.End.mul_apply,IH]

lemma actual_normal_order_product {K L N:ℕ}(u v:Word K L N):
    suWordOp u (suWordState v)=suWordState (u++v):=by
  rw [←suWordOp_vac v,←Module.End.mul_apply,←suWordOp_append,suWordOp_vac]

lemma actual_tuple_product {K L N m n:ℕ}(u:Fin m→MMode K L N)(v:Fin n→MMode K L N):
    suWordOp (List.ofFn u) (suTuple v)=suTuple (Fin.append u v):=by
  rw [suTuple,suTuple,List.ofFn_fin_append,actual_normal_order_product]

/-- Both daughters live in the SAME color and occupation
space. This is the literal trace operator acting by the
original creators, not an abstract product of trace labels. -/
def suTraceCreation {K L N m:ℕ}(a:Fin m→Label K L)(s:TracePerm m):Op K L N:=
  ∑u:Colors N m,suWordOp (List.ofFn (colorWord a s u))

def suTraceState {K L N m:ℕ}(a:Fin m→Label K L)(s:TracePerm m):Mix K L N:=
  suTraceCreation a s (vacuum K L N)

lemma actual_trace_creation {K L N m:ℕ}(a:Fin m→Label K L)(s:TracePerm m):
    suTraceState (N:=N) a s=∑u:Colors N m,suTuple (colorWord a s u):=by
  simp only [suTraceState,suTraceCreation,LinearMap.sum_apply,suWordOp_vac,suTuple]

/-- The actual free extremal three-point color factor with one
bra of degree m+n and two ordered creation daughters.
All radial/spin propagator factors are assumed stripped by
the physical normalized oscillator correspondence. -/
def extremalColor {K L N m n:ℕ}(a:Fin (m+n)→Label K L)(s:TracePerm (m+n))
    (b:Fin m→Label K L)(t:TracePerm m)(c:Fin n→Label K L)(r:TracePerm n):ℂ:=
  gram (suTraceState (N:=N) a s) (suTraceCreation b t (suTraceState c r))

theorem actual_extremal_gram {K L N m n:ℕ}(hN:0<N)
    (a:Fin (m+n)→Label K L)(s:TracePerm (m+n))
    (b:Fin m→Label K L)(t:TracePerm m)(c:Fin n→Label K L)(r:TracePerm n):
    extremalColor (N:=N) a s b t c r=
    ∑u:Colors N (m+n),∑v:Colors N m,∑w:Colors N n,
      ∑p:TracePerm (m+n),
        routeWeight (m+n) a (Fin.append b c) p*
          ∏i:Fin (m+n),suDelta (colorWord a s u i)
            (Fin.append (colorWord b t v) (colorWord c r w) (p i)):=by
  unfold extremalColor
  rw [actual_trace_creation,actual_trace_creation,suTraceCreation,gram_sum_left]
  simp_rw [LinearMap.sum_apply,map_sum,actual_tuple_product,gram_sum_right,actual_SU_Wick_perm hN]
  have A(u:Colors N (m+n)):Prod.fst∘colorWord a s u=a:=rfl
  have B(v:Colors N m)(w:Colors N n):
      Prod.fst∘Fin.append (colorWord b t v) (colorWord c r w)=Fin.append b c:=by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j;simp [colorWord]
    · intro j;simp [colorWord]
  simp_rw [A,B]

#print axioms actual_tuple_product
#print axioms actual_trace_creation
#print axioms actual_extremal_gram
end AdS5CFT4.SUSY.FullMixed
