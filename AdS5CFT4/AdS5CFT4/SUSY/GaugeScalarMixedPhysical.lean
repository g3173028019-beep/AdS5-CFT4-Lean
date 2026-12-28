import AdS5CFT4.SUSY.GaugeScalarMixedSource
/-! The genuine finite-rank mixed subspace is exactly
two-dimensional at all N≥2, not four label states: the
trace cyclicity with CAR reduces the pair orientations.
Direct ordered annihilator reads separate the two traces,
and distinguish the zero and nonzero one-loop eigenstates. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.GaugeScalarMixed
open SL2Finite (E Ix)
open SL21Finite (Ext)
set_option backward.isDefEq.respectTransparency false
lemma metric_probe{N:ℕ}(hN:0<N)(i j:Fin N)(H:i≠j):
 metric (i,j) (j,i)=1:=by
 rw [metric_read hN]
 simp [E,Matrix.trace_single_eq_of_ne _ _ _ H,Matrix.trace_single_eq_of_ne _ _ _ H.symm]
lemma raw_zero{N:ℕ}(s t:Bool)(p q:Ix N):rawRead s t p q (0:Ext N)=0:=by
 cases s<;>cases t<;>simp [rawRead,readB,readO,vacRead]
theorem independent{N:ℕ}(hN:2≤N)(a b:ℂ)(H:a • gaugeScalar N+b • fermPair N=0):a=0∧b=0:=by
 let i:Fin N:=⟨0,by omega⟩
 let j:Fin N:=⟨1,by omega⟩
 have I:i≠j:=by intro E;have F:=congrArg Fin.val E;exact Nat.zero_ne_one F
 have H0:=congrArg (rawRead true true (i,j) (j,i)) H
 have H1:=congrArg (rawRead false true (i,j) (j,i)) H
 have E:=metric_probe (by omega :0<N) i j I
 simp only [rawRead_add,rawRead_scale,raw_read_gauge,raw_read_ferm,raw_zero,if_true,Bool.false_eq_true,if_false,
  E,mul_one,mul_zero,add_zero,zero_add] at H0 H1
 exact ⟨H0,H1⟩
theorem actual_nonzero_eigen{N:ℕ}(hN:2≤N):
 protectedPair N≠0 ∧ longPair N≠0 ∧ Hmixed (protectedPair N)=0 ∧ Hmixed (longPair N)=(6:ℂ) • longPair N:=by
 refine ⟨?_,?_,(selected_spectrum (by omega)).1,(selected_spectrum (by omega)).2⟩
 · intro H
   have E:((1:ℂ) • gaugeScalar N+(-1:ℂ) • fermPair N)=0:=by simpa [protectedPair,neg_one_smul,sub_eq_add_neg] using H
   have C:=independent hN 1 (-1) E
   norm_num at C
 · intro H
   have E:((1:ℂ) • gaugeScalar N+(2:ℂ) • fermPair N)=0:=by simpa [longPair] using H
   have C:=independent hN 1 2 E
   norm_num at C
def selectedSpan(N:ℕ)(a b:ℂ):Ext N:=a • gaugeScalar N+b • fermPair N
theorem span_H{N:ℕ}(hN:0<N)(a b:ℂ):
 Hmixed (selectedSpan N a b)=selectedSpan N (2*(a+b)) (4*(a+b)):=by
 rw [selectedSpan,Hmixed_add,Hmixed_scale,Hmixed_scale,actual_gauge_H hN,actual_ferm_H hN,selectedSpan]
 module
theorem actual_eigenvalues{N:ℕ}(hN:2≤N)(a b x:ℂ)(hn:selectedSpan N a b≠0)
 (E:Hmixed (selectedSpan N a b)=x • selectedSpan N a b):x=0∨x=6:=by
 rw [span_H (by omega)] at E
 have J:(2*(a+b)-x*a) • gaugeScalar N+(4*(a+b)-x*b) • fermPair N=0:=by
   have H:=sub_eq_zero.mpr E
   unfold selectedSpan at H
   convert H using 1 <;>module
 obtain ⟨A,B⟩:=independent hN _ _ J
 have Q:(x-6)*(a+b)=0:=by linear_combination -(A+B)
 by_cases X:x=6
 · exact Or.inr X
 · left
   have T:= (mul_eq_zero.mp Q).resolve_left (sub_ne_zero.mpr X)
   by_contra X0
   have C:a=0:=by
     have U:x*a=0:=by linear_combination -A+2*T
     exact (mul_eq_zero.mp U).resolve_left X0
   have D:b=0:=by linear_combination T-C
   apply hn;simp [selectedSpan,C,D]
#print axioms independent
#print axioms actual_nonzero_eigen
#print axioms actual_eigenvalues
end AdS5CFT4.SUSY.GaugeScalarMixed
