import AdS5CFT4.SUSY.SU2TwoLoopThreeMarks
/-! Three marked derivatives in a literal arbitrary-length
cyclic scalar trace give exactly three ordinary spectator
products. Rotate to the first derivative marker. The order of
the other two is either forward or reversed, and the original
color sewing has the corresponding sign (projected_read and
projected_reverse). No replacement by abstract trace labels. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite

def fieldProduct {K N:ℕ}(w:List (Fin K)):Mat N (Poly K N):=
  (w.map (S (N:=N))).prod
lemma field_append {K N:ℕ}(u v:List (Fin K)):
    fieldProduct (N:=N) (u++v)=fieldProduct u*fieldProduct v:=by
  simp [fieldProduct,List.map_append,List.prod_append]

def gapCycle {K N:ℕ}(x:Fin 3→Ix N)(a b c:Fin 3)(g1 g2 g3:List (Fin K)):Poly K N:=
  trace ((PE (ic K N) (x a)*fieldProduct g1)*(PE (ic K N) (x b)*fieldProduct g2)*
    (PE (ic K N) (x c)*fieldProduct g3))
lemma gap_rotate {K N:ℕ}(x:Fin 3→Ix N)(a b c:Fin 3)(g1 g2 g3:List (Fin K)):
    gapCycle x a b c g1 g2 g3=gapCycle x b c a g2 g3 g1:=by
  unfold gapCycle
  rw [mul_assoc,Matrix.trace_mul_comm]
def orientedGap {K N:ℕ}(x:Fin 3→Ix N)(rev:Bool)(g1 g2 g3:List (Fin K)):Poly K N:=
  if rev then gapCycle x 0 2 1 g1 g2 g3 else gapCycle x 0 1 2 g1 g2 g3

lemma gap_of_decomp {K N n:ℕ}(x:Fin 3→Ix N)(w:Fin n→MarkToken K)
    (g0 g1 g2 g3:List (Fin K))(a b c:Fin 3)
    (W:List.ofFn w=g0.map Sum.inl++[Sum.inr a]++g1.map Sum.inl++[Sum.inr b]++
        g2.map Sum.inl++[Sum.inr c]++g3.map Sum.inl):
    markedTrace x w=gapCycle x a b c g1 g2 (g3++g0):=by
  unfold markedTrace markedProduct gapCycle
  change trace (List.ofFn (tokenMat x ∘ w)).prod=_
  rw [←List.map_ofFn,W]
  simp only [List.map_append,List.map_map,List.map_cons,List.map_nil,List.prod_append,
    List.prod_cons,List.prod_nil,mul_one,Function.comp_def,tokenMat]
  rw [field_append]
  calc
    _=trace (fieldProduct (N:=N) g0*(PE (ic K N) (x a)*fieldProduct g1*
      PE (ic K N) (x b)*fieldProduct g2*PE (ic K N) (x c)*fieldProduct g3)):=by
      simp [fieldProduct,mul_assoc]
    _=trace ((PE (ic K N) (x a)*fieldProduct g1*PE (ic K N) (x b)*fieldProduct g2*
      PE (ic K N) (x c)*fieldProduct g3)*fieldProduct g0):=Matrix.trace_mul_comm _ _
    _=_:=by simp [mul_assoc]

theorem actual_three_gap_form {K n:ℕ}(w:Fin n→MarkToken K)
    (H:(markers (List.ofFn w)).Perm ([0,1,2]:List (Fin 3))):
    ∃(rev:Bool)(g1 g2 g3:List (Fin K)),∀(N:ℕ)(x:Fin 3→Ix N),
      markedTrace x w=orientedGap x rev g1 g2 g3:=by
  obtain ⟨g0,g1,g2,g3,a,b,c,P,W⟩:=three_mark_decompose (List.ofFn w) H
  have Dist: a≠b∧a≠c∧b≠c :=by
    have M:([a,b,c]:List (Fin 3)).Nodup:=P.nodup_iff.mpr (by decide)
    simpa [and_assoc] using M
  have E(N:ℕ)(x:Fin 3→Ix N):markedTrace x w=gapCycle x a b c g1 g2 (g3++g0):=
    gap_of_decomp x w g0 g1 g2 g3 a b c W
  fin_cases a <;>fin_cases b <;>fin_cases c <;>norm_num at Dist
  · exact ⟨false,g1,g2,g3++g0,fun N x=>E N x⟩
  · exact ⟨true,g1,g2,g3++g0,fun N x=>E N x⟩
  · refine ⟨true,g2,g3++g0,g1,fun N x=>?_⟩
    rw [E,gap_rotate]
    rfl
  · refine ⟨false,g3++g0,g1,g2,fun N x=>?_⟩
    rw [E,gap_rotate,gap_rotate]
    rfl
  · refine ⟨false,g2,g3++g0,g1,fun N x=>?_⟩
    rw [E,gap_rotate]
    rfl
  · refine ⟨true,g3++g0,g1,g2,fun N x=>?_⟩
    rw [E,gap_rotate,gap_rotate]
    rfl

def sewnGap {K N:ℕ}(C B:Mat N (Poly K N))(rev:Bool)(g1 g2 g3:List (Fin K)):Poly K N:=
  if rev then -singleRead C B (fieldProduct g3) (fieldProduct g1) (fieldProduct g2)
  else singleRead C B (fieldProduct g1) (fieldProduct g2) (fieldProduct g3)
theorem actual_three_gap_sew {K n:ℕ}(w:Fin n→MarkToken K)
    (H:(markers (List.ofFn w)).Perm ([0,1,2]:List (Fin 3))):
    ∃(rev:Bool)(g1 g2 g3:List (Fin K)),
      (∀(N:ℕ)(x:Fin 3→Ix N),markedTrace x w=orientedGap x rev g1 g2 g3)∧
      ∀(N:ℕ)(C B:Mat N (Poly K N)),markedSew C B w=sewnGap C B rev g1 g2 g3:=by
  obtain ⟨rev,g1,g2,g3,P⟩:=actual_three_gap_form w H
  refine ⟨rev,g1,g2,g3,P,?_⟩
  intro N C B
  unfold markedSew
  simp_rw [P]
  cases rev
  · simpa [orientedGap,gapCycle,sewnGap,mul_assoc] using
      projected_read (ic K N) C B (fieldProduct g1) (fieldProduct g2) (fieldProduct g3)
  · simpa [orientedGap,gapCycle,sewnGap,mul_assoc] using
      projected_reverse (ic K N) C B (fieldProduct g1) (fieldProduct g2) (fieldProduct g3)

#print axioms actual_three_gap_form
#print axioms actual_three_gap_sew
end AdS5CFT4.SUSY.SU2TwoLoop
