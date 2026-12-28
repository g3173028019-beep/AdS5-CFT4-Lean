import AdS5CFT4.Protected.HiddenTenChargeJet

/-! No higher orders can contaminate the selected low-charge jet.
A nonnegative edge degree contributes to both its vertex degrees,
so all admissible assignments are bounded by the maximum external
charge. This gives exact stability under arbitrary larger polynomial
truncations of the actual analytic Gamma series. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen
open Finset MvPolynomial
open scoped Classical

theorem edge_degree_bound{M r:ℕ}(f:Config M)(H:∀i:Vertex,fullDegree f i≤r)(e:Edge):
 (f e).val≤r:=by
 obtain ⟨A,B,C,D⟩:=four_rows f
 have H0:=H 0
 have H1:=H 1
 have H2:=H 2
 have H3:=H 3
 rw [A] at H0
 rw [B] at H1
 rw [C] at H2
 rw [D] at H3
 fin_cases e
 · change (f 0).val≤r;omega
 · change (f 1).val≤r;omega
 · change (f 2).val≤r;omega
 · change (f 3).val≤r;omega
 · change (f 4).val≤r;omega
 · change (f 5).val≤r;omega

abbrev Match(M:ℕ)(q:Expo):= {f:Config M // q=fullDegree f}

def restrictMatch{M r:ℕ}(q:Expo)(H:∀i:Vertex,q i≤r)(f:Match M q):Match r q:=
 ⟨fun e=>⟨(f.val e).val,Nat.lt_succ_of_le (edge_degree_bound f.val (by simpa [←f.property] using H) e)⟩,by
    exact f.property⟩

def extendMatch{M r:ℕ}(q:Expo)(L:r≤M)(f:Match r q):Match M q:=
 ⟨fun e=>⟨(f.val e).val,lt_of_lt_of_le (f.val e).isLt (Nat.succ_le_succ L)⟩,by
  exact f.property⟩

def matchEquiv{M r:ℕ}(q:Expo)(L:r≤M)(H:∀i:Vertex,q i≤r):Match M q≃Match r q where
 toFun:=restrictMatch q H
 invFun:=extendMatch q L
 left_inv f:=by apply Subtype.ext;funext e;rfl
 right_inv f:=by apply Subtype.ext;funext e;rfl

lemma finiteRead{M:ℕ}(q:Expo)(g c:Edge→ℂ):
 (fullJet M g c).coeff q=∑f:Match M q,∏e:Edge,edgeCoeff (g e) (c e) (f.val e).val:=by
 rw [actual_charge_coeff,←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]

theorem exact_truncation_independent{M r:ℕ}(q:Expo)(L:r≤M)(H:∀i:Vertex,q i≤r)(g c:Edge→ℂ):
 (fullJet M g c).coeff q=(fullJet r g c).coeff q:=by
 rw [finiteRead,finiteRead]
 exact Fintype.sum_equiv (matchEquiv q L H) _ _ (fun f=>rfl)

#print axioms edge_degree_bound
#print axioms exact_truncation_independent
end AdS5CFT4.Protected.HiddenTen
