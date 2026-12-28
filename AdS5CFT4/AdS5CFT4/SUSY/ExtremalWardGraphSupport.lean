import AdS5CFT4.SUSY.ExtremalWardGap
/-! Exact combinatorial support for arbitrary four unequal charges:
not every deficit triangle is populated if an external charge is
smaller than E. The original six edges and the physical monomial
determine one another. -/
namespace AdS5CFT4.SUSY.ExtremalWard
open MixedWard
def allowed(p:Weights)(E i j:ℕ):Prop:=
 i+j≤E ∧ E-j≤p.p1 ∧ E-i≤p.p2 ∧ i+j≤p.p3
def make4(p:Weights)(E i j:ℕ):Edges:=
 ⟨E-i-j,i,p.p1-(E-j),j,p.p2-(E-i),p.p3-(i+j)⟩
theorem actual_support{e:Edges}{p:Weights}{E:ℕ}(H:Balanced4 e p)(h:deficit p E):
 allowed p E e.e13 e.e23 ∧ e=make4 p E e.e13 e.e23:=by
 have G:=actual_light_edges H h
 rcases H with ⟨H1,H2,H3,H4⟩
 constructor
 · unfold allowed
   omega
 · rcases e with ⟨x,i,a,j,b,c⟩
   change x+i+j=E at G
   change x+i+a=p.p1 at H1
   change x+j+b=p.p2 at H2
   change i+j+c=p.p3 at H3
   change a+b+c=p.p4 at H4
   have hx:x=E-i-j:=by omega
   have ha:a=p.p1-(E-j):=by omega
   have hb:b=p.p2-(E-i):=by omega
   have hc:c=p.p3-(i+j):=by omega
   simp [make4,hx,ha,hb,hc]
theorem make4_balanced{p:Weights}{E i j:ℕ}(h:deficit p E)(A:allowed p E i j):
 Balanced4 (make4 p E i j) p:=by
 unfold deficit at h
 rcases A with ⟨A1,A2,A3,A4⟩
 unfold Balanced4 make4
 dsimp
 omega
/-- The support test is necessary and sufficient, including when
some external charges are smaller than the extremality deficit. -/
theorem exact_support{p:Weights}{E i j:ℕ}(h:deficit p E):
 allowed p E i j ↔ ∃! e:Edges,Balanced4 e p∧e.e13=i∧e.e23=j:=by
 constructor
 · intro A
   refine ⟨make4 p E i j,⟨make4_balanced h A,rfl,rfl⟩,?_⟩
   intro e he
   obtain ⟨_,M⟩:=actual_support he.1 h
   rw [M,he.2.1,he.2.2]
 · rintro ⟨e,⟨H,rfl,rfl⟩,_⟩
   exact (actual_support H h).1
theorem full_triangle(p:Weights)(E i j:ℕ)(h1:E≤p.p1)(h2:E≤p.p2)(h3:E≤p.p3):
 allowed p E i j ↔ i+j≤E:=by
 unfold allowed
 omega
#print axioms actual_support
#print axioms exact_support
#print axioms full_triangle
end AdS5CFT4.SUSY.ExtremalWard
