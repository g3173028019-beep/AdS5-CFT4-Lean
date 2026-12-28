import AdS5CFT4.SUSY.CylinderBPSRegular

/-! Exact kernel theorem for the classical constrained tangent
two-form on the regular finite-N half-BPS plane. The radical of
the restricted form equals the common infinitesimal gauge orbit,
and its diagonal representative has the nondegenerate 2∑dx∧dy
form. This does not assert a smooth symplectic manifold through
coincident-eigenvalue strata. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.CylinderBPS
open Moduli

def isTangent {N:ℕ}(x y:Coord N)(U V:Color N):Prop:=
 U.IsHermitian∧V.IsHermitian∧bracket U (diag y)+bracket (diag x) V=0
lemma diag_tangent {N:ℕ}(x y u v:Coord N):isTangent x y (diag u) (diag v):=by
 refine ⟨diag_hermitian u,diag_hermitian v,?_⟩
 unfold bracket
 rw [(diag_commute u y).eq,(diag_commute x v).eq,sub_self,sub_self,add_zero]

lemma omega_add_left {N:ℕ}(A B U V C D:Color N):
 omega (A+U) (B+V) C D=omega A B C D+omega U V C D:=by
 rw [omega_actual,omega_actual,omega_actual,pair_add_left,pair_add_right]
 ring

theorem radical_iff_gauge {N:ℕ}{x y:Coord N}(reg:regular x y){U V:Color N}(h:isTangent x y U V):
 (∀C D:Color N,isTangent x y C D → omega U V C D=0)↔
 ∃K:Color N,Kᴴ= -K∧U=bracket K (diag x)∧V=bracket K (diag y):=by
 rcases h with ⟨hu,hv,h⟩
 constructor
 · intro H
   obtain ⟨K,hK,E,F⟩:=tangent_decomposition reg hu hv h
   let u:Coord N:=fun a=>(U a a).re
   let v:Coord N:=fun a=>(V a a).re
   have M:∀w z:Coord N,omega (diag u) (diag v) (diag w) (diag z)=0:=by
    intro w z
    have L:=H (diag w) (diag z) (diag_tangent x y w z)
    have G:=gauge_null (diag x) (diag y) K (diag_hermitian w) (diag_hermitian z) (diag_tangent x y w z).2.2
    change U=diag u+bracket K (diag x) at E
    change V=diag v+bracket K (diag y) at F
    rw [E,F,omega_add_left,G,add_zero] at L
    exact L
   obtain ⟨u0,v0⟩:=diag_form_non_degenerate u v M
   refine ⟨K,hK,?_,?_⟩
   · change U=diag u+bracket K (diag x) at E
     rwa [u0,show diag (0:Coord N)=0 by simp [diag],zero_add] at E
   · change V=diag v+bracket K (diag y) at F
     rwa [v0,show diag (0:Coord N)=0 by simp [diag],zero_add] at F
 · rintro ⟨K,hK,rfl,rfl⟩ C D h
   exact gauge_null (diag x) (diag y) K h.1 h.2.1 h.2.2

#print axioms radical_iff_gauge
end AdS5CFT4.SUSY.CylinderBPS
