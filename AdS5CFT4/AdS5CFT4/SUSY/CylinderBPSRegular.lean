import AdS5CFT4.SUSY.CylinderBPSDiagonal

/-! At pairwise distinct joint eigenvalue points of the actual
two-matrix commuting locus every linearized tangent decomposes
into a diagonal variation and one common skew-Hermitian gauge
direction. The kernel of the form is therefore exactly gauge
at these regular points; no global smoothness across coincident
eigenvalue strata is asserted. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.CylinderBPS
open Moduli

def delta {N:ℕ}(x:Coord N)(a b:Fin N):ℝ:=x a-x b
def gap {N:ℕ}(x y:Coord N)(a b:Fin N):ℝ:=(delta x a b)^2+(delta y a b)^2
def regular {N:ℕ}(x y:Coord N):Prop:=∀a b,a≠b→x a≠x b∨y a≠y b
lemma gap_pos {N:ℕ}{x y:Coord N}(h:regular x y){a b:Fin N}(e:a≠b):0<gap x y a b:=by
 unfold gap delta
 rcases h a b e with A|B
 · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr A),sq_nonneg (y a-y b)]
 · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr B),sq_nonneg (x a-x b)]
lemma delta_swap {N:ℕ}(x:Coord N)(a b:Fin N):delta x b a= -delta x a b:=by unfold delta;ring
lemma gap_swap {N:ℕ}(x y:Coord N)(a b:Fin N):gap x y b a=gap x y a b:=by
 unfold gap;rw [delta_swap x a b,delta_swap y a b];ring
def rotor {N:ℕ}(x y:Coord N)(U V:Color N):Color N:=fun a b=>
 if a=b then 0 else -((delta x a b:ℂ)*U a b+(delta y a b:ℂ)*V a b)/(gap x y a b:ℂ)
lemma rotor_skew {N:ℕ}(x y:Coord N){U V:Color N}(hu:U.IsHermitian)(hv:V.IsHermitian):
 (rotor x y U V)ᴴ= -(rotor x y U V):=by
 ext a b
 simp only [Matrix.conjTranspose_apply,Matrix.neg_apply,rotor]
 by_cases h:a=b
 · subst b;simp
 · rw [if_neg h,if_neg (Ne.symm h),delta_swap x a b,delta_swap y a b,gap_swap x y a b]
   have A:=congrFun (congrFun hu.eq a) b
   have B:=congrFun (congrFun hv.eq a) b
   simp only [Matrix.conjTranspose_apply] at A B
   simp only [star_div₀,star_neg,star_add,star_mul,Complex.star_def,Complex.conj_ofReal,
     Complex.ofReal_neg,map_neg,neg_mul,A,B]
   ring

lemma tangent_entry {N:ℕ}{x y:Coord N}{U V:Color N}(h:bracket U (diag y)+bracket (diag x) V=0)(a b:Fin N):
 (delta x a b:ℂ)*V a b=(delta y a b:ℂ)*U a b:=by
 have E:=congrArg (fun M:Color N=>M a b) h
 simp only [bracket,diag,Matrix.add_apply,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.zero_apply] at E
 unfold delta
 push_cast
 linear_combination E
lemma vert_entry {N:ℕ}(x:Coord N)(K:Color N)(a b:Fin N):
 bracket K (diag x) a b= -(delta x a b:ℂ)*K a b:=by
 simp only [bracket,diag,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,delta,Complex.ofReal_sub]
 ring
lemma diag_read {N:ℕ}{U:Color N}(h:U.IsHermitian)(a:Fin N):
 ((U a a).re:ℂ)=U a a:=by
 apply Complex.conj_eq_iff_re.mp
 have E:=congrFun (congrFun h.eq a) a
 simpa [Matrix.conjTranspose_apply,Complex.star_def] using E

theorem tangent_decomposition {N:ℕ}{x y:Coord N}(reg:regular x y){U V:Color N}
 (hu:U.IsHermitian)(hv:V.IsHermitian)(h:bracket U (diag y)+bracket (diag x) V=0):
 ∃K:Color N,Kᴴ= -K∧
 U=diag (fun a=>(U a a).re)+bracket K (diag x)∧
 V=diag (fun a=>(V a a).re)+bracket K (diag y):=by
 refine ⟨rotor x y U V,rotor_skew x y hu hv,?_,?_⟩
 · ext a b
   rw [Matrix.add_apply,vert_entry]
   by_cases e:a=b
   · subst b
     simp [rotor,diag,delta,diag_read hu]
   · have E:=tangent_entry h a b
     have D:(gap x y a b:ℂ)≠0:=by exact_mod_cast (gap_pos reg e).ne'
     rw [diag,Matrix.diagonal_apply_ne _ e,zero_add,rotor,if_neg e]
     field_simp [D]
     unfold gap
     push_cast
     linear_combination -(delta y a b:ℂ)*E
 · ext a b
   rw [Matrix.add_apply,vert_entry]
   by_cases e:a=b
   · subst b
     simp [rotor,diag,delta,diag_read hv]
   · have E:=tangent_entry h a b
     have D:(gap x y a b:ℂ)≠0:=by exact_mod_cast (gap_pos reg e).ne'
     rw [diag,Matrix.diagonal_apply_ne _ e,zero_add,rotor,if_neg e]
     field_simp [D]
     unfold gap
     push_cast
     linear_combination (delta x a b:ℂ)*E

#print axioms rotor_skew
#print axioms tangent_entry
#print axioms tangent_decomposition
end AdS5CFT4.SUSY.CylinderBPS
