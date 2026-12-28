import AdS5CFT4.Protected.L5DiagonalWitnessRead
noncomputable section
namespace AdS5CFT4.Protected.L5Actual
open HoloTrace Finset MvPolynomial
open AdS5CFT4.Perturbative.HolomorphicFterm (Poly)
open scoped Classical BigOperators
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {N:ℕ}
def supported(e:Fin 4↪ι)(v:Fin 4→ℂ)(k:ι):ℂ:=∑r:Fin 4,if e r=k then v r else 0
lemma supported_hit(e:Fin 4↪ι)(v:Fin 4→ℂ)(r:Fin 4):supported e v (e r)=v r:=by
 simp only [supported,e.injective.eq_iff];simp
lemma supported_sum(e:Fin 4↪ι)(v:Fin 4→ℂ):(∑k:ι,supported e v k)=∑r:Fin 4,v r:=by
 unfold supported;rw [sum_comm];simp
lemma supported_sq(e:Fin 4↪ι)(v:Fin 4→ℂ)(k:ι):supported e v k^2=∑r:Fin 4,if e r=k then (v r)^2 else 0:=by
 by_cases h:∃r:Fin 4,e r=k
 · obtain ⟨r,rfl⟩:=h;rw [supported_hit];simp only [e.injective.eq_iff];simp
 · have H:∀r:Fin 4,e r≠k:=not_exists.mp h
   simp [supported,H]
lemma supported_sq_sum(e:Fin 4↪ι)(v:Fin 4→ℂ):(∑k:ι,supported e v k^2)=∑r:Fin 4,(v r)^2:=by
 simp_rw [supported_sq];rw [sum_comm];simp
def embed4(h:4≤N):Fin 4↪Fin N:=⟨fun r=>⟨r.val,lt_of_lt_of_le r.isLt h⟩,fun r s E=>Fin.ext (congrArg (fun x:Fin N=>x.val) E)⟩
lemma witness_rows(h:4≤N)(v:Fin 4→ℂ)(T:∑r:Fin 4,v r=0):
 let e:=embed4 h
 let φ:=evaluate (supported e v) (e 0) (e 1)
 φ (center N (S1:Poly (Fin 3) (Fin N)))=v 1^3-v 0^3 ∧
 φ (center N (S2:Poly (Fin 3) (Fin N)))=v 0*v 1^2-v 0^2*v 1 ∧
 φ (center N (D:Poly (Fin 3) (Fin N)))=(∑r:Fin 4,(v r)^2)*(v 1-v 0):=by
 dsimp only
 have E:embed4 h 0≠embed4 h 1:=fun he=>(by decide:(0:Fin 4)≠1) ((embed4 h).injective he)
 have T0:∑k:Fin N,supported (embed4 h) v k=0:=(supported_sum _ _).trans T
 simp only [eval_centered _ _ _ E T0,eval_S1,eval_S2,eval_D,supported_hit,supported_sq_sum] <;> trivial
lemma eval_constant(l:ι→ℂ)(i j:ι)(z:ℂ):evaluate l i j (C z)=z:=by simp [evaluate]
theorem actual_independent(h:4≤N)(a b c:ℂ)(Z:C a*center N (S1:Poly (Fin 3) (Fin N))+C b*center N S2+C c*center N D=0):a=0∧b=0∧c=0:=by
 have read(v:Fin 4→ℂ)(T:∑r:Fin 4,v r=0):a*(v 1^3-v 0^3)+b*(v 0*v 1^2-v 0^2*v 1)+c*((∑r:Fin 4,(v r)^2)*(v 1-v 0))=0:=by
  have H:=congrArg (evaluate (supported (embed4 h) v) (embed4 h 0) (embed4 h 1)) Z
  have W:=witness_rows h v T
  dsimp only at W
  simp only [map_add,map_mul,map_zero,eval_constant,W.1,W.2.1,W.2.2] at H
  exact H
 have H1:=read ![0,1,-1,0] (by norm_num [Fin.sum_univ_succ])
 have H2:=read ![0,1,1,-2] (by norm_num [Fin.sum_univ_succ])
 have H3:=read ![1,2,-3,0] (by norm_num [Fin.sum_univ_succ])
 norm_num [Fin.sum_univ_succ] at H1 H2 H3
 refine ⟨?_,?_,?_⟩
 · linear_combination (3/2:ℂ)*H1-(1/2:ℂ)*H2
 · linear_combination (1/2:ℂ)*H3-(7/2:ℂ)*H1
 · linear_combination (1/4:ℂ)*H2-(1/4:ℂ)*H1
#print axioms actual_independent
end AdS5CFT4.Protected.L5Actual
