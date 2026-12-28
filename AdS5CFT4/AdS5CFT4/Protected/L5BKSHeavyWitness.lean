import AdS5CFT4.Protected.L5BKSMeasuredLapLong
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
def l5Embed3(h:3≤N):Fin 3↪Fin N:=⟨fun r=>⟨r.val,lt_of_lt_of_le r.isLt h⟩,fun r s E=>Fin.ext (congrArg (fun x:Fin N=>x.val) E)⟩
def l5Supported(e:Fin 3↪Fin N)(v:Fin 3→ℂ)(i:Fin N):ℂ:=∑r:Fin 3,if e r=i then v r else 0
lemma l5_supported_hit(e:Fin 3↪Fin N)(v:Fin 3→ℂ)(r:Fin 3):l5Supported e v (e r)=v r:=by simp only [l5Supported,e.injective.eq_iff];simp
lemma l5_supported_total(e:Fin 3↪Fin N)(v:Fin 3→ℂ):(∑i:Fin N,l5Supported e v i)=∑r:Fin 3,v r:=by unfold l5Supported;rw [sum_comm];simp
lemma l5_supported_cube(e:Fin 3↪Fin N)(v:Fin 3→ℂ)(i:Fin N):l5Supported e v i^3=∑r:Fin 3,if e r=i then (v r)^3 else 0:=by
 by_cases h:∃r:Fin 3,e r=i
 · obtain ⟨r,rfl⟩:=h;rw [l5_supported_hit];simp only [e.injective.eq_iff];simp
 · have H:∀r:Fin 3,e r≠i:=not_exists.mp h
   simp [l5Supported,H]
lemma l5_supported_cube_sum(e:Fin 3↪Fin N)(v:Fin 3→ℂ):(∑i:Fin N,l5Supported e v i^3)=∑r:Fin 3,(v r)^3:=by simp_rw [l5_supported_cube];rw [sum_comm];simp
def l5Test(h:3≤N):Mat N ℂ:=diagonal (l5Supported (l5Embed3 h) ![1,1,-2])
lemma l5_test_trace(h:3≤N):trace (l5Test h)=0:=by rw [l5Test,Matrix.trace_diagonal,l5_supported_total];norm_num [Fin.sum_univ_succ]
lemma l5_test_cube(h:3≤N):trace ((l5Test h)^3)= -6:=by
 rw [l5Test,Matrix.diagonal_pow,Matrix.trace_diagonal]
 change (∑i:Fin N,(l5Supported (l5Embed3 h) ![1,1,-2] i)^3)=-6
 rw [l5_supported_cube_sum];norm_num [Fin.sum_univ_succ]
def l5TestCoord(h:3≤N):Coord 2 N→ℂ:=fun e=>l5Test h e.2.1 e.2.2
lemma l5_eval_raw(h:3≤N)(a:Fin 2): (eval (l5TestCoord h)).mapMatrix (Z a)=l5Test h:=by
 apply Matrix.ext;intro i j;change eval (l5TestCoord h) (X (a,i,j))=_;rw [eval_X];rfl
lemma l5_eval_centered(h:3≤N)(a:Fin 2):(eval (l5TestCoord h)).mapMatrix (S a)=l5Test h:=by
 have T:eval (l5TestCoord h) (trace (Z (N:=N) a))=0:=by rw [map_trace_ring,l5_eval_raw,l5_test_trace]
 apply Matrix.ext;intro i j
 change eval (l5TestCoord h) ((S a) i j)=_
 by_cases k:i=j <;>simp [S,Z,ic,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,k,T,l5TestCoord,smul_eq_mul]
theorem actual_l5_heavy_nonzero(h:3≤N):l5Heavy N≠0:=by
 have E:eval (l5TestCoord h) (l5Heavy N)= -6:=by
   unfold l5Heavy pureTrace
   rw [map_trace_ring,map_pow,l5_eval_centered,l5_test_cube]
 intro H;rw [H,map_zero] at E;norm_num at E
#print axioms actual_l5_heavy_nonzero
end AdS5CFT4.Protected.TwoLoopBPS
