import AdS5CFT4.Protected.GiantHHLColorNormalized
/-! For nonzero finite color rank the measured single-trace light norm
is necessarily positive, because evaluation on the actual identity
matrix is N, so the polynomial does not vanish. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL.Color
open MvPolynomial Matrix Real
open AdS5CFT4.Protected.TraceSplit (tr mat)
theorem trace_probe(N L:ℕ):
 eval (fun i:Exterior.Edge N=>if i.1=i.2 then 1 else 0) (tr N L)=(N:ℂ):=by
 let v:Exterior.Edge N→ℂ:=fun i=>if i.1=i.2 then 1 else 0
 have h:(mat N).map (eval v)=1:=by ext i j;simp [mat,v,Matrix.one_apply]
 unfold tr;change eval v ((mat N^L).trace)=_
 have E:eval v ((mat N^L).trace)=((mat N^L).map (eval v)).trace:=by simp [Matrix.trace,Matrix.diag_apply,Matrix.map_apply]
 rw [E,show (mat N^L).map (eval v)=((mat N).map (eval v))^L by exact map_pow (RingHom.mapMatrix (eval v)) _ _]
 rw [h,one_pow];simp
theorem light_pos {N:ℕ}(h:0<N)(L:ℕ):0<lightNorm N L:=by
 unfold lightNorm;apply Gaussian.self_pos
 intro e
 have q:=congrArg (eval (fun i:Exterior.Edge N=>if i.1=i.2 then (1:ℂ) else 0)) e
 rw [trace_probe,map_zero] at q
 exact h.ne' (by exact_mod_cast q)
theorem actual_rank3 {N J:ℕ}(h:J<N):
 measured3 N J=3*(J:ℝ)*sqrt ((N-J:ℕ):ℝ)/sqrt (lightNorm N 3):=normalized3 h (light_pos (by omega) 3)
theorem actual_rank4 {N J:ℕ}(h:J+1≤N):
 measured4 N J=(4*(J:ℝ)*((N-J:ℕ):ℝ)-2*((J:ℝ)+1)*J)/sqrt (lightNorm N 4):=normalized4 h (light_pos (by omega) 4)
end AdS5CFT4.Protected.GiantHHL.Color
#print axioms AdS5CFT4.Protected.GiantHHL.Color.actual_rank3
#print axioms AdS5CFT4.Protected.GiantHHL.Color.actual_rank4
