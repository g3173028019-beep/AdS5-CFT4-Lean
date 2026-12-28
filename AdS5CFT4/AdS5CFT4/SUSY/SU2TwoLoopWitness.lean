import AdS5CFT4.SUSY.SU2TwoLoopSourceRead
/-! The actual quartic Konishi difference is nonzero for
every N≥2, independently of redundant trace labels.
Two opposite off-diagonal matrix units are traceless and
evaluate the alternating trace to 1, the adjacent trace to 0. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
set_option backward.isDefEq.respectTransparency false
def probe{N:ℕ}(i j:Fin N)(a:Fin 2):Mat N ℂ:=if a=0 then E (i,j) else E (j,i)
def ev{N:ℕ}(i j:Fin N):Poly 2 N→+*ℂ:=MvPolynomial.eval (fun q=>probe i j q.1 q.2.1 q.2.2)
lemma probe_trace{N:ℕ}(i j:Fin N)(h:i≠j)(a:Fin 2):trace (probe i j a)=0:=by
 unfold probe;split
 · exact Matrix.trace_single_eq_of_ne _ _ _ h
 · exact Matrix.trace_single_eq_of_ne _ _ _ h.symm
lemma evZ{N:ℕ}(i j:Fin N)(a:Fin 2):(SL2Finite.Z (N:=N) a).map (ev i j)=probe i j a:=by
 apply Matrix.ext;intro x y;simp [SL2Finite.Z,ev]
lemma evS{N:ℕ}(i j:Fin N)(h:i≠j)(a:Fin 2):(S (N:=N) a).map (ev i j)=probe i j a:=by
 have E0: ev i j (trace (SL2Finite.Z a))=trace (probe i j a):=by rw [AddMonoidHom.map_trace,evZ]
 have ZR(x y:Fin N):ev i j (SL2Finite.Z a x y)=probe i j a x y:=by simp [SL2Finite.Z,ev]
 apply Matrix.ext;intro x y
 change ev i j (S a x y)=probe i j a x y
 simp only [S,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,map_mul,ZR,E0,probe_trace _ _ h,mul_zero,zero_mul,sub_zero]
lemma eval4{N:ℕ}(i j:Fin N)(h:i≠j)(a b c d:Fin 2):
 ev i j (T4 N a b c d)=trace (probe i j a*probe i j b*probe i j c*probe i j d):=by
 unfold T4
 rw [AddMonoidHom.map_trace,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,evS i j h,evS i j h,evS i j h,evS i j h]
 all_goals first | exact map_add _ _ _ | exact map_mul _ _ _ | exact map_zero _
theorem witness{N:ℕ}(i j:Fin N)(h:i≠j):ev i j (dif N)=1:=by
 unfold dif A4 B4
 rw [map_sub,eval4 i j h,eval4 i j h]
 simp [probe,E,h,h.symm]
theorem actual_nonzero{N:ℕ}(hN:2≤N):dif N≠0:=by
 let i:Fin N:=⟨0,by omega⟩
 let j:Fin N:=⟨1,by omega⟩
 have H:i≠j:=by intro h;have E:=congrArg Fin.val h;exact Nat.zero_ne_one E
 intro H0
 have E:=witness i j H
 rw [H0,map_zero] at E
 exact zero_ne_one E
#print axioms witness
#print axioms actual_nonzero
end AdS5CFT4.SUSY.SU2TwoLoop
