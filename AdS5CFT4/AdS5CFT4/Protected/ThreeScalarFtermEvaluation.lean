import AdS5CFT4.Protected.ThreeScalarCartanWitness
import AdS5CFT4.Perturbative.HolomorphicTracelessGauge
/-! A literal centered degree-six trace polynomial and its actual
evaluation on three commuting diagonal trace-zero scalar matrices.
Every full finite-color commutator generator vanishes under this
same evaluation, not merely its trace. -/
noncomputable section
namespace AdS5CFT4.Protected.ThreeScalarGram
open Matrix Finset MvPolynomial
open AdS5CFT4.Perturbative.HolomorphicFterm
open AdS5CFT4.Perturbative.HolomorphicTraceless
open scoped Classical

abbrev PP(N:ℕ):=Poly (Fin 3) (Fin N)
def raw(N:ℕ):PP N:=(Matrix.of (fun i j:Fin 3=>((letter (ι:=Fin N) i)*letter j).trace)).det

def entry{N:ℕ}(x:Chart N):Coord (Fin 3) (Fin N)→ℂ:=fun e=>diagonal x e.1 e.2.1 e.2.2

lemma eval_letter{N:ℕ}(x:Chart N)(i:Fin 3):
 (eval (entry x)).mapMatrix (letter (ι:=Fin N) i)=diagonal x i:=by
 ext a b
 simp [RingHom.mapMatrix_apply,letter,entry]

lemma literal_raw_eval{N:ℕ}(x:Chart N):eval (entry x) (raw N)=detGram N x:=by
 rw [raw,RingHom.map_det,detGram]
 congr 1
 ext i j
 change eval (entry x) ((letter (ι:=Fin N) i*letter j).trace)=_
 rw [AddMonoidHom.map_trace]
 change (((eval (entry x)).mapMatrix (letter (ι:=Fin N) i*letter j))).trace=_
 change ((letter (ι:=Fin N) i*letter j).map (eval (entry x))).trace=_
 rw [Matrix.map_mul]
 change (((eval (entry x)).mapMatrix (letter (ι:=Fin N) i))*((eval (entry x)).mapMatrix (letter j))).trace=_
 rw [eval_letter,eval_letter,actual_diagonal_pair]

theorem projected_eval{N:ℕ}[NeZero N](x:Chart N)(hx:traceless x)(f:PP N):
 eval (entry x) (P f)=eval (entry x) f:=by
 have H(i:Fin 3):eval (entry x) (tr (ι:=Fin N) i)=0:=by simpa [tr,entry,diagonal] using hx i
 induction f using MvPolynomial.induction_on with
 | C c => simp [P,AdS5CFT4.Perturbative.HolomorphicUnitary.T_C]
 | add f g hf hg => simp [hf,hg]
 | mul_X f a hf =>
   rcases a with ⟨i,j,k⟩
   rw [map_mul,map_mul,hf,map_mul,proj_X,map_sub]
   by_cases E:j=k <;> simp [E,H]

theorem eval_commutator{N:ℕ}(x:Chart N)(e:Gen (Fin 3) (Fin N)):
 eval (entry x) (gen e)=0:=by
 simp only [gen,map_sum,map_sub,map_mul,eval_X,entry,diagonal,Matrix.diagonal_apply]
 apply sum_eq_zero
 intro k _
 by_cases A:e.2.1=k <;>by_cases B:k=e.2.2 <;>simp [A,B]
 all_goals (try split_ifs)
 all_goals (try simp_all)
 all_goals ring

theorem ideal_eval_zero{N:ℕ}(x:Chart N)(f:PP N)(hf:f∈Fideal):
 eval (entry x) f=0:=by
 have le:Fideal (F:=Fin 3) (ι:=Fin N)≤RingHom.ker (eval (entry x)):=by
   apply Ideal.span_le.mpr
   rintro _ ⟨e,rfl⟩
   exact eval_commutator x e
 exact le hf

def centered(N:ℕ)[NeZero N]:Slice (Fin 3) (Fin N):=projected (raw N)

theorem centered_witness{N:ℕ}[NeZero N](hN:4≤N):
 eval (entry (witness hN)) (centered N).val=4:=by
 change eval (entry (witness hN)) (P (raw N))=4
 rw [projected_eval _ (witness_tracefree hN),literal_raw_eval,detGram,actual_cartan_gram]
 norm_num [Matrix.det_fin_three]

theorem nonzero_centered_class{N:ℕ}[NeZero N](hN:4≤N):
 centered N∉FidealSU:=by
 intro H
 have E:=ideal_eval_zero (witness hN) _ (FidealSU_val _ H)
 rw [centered_witness hN] at E
 norm_num at E

#print axioms projected_eval
#print axioms ideal_eval_zero
#print axioms nonzero_centered_class
end AdS5CFT4.Protected.ThreeScalarGram
