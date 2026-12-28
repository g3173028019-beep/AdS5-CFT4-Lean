import AdS5CFT4.Localization.BFHeisenberg
/-! # Actual b₂-dimensional finite flux Fourier transform
Work in a dual pair of bases of the free integral lattice mod N
(allowed when the intersection form is unimodular). Its reduced BF
position labels are the N^b₂ elements of (Z/N)^b₂. The product
sum below proves orthogonality and inversion on the actual whole
wavefunction space, including arbitrary composite N.
-/
open Finset ZMod AddChar Complex
noncomputable section
namespace AdS5CFT4.Localization.BFFluxFourier
variable {N:ℕ} [NeZero N]
abbrev Flux(N g:ℕ):=Fin g→ZMod N
abbrev State(N g:ℕ):=Flux N g→ℂ
def dot {g:ℕ}(a b:Flux N g):ZMod N:=∑i,a i*b i
theorem symm {g:ℕ}(a b:Flux N g):dot a b=dot b a:=by unfold dot;apply sum_congr rfl;intro i I;ring
theorem add_left {g:ℕ}(a b c:Flux N g):dot (a+b) c=dot a c+dot b c:=by
  unfold dot;simp only [Pi.add_apply,add_mul,sum_add_distrib]
theorem add_right {g:ℕ}(a b c:Flux N g):dot a (b+c)=dot a b+dot a c:=by
  rw [symm a _,add_left,symm b a,symm c a]
theorem neg_left {g:ℕ}(a b:Flux N g):dot (-a) b= -dot a b:=by
  unfold dot;simp only [Pi.neg_apply,neg_mul,sum_neg_distrib]
theorem zero_left {g:ℕ}(a:Flux N g):dot 0 a=0:=by simp [dot]
theorem zero_right {g:ℕ}(a:Flux N g):dot a 0=0:=by rw [symm,zero_left]
theorem char_prod {ι:Type*}(s:Finset ι)(f:ι→ZMod N):stdAddChar (∑i∈s,f i)=∏i∈s,stdAddChar (f i):=by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h I => rw [sum_insert h,prod_insert h,map_add_eq_mul,I]
theorem factor(g:ℕ)(f:Fin g→ZMod N→ℂ):(∑a:Flux N g,∏i,f i (a i))=∏i,∑x:ZMod N,f i x:=by
  classical
  simpa using (sum_prod_piFinset (ι:=Fin g) (univ:Finset (ZMod N)) f)
theorem one_dim_char(t:ZMod N):(∑x:ZMod N,stdAddChar (t*x))=if t=0 then (N:ℂ) else 0:=by
  split_ifs with h
  · simp [h]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N h)
theorem multi_char {g:ℕ}(a:Flux N g):(∑x:Flux N g,stdAddChar (dot a x))=if a=0 then (N:ℂ)^g else 0:=by
  unfold dot
  simp_rw [char_prod]
  rw [factor g (fun i x ↦stdAddChar (a i*x))]
  simp_rw [one_dim_char]
  by_cases H:a=0
  · subst a;simp
  · rw [if_neg H]
    have E:∃i,a i≠0:=by by_contra! E;exact H (funext E)
    rcases E with ⟨i,I⟩
    apply prod_eq_zero (mem_univ i)
    simp [I]
def DFT {g:ℕ}(ψ:State N g)(x:Flux N g):ℂ:=∑y:Flux N g,stdAddChar (-dot y x)*ψ y
theorem inv {g:ℕ}(ψ:State N g)(x:Flux N g):DFT (DFT ψ) x=(N:ℂ)^g*ψ (-x):=by
  unfold DFT
  simp_rw [mul_sum]
  rw [sum_comm]
  calc _=∑z:Flux N g,(∑y:Flux N g,stdAddChar (dot (-(x+z)) y))*ψ z:=by
          apply sum_congr rfl;intro z Z
          rw [sum_mul];apply sum_congr rfl;intro y Y
          rw [←mul_assoc,←map_add_eq_mul,neg_left,add_left,symm x y,neg_add]
       _=_:=by
          simp_rw [multi_char,neg_eq_zero,add_eq_zero_iff_eq_neg]
          have E(z:Flux N g):(if x= -z then (N:ℂ)^g else 0)*ψ z=if z= -x then (N:ℂ)^g*ψ (-x) else 0:=by
            by_cases H:z= -x
            · subst z;simp
            · have K:x≠ -z:=by intro L;apply H;rw [L,neg_neg]
              simp [H,K]
          simp_rw [E];simp
theorem dim(g:ℕ):Module.finrank ℂ (State N g)=N^g:=by simp [State,Flux,Module.finrank_pi,Fintype.card_pi]
#print axioms multi_char
#print axioms inv
#print axioms dim
end AdS5CFT4.Localization.BFFluxFourier
