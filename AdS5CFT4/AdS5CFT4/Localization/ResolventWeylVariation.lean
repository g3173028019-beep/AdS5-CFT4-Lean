import AdS5CFT4.Localization.ResolventKernel
/-! # Collision-safe evaluated resolvent Vandermonde variation
This is the actual derivative of the original real finite polynomial
weight, tested against bounded complex R_z(x). No inverse-gap field
is differentiated or integrated, and the identity holds on collisions
as well as the regular Cartan. -/
open MvPolynomial Finset Complex
noncomputable section
namespace AdS5CFT4.Localization.Resolvent
open MatrixStein

def evalC{N:ℕ}(x:cartan N)(p:Poly N):ℂ:=(eval x p:ℝ)
def V{N:ℕ}(z:ℂ)(x:cartan N)(p:Poly N):ℂ:=
  ∑i:Fin N,R z (x i)*evalC x (pderiv i p)
def pairSum{N:ℕ}(z:ℂ)(x:cartan N):ℂ:=
  ∑i:Fin N,∑j∈Finset.Ioi i,R z (x i)*R z (x j)
def traceR{N:ℕ}(z:ℂ)(x:cartan N):ℂ:=∑i:Fin N,R z (x i)

theorem V_mul{N:ℕ}(z:ℂ)(x:cartan N)(p q:Poly N):
    V z x (p*q)=V z x p*evalC x q+evalC x p*V z x q:=by
  simp only [V,pderiv_mul,evalC,map_add,map_mul,Complex.ofReal_add,Complex.ofReal_mul,
    mul_add,sum_add_distrib,sum_mul,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring

theorem V_sub{N:ℕ}(z:ℂ)(x:cartan N)(p q:Poly N):
    V z x (p-q)=V z x p-V z x q:=by
  simp [V,evalC,map_sub,mul_sub,sum_sub_distrib]

theorem V_X{N:ℕ}(z:ℂ)(x:cartan N)(j:Fin N):V z x (X j)=R z (x j):=by
  classical
  unfold V evalC
  rw [sum_eq_single j]
  · simp
  · intro i _ E;rw [pderiv_X_of_ne E.symm];simp
  · simp

theorem V_prod{N ι:ℕ}(z:ℂ)(x:cartan N)(s:Finset (Fin ι))(f:Fin ι→Poly N)(g:Fin ι→ℂ)
    (H:∀i∈s,V z x (f i)=evalC x (f i)*g i):
    V z x (∏i∈s,f i)=evalC x (∏i∈s,f i)*(∑i∈s,g i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [V,evalC,pderiv_one]
  | insert i s h ih=>
    rw [prod_insert h,sum_insert h,V_mul,H i (mem_insert_self ..),ih (fun j hj↦H j (mem_insert_of_mem hj))]
    simp only [evalC,map_mul,Complex.ofReal_mul]
    ring

theorem V_delta{N:ℕ}{z:ℂ}(H:z.im≠0)(x:cartan N):
    V z x (delta N)=evalC x (delta N)*pairSum z x:=by
  unfold delta pairSum
  apply V_prod
  intro i _
  apply V_prod
  intro j _
  rw [V_sub,V_X,V_X,R_diff H]
  simp [evalC,map_sub]
  ring

theorem V_weight{N:ℕ}{z:ℂ}(H:z.im≠0)(x:cartan N):
    V z x (MatrixStein.z N)=((weylWeight x:ℝ):ℂ)*(2*pairSum z x):=by
  rw [MatrixStein.z,pow_two,V_mul,V_delta H]
  rw [←z_eval x]
  unfold MatrixStein.z
  simp only [evalC,map_pow,Complex.ofReal_pow]
  ring

theorem pair_square{N:ℕ}(z:ℂ)(x:cartan N):traceR z x^2=
    (∑i:Fin N,(R z (x i))^2)+2*pairSum z x:=by
  let f(i j:Fin N):ℂ:=if i<j then R z (x i)*R z (x j) else 0
  have E(i j:Fin N):R z (x i)*R z (x j)=f i j+f j i+(if j=i then (R z (x i))^2 else 0):=by
    rcases lt_trichotomy i j with A|A|A
    · simp [f,A,not_lt_of_ge A.le,A.ne']
    · subst j;simp [f,pow_two]
    · simp [f,A,not_lt_of_ge A.le,A.ne,mul_comm]
  have F(i:Fin N):∑j,f i j=∑j∈Finset.Ioi i,R z (x i)*R z (x j):=by
    unfold f
    rw [←sum_filter]
    congr 1;ext j;simp
  have L:(∑i:Fin N,∑j:Fin N,R z (x i)*R z (x j))=
      ∑i:Fin N,∑j:Fin N,(f i j+f j i+(if j=i then (R z (x i))^2 else 0)):=
    sum_congr rfl (fun i _↦sum_congr rfl (fun j _↦E i j))
  have P:traceR z x^2=∑i:Fin N,∑j:Fin N,R z (x i)*R z (x j):=by
    unfold traceR
    rw [pow_two,sum_mul]
    apply sum_congr rfl;intro i _;rw [mul_sum]
  rw [P,L]
  simp only [sum_add_distrib,sum_comm (f:=fun i j↦f j i),sum_ite_eq',mem_univ,ite_true,F]
  unfold pairSum
  ring

theorem derivative_sum{N:ℕ}{z:ℂ}(H:z.im≠0)(x:cartan N):
    (∑i:Fin N,((x i:ℝ):ℂ)*R z (x i)*((weylWeight x:ℝ):ℂ))=
      ((weylWeight x:ℝ):ℂ)*(z*traceR z x-(N:ℂ)):=by
  simp_rw [R_times H,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum,←sum_mul]
  simp [traceR]
  ring

#print axioms V_delta
#print axioms V_weight
#print axioms pair_square
end AdS5CFT4.Localization.Resolvent
