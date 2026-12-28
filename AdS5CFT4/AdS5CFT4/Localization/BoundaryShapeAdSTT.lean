import AdS5CFT4.Localization.BoundaryShapeAdSFrame
/-! The actual TT external shape source H=K/u with K_{0i}=K_{i0}=0
and constant tangential traceless K (−2 factor included in K).
Compute the two successive covariant derivatives with the full
connection on every covariant tensor slot, and their metric trace.
This independently fixes the separated mass m²=−2 in the supplied
linear spin-two equation (∇²+2)H=m²H. -/
noncomputable section
open Finset Matrix
namespace AdS5CFT4.Localization.BoundaryShape

def H(K:I4→I4→ℝ)(u:ℝ)(i j:I4):ℝ:=K i j/u
def dH(K:I4→I4→ℝ)(u:ℝ)(k i j:I4):ℝ:=if k=0 then deriv (fun v↦H K v i j) u else 0
theorem dH_exact{u:ℝ}(U:0<u)(K:I4→I4→ℝ)(k i j:I4):
    dH K u k i j= -(δ k 0*K i j)/u^2:=by
  have A:HasDerivAt (fun v↦H K v i j) (-(K i j)/u^2) u:=by
    unfold H;convert (hasDerivAt_const u (K i j)).div (hasDerivAt_id' u) U.ne' using 1 <;> simp
  unfold dH δ
  rw [A.deriv]
  by_cases E:k=0 <;>simp [E]

def first(K:I4→I4→ℝ)(u:ℝ)(k i j:I4):ℝ:=
  dH K u k i j-∑a:I4,(Γ u a k i*H K u a j+Γ u a k j*H K u i a)
def coefC (K:I4→I4→ℝ)(k i j:I4):ℝ:=
  -(δ k 0*K i j)-∑a:I4,(gamma a k i*K a j+gamma a k j*K i a)
theorem first_exact{u:ℝ}(U:0<u)(K:I4→I4→ℝ)(k i j:I4):
    first K u k i j=coefC K k i j/u^2:=by
  unfold first coefC
  simp_rw [dH_exact U,actual_Γ U,H]
  have aux (a:I4):gamma a k i/u*(K a j/u)+gamma a k j/u*(K i a/u)=(gamma a k i*K a j+gamma a k j*K i a)/u^2:=by ring
  simp_rw [aux,←sum_div,sub_div]
theorem first_diff{u:ℝ}(U:0<u)(K:I4→I4→ℝ)(k i j:I4):
    HasDerivAt (fun v↦first K v k i j) (-2*coefC K k i j/u^3) u:=by
  have A:HasDerivAt (fun v:ℝ↦coefC K k i j/v^2) (-2*coefC K k i j/u^3) u:=by
    apply ((hasDerivAt_const u (coefC K k i j)).div (hasDerivAt_pow 2 u) (pow_ne_zero _ U.ne')).congr_deriv
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,zero_mul,zero_sub]
    field_simp [U.ne'] <;> ring
  apply A.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds U] with v V
  exact first_exact V K k i j
def second(K:I4→I4→ℝ)(u:ℝ)(k l i j:I4):ℝ:=
  (if k=0 then deriv (fun v↦first K v l i j) u else 0)-
    ∑a:I4,(Γ u a k l*first K u a i j+Γ u a k i*first K u l a j+Γ u a k j*first K u l i a)
def coefD (K:I4→I4→ℝ)(k l i j:I4):ℝ:=
  -2*δ k 0*coefC K l i j-
    ∑a:I4,(gamma a k l*coefC K a i j+gamma a k i*coefC K l a j+gamma a k j*coefC K l i a)
theorem second_exact{u:ℝ}(U:0<u)(K:I4→I4→ℝ)(k l i j:I4):
    second K u k l i j=coefD K k l i j/u^3:=by
  unfold second coefD
  rw [(first_diff U K l i j).deriv]
  simp_rw [actual_Γ U,first_exact U]
  have aux (a:I4):gamma a k l/u*(coefC K a i j/u^2)+gamma a k i/u*(coefC K l a j/u^2)+gamma a k j/u*(coefC K l i a/u^2)
      =(gamma a k l*coefC K a i j+gamma a k i*coefC K l a j+gamma a k j*coefC K l i a)/u^3:=by ring
  simp_rw [aux,←sum_div,sub_div,δ]
  split_ifs <;>ring

def traceK(K:I4→I4→ℝ):ℝ:=∑i:I4,K i i
theorem C_trace(K:I4→I4→ℝ)(R:∀i,K 0 i=0)(S:∀i,K i 0=0)(T:traceK K=0)(j:I4):
    (∑i:I4,coefC K i i j)=0:=by
  fin_cases j <;>simp [coefC,gamma,δ,Fin.sum_univ_succ,R,S]
  unfold traceK at T
  simp [Fin.sum_univ_succ,R,S] at T
  linarith
theorem delta_contract (v:I4→ℝ)(k:I4):
    (∑a:I4,δ a k*v a)=v k:=by
  classical
  rw [sum_eq_single k]
  · simp [δ]
  · intro a _ A;simp [δ,A]
  · simp
theorem gamma_contract(v:I4→ℝ)(k i:I4):
    (∑a:I4,gamma a k i*v a)= -(δ i 0*v k)-δ k 0*v i+δ k i*v 0:=by
  unfold gamma
  simp_rw [add_mul,sub_mul,neg_mul]
  rw [sum_add_distrib,sum_sub_distrib,sum_neg_distrib]
  calc
    _ = -(∑a:I4,δ i 0*(δ a k*v a))-(∑a:I4,δ k 0*(δ a i*v a))+(∑a:I4,δ k i*(δ a 0*v a)) := by
      congr 1
      · congr 1 <;> (first | apply sum_congr rfl;intro a _;ring | funext a;ring | congr 1;apply sum_congr rfl;intro a _;ring)
      · apply sum_congr rfl;intro a _;ring
    _ = _ := by simp_rw [←mul_sum,delta_contract]
theorem coefC_reduced(K:I4→I4→ℝ)(R:∀i,K 0 i=0)(S:∀i,K i 0=0)(k i j:I4):
    coefC K k i j=δ k 0*K i j+δ i 0*K k j+δ j 0*K i k:=by
  unfold coefC
  rw [sum_add_distrib]
  rw [gamma_contract (fun a↦K a j),gamma_contract (fun a↦K i a)]
  rw [R j,S i]
  ring
theorem D_trace(K:I4→I4→ℝ)(R:∀i,K 0 i=0)(S:∀i,K i 0=0)(T:traceK K=0)(i j:I4):
    (∑k:I4,coefD K k k i j)= -4*K i j:=by
  simp_rw [coefD,coefC_reduced K R S]
  fin_cases i <;>fin_cases j <;>
    simp [gamma,δ,Fin.sum_univ_succ,R,S] <;> try ring
  all_goals unfold traceK at T
  all_goals simp [Fin.sum_univ_succ,R] at T
  all_goals linarith
def traceH(K:I4→I4→ℝ)(u:ℝ):ℝ:=u^2*∑i:I4,H K u i i
def divergence(K:I4→I4→ℝ)(u:ℝ)(j:I4):ℝ:=u^2*∑i:I4,first K u i i j
def laplace(K:I4→I4→ℝ)(u:ℝ)(i j:I4):ℝ:=u^2*∑k:I4,second K u k k i j
theorem actual_TT_eigenmode{u:ℝ}(U:0<u)(K:I4→I4→ℝ)(R:∀i,K 0 i=0)(S:∀i,K i 0=0)(T:traceK K=0):
    traceH K u=0 ∧ (∀j,divergence K u j=0) ∧ ∀i j,laplace K u i j= -4*H K u i j:=by
  constructor
  · unfold traceH H
    rw [←sum_div,show (∑i:I4,K i i)=traceK K from rfl,T,zero_div,mul_zero]
  constructor
  · intro j;unfold divergence
    simp_rw [first_exact U,←sum_div,C_trace K R S T j,zero_div,mul_zero]
  · intro i j
    unfold laplace H
    simp_rw [second_exact U,←sum_div,D_trace K R S T i j]
    field_simp [U.ne'] <;> ring
theorem actual_spin_two{u:ℝ}(U:0<u)(K:I4→I4→ℝ)(R:∀i,K 0 i=0)(S:∀i,K i 0=0)(T:traceK K=0)(i j:I4):
    laplace K u i j+2*H K u i j= -2*H K u i j:=by
  rw [(actual_TT_eigenmode U K R S T).2.2 i j];ring
#print axioms actual_TT_eigenmode
#print axioms actual_spin_two
end AdS5CFT4.Localization.BoundaryShape
