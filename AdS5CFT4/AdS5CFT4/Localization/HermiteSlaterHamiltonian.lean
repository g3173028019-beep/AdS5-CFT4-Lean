import AdS5CFT4.Localization.HermiteOscillatorHamiltonian
import AdS5CFT4.Localization.ChiralSlater
/-! Original real matrix eigenvalue ensemble as a determinant of
actual differential oscillator orbitals. No assumption that the
localized eigenvalues are independent. The true Slater determinant
solves the noninteracting differential Hamiltonian; its probability
density has exactly the Weyl Vandermonde-square times Gaussian factor. -/
open Real Polynomial Matrix Finset
open scoped Matrix
noncomputable section
namespace AdS5CFT4.Localization.HermiteOscillator
open WilsonMultiplicative ChiralSlater
def state{N:ℕ}(occ:Fin N→ℕ)(x:cartan N):ℝ:=S (fun j↦psi (occ j)) x
def groundState(N:ℕ)(x:cartan N):ℝ:=state (Fin.val : Fin N→ℕ) x
def term{N:ℕ}(occ:Fin N→ℕ)(p:Equiv.Perm (Fin N))(x:cartan N):ℝ:=
  ∏i,psi (occ (p i)) (x i)
def rest{N:ℕ}(occ:Fin N→ℕ)(p:Equiv.Perm (Fin N))(x:cartan N)(i:Fin N):ℝ:=
  ∏j∈univ.erase i,psi (occ (p j)) (x j)
lemma slice_term{N:ℕ}(occ:Fin N→ℕ)(p:Equiv.Perm (Fin N))(x:cartan N)(i:Fin N)(t:ℝ):
    term occ p (Function.update x i t)=rest occ p x i*psi (occ (p i)) t:=by
  unfold term rest
  rw [←Finset.prod_erase_mul _ _ (mem_univ i),Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j J
  rw [Function.update_of_ne (mem_erase.mp J).1]
lemma state_expand{N:ℕ}(occ:Fin N→ℕ)(x:cartan N):
    state occ x=∑p:Equiv.Perm (Fin N),eps p*term occ p x:=expansion _ _
def slice1{N:ℕ}(occ:Fin N→ℕ)(x:cartan N)(i:Fin N)(t:ℝ):ℝ:=
  ∑p:Equiv.Perm (Fin N),(eps p*rest occ p x i)*psi1 (occ (p i)) t
def slice2{N:ℕ}(occ:Fin N→ℕ)(x:cartan N)(i:Fin N)(t:ℝ):ℝ:=
  ∑p:Equiv.Perm (Fin N),(eps p*rest occ p x i)*psi2 (occ (p i)) t
lemma slice_jet{N:ℕ}(occ:Fin N→ℕ)(x:cartan N)(i:Fin N)(t:ℝ):
    HasDerivAt (fun t↦state occ (Function.update x i t)) (slice1 occ x i t) t:=by
  simp_rw [state_expand,slice_term,←mul_assoc]
  unfold slice1
  apply HasDerivAt.fun_sum
  intro p _
  exact (psiJet (occ (p i)) t).const_mul _
lemma slice1_jet{N:ℕ}(occ:Fin N→ℕ)(x:cartan N)(i:Fin N)(t:ℝ):
    HasDerivAt (slice1 occ x i) (slice2 occ x i t) t:=by
  unfold slice1 slice2
  apply HasDerivAt.fun_sum
  intro p _
  exact (psi1Jet (occ (p i)) t).const_mul _
def coordinateH{N:ℕ}(f:cartan N→ℝ)(x:cartan N)(i:Fin N):ℝ:=
  -deriv (deriv (fun t↦f (Function.update x i t))) (x i)+(x i)^2/4*f x
def totalH{N:ℕ}(f:cartan N→ℝ)(x:cartan N):ℝ:=∑i,coordinateH f x i
lemma coord_eigen{N:ℕ}(occ:Fin N→ℕ)(x:cartan N)(i:Fin N):
    coordinateH (state occ) x i=∑p:Equiv.Perm (Fin N),eps p*term occ p x*((occ (p i):ℝ)+1/2):=by
  have E:deriv (fun t↦state occ (Function.update x i t))=slice1 occ x i:=
    funext fun t↦(slice_jet occ x i t).deriv
  unfold coordinateH
  rw [E,(slice1_jet occ x i (x i)).deriv,state_expand]
  unfold slice2
  rw [←sum_neg_distrib,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  have F:term occ p x=rest occ p x i*psi (occ (p i)) (x i):=by
    simpa [Function.update_eq_self] using slice_term occ p x i (x i)
  have H:=one_body (occ (p i)) (x i)
  rw [show deriv (psi (occ (p i)))=psi1 (occ (p i)) from funext fun t↦(psiJet _ t).deriv,
      (psi1Jet _ _).deriv] at H
  rw [F]
  linear_combination eps p*rest occ p x i*H
theorem actual_many_body{N:ℕ}(occ:Fin N→ℕ)(x:cartan N):
    totalH (state occ) x=(∑i:Fin N,((occ i:ℝ)+1/2))*state occ x:=by
  unfold totalH
  simp_rw [coord_eigen]
  rw [sum_comm,state_expand,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [←mul_sum,Equiv.sum_comp p (fun i:Fin N↦((occ i:ℝ)+1/2)),mul_comm]
theorem ground_energy(N:ℕ)(x:cartan N):
    totalH (groundState N) x=((N:ℝ)^2/2)*groundState N x:=by
  unfold groundState
  rw [actual_many_body,sum_add_distrib]
  have A:∀n:ℕ,(∑i∈range n,(i:ℝ))=(n:ℝ)*((n:ℝ)-1)/2:=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [Finset.sum_range_succ,ih]
      push_cast
      ring
  have E:(∑i:Fin N,(i.val:ℝ))=(N:ℝ)*((N:ℝ)-1)/2:=by
    rw [Fin.sum_univ_eq_sum_range]
    exact A N
  have F:(∑_:Fin N,(1/2:ℝ))=(N:ℝ)/2:=by simp [div_eq_mul_inv]
  rw [E,F]
  ring
lemma exact_ground_wave(N:ℕ)(x:cartan N):
    groundState N x=(∏i,env (x i))*(Matrix.vandermonde x).det:=by
  unfold groundState state S
  have E:Matrix.of (fun i j:Fin N↦psi j.val (x i))=
      Matrix.diagonal (fun i:Fin N↦env (x i))*Matrix.of (fun i j:Fin N↦hfun j.val (x i)):=by
    ext i j
    simp [Matrix.diagonal_mul,psi,h,hfun]
  rw [E,Matrix.det_mul,Matrix.det_diagonal,show (Matrix.of (fun i j:Fin N↦hfun j.val (x i))).det=
      (Matrix.vandermonde x).det from vacuum x]
theorem exact_ground_density(N:ℕ)(x:cartan N):
    (groundState N x)^2=weylWeight x*∏i,exp (-(x i)^2/2):=by
  rw [exact_ground_wave,mul_pow,weylWeight,mul_comm,←prod_pow]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [env,←Real.exp_nat_mul]
  push_cast
  ring
#print axioms actual_many_body
#print axioms ground_energy
#print axioms exact_ground_density
end AdS5CFT4.Localization.HermiteOscillator
